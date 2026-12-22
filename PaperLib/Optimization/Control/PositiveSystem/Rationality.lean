module

public import PaperLib.Analysis.PositiveDefinite.StableKernel.DecayKernels
public import PaperLib.Optimization.Control.PositiveSystem.DominantPole
public import PaperLib.Optimization.Control.PositiveSystem.Hankel
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rational Generating Series, Spectral Decay, Dominant Poles, and Finite-Hankel-Rank Kernels

Formalization of Kronecker's rationality equivalence for formal generating series, minimal
realization spectral-radius decay transfer, simple dominant-pole positive realization criteria and
$\ell^p$ density in the cone of internally positive systems, nilpotent minimal-realization
characterizations of finite-impulse-response (FIR) sequences, and finite-Hankel-rank Mercer
sequence kernels:

1. **Formal generating series and Kronecker rationality (`PositiveSystem.generatingSeries`,
   `PositiveSystem.IsRationalGeneratingSeries`)**: formal power series
   $\Phi_g(X) = \sum_{t=0}^\infty g_t X^t \in \mathbb{R}[[X]]$, rational and strictly proper
   rational generating series, Kronecker's equivalence
   `PositiveSystem.hasFiniteHankelRank_iff_isRationalGeneratingSeries`, and vector-space,
   geometric, and finite-support closure of `PositiveSystem.HasFiniteHankelRank`.
2. **Minimal realization spectral decay, dominant-pole positivity, and $\ell^p$ density**:
   observability/controllability decay transfer
   `PositiveSystem.tendsto_smul_pow_of_isMinimal_of_tendsto` and strict contraction
   `PositiveSystem.tendsto_pow_div_of_isMinimal_of_tendsto`, uniform exponential decay of summable
   finite-Hankel-rank sequences
   `PositiveSystem.exists_exponential_bound_of_hasFiniteHankelRank_of_memℓp`, the asymptotic
   simple dominant-pole criterion
   `PositiveSystem.isInternallyPositive_of_hasFiniteHankelRank_tendsto_div`, and
   $\ell^p(\mathbb{N})$ density ($1 \le p \le \infty$) of simple dominant-pole systems inside
   `PositiveSystem.IsInternallyPositive`
   (`PositiveSystem.exists_dominantPole_approx_of_isInternallyPositive`).
3. **Zero spectral radius and nilpotent minimal realizations**: nilpotency from arbitrary-rate
   geometric decay (`PositiveSystem.isNilpotent_of_tendsto_div_all_pos`,
   `PositiveSystem.isNilpotent_iff_tendsto_div_all_pos`), minimal-realization nilpotency
   equivalence for FIR sequences (`PositiveSystem.eventually_zero_iff_isNilpotent_minimal`,
   `PositiveSystem.eventually_zero_iff_pow_eq_zero_minimal`), and super-exponential decay
   characterization
   `PositiveSystem.eventually_zero_iff_tendsto_div_all_pos_of_hasFiniteHankelRank`.
4. **Finite-Hankel-rank Mercer sequence kernels (`RKHS.IsFiniteHankelRankKernel`)**: Mercer
   kernels whose sections all have finite Hankel rank, finitely supported kernels
   `RKHS.IsFinitelySupportedKernel`, and verification that the Tuned/Correlated
   (`RKHS.tcKernel`), Diagonal/Correlated (`RKHS.dcKernel`), and second-order Stable Spline
   (`RKHS.ssKernel`) kernels are finite-Hankel-rank Mercer kernels.

All results are proved under standard Lean axioms.

## Main declarations

- `PositiveSystem.generatingSeries`, `PositiveSystem.coeff_generatingSeries`,
  `PositiveSystem.IsRationalGeneratingSeries`,
  `PositiveSystem.isRationalGeneratingSeries_iff_ne_zero`,
  `PositiveSystem.IsStrictlyProperRationalSeries`,
  `PositiveSystem.isStrictlyProperRationalSeries_iff`,
  `PositiveSystem.hasFiniteHankelRank_iff_isRationalGeneratingSeries`.
- `PositiveSystem.HasFiniteHankelRank.zero`, `PositiveSystem.HasFiniteHankelRank.smul`,
  `PositiveSystem.HasFiniteHankelRank.add`, `PositiveSystem.HasFiniteHankelRank.neg`,
  `PositiveSystem.HasFiniteHankelRank.sub`, `PositiveSystem.HasFiniteHankelRank.sum`,
  `PositiveSystem.hasFiniteHankelRank_pow`,
  `PositiveSystem.hasFiniteHankelRank_of_eventually_zero`.
- `PositiveSystem.tendsto_smul_pow_of_isMinimal_of_tendsto`,
  `PositiveSystem.tendsto_pow_div_of_isMinimal_of_tendsto`,
  `PositiveSystem.tendsto_pow_div_of_isMinimal_of_tendsto_zpow`,
  `PositiveSystem.exists_exponential_bound_of_hasFiniteHankelRank_of_memℓp`,
  `PositiveSystem.isInternallyPositive_of_hasFiniteHankelRank_tendsto_div`,
  `PositiveSystem.rpow_add_one_sub_rpow_le_one`,
  `PositiveSystem.exists_dominantPole_approx_of_isInternallyPositive`.
- `PositiveSystem.isNilpotent_of_tendsto_div_all_pos`,
  `PositiveSystem.isNilpotent_iff_tendsto_div_all_pos`,
  `PositiveSystem.eventually_zero_iff_pow_eq_zero_minimal`,
  `PositiveSystem.eventually_zero_iff_isNilpotent_minimal`,
  `PositiveSystem.eventually_zero_iff_tendsto_div_all_pos_of_hasFiniteHankelRank`.
- `RKHS.IsFiniteHankelRankKernel`, `RKHS.hasFiniteHankelRank_seqKerFun`,
  `RKHS.IsFinitelySupportedKernel`, `RKHS.isFiniteHankelRankKernel_of_isFinitelySupported`,
  `RKHS.isStableKernel_of_isFinitelySupported`, `RKHS.isFiniteHankelRankKernel_tcKernel`,
  `RKHS.isFiniteHankelRankKernel_dcKernel`, `RKHS.isFiniteHankelRankKernel_ssKernel`.

## References

* Mohammad Khosravi, Roy S. Smith, *Regularized Identification with Internal Positivity
  Side-Information*, arXiv:2111.00407 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal Matrix

namespace PositiveSystem

/-! ### Part 1: Rational Formal Power Series and Kronecker Rationality -/

/-- Formal generating power series $\Phi_g(X) = \sum_{t=0}^\infty g_t X^t \in \mathbb{R}[[X]]$
of a causal sequence $g : \mathbb{N} \to \mathbb{R}$ (corresponding to the $z$-transform
$G(z) = \sum_{t=0}^\infty g_t z^{-t}$ under $X = z^{-1}$). -/
noncomputable def generatingSeries (g : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk g

/-- Definitional identity for `PositiveSystem.generatingSeries`. -/
theorem generatingSeries_def (g : ℕ → ℝ) :
    generatingSeries g = PowerSeries.mk g := by rfl

/-- Coefficient extraction for `PositiveSystem.generatingSeries`. -/
@[simp, grind =]
lemma coeff_generatingSeries (g : ℕ → ℝ) (t : ℕ) :
    PowerSeries.coeff t (generatingSeries g) = g t := by
  simp [generatingSeries]

/-- Constant coefficient of `PositiveSystem.generatingSeries`. -/
@[simp, grind =]
lemma constantCoeff_generatingSeries (g : ℕ → ℝ) :
    PowerSeries.constantCoeff (generatingSeries g) = g 0 := by
  simp [generatingSeries]

/-- The generating series of the zero sequence is zero. -/
@[simp]
theorem generatingSeries_zero : generatingSeries 0 = 0 := by
  ext t
  simp

/-- Pointwise addition of sequences corresponds to addition of generating series. -/
theorem generatingSeries_add (g₁ g₂ : ℕ → ℝ) :
    generatingSeries (g₁ + g₂) = generatingSeries g₁ + generatingSeries g₂ := by
  ext t
  simp

/-- Scalar multiplication of sequences corresponds to scalar multiplication of generating
series. -/
theorem generatingSeries_smul (c : ℝ) (g : ℕ → ℝ) :
    generatingSeries (c • g) = c • generatingSeries g := by
  ext t
  simp

/-- Negation of sequences corresponds to negation of generating series. -/
theorem generatingSeries_neg (g : ℕ → ℝ) :
    generatingSeries (-g) = -generatingSeries g := by
  ext t
  simp

/-- Pointwise subtraction of sequences corresponds to subtraction of generating series. -/
theorem generatingSeries_sub (g₁ g₂ : ℕ → ℝ) :
    generatingSeries (g₁ - g₂) = generatingSeries g₁ - generatingSeries g₂ := by
  ext t
  simp

/-- A causal sequence $g : \mathbb{N} \to \mathbb{R}$ has a *rational generating series* if there
exist polynomials $P, Q \in \mathbb{R}[X]$ with $Q(0) = 1$ such that
$Q(X) \Phi_g(X) = P(X)$ in $\mathbb{R}[[X]]$. -/
def IsRationalGeneratingSeries (g : ℕ → ℝ) : Prop :=
  ∃ P Q : Polynomial ℝ,
    Q.coeff 0 = 1 ∧ (Q : PowerSeries ℝ) * generatingSeries g = (P : PowerSeries ℝ)

/-- Definitional equality for `PositiveSystem.IsRationalGeneratingSeries`. -/
theorem isRationalGeneratingSeries_def (g : ℕ → ℝ) :
    IsRationalGeneratingSeries g =
      (∃ P Q : Polynomial ℝ,
        Q.coeff 0 = 1 ∧
          (Q : PowerSeries ℝ) * generatingSeries g = (P : PowerSeries ℝ)) := by rfl

/-- Definitional equivalence for `PositiveSystem.IsRationalGeneratingSeries`. -/
@[simp, grind =]
lemma isRationalGeneratingSeries_iff (g : ℕ → ℝ) :
    IsRationalGeneratingSeries g ↔
      ∃ P Q : Polynomial ℝ,
        Q.coeff 0 = 1 ∧
          (Q : PowerSeries ℝ) * generatingSeries g = (P : PowerSeries ℝ) := by rfl

/-- Equivalence of normalized ($Q(0) = 1$) and unnormalized ($Q(0) \neq 0$) polynomial fraction
representations of rational generating series. -/
theorem isRationalGeneratingSeries_iff_ne_zero (g : ℕ → ℝ) :
    IsRationalGeneratingSeries g ↔
      ∃ P Q : Polynomial ℝ,
        Q.coeff 0 ≠ 0 ∧
          (Q : PowerSeries ℝ) * generatingSeries g = (P : PowerSeries ℝ) := by
  constructor
  · rintro ⟨P, Q, hQ0, heq⟩
    exact ⟨P, Q, hQ0 ▸ one_ne_zero, heq⟩
  · rintro ⟨P, Q, hQ0, heq⟩
    refine ⟨(Q.coeff 0)⁻¹ • P, (Q.coeff 0)⁻¹ • Q, ?_, ?_⟩
    · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, inv_mul_cancel₀ hQ0]
    · rw [Polynomial.coe_smul, Polynomial.coe_smul, smul_mul_assoc, heq]

/-- A causal sequence $g : \mathbb{N} \to \mathbb{R}$ has a *strictly proper rational generating
series* (in the $z$-domain sense $\lim_{z \to \infty} G(z) = 0$, i.e., $\Phi_g(0) = g_0 = 0$) if
$g_0 = 0$ and $\Phi_g$ is rational. -/
def IsStrictlyProperRationalSeries (g : ℕ → ℝ) : Prop :=
  g 0 = 0 ∧ IsRationalGeneratingSeries g

/-- Definitional equality for `PositiveSystem.IsStrictlyProperRationalSeries`. -/
theorem isStrictlyProperRationalSeries_def (g : ℕ → ℝ) :
    IsStrictlyProperRationalSeries g = (g 0 = 0 ∧ IsRationalGeneratingSeries g) := by rfl

/-- Polynomial characterization of strictly proper rational generating series:
$g$ has a strictly proper rational series if and only if there exist $P, Q \in \mathbb{R}[X]$
with $Q(0) = 1$, $P(0) = 0$, and $Q(X) \Phi_g(X) = P(X)$. -/
theorem isStrictlyProperRationalSeries_iff (g : ℕ → ℝ) :
    IsStrictlyProperRationalSeries g ↔
      ∃ P Q : Polynomial ℝ,
        Q.coeff 0 = 1 ∧ P.coeff 0 = 0 ∧
          (Q : PowerSeries ℝ) * generatingSeries g = (P : PowerSeries ℝ) := by
  constructor
  · rintro ⟨hg0, P, Q, hQ0, heq⟩
    refine ⟨P, Q, hQ0, ?_, heq⟩
    have h0 := congrArg (PowerSeries.constantCoeff) heq
    simpa [hQ0, hg0] using h0.symm
  · rintro ⟨P, Q, hQ0, hP0, heq⟩
    refine ⟨?_, P, Q, hQ0, heq⟩
    have h0 := congrArg (PowerSeries.constantCoeff) heq
    simpa [hQ0, hP0] using h0

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  change Polynomial.lcoeff ℝ n (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.lcoeff ℝ n (f i)
  exact map_sum (Polynomial.lcoeff ℝ n) f s

private lemma coeff_one_add_sum_mul_generatingSeries {m : ℕ} (a : Fin m → ℝ) (g : ℕ → ℝ)
    (t : ℕ) :
    PowerSeries.coeff (t + m + 1)
        (((1 + ∑ k : Fin m, Polynomial.C (a k) * Polynomial.X ^ (m - k.val) : Polynomial ℝ) :
          PowerSeries ℝ) * generatingSeries g) =
      g (t + m + 1) + ∑ k : Fin m, a k * g (t + k.val + 1) := by
  have hcoe : ((1 + ∑ k : Fin m, Polynomial.C (a k) * Polynomial.X ^ (m - k.val) : Polynomial ℝ) :
        PowerSeries ℝ) =
      1 + ∑ k : Fin m, PowerSeries.C (a k) * PowerSeries.X ^ (m - k.val) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_add, map_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  rw [hcoe, add_mul, one_mul, Finset.sum_mul, map_add, coeff_generatingSeries, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hidx : t + m + 1 = (t + k.val + 1) + (m - k.val) := by omega
  rw [mul_assoc, PowerSeries.coeff_C_mul, hidx, PowerSeries.coeff_X_pow_mul,
    coeff_generatingSeries]

/-- **Kronecker's Rationality Theorem**: a causal sequence $g : \mathbb{N} \to \mathbb{R}$ has
finite Hankel rank if and only if its formal generating series $\Phi_g(X) \in \mathbb{R}[[X]]$ is
rational. -/
theorem hasFiniteHankelRank_iff_isRationalGeneratingSeries (g : ℕ → ℝ) :
    HasFiniteHankelRank g ↔ IsRationalGeneratingSeries g := by
  rw [hasFiniteHankelRank_iff_exists_recurrence]
  constructor
  · rintro ⟨m, _, a, hrec⟩
    let Q : Polynomial ℝ := 1 + ∑ k : Fin m, Polynomial.C (a k) * Polynomial.X ^ (m - k.val)
    have hQ0 : Q.coeff 0 = 1 := by
      dsimp only [Q]
      rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero (M := ℕ), coeff_finset_sum]
      have hsum0 :
          (∑ k : Fin m, (Polynomial.C (a k) * Polynomial.X ^ (m - k.val)).coeff 0) =
            0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : (0 : ℕ) ≠ m - k.val := by omega
        simp [hne]
      rw [hsum0, add_zero]
    let Ψ : PowerSeries ℝ := (Q : PowerSeries ℝ) * generatingSeries g
    let P : Polynomial ℝ :=
      ∑ i ∈ Finset.range (m + 1), Polynomial.monomial i (PowerSeries.coeff i Ψ)
    refine ⟨P, Q, hQ0, ?_⟩
    ext n
    rw [Polynomial.coeff_coe]
    dsimp only [P]
    rw [coeff_finset_sum]
    by_cases hn : n < m + 1
    · rw [Finset.sum_eq_single n]
      · rw [Polynomial.coeff_monomial]
        simp [Ψ]
      · intro i _ hin
        rw [Polynomial.coeff_monomial]
        simp [hin]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hn) hmem
    · have hsum0 :
          (∑ i ∈ Finset.range (m + 1),
            (Polynomial.monomial i (PowerSeries.coeff i Ψ)).coeff n) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Polynomial.coeff_monomial]
        have hne : i ≠ n := by
          have hi_lt : i < m + 1 := Finset.mem_range.mp hi
          omega
        simp [hne]
      rw [hsum0]
      have hdecomp : n = (n - m - 1) + m + 1 := by omega
      dsimp only [Q]
      rw [hdecomp, coeff_one_add_sum_mul_generatingSeries, hrec (n - m - 1)]
  · rintro ⟨P, Q, hQ0, heq⟩
    let m : ℕ := max P.natDegree Q.natDegree + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    let a : Fin m → ℝ := fun k ↦ Q.coeff (m - k.val)
    have hQ_eq : Q = 1 + ∑ k : Fin m, Polynomial.C (a k) * Polynomial.X ^ (m - k.val) := by
      ext n
      rw [Polynomial.coeff_add, Polynomial.coeff_one, coeff_finset_sum]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp only [↓reduceIte, hQ0]
        have hsum0 :
            (∑ k : Fin m, (Polynomial.C (a k) * Polynomial.X ^ (m - k.val)).coeff 0) =
              0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have hne : (0 : ℕ) ≠ m - k.val := by omega
          simp [hne]
        rw [hsum0, add_zero]
      · have hn0 : n ≠ 0 := hn_pos.ne'
        simp only [hn0, ↓reduceIte, zero_add]
        by_cases hnm : n ≤ m
        · let k₀ : Fin m := ⟨m - n, by omega⟩
          rw [Finset.sum_eq_single k₀]
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            have hk₀ : m - k₀.val = n := by dsimp [k₀]; omega
            simp [a, hk₀]
          · intro k _ hk
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            have hne : n ≠ m - k.val := by
              intro h
              apply hk
              ext
              dsimp [k₀]
              omega
            simp [hne]
          · intro hmem
            exact absurd (Finset.mem_univ k₀) hmem
        · have hQ_zero : Q.coeff n = 0 := by
            refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
            have hle : Q.natDegree < m := Nat.lt_succ_of_le (le_max_right _ _)
            omega
          rw [hQ_zero]
          symm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have hne : n ≠ m - k.val := by omega
          simp [hne]
    refine ⟨m, hm_pos, a, fun t ↦ ?_⟩
    have hcoeff := congrArg (PowerSeries.coeff (t + m + 1)) heq
    rw [hQ_eq, coeff_one_add_sum_mul_generatingSeries, Polynomial.coeff_coe] at hcoeff
    have hP_zero : P.coeff (t + m + 1) = 0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hle : P.natDegree < m := Nat.lt_succ_of_le (le_max_left _ _)
      omega
    rwa [hP_zero] at hcoeff

/-- The zero sequence has finite Hankel rank. -/
theorem HasFiniteHankelRank.zero : HasFiniteHankelRank 0 := by
  rw [hasFiniteHankelRank_iff_isRationalGeneratingSeries]
  exact ⟨0, 1, (AddMonoidAlgebra.coeff_one_zero (M := ℕ)), by simp⟩

/-- Scalar multiples of finite-Hankel-rank sequences have finite Hankel rank. -/
theorem HasFiniteHankelRank.smul {g : ℕ → ℝ} (hg : HasFiniteHankelRank g) (c : ℝ) :
    HasFiniteHankelRank (c • g) := by
  rw [hasFiniteHankelRank_iff_isRationalGeneratingSeries] at hg ⊢
  obtain ⟨P, Q, hQ0, heq⟩ := hg
  refine ⟨c • P, Q, hQ0, ?_⟩
  rw [generatingSeries_smul, mul_smul_comm, heq, Polynomial.coe_smul]

/-- Sums of finite-Hankel-rank sequences have finite Hankel rank. -/
theorem HasFiniteHankelRank.add {g₁ g₂ : ℕ → ℝ} (h₁ : HasFiniteHankelRank g₁)
    (h₂ : HasFiniteHankelRank g₂) : HasFiniteHankelRank (g₁ + g₂) := by
  rw [hasFiniteHankelRank_iff_isRationalGeneratingSeries] at h₁ h₂ ⊢
  obtain ⟨P₁, Q₁, hQ₁, heq₁⟩ := h₁
  obtain ⟨P₂, Q₂, hQ₂, heq₂⟩ := h₂
  refine ⟨Q₂ * P₁ + Q₁ * P₂, Q₁ * Q₂, ?_, ?_⟩
  · rw [Polynomial.mul_coeff_zero, hQ₁, hQ₂, mul_one]
  · rw [generatingSeries_add, mul_add, Polynomial.coe_mul, Polynomial.coe_add,
      Polynomial.coe_mul, Polynomial.coe_mul]
    calc
      (Q₁ : PowerSeries ℝ) * (Q₂ : PowerSeries ℝ) * generatingSeries g₁ +
          (Q₁ : PowerSeries ℝ) * (Q₂ : PowerSeries ℝ) * generatingSeries g₂
        = (Q₂ : PowerSeries ℝ) * ((Q₁ : PowerSeries ℝ) * generatingSeries g₁) +
            (Q₁ : PowerSeries ℝ) * ((Q₂ : PowerSeries ℝ) * generatingSeries g₂) := by ring
      _ = (Q₂ : PowerSeries ℝ) * (P₁ : PowerSeries ℝ) +
            (Q₁ : PowerSeries ℝ) * (P₂ : PowerSeries ℝ) := by rw [heq₁, heq₂]

/-- Negation preserves finite Hankel rank. -/
theorem HasFiniteHankelRank.neg {g : ℕ → ℝ} (hg : HasFiniteHankelRank g) :
    HasFiniteHankelRank (-g) := by
  have heq : (-g : ℕ → ℝ) = (-1 : ℝ) • g := by ext t; simp
  rw [heq]
  exact hg.smul (-1)

/-- Pointwise differences of finite-Hankel-rank sequences have finite Hankel rank. -/
theorem HasFiniteHankelRank.sub {g₁ g₂ : ℕ → ℝ} (h₁ : HasFiniteHankelRank g₁)
    (h₂ : HasFiniteHankelRank g₂) : HasFiniteHankelRank (g₁ - g₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Finite sums of finite-Hankel-rank sequences have finite Hankel rank. -/
theorem HasFiniteHankelRank.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, HasFiniteHankelRank (f i)) :
    HasFiniteHankelRank (fun t ↦ ∑ i ∈ s, f i t) := by
  induction s using Finset.cons_induction with
  | empty => exact HasFiniteHankelRank.zero
  | cons a s ha ih =>
    have hcons : (fun t ↦ ∑ i ∈ s.cons a ha, f i t) = f a + fun t ↦ ∑ i ∈ s, f i t := by
      funext t
      exact Finset.sum_cons ha
    rw [hcons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Every pure geometric sequence $t \mapsto r^t$ ($r \in \mathbb{R}$) has finite Hankel rank. -/
theorem hasFiniteHankelRank_pow (r : ℝ) :
    HasFiniteHankelRank (fun t : ℕ ↦ r ^ t) := by
  rw [hasFiniteHankelRank_iff_exists_recurrence]
  refine ⟨1, Nat.one_pos, fun _ ↦ -r, fun t ↦ ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, Finset.sum_singleton,
    pow_succ]
  ring

/-- Every eventually zero (FIR) sequence has finite Hankel rank. -/
theorem hasFiniteHankelRank_of_eventually_zero {g : ℕ → ℝ}
    (hev : ∃ N : ℕ, ∀ t ≥ N, g t = 0) :
    HasFiniteHankelRank g := by
  obtain ⟨N, hN⟩ := hev
  rw [hasFiniteHankelRank_iff_exists_recurrence]
  refine ⟨max 1 N, lt_of_lt_of_le Nat.one_pos (le_max_left 1 N), 0, fun t ↦ ?_⟩
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact hN (t + max 1 N + 1) (by omega)

/-! ### Part 2: Minimal Realization Spectral Radius, Exponential Decay, and Dominant Pole -/

private def matL1 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |M i j|

private def vecL1 {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |v i|

private lemma matL1_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matL1 M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma vecL1_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecL1 v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_entry_le_matL1 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ matL1 M := by
  have h1 : |M i j| ≤ ∑ l : Fin n, |M i l| :=
    Finset.single_le_sum (fun l _ ↦ abs_nonneg (M i l)) (Finset.mem_univ j)
  have h2 : ∑ l : Fin n, |M i l| ≤ matL1 M :=
    Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg (M k l))
      (Finset.mem_univ i)
  exact h1.trans h2

private lemma matL1_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matL1 (c • M) = |c| * matL1 M := by
  simp only [matL1, Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

private lemma matL1_mul_le {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    matL1 (M₁ * M₂) ≤ matL1 M₁ * matL1 M₂ := by
  calc
    matL1 (M₁ * M₂)
      = ∑ i : Fin n, ∑ j : Fin n, |∑ k : Fin n, M₁ i k * M₂ k j| := rfl
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, |M₁ i k| * |M₂ k j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
    _ = ∑ i : Fin n, ∑ k : Fin n, |M₁ i k| * ∑ j : Fin n, |M₂ k j| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i : Fin n, ∑ k : Fin n, |M₁ i k| * matL1 M₂ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Finset.single_le_sum
          (fun k' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (M₂ k' j)) (Finset.mem_univ k)
    _ = matL1 M₁ * matL1 M₂ := by
        simp only [matL1, ← Finset.sum_mul]

private lemma abs_dot_mulVec_le {n : ℕ} (c : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) :
    |c ⬝ᵥ (M *ᵥ b)| ≤ vecL1 c * matL1 M * vecL1 b := by
  have hmv : vecL1 (M *ᵥ b) ≤ matL1 M * vecL1 b := by
    calc
      vecL1 (M *ᵥ b)
        = ∑ i : Fin n, |∑ j : Fin n, M i j * b j| := rfl
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| * |b j| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| * vecL1 b := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun l _ ↦ abs_nonneg (b l)) (Finset.mem_univ j))
            (abs_nonneg _)
      _ = matL1 M * vecL1 b := by simp only [matL1, ← Finset.sum_mul]
  have hdot : |c ⬝ᵥ (M *ᵥ b)| ≤ vecL1 c * vecL1 (M *ᵥ b) := by
    calc
      |c ⬝ᵥ (M *ᵥ b)|
        ≤ ∑ i : Fin n, |c i| * |(M *ᵥ b) i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)
      _ ≤ ∑ i : Fin n, |c i| * vecL1 (M *ᵥ b) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun l ↦ |(M *ᵥ b) l|)
              (fun l _ ↦ abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
      _ = vecL1 c * vecL1 (M *ᵥ b) := by simp only [vecL1, ← Finset.sum_mul]
  exact hdot.trans
    ((mul_le_mul_of_nonneg_left hmv (vecL1_nonneg c)).trans_eq (mul_assoc _ _ _).symm)

private lemma one_sub_mul_le_pow {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    calc
      1 - ((k + 1 : ℕ) : ℝ) * x
        = (1 - (k : ℝ) * x) * (1 - x) - (k : ℝ) * x ^ 2 := by push_cast; ring
      _ ≤ (1 - (k : ℝ) * x) * (1 - x) :=
          sub_le_self _ (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x))
      _ ≤ (1 - x) ^ k * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (k + 1) := (pow_succ (1 - x) k).symm

/-- **Minimal-realization observability/controllability decay transfer**: if
`S : LinearStateSpace n` is minimal, $\rho > 0$, and $g_t^{(S)} / \rho^t \to 0$ as $t \to \infty$,
then the scaled state matrix powers $((\rho^{-1} A)^t)_{i,j}$ converge to $0$ entrywise. -/
theorem tendsto_smul_pow_of_isMinimal_of_tendsto {n : ℕ} (S : LinearStateSpace n)
    (hmin : IsMinimal S) {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Filter.Tendsto (fun t : ℕ ↦ S.impulseResponse t / ρ ^ t) Filter.atTop (nhds 0)) :
    ∀ i j : Fin n, Filter.Tendsto (fun t : ℕ ↦ ((ρ⁻¹ • S.A) ^ t) i j) Filter.atTop (nhds 0) := by
  obtain ⟨hctrl_S, hobs_S⟩ := (isMinimal_iff S).mp hmin
  let B : Matrix (Fin n) (Fin n) ℝ := ρ⁻¹ • S.A
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hB_pow : ∀ m : ℕ, B ^ m = (ρ ^ m)⁻¹ • S.A ^ m := fun m ↦ by
    rw [smul_pow, inv_pow]
  have hspan_B : Submodule.span ℝ (Set.range fun k : Fin n ↦ (B ^ k.val) *ᵥ S.b) = ⊤ := by
    have hctrl := (isControllable_iff_span_fin S).mp hctrl_S
    rw [eq_top_iff, ← hctrl, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    have hrel : (S.A ^ k.val) *ᵥ S.b = (ρ ^ k.val) • ((B ^ k.val) *ᵥ S.b) := by
      rw [hB_pow k.val, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ (pow_ne_zero k.val hρ_ne),
        one_smul]
    rw [hrel]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hout_lim : ∀ (x : Fin n → ℝ) (i : Fin n),
      Filter.Tendsto (fun t : ℕ ↦ S.c ⬝ᵥ ((B ^ i.val) *ᵥ ((B ^ t) *ᵥ x)))
        Filter.atTop (nhds 0) := by
    intro x
    have hx_mem : x ∈ Submodule.span ℝ (Set.range fun k : Fin n ↦ (B ^ k.val) *ᵥ S.b) := by
      rw [hspan_B]
      trivial
    refine Submodule.span_induction (p := fun y _ ↦ ∀ i : Fin n,
      Filter.Tendsto (fun t : ℕ ↦ S.c ⬝ᵥ ((B ^ i.val) *ᵥ ((B ^ t) *ᵥ y)))
        Filter.atTop (nhds 0)) ?_ ?_ ?_ ?_ hx_mem
    · rintro _ ⟨k, rfl⟩ i
      have hshift : Filter.Tendsto
          (fun t : ℕ ↦ ρ * (S.impulseResponse (t + (i.val + k.val + 1)) /
            ρ ^ (t + (i.val + k.val + 1)))) Filter.atTop (nhds 0) := by
        simpa using (hlim.comp (Filter.tendsto_add_atTop_nat (i.val + k.val + 1))).const_mul ρ
      refine hshift.congr fun t ↦ ?_
      have hexp : t + (i.val + k.val + 1) = (i.val + t + k.val) + 1 := by omega
      rw [hexp, LinearStateSpace.impulseResponse_succ, pow_succ,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_add, ← pow_add, hB_pow,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hpow_ne : ρ ^ (i.val + t + k.val) ≠ 0 := pow_ne_zero _ hρ_ne
      field_simp
    · intro i
      simp
    · intro y₁ y₂ _ _ hy₁ hy₂ i
      simpa [Matrix.mulVec_add, dotProduct_add] using (hy₁ i).add (hy₂ i)
    · intro c y _ hy i
      simpa [Matrix.mulVec_smul, dotProduct_smul] using (hy i).const_mul c
  let Omat : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i l ↦ ∑ m : Fin n, S.c m * (B ^ i.val) m l
  have hOmat_apply : ∀ (y : Fin n → ℝ) (i : Fin n),
      (Omat *ᵥ y) i = S.c ⬝ᵥ ((B ^ i.val) *ᵥ y) := fun y i ↦ by
    simp only [Omat, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hOmat_inj : Function.Injective Omat.mulVec := by
    intro y₁ y₂ hy
    have hdiff : Omat *ᵥ (y₁ - y₂) = 0 := by
      rw [Matrix.mulVec_sub, hy, sub_self]
    have hzero : y₁ - y₂ = 0 := by
      refine (isObservable_iff_forall_lt S).mp hobs_S (y₁ - y₂) fun i hi ↦ ?_
      have hi_row := congrFun hdiff ⟨i, hi⟩
      rw [Pi.zero_apply, hOmat_apply] at hi_row
      rw [hB_pow i, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hi_row
      exact (mul_eq_zero.mp hi_row).resolve_left (inv_ne_zero (pow_ne_zero i hρ_ne))
    exact sub_eq_zero.mp hzero
  have hOmat_unit : IsUnit Omat := Matrix.mulVec_injective_iff_isUnit.mp hOmat_inj
  have hOinvO : Omat⁻¹ * Omat = 1 :=
    Matrix.nonsing_inv_mul Omat ((Matrix.isUnit_iff_isUnit_det Omat).mp hOmat_unit)
  intro i j
  have hrepr : ∀ t : ℕ,
      (B ^ t) i j =
        ∑ k : Fin n, Omat⁻¹ i k * S.c ⬝ᵥ ((B ^ k.val) *ᵥ ((B ^ t) *ᵥ Pi.single j 1)) := by
    intro t
    let y : Fin n → ℝ := (B ^ t) *ᵥ Pi.single j 1
    have hyj : y i = (B ^ t) i j := by
      simp [y]
    have hy_inv : y = Omat⁻¹ *ᵥ (Omat *ᵥ y) := by
      rw [Matrix.mulVec_mulVec, hOinvO, Matrix.one_mulVec]
    rw [← hyj, hy_inv, Matrix.mulVec_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      change Omat⁻¹ i k * (Omat *ᵥ y) k = Omat⁻¹ i k * S.c ⬝ᵥ ((B ^ k.val) *ᵥ y)
      rw [hOmat_apply]
  refine (?_ : Filter.Tendsto
      (fun t : ℕ ↦ ∑ k : Fin n, Omat⁻¹ i k * S.c ⬝ᵥ ((B ^ k.val) *ᵥ ((B ^ t) *ᵥ Pi.single j 1)))
      Filter.atTop (nhds 0)).congr fun t ↦ (hrepr t).symm
  have hzero_sum : (0 : ℝ) = ∑ _k : Fin n, (0 : ℝ) := by simp
  rw [hzero_sum]
  exact tendsto_finsetSum Finset.univ fun k _ ↦ by
    simpa using (hout_lim (Pi.single j 1) k).const_mul (Omat⁻¹ i k)

/-- **Strict geometric contraction for minimal realizations**: if `S : LinearStateSpace n` is
minimal, $\rho > 0$, and $g_t^{(S)} / \rho^t \to 0$, then there exists $q \in (0, 1)$ such that
$(((q \rho)^{-1} A)^t)_{i,j} \to 0$ entrywise as $t \to \infty$. -/
theorem tendsto_pow_div_of_isMinimal_of_tendsto {n : ℕ} (S : LinearStateSpace n)
    (hmin : IsMinimal S) {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Filter.Tendsto (fun t : ℕ ↦ S.impulseResponse t / ρ ^ t) Filter.atTop (nhds 0)) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ i j : Fin n,
        Filter.Tendsto (fun t : ℕ ↦ (((q * ρ)⁻¹ • S.A) ^ t) i j) Filter.atTop (nhds 0) := by
  let B : Matrix (Fin n) (Fin n) ℝ := ρ⁻¹ • S.A
  have hB : ∀ i j : Fin n, Filter.Tendsto (fun t : ℕ ↦ (B ^ t) i j) Filter.atTop (nhds 0) :=
    tendsto_smul_pow_of_isMinimal_of_tendsto S hmin hρ hlim
  have hnormB : Filter.Tendsto (fun t : ℕ ↦ matL1 (B ^ t)) Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _i : Fin n, ∑ _j : Fin n, (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ by simpa using (hB i j).abs
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hnormB).2 (1 / 2) (by norm_num))
  let N₀ : ℕ := N₁ + 1
  have hN₀_pos : 0 < N₀ := Nat.succ_pos N₁
  have hBN₀ : matL1 (B ^ N₀) ≤ 1 / 2 := (hN₁ N₀ (Nat.le_succ N₁)).le
  let denom : ℝ := 2 * (N₀ : ℝ) + 1
  have hdenom_gt1 : 1 < denom := by
    dsimp [denom]
    have h1 : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr hN₀_pos
    linarith
  have hdenom_pos : 0 < denom := zero_lt_one.trans hdenom_gt1
  let q : ℝ := 1 - 1 / denom
  have hq_pos : 0 < q := by
    dsimp [q]
    have hlt : 1 / denom < 1 := (div_lt_one hdenom_pos).mpr hdenom_gt1
    linarith
  have hq_lt1 : q < 1 := by
    dsimp [q]
    linarith [div_pos zero_lt_one hdenom_pos]
  have hqN₀_gt : 1 / 2 < q ^ N₀ := by
    have hbern := one_sub_mul_le_pow ((div_le_one hdenom_pos).mpr hdenom_gt1.le) N₀
    have hgt : 1 / 2 < 1 - (N₀ : ℝ) * (1 / denom) := by
      dsimp [denom]
      have hne : 2 * (N₀ : ℝ) + 1 ≠ 0 := hdenom_pos.ne'
      field_simp
      linarith
    exact hgt.trans_le hbern
  let C : Matrix (Fin n) (Fin n) ℝ := (q * ρ)⁻¹ • S.A
  have hCB : C = q⁻¹ • B := by
    dsimp [C, B]
    rw [smul_smul, mul_inv]
  let θ : ℝ := matL1 (C ^ N₀)
  have hθ_nonneg : 0 ≤ θ := matL1_nonneg _
  have hθ_lt1 : θ < 1 := by
    dsimp [θ]
    rw [hCB, smul_pow, inv_pow, matL1_smul, abs_of_pos (inv_pos.mpr (pow_pos hq_pos N₀))]
    have hle : (q ^ N₀)⁻¹ * matL1 (B ^ N₀) ≤ (q ^ N₀)⁻¹ * (1 / 2) :=
      mul_le_mul_of_nonneg_left hBN₀ (inv_nonneg.mpr (pow_nonneg hq_pos.le N₀))
    have hlt : (q ^ N₀)⁻¹ * (1 / 2) < 1 := by
      rw [inv_mul_eq_div, div_lt_one (by linarith)]
      exact hqN₀_gt
    exact hle.trans_lt hlt
  have hpow_block : ∀ (m : ℕ) (R : Matrix (Fin n) (Fin n) ℝ),
      matL1 (((C ^ N₀) ^ m) * R) ≤ θ ^ m * matL1 R := by
    intro m
    induction m with
    | zero => intro R; simp
    | succ m ih =>
      intro R
      rw [pow_succ', Matrix.mul_assoc]
      calc
        matL1 (C ^ N₀ * ((C ^ N₀) ^ m * R))
          ≤ θ * matL1 ((C ^ N₀) ^ m * R) := matL1_mul_le (C ^ N₀) _
        _ ≤ θ * (θ ^ m * matL1 R) := mul_le_mul_of_nonneg_left (ih R) hθ_nonneg
        _ = θ ^ (m + 1) * matL1 R := by rw [← mul_assoc, ← pow_succ']
  let K_rem : ℝ := ∑ r ∈ Finset.range N₀, matL1 (C ^ r)
  have hrem_le : ∀ r < N₀, matL1 (C ^ r) ≤ K_rem := fun r hr ↦
    Finset.single_le_sum (fun k _ ↦ matL1_nonneg (C ^ k)) (Finset.mem_range.mpr hr)
  have hdiv_tendsto : Filter.Tendsto (fun t : ℕ ↦ t / N₀) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨M * N₀, fun t ht ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le hN₀_pos).mpr ht
  have hθ_lim : Filter.Tendsto (fun t : ℕ ↦ θ ^ (t / N₀) * K_rem) Filter.atTop (nhds 0) := by
    simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nonneg hθ_lt1).comp hdiv_tendsto).mul_const K_rem
  refine ⟨q, hq_pos, hq_lt1, fun i j ↦ ?_⟩
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hθ_lim)
  rw [Real.norm_eq_abs]
  have hdecomp : C ^ t = ((C ^ N₀) ^ (t / N₀)) * (C ^ (t % N₀)) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  calc
    |(C ^ t) i j|
      ≤ matL1 (C ^ t) := abs_entry_le_matL1 (C ^ t) i j
    _ = matL1 (((C ^ N₀) ^ (t / N₀)) * (C ^ (t % N₀))) := by rw [hdecomp]
    _ ≤ θ ^ (t / N₀) * matL1 (C ^ (t % N₀)) := hpow_block (t / N₀) (C ^ (t % N₀))
    _ ≤ θ ^ (t / N₀) * K_rem :=
        mul_le_mul_of_nonneg_left (hrem_le (t % N₀) (Nat.mod_lt t hN₀_pos))
          (pow_nonneg hθ_nonneg _)

/-- Integer-power convenience wrapper for `tendsto_pow_div_of_isMinimal_of_tendsto` using
$\rho^{-t} g_t^{(S)}$ (`ρ ^ (-(t : ℤ)) * S.impulseResponse t`). -/
theorem tendsto_pow_div_of_isMinimal_of_tendsto_zpow {n : ℕ} (S : LinearStateSpace n)
    (hmin : IsMinimal S) {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Filter.Tendsto (fun t : ℕ ↦ ρ ^ (-(t : ℤ)) * S.impulseResponse t)
      Filter.atTop (nhds 0)) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ i j : Fin n,
        Filter.Tendsto (fun t : ℕ ↦ (((q * ρ)⁻¹ • S.A) ^ t) i j) Filter.atTop (nhds 0) := by
  refine tendsto_pow_div_of_isMinimal_of_tendsto S hmin hρ (hlim.congr fun t ↦ ?_)
  rw [zpow_neg, zpow_natCast, inv_mul_eq_div]

private lemma impulse_succ_zero_of_shiftedHankelRank_zero {g : ℕ → ℝ}
    (h0 : shiftedHankelRank g = 0) (t : ℕ) : g (t + 1) = 0 := by
  have hle : ((truncShiftedHankelMatrix g (t + 1) 1).rank : ℕ∞) ≤ shiftedHankelRank g := by
    rw [shiftedHankelRank_def]
    exact le_iSup_of_le t
      (le_iSup (fun q : ℕ ↦ ((truncShiftedHankelMatrix g (t + 1) (q + 1)).rank : ℕ∞)) 0)
  rw [h0] at hle
  have hrank0 : (truncShiftedHankelMatrix g (t + 1) 1).rank = 0 :=
    Nat.le_zero.mp (Nat.cast_le.mp hle)
  have hrange : LinearMap.range (truncShiftedHankelMatrix g (t + 1) 1).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp
      ((truncShiftedHankelMatrix g (t + 1) 1).finrank_range_mulVecLin.trans hrank0)
  have hmv : (truncShiftedHankelMatrix g (t + 1) 1) *ᵥ (Pi.single 0 1) = 0 := by
    rw [← Submodule.mem_bot ℝ, ← hrange]
    exact ⟨Pi.single 0 1, rfl⟩
  simpa [Matrix.mulVec_single] using congrFun hmv ⟨t, Nat.lt_succ_self t⟩

/-- **Exponential decay of summable finite-Hankel-rank sequences**: if
$g : \mathbb{N} \to \mathbb{R}$ has finite Hankel rank and belongs to $\ell^1(\mathbb{N})$, then
there exist $r \in (0, 1)$ and $C \ge 0$ such that $|g_t| \le C r^t$ for all $t \in \mathbb{N}$
(and consequently $g_t / \rho^t \to 0$ for every $\rho > r$). -/
theorem exists_exponential_bound_of_hasFiniteHankelRank_of_memℓp {g : ℕ → ℝ}
    (hg : HasFiniteHankelRank g) (hl1 : Memℓp g 1) :
    ∃ (r C : ℝ), 0 < r ∧ r < 1 ∧ 0 ≤ C ∧ (∀ t : ℕ, |g t| ≤ C * r ^ t) ∧
      ∀ ρ : ℝ, r < ρ → Filter.Tendsto (fun t : ℕ ↦ g t / ρ ^ t) Filter.atTop (nhds 0) := by
  have htail_lim : ∀ {r C : ℝ}, 0 < r → 0 ≤ C → (∀ t : ℕ, |g t| ≤ C * r ^ t) →
      ∀ ρ : ℝ, r < ρ → Filter.Tendsto (fun t : ℕ ↦ g t / ρ ^ t) Filter.atTop (nhds 0) := by
    intro r C hr0 hC hbd ρ hρ
    have hρ0 : 0 < ρ := hr0.trans hρ
    have hgeom : Filter.Tendsto (fun t : ℕ ↦ C * (r / ρ) ^ t) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg hr0.le hρ0.le) ((div_lt_one hρ0).mpr hρ)).const_mul C
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hgeom)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hρ0 t), div_pow]
    calc
      |g t| / ρ ^ t
        ≤ (C * r ^ t) / ρ ^ t := div_le_div_of_nonneg_right (hbd t) (pow_nonneg hρ0.le t)
      _ = C * (r ^ t / ρ ^ t) := mul_div_assoc C _ _
  obtain ⟨k, hk, S, hS_imp, hk_min, _⟩ := exists_minimal_realization_of_hasFiniteHankelRank hg
  rcases hk_min with rfl | hmin
  · have hg_succ : ∀ t : ℕ, g (t + 1) = 0 :=
      impulse_succ_zero_of_shiftedHankelRank_zero hk.symm
    have hbd : ∀ t : ℕ, |g t| ≤ |g 0| * (1 / 2 : ℝ) ^ t := by
      intro t
      cases t with
      | zero => simp
      | succ t =>
        rw [hg_succ t, abs_zero]
        positivity
    exact ⟨1 / 2, |g 0|, by norm_num, by norm_num, abs_nonneg _, hbd,
      htail_lim (by norm_num) (abs_nonneg _) hbd⟩
  · have hg_sum : Summable fun t : ℕ ↦ |g t| := by
      simpa [Real.norm_eq_abs] using
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp hl1
    have hg_zero : Filter.Tendsto (fun t : ℕ ↦ S.impulseResponse t / (1 : ℝ) ^ t)
        Filter.atTop (nhds 0) := by
      rw [hS_imp]
      simpa using tendsto_zero_iff_norm_tendsto_zero.mpr
        (by simpa [Real.norm_eq_abs] using hg_sum.tendsto_atTop_zero)
    obtain ⟨q, hq0, hq1, hq_lim⟩ :=
      tendsto_pow_div_of_isMinimal_of_tendsto S hmin zero_lt_one hg_zero
    simp only [mul_one] at hq_lim
    let B : Matrix (Fin (max 1 k)) (Fin (max 1 k)) ℝ := q⁻¹ • S.A
    have hnormB : Filter.Tendsto (fun t : ℕ ↦ matL1 (B ^ t)) Filter.atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∑ _i : Fin (max 1 k), ∑ _j : Fin (max 1 k), (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_finsetSum Finset.univ fun j _ ↦ by simpa using (hq_lim i j).abs
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hnormB).2 1 zero_lt_one)
    let M : ℝ := 1 + ∑ m ∈ Finset.range N, matL1 (B ^ m)
    have hM_nonneg : 0 ≤ M :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun m _ ↦ matL1_nonneg (B ^ m))
    have hB_le : ∀ t : ℕ, matL1 (B ^ t) ≤ M := fun t ↦ by
      by_cases ht : t < N
      · have hle : matL1 (B ^ t) ≤ ∑ m ∈ Finset.range N, matL1 (B ^ m) :=
          Finset.single_le_sum (fun m _ ↦ matL1_nonneg (B ^ m)) (Finset.mem_range.mpr ht)
        linarith
      · have hlt1 : matL1 (B ^ t) < 1 := hN t (Nat.not_lt.mp ht)
        have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range N, matL1 (B ^ m) :=
          Finset.sum_nonneg fun m _ ↦ matL1_nonneg (B ^ m)
        linarith
    let C₁ : ℝ := (vecL1 S.c * M * vecL1 S.b) / q
    let C : ℝ := max |g 0| C₁
    have hC_nonneg : 0 ≤ C := le_max_of_le_left (abs_nonneg _)
    have hbd : ∀ t : ℕ, |g t| ≤ C * q ^ t := by
      intro t
      cases t with
      | zero =>
        rw [pow_zero, mul_one]
        exact le_max_left |g 0| C₁
      | succ t =>
        rw [← hS_imp, LinearStateSpace.impulseResponse_succ]
        have hA_eq : S.A ^ t = (q ^ t) • B ^ t := by
          dsimp [B]
          rw [smul_pow, inv_pow, smul_smul, mul_inv_cancel₀ (pow_ne_zero t hq0.ne'), one_smul]
        rw [hA_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul,
          abs_of_pos (pow_pos hq0 t)]
        have hdot_le : |S.c ⬝ᵥ ((B ^ t) *ᵥ S.b)| ≤ vecL1 S.c * M * vecL1 S.b :=
          (abs_dot_mulVec_le S.c (B ^ t) S.b).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hB_le t) (vecL1_nonneg S.c)) (vecL1_nonneg S.b))
        calc
          q ^ t * |S.c ⬝ᵥ ((B ^ t) *ᵥ S.b)|
            ≤ q ^ t * (vecL1 S.c * M * vecL1 S.b) :=
              mul_le_mul_of_nonneg_left hdot_le (pow_nonneg hq0.le t)
          _ = C₁ * q ^ (t + 1) := by
              dsimp [C₁]
              rw [pow_succ]
              have hq_ne : q ≠ 0 := hq0.ne'
              field_simp
          _ ≤ C * q ^ (t + 1) :=
              mul_le_mul_of_nonneg_right (le_max_right |g 0| C₁) (pow_nonneg hq0.le (t + 1))
    exact ⟨q, C, hq0, hq1, hC_nonneg, hbd, htail_lim hq0 hC_nonneg hbd⟩

/-- **Asymptotic Simple Dominant-Pole Positive Realization Criterion**: if a coordinatewise
nonnegative finite-Hankel-rank sequence $g : \mathbb{N} \to \mathbb{R}$ satisfies
$\lim_{t \to \infty} g_t / \rho^t = a$ for some $\rho \in (0, 1)$ and $a > 0$, then $g$ is
internally positive. -/
theorem isInternallyPositive_of_hasFiniteHankelRank_tendsto_div {g : ℕ → ℝ}
    (hg : HasFiniteHankelRank g) (hnonneg : ∀ t : ℕ, 0 ≤ g t)
    {ρ a : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a)
    (hlim : Filter.Tendsto (fun t : ℕ ↦ g t / ρ ^ t) Filter.atTop (nhds a)) :
    IsInternallyPositive g := by
  let h : ℕ → ℝ := g - a • (fun t : ℕ ↦ ρ ^ t)
  have hh_fhr : HasFiniteHankelRank h := hg.sub ((hasFiniteHankelRank_pow ρ).smul a)
  have hh_lim : Filter.Tendsto (fun t : ℕ ↦ h t / ρ ^ t) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun t : ℕ ↦ g t / ρ ^ t - a) Filter.atTop (nhds (a - a)) :=
      hlim.sub tendsto_const_nhds
    rw [sub_self] at hsub
    refine hsub.congr fun t ↦ ?_
    dsimp [h]
    have hpow_ne : ρ ^ t ≠ 0 := pow_ne_zero t hρ0.ne'
    field_simp
  obtain ⟨r, hr, S, hS_imp, hr_min, _⟩ := exists_minimal_realization_of_hasFiniteHankelRank hh_fhr
  rcases hr_min with rfl | hmin
  · have hh_zero : ∀ t : ℕ, h (t + 1) = 0 :=
      impulse_succ_zero_of_shiftedHankelRank_zero hr.symm
    refine isInternallyPositive_of_dominantPole_realization hρ0 hρ1 ha
      (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 0 (fun i ↦ i.elim0) hnonneg fun t ↦ ?_
    have hgt : g (t + 1) = a * ρ ^ (t + 1) := by
      have h0 := hh_zero t
      dsimp [h] at h0
      linarith
    simp [hgt, dotProduct]
  · rw [← hS_imp] at hh_lim
    let B : Matrix (Fin (max 1 r)) (Fin (max 1 r)) ℝ := ρ⁻¹ • S.A
    have hB : ∀ i j, Filter.Tendsto (fun t : ℕ ↦ (B ^ t) i j) Filter.atTop (nhds 0) :=
      tendsto_smul_pow_of_isMinimal_of_tendsto S hmin hρ0 hh_lim
    refine isInternallyPositive_of_dominantPole_realization hρ0 hρ1 ha B S.b (ρ⁻¹ • S.c) hB
      hnonneg fun t ↦ ?_
    have hht : h (t + 1) = S.c ⬝ᵥ ((S.A ^ t) *ᵥ S.b) := by
      rw [← hS_imp, LinearStateSpace.impulseResponse_succ]
    have hA_eq : S.A ^ t = (ρ ^ t) • B ^ t := by
      dsimp [B]
      rw [smul_pow, inv_pow, smul_smul, mul_inv_cancel₀ (pow_ne_zero t hρ0.ne'), one_smul]
    have hterm : ρ ^ (t + 1) * ((ρ⁻¹ • S.c) ⬝ᵥ ((B ^ t) *ᵥ S.b)) = h (t + 1) := by
      rw [hht, hA_eq, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, pow_succ]
      have hρ_ne : ρ ≠ 0 := hρ0.ne'
      field_simp
    rw [hterm]
    dsimp [h]
    ring

/-- Subadditivity power inequality $\rho^p + (1 - \rho)^p \le 1$ for $\rho \in [0, 1]$ and
$p \ge 1$. -/
theorem rpow_add_one_sub_rpow_le_one {ρ p : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hp : 1 ≤ p) :
    ρ ^ p + (1 - ρ) ^ p ≤ 1 := by
  have h1 : ρ ^ p ≤ ρ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hρ0 hρ1 zero_le_one hp
  have h2 : (1 - ρ) ^ p ≤ 1 - ρ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.mpr hρ1) (sub_le_self 1 hρ0)
      zero_le_one hp
  linarith

/-- **$\ell^p$ Density of Simple Dominant-Pole Systems in $\mathcal{P}$**: for every internally
positive impulse response $g$, exponent $1 \le p \le \infty$, and tolerance $\varepsilon > 0$,
there exist $\rho \in (0, 1)$ and $a > 0$ such that the perturbed sequence
$g_\varepsilon(t) = g_t + a \rho^t$ has finite Hankel rank, satisfies $g_\varepsilon(t) / \rho^t
\to a$, is internally positive, and approximates $g$ within $\varepsilon$ in
$\ell^p(\mathbb{N})$. -/
theorem exists_dominantPole_approx_of_isInternallyPositive {g : ℕ → ℝ}
    (hg : IsInternallyPositive g) {p : ℝ≥0∞} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ a : ℝ), 0 < ρ ∧ ρ < 1 ∧ 0 < a ∧
      HasFiniteHankelRank (fun t : ℕ ↦ g t + a * ρ ^ t) ∧
      (∀ t : ℕ, 0 ≤ g t + a * ρ ^ t) ∧
      Filter.Tendsto (fun t : ℕ ↦ (g t + a * ρ ^ t) / ρ ^ t) Filter.atTop (nhds a) ∧
      IsInternallyPositive (fun t : ℕ ↦ g t + a * ρ ^ t) ∧
      ∃ (hg_p : Memℓp g p) (hgeps_p : Memℓp (fun t : ℕ ↦ g t + a * ρ ^ t) p),
        ‖(⟨fun t : ℕ ↦ g t + a * ρ ^ t, hgeps_p⟩ : lp (fun _ : ℕ ↦ ℝ) p) - ⟨g, hg_p⟩‖ < ε := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨r, _, hr0, hr1, _, _, hr_lim⟩ :=
    exists_exponential_bound_of_hasFiniteHankelRank_of_memℓp hg.hasFiniteHankelRank hg.mem_l1
  let ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hr_lt_ρ : r < ρ := by dsimp [ρ]; linarith
  have hg_div_lim : Filter.Tendsto (fun t : ℕ ↦ g t / ρ ^ t) Filter.atTop (nhds 0) :=
    hr_lim ρ hr_lt_ρ
  have hgeom_l1 : Memℓp (fun t : ℕ ↦ ρ ^ t) 1 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simpa [Real.norm_eq_abs, abs_of_pos (pow_pos hρ0 _)] using
      summable_geometric_of_lt_one hρ0.le hρ1
  have hgeom_lp : Memℓp (fun t : ℕ ↦ ρ ^ t) p := hgeom_l1.of_exponent_ge hp
  have hg_lp : Memℓp g p := hg.mem_l1.of_exponent_ge hp
  let u : lp (fun _ : ℕ ↦ ℝ) p := ⟨fun t : ℕ ↦ ρ ^ t, hgeom_lp⟩
  let a : ℝ := ε / (2 * (‖u‖ + 1))
  have ha_pos : 0 < a := div_pos hε (mul_pos zero_lt_two (add_pos_of_nonneg_of_pos (norm_nonneg u)
    zero_lt_one))
  have hfhr : HasFiniteHankelRank (fun t : ℕ ↦ g t + a * ρ ^ t) :=
    hg.hasFiniteHankelRank.add ((hasFiniteHankelRank_pow ρ).smul a)
  have hnonneg : ∀ t : ℕ, 0 ≤ g t + a * ρ ^ t := fun t ↦
    add_nonneg (hg.nonneg t) (mul_nonneg ha_pos.le (pow_nonneg hρ0.le t))
  have hlim_geps :
      Filter.Tendsto (fun t : ℕ ↦ (g t + a * ρ ^ t) / ρ ^ t) Filter.atTop (nhds a) := by
    have hadd : Filter.Tendsto (fun t : ℕ ↦ g t / ρ ^ t + a) Filter.atTop (nhds (0 + a)) :=
      hg_div_lim.add tendsto_const_nhds
    rw [zero_add] at hadd
    refine hadd.congr fun t ↦ ?_
    have hpow_ne : ρ ^ t ≠ 0 := pow_ne_zero t hρ0.ne'
    field_simp
  have hpos_geps : IsInternallyPositive (fun t : ℕ ↦ g t + a * ρ ^ t) :=
    isInternallyPositive_of_hasFiniteHankelRank_tendsto_div hfhr hnonneg hρ0 hρ1 ha_pos hlim_geps
  have hgeps_lp : Memℓp (fun t : ℕ ↦ g t + a * ρ ^ t) p := hg_lp.add (hgeom_lp.const_smul a)
  refine ⟨ρ, a, hρ0, hρ1, ha_pos, hfhr, hnonneg, hlim_geps, hpos_geps, hg_lp, hgeps_lp, ?_⟩
  have hdiff_eq :
      (⟨fun t : ℕ ↦ g t + a * ρ ^ t, hgeps_lp⟩ : lp (fun _ : ℕ ↦ ℝ) p) - ⟨g, hg_lp⟩ = a • u := by
    ext t
    change (g t + a * ρ ^ t) - g t = a * ρ ^ t
    ring
  rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos]
  have hle : a * ‖u‖ ≤ ε / 2 := by
    calc
      a * ‖u‖
        ≤ a * (‖u‖ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha_pos.le
      _ = ε / 2 := by
          dsimp [a]
          have hne : ‖u‖ + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (norm_nonneg u) zero_lt_one).ne'
          field_simp
  linarith

/-! ### Zero Spectral Radius and Nilpotent Minimal Realizations -/

private lemma eq_X_pow_of_monic_forall_isRoot_zero :
    ∀ (d : ℕ) (p : Polynomial ℂ),
      p.Monic → p.natDegree = d → (∀ μ : ℂ, p.IsRoot μ → μ = 0) → p = Polynomial.X ^ d
  | 0, p, hp, hd, _ => by
      rw [Polynomial.eq_one_of_monic_natDegree_zero hp hd, pow_zero]
  | d + 1, p, hp, hd, hroots => by
      have hdeg_ne : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp.ne_zero, hd]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root p hdeg_ne
      have hμ0 : μ = 0 := hroots μ hμ
      rw [hμ0] at hμ
      have hdvd : Polynomial.X ∣ p := by
        simpa using Polynomial.dvd_iff_isRoot.mpr hμ
      obtain ⟨q, hq_eq⟩ := hdvd
      have hq_ne : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hq_eq
        exact hp.ne_zero hq_eq
      have hq_monic : q.Monic := by
        have hlead : (Polynomial.X * q).leadingCoeff = 1 := hq_eq ▸ hp
        rwa [Polynomial.leadingCoeff_mul, Polynomial.monic_X.leadingCoeff, one_mul] at hlead
      have hq_deg : q.natDegree = d := by
        have hmul_deg : (Polynomial.X * q).natDegree = d + 1 := hq_eq ▸ hd
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq_ne,
          Polynomial.natDegree_X] at hmul_deg
        omega
      have hq_roots : ∀ ν : ℂ, q.IsRoot ν → ν = 0 := fun ν hν ↦
        hroots ν (by rw [Polynomial.IsRoot.def, hq_eq, Polynomial.eval_mul, hν, mul_zero])
      rw [hq_eq, eq_X_pow_of_monic_forall_isRoot_zero d q hq_monic hq_deg hq_roots, pow_succ']

/-- If $((r^{-1} A)^t)_{i,j} \to 0$ for every $r > 0$, then $A^n = 0$. -/
theorem isNilpotent_of_tendsto_div_all_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ r : ℝ, 0 < r →
      ∀ i j : Fin n, Filter.Tendsto (fun t : ℕ ↦ ((r⁻¹ • A) ^ t) i j) Filter.atTop (nhds 0)) :
    A ^ n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · ext i
    exact i.elim0
  · let AC : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
    have hmap_A_pow : ∀ t : ℕ, (A ^ t).map (algebraMap ℝ ℂ) = AC ^ t := by
      intro t
      induction t with
      | zero =>
        ext i j
        simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
        split_ifs <;> simp
      | succ t ih =>
        ext i j
        simp only [pow_succ, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, ← ih, AC]
    have hroots : ∀ μ : ℂ, AC.charpoly.IsRoot μ → μ = 0 := by
      intro μ hμ_root
      by_contra hμ_ne
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hμ_root
      have hnot_unit : ¬ IsUnit (Matrix.scalar (Fin n) μ - AC) := fun hu ↦
        ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hμ_root
      have hnot_inj : ¬ Function.Injective (Matrix.scalar (Fin n) μ - AC).mulVec :=
        fun hinj ↦ hnot_unit (Matrix.mulVec_injective_iff_isUnit.mp hinj)
      rw [Function.Injective] at hnot_inj
      push Not at hnot_inj
      obtain ⟨v₁, v₂, hv_eq, hv_ne⟩ := hnot_inj
      let v : Fin n → ℂ := v₁ - v₂
      have hv0 : v ≠ 0 := sub_ne_zero.mpr hv_ne
      have hsub_zero : (Matrix.scalar (Fin n) μ - AC) *ᵥ v = 0 := by
        dsimp only [v]
        rw [Matrix.mulVec_sub, hv_eq, sub_self]
      have heig : AC *ᵥ v = μ • v := by
        have h1 : (Matrix.scalar (Fin n) μ) *ᵥ v - AC *ᵥ v = 0 := by
          rwa [Matrix.sub_mulVec] at hsub_zero
        have h2 : (Matrix.scalar (Fin n) μ) *ᵥ v = μ • v := by
          ext i
          simp [Matrix.scalar_apply]
        exact (sub_eq_zero.mp h1).symm.trans h2
      have hpow_eig : ∀ t : ℕ, (AC ^ t) *ᵥ v = (μ ^ t) • v := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul,
            ← pow_succ]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
      let r : ℝ := ‖μ‖ / 2
      have hr_pos : 0 < r := div_pos (norm_pos_iff.mpr hμ_ne) zero_lt_two
      have hlim_coord : Filter.Tendsto
          (fun t : ℕ ↦ ∑ j : Fin n, (((r⁻¹ • A) ^ t) i₀ j : ℂ) * v j)
          Filter.atTop (nhds 0) := by
        have h0 : (0 : ℂ) = ∑ _j : Fin n, (0 : ℂ) := by simp
        rw [h0]
        refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
        have hofReal : Filter.Tendsto (fun t : ℕ ↦ (((r⁻¹ • A) ^ t) i₀ j : ℂ))
            Filter.atTop (nhds 0) := by
          have hc := (Complex.continuous_ofReal.tendsto 0).comp (h r hr_pos i₀ j)
          rwa [Complex.ofReal_zero] at hc
        simpa using hofReal.mul_const (v j)
      have hcoord_eq : ∀ t : ℕ,
          (∑ j : Fin n, (((r⁻¹ • A) ^ t) i₀ j : ℂ) * v j) = ((μ / (r : ℂ)) ^ t) * v i₀ := by
        intro t
        have hrow : (∑ j : Fin n, (((r⁻¹ • A) ^ t) i₀ j : ℂ) * v j) =
            ((r : ℂ)⁻¹ ^ t) * ((AC ^ t) *ᵥ v) i₀ := by
          rw [Matrix.mulVec_apply, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hentry : (((r⁻¹ • A) ^ t) i₀ j : ℂ) = ((r : ℂ)⁻¹ ^ t) * (AC ^ t) i₀ j := by
            rw [smul_pow, inv_pow, Matrix.smul_apply, smul_eq_mul, ← hmap_A_pow t]
            simp
          rw [hentry, Matrix.row_apply, mul_assoc]
        rw [hrow, hpow_eig t, Pi.smul_apply, smul_eq_mul, div_pow, div_eq_mul_inv, ← inv_pow]
        ring
      simp_rw [hcoord_eq] at hlim_coord
      have hnorm_lim : Filter.Tendsto
          (fun t : ℕ ↦ ‖((μ / (r : ℂ)) ^ t) * v i₀‖) Filter.atTop (nhds 0) := by
        simpa using hlim_coord.norm
      have hge : ∀ t : ℕ, ‖v i₀‖ ≤ ‖((μ / (r : ℂ)) ^ t) * v i₀‖ := by
        intro t
        rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        have htwo : ‖μ‖ / r = 2 := by
          dsimp [r]
          have hnorm_ne : ‖μ‖ ≠ 0 := norm_ne_zero_iff.mpr hμ_ne
          field_simp
        rw [htwo]
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have hle0 : ‖v i₀‖ ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hnorm_lim (Filter.Eventually.of_forall hge)
      exact hi₀ (norm_le_zero_iff.mp hle0)
    have hAC_deg : AC.charpoly.natDegree = n :=
      (Matrix.charpoly_natDegree_eq_dim AC).trans (Fintype.card_fin n)
    have hAC_char : AC.charpoly = Polynomial.X ^ n :=
      eq_X_pow_of_monic_forall_isRoot_zero n AC.charpoly (Matrix.charpoly_monic AC) hAC_deg hroots
    have hmap_char : A.charpoly.map (algebraMap ℝ ℂ) =
        (Polynomial.X ^ n : Polynomial ℝ).map (algebraMap ℝ ℂ) := by
      rw [← Matrix.charpoly_map, hAC_char, Polynomial.map_pow, Polynomial.map_X]
    have hA_char : A.charpoly = Polynomial.X ^ n :=
      Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective _) hmap_char
    have hch := Matrix.aeval_self_charpoly A
    rwa [hA_char, map_pow, Polynomial.aeval_X] at hch

/-- Characterization of matrix nilpotency over $\mathbb{R}$ by arbitrary-rate geometric decay:
$A \in \mathbb{R}^{n \times n}$ is nilpotent if and only if $((r^{-1} A)^t)_{i,j} \to 0$ for every
$r > 0$. -/
theorem isNilpotent_iff_tendsto_div_all_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsNilpotent A ↔
      ∀ r : ℝ, 0 < r →
        ∀ i j : Fin n,
          Filter.Tendsto (fun t : ℕ ↦ ((r⁻¹ • A) ^ t) i j) Filter.atTop (nhds 0) := by
  constructor
  · rintro ⟨k, hk⟩ r _ i j
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨k, fun t ht ↦ ?_⟩
    have hpow0 : A ^ t = 0 := by
      have hdecomp : t = k + (t - k) := (Nat.add_sub_of_le ht).symm
      rw [hdecomp, pow_add, hk, zero_mul]
    simp [smul_pow, hpow0]
  · intro h
    exact ⟨n, isNilpotent_of_tendsto_div_all_pos A h⟩

/-- For a minimal realization `S : LinearStateSpace n`, the impulse response vanishes eventually
(FIR) if and only if $S.A^n = 0$. -/
theorem eventually_zero_iff_pow_eq_zero_minimal {n : ℕ} (S : LinearStateSpace n)
    (hmin : IsMinimal S) :
    (∃ N : ℕ, ∀ t ≥ N, S.impulseResponse t = 0) ↔ S.A ^ n = 0 := by
  constructor
  · rintro ⟨N, hN⟩
    refine isNilpotent_of_tendsto_div_all_pos S.A fun r hr ↦ ?_
    refine tendsto_smul_pow_of_isMinimal_of_tendsto S hmin hr ?_
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨N, fun t ht ↦ ?_⟩
    simp [hN t ht]
  · intro hAn
    refine ⟨n + 1, fun t ht ↦ ?_⟩
    cases t with
    | zero => omega
    | succ m =>
      have hm : n ≤ m := by omega
      have hpow0 : S.A ^ m = 0 := by
        have hdecomp : m = n + (m - n) := (Nat.add_sub_of_le hm).symm
        rw [hdecomp, pow_add, hAn, zero_mul]
      simp [hpow0]

/-- **Nilpotent minimal-realization criterion for FIR systems**: for a minimal realization
`S : LinearStateSpace n`, the impulse response vanishes eventually if and only if $S.A$ is
nilpotent. -/
theorem eventually_zero_iff_isNilpotent_minimal {n : ℕ} (S : LinearStateSpace n)
    (hmin : IsMinimal S) :
    (∃ N : ℕ, ∀ t ≥ N, S.impulseResponse t = 0) ↔ IsNilpotent S.A := by
  rw [eventually_zero_iff_pow_eq_zero_minimal S hmin]
  refine ⟨fun h ↦ ⟨n, h⟩, fun hnil ↦ ?_⟩
  exact isNilpotent_of_tendsto_div_all_pos S.A ((isNilpotent_iff_tendsto_div_all_pos S.A).mp hnil)

/-- **Zero-spectral-radius characterization of FIR sequences**: a finite-Hankel-rank sequence
$g : \mathbb{N} \to \mathbb{R}$ vanishes eventually if and only if $g_t / r^t \to 0$ as
$t \to \infty$ for every $r > 0$. -/
theorem eventually_zero_iff_tendsto_div_all_pos_of_hasFiniteHankelRank {g : ℕ → ℝ}
    (hg : HasFiniteHankelRank g) :
    (∃ N : ℕ, ∀ t ≥ N, g t = 0) ↔
      ∀ r : ℝ, 0 < r → Filter.Tendsto (fun t : ℕ ↦ g t / r ^ t) Filter.atTop (nhds 0) := by
  constructor
  · rintro ⟨N, hN⟩ r _
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨N, fun t ht ↦ by simp [hN t ht]⟩
  · intro hall
    obtain ⟨k, hk, S, hS_imp, hk_min, _⟩ := exists_minimal_realization_of_hasFiniteHankelRank hg
    rcases hk_min with rfl | hmin
    · refine ⟨1, fun t ht ↦ ?_⟩
      cases t with
      | zero => omega
      | succ m => exact impulse_succ_zero_of_shiftedHankelRank_zero hk.symm m
    · rw [← hS_imp, eventually_zero_iff_pow_eq_zero_minimal S hmin]
      refine isNilpotent_of_tendsto_div_all_pos S.A fun r hr ↦ ?_
      refine tendsto_smul_pow_of_isMinimal_of_tendsto S hmin hr ?_
      rw [hS_imp]
      exact hall r hr

end PositiveSystem

namespace RKHS

/-! ### Part 3: Finite-Hankel-Rank Mercer Sequence Kernels -/

/-- A real sequence kernel $K : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ is a
**finite-Hankel-rank Mercer kernel** if it is a Mercer sequence kernel and every kernel section
$t \mapsto K(s, t)$ has finite Hankel rank. -/
def IsFiniteHankelRankKernel (K : ℕ → ℕ → ℝ) : Prop :=
  IsMercerKernel K ∧ ∀ s : ℕ, PositiveSystem.HasFiniteHankelRank (kernelSection K s)

/-- Definitional equality for `RKHS.IsFiniteHankelRankKernel`. -/
theorem isFiniteHankelRankKernel_def (K : ℕ → ℕ → ℝ) :
    IsFiniteHankelRankKernel K =
      (IsMercerKernel K ∧
        ∀ s : ℕ, PositiveSystem.HasFiniteHankelRank (kernelSection K s)) := by rfl

/-- Definitional equivalence for `RKHS.IsFiniteHankelRankKernel`. -/
@[simp, grind =]
lemma isFiniteHankelRankKernel_iff (K : ℕ → ℕ → ℝ) :
    IsFiniteHankelRankKernel K ↔
      IsMercerKernel K ∧
        ∀ s : ℕ, PositiveSystem.HasFiniteHankelRank (kernelSection K s) := by rfl

/-- Every finite-Hankel-rank Mercer kernel is a Mercer sequence kernel. -/
theorem IsFiniteHankelRankKernel.isMercerKernel {K : ℕ → ℕ → ℝ}
    (hK : IsFiniteHankelRankKernel K) : IsMercerKernel K :=
  hK.1

/-- Every section `kernelSection K s` of a finite-Hankel-rank Mercer kernel has finite Hankel
rank. -/
theorem IsFiniteHankelRankKernel.hasFiniteHankelRank_section {K : ℕ → ℕ → ℝ}
    (hK : IsFiniteHankelRankKernel K) (s : ℕ) :
    PositiveSystem.HasFiniteHankelRank (kernelSection K s) :=
  hK.2 s

/-- In any sequence RKHS `H` for a finite-Hankel-rank Mercer kernel `K`, every canonical
reproducing kernel element `seqKerFun H s` has finite Hankel rank. -/
theorem hasFiniteHankelRank_seqKerFun {K : ℕ → ℕ → ℝ} (hK : IsFiniteHankelRankKernel K)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hKH : IsSeqRKHS K H) (s : ℕ) :
    PositiveSystem.HasFiniteHankelRank (seqKerFun H s : ℕ → ℝ) := by
  have heq : (seqKerFun H s : ℕ → ℝ) = kernelSection K s := by
    funext t
    exact seqKerFun_apply hKH s t
  rw [heq]
  exact hK.hasFiniteHankelRank_section s

/-- A sequence kernel $K : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ is **finitely supported** if
there exists $N \in \mathbb{N}$ such that $K(s, t) = 0$ whenever $s \ge N$ or $t \ge N$. -/
def IsFinitelySupportedKernel (K : ℕ → ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ s t : ℕ, (N ≤ s ∨ N ≤ t) → K s t = 0

/-- Definitional equality for `RKHS.IsFinitelySupportedKernel`. -/
theorem isFinitelySupportedKernel_def (K : ℕ → ℕ → ℝ) :
    IsFinitelySupportedKernel K = (∃ N : ℕ, ∀ s t : ℕ, (N ≤ s ∨ N ≤ t) → K s t = 0) := by rfl

/-- Definitional equivalence for `RKHS.IsFinitelySupportedKernel`. -/
@[simp, grind =]
lemma isFinitelySupportedKernel_iff (K : ℕ → ℕ → ℝ) :
    IsFinitelySupportedKernel K ↔ ∃ N : ℕ, ∀ s t : ℕ, (N ≤ s ∨ N ≤ t) → K s t = 0 := by rfl

/-- Every finitely supported Mercer sequence kernel is a finite-Hankel-rank Mercer kernel. -/
theorem isFiniteHankelRankKernel_of_isFinitelySupported {K : ℕ → ℕ → ℝ}
    (hM : IsMercerKernel K) (hfin : IsFinitelySupportedKernel K) :
    IsFiniteHankelRankKernel K := by
  obtain ⟨N, hN⟩ := hfin
  refine ⟨hM, fun s ↦ PositiveSystem.hasFiniteHankelRank_of_eventually_zero ⟨N, fun t ht ↦ ?_⟩⟩
  simpa using hN s t (Or.inr ht)

/-- Every finitely supported sequence kernel is BIBO stable (`IsStableKernel`). -/
theorem isStableKernel_of_isFinitelySupported {K : ℕ → ℕ → ℝ}
    (hfin : IsFinitelySupportedKernel K) : IsStableKernel K := by
  obtain ⟨N, hN⟩ := hfin
  refine isStableKernel_of_summable_norm_row ⟨fun t ↦ ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := Finset.range N) fun s hs ↦ ?_
    rw [Finset.mem_range, not_lt] at hs
    simp [hN t s (Or.inr hs)]
  · refine summable_of_ne_finset_zero (s := Finset.range N) fun t ht ↦ ?_
    rw [Finset.mem_range, not_lt] at ht
    have hrow0 : ∀ s : ℕ, |K t s| = 0 := fun s ↦ by
      simp [hN t s (Or.inl ht)]
    simp [hrow0]

/-- Every section of the Tuned/Correlated kernel `tcKernel β` has finite Hankel rank. -/
theorem hasFiniteHankelRank_tcKernel_section (β : ℝ) (s : ℕ) :
    PositiveSystem.HasFiniteHankelRank (kernelSection (tcKernel β) s) := by
  rw [PositiveSystem.hasFiniteHankelRank_add_right _ s]
  have heq : (fun t : ℕ ↦ kernelSection (tcKernel β) s (t + s)) =
      (β ^ s) • fun t : ℕ ↦ β ^ t := by
    funext t
    simp [kernelSection_apply, tcKernel_apply, pow_add, mul_comm]
  rw [heq]
  exact (PositiveSystem.hasFiniteHankelRank_pow β).smul (β ^ s)

/-- The Tuned/Correlated kernel `tcKernel β` ($0 \le \beta \le 1$) is a finite-Hankel-rank Mercer
sequence kernel. -/
theorem isFiniteHankelRankKernel_tcKernel {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    IsFiniteHankelRankKernel (tcKernel β) :=
  ⟨isMercerKernel_tcKernel hβ0 hβ1, hasFiniteHankelRank_tcKernel_section β⟩

/-- Every section of the Diagonal/Correlated kernel `dcKernel β γ` ($\beta \ge 0$) has finite
Hankel rank. -/
theorem hasFiniteHankelRank_dcKernel_section {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) (s : ℕ) :
    PositiveSystem.HasFiniteHankelRank (kernelSection (dcKernel β γ) s) := by
  rw [PositiveSystem.hasFiniteHankelRank_add_right _ s]
  have heq : (fun t : ℕ ↦ kernelSection (dcKernel β γ) s (t + s)) =
      (β ^ s) • fun t : ℕ ↦ (Real.sqrt β * γ) ^ t := by
    funext t
    rw [kernelSection_apply, dcKernel_eq_sqrt_pow hβ γ s (t + s), Pi.smul_apply, smul_eq_mul]
    have habs : ((s : ℤ) - ((t + s : ℕ) : ℤ)).natAbs = t := by omega
    have hexp : s + (t + s) = 2 * s + t := by omega
    rw [habs, hexp, pow_add, pow_mul, Real.sq_sqrt hβ, mul_pow, mul_assoc]
  rw [heq]
  exact (PositiveSystem.hasFiniteHankelRank_pow (Real.sqrt β * γ)).smul (β ^ s)

/-- The Diagonal/Correlated kernel `dcKernel β γ` ($\beta \ge 0$, $|\gamma| \le 1$) is a
finite-Hankel-rank Mercer sequence kernel. -/
theorem isFiniteHankelRankKernel_dcKernel {β γ : ℝ} (hβ : 0 ≤ β) (hγ : |γ| ≤ 1) :
    IsFiniteHankelRankKernel (dcKernel β γ) :=
  ⟨isMercerKernel_dcKernel hβ hγ, hasFiniteHankelRank_dcKernel_section hβ γ⟩

/-- Every section of the second-order Stable Spline kernel `ssKernel β` has finite Hankel rank. -/
theorem hasFiniteHankelRank_ssKernel_section (β : ℝ) (s : ℕ) :
    PositiveSystem.HasFiniteHankelRank (kernelSection (ssKernel β) s) := by
  rw [PositiveSystem.hasFiniteHankelRank_add_right _ s]
  have heq : (fun t : ℕ ↦ kernelSection (ssKernel β) s (t + s)) =
      ((β ^ (3 * s) / 2) • fun t : ℕ ↦ (β ^ 2) ^ t) -
        ((β ^ (3 * s) / 6) • fun t : ℕ ↦ (β ^ 3) ^ t) := by
    funext t
    simp only [kernelSection_apply, ssKernel_apply, max_eq_right (Nat.le_add_left s t),
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : s + (t + s) + (t + s) = 3 * s + 2 * t := by omega
    have h2 : 3 * (t + s) = 3 * s + 3 * t := by omega
    rw [h1, h2, pow_add, pow_add, pow_mul, pow_mul]
    ring
  rw [heq]
  exact ((PositiveSystem.hasFiniteHankelRank_pow (β ^ 2)).smul (β ^ (3 * s) / 2)).sub
    ((PositiveSystem.hasFiniteHankelRank_pow (β ^ 3)).smul (β ^ (3 * s) / 6))

/-- The second-order Stable Spline kernel `ssKernel β` ($0 \le \beta \le 1$) is a
finite-Hankel-rank Mercer sequence kernel. -/
theorem isFiniteHankelRankKernel_ssKernel {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    IsFiniteHankelRankKernel (ssKernel β) :=
  ⟨isMercerKernel_ssKernel hβ0 hβ1, hasFiniteHankelRank_ssKernel_section β⟩

/-- Concrete witness: `tcKernel (1 / 2)` is a finite-Hankel-rank Mercer kernel. -/
theorem isFiniteHankelRankKernel_tcKernel_half :
    IsFiniteHankelRankKernel (tcKernel (1 / 2)) :=
  isFiniteHankelRankKernel_tcKernel (by norm_num) (by norm_num)

/-- Concrete witness: `dcKernel (1 / 2) (1 / 3)` is a finite-Hankel-rank Mercer kernel. -/
theorem isFiniteHankelRankKernel_dcKernel_half_third :
    IsFiniteHankelRankKernel (dcKernel (1 / 2) (1 / 3)) :=
  isFiniteHankelRankKernel_dcKernel (by norm_num) (by norm_num)

/-- Concrete witness: `ssKernel (1 / 2)` is a finite-Hankel-rank Mercer kernel. -/
theorem isFiniteHankelRankKernel_ssKernel_half :
    IsFiniteHankelRankKernel (ssKernel (1 / 2)) :=
  isFiniteHankelRankKernel_ssKernel (by norm_num) (by norm_num)

/-- Non-finite-support witness: for any $\beta \neq 0$, `tcKernel β` is not finitely supported
(showing that `IsFiniteHankelRankKernel` strictly generalizes `IsFinitelySupportedKernel`). -/
theorem not_isFinitelySupportedKernel_tcKernel {β : ℝ} (hβ : β ≠ 0) :
    ¬ IsFinitelySupportedKernel (tcKernel β) := by
  rintro ⟨N, hN⟩
  have h0 := hN N N (Or.inl le_rfl)
  rw [tcKernel_self] at h0
  exact pow_ne_zero N hβ h0

end RKHS
