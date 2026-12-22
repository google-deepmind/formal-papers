module

public import PaperLib.Analysis.Polynomial.ErdosTuran.Discrepancy
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.Order

/-!
# Trigonometric Zero Bound for Extremal Cosine Polynomials

This module establishes the trigonometric Erdős–Turán inequality for real-variable cosine
trigonometric polynomials of the form
$$T(\theta) = \pm 2\cos(m\theta) + \sum_{j = -m + 1}^{m - 1} a_j e^{i j \theta}
\qquad (m \in \mathbb{N},\; a_j \in \mathbb{C}),$$
proving:
1. `Real.IsExtremalCosTrigPoly`: predicate for trigonometric polynomials of the above form, with
   continuity, $2\pi$-periodicity, and real-analyticity on $\mathbb{R}$.
2. `Real.trigMaxNorm` and `Real.two_le_trigMaxNorm`: supremum norm
   $H(T) = \sup_{\theta} |T(\theta)|$ and the sharp lower bound $H(T) \ge 2$ for every
   $m \in \mathbb{N}$.
3. `Real.trigZeroCount`: zero count $N(I, T)$ on $I = [\alpha, \beta]$ counted with analytic
   vanishing order `analyticOrderNatAt`, dominating the distinct-zero count
   `Set.ncard {θ ∈ Set.Icc α β | T θ = 0}`.
4. Multiplicity-preserving Laurent-to-polynomial factorization
   $T(\theta) = e^{-im\theta} P(e^{i\theta})$ for $m \ge 1$, giving
   `analyticOrderNatAt T θ = P.rootMultiplicity (exp (θ * I))` and
   `Real.trigZeroCount_sub_le` ($4/\sqrt{\pi}$) and `Real.trigZeroCount_sub_le_soundararajan`
   ($8/\pi$) for every closed subinterval $[\alpha, \beta] \subseteq [0, 2\pi]$.

## Main declarations

- `Real.IsExtremalCosTrigPoly`, `Real.isExtremalCosTrigPoly_def`,
  `Real.isExtremalCosTrigPoly_iff`, `Real.IsExtremalCosTrigPoly.continuous`,
  `Real.IsExtremalCosTrigPoly.periodic`, `Real.IsExtremalCosTrigPoly.analyticOnNhd`.
- `Real.trigMaxNorm`, `Real.trigMaxNorm_def`, `Real.trigMaxNorm_nonneg`,
  `Real.norm_le_trigMaxNorm_of_periodic`, `Real.two_le_trigMaxNorm`.
- `Real.trigZeroCount`, `Real.trigZeroCount_def`, `Real.trigZeroCount_eq_zero_of_lt`,
  `Real.IsExtremalCosTrigPoly.finite_zeroSet`, `Real.IsExtremalCosTrigPoly.ncard_le_trigZeroCount`.
- `Real.trigZeroCount_sub_le`, `Real.trigZeroCount_sub_le_soundararajan`.

## References

* Tamás Erdélyi, *On the oscillations of the modulus of Rudin-Shapiro polynomials around the
  middle of their ranges*, arXiv:2210.04385 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real
open Filter Topology Asymptotics

namespace Real

/-- Trigonometric polynomial of extremal cosine form
$T(\theta) = \pm 2\cos(m\theta) + \sum_{j = -m + 1}^{m - 1} a_j e^{i j \theta}$. -/
def IsExtremalCosTrigPoly (m : ℕ) (T : ℝ → ℂ) : Prop :=
  ∃ (σ : ℝ) (a : ℤ → ℂ), (σ = 1 ∨ σ = -1) ∧
    ∀ θ : ℝ, T θ = (σ : ℂ) * (2 * Real.cos ((m : ℝ) * θ)) +
      ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1), a j * Complex.exp ((j : ℂ) * θ * Complex.I)

/-- Unfolding equation for `Real.IsExtremalCosTrigPoly`. -/
theorem isExtremalCosTrigPoly_def (m : ℕ) (T : ℝ → ℂ) :
    IsExtremalCosTrigPoly m T ↔
      ∃ (σ : ℝ) (a : ℤ → ℂ), (σ = 1 ∨ σ = -1) ∧
        ∀ θ : ℝ, T θ = (σ : ℂ) * (2 * Real.cos ((m : ℝ) * θ)) +
          ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
            a j * Complex.exp ((j : ℂ) * θ * Complex.I) := Iff.rfl

/-- Characterization equivalence for `Real.IsExtremalCosTrigPoly`. -/
@[simp, grind =]
theorem isExtremalCosTrigPoly_iff (m : ℕ) (T : ℝ → ℂ) :
    IsExtremalCosTrigPoly m T ↔
      ∃ (σ : ℝ) (a : ℤ → ℂ), (σ = 1 ∨ σ = -1) ∧
        ∀ θ : ℝ, T θ = (σ : ℂ) * (2 * Real.cos ((m : ℝ) * θ)) +
          ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
            a j * Complex.exp ((j : ℂ) * θ * Complex.I) := Iff.rfl

/-- Every `T` satisfying `IsExtremalCosTrigPoly m T` is continuous on `ℝ`. -/
theorem IsExtremalCosTrigPoly.continuous {m : ℕ} {T : ℝ → ℂ} (hT : IsExtremalCosTrigPoly m T) :
    Continuous T := by
  obtain ⟨σ, a, _, hform⟩ := (isExtremalCosTrigPoly_def m T).mp hT
  have heq : T = fun θ : ℝ ↦ (σ : ℂ) * (2 * Real.cos ((m : ℝ) * θ)) +
      ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1), a j * Complex.exp ((j : ℂ) * θ * Complex.I) :=
    funext hform
  rw [heq]
  fun_prop

/-- Every `T` satisfying `IsExtremalCosTrigPoly m T` is `2 * π`-periodic on `ℝ`. -/
theorem IsExtremalCosTrigPoly.periodic {m : ℕ} {T : ℝ → ℂ} (hT : IsExtremalCosTrigPoly m T) :
    Function.Periodic T (2 * Real.pi) := fun θ ↦ by
  obtain ⟨σ, a, _, hform⟩ := (isExtremalCosTrigPoly_def m T).mp hT
  rw [hform (θ + 2 * Real.pi), hform θ]
  have hcos : Real.cos ((m : ℝ) * (θ + 2 * Real.pi)) = Real.cos ((m : ℝ) * θ) := by
    rw [mul_add]
    exact (Real.cos_periodic.nat_mul m) ((m : ℝ) * θ)
  rw [hcos]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : Complex.exp ((j : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
    push_cast
    rw [show (j : ℂ) * ((θ : ℂ) + 2 * Real.pi) * Complex.I =
        (j : ℂ) * θ * Complex.I + (j : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

private lemma analyticAt_cexp_int_mul_ofReal (j : ℤ) (θ₀ : ℝ) :
    AnalyticAt ℝ (fun θ : ℝ ↦ Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)) θ₀ := by
  have hC : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp ((j : ℂ) * z * Complex.I)) (θ₀ : ℂ) :=
    ((analyticAt_const.mul analyticAt_id).mul analyticAt_const).cexp
  exact (AnalyticAt.restrictScalars (𝕜 := ℝ) hC).comp (Complex.ofRealCLM.analyticAt θ₀)

/-- Every `T` satisfying `IsExtremalCosTrigPoly m T` is real-analytic everywhere on `ℝ`. -/
theorem IsExtremalCosTrigPoly.analyticOnNhd {m : ℕ} {T : ℝ → ℂ}
    (hT : IsExtremalCosTrigPoly m T) : AnalyticOnNhd ℝ T Set.univ := fun θ₀ _ ↦ by
  obtain ⟨σ, a, _, hform⟩ := (isExtremalCosTrigPoly_def m T).mp hT
  have heq : T = fun θ : ℝ ↦ (σ : ℂ) * (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) +
      Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))) +
      ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
        a j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
    ext θ
    rw [hform θ, Complex.ofReal_cos, Complex.cos]
    congr 1
    push_cast
    rw [show -((m : ℂ) * (θ : ℂ)) * Complex.I = -((m : ℂ) * (θ : ℂ) * Complex.I) by ring]
    ring
  rw [heq]
  refine (analyticAt_const.mul ((analyticAt_cexp_int_mul_ofReal m θ₀).add ?_)).add ?_
  · have hneg : (fun θ : ℝ ↦ Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))) =
        fun θ : ℝ ↦ Complex.exp (((-(m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      ext θ; push_cast; ring_nf
    rw [hneg]
    exact analyticAt_cexp_int_mul_ofReal (-(m : ℤ)) θ₀
  · have hsum_fn : (fun θ : ℝ ↦ ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
        a j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)) =
        ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
          fun θ : ℝ ↦ a j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
      ext θ; simp [Finset.sum_apply]
    rw [hsum_fn]
    exact Finset.analyticAt_sum _ fun j _ ↦
      analyticAt_const.mul (analyticAt_cexp_int_mul_ofReal j θ₀)

/-- The supremum height $H(T) := \sup_{\theta \in \mathbb{R}} |T(\theta)|$ of a trigonometric
function $T : \mathbb{R} \to \mathbb{C}$. -/
def trigMaxNorm (T : ℝ → ℂ) : ℝ := sSup (Set.range (fun θ : ℝ ↦ ‖T θ‖))

/-- Unfolding equation for `Real.trigMaxNorm`. -/
theorem trigMaxNorm_def (T : ℝ → ℂ) :
    trigMaxNorm T = sSup (Set.range (fun θ : ℝ ↦ ‖T θ‖)) := rfl

/-- `Real.trigMaxNorm` is nonnegative everywhere. -/
theorem trigMaxNorm_nonneg (T : ℝ → ℂ) : 0 ≤ trigMaxNorm T :=
  Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ norm_nonneg _

/-- Any continuous $2\pi$-periodic function $T : \mathbb{R} \to \mathbb{C}$ satisfies
`‖T θ‖ ≤ trigMaxNorm T` for all `θ : ℝ`. -/
theorem norm_le_trigMaxNorm_of_periodic {T : ℝ → ℂ} (hcont : Continuous T)
    (hper : Function.Periodic T (2 * Real.pi)) (θ : ℝ) :
    ‖T θ‖ ≤ trigMaxNorm T := by
  have hImg : Set.range (fun t : ℝ ↦ ‖T t‖) =
      (fun t : ℝ ↦ ‖T t‖) '' Set.Icc 0 (2 * Real.pi) := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨s, hs, hst⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
      exact ⟨s, Set.Ico_subset_Icc_self hs, congrArg (fun x : ℂ ↦ ‖x‖) hst.symm⟩
    · rintro ⟨s, _, rfl⟩
      exact ⟨s, rfl⟩
  have hbdd : BddAbove (Set.range (fun t : ℝ ↦ ‖T t‖)) := by
    rw [hImg]
    exact (isCompact_Icc.image (continuous_norm.comp hcont)).bddAbove
  exact le_csSup hbdd ⟨θ, rfl⟩

/-- **Height lower bound**: every extremal cosine trigonometric polynomial `T` of order `m : ℕ`
satisfies `2 ≤ Real.trigMaxNorm T`. -/
theorem two_le_trigMaxNorm {m : ℕ} {T : ℝ → ℂ} (hT : IsExtremalCosTrigPoly m T) :
    2 ≤ trigMaxNorm T := by
  have hcont := hT.continuous
  have hper := hT.periodic
  obtain ⟨σ, a, hσ, hform⟩ := (isExtremalCosTrigPoly_def m T).mp hT
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hT0 : T 0 = (σ : ℂ) * 2 := by
      rw [hform 0]
      simp
    have hnorm2 : ‖T 0‖ = 2 := by
      rw [hT0, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      rcases hσ with rfl | rfl <;> norm_num
    exact hnorm2 ▸ norm_le_trigMaxNorm_of_periodic hcont hper 0
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let θ : ℕ → ℝ := fun r ↦ (r : ℝ) * Real.pi / m
    have hcos_sum :
        (∑ r ∈ Finset.range (2 * m), (-1 : ℂ) ^ r *
            ((σ : ℂ) * (2 * Real.cos ((m : ℝ) * θ r)))) =
          (2 * (m : ℂ)) * (2 * (σ : ℂ)) := by
      have hterm : ∀ r ∈ Finset.range (2 * m),
          (-1 : ℂ) ^ r * ((σ : ℂ) * (2 * Real.cos ((m : ℝ) * θ r))) = 2 * (σ : ℂ) := fun r _ ↦ by
        have hmθ : (m : ℝ) * θ r = (r : ℝ) * Real.pi := by
          dsimp [θ]; field_simp [hm_pos.ne']
        rw [hmθ, Real.cos_nat_mul_pi]
        push_cast
        rw [mul_comm (σ : ℂ), mul_assoc (2 : ℂ), mul_left_comm ((-1 : ℂ) ^ r),
          ← mul_assoc ((-1 : ℂ) ^ r), ← pow_add, ← two_mul,
          Even.neg_one_pow (even_two_mul r), one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    have hexp_sum :
        (∑ r ∈ Finset.range (2 * m), (-1 : ℂ) ^ r *
            ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
              a j * Complex.exp ((j : ℂ) * θ r * Complex.I)) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      let w : ℂ := Complex.exp ((((j + m : ℤ) : ℂ) * Real.pi / m) * Complex.I)
      have hw_ne : w ≠ 1 := by
        intro hw1
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hw1
        have him : ((j + m : ℤ) : ℝ) * Real.pi / m = k * (2 * Real.pi) := by
          simpa using congrArg Complex.im hk
        have hj_eq : (j + m : ℝ) = (2 * k : ℤ) * (m : ℝ) := by
          push_cast at him ⊢
          field_simp [Real.pi_ne_zero, hm_pos.ne'] at him ⊢
          linarith
        have hj_int : j + (m : ℤ) = 2 * k * (m : ℤ) := by exact_mod_cast hj_eq
        have hj_pos : 1 ≤ j + (m : ℤ) := by omega
        have hj_lt : j + (m : ℤ) < 2 * (m : ℤ) := by omega
        have hk_gt : 0 < k := by
          by_contra! hk0
          have : 2 * k * (m : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
        have hk_lt : k < 1 := by
          by_contra! hk1
          have : 2 * (m : ℤ) ≤ 2 * k * (m : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
        omega
      have hw_pow : w ^ (2 * m) = 1 := by
        dsimp [w]
        rw [← Complex.exp_natCast_mul]
        have harg : ((2 * m : ℕ) : ℂ) * ((((j + m : ℤ) : ℂ) * Real.pi / m) * Complex.I) =
            ((j + m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [Nat.cast_ne_zero.mpr hm.ne']
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hgeo : ∑ r ∈ Finset.range (2 * m), (-1 : ℂ) ^ r *
          (a j * Complex.exp ((j : ℂ) * θ r * Complex.I)) =
          a j * ∑ r ∈ Finset.range (2 * m), w ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have h1 : (-1 : ℂ) = Complex.exp (Real.pi * Complex.I) := Complex.exp_pi_mul_I.symm
        have hpow_neg : (-1 : ℂ) ^ r = Complex.exp ((r : ℂ) * Real.pi * Complex.I) := by
          rw [h1, ← Complex.exp_natCast_mul, mul_assoc]
        have hwr : w ^ r =
            Complex.exp ((r : ℂ) * (((j + m : ℤ) : ℂ) * Real.pi / m) * Complex.I) := by
          dsimp [w]; rw [← Complex.exp_natCast_mul]; congr 1; ring
        rw [mul_left_comm ((-1 : ℂ) ^ r) (a j), hpow_neg, hwr, ← Complex.exp_add]
        congr 2
        dsimp [θ]
        push_cast
        field_simp [(Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)]
        ring
      rw [hgeo, geom_sum_eq hw_ne, hw_pow, sub_self, zero_div, mul_zero]
    have havg : ∑ r ∈ Finset.range (2 * m), (-1 : ℂ) ^ r * T (θ r) =
        (2 * (m : ℂ)) * (2 * (σ : ℂ)) := by
      calc
        ∑ r ∈ Finset.range (2 * m), (-1 : ℂ) ^ r * T (θ r)
          = ∑ r ∈ Finset.range (2 * m), ((-1 : ℂ) ^ r * ((σ : ℂ) * (2 * Real.cos ((m : ℝ) * θ r))) +
              (-1 : ℂ) ^ r * ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
                a j * Complex.exp ((j : ℂ) * θ r * Complex.I)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hform (θ r), mul_add]
        _ = (2 * (m : ℂ)) * (2 * (σ : ℂ)) + 0 := by
            rw [Finset.sum_add_distrib, hcos_sum, hexp_sum]
        _ = (2 * (m : ℂ)) * (2 * (σ : ℂ)) := add_zero _
    have hnorm_eq : ‖(2 * (m : ℂ)) * (2 * (σ : ℂ))‖ = 4 * (m : ℝ) := by
      rw [norm_mul, show (2 * (m : ℂ)) = (((2 * m : ℝ) : ℂ)) by push_cast; rfl,
        show (2 * (σ : ℂ)) = (((2 * σ : ℝ) : ℂ)) by push_cast; rfl,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]
      rcases hσ with rfl | rfl <;> norm_num <;> ring
    have hnorm_sum : ‖∑ r ∈ Finset.range (2 * m), (-1 : ℂ) ^ r * T (θ r)‖ ≤
        (2 * m : ℝ) * trigMaxNorm T := by
      calc
        ‖∑ r ∈ Finset.range (2 * m), (-1 : ℂ) ^ r * T (θ r)‖
          ≤ ∑ r ∈ Finset.range (2 * m), ‖(-1 : ℂ) ^ r * T (θ r)‖ := norm_sum_le _ _
        _ = ∑ r ∈ Finset.range (2 * m), ‖T (θ r)‖ := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        _ ≤ ∑ _r ∈ Finset.range (2 * m), trigMaxNorm T :=
            Finset.sum_le_sum fun r _ ↦ norm_le_trigMaxNorm_of_periodic hcont hper (θ r)
        _ = (2 * m : ℝ) * trigMaxNorm T := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    rw [havg, hnorm_eq] at hnorm_sum
    nlinarith

/-- Number of zeros of $T : \mathbb{R} \to \mathbb{C}$ in the closed interval $[\alpha, \beta]$
counted with analytic vanishing order `analyticOrderNatAt`. -/
def trigZeroCount (T : ℝ → ℂ) (α β : ℝ) : ℕ :=
  ∑ᶠ θ ∈ Set.Icc α β, analyticOrderNatAt T θ

/-- Unfolding equation for `Real.trigZeroCount`. -/
theorem trigZeroCount_def (T : ℝ → ℂ) (α β : ℝ) :
    trigZeroCount T α β = ∑ᶠ θ ∈ Set.Icc α β, analyticOrderNatAt T θ := rfl

/-- When `β < α`, the interval `Set.Icc α β` is empty and `Real.trigZeroCount T α β = 0`. -/
@[simp, grind =]
theorem trigZeroCount_eq_zero_of_lt (T : ℝ → ℂ) {α β : ℝ} (h : β < α) :
    trigZeroCount T α β = 0 := by
  rw [trigZeroCount_def, Set.Icc_eq_empty_of_lt h]
  simp

/-- Every `T` satisfying `IsExtremalCosTrigPoly m T` has finitely many zeros in any compact
interval `[α, β]`. -/
theorem IsExtremalCosTrigPoly.finite_zeroSet {m : ℕ} {T : ℝ → ℂ}
    (hT : IsExtremalCosTrigPoly m T) (α β : ℝ) :
    {θ ∈ Set.Icc α β | T θ = 0}.Finite := by
  have h2 := two_le_trigMaxNorm hT
  have hex : ∃ θ₀ : ℝ, T θ₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : trigMaxNorm T = 0 := by
      rw [trigMaxNorm_def, show Set.range (fun θ : ℝ ↦ ‖T θ‖) = {(0 : ℝ)} from by
        ext x; simp [hall]]
      simp
    linarith
  obtain ⟨θ₀, hθ₀⟩ := hex
  exact hT.analyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact
    convex_univ.isPreconnected (Set.mem_univ θ₀) hθ₀ isCompact_Icc (Set.subset_univ _)

private lemma analyticOrderNatAt_ne_zero_of_eq_zero {T : ℝ → ℂ}
    (hTan : AnalyticOnNhd ℝ T Set.univ) (hθ₀ : ∃ θ₀ : ℝ, T θ₀ ≠ 0) {θ : ℝ} (hzero : T θ = 0) :
    1 ≤ analyticOrderNatAt T θ := by
  obtain ⟨θ₀, hne⟩ := hθ₀
  have hne_top : analyticOrderAt T θ ≠ ⊤ :=
    hTan.analyticOrderAt_ne_top_of_isPreconnected convex_univ.isPreconnected (Set.mem_univ θ₀)
      (Set.mem_univ θ) (by simp [(hTan θ₀ (Set.mem_univ θ₀)).analyticOrderAt_eq_zero.2 hne])
  have hne_zero : analyticOrderAt T θ ≠ 0 := by
    intro h0
    rw [(hTan θ (Set.mem_univ θ)).analyticOrderAt_eq_zero] at h0
    exact h0 hzero
  have hnat_ne : analyticOrderNatAt T θ ≠ 0 := by
    intro h0
    rw [analyticOrderNatAt, ENat.toNat_eq_zero] at h0
    rcases h0 with h | h
    · exact hne_zero h
    · exact hne_top h
  omega

/-- For any extremal cosine trigonometric polynomial `T`, the distinct-zero count in `[α, β]`
never exceeds the multiplicity-counted `Real.trigZeroCount T α β`. -/
theorem IsExtremalCosTrigPoly.ncard_le_trigZeroCount {m : ℕ} {T : ℝ → ℂ}
    (hT : IsExtremalCosTrigPoly m T) (α β : ℝ) :
    {θ ∈ Set.Icc α β | T θ = 0}.ncard ≤ trigZeroCount T α β := by
  classical
  have h2 := two_le_trigMaxNorm hT
  have hθ₀ : ∃ θ₀ : ℝ, T θ₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : trigMaxNorm T = 0 := by
      rw [trigMaxNorm_def, show Set.range (fun θ : ℝ ↦ ‖T θ‖) = {(0 : ℝ)} from by
        ext x; simp [hall]]
      simp
    linarith
  have hfin := hT.finite_zeroSet α β
  have hsub_supp : (Set.Icc α β ∩ Function.support (analyticOrderNatAt T)).Finite := by
    refine hfin.subset fun θ hθ ↦ ?_
    refine ⟨hθ.1, ?_⟩
    by_contra hne
    have hord0 : analyticOrderAt T θ = 0 :=
      (hT.analyticOnNhd θ (Set.mem_univ θ)).analyticOrderAt_eq_zero.mpr hne
    exact hθ.2 (by simp [analyticOrderNatAt, hord0])
  rw [trigZeroCount_def, finsum_mem_eq_sum _ hsub_supp, Set.ncard_eq_toFinset_card _ hfin]
  have hsub_finset : hfin.toFinset ⊆ hsub_supp.toFinset := by
    intro θ hθ
    rw [Set.Finite.mem_toFinset] at hθ ⊢
    exact ⟨hθ.1, Nat.pos_iff_ne_zero.mp (analyticOrderNatAt_ne_zero_of_eq_zero
      hT.analyticOnNhd hθ₀ hθ.2)⟩
  calc
    hfin.toFinset.card = ∑ _θ ∈ hfin.toFinset, 1 := by simp
    _ ≤ ∑ θ ∈ hfin.toFinset, analyticOrderNatAt T θ :=
        Finset.sum_le_sum fun θ hθ ↦ analyticOrderNatAt_ne_zero_of_eq_zero hT.analyticOnNhd hθ₀
          ((Set.Finite.mem_toFinset hfin).mp hθ).2
    _ ≤ ∑ θ ∈ hsub_supp.toFinset, analyticOrderNatAt T θ :=
        Finset.sum_le_sum_of_subset hsub_finset

private noncomputable def extremalTrigPoly (m : ℕ) (σ : ℝ) (a : ℤ → ℂ) : ℂ[X] :=
  Polynomial.C (σ : ℂ) +
    (∑ k ∈ Finset.Icc 1 (2 * m - 1), Polynomial.C (a ((k : ℤ) - m)) * Polynomial.X ^ k) +
    Polynomial.C (σ : ℂ) * Polynomial.X ^ (2 * m)

private lemma extremalTrigPoly_props {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (a : ℤ → ℂ) :
    let P := extremalTrigPoly m σ a
    P.coeff 0 = (σ : ℂ) ∧ P.natDegree = 2 * m ∧ P.leadingCoeff = (σ : ℂ) := by
  intro P
  have hσ_ne : (σ : ℂ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hcoeff0 : P.coeff 0 = (σ : ℂ) := by
    have h2m0 : (Polynomial.C (σ : ℂ) * Polynomial.X ^ (2 * m)).coeff 0 = 0 := by
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    dsimp [P, extremalTrigPoly]
    simp [h2m0]
  have hcoeff_2m : P.coeff (2 * m) = (σ : ℂ) := by
    have hsum : (∑ k ∈ Finset.Icc 1 (2 * m - 1),
        Polynomial.C (a ((k : ℤ) - m)) * Polynomial.X ^ k).coeff (2 * m) = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    dsimp only [P, extremalTrigPoly]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (by omega),
      hsum, zero_add, zero_add, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  have hdeg : P.natDegree = 2 * m := by
    have hcoeff_hi : ∀ n, 2 * m < n → P.coeff n = 0 := fun n hn ↦ by
      have hsum : (∑ k ∈ Finset.Icc 1 (2 * m - 1),
          Polynomial.C (a ((k : ℤ) - m)) * Polynomial.X ^ k).coeff n = 0 := by
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      dsimp only [P, extremalTrigPoly]
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (by omega),
        hsum, zero_add, zero_add, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_hi)
      (Polynomial.le_natDegree_of_ne_zero (hcoeff_2m.symm ▸ hσ_ne))
  have hlc : P.leadingCoeff = (σ : ℂ) := by
    rw [Polynomial.leadingCoeff, hdeg, hcoeff_2m]
  exact ⟨hcoeff0, hdeg, hlc⟩

private lemma eq_exp_mul_eval_extremalTrigPoly {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (a : ℤ → ℂ)
    {T : ℝ → ℂ}
    (hform : ∀ θ : ℝ, T θ = (σ : ℂ) * (2 * Real.cos ((m : ℝ) * θ)) +
      ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1), a j * Complex.exp ((j : ℂ) * θ * Complex.I))
    (θ : ℝ) :
    T θ = Complex.exp (-(m : ℂ) * θ * Complex.I) *
      (extremalTrigPoly m σ a).eval (Complex.exp ((θ : ℂ) * Complex.I)) := by
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hcos_eq : (2 : ℂ) * Real.cos ((m : ℝ) * θ) =
      Complex.exp (-(m : ℂ) * θ * Complex.I) * (1 + z ^ (2 * m)) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have hz2m : z ^ (2 * m) = Complex.exp (2 * (m : ℂ) * θ * Complex.I) := by
      dsimp [z]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hz2m, mul_add, mul_one, ← Complex.exp_add]
    push_cast
    have harg : -(m : ℂ) * θ * Complex.I + 2 * (m : ℂ) * θ * Complex.I =
        (m : ℂ) * θ * Complex.I := by ring
    rw [harg]
    ring_nf
  have hsum_eq :
      ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1), a j * Complex.exp ((j : ℂ) * θ * Complex.I) =
        Complex.exp (-(m : ℂ) * θ * Complex.I) *
          ∑ k ∈ Finset.Icc 1 (2 * m - 1), a ((k : ℤ) - m) * z ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ (j + (m : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      refine ⟨(k : ℤ) - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hjm : (((j + (m : ℤ)).toNat : ℤ) - m) = j := by omega
      have hcastC : (((j + (m : ℤ)).toNat : ℕ) : ℂ) = ((j + (m : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (by omega : ((j + (m : ℤ)).toNat : ℤ) = j + m)
      have hpow : z ^ (j + (m : ℤ)).toNat =
          Complex.exp (((j + (m : ℤ) : ℤ) : ℂ) * θ * Complex.I) := by
        dsimp [z]; rw [← Complex.exp_natCast_mul, hcastC]; ring_nf
      rw [hjm, hpow, mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
  have hev : (extremalTrigPoly m σ a).eval z = (σ : ℂ) +
      (∑ k ∈ Finset.Icc 1 (2 * m - 1), a ((k : ℤ) - m) * z ^ k) +
      (σ : ℂ) * z ^ (2 * m) := by
    dsimp [extremalTrigPoly]
    rw [← Polynomial.coe_evalRingHom, map_add, map_add, map_sum]
    simp
  rw [hform θ, hcos_eq, hsum_eq, hev]
  ring

private lemma analyticOrderNatAt_eq_count_of_fac {m : ℕ} {T : ℝ → ℂ}
    (hTan : AnalyticOnNhd ℝ T Set.univ) {P : ℂ[X]} (hP_ne : P ≠ 0)
    (hfac : ∀ θ : ℝ, T θ = Complex.exp (-(m : ℂ) * θ * Complex.I) *
      P.eval (Complex.exp ((θ : ℂ) * Complex.I)))
    (θ₀ : ℝ) :
    analyticOrderNatAt T θ₀ = P.roots.count (Complex.exp ((θ₀ : ℂ) * Complex.I)) := by
  let z₀ : ℂ := Complex.exp ((θ₀ : ℂ) * Complex.I)
  let r : ℕ := P.rootMultiplicity z₀
  obtain ⟨Q, hPQ, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP_ne z₀
  have hQz₀ : Q.eval z₀ ≠ 0 := fun hz ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr hz)
  let g : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I)
  let H : ℝ → ℂ := fun θ ↦ Complex.exp (-(m : ℂ) * θ * Complex.I) * Q.eval (g θ)
  have hH_cont : Continuous H := by dsimp [H, g]; fun_prop
  have hH_ne : H θ₀ ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hQz₀
  have hg_deriv : HasDerivAt g (Complex.I * z₀) θ₀ := by
    have hd1 : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * Complex.I) (1 * Complex.I) θ₀ :=
      (Complex.ofRealCLM.hasDerivAt (x := θ₀)).mul_const Complex.I
    simpa [g, z₀, mul_comm] using hd1.cexp
  have hslope : (fun θ : ℝ ↦ g θ - z₀ - ((θ - θ₀ : ℝ) : ℂ) * (Complex.I * z₀)) =o[𝓝 θ₀]
      fun θ : ℝ ↦ θ - θ₀ := by
    simpa [g, z₀, smul_eq_mul, Complex.real_smul] using hg_deriv.isLittleO
  have hg_theta : (fun θ : ℝ ↦ g θ - z₀) =Θ[𝓝 θ₀] fun θ : ℝ ↦ θ - θ₀ := by
    have hnorm_lin : ∀ θ : ℝ, ‖((θ - θ₀ : ℝ) : ℂ) * (Complex.I * z₀)‖ = ‖θ - θ₀‖ := fun θ ↦ by
      rw [norm_mul, Complex.norm_real, norm_mul, Complex.norm_I,
        Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
    have hlittle := hslope.bound (by norm_num : (0 : ℝ) < 1 / 2)
    refine ⟨IsBigO.of_bound (3 / 2) ?_, IsBigO.of_bound 2 ?_⟩
    · filter_upwards [hlittle] with θ hθ
      have htri := norm_add_le (((θ - θ₀ : ℝ) : ℂ) * (Complex.I * z₀))
        (g θ - z₀ - ((θ - θ₀ : ℝ) : ℂ) * (Complex.I * z₀))
      rw [add_sub_cancel, hnorm_lin] at htri
      linarith
    · filter_upwards [hlittle] with θ hθ
      have htri := norm_sub_le (g θ - z₀) (g θ - z₀ - ((θ - θ₀ : ℝ) : ℂ) * (Complex.I * z₀))
      rw [sub_sub_cancel, hnorm_lin] at htri
      linarith
  have hpow_theta : (fun θ : ℝ ↦ (g θ - z₀) ^ r) =Θ[𝓝 θ₀] fun θ : ℝ ↦ (θ - θ₀) ^ r := by
    simpa [norm_pow] using hg_theta.pow r
  have hH_ev_hi : ∀ᶠ θ in 𝓝 θ₀, ‖H θ‖ ≤ 2 * ‖H θ₀‖ :=
    (hH_cont.norm.continuousAt.tendsto.eventually (ge_mem_nhds (by
      have hpos : 0 < ‖H θ₀‖ := norm_pos_iff.mpr hH_ne; linarith)))
  have hH_ev_lo : ∀ᶠ θ in 𝓝 θ₀, ‖H θ₀‖ / 2 ≤ ‖H θ‖ :=
    (hH_cont.norm.continuousAt.tendsto.eventually (le_mem_nhds (by
      have hpos : 0 < ‖H θ₀‖ := norm_pos_iff.mpr hH_ne; linarith)))
  have hH_theta : H =Θ[𝓝 θ₀] fun _ : ℝ ↦ (1 : ℝ) := by
    have hpos : 0 < ‖H θ₀‖ := norm_pos_iff.mpr hH_ne
    refine ⟨IsBigO.of_bound (2 * ‖H θ₀‖) ?_, IsBigO.of_bound (2 / ‖H θ₀‖) ?_⟩
    · filter_upwards [hH_ev_hi] with θ hθ; simpa using hθ
    · filter_upwards [hH_ev_lo] with θ hθ
      have : 1 ≤ (2 / ‖H θ₀‖) * ‖H θ‖ := by rw [div_mul_eq_mul_div, one_le_div hpos]; linarith
      simpa using this
  have hT_eq_fun : T = fun θ ↦ H θ * (g θ - z₀) ^ r := funext fun θ ↦ by
    rw [hfac θ, hPQ]; simp [H, g, r, mul_assoc, mul_comm]
  have hT_theta : T =Θ[𝓝 θ₀] fun θ : ℝ ↦ (θ - θ₀) ^ r := by
    rw [hT_eq_fun]; simpa [one_mul] using hH_theta.mul hpow_theta
  have hord_eq : analyticOrderAt T θ₀ = (r : ℕ∞) :=
    (hTan θ₀ (Set.mem_univ θ₀)).analyticOrderAt_eq_natCast_iff_isTheta.mpr hT_theta
  have hnat : analyticOrderNatAt T θ₀ = r := by rw [analyticOrderNatAt, hord_eq, ENat.toNat_natCast]
  rw [hnat, Polynomial.count_roots]

private lemma IsExtremalCosTrigPoly.exists_polynomial {m : ℕ} (hm : 1 ≤ m) {T : ℝ → ℂ}
    (hT : IsExtremalCosTrigPoly m T) :
    ∃ P : ℂ[X], P.natDegree = 2 * m ∧ P.coeff 0 ≠ 0 ∧ P.erdosTuranHeight = trigMaxNorm T ∧
      (∀ θ : ℝ, T θ = Complex.exp (-(m : ℂ) * θ * Complex.I) *
        P.eval (Complex.exp ((θ : ℂ) * Complex.I))) ∧
      (∀ θ : ℝ, analyticOrderNatAt T θ = P.roots.count (Complex.exp ((θ : ℂ) * Complex.I))) := by
  obtain ⟨σ, a, hσ, hform⟩ := (isExtremalCosTrigPoly_def m T).mp hT
  have hσ_ne : (σ : ℂ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_norm : ‖(σ : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; rcases hσ with rfl | rfl <;> norm_num
  let P : ℂ[X] := extremalTrigPoly m σ a
  obtain ⟨hcoeff0, hdeg, hlc⟩ := extremalTrigPoly_props hm hσ a
  have hP0 : P.coeff 0 ≠ 0 := hcoeff0.symm ▸ hσ_ne
  have hP_ne : P ≠ 0 := fun h ↦ hP0 (by simp [h])
  have hfac : ∀ θ : ℝ, T θ = Complex.exp (-(m : ℂ) * θ * Complex.I) *
      P.eval (Complex.exp ((θ : ℂ) * Complex.I)) :=
    eq_exp_mul_eval_extremalTrigPoly hm a hform
  have hH_eq : P.erdosTuranHeight = trigMaxNorm T := by
    have hnorm_T : ∀ θ : ℝ, ‖T θ‖ = ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ := fun θ ↦ by
      rw [hfac θ, norm_mul, show -(m : ℂ) * θ * Complex.I = ((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsup : P.circleSupNorm = trigMaxNorm T := by
      rw [Polynomial.circleSupNorm_eq_sSup_exp, trigMaxNorm_def]; congr 1; ext y; simp [hnorm_T]
    rw [Polynomial.erdosTuranHeight_def, hcoeff0, hlc, hσ_norm, mul_one, Real.sqrt_one, div_one,
      hsup]
  exact ⟨P, hdeg, hP0, hH_eq, hfac, analyticOrderNatAt_eq_count_of_fac hT.analyticOnNhd hP_ne hfac⟩

private lemma analyticOrderNatAt_two_pi_of_periodic {T : ℝ → ℂ}
    (hTan : AnalyticOnNhd ℝ T Set.univ) (hper : Function.Periodic T (2 * Real.pi)) :
    analyticOrderNatAt T (2 * Real.pi) = analyticOrderNatAt T 0 := by
  have hnear : T =ᶠ[𝓝 (2 * Real.pi)] fun θ ↦ T (θ - 2 * Real.pi) :=
    Filter.Eventually.of_forall fun θ ↦ by simpa [sub_add_cancel] using hper (θ - 2 * Real.pi)
  rw [TauCeti.analyticOrderNatAt_congr hnear]
  have hcomp : analyticOrderAt (fun θ : ℝ ↦ T (θ - 2 * Real.pi)) (2 * Real.pi) =
      analyticOrderAt T 0 := by
    have hid : (fun θ : ℝ ↦ T (θ - 2 * Real.pi)) = T ∘ (fun θ : ℝ ↦ θ - 2 * Real.pi) := rfl
    have hT0 : AnalyticAt ℝ T (2 * Real.pi - 2 * Real.pi) := by
      rw [sub_self]; exact hTan 0 (Set.mem_univ 0)
    have hg : AnalyticAt ℝ (fun θ : ℝ ↦ θ - 2 * Real.pi) (2 * Real.pi) := by fun_prop
    rw [hid, AnalyticAt.analyticOrderAt_comp (f := T) (g := fun θ : ℝ ↦ θ - 2 * Real.pi) hT0 hg]
    simp only [sub_self]
    have hsub : analyticOrderAt (fun θ : ℝ ↦ (θ - 2 * Real.pi) - 0) (2 * Real.pi) = 1 := by simp
    rw [hsub, mul_one]
  simp [analyticOrderNatAt, hcomp]

private lemma trigZeroCount_zero_two_pi_sub_le {m : ℕ} (hm : 1 ≤ m) {T : ℝ → ℂ}
    (hT : IsExtremalCosTrigPoly m T) {P : ℂ[X]} (hdeg : P.natDegree = 2 * m)
    (hP0 : P.coeff 0 ≠ 0) (hH_eq : P.erdosTuranHeight = trigMaxNorm T)
    (hord : ∀ θ : ℝ, analyticOrderNatAt T θ = P.roots.count (Complex.exp ((θ : ℂ) * Complex.I))) :
    (trigZeroCount T 0 (2 * Real.pi) : ℝ) - (m : ℝ) * (2 * Real.pi - 0) / Real.pi ≤
      (4 / Real.sqrt Real.pi) * Real.sqrt (2 * (m : ℝ) * Real.log (trigMaxNorm T)) := by
  classical
  have hfin := hT.finite_zeroSet 0 (2 * Real.pi)
  have hsupp_Icc : (Set.Icc 0 (2 * Real.pi) ∩ Function.support (analyticOrderNatAt T)).Finite := by
    refine hfin.subset fun θ hθ ↦ ⟨hθ.1, ?_⟩
    by_contra hne
    exact hθ.2 (by simp [analyticOrderNatAt,
      (hT.analyticOnNhd θ (Set.mem_univ θ)).analyticOrderAt_eq_zero.mpr hne])
  have hsupp_Ico : (Set.Ico 0 (2 * Real.pi) ∩ Function.support (analyticOrderNatAt T)).Finite :=
    hsupp_Icc.subset fun θ hθ ↦ ⟨Set.Ico_subset_Icc_self hθ.1, hθ.2⟩
  have hsplit : Set.Icc 0 (2 * Real.pi) = Set.Ico 0 (2 * Real.pi) ∪ {2 * Real.pi} := by
    ext θ; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff]
    constructor
    · intro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt2
      · exact Or.inr rfl
      · exact Or.inl ⟨h1, hlt2⟩
    · rintro (⟨h1, h2⟩ | rfl)
      · exact ⟨h1, h2.le⟩
      · exact ⟨Real.two_pi_pos.le, le_rfl⟩
  have hsplit_sum : trigZeroCount T 0 (2 * Real.pi) =
      (∑ θ ∈ hsupp_Ico.toFinset, analyticOrderNatAt T θ) +
        analyticOrderNatAt T (2 * Real.pi) := by
    rw [trigZeroCount_def, hsplit, finsum_mem_union'
      (Set.disjoint_singleton_right.mpr
        fun (h : 2 * Real.pi ∈ Set.Ico 0 (2 * Real.pi)) ↦ lt_irrefl _ h.2)
      hsupp_Ico ((Set.finite_singleton _).inter_of_left _),
      finsum_mem_eq_sum _ hsupp_Ico, finsum_mem_singleton]
  have hinj : Set.InjOn (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) hsupp_Ico.toFinset := by
    intro θ₁ hθ₁ θ₂ hθ₂ hexp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hθ₁ hθ₂
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him : θ₁ = θ₂ + k * (2 * Real.pi) := by simpa using congrArg Complex.im hk
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hn | hp
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        nlinarith [hθ₁.1.1, hθ₂.1.2, Real.two_pi_pos]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith [hθ₁.1.2, hθ₂.1.1, Real.two_pi_pos]
    subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at him; exact him
  have himg_le : ∑ θ ∈ hsupp_Ico.toFinset, analyticOrderNatAt T θ ≤ P.natDegree := by
    have hcongr : ∑ θ ∈ hsupp_Ico.toFinset, analyticOrderNatAt T θ =
        ∑ z ∈ hsupp_Ico.toFinset.image (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)),
          P.roots.count z := by
      rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
      exact Finset.sum_congr rfl fun θ _ ↦ hord θ
    rw [hcongr]
    have hsub_roots : hsupp_Ico.toFinset.image (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) ⊆
        P.roots.toFinset := by
      intro z hz; rw [Finset.mem_image] at hz; obtain ⟨θ, hθ, rfl⟩ := hz
      rw [Set.Finite.mem_toFinset] at hθ
      have hpos : 0 < P.roots.count (Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [← hord θ]; exact Nat.pos_iff_ne_zero.mpr hθ.2
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hpos)
    calc
      ∑ z ∈ hsupp_Ico.toFinset.image (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)),
          P.roots.count z
        ≤ ∑ z ∈ P.roots.toFinset, P.roots.count z := Finset.sum_le_sum_of_subset hsub_roots
      _ = P.roots.card := Multiset.toFinset_sum_count_eq P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
  have h2pi_le : analyticOrderNatAt T (2 * Real.pi) ≤ P.rootCountInArc 0 0 := by
    rw [analyticOrderNatAt_two_pi_of_periodic hT.analyticOnNhd hT.periodic, hord 0]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Polynomial.rootCountInArc_def]
    induction P.roots using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.count_cons, Multiset.countP_cons]
      by_cases ha : a = 1
      · subst ha
        have hex : ∃ t ∈ Set.Icc (0 : ℝ) 0,
            Complex.exp (t * Complex.I) = Complex.exp (Polynomial.angleTwoPi 1 * Complex.I) :=
          ⟨0, ⟨le_rfl, le_rfl⟩, by simp⟩
        rw [ite_eq_left rfl, ite_eq_left hex]; omega
      · rw [ite_eq_right (Ne.symm ha)]; simp only [add_zero]; omega
  have hP_zero := P.rootCountInArc_sub_le hP0 (by rw [hdeg]; omega) (le_refl (0 : ℝ))
  rw [hdeg, hH_eq, sub_self, mul_zero, zero_div, sub_zero] at hP_zero
  have hcast_tot : (trigZeroCount T 0 (2 * Real.pi) : ℝ) ≤
      (P.natDegree : ℝ) + (P.rootCountInArc 0 0 : ℝ) := by
    have h1 : (trigZeroCount T 0 (2 * Real.pi) : ℝ) =
        ((∑ θ ∈ hsupp_Ico.toFinset, analyticOrderNatAt T θ : ℕ) : ℝ) +
          analyticOrderNatAt T (2 * Real.pi) := by
      rw [hsplit_sum, Nat.cast_add]
    have h2' : ((∑ θ ∈ hsupp_Ico.toFinset, analyticOrderNatAt T θ : ℕ) : ℝ) ≤ P.natDegree := by
      exact_mod_cast himg_le
    have h3' : (analyticOrderNatAt T (2 * Real.pi) : ℝ) ≤ P.rootCountInArc 0 0 := by
      exact_mod_cast h2pi_le
    linarith
  rw [sub_zero, show (m : ℝ) * (2 * Real.pi) / Real.pi = (2 * m : ℕ) from by
    push_cast; field_simp [Real.pi_ne_zero]]
  rw [hdeg] at hcast_tot
  push_cast at hcast_tot hP_zero ⊢
  linarith

private lemma trigZeroCount_lt_two_pi_sub_le {m : ℕ} (hm : 1 ≤ m) {T : ℝ → ℂ}
    (hT : IsExtremalCosTrigPoly m T) {P : ℂ[X]} (hdeg : P.natDegree = 2 * m)
    (hP0 : P.coeff 0 ≠ 0) (hH_eq : P.erdosTuranHeight = trigMaxNorm T)
    (hord : ∀ θ : ℝ, analyticOrderNatAt T θ = P.roots.count (Complex.exp ((θ : ℂ) * Complex.I)))
    {α β : ℝ} (hαβ : α ≤ β) (hlt : β - α < 2 * Real.pi) :
    (trigZeroCount T α β : ℝ) - (m : ℝ) * (β - α) / Real.pi ≤
      (4 / Real.sqrt Real.pi) * Real.sqrt (2 * (m : ℝ) * Real.log (trigMaxNorm T)) := by
  classical
  have hfin := hT.finite_zeroSet α β
  have hsupp_Icc : (Set.Icc α β ∩ Function.support (analyticOrderNatAt T)).Finite := by
    refine hfin.subset fun θ hθ ↦ ⟨hθ.1, ?_⟩
    by_contra hne
    exact hθ.2 (by simp [analyticOrderNatAt,
      (hT.analyticOnNhd θ (Set.mem_univ θ)).analyticOrderAt_eq_zero.mpr hne])
  have hinj : Set.InjOn (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) hsupp_Icc.toFinset := by
    intro θ₁ hθ₁ θ₂ hθ₂ hexp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hθ₁ hθ₂
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him : θ₁ = θ₂ + k * (2 * Real.pi) := by simpa using congrArg Complex.im hk
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hn | hp
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        nlinarith [hθ₁.1.1, hθ₂.1.2, hlt]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith [hθ₁.1.2, hθ₂.1.1, hlt]
    subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at him; exact him
  have hcount_le : trigZeroCount T α β ≤ P.rootCountInArc α β := by
    have hcongr : ∑ θ ∈ hsupp_Icc.toFinset, analyticOrderNatAt T θ =
        ∑ z ∈ hsupp_Icc.toFinset.image (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)),
          P.roots.count z := by
      rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
      exact Finset.sum_congr rfl fun θ _ ↦ hord θ
    rw [trigZeroCount_def, finsum_mem_eq_sum _ hsupp_Icc, hcongr, Polynomial.rootCountInArc_def]
    let p_arc : ℂ → Prop := fun z ↦
      ∃ t ∈ Set.Icc α β,
        Complex.exp (t * Complex.I) = Complex.exp (Polynomial.angleTwoPi z * Complex.I)
    have hsub_arc : hsupp_Icc.toFinset.image (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) ⊆
        @Finset.filter ℂ p_arc (Classical.decPred _) P.roots.toFinset := by
      intro z hz; rw [Finset.mem_image] at hz; obtain ⟨θ, hθ, rfl⟩ := hz
      rw [Set.Finite.mem_toFinset] at hθ
      have hpos : 0 < P.roots.count (Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [← hord θ]; exact Nat.pos_iff_ne_zero.mpr hθ.2
      have hmem_roots : Complex.exp ((θ : ℂ) * Complex.I) ∈ P.roots.toFinset :=
        Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hpos)
      rw [Finset.mem_filter]
      refine ⟨hmem_roots, θ, hθ.1, ?_⟩
      have hnorm1 : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      simpa [hnorm1] using (Polynomial.norm_mul_exp_angleTwoPi_mul_I
        (Complex.exp ((θ : ℂ) * Complex.I))).symm
    have hsum_card :
        ∑ z ∈ @Finset.filter ℂ p_arc (Classical.decPred _) P.roots.toFinset, P.roots.count z =
          (P.roots.filter p_arc).card := by
      let S := @Finset.filter ℂ p_arc (Classical.decPred _) P.roots.toFinset
      have hgen : ∀ m : Multiset ℂ, (∀ z ∈ m, z ∈ S ↔ p_arc z) →
          ∑ z ∈ S, m.count z = (m.filter p_arc).card := by
        intro m hiff
        induction m using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          have hsum_add : ∑ z ∈ S, (a ::ₘ t).count z =
              (∑ z ∈ S, t.count z) + ∑ z ∈ S, (if a = z then 1 else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Multiset.count_cons, add_comm]
            by_cases haz : a = z
            · subst haz; simp [add_comm]
            · simp [haz, Ne.symm haz]
          by_cases ha : p_arc a
          · have haS : a ∈ S := (hiff a (Multiset.mem_cons_self _ _)).mpr ha
            rw [Multiset.filter_cons_of_pos _ ha, Multiset.card_cons, hsum_add, Finset.sum_ite_eq,
              ite_eq_left haS, ih fun z hz ↦ hiff z (Multiset.mem_cons_of_mem hz)]
          · have haS : a ∉ S := fun h ↦ ha ((hiff a (Multiset.mem_cons_self _ _)).mp h)
            rw [Multiset.filter_cons_of_neg _ ha, hsum_add, Finset.sum_ite_eq, ite_eq_right haS,
              add_zero, ih fun z hz ↦ hiff z (Multiset.mem_cons_of_mem hz)]
      refine hgen P.roots fun z hz ↦ ?_
      simp only [S, Finset.mem_filter, Multiset.mem_toFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hz, h⟩⟩
    calc
      ∑ z ∈ hsupp_Icc.toFinset.image (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)),
          P.roots.count z
        ≤ ∑ z ∈ @Finset.filter ℂ p_arc (Classical.decPred _) P.roots.toFinset, P.roots.count z :=
          Finset.sum_le_sum_of_subset hsub_arc
      _ = (P.roots.filter p_arc).card := hsum_card
      _ = @Multiset.countP ℂ p_arc (Classical.decPred _) P.roots :=
          (@Multiset.countP_eq_card_filter ℂ p_arc (Classical.decPred _) P.roots).symm
  have hP_arc := P.rootCountInArc_sub_le hP0 (by rw [hdeg]; omega) hαβ
  rw [hdeg, hH_eq] at hP_arc
  have hcast : (trigZeroCount T α β : ℝ) ≤ P.rootCountInArc α β := by exact_mod_cast hcount_le
  have halg : ((2 * m : ℕ) : ℝ) * (β - α) / (2 * Real.pi) = (m : ℝ) * (β - α) / Real.pi := by
    push_cast; field_simp [Real.pi_ne_zero]
  rw [halg] at hP_arc
  push_cast at hP_arc ⊢
  linarith

/-- **Trigonometric Erdős–Turán inequality** (Soundararajan sharpened form, `4 / √π`):
for every $m \in \mathbb{N}$, every $T$ satisfying `IsExtremalCosTrigPoly m T`, and every closed
interval $I = [\alpha, \beta] \subseteq [0, 2\pi]$,
$N(I, T) - \frac{m(\beta - \alpha)}{\pi} \le \frac{4}{\sqrt{\pi}} \sqrt{2 m \log H(T)}$. -/
theorem trigZeroCount_sub_le {m : ℕ} {T : ℝ → ℂ} (hT : IsExtremalCosTrigPoly m T)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    (trigZeroCount T α β : ℝ) - (m : ℝ) * (β - α) / Real.pi ≤
      (4 / Real.sqrt Real.pi) * Real.sqrt (2 * (m : ℝ) * Real.log (trigMaxNorm T)) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨σ, a, hσ, hform⟩ := (isExtremalCosTrigPoly_def 0 T).mp hT
    have hne : ∀ θ : ℝ, T θ ≠ 0 := fun θ ↦ by
      rw [hform θ]
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, neg_zero, zero_add, zero_sub,
        show Finset.Icc (1 : ℤ) (-1) = ∅ by decide, Finset.sum_empty, add_zero]
      rcases hσ with rfl | rfl <;> norm_num
    have hcnt0 : trigZeroCount T α β = 0 := by
      rw [trigZeroCount_def]
      exact finsum_mem_of_eqOn_zero fun θ _ ↦ by
        simp [analyticOrderNatAt,
          (hT.analyticOnNhd θ (Set.mem_univ θ)).analyticOrderAt_eq_zero.2 (hne θ)]
    simp [hcnt0]
  obtain ⟨P, hdeg, hP0, hH_eq, _, hord⟩ := hT.exists_polynomial hm
  rcases eq_or_lt_of_le (show β - α ≤ 2 * Real.pi by linarith) with hfull | hlt
  · have ha0 : α = 0 := by linarith
    have hb2 : β = 2 * Real.pi := by linarith
    subst ha0 hb2
    exact trigZeroCount_zero_two_pi_sub_le hm hT hdeg hP0 hH_eq hord
  · exact trigZeroCount_lt_two_pi_sub_le hm hT hdeg hP0 hH_eq hord hαβ hlt

/-- **Trigonometric Erdős–Turán inequality** (Soundararajan constant $8 / \pi$):
for every $m \in \mathbb{N}$, every $T$ satisfying `IsExtremalCosTrigPoly m T`, and every closed
interval $I = [\alpha, \beta] \subseteq [0, 2\pi]$,
$N(I, T) - \frac{m(\beta - \alpha)}{\pi} \le \frac{8}{\pi} \sqrt{2 m \log H(T)}$. -/
theorem trigZeroCount_sub_le_soundararajan {m : ℕ} {T : ℝ → ℂ} (hT : IsExtremalCosTrigPoly m T)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    (trigZeroCount T α β : ℝ) - (m : ℝ) * (β - α) / Real.pi ≤
      (8 / Real.pi) * Real.sqrt (2 * (m : ℝ) * Real.log (trigMaxNorm T)) := by
  refine (trigZeroCount_sub_le hT hα hαβ hβ).trans ?_
  have hpi_lt : 4 / Real.sqrt Real.pi ≤ 8 / Real.pi := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
    rw [div_le_div_iff₀ hsqrt_pos hpi_pos]
    have hle : Real.pi ≤ 2 * Real.sqrt Real.pi := by
      rw [← sq_le_sq₀ hpi_pos.le (by positivity), mul_pow, Real.sq_sqrt hpi_pos.le]
      nlinarith [Real.pi_lt_four]
    linarith
  exact mul_le_mul_of_nonneg_right hpi_lt (Real.sqrt_nonneg _)

end Real
end
