module

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
public import Mathlib.Data.Nat.Nth

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Large-Argument Asymptotics, Non-Pole Indices, and Caputo Calculus of Mittag-Leffler Functions

Develops arbitrary-order negative-axis asymptotic expansions, Gamma pole avoidance and exponent
disjointness, fractional-order negative-axis bounds, and single-mode Riemann–Liouville and Caputo
fractional calculus identities for the real one- and two-parameter Mittag-Leffler functions
$E_\alpha$ and $E_{\alpha, \beta}$:

1. **Exact $p$-term recursive shift expansion (`Real.mittagLeffler_neg_eq_sum_add`)**:
   for $\alpha > 0$, $\beta \in \mathbb{R}$, $p \in \mathbb{N}$, and $\eta > 0$,
   $$E_{\alpha, \beta}(-\eta) = \sum_{l=1}^p (-1)^{l+1} \Gamma(\beta - \alpha l)^{-1} \eta^{-l}
     + (-1)^p \eta^{-p} E_{\alpha, \beta - \alpha p}(-\eta),$$
   where poles of $\Gamma$ vanish automatically via Mathlib's totalized $\Gamma(-k) = 0$.
2. **Large-argument asymptotic remainder bounds (`Real.exists_abs_mittagLeffler_neg_sub_sum_le`)**:
   for $0 < \alpha < 2$, $\beta \in \mathbb{R}$, and $p \in \mathbb{N}$, uniform
   $O(\eta^{-p}(1 + \eta)^{-1})$ and $O(\eta^{-(p+1)})$ bounds on $(0, \infty)$, together with
   $p = 1$ specializations at $\beta = 1, 2$.
3. **Gamma pole characterization and frequency index arithmetic**: characterization of
   $\Gamma(x)^{-1} = 0$, infinitude and canonical strictly increasing enumeration
   `Real.nonPoleIndex` of $\{l \ge 1 : 1 - \alpha l, 2 - \alpha l \notin -\mathbb{N}\}$ for
   $\alpha \in (0, 2) \setminus \{1\}$, and disjointness $\alpha m_1 \neq \alpha m_2 - 1$ for
   $\alpha > 1$.
4. **Fractional-order negative-axis bounds and single-mode Caputo derivatives**:
   interpolated bounds $\xi^{1 - \theta} |E_{\alpha, \alpha}(-\xi)| \le C / (1 + \xi)$ for
   $\theta \in [0, 1]$, shifted bounds for $E_{\alpha, \alpha + 1 - \beta}(-\xi)$ and
   $E_{\alpha, 2}(-\xi)$, the power-kernel derivative
   `Real.hasDerivAt_mul_mittagLeffler_two_mul_rpow`, the Riemann–Liouville Beta-series identity
   `MeasureTheory.riemannLiouvilleIntegral_rpow_mul_mittagLeffler`, the order-$1$ Caputo identity
   ${}^C D_{0^+}^\beta (s \mapsto E_\alpha(w s^\alpha))(t) = w t^{\alpha - \beta}
   E_{\alpha, \alpha + 1 - \beta}(w t^\alpha)$, and the second-order Caputo eigenidentities for
   $E_\alpha(w s^\alpha)$ ($1 < \alpha < 2$) and $s E_{\alpha, 2}(w s^\alpha)$ ($0 < \alpha < 2$).
5. **Concrete witnesses and sharpness checks**: explicit $C = 1$ remainder witnesses at
   $\alpha = 1, \beta \in \{1, 2\}$, pole sharpness at $\alpha = 1$, exponent-collision witnesses at
   $\alpha \in \{1, 1/2\}$, and nonzero vs. zero first- and second-order Caputo derivative
   witnesses.

## Main declarations

- `Real.mittagLeffler_neg_eq_sum_add`, `Real.exists_abs_mittagLeffler_neg_sub_sum_le`,
  `Real.exists_abs_mittagLeffler_neg_sub_sum_le_div_pow`,
  `Real.exists_abs_mittagLeffler_one_neg_sub_le`, `Real.exists_abs_mittagLeffler_two_neg_sub_le`:
  exact $p$-term recursive shift expansion, large-$\eta$ remainder bounds, and $p = 1$
  specializations.
- `Real.inv_Gamma_eq_zero_iff`, `Real.inv_Gamma_ne_zero_iff`, `Real.infinite_nonPoleIndices`,
  `Real.nonPoleIndex`, `Real.nonPoleIndex_def`, `Real.nonPoleIndex_pos`,
  `Real.strictMono_nonPoleIndex`, `Real.tendsto_nonPoleIndex_atTop`,
  `Real.inv_Gamma_one_sub_mul_nonPoleIndex_ne_zero`,
  `Real.inv_Gamma_two_sub_mul_nonPoleIndex_ne_zero`, `Real.range_nonPoleIndex`,
  `Real.mul_nat_ne_mul_nat_sub_one`: Gamma pole characterization, non-pole enumeration, and exponent
  disjointness.
- `Real.mul_mittagLeffler_self`, `Real.exists_abs_mul_mittagLeffler_self_neg_le_uniform`,
  `Real.exists_abs_mul_mittagLeffler_sub_inv_Gamma_le`,
  `Real.exists_abs_mul_mittagLeffler_add_one_sub_neg_le`,
  `Real.exists_abs_mul_mittagLeffler_two_neg_le`,
  `Real.hasDerivAt_mul_mittagLeffler_two_mul_rpow`: fractional-order negative-axis estimates and
  derivative of $s \mapsto s E_{\alpha, 2}(w s^\alpha)$.
- `MeasureTheory.riemannLiouvilleIntegral_rpow_mul_mittagLeffler`,
  `MeasureTheory.caputoDeriv_mittagLefflerOne_mul_rpow`,
  `MeasureTheory.caputoDerivOrder_two_mittagLefflerOne_mul_rpow`,
  `MeasureTheory.caputoDerivOrder_two_mul_mittagLeffler_two`: single-mode Riemann–Liouville and
  first- and second-order Caputo derivative identities.
- `Real.abs_mittagLeffler_one_one_neg_sub_le`, `Real.abs_mittagLeffler_one_two_neg_sub_le`,
  `Real.nonPoleSet_one_eq_empty`, `Real.exists_mul_nat_eq_mul_nat_sub_one`,
  `MeasureTheory.caputoDeriv_mittagLefflerOne_one_pos_witness`,
  `MeasureTheory.caputoDerivOrder_two_three_halves_pos_witness`: positive and sharpness witnesses.

## References

* Masahiro Yamamoto, *Decay rates and initial values for time-fractional diffusion-wave
  equations*, arXiv:2103.06013 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Real

/-! ### Recursive Shift Expansion and Large-Argument Asymptotics -/

/-- Exact $p$-term recursive shift identity along the negative real axis: for $\alpha > 0$,
$\beta \in \mathbb{R}$, $p \in \mathbb{N}$, and $\eta > 0$,
$$E_{\alpha, \beta}(-\eta) = \sum_{l=1}^p (-1)^{l+1} \Gamma(\beta - \alpha l)^{-1} \eta^{-l} +
  (-1)^p \eta^{-p} E_{\alpha, \beta - \alpha p}(-\eta).$$ -/
theorem mittagLeffler_neg_eq_sum_add {α : ℝ} (hα : 0 < α) (β : ℝ) (p : ℕ) {η : ℝ} (hη : 0 < η) :
    mittagLeffler α β (-η) =
      (∑ l ∈ Finset.Icc 1 p,
        (-1 : ℝ) ^ (l + 1) * (Real.Gamma (β - α * l))⁻¹ * η ^ (-(l : ℝ))) +
      (-1 : ℝ) ^ p * η ^ (-(p : ℝ)) * mittagLeffler α (β - α * p) (-η) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hshift := mul_mittagLeffler_add_left hα (β - α * ((p + 1 : ℕ) : ℝ)) (-η)
    have hparam : α + (β - α * ((p + 1 : ℕ) : ℝ)) = β - α * (p : ℝ) := by
      push_cast; ring
    rw [hparam] at hshift
    have hstep : mittagLeffler α (β - α * (p : ℝ)) (-η) =
        (Real.Gamma (β - α * ((p + 1 : ℕ) : ℝ)))⁻¹ * η⁻¹ -
          η⁻¹ * mittagLeffler α (β - α * ((p + 1 : ℕ) : ℝ)) (-η) := by
      have hmul := congrArg (fun z : ℝ ↦ (-η⁻¹) * z) hshift
      have hlhs : (-η⁻¹) * ((-η) * mittagLeffler α (β - α * (p : ℝ)) (-η)) =
          mittagLeffler α (β - α * (p : ℝ)) (-η) := by
        have hne : η ≠ 0 := hη.ne'
        field_simp [hne]
      rw [hlhs] at hmul
      linarith
    have hpow : η ^ (-((p + 1 : ℕ) : ℝ)) = η ^ (-(p : ℝ)) * η⁻¹ := by
      rw [show (-((p + 1 : ℕ) : ℝ)) = -(p : ℝ) + (-1 : ℝ) by push_cast; ring,
        Real.rpow_add hη, Real.rpow_neg_one]
    have hsign_sum : (-1 : ℝ) ^ (p + 1 + 1) = (-1 : ℝ) ^ p := by
      rw [show p + 1 + 1 = p + 2 by ring, pow_add]; norm_num
    have hsign_rem : (-1 : ℝ) ^ (p + 1) = -((-1 : ℝ) ^ p) := by
      rw [pow_succ]; ring
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1), hpow, hsign_sum, hsign_rem]
    rw [ih, hstep]
    ring

/-- Uniform large-$\eta$ asymptotic remainder bound: for $0 < \alpha < 2$, $\beta \in \mathbb{R}$,
and $p \in \mathbb{N}$, there exists $C > 0$ such that for all $\eta > 0$,
$$\left|E_{\alpha, \beta}(-\eta) - \sum_{l=1}^p (-1)^{l+1} \Gamma(\beta - \alpha l)^{-1} \eta^{-l}
  \right| \le \frac{C}{\eta^p (1 + \eta)}.$$ -/
theorem exists_abs_mittagLeffler_neg_sub_sum_le {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (β : ℝ) (p : ℕ) :
    ∃ C > 0, ∀ η : ℝ, 0 < η →
      |mittagLeffler α β (-η) -
        ∑ l ∈ Finset.Icc 1 p,
          (-1 : ℝ) ^ (l + 1) * (Real.Gamma (β - α * l))⁻¹ * η ^ (-(l : ℝ))| ≤
        C / (η ^ p * (1 + η)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_mittagLeffler_neg_le_div_one_add hα hα2 (β - α * p)
  refine ⟨C, hC, fun η hη ↦ ?_⟩
  rw [mittagLeffler_neg_eq_sum_add hα β p hη, add_sub_cancel_left, abs_mul, abs_mul,
    show |(-1 : ℝ) ^ p| = 1 by simp, one_mul, Real.rpow_neg hη.le, Real.rpow_natCast,
    abs_of_pos (inv_pos.mpr (pow_pos hη p))]
  calc (η ^ p)⁻¹ * |mittagLeffler α (β - α * p) (-η)|
      ≤ (η ^ p)⁻¹ * (C / (1 + η)) :=
        mul_le_mul_of_nonneg_left (hbd η hη.le) (inv_nonneg.mpr (pow_nonneg hη.le p))
    _ = C / (η ^ p * (1 + η)) := by
        rw [div_eq_mul_inv, mul_comm (η ^ p)⁻¹, mul_assoc, ← mul_inv, mul_comm (1 + η),
          ← div_eq_mul_inv]

/-- Pure inverse-power asymptotic remainder corollary: for $0 < \alpha < 2$, $\beta \in \mathbb{R}$,
and $p \in \mathbb{N}$, there exists $C > 0$ such that for all $\eta > 0$,
$$\left|E_{\alpha, \beta}(-\eta) - \sum_{l=1}^p (-1)^{l+1} \Gamma(\beta - \alpha l)^{-1} \eta^{-l}
  \right| \le \frac{C}{\eta^{p + 1}}.$$ -/
theorem exists_abs_mittagLeffler_neg_sub_sum_le_div_pow {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (β : ℝ) (p : ℕ) :
    ∃ C > 0, ∀ η : ℝ, 0 < η →
      |mittagLeffler α β (-η) -
        ∑ l ∈ Finset.Icc 1 p,
          (-1 : ℝ) ^ (l + 1) * (Real.Gamma (β - α * l))⁻¹ * η ^ (-(l : ℝ))| ≤
        C / η ^ (p + 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_mittagLeffler_neg_sub_sum_le hα hα2 β p
  refine ⟨C, hC, fun η hη ↦ (hbd η hη).trans ?_⟩
  refine div_le_div_of_nonneg_left hC.le (pow_pos hη (p + 1)) ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hη.le p)

private lemma sum_Icc_one_one_eq (α β η : ℝ) :
    (∑ l ∈ Finset.Icc (1 : ℕ) 1,
      (-1 : ℝ) ^ (l + 1) * (Real.Gamma (β - α * l))⁻¹ * η ^ (-(l : ℝ))) =
      (Real.Gamma (β - α))⁻¹ / η := by
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one,
    Real.rpow_neg_one, div_eq_mul_inv]
  norm_num

/-- One-term ($p = 1$) large-argument asymptotic remainder bound at $\beta = 1$: for
$0 < \alpha < 2$, there exists $C > 0$ such that for all $\eta > 0$,
$|E_{\alpha, 1}(-\eta) - \Gamma(1 - \alpha)^{-1} / \eta| \le C / (\eta (1 + \eta))$. -/
theorem exists_abs_mittagLeffler_one_neg_sub_le {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ η : ℝ, 0 < η →
      |mittagLeffler α 1 (-η) - (Real.Gamma (1 - α))⁻¹ / η| ≤ C / (η * (1 + η)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_mittagLeffler_neg_sub_sum_le hα hα2 1 1
  refine ⟨C, hC, fun η hη ↦ ?_⟩
  have h := hbd η hη
  rw [sum_Icc_one_one_eq α 1 η, pow_one] at h
  exact h

/-- One-term ($p = 1$) large-argument asymptotic remainder bound at $\beta = 2$: for
$0 < \alpha < 2$, there exists $C > 0$ such that for all $\eta > 0$,
$|E_{\alpha, 2}(-\eta) - \Gamma(2 - \alpha)^{-1} / \eta| \le C / (\eta (1 + \eta))$. -/
theorem exists_abs_mittagLeffler_two_neg_sub_le {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ η : ℝ, 0 < η →
      |mittagLeffler α 2 (-η) - (Real.Gamma (2 - α))⁻¹ / η| ≤ C / (η * (1 + η)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_mittagLeffler_neg_sub_sum_le hα hα2 2 1
  refine ⟨C, hC, fun η hη ↦ ?_⟩
  have h := hbd η hη
  rw [sum_Icc_one_one_eq α 2 η, pow_one] at h
  exact h

/-! ### Gamma Pole Characterization, Non-Pole Indices, and Exponent Disjointness -/

/-- Characterization of vanishing of the reciprocal real Gamma function:
$\Gamma(x)^{-1} = 0$ if and only if $x \in -\mathbb{N}$. -/
theorem inv_Gamma_eq_zero_iff (x : ℝ) : (Real.Gamma x)⁻¹ = 0 ↔ ∃ k : ℕ, x = -(k : ℝ) :=
  inv_eq_zero.trans (Real.Gamma_eq_zero_iff x)

/-- Characterization of nonvanishing of the reciprocal real Gamma function:
$\Gamma(x)^{-1} \neq 0$ if and only if $x \notin -\mathbb{N}$. -/
theorem inv_Gamma_ne_zero_iff (x : ℝ) : (Real.Gamma x)⁻¹ ≠ 0 ↔ ∀ k : ℕ, x ≠ -(k : ℝ) := by
  rw [ne_eq, inv_Gamma_eq_zero_iff, not_exists]

private lemma not_exists_mul_nat_consecutive {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1)
    (n : ℕ) :
    (∀ k : ℕ, α * (n : ℝ) ≠ (k : ℝ)) ∨ (∀ k : ℕ, α * ((n + 1 : ℕ) : ℝ) ≠ (k : ℝ)) := by
  by_contra h
  push Not at h
  rcases h with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  have hdiff : α = (k₂ : ℝ) - (k₁ : ℝ) := by
    have hmul : α * ((n + 1 : ℕ) : ℝ) - α * (n : ℝ) = α := by push_cast; ring
    linarith
  have hk_lt : k₁ < k₂ := by
    rw [← Nat.cast_lt (α := ℝ)]; linarith
  have hk_lt2 : k₂ < k₁ + 2 := by
    rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
  have hk_eq : k₂ = k₁ + 1 := by omega
  apply hα1
  rw [hdiff, hk_eq]
  push_cast
  ring

/-- For $\alpha \in (0, 2) \setminus \{1\}$, infinitely many positive integers $l \ge 1$ avoid the
poles $-\mathbb{N}$ of both $\Gamma(1 - \alpha l)$ and $\Gamma(2 - \alpha l)$. -/
theorem infinite_nonPoleIndices {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    {l : ℕ | 0 < l ∧ (∀ k : ℕ, 1 - α * (l : ℝ) ≠ -(k : ℝ)) ∧
      (∀ k : ℕ, 2 - α * (l : ℝ) ≠ -(k : ℝ))}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  have havoid : ∀ l : ℕ, 0 < l → (∀ k : ℕ, α * (l : ℝ) ≠ (k : ℝ)) →
      0 < l ∧ (∀ k : ℕ, 1 - α * (l : ℝ) ≠ -(k : ℝ)) ∧
        (∀ k : ℕ, 2 - α * (l : ℝ) ≠ -(k : ℝ)) := by
    intro l hl hno
    refine ⟨hl, fun k hk ↦ hno (k + 1) ?_, fun k hk ↦ hno (k + 2) ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  rcases not_exists_mul_nat_consecutive hα hα2 hα1 (N + 1) with h1 | h2
  · exact ⟨N + 1, havoid (N + 1) (Nat.succ_pos N) h1, by omega⟩
  · exact ⟨N + 2, havoid (N + 2) (Nat.succ_pos (N + 1)) h2, by omega⟩

/-- Canonical strictly increasing enumeration of the positive integers $l \ge 1$ avoiding the
Gamma poles $1 - \alpha l \in -\mathbb{N}$ and $2 - \alpha l \in -\mathbb{N}$. -/
noncomputable def nonPoleIndex (α : ℝ) (m : ℕ) : ℕ :=
  Nat.nth (fun l : ℕ ↦ 0 < l ∧ (∀ k : ℕ, 1 - α * (l : ℝ) ≠ -(k : ℝ)) ∧
    (∀ k : ℕ, 2 - α * (l : ℝ) ≠ -(k : ℝ))) m

/-- Definitional unfolding of `Real.nonPoleIndex`. -/
lemma nonPoleIndex_def (α : ℝ) (m : ℕ) :
    nonPoleIndex α m =
      Nat.nth (fun l : ℕ ↦ 0 < l ∧ (∀ k : ℕ, 1 - α * (l : ℝ) ≠ -(k : ℝ)) ∧
        (∀ k : ℕ, 2 - α * (l : ℝ) ≠ -(k : ℝ))) m := rfl

/-- Every index `Real.nonPoleIndex α m` is strictly positive when
$\alpha \in (0, 2) \setminus \{1\}$. -/
theorem nonPoleIndex_pos {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) (m : ℕ) :
    0 < nonPoleIndex α m :=
  (Nat.nth_mem_of_infinite (infinite_nonPoleIndices hα hα2 hα1) m).1

/-- `Real.nonPoleIndex α` is strictly increasing when $\alpha \in (0, 2) \setminus \{1\}$. -/
theorem strictMono_nonPoleIndex {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    StrictMono (nonPoleIndex α) :=
  Nat.nth_strictMono (infinite_nonPoleIndices hα hα2 hα1)

/-- `Real.nonPoleIndex α m` diverges to $+\infty$ as $m \to \infty$ when
$\alpha \in (0, 2) \setminus \{1\}$. -/
theorem tendsto_nonPoleIndex_atTop {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    Tendsto (nonPoleIndex α) atTop atTop :=
  (strictMono_nonPoleIndex hα hα2 hα1).tendsto_atTop

/-- Nonvanishing of $\Gamma(1 - \alpha \cdot \mathrm{nonPoleIndex}(\alpha, m))^{-1}$ for
$\alpha \in (0, 2) \setminus \{1\}$. -/
theorem inv_Gamma_one_sub_mul_nonPoleIndex_ne_zero {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hα1 : α ≠ 1) (m : ℕ) :
    (Real.Gamma (1 - α * nonPoleIndex α m))⁻¹ ≠ 0 :=
  (inv_Gamma_ne_zero_iff _).mpr
    (Nat.nth_mem_of_infinite (infinite_nonPoleIndices hα hα2 hα1) m).2.1

/-- Nonvanishing of $\Gamma(2 - \alpha \cdot \mathrm{nonPoleIndex}(\alpha, m))^{-1}$ for
$\alpha \in (0, 2) \setminus \{1\}$. -/
theorem inv_Gamma_two_sub_mul_nonPoleIndex_ne_zero {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hα1 : α ≠ 1) (m : ℕ) :
    (Real.Gamma (2 - α * nonPoleIndex α m))⁻¹ ≠ 0 :=
  (inv_Gamma_ne_zero_iff _).mpr
    (Nat.nth_mem_of_infinite (infinite_nonPoleIndices hα hα2 hα1) m).2.2

/-- Range characterization of `Real.nonPoleIndex α` for $\alpha \in (0, 2) \setminus \{1\}$. -/
theorem range_nonPoleIndex {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (hα1 : α ≠ 1) :
    Set.range (nonPoleIndex α) =
      {l : ℕ | 0 < l ∧ (∀ k : ℕ, 1 - α * (l : ℝ) ≠ -(k : ℝ)) ∧
        (∀ k : ℕ, 2 - α * (l : ℝ) ≠ -(k : ℝ))} :=
  Nat.range_nth_of_infinite (infinite_nonPoleIndices hα hα2 hα1)

/-- Exponent disjointness for $\alpha > 1$: $\alpha m_1 \neq \alpha m_2 - 1$ for all
$m_1, m_2 \in \mathbb{N}$ (in particular for $1 < \alpha < 2$). -/
theorem mul_nat_ne_mul_nat_sub_one {α : ℝ} (hα1 : 1 < α) (m₁ m₂ : ℕ) :
    α * (m₁ : ℝ) ≠ α * (m₂ : ℝ) - 1 := by
  intro heq
  have hdiff : α * ((m₂ : ℝ) - (m₁ : ℝ)) = 1 := by linarith
  have hm_lt : m₁ < m₂ := by
    rw [← Nat.cast_lt (α := ℝ)]
    nlinarith
  have hd_ge : (1 : ℝ) ≤ (m₂ : ℝ) - (m₁ : ℝ) := by
    have : m₁ + 1 ≤ m₂ := hm_lt
    have hle : ((m₁ + 1 : ℕ) : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr this
    push_cast at hle
    linarith
  nlinarith

/-! ### Fractional-Order Negative-Axis Bounds (`0 < α < 2`) -/

/-- Parameter-shift identity at $\beta = 0$: $x E_{\alpha, \alpha}(x) = E_{\alpha, 0}(x)$ for
$\alpha > 0$ and $x \in \mathbb{R}$. -/
theorem mul_mittagLeffler_self {α : ℝ} (hα : 0 < α) (x : ℝ) :
    x * mittagLeffler α α x = mittagLeffler α 0 x := by
  have h := mul_mittagLeffler_add_left hα 0 x
  rwa [add_zero, Real.Gamma_zero, inv_zero, sub_zero] at h

/-- Uniform interpolated bound on $E_{\alpha, \alpha}(-\xi)$: for $0 < \alpha < 2$, there exists
$C > 0$ independent of $\theta \in [0, 1]$ such that for all $\theta \in [0, 1]$ and $\xi \ge 0$,
$\xi^{1 - \theta} |E_{\alpha, \alpha}(-\xi)| \le C / (1 + \xi)$. -/
theorem exists_abs_mul_mittagLeffler_self_neg_le_uniform {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ ξ : ℝ, 0 ≤ ξ →
      ξ ^ (1 - θ) * |mittagLeffler α α (-ξ)| ≤ C / (1 + ξ) := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := exists_abs_mittagLeffler_neg_le_div_one_add hα hα2 0
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_abs_mittagLeffler_neg_le_div_one_add hα hα2 α
  refine ⟨max C₀ C₁, lt_of_lt_of_le hC₀ (le_max_left _ _), fun θ hθ ξ hξ ↦ ?_⟩
  rcases hξ.eq_or_lt with rfl | hξpos
  · rcases hθ.2.eq_or_lt with rfl | hθ1
    · rw [sub_self, Real.rpow_zero, one_mul]
      exact (hbd₁ 0 le_rfl).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by linarith))
    · rw [Real.zero_rpow (sub_ne_zero.mpr hθ1.ne'), zero_mul]
      exact div_nonneg (le_trans hC₀.le (le_max_left _ _)) (by linarith)
  · rcases le_or_gt ξ 1 with hξ1 | hξ1
    · have hrpow : ξ ^ (1 - θ) ≤ 1 := Real.rpow_le_one hξpos.le hξ1 (sub_nonneg.mpr hθ.2)
      calc ξ ^ (1 - θ) * |mittagLeffler α α (-ξ)|
          ≤ 1 * |mittagLeffler α α (-ξ)| := mul_le_mul_of_nonneg_right hrpow (abs_nonneg _)
        _ = |mittagLeffler α α (-ξ)| := one_mul _
        _ ≤ C₁ / (1 + ξ) := hbd₁ ξ hξpos.le
        _ ≤ max C₀ C₁ / (1 + ξ) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by linarith)
    · have hrpow : ξ ^ (1 - θ) ≤ ξ := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hξ1.le (by linarith [hθ.1] : 1 - θ ≤ 1)
      have hneg : -(ξ * mittagLeffler α α (-ξ)) = mittagLeffler α 0 (-ξ) := by
        rw [← mul_mittagLeffler_self hα (-ξ)]; ring
      have hmul_eq : ξ * |mittagLeffler α α (-ξ)| = |mittagLeffler α 0 (-ξ)| := by
        rw [← hneg, abs_neg, abs_mul, abs_of_pos hξpos]
      calc ξ ^ (1 - θ) * |mittagLeffler α α (-ξ)|
          ≤ ξ * |mittagLeffler α α (-ξ)| := mul_le_mul_of_nonneg_right hrpow (abs_nonneg _)
        _ = |mittagLeffler α 0 (-ξ)| := hmul_eq
        _ ≤ C₀ / (1 + ξ) := hbd₀ ξ hξpos.le
        _ ≤ max C₀ C₁ / (1 + ξ) :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)

/-- Shifted difference decay bound: for $0 < \alpha < 2$ and $\beta \in \mathbb{R}$, there exists
$C > 0$ such that for all $\xi \ge 0$,
$|(-\xi) E_{\alpha, \alpha + 1 - \beta}(-\xi) + \Gamma(1 - \beta)^{-1}| \le C / (1 + \xi)$. -/
theorem exists_abs_mul_mittagLeffler_sub_inv_Gamma_le {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (β : ℝ) :
    ∃ C > 0, ∀ ξ : ℝ, 0 ≤ ξ →
      |(-ξ) * mittagLeffler α (α + 1 - β) (-ξ) + (Real.Gamma (1 - β))⁻¹| ≤ C / (1 + ξ) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_mittagLeffler_neg_le_div_one_add hα hα2 (1 - β)
  refine ⟨C, hC, fun ξ hξ ↦ ?_⟩
  have hshift := mul_mittagLeffler_add_left hα (1 - β) (-ξ)
  rw [show α + (1 - β) = α + 1 - β by ring] at hshift
  have heq : (-ξ) * mittagLeffler α (α + 1 - β) (-ξ) + (Real.Gamma (1 - β))⁻¹ =
      mittagLeffler α (1 - β) (-ξ) := by linarith
  rw [heq]
  exact hbd ξ hξ

/-- Uniform boundedness of $\xi E_{\alpha, \alpha + 1 - \beta}(-\xi)$ on $[0, \infty)$: for
$0 < \alpha < 2$ and $\beta \in \mathbb{R}$, there exists $C > 0$ such that for all $\xi \ge 0$,
$|\xi E_{\alpha, \alpha + 1 - \beta}(-\xi)| \le C$. -/
theorem exists_abs_mul_mittagLeffler_add_one_sub_neg_le {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (β : ℝ) :
    ∃ C > 0, ∀ ξ : ℝ, 0 ≤ ξ → |ξ * mittagLeffler α (α + 1 - β) (-ξ)| ≤ C := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_abs_mul_mittagLeffler_sub_inv_Gamma_le hα hα2 β
  refine ⟨C₀ + |(Real.Gamma (1 - β))⁻¹|, by positivity, fun ξ hξ ↦ ?_⟩
  have h1 : |ξ * mittagLeffler α (α + 1 - β) (-ξ)| =
      |(-ξ) * mittagLeffler α (α + 1 - β) (-ξ)| := by
    rw [neg_mul, abs_neg]
  have htri : |(-ξ) * mittagLeffler α (α + 1 - β) (-ξ)| ≤
      |(-ξ) * mittagLeffler α (α + 1 - β) (-ξ) + (Real.Gamma (1 - β))⁻¹| +
        |(Real.Gamma (1 - β))⁻¹| := by
    simpa using norm_sub_le
      ((-ξ) * mittagLeffler α (α + 1 - β) (-ξ) + (Real.Gamma (1 - β))⁻¹)
      (Real.Gamma (1 - β))⁻¹
  have hdiv : C₀ / (1 + ξ) ≤ C₀ :=
    div_le_self hC₀.le (by linarith)
  linarith [hbd ξ hξ]

/-- Uniform negative-axis bounds for $\xi E_{\alpha, 2}(-\xi)$: for $0 < \alpha < 2$, there exists
$C > 0$ such that for all $\xi \ge 0$, $\xi |E_{\alpha, 2}(-\xi)| \le C$ and
$|(-\xi) E_{\alpha, 2}(-\xi) + \Gamma(2 - \alpha)^{-1}| \le C / (1 + \xi)$. -/
theorem exists_abs_mul_mittagLeffler_two_neg_le {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ ξ : ℝ, 0 ≤ ξ →
      ξ * |mittagLeffler α 2 (-ξ)| ≤ C ∧
      |(-ξ) * mittagLeffler α 2 (-ξ) + (Real.Gamma (2 - α))⁻¹| ≤ C / (1 + ξ) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_abs_mul_mittagLeffler_add_one_sub_neg_le hα hα2 (α - 1)
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_abs_mul_mittagLeffler_sub_inv_Gamma_le hα hα2 (α - 1)
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun ξ hξ ↦ ?_⟩
  have ha1 : α + 1 - (α - 1) = 2 := by ring
  have h1a : 1 - (α - 1) = 2 - α := by ring
  refine ⟨?_, ?_⟩
  · have h := hbd₁ ξ hξ
    rw [ha1, abs_mul, abs_of_nonneg hξ] at h
    exact h.trans (le_max_left _ _)
  · have h := hbd₂ ξ hξ
    rw [ha1, h1a] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by linarith))

/-- Power-kernel derivative of $s \mapsto s E_{\alpha, 2}(w s^\alpha)$ on $(0, \infty)$: for
$\alpha > 0$, $w \in \mathbb{R}$, and $t > 0$,
$\frac{\mathrm{d}}{\mathrm{d}s}\bigl(s E_{\alpha, 2}(w s^\alpha)\bigr)\big|_{s = t} =
E_\alpha(w t^\alpha)$. -/
theorem hasDerivAt_mul_mittagLeffler_two_mul_rpow {α : ℝ} (hα : 0 < α) (w : ℝ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s * mittagLeffler α 2 (w * s ^ α))
      (mittagLefflerOne α (w * t ^ α)) t := by
  have hd := hasDerivAt_rpow_mul_prabhakar hα 2 1 w ht
  have hfun : (fun s : ℝ ↦ s ^ ((2 : ℝ) - 1) * prabhakar α 2 1 (w * s ^ α)) =
      fun s : ℝ ↦ s * mittagLeffler α 2 (w * s ^ α) := by
    ext s
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, prabhakar_one_gamma]
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  rw [sub_self, Real.rpow_zero, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, prabhakar_one_gamma,
    mittagLefflerOne_def]

end Real

namespace MeasureTheory

/-! ### Single-Mode Riemann–Liouville and Caputo Derivative Identities -/

private lemma integrableOn_sub_rpow_mul_rpow_Ioo {p q t : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (p - 1) * s ^ (q - 1)) (Ioo 0 t) := by
  have hI : IntervalIntegrable (fun s : ℝ ↦ |s - 0| ^ (q - 1) * |s - t| ^ (p - 1)) volume 0 t :=
    TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (by linarith) (by linarith)
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hI).congr_fun
    (fun s hs ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [sub_zero, abs_of_pos hs.1, abs_of_neg (sub_neg.mpr hs.2), neg_sub, mul_comm]

private lemma integral_sub_rpow_mul_rpow_Ioo {p q t : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    (∫ s in Ioo 0 t, (t - s) ^ (p - 1) * s ^ (q - 1)) =
      Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) * t ^ (p + q - 1) := by
  have hG : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  have hrl := riemannLiouvilleIntegral_sub_rpow hp (by linarith : -1 < q - 1) ht
  rw [riemannLiouvilleIntegral_def] at hrl
  have heq : (∫ s in Ioo (0 : ℝ) t, ((t - s) ^ (p - 1) / Real.Gamma p) • (s - 0) ^ (q - 1)) =
      (Real.Gamma p)⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ (p - 1) * s ^ (q - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_eq_mul, sub_zero]
    ring
  rw [heq, show q - 1 + 1 = q by ring, show p + (q - 1) + 1 = p + q by ring,
    show p + (q - 1) = p + q - 1 by ring, sub_zero] at hrl
  have hmul := congrArg (Real.Gamma p * ·) hrl
  rwa [← mul_assoc, mul_inv_cancel₀ hG.ne', one_mul, ← mul_assoc, mul_div_assoc'] at hmul

private lemma rl_ml_term_eq_on {α p q w s t : ℝ} (hs : s ∈ Ioo 0 t) (k : ℕ) :
    ((t - s) ^ (p - 1) / Real.Gamma p) *
        (s ^ (q - 1) * ((w * s ^ α) ^ k / Real.Gamma (α * (k : ℝ) + q))) =
      (w ^ k / (Real.Gamma p * Real.Gamma (α * (k : ℝ) + q))) *
        ((t - s) ^ (p - 1) * s ^ (α * (k : ℝ) + q - 1)) := by
  have hs0 : 0 < s := hs.1
  rw [mul_pow, ← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs0.le]
  have hpow : s ^ (q - 1) * s ^ (α * (k : ℝ)) = s ^ (α * (k : ℝ) + q - 1) := by
    rw [← Real.rpow_add hs0]; congr 1; ring
  linear_combination (w ^ k / (Real.Gamma p * Real.Gamma (α * (k : ℝ) + q))) *
    (t - s) ^ (p - 1) * hpow

/-- **Riemann–Liouville Beta-series identity for Mittag-Leffler power kernels**: for $\alpha > 0$,
$p > 0$, $q > 0$, $w \in \mathbb{R}$, and $t > 0$,
$$(I_{0^+}^p (s \mapsto s^{q - 1} E_{\alpha, q}(w s^\alpha)))(t) =
  t^{p + q - 1} E_{\alpha, p + q}(w t^\alpha).$$ -/
theorem riemannLiouvilleIntegral_rpow_mul_mittagLeffler {α p q : ℝ}
    (hα : 0 < α) (hp : 0 < p) (hq : 0 < q) (w : ℝ) {t : ℝ} (ht : 0 < t) :
    riemannLiouvilleIntegral p 0
        (fun s : ℝ ↦ s ^ (q - 1) * Real.mittagLeffler α q (w * s ^ α)) t =
      t ^ (p + q - 1) * Real.mittagLeffler α (p + q) (w * t ^ α) := by
  have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  let F : ℕ → ℝ → ℝ := fun k s ↦
    ((t - s) ^ (p - 1) / Real.Gamma p) *
      (s ^ (q - 1) * ((w * s ^ α) ^ k / Real.Gamma (α * (k : ℝ) + q)))
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo 0 t) := fun k ↦ by
    have hbase := integrableOn_sub_rpow_mul_rpow_Ioo hp (by positivity : 0 < α * (k : ℝ) + q) ht
    exact IntegrableOn.congr_fun
      (hbase.const_mul (w ^ k / (Real.Gamma p * Real.Gamma (α * (k : ℝ) + q))))
      (fun s hs ↦ (rl_ml_term_eq_on hs k).symm) measurableSet_Ioo
  have hF_eval : ∀ k : ℕ, (∫ s in Ioo 0 t, F k s) =
      t ^ (p + q - 1) * ((w * t ^ α) ^ k / Real.Gamma (α * (k : ℝ) + (p + q))) := fun k ↦ by
    have hk : 0 < α * (k : ℝ) + q := by positivity
    have hGk : 0 < Real.Gamma (α * (k : ℝ) + q) := Real.Gamma_pos_of_pos hk
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ rl_ml_term_eq_on hs k,
      integral_const_mul, integral_sub_rpow_mul_rpow_Ioo hp hk ht]
    have hpow : t ^ (p + (α * (k : ℝ) + q) - 1) = t ^ (p + q - 1) * (t ^ α) ^ k := by
      rw [show p + (α * (k : ℝ) + q) - 1 = (p + q - 1) + α * (k : ℝ) by ring,
        Real.rpow_add ht, Real.rpow_mul ht.le, Real.rpow_natCast]
    rw [hpow, show p + (α * (k : ℝ) + q) = α * (k : ℝ) + (p + q) by ring, mul_pow]
    field_simp [hGp.ne', hGk.ne']
  have hF_norm : ∀ k : ℕ, (∫ s in Ioo 0 t, ‖F k s‖) =
      t ^ (p + q - 1) * ((|w| * t ^ α) ^ k / Real.Gamma (α * (k : ℝ) + (p + q))) := fun k ↦ by
    have hk : 0 < α * (k : ℝ) + q := by positivity
    have hGk : 0 < Real.Gamma (α * (k : ℝ) + q) := Real.Gamma_pos_of_pos hk
    have hnorm_eq : (∫ s in Ioo 0 t, ‖F k s‖) =
        (|w| ^ k / (Real.Gamma p * Real.Gamma (α * (k : ℝ) + q))) *
          ∫ s in Ioo 0 t, (t - s) ^ (p - 1) * s ^ (α * (k : ℝ) + q - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp only [F]
      rw [rl_ml_term_eq_on hs k, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul,
        abs_of_pos hGp, abs_of_pos hGk,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _)
          (Real.rpow_pos_of_pos hs.1 _))]
    rw [hnorm_eq, integral_sub_rpow_mul_rpow_Ioo hp hk ht]
    have hpow : t ^ (p + (α * (k : ℝ) + q) - 1) = t ^ (p + q - 1) * (t ^ α) ^ k := by
      rw [show p + (α * (k : ℝ) + q) - 1 = (p + q - 1) + α * (k : ℝ) by ring,
        Real.rpow_add ht, Real.rpow_mul ht.le, Real.rpow_natCast]
    rw [hpow, show p + (α * (k : ℝ) + q) = α * (k : ℝ) + (p + q) by ring, mul_pow]
    field_simp [hGp.ne', hGk.ne']
  have hF_sum : Summable fun k : ℕ ↦ ∫ s in Ioo 0 t, ‖F k s‖ := by
    simp_rw [hF_norm]
    exact (Real.hasSum_mittagLeffler hα (p + q) (|w| * t ^ α)).summable.mul_left
      (t ^ (p + q - 1))
  have htsum := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hint_eq : riemannLiouvilleIntegral p 0
        (fun s : ℝ ↦ s ^ (q - 1) * Real.mittagLeffler α q (w * s ^ α)) t =
      ∫ s in Ioo 0 t, ∑' k : ℕ, F k s := by
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp only [F]
    rw [smul_eq_mul, ← (Real.hasSum_mittagLeffler hα q (w * s ^ α)).tsum_eq,
      ← tsum_mul_left, ← tsum_mul_left]
  rw [hint_eq, ← htsum]
  simp_rw [hF_eval]
  rw [tsum_mul_left, (Real.hasSum_mittagLeffler hα (p + q) (w * t ^ α)).tsum_eq]

/-- **Single-mode Caputo fractional derivative of $s \mapsto E_\alpha(w s^\alpha)$**: for
$\alpha > 0$, $\beta < 1$, $w \in \mathbb{R}$, and $t > 0$,
$$({}^C D_{0^+}^\beta (s \mapsto E_\alpha(w s^\alpha)))(t) =
  w t^{\alpha - \beta} E_{\alpha, \alpha + 1 - \beta}(w t^\alpha).$$ -/
theorem caputoDeriv_mittagLefflerOne_mul_rpow {α β : ℝ} (hα : 0 < α) (hβ : β < 1)
    (w : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDeriv β 0 (fun s ↦ Real.mittagLefflerOne α (w * s ^ α)) t =
      w * t ^ (α - β) * Real.mittagLeffler α (α + 1 - β) (w * t ^ α) := by
  have hcongr : caputoDeriv β 0 (fun s ↦ Real.mittagLefflerOne α (w * s ^ α)) t =
      riemannLiouvilleIntegral (1 - β) 0
        (w • fun s : ℝ ↦ s ^ (α - 1) * Real.mittagLeffler α α (w * s ^ α)) t := by
    rw [caputoDeriv_def]
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [(Real.hasDerivAt_mittagLefflerOne_mul_rpow hα w hs.1).deriv, mul_assoc]
  rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα (sub_pos.mpr hβ) hα w ht,
    show (1 - β) + α - 1 = α - β by ring, show (1 - β) + α = α + 1 - β by ring, mul_assoc]

/-- **Second-order single-mode Caputo derivative of $s \mapsto E_\alpha(w s^\alpha)$**: for
$1 < \alpha < 2$, $w \in \mathbb{R}$, and $t > 0$,
$$({}^C D_{0^+}^{2, \alpha} (s \mapsto E_\alpha(w s^\alpha)))(t) = w E_\alpha(w t^\alpha).$$ -/
theorem caputoDerivOrder_two_mittagLefflerOne_mul_rpow {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (w : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDerivOrder 2 α 0 (fun s ↦ Real.mittagLefflerOne α (w * s ^ α)) t =
      w * Real.mittagLefflerOne α (w * t ^ α) := by
  have hα : 0 < α := lt_trans zero_lt_one hα1
  let f₁ : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne α (w * s ^ α)
  have hcongr : caputoDerivOrder 2 α 0 f₁ t =
      riemannLiouvilleIntegral (2 - α) 0
        (w • fun s : ℝ ↦ s ^ ((α - 1) - 1) * Real.mittagLeffler α (α - 1) (w * s ^ α)) t := by
    rw [caputoDerivOrder_def, Nat.cast_ofNat]
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have hev : deriv f₁ =ᶠ[𝓝 s]
        fun r : ℝ ↦ w * (r ^ (α - 1) * Real.prabhakar α α 1 (w * r ^ α)) := by
      filter_upwards [Ioi_mem_nhds hs.1] with r hr
      rw [Real.prabhakar_one_gamma, ← mul_assoc]
      exact (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα w hr).deriv
    have hd2 : HasDerivAt
        (fun r : ℝ ↦ w * (r ^ (α - 1) * Real.prabhakar α α 1 (w * r ^ α)))
        (w * (s ^ (α - 2) * Real.prabhakar α (α - 1) 1 (w * s ^ α))) s :=
      (Real.hasDerivAt_rpow_mul_prabhakar hα α 1 w hs.1).const_mul w
    have hiter : iteratedDeriv 2 f₁ s =
        w * (s ^ (α - 2) * Real.prabhakar α (α - 1) 1 (w * s ^ α)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hd2.congr_of_eventuallyEq hev).deriv
    rw [hiter, Real.prabhakar_one_gamma]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [show α - 2 = (α - 1) - 1 by ring]
  rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα (sub_pos.mpr hα2) (sub_pos.mpr hα1) w ht,
    show (2 : ℝ) - α + (α - 1) - 1 = 0 by ring, Real.rpow_zero, one_mul,
    show (2 : ℝ) - α + (α - 1) = 1 by ring, Real.mittagLefflerOne_def]

/-- **Second-order single-mode Caputo derivative of $s \mapsto s E_{\alpha, 2}(w s^\alpha)$**:
for $0 < \alpha < 2$ (in particular $1 < \alpha < 2$), $w \in \mathbb{R}$, and $t > 0$,
$$({}^C D_{0^+}^{2, \alpha} (s \mapsto s E_{\alpha, 2}(w s^\alpha)))(t) =
  w\,\bigl(t E_{\alpha, 2}(w t^\alpha)\bigr).$$ -/
theorem caputoDerivOrder_two_mul_mittagLeffler_two {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (w : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDerivOrder 2 α 0 (fun s ↦ s * Real.mittagLeffler α 2 (w * s ^ α)) t =
      w * (t * Real.mittagLeffler α 2 (w * t ^ α)) := by
  let f₁ : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne α (w * s ^ α)
  let f₂ : ℝ → ℝ := fun s ↦ s * Real.mittagLeffler α 2 (w * s ^ α)
  have hcongr : caputoDerivOrder 2 α 0 f₂ t = caputoDeriv (α - 1) 0 f₁ t := by
    rw [caputoDerivOrder_def, caputoDeriv_def, Nat.cast_ofNat,
      show (2 : ℝ) - α = 1 - (α - 1) by ring]
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have hev : deriv f₂ =ᶠ[𝓝 s] f₁ := by
      filter_upwards [Ioi_mem_nhds hs.1] with r hr
      exact (Real.hasDerivAt_mul_mittagLeffler_two_mul_rpow hα w hr).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  rw [hcongr, caputoDeriv_mittagLefflerOne_mul_rpow hα (by linarith : α - 1 < 1) w ht,
    show α - (α - 1) = 1 by ring, Real.rpow_one, show α + 1 - (α - 1) = 2 by ring, mul_assoc]

end MeasureTheory

namespace Real

/-! ### Concrete Evaluation and Sharpness Witnesses -/

/-- Explicit $p = 1$ remainder witness at $\alpha = 1, \beta = 1$: for all $\eta > 0$,
$|E_{1, 1}(-\eta) - \sum_{l=1}^1 (-1)^{l+1} \Gamma(1 - l)^{-1} \eta^{-l}| \le
(\eta (1 + \eta))^{-1}$,
since the $l = 1$ coefficient vanishes at the pole $\Gamma(0)^{-1} = 0$ and $e^{-\eta}$ decays
super-polynomially. -/
theorem abs_mittagLeffler_one_one_neg_sub_le {η : ℝ} (hη : 0 < η) :
    |mittagLeffler 1 1 (-η) -
      ∑ l ∈ Finset.Icc (1 : ℕ) 1,
        (-1 : ℝ) ^ (l + 1) * (Real.Gamma (1 - (1 : ℝ) * l))⁻¹ * η ^ (-(l : ℝ))| ≤
      1 / (η * (1 + η)) := by
  rw [sum_Icc_one_one_eq 1 1 η, sub_self, Real.Gamma_zero, inv_zero, zero_div, sub_zero,
    mittagLeffler_one_one, abs_of_pos (Real.exp_pos (-η)), Real.exp_neg, one_div]
  refine inv_anti₀ (mul_pos hη (by linarith)) ?_
  have hcubic : (η - 2) ^ 2 * (η + 1) + 2 > 0 := by positivity
  have hpoly : η * (1 + η) ≤ 1 + η + η ^ 2 / 2 + η ^ 3 / 6 := by nlinarith
  have hexp : 1 + η + η ^ 2 / 2 + η ^ 3 / 6 ≤ Real.exp η := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      Real.sum_le_exp_of_nonneg hη.le 4
  linarith

/-- Explicit $p = 1$ remainder witness at $\alpha = 1, \beta = 2$: for all $\eta > 0$,
$|E_{1, 2}(-\eta) - \eta^{-1}| \le (\eta (1 + \eta))^{-1}$. -/
theorem abs_mittagLeffler_one_two_neg_sub_le {η : ℝ} (hη : 0 < η) :
    |mittagLeffler 1 2 (-η) - η⁻¹| ≤ 1 / (η * (1 + η)) := by
  have hmul := mul_mittagLeffler_one_two (-η)
  have hdiff : mittagLeffler 1 2 (-η) - η⁻¹ = -(Real.exp (-η) / η) := by
    field_simp [hη.ne']
    linarith
  rw [hdiff, abs_neg, abs_div, abs_of_pos (Real.exp_pos (-η)), abs_of_pos hη]
  have hbd : Real.exp (-η) ≤ 1 / (1 + η) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp η])
  calc Real.exp (-η) / η ≤ (1 / (1 + η)) / η := div_le_div_of_nonneg_right hbd hη.le
    _ = 1 / (η * (1 + η)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, ← mul_inv, mul_comm, ← one_div]

/-- Pole sharpness witness at $\alpha = 1$: every integer $l \ge 1$ hits a pole
$1 - l \in -\mathbb{N}$ of $\Gamma$, so the non-pole index set is empty at $\alpha = 1$ and
$\alpha \neq 1$ is sharp in `Real.infinite_nonPoleIndices`. -/
theorem nonPoleSet_one_eq_empty :
    {l : ℕ | 0 < l ∧ (∀ k : ℕ, 1 - (1 : ℝ) * (l : ℝ) ≠ -(k : ℝ)) ∧
      (∀ k : ℕ, 2 - (1 : ℝ) * (l : ℝ) ≠ -(k : ℝ))} = ∅ := by
  ext l
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hl h1 _
  apply h1 (l - 1)
  have hle : 1 ≤ l := hl
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- Exponent-disjointness sharpness witness: at $\alpha = 1$ and $\alpha = 1/2$, colliding pairs
$(m_1, m_2) \in \mathbb{N}^2$ with $\alpha m_1 = \alpha m_2 - 1$ exist, showing $1 < \alpha$ is
sharp in `Real.mul_nat_ne_mul_nat_sub_one`. -/
theorem exists_mul_nat_eq_mul_nat_sub_one :
    (∃ m₁ m₂ : ℕ, (1 : ℝ) * (m₁ : ℝ) = (1 : ℝ) * (m₂ : ℝ) - 1) ∧
      (∃ m₁ m₂ : ℕ, (1 / 2 : ℝ) * (m₁ : ℝ) = (1 / 2 : ℝ) * (m₂ : ℝ) - 1) :=
  ⟨⟨0, 1, by norm_num⟩, ⟨0, 2, by norm_num⟩⟩

end Real

namespace MeasureTheory

/-- Concrete positive vs. zero Caputo derivative witness: for $\alpha = 1, \beta = 1/2, t = 1$, the
active mode $w = 1$ satisfies $0 < ({}^C D_{0^+}^{1/2} (s \mapsto E_1(s)))(1)$, whereas the zero
mode $w = 0$ has vanishing Caputo derivative. -/
theorem caputoDeriv_mittagLefflerOne_one_pos_witness :
    0 < caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ Real.mittagLefflerOne 1 (1 * s ^ (1 : ℝ))) 1 ∧
      caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ Real.mittagLefflerOne 1 (0 * s ^ (1 : ℝ))) 1 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [caputoDeriv_mittagLefflerOne_mul_rpow one_pos (by norm_num) 1 one_pos,
      Real.one_rpow, one_mul, one_mul]
    exact Real.mittagLeffler_pos one_pos (by norm_num) (by norm_num)
  · rw [caputoDeriv_mittagLefflerOne_mul_rpow one_pos (by norm_num) 0 one_pos,
      zero_mul, zero_mul]

/-- Concrete positive vs. zero second-order Caputo derivative witnesses at $\alpha = 3/2$ and
$t = 1$: both single modes $E_{3/2}(s^{3/2})$ and $s E_{3/2, 2}(s^{3/2})$ have strictly positive
Caputo derivative at $w = 1$ and vanish at $w = 0$. -/
theorem caputoDerivOrder_two_three_halves_pos_witness :
    0 < caputoDerivOrder 2 (3 / 2) 0
        (fun s : ℝ ↦ Real.mittagLefflerOne (3 / 2) (1 * s ^ (3 / 2 : ℝ))) 1 ∧
      0 < caputoDerivOrder 2 (3 / 2) 0
        (fun s : ℝ ↦ s * Real.mittagLeffler (3 / 2) 2 (1 * s ^ (3 / 2 : ℝ))) 1 ∧
      caputoDerivOrder 2 (3 / 2) 0
        (fun s : ℝ ↦ Real.mittagLefflerOne (3 / 2) (0 * s ^ (3 / 2 : ℝ))) 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [caputoDerivOrder_two_mittagLefflerOne_mul_rpow (by norm_num) (by norm_num) 1 one_pos,
      Real.one_rpow, one_mul, one_mul, Real.mittagLefflerOne_def]
    exact Real.mittagLeffler_pos (by norm_num) one_pos (by norm_num)
  · rw [caputoDerivOrder_two_mul_mittagLeffler_two (by norm_num) (by norm_num) 1 one_pos,
      Real.one_rpow, one_mul, one_mul, one_mul]
    exact Real.mittagLeffler_pos (by norm_num) (by norm_num) (by norm_num)
  · rw [caputoDerivOrder_two_mittagLefflerOne_mul_rpow (by norm_num) (by norm_num) 0 one_pos,
      zero_mul]

end MeasureTheory
