module

public import PaperLib.Probability.Percolation.PivotalRusso
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Downward Boundary, Uniform $p$-Biased Log-Sobolev Inequality, and Transitive Sharp Threshold

Building on `PaperLib.Probability.Percolation.PivotalRusso` and
`PaperLib.Probability.Percolation.BernoulliProduct`, this module establishes:

1. **Downward boundary and the Margulis–Russo $h_g$ formula**:
   the downward boundary size `ProbabilityTheory.downBoundarySize`, its minimum positive value
   `ProbabilityTheory.minPosDownBoundarySize`, the weighted boundary identity
   $p \frac{d}{dp}\mathbb{P}_p(A) = \mathbb{E}_p[h_A]$, and the Margulis–Russo boundary lower
   bound (Margulis 1974; Russo 1982).
2. **Uniform $p$-biased logarithmic Sobolev inequality**:
   the two-point Bernoulli entropy `ProbabilityTheory.bernoulliEnt`, the sharp 1-bit uniform
   log-Sobolev inequality `ProbabilityTheory.bernoulliEnt_sq_le_half_sq_sub` with constant $1/2$
   independent of $p \in [0, 1]$ (Diaconis–Saloff-Coste 1996; Kudekar–Kumar–Mondelli–Pfister–
   Şaşoğlu–Urbanke 2017), and its tensorization
   `ProbabilityTheory.cubeEnt_sq_le_half_sum_sq_coordDiff` on $(\iota \to \mathrm{Bool},
   \mathbb{P}_p)$.
3. **Rossignol–Talagrand martingale inequality and transitive sharp threshold**:
   the martingale variance–influence inequality (Talagrand 1994; Rossignol 2006), the transitive
   derivative lower bound $\frac{d}{dp}\mathbb{P}_p(A) \ge \mathbb{P}_p(A)(1 - \mathbb{P}_p(A))
   \log_2 |\iota|$, the integrated odds and probability decay below the median $p^*$ (Kudekar et al.
   2017), and a concrete non-degenerate 3-variable majority witness.

## Main declarations

- `ProbabilityTheory.downBoundarySize`, `ProbabilityTheory.minPosDownBoundarySize`,
  `ProbabilityTheory.mul_deriv_multilinearExt_const_eq_integral_downBoundarySize`,
  `ProbabilityTheory.mul_bernoulliHomMeasure_real_downBoundarySize_ne_zero_le_deriv`:
  downward boundary size, minimal positive boundary size, and Margulis–Russo boundary identities.
- `ProbabilityTheory.bernoulliEnt`, `ProbabilityTheory.bernoulliEnt_nonneg`,
  `ProbabilityTheory.bernoulliEnt_sq_le_half_sq_sub`: 1-bit Bernoulli entropy and uniform
  logarithmic Sobolev inequality.
- `ProbabilityTheory.cubeEnt`, `ProbabilityTheory.cubeEnt_sq_le_half_sum_sq_coordDiff`:
  product-cube entropy and tensorized uniform logarithmic Sobolev inequality.
- `ProbabilityTheory.variance_mul_log_div_sum_coordInfluence_sq_le_half_totalInfluence`:
  Rossignol–Talagrand martingale variance–influence inequality.
- `ProbabilityTheory.transitive_sharp_threshold_deriv`,
  `ProbabilityTheory.transitive_sharp_threshold_odds_le`,
  `ProbabilityTheory.transitive_sharp_threshold_le`,
  `ProbabilityTheory.exists_transitive_sharp_threshold_witness`:
  derivative and integrated transitive sharp threshold bounds with a concrete witness.

## References

* Henry D. Pfister, Oscar Sprumont, Gilles Zémor, *From Bit to Block: Decoding on Erasure
  Channels*, arXiv:2501.05748 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal

private lemma measurableSet_pi_bool {ι : Type*} [Finite ι] (S : Set (ι → Bool)) :
    MeasurableSet S := by
  have h : (MeasurableSpace.pi : MeasurableSpace (ι → Bool)) = ⊤ := measurableSpace_pi_bool_eq_top
  rw [MeasurableSet, h]; trivial

/-! ### Part 1: Downward boundary and the Margulis–Russo boundary formula -/

section DownBoundary

/-- Number of boundary-exiting single-coordinate flips of $\omega$ when $\omega \in A$, and $0$
when $\omega \notin A$. -/
noncomputable def downBoundarySize {ι : Type*} [Fintype ι] (A : Set (ι → Bool))
    (ω : ι → Bool) : ℕ := by
  classical
  exact if ω ∈ A then (Finset.univ.filter fun i : ι ↦ setCoord ω i (!ω i) ∉ A).card else 0

/-- Definitional expansion of `downBoundarySize`. -/
theorem downBoundarySize_def {ι : Type*} [Fintype ι] (A : Set (ι → Bool)) (ω : ι → Bool)
    [Decidable (ω ∈ A)] [DecidablePred fun i : ι ↦ setCoord ω i (!ω i) ∉ A] :
    downBoundarySize A ω =
      if ω ∈ A then (Finset.univ.filter fun i : ι ↦ setCoord ω i (!ω i) ∉ A).card else 0 := by
  unfold downBoundarySize; split_ifs <;> [congr 2; rfl]

/-- Off the event $A$, `downBoundarySize A ω` vanishes. -/
@[simp]
theorem downBoundarySize_of_notMem {ι : Type*} [Fintype ι] {A : Set (ι → Bool)}
    {ω : ι → Bool} (hω : ω ∉ A) : downBoundarySize A ω = 0 := by
  classical
  rw [downBoundarySize_def]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hω h)

/-- On the event $A$, `downBoundarySize A ω` counts boundary-exiting single-coordinate flips. -/
theorem downBoundarySize_of_mem {ι : Type*} [Fintype ι] {A : Set (ι → Bool)}
    {ω : ι → Bool} (hω : ω ∈ A) [DecidablePred fun i : ι ↦ setCoord ω i (!ω i) ∉ A] :
    downBoundarySize A ω = (Finset.univ.filter fun i : ι ↦ setCoord ω i (!ω i) ∉ A).card := by
  classical
  rw [downBoundarySize_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hω)]

/-- For an increasing event $A$, `downBoundarySize A ω` counts the coordinates $i$ for which
$\omega \in A \cap \mathrm{Piv}_i(A)$. -/
theorem downBoundarySize_eq_card_pivotalSet {ι : Type*} [Fintype ι] {A : Set (ι → Bool)}
    (hA : IsUpperSet A) (ω : ι → Bool) [DecidablePred fun i : ι ↦ ω ∈ A ∩ pivotalSet A i] :
    downBoundarySize A ω = (Finset.univ.filter fun i : ι ↦ ω ∈ A ∩ pivotalSet A i).card := by
  classical
  by_cases hω : ω ∈ A
  · rw [downBoundarySize_of_mem hω]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, mem_pivotalSet,
      hω, true_and]
    cases hi : ω i
    · have hfalse : setCoord ω i false = ω := by rw [← hi, setCoord_self]
      simp [hfalse, hω, hA (le_setCoord_true ω i) hω]
    · have htrue : setCoord ω i true = ω := by rw [← hi, setCoord_self]
      simp [htrue, hω]
  · rw [downBoundarySize_of_notMem hω]; symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun _ _ ↦ by simp [hω]

/-- Minimal positive value of `downBoundarySize A ω` across all $\omega : \iota \to \mathrm{Bool}$,
or $0$ if the boundary is empty. -/
noncomputable def minPosDownBoundarySize {ι : Type*} [Fintype ι] (A : Set (ι → Bool)) : ℕ :=
  sInf {k : ℕ | ∃ ω : ι → Bool, downBoundarySize A ω = k ∧ k ≠ 0}

/-- Definitional expansion of `minPosDownBoundarySize`. -/
theorem minPosDownBoundarySize_def {ι : Type*} [Fintype ι] (A : Set (ι → Bool)) :
    minPosDownBoundarySize A =
      sInf {k : ℕ | ∃ ω : ι → Bool, downBoundarySize A ω = k ∧ k ≠ 0} := by
  unfold minPosDownBoundarySize; rfl

/-- Any nonzero downward boundary size bounds `minPosDownBoundarySize A` from above. -/
theorem minPosDownBoundarySize_le {ι : Type*} [Fintype ι] {A : Set (ι → Bool)}
    {ω : ι → Bool} (hω : downBoundarySize A ω ≠ 0) :
    minPosDownBoundarySize A ≤ downBoundarySize A ω :=
  Nat.sInf_le ⟨ω, rfl, hω⟩

/-- Any uniform lower bound on positive downward boundary sizes bounds `minPosDownBoundarySize A`
from below whenever at least one positive boundary configuration exists. -/
theorem le_minPosDownBoundarySize_of_forall {ι : Type*} [Fintype ι] {A : Set (ι → Bool)}
    {m : ℕ} (hne : ∃ ω : ι → Bool, downBoundarySize A ω ≠ 0)
    (hm : ∀ ω : ι → Bool, downBoundarySize A ω ≠ 0 → m ≤ downBoundarySize A ω) :
    m ≤ minPosDownBoundarySize A := by
  rcases hne with ⟨ω₀, hω₀⟩
  exact le_csInf ⟨downBoundarySize A ω₀, ω₀, rfl, hω₀⟩ fun _ ⟨ω, h, hk⟩ ↦ by
    subst h; exact hm ω hk

/-- Every nonempty proper increasing event $A \subseteq (\iota \to \mathrm{Bool})$ admits a
configuration with strictly positive downward boundary size. -/
theorem exists_downBoundarySize_ne_zero_of_nonempty_of_ne_univ {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (hne : A.Nonempty) (hproper : A ≠ Set.univ) :
    ∃ ω : ι → Bool, downBoundarySize A ω ≠ 0 := by
  classical
  rcases hne with ⟨ω₀, hω₀⟩
  have htop : (fun _ : ι ↦ true) ∈ A := hA (fun _ ↦ Bool.le_true _) hω₀
  have hbot : (fun _ : ι ↦ false) ∉ A := fun h0 ↦
    hproper (Set.eq_univ_of_forall fun _ ↦ hA (fun _ ↦ Bool.false_le _) h0)
  suffices hstep : ∀ S : Finset ι, (fun j : ι ↦ decide (j ∈ S)) ∈ A →
      ∃ ω : ι → Bool, downBoundarySize A ω ≠ 0 from hstep Finset.univ (by simpa using htop)
  intro S
  induction S using Finset.induction with
  | empty => exact fun hmem ↦ False.elim (hbot (by simpa using hmem))
  | @insert a s has ih =>
    intro hmem
    by_cases hs : (fun j : ι ↦ decide (j ∈ s)) ∈ A
    · exact ih hs
    · refine ⟨fun j ↦ decide (j ∈ insert a s), ?_⟩
      rw [downBoundarySize_of_mem hmem, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      push Not; refine ⟨a, Finset.mem_univ a, ?_⟩
      have hflip : setCoord (fun j ↦ decide (j ∈ insert a s)) a
          (!((fun j ↦ decide (j ∈ insert a s)) a)) = fun j : ι ↦ decide (j ∈ s) := by
        ext j; by_cases hja : j = a
        · subst hja; simp [has]
        · rw [setCoord_of_ne _ _ hja]; simp [hja]
      rwa [hflip]

/-- Weighted Margulis–Russo boundary identity:
$p \frac{d}{dp}\Phi_A(p, \dots, p) = \int h_A(\omega)\, d\mathbb{P}_p(\omega)$. -/
theorem mul_deriv_multilinearExt_const_eq_integral_downBoundarySize {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (p : unitInterval) :
    (p : ℝ) * deriv (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s)) (p : ℝ) =
      ∫ ω, (downBoundarySize A ω : ℝ) ∂(bernoulliHomMeasure ι p) := by
  classical
  have hL : (p : ℝ) * deriv (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s)) (p : ℝ) =
      ∑ i : ι, (bernoulliHomMeasure ι p).real (A ∩ pivotalSet A i) := by
    rw [deriv_multilinearExt_const_eq_sum_pivotalSet_of_isUpperSet hA p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [bernoulliHomMeasure_def,
        bernoulliProdMeasure_real_inter_pivotalSet _ (measurableSet_pi_bool A) i]
  have hR : ∫ ω, (downBoundarySize A ω : ℝ) ∂(bernoulliHomMeasure ι p) =
      ∑ i : ι, (bernoulliHomMeasure ι p).real (A ∩ pivotalSet A i) := by
    rw [show (fun ω : ι → Bool ↦ (downBoundarySize A ω : ℝ)) =
        fun ω ↦ ∑ i : ι, (A ∩ pivotalSet A i).indicator (fun _ ↦ (1 : ℝ)) ω from by
      ext ω; rw [downBoundarySize_eq_card_pivotalSet hA ω, Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : ω ∈ A ∩ pivotalSet A i <;> simp [hi],
      integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite (μ := bernoulliHomMeasure ι p))]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [integral_indicator (measurableSet_pi_bool _), setIntegral_const, smul_eq_mul, mul_one]
  exact hL.trans hR.symm

/-- For $p > 0$, the derivative of $\mathbb{P}_p(A)$ equals $p^{-1} \mathbb{E}_p[h_A]$. -/
theorem deriv_multilinearExt_const_eq_inv_mul_integral_downBoundarySize {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    deriv (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s)) (p : ℝ) =
      (p : ℝ)⁻¹ * ∫ ω, (downBoundarySize A ω : ℝ) ∂(bernoulliHomMeasure ι p) := by
  rw [← mul_deriv_multilinearExt_const_eq_integral_downBoundarySize hA p,
    inv_mul_cancel_left₀ hp.ne']

/-- Margulis–Russo downward-boundary lower bound:
$m_A \, \mathbb{P}_p(h_A \ne 0) \le \frac{d}{dp}\mathbb{P}_p(A)$ for all $p \in [0, 1]$. -/
theorem mul_bernoulliHomMeasure_real_downBoundarySize_ne_zero_le_deriv {ι : Type*} [Fintype ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) (p : unitInterval) :
    (minPosDownBoundarySize A : ℝ) *
        (bernoulliHomMeasure ι p).real {ω | downBoundarySize A ω ≠ 0} ≤
      deriv (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s)) (p : ℝ) := by
  classical
  have hpos : ∀ q : unitInterval, 0 < (q : ℝ) →
      (minPosDownBoundarySize A : ℝ) *
          (bernoulliHomMeasure ι q).real {ω | downBoundarySize A ω ≠ 0} ≤
        deriv (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s)) (q : ℝ) := fun q hq ↦ by
    have hint_le : (minPosDownBoundarySize A : ℝ) *
          (bernoulliHomMeasure ι q).real {ω | downBoundarySize A ω ≠ 0} ≤
        ∫ ω, (downBoundarySize A ω : ℝ) ∂(bernoulliHomMeasure ι q) := by
      rw [show (minPosDownBoundarySize A : ℝ) *
            (bernoulliHomMeasure ι q).real {ω | downBoundarySize A ω ≠ 0} =
          ∫ ω, ({ω | downBoundarySize A ω ≠ 0} : Set (ι → Bool)).indicator
            (fun _ ↦ (minPosDownBoundarySize A : ℝ)) ω ∂(bernoulliHomMeasure ι q) from by
        rw [integral_indicator (measurableSet_pi_bool _), setIntegral_const, smul_eq_mul, mul_comm]]
      refine integral_mono (Integrable.of_finite (μ := bernoulliHomMeasure ι q))
        (Integrable.of_finite (μ := bernoulliHomMeasure ι q)) fun ω ↦ ?_
      by_cases hω : downBoundarySize A ω ≠ 0
      · rw [Set.indicator_of_mem hω]; exact Nat.cast_le.mpr (minPosDownBoundarySize_le hω)
      · rw [Set.indicator_of_notMem hω]; exact Nat.cast_nonneg _
    rw [deriv_multilinearExt_const_eq_inv_mul_integral_downBoundarySize hA hq]
    have hinv_ge : (1 : ℝ) ≤ (q : ℝ)⁻¹ := (one_le_inv₀ hq).mpr (unitInterval.le_one q)
    have hint_nn : 0 ≤ ∫ ω, (downBoundarySize A ω : ℝ) ∂(bernoulliHomMeasure ι q) :=
      integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have hmul : ∫ ω, (downBoundarySize A ω : ℝ) ∂(bernoulliHomMeasure ι q) ≤
        (q : ℝ)⁻¹ * ∫ ω, (downBoundarySize A ω : ℝ) ∂(bernoulliHomMeasure ι q) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv_ge hint_nn
    exact hint_le.trans hmul
  rcases eq_or_lt_of_le (unitInterval.nonneg p) with hp0 | hp0
  · let B : Set (ι → Bool) := {ω | downBoundarySize A ω ≠ 0}
    let lhs : ℝ → ℝ := fun s ↦ (minPosDownBoundarySize A : ℝ) * multilinearExt B (fun _ ↦ s)
    let rhs : ℝ → ℝ := fun s ↦ ∑ i : ι, multilinearExt (pivotalSet A i) (fun _ ↦ s)
    have hL_eq : ∀ q : unitInterval,
        lhs (q : ℝ) = (minPosDownBoundarySize A : ℝ) * (bernoulliHomMeasure ι q).real B :=
      fun q ↦ by dsimp only [lhs]; rw [multilinearExt_const_coe_eq_bernoulliHomMeasure_real]
    have hR_eq : ∀ q : unitInterval,
        rhs (q : ℝ) = deriv (fun t : ℝ ↦ multilinearExt A (fun _ ↦ t)) (q : ℝ) := fun q ↦ by
      rw [deriv_multilinearExt_const_eq_sum_pivotalSet_of_isUpperSet hA q]
      exact Finset.sum_congr rfl fun i _ ↦
        multilinearExt_const_coe_eq_bernoulliHomMeasure_real q (pivotalSet A i)
    have hcontL : Continuous lhs := continuous_const.mul
      ((contDiff_multilinearExt B).continuous.comp (continuous_pi fun _ ↦ continuous_id))
    have hcontR : Continuous rhs := continuous_finsetSum Finset.univ fun i _ ↦
      (contDiff_multilinearExt (pivotalSet A i)).continuous.comp
        (continuous_pi fun _ ↦ continuous_id)
    have hle_Ioc : ∀ s ∈ Set.Ioc (0 : ℝ) 1, lhs s ≤ rhs s := fun s hs ↦ by
      let qs : unitInterval := ⟨s, hs.1.le, hs.2⟩
      change lhs (qs : ℝ) ≤ rhs (qs : ℝ); rw [hL_eq qs, hR_eq qs]; exact hpos qs hs.1
    have h0 : lhs ((0 : unitInterval) : ℝ) ≤ rhs ((0 : unitInterval) : ℝ) :=
      le_on_closure hle_Ioc hcontL.continuousOn hcontR.continuousOn
        (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
    rw [hL_eq 0, hR_eq 0] at h0; have hp_eq : p = 0 := Subtype.ext hp0.symm
    subst hp_eq; exact h0
  · exact hpos p hp0

end DownBoundary

/-! ### Part 2: Uniform $p$-biased logarithmic Sobolev inequality -/

section UniformLogSobolev

/-- Two-point $p$-biased Bernoulli entropy
$\mathrm{Ent}_p(a, b) = (1 - p) a \log a + p b \log b -
((1 - p) a + p b) \log ((1 - p) a + p b)$. -/
noncomputable def bernoulliEnt (p : unitInterval) (a b : ℝ) : ℝ :=
  (1 - (p : ℝ)) * (a * Real.log a) + (p : ℝ) * (b * Real.log b) -
    ((1 - (p : ℝ)) * a + (p : ℝ) * b) * Real.log ((1 - (p : ℝ)) * a + (p : ℝ) * b)

/-- Definitional expansion of `bernoulliEnt`. -/
theorem bernoulliEnt_def (p : unitInterval) (a b : ℝ) :
    bernoulliEnt p a b =
      (1 - (p : ℝ)) * (a * Real.log a) + (p : ℝ) * (b * Real.log b) -
        ((1 - (p : ℝ)) * a + (p : ℝ) * b) * Real.log ((1 - (p : ℝ)) * a + (p : ℝ) * b) := by
  unfold bernoulliEnt; rfl

/-- Nonnegativity of `bernoulliEnt p a b` for $a, b \ge 0$ by convexity of $x \mapsto x \log x$. -/
theorem bernoulliEnt_nonneg (p : unitInterval) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ bernoulliEnt p a b := by
  rw [bernoulliEnt_def]
  have hconv := Real.convexOn_mul_log.2 ha hb (sub_nonneg.mpr (unitInterval.le_one p))
    (unitInterval.nonneg p) (by ring)
  simp only [smul_eq_mul] at hconv; linarith

private lemma neg_mul_log_le_half_of_pos {r : ℝ} (hr : 0 < r) : -(r * Real.log r) ≤ 1 / 2 := by
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos (Real.exp_pos 1) hr))
  rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hr.ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hr.le
  have hsimp : r * ((Real.exp 1 * r)⁻¹ - 1) = Real.exp (-1) - r := by
    rw [Real.exp_neg]; field_simp [hr.ne', (Real.exp_pos 1).ne']
  linarith [Real.exp_neg_one_lt_half]

private lemma bernoulliEnt_unit_aux {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℝ} (ht : 0 ≤ t) :
    p * (t ^ 2 * Real.log (t ^ 2)) - ((1 - p) + p * t ^ 2) * Real.log ((1 - p) + p * t ^ 2) ≤
      (1 / 2 : ℝ) * (t - 1) ^ 2 := by
  set q : ℝ := 1 - p; have hq : 0 < q := sub_pos.mpr hp1
  have hD : ∀ x : ℝ, 0 < q + p * x ^ 2 := fun x ↦ by positivity
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [sq, mul_zero, zero_mul, add_zero, zero_sub]
    linarith [neg_mul_log_le_half_of_pos hq]
  · let D : ℝ → ℝ := fun x ↦ q + p * x ^ 2
    let F : ℝ → ℝ := fun x ↦
      (1 / 2 : ℝ) * (x - 1) ^ 2 - (p * (x ^ 2 * Real.log (x ^ 2)) - D x * Real.log (D x))
    let F' : ℝ → ℝ := fun x ↦ (x - 1) - 2 * p * x * Real.log (x ^ 2 / D x)
    let F'' : ℝ → ℝ := fun x ↦
      1 - 2 * p * Real.log (x ^ 2 / D x) - 4 * p * (1 - p * (x ^ 2 / D x))
    have hdD : ∀ x : ℝ, HasDerivAt D (2 * p * x) x := fun x ↦
      (((hasDerivAt_pow 2 x).const_mul p).const_add q).congr_deriv (by norm_num; ring)
    have hF_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' x) x := fun x hx ↦ by
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
      have hd1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - 1) ^ 2) (x - 1) x :=
        ((HasDerivAt.pow ((hasDerivAt_id x).sub_const 1) 2).const_mul (1 / 2 : ℝ)).congr_deriv
          (by simp)
      have hd2 : HasDerivAt (fun y : ℝ ↦ p * (y ^ 2 * Real.log (y ^ 2)))
          (2 * p * x * (Real.log (x ^ 2) + 1)) x :=
        ((HasDerivAt.comp (h := fun y : ℝ ↦ y ^ 2) x
          (Real.hasDerivAt_mul_log hx2.ne') (hasDerivAt_pow 2 x)).const_mul p).congr_deriv
          (by norm_num; ring)
      have hd3 : HasDerivAt (fun y : ℝ ↦ D y * Real.log (D y))
          ((Real.log (D x) + 1) * (2 * p * x)) x :=
        HasDerivAt.comp (h := D) x (Real.hasDerivAt_mul_log (hD x).ne') (hdD x)
      exact (hd1.sub (hd2.sub hd3)).congr_deriv (by
        dsimp only [F']; rw [Real.log_div hx2.ne' (hD x).ne']; ring)
    have hF'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F' (F'' x) x := fun x hx ↦ by
      have hx_pos : 0 < x := hx; have hDx : 0 < D x := hD x
      have hdu : HasDerivAt (fun y : ℝ ↦ y ^ 2 / D y)
          ((2 * x * D x - x ^ 2 * (2 * p * x)) / (D x) ^ 2) x :=
        ((hasDerivAt_pow 2 x).fun_div (hdD x) hDx.ne').congr_deriv (by norm_num)
      have hdlog := hdu.log (div_pos (sq_pos_of_pos hx_pos) hDx).ne'
      have hdlin : HasDerivAt (fun y : ℝ ↦ 2 * p * y) (2 * p) x :=
        ((hasDerivAt_id x).const_mul (2 * p)).congr_deriv (by ring)
      exact (((hasDerivAt_id x).sub_const 1).fun_sub (hdlin.fun_mul hdlog)).congr_deriv (by
        dsimp only [F'', D]; field_simp [hx_pos.ne', hDx.ne']; ring)
    have hF''_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ F'' x := fun x hx ↦ by
      set u : ℝ := x ^ 2 / D x; have hu : 0 < u := div_pos (sq_pos_of_pos hx) (hD x)
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * p * u)
      rw [Real.log_mul (by positivity) hu.ne'] at h1
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * p))
      rw [Real.log_inv] at h2
      have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * p)
      have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * p)
      have h2'' : 2 * p * ((2 * p)⁻¹ - 1) = 1 - 2 * p := by field_simp [hp0.ne']
      dsimp only [F'']; change 0 ≤ 1 - 2 * p * Real.log u - 4 * p * (1 - p * u); nlinarith
    have hF'_mono : MonotoneOn F' (Set.Ioi (0 : ℝ)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0 : ℝ))
        (fun x hx ↦ (hF'_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hF'_deriv x (by simpa [interior_Ioi] using hx)).hasDerivWithinAt)
        (fun x hx ↦ hF''_nonneg x (by simpa [interior_Ioi] using hx))
    have hD1 : D 1 = 1 := by dsimp only [D, q]; ring
    have hF'1 : F' 1 = 0 := by simp [F', hD1]
    have hF1 : F 1 = 0 := by simp [F, hD1]
    have hF_nonneg : 0 ≤ F t := by
      rcases le_total t 1 with ht1 | ht1
      · have hanti : AntitoneOn F (Set.Ioc (0 : ℝ) 1) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (0 : ℝ) 1)
            (fun x hx ↦ (hF_deriv x hx.1).continuousAt.continuousWithinAt)
            (fun x hx ↦ (hF_deriv x (by rw [interior_Ioc] at hx; exact hx.1)).hasDerivWithinAt)
            (fun x hx ↦ by
              rw [interior_Ioc] at hx
              simpa [hF'1] using hF'_mono hx.1 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hx.2.le)
        linarith [hanti ⟨ht_pos, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1]
      · have hmono : MonotoneOn F (Set.Ici (1 : ℝ)) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ))
            (fun x hx ↦ (hF_deriv x (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt)
            (fun x hx ↦
              (hF_deriv x (zero_lt_one.trans (by simpa [interior_Ici] using hx))).hasDerivWithinAt)
            (fun x hx ↦ by
              simp only [interior_Ici, Set.mem_Ioi] at hx
              simpa [hF'1] using hF'_mono (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
                (zero_lt_one.trans hx) hx.le)
        linarith [hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) ht1 ht1]
    dsimp only [F, D] at hF_nonneg; linarith

/-- **1-bit Uniform $p$-Biased Logarithmic Sobolev Inequality** (Diaconis–Saloff-Coste 1996):
for every $p \in [0, 1]$ and $a, b \in \mathbb{R}$,
$\mathrm{Ent}_p(a^2, b^2) \le \frac{1}{2}(b - a)^2$, with constant $1/2$ independent of $p$. -/
theorem bernoulliEnt_sq_le_half_sq_sub (p : unitInterval) (a b : ℝ) :
    bernoulliEnt p (a ^ 2) (b ^ 2) ≤ (1 / 2 : ℝ) * (b - a) ^ 2 := by
  have habs : bernoulliEnt p (|a| ^ 2) (|b| ^ 2) = bernoulliEnt p (a ^ 2) (b ^ 2) := by
    simp [bernoulliEnt_def]
  have hdiff_le : (|b| - |a|) ^ 2 ≤ (b - a) ^ 2 := by
    have : a * b ≤ |a| * |b| := by rw [← abs_mul]; exact le_abs_self (a * b)
    nlinarith [sq_abs a, sq_abs b]
  rw [← habs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hdiff_le (by norm_num : (0 : ℝ) ≤ 1 / 2))
  set x : ℝ := |a|; set y : ℝ := |b|
  have hx : 0 ≤ x := abs_nonneg a; have hy : 0 ≤ y := abs_nonneg b
  rcases eq_or_lt_of_le (unitInterval.nonneg p) with hp0 | hp0
  · rw [bernoulliEnt_def, ← hp0]; simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self]
    positivity
  · rcases eq_or_lt_of_le (unitInterval.le_one p) with hp1 | hp1
    · rw [bernoulliEnt_def, hp1]; simp only [sub_self, zero_mul, one_mul, zero_add, sub_self]
      positivity
    · rcases eq_or_lt_of_le hx with hx0 | hx_pos
      · rw [← hx0, bernoulliEnt_def]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
          zero_add]
        rcases eq_or_lt_of_le hy with hy0 | hy_pos
        · simp [← hy0]
        · rw [Real.log_mul hp0.ne' (sq_pos_of_pos hy_pos).ne']
          nlinarith [neg_mul_log_le_half_of_pos hp0, sq_nonneg y]
      · set t : ℝ := y / x; have ht : 0 ≤ t := div_nonneg hy hx_pos.le
        have hy_eq : y = x * t := (mul_div_cancel₀ y hx_pos.ne').symm
        have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
        have hm_pos : 0 < (1 - (p : ℝ)) + (p : ℝ) * t ^ 2 := by
          have : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1; positivity
        have hhom : bernoulliEnt p (x ^ 2) (y ^ 2) =
            x ^ 2 * ((p : ℝ) * (t ^ 2 * Real.log (t ^ 2)) -
              ((1 - (p : ℝ)) + (p : ℝ) * t ^ 2) *
                Real.log ((1 - (p : ℝ)) + (p : ℝ) * t ^ 2)) := by
          rw [bernoulliEnt_def, hy_eq, mul_pow]
          have hterm_t : (x ^ 2 * t ^ 2) * Real.log (x ^ 2 * t ^ 2) =
              x ^ 2 * t ^ 2 * Real.log (x ^ 2) + x ^ 2 * (t ^ 2 * Real.log (t ^ 2)) := by
            rcases eq_or_lt_of_le ht with ht0 | ht_pos
            · rw [← ht0]; simp
            · rw [Real.log_mul hx2_pos.ne' (sq_pos_of_pos ht_pos).ne']; ring
          have hcomb : (1 - (p : ℝ)) * x ^ 2 + (p : ℝ) * (x ^ 2 * t ^ 2) =
              x ^ 2 * ((1 - (p : ℝ)) + (p : ℝ) * t ^ 2) := by ring
          rw [hterm_t, hcomb, Real.log_mul hx2_pos.ne' hm_pos.ne']; ring
        rw [hhom, hy_eq,
          show (1 / 2 : ℝ) * (x * t - x) ^ 2 = x ^ 2 * ((1 / 2 : ℝ) * (t - 1) ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left (bernoulliEnt_unit_aux hp0 hp1 ht) hx2_pos.le

/-- Entropy functional on the Boolean cube $(\iota \to \mathrm{Bool}, \mathbb{P}_p)$:
$\mathrm{Ent}_{\mathbb{P}_p}(g) = \mathbb{E}_p[g \log g] - \mathbb{E}_p[g] \log \mathbb{E}_p[g]$. -/
noncomputable def cubeEnt {ι : Type*} (p : unitInterval)
    (g : (ι → Bool) → ℝ) : ℝ :=
  ∫ ω, g ω * Real.log (g ω) ∂(bernoulliHomMeasure ι p) -
    (∫ ω, g ω ∂(bernoulliHomMeasure ι p)) *
      Real.log (∫ ω, g ω ∂(bernoulliHomMeasure ι p))

/-- Definitional expansion of `cubeEnt`. -/
theorem cubeEnt_def {ι : Type*} (p : unitInterval) (g : (ι → Bool) → ℝ) :
    cubeEnt p g =
      ∫ ω, g ω * Real.log (g ω) ∂(bernoulliHomMeasure ι p) -
        (∫ ω, g ω ∂(bernoulliHomMeasure ι p)) *
          Real.log (∫ ω, g ω ∂(bernoulliHomMeasure ι p)) := by
  unfold cubeEnt; rfl

private def bernWeight {ι : Type*} [Fintype ι] (p : unitInterval) (ω : ι → Bool) : ℝ :=
  ∏ i : ι, if ω i then (p : ℝ) else 1 - (p : ℝ)

private lemma bernWeight_nonneg {ι : Type*} [Fintype ι] (p : unitInterval) (ω : ι → Bool) :
    0 ≤ bernWeight p ω :=
  Finset.prod_nonneg fun i _ ↦ by
    cases ω i
    · simpa using sub_nonneg.mpr (unitInterval.le_one p)
    · simpa using unitInterval.nonneg p

private lemma bernWeight_pos {ι : Type*} [Fintype ι] {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (ω : ι → Bool) :
    0 < bernWeight p ω :=
  Finset.prod_pos fun i _ ↦ by
    cases ω i
    · simpa using sub_pos.mpr hp1
    · simpa using hp0

private lemma integral_bernoulliHomMeasure_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : unitInterval) (f : (ι → Bool) → ℝ) :
    ∫ ω, f ω ∂(bernoulliHomMeasure ι p) = ∑ ω : ι → Bool, bernWeight p ω * f ω := by
  rw [bernoulliHomMeasure_def, integral_bernoulliProdMeasure_fintype, tsum_fintype]; rfl

private lemma sum_bernWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : unitInterval) :
    ∑ ω : ι → Bool, bernWeight p ω = 1 := by
  have h := integral_bernoulliHomMeasure_eq_sum (ι := ι) p (fun _ ↦ (1 : ℝ))
  simp only [integral_const, probReal_univ, one_smul, mul_one] at h
  exact h.symm

private lemma bernoulliHomMeasure_real_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : unitInterval) (S : Set (ι → Bool)) :
    (bernoulliHomMeasure ι p).real S =
      ∑ ω : ι → Bool, bernWeight p ω * S.indicator (fun _ ↦ (1 : ℝ)) ω := by
  rw [← integral_bernoulliHomMeasure_eq_sum, integral_indicator (measurableSet_pi_bool S),
    setIntegral_const, smul_eq_mul, mul_one]

private lemma bernWeight_arrowCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : unitInterval) (ξ : α → Bool) :
    bernWeight p (Equiv.arrowCongr e (Equiv.refl Bool) ξ) = bernWeight p ξ := by
  unfold bernWeight
  rw [← e.prod_comp]
  exact Finset.prod_congr rfl fun k _ ↦ by simp

private lemma setCoord_arrowCongr {α β : Type*} (e : α ≃ β) (ξ : α → Bool) (k : α) (b : Bool) :
    setCoord (Equiv.arrowCongr e (Equiv.refl Bool) ξ) (e k) b =
      Equiv.arrowCongr e (Equiv.refl Bool) (setCoord ξ k b) := by
  ext i
  by_cases hik : i = e k
  · subst hik; simp
  · have hne : e.symm i ≠ k := fun heq ↦ hik (by rw [← heq, e.apply_symm_apply])
    rw [setCoord_of_ne _ _ hik]; simp [setCoord_of_ne _ _ hne]

private lemma integral_bernoulliHomMeasure_arrowCongr {α β : Type*} [Finite α] [Finite β]
    (e : α ≃ β) (p : unitInterval) (F : (β → Bool) → ℝ) :
    ∫ ω, F ω ∂(bernoulliHomMeasure β p) =
      ∫ ξ, F (Equiv.arrowCongr e (Equiv.refl Bool) ξ) ∂(bernoulliHomMeasure α p) := by
  classical
  cases nonempty_fintype α; cases nonempty_fintype β
  rw [integral_bernoulliHomMeasure_eq_sum, integral_bernoulliHomMeasure_eq_sum,
    ← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Bool))]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [bernWeight_arrowCongr e p ξ]

private lemma bernoulliHomMeasure_real_arrowCongr {α β : Type*} [Finite α] [Finite β]
    (e : α ≃ β) (p : unitInterval) (S : Set (β → Bool)) :
    (bernoulliHomMeasure β p).real S =
      (bernoulliHomMeasure α p).real (Equiv.arrowCongr e (Equiv.refl Bool) ⁻¹' S) := by
  classical
  cases nonempty_fintype α; cases nonempty_fintype β
  rw [bernoulliHomMeasure_real_eq_sum, bernoulliHomMeasure_real_eq_sum,
    ← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Bool))]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [bernWeight_arrowCongr e p ξ]
  by_cases h : Equiv.arrowCongr e (Equiv.refl Bool) ξ ∈ S <;> simp [h]

private lemma bernWeight_cons {m : ℕ} (p : unitInterval) (b : Bool) (η : Fin m → Bool) :
    bernWeight p (Fin.cons b η) = (if b then (p : ℝ) else 1 - (p : ℝ)) * bernWeight p η := by
  unfold bernWeight; rw [Fin.prod_univ_succ]; simp

private lemma sum_bernWeight_cons {m : ℕ} (p : unitInterval) (F : (Fin (m + 1) → Bool) → ℝ) :
    ∑ ω : Fin (m + 1) → Bool, bernWeight p ω * F ω =
      (1 - (p : ℝ)) * (∑ η : Fin m → Bool, bernWeight p η * F (Fin.cons false η)) +
        (p : ℝ) * (∑ η : Fin m → Bool, bernWeight p η * F (Fin.cons true η)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Bool)), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.consEquiv_apply, bernWeight_cons, Bool.false_eq_true,
    ↓reduceIte, Finset.mul_sum]
  rw [add_comm]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma setCoord_cons_zero {m : ℕ} (b c : Bool) (η : Fin m → Bool) :
    setCoord (Fin.cons b η) 0 c = Fin.cons c η := by
  ext j; refine Fin.cases (by simp) (fun i ↦ ?_) j
  rw [setCoord_of_ne _ _ (Fin.succ_ne_zero i)]; simp

private lemma setCoord_cons_succ {m : ℕ} (b c : Bool) (η : Fin m → Bool) (i : Fin m) :
    setCoord (Fin.cons b η) i.succ c = Fin.cons b (setCoord η i c) := by
  ext j
  refine Fin.cases (by rw [setCoord_of_ne _ _ (Fin.succ_ne_zero i).symm]; simp) (fun k ↦ ?_) j
  by_cases hki : k = i
  · subst hki; simp
  · rw [setCoord_of_ne _ _ (by simpa [Fin.succ_inj] using hki)]; simp [setCoord_of_ne _ _ hki]

private lemma sqrt_convex_comb_sub_sq_le (p : unitInterval) (a₀ a₁ b₀ b₁ : ℝ) :
    (Real.sqrt ((1 - (p : ℝ)) * a₀ ^ 2 + (p : ℝ) * a₁ ^ 2) -
        Real.sqrt ((1 - (p : ℝ)) * b₀ ^ 2 + (p : ℝ) * b₁ ^ 2)) ^ 2 ≤
      (1 - (p : ℝ)) * (a₀ - b₀) ^ 2 + (p : ℝ) * (a₁ - b₁) ^ 2 := by
  set q : ℝ := 1 - (p : ℝ)
  have hq : 0 ≤ q := sub_nonneg.mpr (unitInterval.le_one p)
  have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hA : 0 ≤ q * a₀ ^ 2 + (p : ℝ) * a₁ ^ 2 := by positivity
  have hB : 0 ≤ q * b₀ ^ 2 + (p : ℝ) * b₁ ^ 2 := by positivity
  have hcs : q * (a₀ * b₀) + (p : ℝ) * (a₁ * b₁) ≤
      Real.sqrt ((q * a₀ ^ 2 + (p : ℝ) * a₁ ^ 2) * (q * b₀ ^ 2 + (p : ℝ) * b₁ ^ 2)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hnn : 0 ≤ q * (p : ℝ) * (a₀ * b₁ - a₁ * b₀) ^ 2 := by positivity
    nlinarith
  rw [Real.sqrt_mul hA] at hcs
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

private lemma cubeEnt_sq_le_half_sum_sq_coordDiff_fin (m : ℕ) (p : unitInterval)
    (h : (Fin m → Bool) → ℝ) :
    cubeEnt p (fun ω ↦ (h ω) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ i : Fin m,
        ∫ ω, (h (setCoord ω i true) - h (setCoord ω i false)) ^ 2
          ∂(bernoulliHomMeasure (Fin m) p) := by
  induction m with
  | zero =>
    rw [cubeEnt_def, integral_bernoulliHomMeasure_eq_sum, integral_bernoulliHomMeasure_eq_sum]
    simp [bernWeight]
  | succ m ih =>
    let h₀ : (Fin m → Bool) → ℝ := fun η ↦ h (Fin.cons false η)
    let h₁ : (Fin m → Bool) → ℝ := fun η ↦ h (Fin.cons true η)
    let H : (Fin m → Bool) → ℝ := fun η ↦
      Real.sqrt ((1 - (p : ℝ)) * (h₀ η) ^ 2 + (p : ℝ) * (h₁ η) ^ 2)
    have hH_sq : ∀ η : Fin m → Bool,
        (H η) ^ 2 = (1 - (p : ℝ)) * (h₀ η) ^ 2 + (p : ℝ) * (h₁ η) ^ 2 := fun η ↦
      Real.sq_sqrt (by
        have := sub_nonneg.mpr (unitInterval.le_one p); have := unitInterval.nonneg p; positivity)
    have hchain : cubeEnt p (fun ω ↦ (h ω) ^ 2) =
        (∑ η : Fin m → Bool, bernWeight p η * bernoulliEnt p ((h₀ η) ^ 2) ((h₁ η) ^ 2)) +
          cubeEnt p (fun η ↦ (H η) ^ 2) := by
      rw [cubeEnt_def, cubeEnt_def, integral_bernoulliHomMeasure_eq_sum,
        integral_bernoulliHomMeasure_eq_sum, integral_bernoulliHomMeasure_eq_sum,
        integral_bernoulliHomMeasure_eq_sum, sum_bernWeight_cons, sum_bernWeight_cons]
      have hmean : (1 - (p : ℝ)) * (∑ η : Fin m → Bool, bernWeight p η * (h₀ η) ^ 2) +
            (p : ℝ) * (∑ η : Fin m → Bool, bernWeight p η * (h₁ η) ^ 2) =
          ∑ η : Fin m → Bool, bernWeight p η * (H η) ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun η _ ↦ by rw [hH_sq η]; ring
      have hent : (1 - (p : ℝ)) *
              (∑ η : Fin m → Bool, bernWeight p η * ((h₀ η) ^ 2 * Real.log ((h₀ η) ^ 2))) +
            (p : ℝ) *
              (∑ η : Fin m → Bool, bernWeight p η * ((h₁ η) ^ 2 * Real.log ((h₁ η) ^ 2))) =
          (∑ η : Fin m → Bool, bernWeight p η * bernoulliEnt p ((h₀ η) ^ 2) ((h₁ η) ^ 2)) +
            ∑ η : Fin m → Bool, bernWeight p η * ((H η) ^ 2 * Real.log ((H η) ^ 2)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun η _ ↦ by rw [bernoulliEnt_def, hH_sq η]; ring
      dsimp only [h₀, h₁] at hmean hent
      rw [hmean, hent]; ring
    have h1bit : ∑ η : Fin m → Bool, bernWeight p η * bernoulliEnt p ((h₀ η) ^ 2) ((h₁ η) ^ 2) ≤
        (1 / 2 : ℝ) * ∫ ω, (h (setCoord ω 0 true) - h (setCoord ω 0 false)) ^ 2
            ∂(bernoulliHomMeasure (Fin (m + 1)) p) := by
      rw [integral_bernoulliHomMeasure_eq_sum, sum_bernWeight_cons]
      simp only [setCoord_cons_zero]
      rw [show (1 - (p : ℝ)) * (∑ η : Fin m → Bool, bernWeight p η * (h₁ η - h₀ η) ^ 2) +
            (p : ℝ) * (∑ η : Fin m → Bool, bernWeight p η * (h₁ η - h₀ η) ^ 2) =
          ∑ η : Fin m → Bool, bernWeight p η * (h₁ η - h₀ η) ^ 2 by ring, Finset.mul_sum]
      exact Finset.sum_le_sum fun η _ ↦ by
        nlinarith [bernoulliEnt_sq_le_half_sq_sub p (h₀ η) (h₁ η), bernWeight_nonneg p η]
    have htail : cubeEnt p (fun η ↦ (H η) ^ 2) ≤
        (1 / 2 : ℝ) * ∑ i : Fin m,
          ∫ ω, (h (setCoord ω i.succ true) - h (setCoord ω i.succ false)) ^ 2
            ∂(bernoulliHomMeasure (Fin (m + 1)) p) := by
      refine (ih H).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num))
      rw [integral_bernoulliHomMeasure_eq_sum, integral_bernoulliHomMeasure_eq_sum,
        sum_bernWeight_cons]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, setCoord_cons_succ]
      exact Finset.sum_le_sum fun η _ ↦ by
        have hcs := sqrt_convex_comb_sub_sq_le p
          (h₀ (setCoord η i true)) (h₁ (setCoord η i true))
          (h₀ (setCoord η i false)) (h₁ (setCoord η i false))
        dsimp only [H, h₀, h₁] at hcs ⊢
        nlinarith [bernWeight_nonneg p η]
    rw [hchain, Fin.sum_univ_succ, mul_add]; linarith

/-- **Tensorized Uniform $p$-Biased Logarithmic Sobolev Inequality**: for any finite index set
$\iota$, $p \in [0, 1]$, and $h : (\iota \to \mathrm{Bool}) \to \mathbb{R}$,
$\mathrm{Ent}_{\mathbb{P}_p}(h^2) \le \frac{1}{2} \sum_{i \in \iota}
\mathbb{E}_p[(h(\omega^{i \leftarrow 1}) - h(\omega^{i \leftarrow 0}))^2]$. -/
theorem cubeEnt_sq_le_half_sum_sq_coordDiff {ι : Type*} [Fintype ι] (p : unitInterval)
    (h : (ι → Bool) → ℝ) :
    cubeEnt p (fun ω ↦ (h ω) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ i : ι,
        ∫ ω, (h (setCoord ω i true) - h (setCoord ω i false)) ^ 2
          ∂(bernoulliHomMeasure ι p) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let h' : (Fin (Fintype.card ι) → Bool) → ℝ :=
    fun ξ ↦ h (Equiv.arrowCongr e (Equiv.refl Bool) ξ)
  have hL : cubeEnt p (fun ω ↦ (h ω) ^ 2) = cubeEnt p (fun ξ ↦ (h' ξ) ^ 2) := by
    rw [cubeEnt_def, cubeEnt_def,
      integral_bernoulliHomMeasure_arrowCongr e p, integral_bernoulliHomMeasure_arrowCongr e p]
  have hR : ∑ i : ι, ∫ ω, (h (setCoord ω i true) - h (setCoord ω i false)) ^ 2
        ∂(bernoulliHomMeasure ι p) =
      ∑ k : Fin (Fintype.card ι),
        ∫ ξ, (h' (setCoord ξ k true) - h' (setCoord ξ k false)) ^ 2
          ∂(bernoulliHomMeasure (Fin (Fintype.card ι)) p) := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_bernoulliHomMeasure_arrowCongr e p]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [h', setCoord_arrowCongr]
  rw [hL, hR]
  exact cubeEnt_sq_le_half_sum_sq_coordDiff_fin (Fintype.card ι) p h'

end UniformLogSobolev

/-! ### Part 3: Rossignol–Talagrand martingale inequality and transitive sharp threshold -/

section TransitiveSharpThreshold

private def bernExp {ι : Type*} [Fintype ι] [DecidableEq ι] (p : unitInterval)
    (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ ω : ι → Bool, bernWeight p ω * f ω

private lemma bernExp_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (p : unitInterval)
    {f : (ι → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ bernExp p f :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg (bernWeight_nonneg p ω) (hf ω)

private lemma bernExp_const {ι : Type*} [Fintype ι] [DecidableEq ι] (p : unitInterval) (c : ℝ) :
    bernExp p (fun _ : ι → Bool ↦ c) = c := by
  unfold bernExp
  rw [← Finset.sum_mul, sum_bernWeight (ι := ι) p, one_mul]

private lemma bernExp_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (p : unitInterval)
    (c : ℝ) (f : (ι → Bool) → ℝ) :
    bernExp p (fun ω ↦ c * f ω) = c * bernExp p f := by
  unfold bernExp; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bernExp_add {ι : Type*} [Fintype ι] [DecidableEq ι] (p : unitInterval)
    (f g : (ι → Bool) → ℝ) :
    bernExp p (fun ω ↦ f ω + g ω) = bernExp p f + bernExp p g := by
  unfold bernExp; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bernExp_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (p : unitInterval)
    (f g : (ι → Bool) → ℝ) :
    bernExp p (fun ω ↦ f ω - g ω) = bernExp p f - bernExp p g := by
  unfold bernExp; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bernExp_eq_avg_setCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : unitInterval) (i : ι) (ψ : (ι → Bool) → ℝ) :
    bernExp p ψ =
      (p : ℝ) * bernExp p (fun ω ↦ ψ (setCoord ω i true)) +
        (1 - (p : ℝ)) * bernExp p (fun ω ↦ ψ (setCoord ω i false)) := by
  have hflip_inv : ∀ ω : ι → Bool, setCoord (setCoord ω i (!ω i)) i (!(setCoord ω i (!ω i) i)) =
      ω := fun ω ↦ by
    ext j; by_cases hji : j = i
    · subst hji; simp
    · rw [setCoord_of_ne _ _ hji, setCoord_of_ne _ _ hji]
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    ⟨fun ω ↦ setCoord ω i (!ω i), fun ω ↦ setCoord ω i (!ω i), hflip_inv, hflip_inv⟩
  have htwice : ∀ F : (ι → Bool) → ℝ,
      2 * (∑ ω : ι → Bool, F ω) = ∑ ω : ι → Bool, (F ω + F (flip ω)) := fun F ↦ by
    rw [Finset.sum_add_distrib, Equiv.sum_comp flip, two_mul]
  have hwt_erase : ∀ ω : ι → Bool,
      bernWeight p ω = (if ω i then (p : ℝ) else 1 - (p : ℝ)) *
          ∏ j ∈ Finset.univ.erase i, if ω j then (p : ℝ) else 1 - (p : ℝ) := fun ω ↦ by
    unfold bernWeight; exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hrest_flip : ∀ ω : ι → Bool,
      (∏ j ∈ Finset.univ.erase i, if flip ω j then (p : ℝ) else 1 - (p : ℝ)) =
        ∏ j ∈ Finset.univ.erase i, if ω j then (p : ℝ) else 1 - (p : ℝ) := fun ω ↦
    Finset.prod_congr rfl fun j hj ↦ by simp [flip, setCoord_of_ne _ _ (Finset.ne_of_mem_erase hj)]
  have h2eq : 2 * bernExp p ψ =
      2 * ((p : ℝ) * bernExp p (fun ω ↦ ψ (setCoord ω i true)) +
        (1 - (p : ℝ)) * bernExp p (fun ω ↦ ψ (setCoord ω i false))) := by
    unfold bernExp
    rw [mul_add, mul_left_comm (2 : ℝ) (p : ℝ), mul_left_comm (2 : ℝ) (1 - (p : ℝ)),
      htwice, htwice, htwice, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    dsimp only
    have hft : setCoord (flip ω) i true = setCoord ω i true := setCoord_idem ω i (!ω i) true
    have hff : setCoord (flip ω) i false = setCoord ω i false := setCoord_idem ω i (!ω i) false
    rw [hft, hff, hwt_erase ω, hwt_erase (flip ω), hrest_flip ω]
    cases hωi : ω i
    · have hself : setCoord ω i false = ω := by rw [← hωi, setCoord_self]
      have hfl : flip ω = setCoord ω i true := by simp [flip, hωi]
      have hfi : flip ω i = true := by simp [flip, hωi]
      rw [hself, ← hfl, hfi]; simp; ring
    · have hself : setCoord ω i true = ω := by rw [← hωi, setCoord_self]
      have hfl : flip ω = setCoord ω i false := by simp [flip, hωi]
      have hfi : flip ω i = false := by simp [flip, hωi]
      rw [hself, ← hfl, hfi]; simp; ring
  linarith

private lemma bernExp_chi_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (p : unitInterval)
    (i : ι) {u : (ι → Bool) → ℝ} (hu : ∀ ω b, u (setCoord ω i b) = u ω) :
    bernExp p (fun ω ↦ ((if ω i then (1 : ℝ) else 0) - (p : ℝ)) * u ω) = 0 := by
  rw [bernExp_eq_avg_setCoord p i]
  simp only [setCoord_same, ↓reduceIte, Bool.false_eq_true, hu, bernExp_const_mul]; ring

private lemma bernExp_chi_mul_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : unitInterval)
    (i : ι) {u : (ι → Bool) → ℝ} (hu : ∀ ω b, u (setCoord ω i b) = u ω) :
    bernExp p (fun ω ↦ (((if ω i then (1 : ℝ) else 0) - (p : ℝ)) * u ω) ^ 2) =
      (p : ℝ) * (1 - (p : ℝ)) * bernExp p (fun ω ↦ (u ω) ^ 2) := by
  rw [bernExp_eq_avg_setCoord p i]
  simp only [setCoord_same, ↓reduceIte, Bool.false_eq_true, hu, mul_pow, bernExp_const_mul]; ring

private noncomputable def coordDiff {m : ℕ} (k : Fin m) (φ : (Fin m → Bool) → ℝ)
    (ω : Fin m → Bool) : ℝ :=
  φ (setCoord ω k true) - φ (setCoord ω k false)

private def spliceConfig {m : ℕ} (k : ℕ) (ω η : Fin m → Bool) : Fin m → Bool :=
  fun j ↦ if (j : ℕ) < k then ω j else η j

private def condExpPrefix {m : ℕ} (p : unitInterval) (k : ℕ)
    (φ : (Fin m → Bool) → ℝ) (ω : Fin m → Bool) : ℝ :=
  bernExp p fun η ↦ φ (spliceConfig k ω η)

private def martDiff {m : ℕ} (p : unitInterval) (i : Fin m)
    (φ : (Fin m → Bool) → ℝ) (ω : Fin m → Bool) : ℝ :=
  condExpPrefix p (i.val + 1) φ ω - condExpPrefix p i.val φ ω

private lemma spliceConfig_setCoord_of_ge {m : ℕ} {k : ℕ} {i : Fin m} (hik : k ≤ i.val)
    (ω η : Fin m → Bool) (b : Bool) :
    spliceConfig k (setCoord ω i b) η = spliceConfig k ω η := by
  ext j; unfold spliceConfig; split_ifs with hjk
  · exact setCoord_of_ne ω b (fun hji ↦ by omega)
  · rfl

private lemma spliceConfig_setCoord_of_lt {m : ℕ} {k : ℕ} {j : Fin m} (hjk : j.val < k)
    (ω η : Fin m → Bool) (b : Bool) :
    spliceConfig k (setCoord ω j b) η = setCoord (spliceConfig k ω η) j b := by
  ext l; by_cases hlj : l = j
  · subst hlj; simp [spliceConfig, hjk]
  · rw [setCoord_of_ne _ _ hlj]; unfold spliceConfig; split_ifs
    · exact setCoord_of_ne ω b hlj
    · rfl

private lemma condExpPrefix_setCoord_of_ge {m : ℕ} (p : unitInterval) {k : ℕ} {i : Fin m}
    (hik : k ≤ i.val) (φ : (Fin m → Bool) → ℝ) (ω : Fin m → Bool) (b : Bool) :
    condExpPrefix p k φ (setCoord ω i b) = condExpPrefix p k φ ω := by
  unfold condExpPrefix; simp_rw [spliceConfig_setCoord_of_ge hik]

private lemma coordDiff_condExpPrefix_of_lt {m : ℕ} (p : unitInterval) {k : ℕ} {j : Fin m}
    (hjk : j.val < k) (φ : (Fin m → Bool) → ℝ) (ω : Fin m → Bool) :
    coordDiff j (condExpPrefix p k φ) ω = condExpPrefix p k (coordDiff j φ) ω := by
  unfold coordDiff condExpPrefix; rw [← bernExp_sub]; congr 1; ext η
  rw [spliceConfig_setCoord_of_lt hjk, spliceConfig_setCoord_of_lt hjk]

private lemma bernExp_condExpPrefix {m : ℕ} (p : unitInterval) (k : ℕ)
    (φ : (Fin m → Bool) → ℝ) : bernExp p (condExpPrefix p k φ) = bernExp p φ := by
  have hinv : ∀ z : (Fin m → Bool) × (Fin m → Bool),
      (spliceConfig k (spliceConfig k z.1 z.2) (spliceConfig k z.2 z.1),
        spliceConfig k (spliceConfig k z.2 z.1) (spliceConfig k z.1 z.2)) = z := fun ⟨ω, η⟩ ↦ by
    ext j <;> simp [spliceConfig] <;> split_ifs <;> rfl
  let sw : (Fin m → Bool) × (Fin m → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) :=
    ⟨fun z ↦ (spliceConfig k z.1 z.2, spliceConfig k z.2 z.1),
     fun z ↦ (spliceConfig k z.1 z.2, spliceConfig k z.2 z.1), hinv, hinv⟩
  have hwt : ∀ ω η : Fin m → Bool,
      bernWeight p (spliceConfig k ω η) * bernWeight p (spliceConfig k η ω) =
        bernWeight p ω * bernWeight p η := fun ω η ↦ by
    unfold bernWeight; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by unfold spliceConfig; split_ifs <;> ring
  unfold condExpPrefix bernExp
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp sw]
  calc
    ∑ z : (Fin m → Bool) × (Fin m → Bool),
        bernWeight p (sw z).1 * bernWeight p (sw z).2 * φ (spliceConfig k (sw z).1 (sw z).2)
      = ∑ z : (Fin m → Bool) × (Fin m → Bool), bernWeight p z.1 * bernWeight p z.2 * φ z.1 :=
        Finset.sum_congr rfl fun ⟨ω, η⟩ _ ↦ by
          have hsp : spliceConfig k (spliceConfig k ω η) (spliceConfig k η ω) = ω := by
            ext j; simp [spliceConfig]; split_ifs <;> rfl
          dsimp only [sw, Equiv.coe_fn_mk]; rw [hwt ω η, hsp]
    _ = ∑ ω : Fin m → Bool, bernWeight p ω * φ ω := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [show ∑ η : Fin m → Bool, bernWeight p ω * bernWeight p η * φ ω =
            (∑ η : Fin m → Bool, bernWeight p η) * (bernWeight p ω * φ ω) from by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          sum_bernWeight p, one_mul]

private lemma martDiff_eq_chi_mul_condExpPrefix {m : ℕ} (p : unitInterval) (i : Fin m)
    (φ : (Fin m → Bool) → ℝ) (ω : Fin m → Bool) :
    martDiff p i φ ω =
      ((if ω i then (1 : ℝ) else 0) - (p : ℝ)) * condExpPrefix p i.val (coordDiff i φ) ω := by
  have hstep : ∀ η : Fin m → Bool,
      spliceConfig (i.val + 1) ω η = setCoord (spliceConfig i.val ω η) i (ω i) := fun η ↦ by
    ext j; by_cases hji : j = i
    · subst hji; simp [spliceConfig]
    · rw [setCoord_of_ne _ _ hji]; unfold spliceConfig
      have : j.val < i.val + 1 ↔ j.val < i.val := by
        have : j.val ≠ i.val := fun h ↦ hji (Fin.ext h); omega
      simp [this]
  have hsp_right : ∀ (η : Fin m → Bool) (b : Bool),
      spliceConfig i.val ω (setCoord η i b) = setCoord (spliceConfig i.val ω η) i b := fun η b ↦ by
    ext j; by_cases hji : j = i
    · subst hji; simp [spliceConfig]
    · rw [setCoord_of_ne _ _ hji]; unfold spliceConfig
      split_ifs <;> [rfl; exact setCoord_of_ne η b hji]
  unfold martDiff condExpPrefix coordDiff; simp_rw [hstep]
  have havg := bernExp_eq_avg_setCoord p i (fun η ↦ φ (spliceConfig i.val ω η))
  simp_rw [hsp_right] at havg; rw [havg, bernExp_sub]; cases hωi : ω i <;> simp <;> ring

private lemma sum_martDiff_eq_sub {m : ℕ} (p : unitInterval) (φ : (Fin m → Bool) → ℝ)
    (ω : Fin m → Bool) : ∑ i : Fin m, martDiff p i φ ω = φ ω - bernExp p φ := by
  have htele : ∑ i : Fin m, martDiff p i φ ω = condExpPrefix p m φ ω - condExpPrefix p 0 φ ω := by
    unfold martDiff
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ condExpPrefix p (k + 1) φ ω - condExpPrefix p k φ ω)]
    exact Finset.sum_range_sub (fun k ↦ condExpPrefix p k φ ω) m
  have hm_eq : condExpPrefix p m φ ω = φ ω := by
    unfold condExpPrefix
    simp_rw [show ∀ η : Fin m → Bool, spliceConfig m ω η = ω from
      fun _ ↦ by ext j; simp [spliceConfig, j.isLt]]
    exact bernExp_const p (φ ω)
  have h0_eq : condExpPrefix p 0 φ ω = bernExp p φ := by
    unfold condExpPrefix
    simp_rw [show ∀ η : Fin m → Bool, spliceConfig 0 ω η = η from
      fun _ ↦ by ext j; simp [spliceConfig]]
  rw [htele, hm_eq, h0_eq]

private lemma bernExp_sq_sub_mean_eq_sum_martDiff_sq {m : ℕ} (p : unitInterval)
    (φ : (Fin m → Bool) → ℝ) :
    bernExp p (fun ω ↦ (φ ω - bernExp p φ) ^ 2) =
      ∑ i : Fin m, bernExp p (fun ω ↦ (martDiff p i φ ω) ^ 2) := by
  have hsq : ∀ ω : Fin m → Bool, (φ ω - bernExp p φ) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, martDiff p i φ ω * martDiff p j φ ω := fun ω ↦ by
    rw [← sum_martDiff_eq_sub p φ ω, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hcross : ∀ i j : Fin m, i ≠ j →
      ∑ ω : Fin m → Bool, bernWeight p ω * (martDiff p i φ ω * martDiff p j φ ω) = 0 := by
    have hlt : ∀ i j : Fin m, i < j →
        ∑ ω : Fin m → Bool, bernWeight p ω * (martDiff p i φ ω * martDiff p j φ ω) = 0 :=
      fun i j hij ↦ by
        change bernExp p (fun ω ↦ martDiff p i φ ω * martDiff p j φ ω) = 0
        rw [show (fun ω ↦ martDiff p i φ ω * martDiff p j φ ω) =
            fun ω ↦ ((if ω j then (1 : ℝ) else 0) - (p : ℝ)) *
              (martDiff p i φ ω * condExpPrefix p j.val (coordDiff j φ) ω) from by
          ext ω; rw [martDiff_eq_chi_mul_condExpPrefix p j φ ω]; ring]
        refine bernExp_chi_mul p j fun ω b ↦ ?_
        dsimp only [martDiff]
        rw [condExpPrefix_setCoord_of_ge p hij,
          condExpPrefix_setCoord_of_ge p (Nat.le_of_succ_le hij),
          condExpPrefix_setCoord_of_ge p le_rfl]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · simpa only [mul_comm] using hlt j i h
  simp_rw [hsq]; unfold bernExp; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i (fun j _ hji ↦ hcross i j hji.symm)
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_bernExp_martDiff_sq_le_sq {m : ℕ} (p : unitInterval)
    (φ : (Fin m → Bool) → ℝ) :
    ∑ i : Fin m, bernExp p (fun ω ↦ (martDiff p i φ ω) ^ 2) ≤ bernExp p (fun ω ↦ (φ ω) ^ 2) := by
  rw [← bernExp_sq_sub_mean_eq_sum_martDiff_sq,
    show bernExp p (fun ω ↦ (φ ω - bernExp p φ) ^ 2) =
      bernExp p (fun ω ↦ (φ ω) ^ 2) - (bernExp p φ) ^ 2 from by
    rw [show (fun ω ↦ (φ ω - bernExp p φ) ^ 2) =
        fun ω ↦ (φ ω) ^ 2 - (2 * bernExp p φ) * φ ω + (bernExp p φ) ^ 2 from by ext ω; ring,
      bernExp_add, bernExp_sub, bernExp_const_mul, bernExp_const]; ring]
  linarith [sq_nonneg (bernExp p φ)]

private lemma cubeEnt_nonneg {ι : Type*} [Finite ι] (p : unitInterval) {g : (ι → Bool) → ℝ}
    (hg : ∀ ω, 0 ≤ g ω) : 0 ≤ cubeEnt p g := by
  classical
  cases nonempty_fintype ι
  rw [cubeEnt_def, integral_bernoulliHomMeasure_eq_sum, integral_bernoulliHomMeasure_eq_sum]
  have hconv := Real.convexOn_mul_log.map_sum_le (t := Finset.univ)
    (w := fun ω : ι → Bool ↦ bernWeight p ω) (p := g)
    (fun ω _ ↦ bernWeight_nonneg p ω) (sum_bernWeight p) (fun ω _ ↦ hg ω)
  simp only [smul_eq_mul] at hconv; linarith

private lemma ent_sq_ge_second_moment_log {m : ℕ} (p : unitInterval) {g : (Fin m → Bool) → ℝ}
    (hg : ∀ ω, 0 ≤ g ω) (hsq_pos : 0 < bernExp p (fun ω ↦ (g ω) ^ 2)) :
    0 < bernExp p g ∧
      bernExp p (fun ω ↦ (g ω) ^ 2) *
          Real.log (bernExp p (fun ω ↦ (g ω) ^ 2) / (bernExp p g) ^ 2) ≤
        cubeEnt p (fun ω ↦ (g ω) ^ 2) := by
  have hmean_pos : 0 < bernExp p g := lt_of_le_of_ne (bernExp_nonneg p hg) fun h0 ↦ by
    have hzero : ∀ ω : Fin m → Bool, bernWeight p ω * g ω = 0 := fun ω ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        mul_nonneg (bernWeight_nonneg p x) (hg x)).mp h0.symm ω (Finset.mem_univ ω)
    have hsq0 : bernExp p (fun ω ↦ (g ω) ^ 2) = 0 := Finset.sum_eq_zero fun ω _ ↦ by
      rw [show bernWeight p ω * (g ω) ^ 2 = (bernWeight p ω * g ω) * g ω by ring, hzero, zero_mul]
    linarith
  refine ⟨hmean_pos, ?_⟩
  set μ₁ : ℝ := bernExp p g; set μ₂ : ℝ := bernExp p (fun ω ↦ (g ω) ^ 2)
  have hconv := Real.convexOn_mul_log.map_sum_le (t := Finset.univ)
    (w := fun ω : Fin m → Bool ↦ bernWeight p ω * g ω / μ₁) (p := g)
    (fun ω _ ↦ div_nonneg (mul_nonneg (bernWeight_nonneg p ω) (hg ω)) hmean_pos.le)
    (by rw [← Finset.sum_div]; exact div_self hmean_pos.ne') (fun ω _ ↦ hg ω)
  simp only [smul_eq_mul] at hconv
  rw [show ∑ ω : Fin m → Bool, bernWeight p ω * g ω / μ₁ * g ω = μ₂ / μ₁ from by
      rw [show μ₂ / μ₁ = (∑ ω : Fin m → Bool, bernWeight p ω * (g ω) ^ 2) / μ₁ from rfl,
        Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show ∑ ω : Fin m → Bool, bernWeight p ω * g ω / μ₁ * (g ω * Real.log (g ω)) =
        (∑ ω : Fin m → Bool, bernWeight p ω * ((g ω) ^ 2 * Real.log (g ω))) / μ₁ from by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hconv
  have hmul : 2 * (μ₂ * Real.log (μ₂ / μ₁)) ≤
      2 * ∑ ω : Fin m → Bool, bernWeight p ω * ((g ω) ^ 2 * Real.log (g ω)) := by
    have h1 := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ 2 * μ₁)
    rw [show 2 * μ₁ * (μ₂ / μ₁ * Real.log (μ₂ / μ₁)) = 2 * (μ₂ * Real.log (μ₂ / μ₁)) by
        field_simp [hmean_pos.ne'],
      show 2 * μ₁ * ((∑ ω : Fin m → Bool, bernWeight p ω * ((g ω) ^ 2 * Real.log (g ω))) / μ₁) =
        2 * ∑ ω : Fin m → Bool, bernWeight p ω * ((g ω) ^ 2 * Real.log (g ω)) by
        field_simp [hmean_pos.ne']] at h1
    exact h1
  have hsq_log : ∑ ω : Fin m → Bool, bernWeight p ω * ((g ω) ^ 2 * Real.log ((g ω) ^ 2)) =
      2 * ∑ ω : Fin m → Bool, bernWeight p ω * ((g ω) ^ 2 * Real.log (g ω)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rcases eq_or_lt_of_le (hg ω) with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.log_pow]; push_cast; ring
  have hlog_eq : Real.log (μ₂ / μ₁ ^ 2) = 2 * Real.log (μ₂ / μ₁) - Real.log μ₂ := by
    rw [Real.log_div hsq_pos.ne' (sq_pos_of_pos hmean_pos).ne',
      Real.log_div hsq_pos.ne' hmean_pos.ne', Real.log_pow]; push_cast; ring
  rw [cubeEnt_def, integral_bernoulliHomMeasure_eq_sum, integral_bernoulliHomMeasure_eq_sum,
    hsq_log, hlog_eq]
  change μ₂ * (2 * Real.log (μ₂ / μ₁) - Real.log μ₂) ≤
    2 * ∑ ω : Fin m → Bool, bernWeight p ω * ((g ω) ^ 2 * Real.log (g ω)) - μ₂ * Real.log μ₂
  linarith

private lemma log_sum_ineq {α : Type*} (S : Finset α) {v b : α → ℝ}
    (hv : ∀ i ∈ S, 0 < v i) (hb : ∀ i ∈ S, 0 < b i)
    (hV : 0 < ∑ i ∈ S, v i) (hB : 0 < ∑ i ∈ S, b i) :
    (∑ i ∈ S, v i) * Real.log ((∑ i ∈ S, v i) / (∑ i ∈ S, b i)) ≤
      ∑ i ∈ S, v i * Real.log (v i / b i) := by
  set V : ℝ := ∑ i ∈ S, v i; set B : ℝ := ∑ i ∈ S, b i
  have hsum := Finset.sum_le_sum fun i hi ↦ show
      v i * Real.log (V / B) - v i * Real.log (v i / b i) ≤ (V / B) * b i - v i from by
    have hvi := hv i hi; have hbi := hb i hi
    have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hbi hB) (div_pos hvi hV))
    rw [show Real.log ((b i / B) / (v i / V)) = Real.log (V / B) - Real.log (v i / b i) from by
      rw [Real.log_div (div_pos hbi hB).ne' (div_pos hvi hV).ne', Real.log_div hbi.ne' hB.ne',
        Real.log_div hvi.ne' hV.ne', Real.log_div hV.ne' hB.ne', Real.log_div hvi.ne' hbi.ne']
      ring] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hvi.le
    rw [show v i * ((b i / B) / (v i / V) - 1) = (V / B) * b i - v i by
      field_simp [hvi.ne', hV.ne', hB.ne']] at hmul
    linarith
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  linarith [show V / B * B - V = 0 by field_simp [hB.ne']; ring]

private lemma variance_mul_log_div_sum_coordInfluence_sq_le_half_totalInfluence_fin {m : ℕ}
    {A : Set (Fin m → Bool)} (hA : IsUpperSet A)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hV : 0 < (bernoulliHomMeasure (Fin m) p).real A *
      (1 - (bernoulliHomMeasure (Fin m) p).real A)) :
    (bernoulliHomMeasure (Fin m) p).real A * (1 - (bernoulliHomMeasure (Fin m) p).real A) *
      Real.log ((bernoulliHomMeasure (Fin m) p).real A *
        (1 - (bernoulliHomMeasure (Fin m) p).real A) /
        ((p : ℝ) * (1 - (p : ℝ)) *
          ∑ i : Fin m, ((bernoulliHomMeasure (Fin m) p).real (pivotalSet A i)) ^ 2)) ≤
      (1 / 2 : ℝ) * ∑ i : Fin m, (bernoulliHomMeasure (Fin m) p).real (pivotalSet A i) := by
  classical
  let f : (Fin m → Bool) → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  let inf : Fin m → ℝ := fun i ↦ (bernoulliHomMeasure (Fin m) p).real (pivotalSet A i)
  let g : Fin m → (Fin m → Bool) → ℝ := fun i ↦ condExpPrefix p i.val (coordDiff i f)
  let v : Fin m → ℝ := fun i ↦ bernExp p (fun ω ↦ (martDiff p i f ω) ^ 2)
  let b : Fin m → ℝ := fun i ↦ (p : ℝ) * (1 - (p : ℝ)) * (inf i) ^ 2
  set μ : ℝ := (bernoulliHomMeasure (Fin m) p).real A; set V : ℝ := μ * (1 - μ)
  have hpq : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hf_mean : bernExp p f = μ := (bernoulliHomMeasure_real_eq_sum p A).symm
  have hD_eq : ∀ (i : Fin m) (ω : Fin m → Bool),
      coordDiff i f ω = (pivotalSet A i).indicator (fun _ ↦ (1 : ℝ)) ω := fun i ω ↦ by
    unfold coordDiff
    have hle := (setCoord_false_le ω i).trans (le_setCoord_true ω i)
    by_cases h0 : setCoord ω i false ∈ A
    · simp [f, h0, hA hle h0, show ω ∉ pivotalSet A i from fun h ↦ h.2 h0]
    · by_cases h1 : setCoord ω i true ∈ A
      · simp [f, h0, h1, show ω ∈ pivotalSet A i from ⟨h1, h0⟩]
      · simp [f, h0, h1, show ω ∉ pivotalSet A i from fun h ↦ h1 h.1]
  have hD_nn : ∀ (i : Fin m) (ω : Fin m → Bool), 0 ≤ coordDiff i f ω := fun i ω ↦ by
    rw [hD_eq i ω]; by_cases h : ω ∈ pivotalSet A i <;> simp [h]
  have hD_sq : ∀ (i : Fin m) (ω : Fin m → Bool), (coordDiff i f ω) ^ 2 = coordDiff i f ω :=
    fun i ω ↦ by rw [hD_eq i ω]; by_cases h : ω ∈ pivotalSet A i <;> simp [h]
  have hD_mean : ∀ i : Fin m, bernExp p (coordDiff i f) = inf i := fun i ↦ by
    rw [show coordDiff i f = (pivotalSet A i).indicator (fun _ ↦ (1 : ℝ)) from funext (hD_eq i)]
    exact (bernoulliHomMeasure_real_eq_sum p (pivotalSet A i)).symm
  have hg_nn : ∀ (i : Fin m) (ω : Fin m → Bool), 0 ≤ g i ω := fun i ω ↦
    bernExp_nonneg p fun η ↦ hD_nn i (spliceConfig i.val ω η)
  have hg_mean : ∀ i : Fin m, bernExp p (g i) = inf i := fun i ↦
    (bernExp_condExpPrefix p i.val (coordDiff i f)).trans (hD_mean i)
  have hv_eq : ∀ i : Fin m, v i = (p : ℝ) * (1 - (p : ℝ)) * bernExp p (fun ω ↦ (g i ω) ^ 2) :=
    fun i ↦ by
      dsimp only [v]; simp_rw [martDiff_eq_chi_mul_condExpPrefix p i f]
      exact bernExp_chi_mul_sq p i fun ω c ↦ condExpPrefix_setCoord_of_ge p le_rfl _ ω c
  have hv_nn : ∀ i : Fin m, 0 ≤ v i := fun i ↦ bernExp_nonneg p fun _ ↦ sq_nonneg _
  have hsum_v : ∑ i : Fin m, v i = V := by
    rw [← bernExp_sq_sub_mean_eq_sum_martDiff_sq p f, hf_mean,
      show (fun ω : Fin m → Bool ↦ (f ω - μ) ^ 2) = fun ω ↦ (1 - 2 * μ) * f ω + μ ^ 2 from by
        ext ω; by_cases hω : ω ∈ A
        · simp [f, hω]; ring
        · simp [f, hω],
      bernExp_add, bernExp_const_mul, bernExp_const, hf_mean]
    dsimp only [V]; ring
  have hent_step : ∀ i : Fin m,
      (p : ℝ) * (1 - (p : ℝ)) * cubeEnt p (fun ω ↦ (g i ω) ^ 2) ≤
        (1 / 2 : ℝ) * ∑ j : Fin m, bernExp p (fun ω ↦ (martDiff p i (coordDiff j f) ω) ^ 2) := by
    intro i
    refine (mul_le_mul_of_nonneg_left (cubeEnt_sq_le_half_sum_sq_coordDiff p (g i)) hpq.le).trans ?_
    rw [show (p : ℝ) * (1 - (p : ℝ)) * ((1 / 2 : ℝ) * ∑ j : Fin m,
          ∫ ω, (g i (setCoord ω j true) - g i (setCoord ω j false)) ^ 2
            ∂(bernoulliHomMeasure (Fin m) p)) =
        (1 / 2 : ℝ) * ∑ j : Fin m,
          (p : ℝ) * (1 - (p : ℝ)) * bernExp p (fun ω ↦ (coordDiff j (g i) ω) ^ 2) from by
      rw [← mul_assoc, mul_comm ((p : ℝ) * (1 - (p : ℝ))) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_bernoulliHomMeasure_eq_sum]; rfl]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
    by_cases hji : j < i
    · have hcomm : ∀ ω : Fin m → Bool,
          coordDiff j (g i) ω = condExpPrefix p i.val (coordDiff i (coordDiff j f)) ω := fun ω ↦ by
        dsimp only [g]; rw [coordDiff_condExpPrefix_of_lt p hji]; congr 1; ext ζ
        unfold coordDiff; have hne : i ≠ j := hji.ne'
        rw [setCoord_comm ζ hne, setCoord_comm ζ hne, setCoord_comm ζ hne, setCoord_comm ζ hne]
        ring
      simp_rw [hcomm, martDiff_eq_chi_mul_condExpPrefix p i (coordDiff j f)]
      exact (bernExp_chi_mul_sq p i fun ω c ↦ condExpPrefix_setCoord_of_ge p le_rfl _ ω c).symm.le
    · have hij : i.val ≤ j.val := not_lt.mp hji
      simp_rw [show ∀ ω : Fin m → Bool, coordDiff j (g i) ω = 0 from fun ω ↦ by
        unfold coordDiff; dsimp only [g]
        rw [condExpPrefix_setCoord_of_ge p hij, condExpPrefix_setCoord_of_ge p hij, sub_self]]
      rw [show (p : ℝ) * (1 - (p : ℝ)) * bernExp p (fun _ : Fin m → Bool ↦ (0 : ℝ) ^ 2) = 0 from by
        unfold bernExp; simp]
      exact bernExp_nonneg p fun _ ↦ sq_nonneg _
  have hsum_ent : ∑ i : Fin m, (p : ℝ) * (1 - (p : ℝ)) * cubeEnt p (fun ω ↦ (g i ω) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ j : Fin m, inf j :=
    (Finset.sum_le_sum fun i _ ↦ hent_step i).trans <|
      (by rw [← Finset.mul_sum, Finset.sum_comm] : _ = (1 / 2 : ℝ) * ∑ j : Fin m,
        ∑ i : Fin m, bernExp p (fun ω ↦ (martDiff p i (coordDiff j f) ω) ^ 2)).le.trans <|
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ sum_bernExp_martDiff_sq_le_sq p (coordDiff j f))
        (by norm_num)).trans_eq (by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [hD_sq j]; exact hD_mean j)
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < v i
  have hS_v : ∑ i ∈ S, v i = V := by
    rw [← hsum_v]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hv_nn i)
  have hS_b_pos : ∀ i ∈ S, 0 < b i := fun i hi ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hsq_pos : 0 < bernExp p (fun ω ↦ (g i ω) ^ 2) := pos_of_mul_pos_right (hv_eq i ▸ hi) hpq.le
    have hI_pos : 0 < inf i := hg_mean i ▸ (ent_sq_ge_second_moment_log p (hg_nn i) hsq_pos).1
    exact mul_pos hpq (sq_pos_of_pos hI_pos)
  have hS_B_pos : 0 < ∑ i ∈ S, b i := Finset.sum_pos hS_b_pos (by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hS_v; linarith)
  have hB_le : ∑ i ∈ S, b i ≤ ∑ i : Fin m, b i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ by
      dsimp only [b]; positivity
  have hlog_mono : V * Real.log (V / ∑ i : Fin m, b i) ≤ V * Real.log (V / ∑ i ∈ S, b i) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hV (hS_B_pos.trans_le hB_le))
      (div_le_div_of_nonneg_left hV.le hS_B_pos hB_le)) hV.le
  have hgibbs := log_sum_ineq S (fun i hi ↦ by simpa [S] using hi) hS_b_pos (by rwa [hS_v]) hS_B_pos
  rw [hS_v] at hgibbs
  have hS_ent : ∑ i ∈ S, v i * Real.log (v i / b i) ≤
      ∑ i : Fin m, (p : ℝ) * (1 - (p : ℝ)) * cubeEnt p (fun ω ↦ (g i ω) ^ 2) :=
    (Finset.sum_le_sum fun i hi ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hsq_pos : 0 < bernExp p (fun ω ↦ (g i ω) ^ 2) :=
        pos_of_mul_pos_right (hv_eq i ▸ hi) hpq.le
      have hent_i := (ent_sq_ge_second_moment_log p (hg_nn i) hsq_pos).2
      rw [hg_mean i] at hent_i
      rw [show v i / b i = bernExp p (fun ω ↦ (g i ω) ^ 2) / (inf i) ^ 2 from by
        rw [hv_eq i]; dsimp only [b]; field_simp [hpq.ne'], hv_eq i, mul_assoc]
      exact mul_le_mul_of_nonneg_left hent_i hpq.le).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦
      mul_nonneg hpq.le (cubeEnt_nonneg p fun _ ↦ sq_nonneg _))
  rw [show (p : ℝ) * (1 - (p : ℝ)) * ∑ i : Fin m, (inf i) ^ 2 = ∑ i : Fin m, b i from by
    dsimp only [b]; rw [Finset.mul_sum]]
  exact hlog_mono.trans (hgibbs.trans (hS_ent.trans hsum_ent))

/-- **Rossignol–Talagrand Martingale Variance–Influence Inequality** (Talagrand 1994; Rossignol
2006): for any finite index set $\iota$, increasing event $A \subseteq (\iota \to \mathrm{Bool})$,
and $p \in (0, 1)$ with $V = \mathbb{P}_p(A)(1 - \mathbb{P}_p(A)) > 0$,
$V \log\!\left(\frac{V}{p(1 - p)\sum_i \mathrm{Inf}_i^p(A)^2}\right) \le
\frac{1}{2} \sum_i \mathrm{Inf}_i^p(A)$. -/
theorem variance_mul_log_div_sum_coordInfluence_sq_le_half_totalInfluence
    {ι : Type*} [Fintype ι] {A : Set (ι → Bool)} (hA : IsUpperSet A)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hV : 0 < (bernoulliHomMeasure ι p).real A * (1 - (bernoulliHomMeasure ι p).real A)) :
    (bernoulliHomMeasure ι p).real A * (1 - (bernoulliHomMeasure ι p).real A) *
      Real.log ((bernoulliHomMeasure ι p).real A * (1 - (bernoulliHomMeasure ι p).real A) /
        ((p : ℝ) * (1 - (p : ℝ)) *
          ∑ i : ι, ((bernoulliHomMeasure ι p).real (pivotalSet A i)) ^ 2)) ≤
      (1 / 2 : ℝ) * ∑ i : ι, (bernoulliHomMeasure ι p).real (pivotalSet A i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let A' : Set (Fin (Fintype.card ι) → Bool) := Equiv.arrowCongr e (Equiv.refl Bool) ⁻¹' A
  have hA' : IsUpperSet A' := fun _ _ hle hξ₁ ↦ hA (fun i ↦ hle (e.symm i)) hξ₁
  have hA_eq := bernoulliHomMeasure_real_arrowCongr e p A
  have hpiv_eq : ∀ k : Fin (Fintype.card ι),
      (bernoulliHomMeasure ι p).real (pivotalSet A (e k)) =
        (bernoulliHomMeasure (Fin (Fintype.card ι)) p).real (pivotalSet A' k) := fun k ↦ by
    rw [bernoulliHomMeasure_real_arrowCongr e p]; congr 1; ext ξ; simp [A', setCoord_arrowCongr]
  have hsum1 : ∑ i : ι, (bernoulliHomMeasure ι p).real (pivotalSet A i) =
      ∑ k : Fin (Fintype.card ι),
        (bernoulliHomMeasure (Fin (Fintype.card ι)) p).real (pivotalSet A' k) := by
    rw [← e.sum_comp]; exact Finset.sum_congr rfl fun k _ ↦ hpiv_eq k
  have hsum2 : ∑ i : ι, ((bernoulliHomMeasure ι p).real (pivotalSet A i)) ^ 2 =
      ∑ k : Fin (Fintype.card ι),
        ((bernoulliHomMeasure (Fin (Fintype.card ι)) p).real (pivotalSet A' k)) ^ 2 := by
    rw [← e.sum_comp]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hpiv_eq k]
  rw [hA_eq, hsum1, hsum2]; rw [hA_eq] at hV
  exact variance_mul_log_div_sum_coordInfluence_sq_le_half_totalInfluence_fin hA' hp0 hp1 hV

private lemma half_mul_add_two_mul_log_lt_log_sixteen_mul {m : ℝ} (hm : 2 ≤ m) :
    (1 / 2 : ℝ) * Real.logb 2 m + 2 * Real.log (Real.logb 2 m) < Real.log (16 * m) := by
  set L : ℝ := Real.logb 2 m; have hm_pos : 0 < m := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL_pos : 0 < L := zero_lt_one.trans_le <| by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one one_lt_two).symm]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hm
  set c : ℝ := (4 * Real.exp 1)⁻¹; have hc_pos : 0 < c := by positivity
  have hlogc := Real.log_le_sub_one_of_pos (mul_pos hc_pos hL_pos)
  rw [Real.log_mul hc_pos.ne' hL_pos.ne', Real.log_inv,
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_four_eq] at hlogc
  have h2c : 2 * c = Real.exp (-1) / 2 := by
    dsimp only [c]; rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']; ring
  have hlogL : 2 * Real.log L ≤ (Real.exp (-1) / 2) * L + 4 * Real.log 2 := by
    rw [← h2c]; linarith
  have hlog16m : Real.log (16 * m) = 4 * Real.log 2 + Real.log 2 * L := by
    rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) hm_pos.ne',
      show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow,
      show Real.log 2 * L = Real.log m from by
        dsimp only [L]; rw [← Real.log_div_log]; field_simp [hlog2_pos.ne']]
    push_cast; ring
  have hstrict : (1 / 2 + Real.exp (-1) / 2) * L < Real.log 2 * L :=
    mul_lt_mul_of_pos_right (by linarith [Real.exp_neg_one_lt_d9, Real.log_two_gt_d9]) hL_pos
  linarith

private lemma bernoulliHomMeasure_real_mono_of_isUpperSet {ι : Type*} [Finite ι]
    {A : Set (ι → Bool)} (hA : IsUpperSet A) {a b : unitInterval} (hab : a ≤ b) :
    (bernoulliHomMeasure ι a).real A ≤ (bernoulliHomMeasure ι b).real A := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · by_cases hne : A.Nonempty
    · by_cases huniv : A = Set.univ
      · simp [huniv]
      · exact (bernoulliHomMeasure_real_strictMono_of_isUpperSet hA hne huniv hlt).le
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

/-- **Transitive Sharp Threshold (Derivative Form)**: for a finite set $\iota$ with $|\iota| \ge 2$
carrying a transitive action of a group $G$, any $G$-invariant increasing event
$A \subseteq (\iota \to \mathrm{Bool})$, and any $p \in (0, 1)$,
$\frac{d}{dp}\mathbb{P}_p(A) \ge \mathbb{P}_p(A)(1 - \mathbb{P}_p(A))\log_2 |\iota|$. -/
theorem transitive_sharp_threshold_deriv {G ι : Type*} [Group G] [MulAction G ι]
    [MulAction.IsPretransitive G ι] [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (hinv : ∀ (g : G) (ω : ι → Bool), (fun i ↦ ω (g • i)) ∈ A ↔ ω ∈ A)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (bernoulliHomMeasure ι p).real A * (1 - (bernoulliHomMeasure ι p).real A) *
        Real.logb 2 (Fintype.card ι) ≤
      deriv (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s)) (p : ℝ) := by
  classical
  set μ : ℝ := (bernoulliHomMeasure ι p).real A; set V : ℝ := μ * (1 - μ)
  set D : ℝ := deriv (fun s : ℝ ↦ multilinearExt A (fun _ ↦ s)) (p : ℝ)
  have hD_eq : D = ∑ i : ι, (bernoulliHomMeasure ι p).real (pivotalSet A i) :=
    deriv_multilinearExt_const_eq_sum_pivotalSet_of_isUpperSet hA p
  have hD_nn : 0 ≤ D := by rw [hD_eq]; exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hμ0 : 0 ≤ μ := measureReal_nonneg; have hμ1 : μ ≤ 1 := measureReal_le_one
  have hV_nn : 0 ≤ V := mul_nonneg hμ0 (sub_nonneg.mpr hμ1)
  rcases eq_or_lt_of_le hV_nn with hV0 | hV_pos
  · rw [← hV0, zero_mul]; exact hD_nn
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 fun h ↦ by linarith [show V = 0 by simp [V, ← h]]
    have hμ_lt1 : μ < 1 := lt_of_le_of_ne hμ1 fun h ↦ by linarith [show V = 0 by simp [V, h]]
    have hAne : A.Nonempty := by
      by_contra h; linarith [show μ = 0 by simp [μ, Set.not_nonempty_iff_eq_empty.mp h]]
    have hAproper : A ≠ Set.univ := fun h ↦ by linarith [show μ = 1 by simp [μ, h]]
    have hD_pos : 0 < D := by
      rcases exists_downBoundarySize_ne_zero_of_nonempty_of_ne_univ hA hAne hAproper with
        ⟨ω₀, hω₀⟩
      have hmul := mul_deriv_multilinearExt_const_eq_integral_downBoundarySize hA p
      rw [integral_bernoulliHomMeasure_eq_sum] at hmul
      have hsum_pos : 0 < ∑ ω : ι → Bool, bernWeight p ω * (downBoundarySize A ω : ℝ) :=
        (mul_pos (bernWeight_pos hp0 hp1 ω₀) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hω₀))).trans_le
          (Finset.single_le_sum (fun ω _ ↦ mul_nonneg (bernWeight_nonneg p ω) (Nat.cast_nonneg _))
            (Finset.mem_univ ω₀))
      exact pos_of_mul_pos_right (hmul.symm ▸ hsum_pos) hp0.le
    have hsym : ∀ i j : ι, (bernoulliHomMeasure ι p).real (pivotalSet A i) =
        (bernoulliHomMeasure ι p).real (pivotalSet A j) := fun i j ↦ by
      rcases MulAction.exists_smul_eq G i j with ⟨g, rfl⟩
      rw [bernoulliHomMeasure_real_arrowCongr (MulAction.toPerm g).symm p (pivotalSet A i)]
      symm; congr 1; ext ω; simp only [Set.mem_preimage, mem_pivotalSet]
      have hact : Equiv.arrowCongr (MulAction.toPerm g).symm (Equiv.refl Bool) ω =
          fun k ↦ ω (g • k) := by ext k; simp
      have hsc : ∀ b : Bool,
          setCoord (fun k ↦ ω (g • k)) i b = fun k ↦ setCoord ω (g • i) b (g • k) := fun b ↦ by
        ext k; by_cases hki : k = i
        · subst hki; simp
        · have hne : g • k ≠ g • i := fun heq ↦ hki ((MulAction.toPerm g).injective heq)
          simp [setCoord_of_ne _ _ hne, setCoord_of_ne _ _ hki]
      rw [hact, hsc true, hsc false, hinv g, hinv g]
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    set m : ℝ := (Fintype.card ι : ℝ)
    have hm2 : 2 ≤ m := Nat.ofNat_le_cast.mpr hcard; have hm_pos : 0 < m := by linarith
    set inf₀ : ℝ := (bernoulliHomMeasure ι p).real (pivotalSet A i₀)
    have hD_m : D = m * inf₀ := by
      rw [hD_eq, Finset.sum_congr rfl fun i _ ↦ hsym i i₀]
      simp [Finset.sum_const, nsmul_eq_mul, m, inf₀]
    have hsum_sq : ∑ i : ι, ((bernoulliHomMeasure ι p).real (pivotalSet A i)) ^ 2 = D ^ 2 / m := by
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [hsym i i₀]]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hD_m]; change m * inf₀ ^ 2 = (m * inf₀) ^ 2 / m; field_simp [hm_pos.ne']
    have hrt := variance_mul_log_div_sum_coordInfluence_sq_le_half_totalInfluence hA hp0 hp1 hV_pos
    rw [← hD_eq, hsum_sq] at hrt
    set y : ℝ := D / V; have hy_pos : 0 < y := div_pos hD_pos hV_pos
    have hD_vy : D = V * y := (mul_div_cancel₀ D hV_pos.ne').symm
    have hpq_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
    have hpqV_le : (p : ℝ) * (1 - (p : ℝ)) * V ≤ 1 / 16 := by
      have : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 / 4 := by nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
      have : V ≤ 1 / 4 := by dsimp only [V]; nlinarith [sq_nonneg (μ - 1 / 2)]
      nlinarith
    have hlog_ge : Real.log (16 * m / y ^ 2) ≤
        Real.log (V / ((p : ℝ) * (1 - (p : ℝ)) * (D ^ 2 / m))) := by
      rw [show V / ((p : ℝ) * (1 - (p : ℝ)) * (D ^ 2 / m)) =
          m / ((p : ℝ) * (1 - (p : ℝ)) * V * y ^ 2) from by
        rw [hD_vy]; field_simp [hV_pos.ne', hpq_pos.ne', hm_pos.ne', hy_pos.ne']]
      refine Real.log_le_log (by positivity) ?_
      rw [show 16 * m / y ^ 2 = m / ((1 / 16 : ℝ) * y ^ 2) by field_simp [hy_pos.ne']]
      exact div_le_div_of_nonneg_left hm_pos.le (by positivity)
        (mul_le_mul_of_nonneg_right hpqV_le (sq_nonneg y))
    have hdiv : Real.log (V / ((p : ℝ) * (1 - (p : ℝ)) * (D ^ 2 / m))) ≤ (1 / 2 : ℝ) * y := by
      have := div_le_div_of_nonneg_right hrt hV_pos.le
      rw [mul_div_cancel_left₀ _ hV_pos.ne'] at this
      linarith [show (1 / 2 : ℝ) * D / V = (1 / 2 : ℝ) * y by dsimp only [y]; ring]
    have hineq := hlog_ge.trans hdiv
    rw [Real.log_div (by positivity) (sq_pos_of_pos hy_pos).ne', Real.log_pow] at hineq
    push_cast at hineq
    have hy_ge : Real.logb 2 m ≤ y := by
      by_contra hlt; push Not at hlt
      linarith [Real.log_lt_log hy_pos hlt, half_mul_add_two_mul_log_lt_log_sixteen_mul hm2]
    simpa [← hD_vy] using mul_le_mul_of_nonneg_left hy_ge hV_pos.le

/-- **Integrated Transitive Sharp Threshold (Odds Form)**: for a finite set $\iota$ with
$|\iota| \ge 1$ carrying a transitive $G$-action and a $G$-invariant increasing event $A$, if
$\mathbb{P}_{p^*}(A) = 1/2$ and $p \le p^*$, then
$\frac{\mathbb{P}_p(A)}{1 - \mathbb{P}_p(A)} \le \exp\bigl(-(p^* - p)\log_2 |\iota|\bigr)$. -/
theorem transitive_sharp_threshold_odds_le {G ι : Type*} [Group G] [MulAction G ι]
    [MulAction.IsPretransitive G ι] [Fintype ι] (hcard : 1 ≤ Fintype.card ι)
    {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (hinv : ∀ (g : G) (ω : ι → Bool), (fun i ↦ ω (g • i)) ∈ A ↔ ω ∈ A)
    {pStar p : unitInterval} (hpStar : (bernoulliHomMeasure ι pStar).real A = 1 / 2)
    (hp : p ≤ pStar) :
    (bernoulliHomMeasure ι p).real A / (1 - (bernoulliHomMeasure ι p).real A) ≤
      Real.exp (-((pStar : ℝ) - (p : ℝ)) * Real.logb 2 (Fintype.card ι)) := by
  have hμp_le : (bernoulliHomMeasure ι p).real A ≤ 1 / 2 :=
    (bernoulliHomMeasure_real_mono_of_isUpperSet hA hp).trans_eq hpStar
  have hμp_nn : 0 ≤ (bernoulliHomMeasure ι p).real A := measureReal_nonneg
  rcases Nat.eq_or_lt_of_le hcard with h1 | h2
  · rw [← h1, Nat.cast_one, Real.logb_one, mul_zero, Real.exp_zero, div_le_one (by linarith)]
    linarith
  · have hpStar_lt1 : (pStar : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one pStar) fun h1' ↦ by
      rw [show pStar = 1 from Subtype.ext h1', bernoulliHomMeasure_one, measureReal_def,
        Measure.dirac_apply' _ (measurableSet_pi_bool A)] at hpStar
      by_cases h : (fun _ : ι ↦ true) ∈ A <;> simp [h] at hpStar
    rcases eq_or_lt_of_le hμp_nn with hμ0 | hμ_pos
    · rw [← hμ0, zero_div]; exact (Real.exp_pos _).le
    · let μf : ℝ → ℝ := fun s ↦ multilinearExt A (fun _ ↦ s)
      set c : ℝ := Real.logb 2 (Fintype.card ι)
      let Φ : ℝ → ℝ := fun s ↦ Real.log (μf s / (1 - μf s)) - c * s
      have hμf_eq : ∀ q : unitInterval, μf (q : ℝ) = (bernoulliHomMeasure ι q).real A := fun q ↦
        multilinearExt_const_coe_eq_bernoulliHomMeasure_real q A
      have hμf_bounds : ∀ s ∈ Set.Icc (p : ℝ) (pStar : ℝ), 0 < μf s ∧ μf s < 1 := fun s hs ↦ by
        let qs : unitInterval := ⟨s, (unitInterval.nonneg p).trans hs.1,
          hs.2.trans (unitInterval.le_one pStar)⟩
        have hlo : (bernoulliHomMeasure ι p).real A ≤ μf s :=
          (hμf_eq qs).symm ▸ bernoulliHomMeasure_real_mono_of_isUpperSet hA hs.1
        have hhi : μf s ≤ 1 / 2 :=
          (hμf_eq qs).symm ▸ (bernoulliHomMeasure_real_mono_of_isUpperSet hA hs.2).trans_eq hpStar
        exact ⟨hμ_pos.trans_le hlo, by linarith⟩
      have hμf_cont : Continuous μf :=
        (contDiff_multilinearExt A).continuous.comp (continuous_pi fun _ ↦ continuous_id)
      have hΦ_cont : ContinuousOn Φ (Set.Icc (p : ℝ) (pStar : ℝ)) :=
        (ContinuousOn.log (hμf_cont.continuousOn.div (continuousOn_const.sub hμf_cont.continuousOn)
            fun s hs ↦ (sub_pos.mpr (hμf_bounds s hs).2).ne')
          fun s hs ↦ (div_pos (hμf_bounds s hs).1 (sub_pos.mpr (hμf_bounds s hs).2)).ne').sub
          (continuous_const.mul continuous_id).continuousOn
      have hΦ_deriv : ∀ s ∈ Set.Ioo (p : ℝ) (pStar : ℝ),
          HasDerivAt Φ (deriv μf s / (μf s * (1 - μf s)) - c) s := fun s hs ↦ by
        let qs : unitInterval := ⟨s, (unitInterval.nonneg p).trans hs.1.le,
          hs.2.le.trans (unitInterval.le_one pStar)⟩
        have hd : HasDerivAt μf _ s := hasDerivAt_multilinearExt_const_of_isUpperSet hA qs
        have hhd : HasDerivAt μf (deriv μf s) s := hd.deriv.symm ▸ hd
        have hb := hμf_bounds s ⟨hs.1.le, hs.2.le⟩
        have h1m : 1 - μf s ≠ 0 := (sub_pos.mpr hb.2).ne'
        have hdiv : HasDerivAt (fun t ↦ μf t / (1 - μf t)) (deriv μf s / (1 - μf s) ^ 2) s :=
          (hhd.fun_div (hhd.const_sub 1) h1m).congr_deriv (by ring)
        have hlog : HasDerivAt (fun t ↦ Real.log (μf t / (1 - μf t)))
            (deriv μf s / (μf s * (1 - μf s))) s :=
          (hdiv.log (div_pos hb.1 (sub_pos.mpr hb.2)).ne').congr_deriv
            (by field_simp [hb.1.ne', h1m])
        exact hlog.fun_sub (((hasDerivAt_id s).const_mul c).congr_deriv (by ring))
      have hΦ_mono : MonotoneOn Φ (Set.Icc (p : ℝ) (pStar : ℝ)) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (p : ℝ) (pStar : ℝ)) hΦ_cont
          (fun s hs ↦ (hΦ_deriv s (by simpa [interior_Icc] using hs)).hasDerivWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            have hs0 : 0 < s := (unitInterval.nonneg p).trans_lt hs.1
            have hs1 : s < 1 := hs.2.trans hpStar_lt1
            let qs : unitInterval := ⟨s, hs0.le, hs1.le⟩
            have hb := hμf_bounds s ⟨hs.1.le, hs.2.le⟩
            have hderiv_ge := transitive_sharp_threshold_deriv h2 hA hinv (p := qs) hs0 hs1
            rw [← hμf_eq qs] at hderiv_ge
            rw [sub_nonneg, le_div_iff₀ (mul_pos hb.1 (sub_pos.mpr hb.2))]
            simpa [c, mul_comm] using hderiv_ge)
      have hle := hΦ_mono ⟨le_rfl, hp⟩ ⟨hp, le_rfl⟩ hp
      have hΦ_pStar : Φ (pStar : ℝ) = -c * (pStar : ℝ) := by
        dsimp only [Φ]; rw [hμf_eq pStar, hpStar]; norm_num
      have hΦ_p : Φ (p : ℝ) = Real.log ((bernoulliHomMeasure ι p).real A /
          (1 - (bernoulliHomMeasure ι p).real A)) - c * (p : ℝ) := by dsimp only [Φ]; rw [hμf_eq p]
      rw [hΦ_p, hΦ_pStar] at hle
      have hexp := Real.exp_le_exp.mpr (show Real.log ((bernoulliHomMeasure ι p).real A /
          (1 - (bernoulliHomMeasure ι p).real A)) ≤ -((pStar : ℝ) - (p : ℝ)) * c by linarith)
      rwa [Real.exp_log (div_pos hμ_pos (by linarith))] at hexp

/-- **Integrated Transitive Sharp Threshold (Probability Decay Form)**: under the hypotheses of
`transitive_sharp_threshold_odds_le`,
$\mathbb{P}_p(A) \le \exp\bigl(-(p^* - p)\log_2 |\iota|\bigr)$. -/
theorem transitive_sharp_threshold_le {G ι : Type*} [Group G] [MulAction G ι]
    [MulAction.IsPretransitive G ι] [Fintype ι] (hcard : 1 ≤ Fintype.card ι)
    {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (hinv : ∀ (g : G) (ω : ι → Bool), (fun i ↦ ω (g • i)) ∈ A ↔ ω ∈ A)
    {pStar p : unitInterval} (hpStar : (bernoulliHomMeasure ι pStar).real A = 1 / 2)
    (hp : p ≤ pStar) :
    (bernoulliHomMeasure ι p).real A ≤
      Real.exp (-((pStar : ℝ) - (p : ℝ)) * Real.logb 2 (Fintype.card ι)) := by
  have hμ_nn : 0 ≤ (bernoulliHomMeasure ι p).real A := measureReal_nonneg
  have hμ_le : (bernoulliHomMeasure ι p).real A ≤ 1 / 2 :=
    (bernoulliHomMeasure_real_mono_of_isUpperSet hA hp).trans_eq hpStar
  exact (le_div_iff₀ (by linarith)).mpr (by nlinarith)
    |>.trans (transitive_sharp_threshold_odds_le hcard hA hinv hpStar hp)

/-- Non-degenerate witness on `Fin 3 → Bool`: the 3-variable majority event is increasing and
invariant under the transitive action of `Equiv.Perm (Fin 3)`, attains probability $1/2$ at
$p^* = 1/2$ and $5/32$ at $p = 1/4$, and satisfies the transitive sharp threshold odds bound
strictly. -/
theorem exists_transitive_sharp_threshold_witness :
    ∃ (A : Set (Fin 3 → Bool)) (pStar p : unitInterval),
      IsUpperSet A ∧
      (∀ (g : Equiv.Perm (Fin 3)) (ω : Fin 3 → Bool), (fun i ↦ ω (g • i)) ∈ A ↔ ω ∈ A) ∧
      p ≤ pStar ∧ (pStar : ℝ) = 1 / 2 ∧ (p : ℝ) = 1 / 4 ∧
      (bernoulliHomMeasure (Fin 3) pStar).real A = 1 / 2 ∧
      (bernoulliHomMeasure (Fin 3) p).real A = 5 / 32 ∧
      (bernoulliHomMeasure (Fin 3) p).real A / (1 - (bernoulliHomMeasure (Fin 3) p).real A) <
        Real.exp (-((pStar : ℝ) - (p : ℝ)) * Real.logb 2 (Fintype.card (Fin 3))) := by
  let A : Set (Fin 3 → Bool) := {ω | 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ ω i = true).card}
  let pStar : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hA : IsUpperSet A := fun _ _ hle hω ↦ le_trans hω (Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Bool.eq_true_of_true_le (hi ▸ hle i))
  have hinv : ∀ (g : Equiv.Perm (Fin 3)) (ω : Fin 3 → Bool),
      (fun i ↦ ω (g • i)) ∈ A ↔ ω ∈ A := fun g ω ↦ by
    change 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ ω (g i) = true).card ↔
      2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ ω i = true).card
    have hcard_eq : (Finset.univ.filter fun i : Fin 3 ↦ ω (g i) = true).card =
        (Finset.univ.filter fun i : Fin 3 ↦ ω i = true).card :=
      Finset.card_bij (fun i _ ↦ g i) (fun i hi ↦ by simpa using hi)
        (fun _ _ _ _ heq ↦ g.injective heq)
        (fun j hj ↦ ⟨g.symm j, by simpa using hj, g.apply_symm_apply j⟩)
    rw [hcard_eq]
  have hind : ∀ (a b c : Bool) (z : Fin 0 → Bool),
      A.indicator (fun _ ↦ (1 : ℝ)) (Fin.cons a (Fin.cons b (Fin.cons c z))) =
        if (a && b) || (a && c) || (b && c) then 1 else 0 := fun a b c z ↦ by
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    subst hz
    cases a <;> cases b <;> cases c <;>
      first | exact Set.indicator_of_mem (by decide) _ | exact Set.indicator_of_notMem (by decide) _
  have hpoly : ∀ q : unitInterval,
      (bernoulliHomMeasure (Fin 3) q).real A = 3 * (q : ℝ) ^ 2 - 2 * (q : ℝ) ^ 3 := fun q ↦ by
    rw [bernoulliHomMeasure_real_eq_sum, sum_bernWeight_cons (m := 2), sum_bernWeight_cons (m := 1),
      sum_bernWeight_cons (m := 1), sum_bernWeight_cons (m := 0), sum_bernWeight_cons (m := 0),
      sum_bernWeight_cons (m := 0), sum_bernWeight_cons (m := 0)]
    simp only [Fintype.sum_unique, bernWeight, Fin.prod_univ_zero, one_mul, hind]
    norm_num; ring
  have hpStar_val : (bernoulliHomMeasure (Fin 3) pStar).real A = 1 / 2 := by
    rw [hpoly]; norm_num [pStar]
  have hp_val : (bernoulliHomMeasure (Fin 3) p).real A = 5 / 32 := by rw [hpoly]; norm_num [p]
  refine ⟨A, pStar, p, hA, hinv, by change (1 / 4 : ℝ) ≤ 1 / 2; norm_num, rfl, rfl, hpStar_val,
    hp_val, ?_⟩
  rw [hp_val, show (5 / 32 : ℝ) / (1 - 5 / 32) = 5 / 27 by norm_num]
  have hlogb3 : Real.logb 2 (Fintype.card (Fin 3)) < 2 := by
    rw [Fintype.card_fin, Nat.cast_ofNat, Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
    norm_num
  have hexp_gt : Real.exp (-1) <
      Real.exp (-((pStar : ℝ) - (p : ℝ)) * Real.logb 2 (Fintype.card (Fin 3))) :=
    Real.exp_lt_exp.mpr (by
      change -1 < -((1 / 2 : ℝ) - 1 / 4) * Real.logb 2 (Fintype.card (Fin 3)); linarith)
  exact (by norm_num : (5 / 27 : ℝ) < 0.36787944116).trans (Real.exp_neg_one_gt_d9.trans hexp_gt)

end TransitiveSharpThreshold

end ProbabilityTheory
