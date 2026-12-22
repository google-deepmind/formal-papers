module

public import PaperLib.Analysis.Polynomial.ErdosTuran.Kernel
public import PaperLib.Analysis.Polynomial.LogCircleIntegral
public import PaperLib.Analysis.Polynomial.ZeroClustering

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Soundararajan–Erdős–Turán Angular Discrepancy of Complex Polynomials

This module proves the unconditional quantitative angular equidistribution theorems of
Erdős–Turán (`C = 16`) and Soundararajan (`C = 8 / π`, sharpened via `4 / √π`) for complex
polynomials $P \in \mathbb{C}[X]$ with $P(0) \neq 0$, validating
`Polynomial.HasErdosTuranAngularBound` unconditionally:
1. `Polynomial.rootCountInArc` and `Polynomial.rootCountInInterval`: root-angle multiplicity counts
   modulo $2\pi$ and on $[0, 2\pi)$, together with comparison to `Polynomial.zeroCountingMeasure`
   on `Complex.circleSector` and the inequality `Polynomial.erdosTuranHeight_le_erdosTuranRatio`.
2. Double-box convolution majorant upper bound `Polynomial.rootCountInArc_sub_le` and
   rotation-complement lower bound `Polynomial.abs_rootCountInInterval_sub_le` with sharp constant
   $4 / \sqrt{\pi} < 8 / \pi < 16$.
3. Unconditional proofs of `Polynomial.hasErdosTuranAngularBound_four_div_sqrt_pi`,
   `Polynomial.hasErdosTuranAngularBound_soundararajan` ($8 / \pi$),
   `Polynomial.hasErdosTuranAngularBound_sixteen` ($16$), and the unconditional bounded–Lipschitz
   discrepancy corollary
   `Polynomial.abs_integral_zeroCountingMeasure_sub_unitCircleUniformMeasure_le_unconditional`.

## Main declarations

- `Polynomial.rootCountInArc`, `Polynomial.rootCountInArc_def`,
  `Polynomial.rootCountInArc_le_natDegree`, `Polynomial.rootCountInArc_smul`,
  `Polynomial.rootCountInArc_mono`.
- `Polynomial.rootCountInInterval`, `Polynomial.rootCountInInterval_def`,
  `Polynomial.rootCountInInterval_le_rootCountInArc`,
  `Polynomial.rootCountInInterval_eq_rootCountInArc`,
  `Polynomial.rootCountInInterval_le_natDegree`, `Polynomial.rootCountInInterval_smul`,
  `Polynomial.erdosTuranHeight_le_erdosTuranRatio`.
- `Polynomial.rootCountInArc_sub_le`, `Polynomial.abs_rootCountInInterval_sub_le`,
  `Polynomial.abs_rootCountInInterval_sub_le_soundararajan`,
  `Polynomial.abs_rootCountInInterval_sub_le_erdosTuran`,
  `Polynomial.abs_sector_sub_zeroCountingMeasure_le`.
- `Polynomial.hasErdosTuranAngularBound_four_div_sqrt_pi`,
  `Polynomial.hasErdosTuranAngularBound_soundararajan`,
  `Polynomial.hasErdosTuranAngularBound_sixteen`,
  `Polynomial.abs_integral_zeroCountingMeasure_sub_unitCircleUniformMeasure_le_unconditional`.

## References

* Tamás Erdélyi, *On the oscillations of the modulus of Rudin-Shapiro polynomials around the
  middle of their ranges*, arXiv:2210.04385 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Polynomial Real ENNReal NNReal
open MeasureTheory Filter Topology

namespace Polynomial

private local instance instFactTwoPiPosErdosTuranDiscrepancy : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

private lemma multiset_countP_mono_left {α : Type*} (s : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x ∈ s, p x → q x) :
    s.countP p ≤ s.countP q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.countP_cons]
    have hsub := ih fun x hx hpx ↦ hpq x (Multiset.mem_cons_of_mem hx) hpx
    by_cases hp : p a
    · have hq : q a := hpq a (Multiset.mem_cons_self _ _) hp
      simp only [hp, hq, ↓reduceIte]
      omega
    · by_cases hq : q a
      · simp only [hp, hq, ↓reduceIte]
        omega
      · simp only [hp, hq, ↓reduceIte]
        exact hsub

private lemma multiset_countP_congr_iff {α : Type*} (s : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x ∈ s, p x ↔ q x) :
    s.countP p = s.countP q :=
  le_antisymm
    (multiset_countP_mono_left s p q fun x hx ↦ (hpq x hx).mp)
    (multiset_countP_mono_left s q p fun x hx ↦ (hpq x hx).mpr)

private lemma multiset_countP_eq_card_of_forall {α : Type*} (s : Multiset α) (p : α → Prop)
    [DecidablePred p] (hp : ∀ x ∈ s, p x) : s.countP p = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.countP_cons, Multiset.card_cons, hp a (Multiset.mem_cons_self _ _),
      ↓reduceIte, ih fun x hx ↦ hp x (Multiset.mem_cons_of_mem hx)]

private lemma multiset_countP_map_eq {α β : Type*} (s : Multiset α) (f : α → β) (p : β → Prop)
    [DecidablePred p] [DecidablePred (fun x ↦ p (f x))] :
    (s.map f).countP p = s.countP (fun x ↦ p (f x)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.countP_cons, ih]
    by_cases h : p (f a) <;> simp [h]

private lemma multiset_countP_add_countP_not {α : Type*} (s : Multiset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun z ↦ ¬ p z)] :
    s.countP p + s.countP (fun z ↦ ¬ p z) = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.countP_cons, Multiset.card_cons]
    by_cases ha : p a <;> simp [ha] <;> omega

/-- Number of roots $\alpha$ of $P$ (counted with multiplicity) whose canonical angle
$\mathrm{angleTwoPi}(\alpha)$ satisfies $e^{i\,\mathrm{angleTwoPi}(\alpha)} = e^{it}$ for some
$t \in [\alpha, \beta]$. -/
@[expose]
def rootCountInArc (P : ℂ[X]) (α β : ℝ) : ℕ :=
  @Multiset.countP ℂ
    (fun z ↦
      ∃ t ∈ Set.Icc α β, Complex.exp (t * Complex.I) = Complex.exp (angleTwoPi z * Complex.I))
    (Classical.decPred _) P.roots

/-- Unfolding equation for `Polynomial.rootCountInArc`. -/
theorem rootCountInArc_def (P : ℂ[X]) (α β : ℝ) :
    P.rootCountInArc α β =
      @Multiset.countP ℂ
        (fun z ↦ ∃ t ∈ Set.Icc α β,
          Complex.exp (t * Complex.I) = Complex.exp (angleTwoPi z * Complex.I))
        (Classical.decPred _) P.roots := rfl

/-- Number of roots $\alpha$ of $P$ (counted with multiplicity) with
$\mathrm{angleTwoPi}(\alpha) \in [\alpha, \beta]$. -/
@[expose]
def rootCountInInterval (P : ℂ[X]) (α β : ℝ) : ℕ :=
  @Multiset.countP ℂ (fun z ↦ angleTwoPi z ∈ Set.Icc α β) (Classical.decPred _) P.roots

/-- Unfolding equation for `Polynomial.rootCountInInterval`. -/
theorem rootCountInInterval_def (P : ℂ[X]) (α β : ℝ) :
    P.rootCountInInterval α β =
      @Multiset.countP ℂ (fun z ↦ angleTwoPi z ∈ Set.Icc α β) (Classical.decPred _) P.roots := rfl

/-- `Polynomial.rootCountInArc` never exceeds `P.natDegree`. -/
theorem rootCountInArc_le_natDegree (P : ℂ[X]) (α β : ℝ) :
    P.rootCountInArc α β ≤ P.natDegree := by
  rw [rootCountInArc_def]
  exact (@Multiset.countP_le_card ℂ _ (Classical.decPred _) P.roots).trans (card_roots' P)

/-- `Polynomial.rootCountInInterval` never exceeds `Polynomial.rootCountInArc`. -/
theorem rootCountInInterval_le_rootCountInArc (P : ℂ[X]) (α β : ℝ) :
    P.rootCountInInterval α β ≤ P.rootCountInArc α β := by
  rw [rootCountInInterval_def, rootCountInArc_def]
  exact @multiset_countP_mono_left ℂ P.roots _ _ (Classical.decPred _) (Classical.decPred _)
    fun z _ hz ↦ ⟨angleTwoPi z, hz, rfl⟩

/-- `Polynomial.rootCountInInterval` never exceeds `P.natDegree`. -/
theorem rootCountInInterval_le_natDegree (P : ℂ[X]) (α β : ℝ) :
    P.rootCountInInterval α β ≤ P.natDegree :=
  (P.rootCountInInterval_le_rootCountInArc α β).trans (P.rootCountInArc_le_natDegree α β)

/-- Scaling by a nonzero complex constant leaves `Polynomial.rootCountInArc` invariant. -/
theorem rootCountInArc_smul {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) (α β : ℝ) :
    (c • P).rootCountInArc α β = P.rootCountInArc α β := by
  rw [smul_eq_C_mul, rootCountInArc_def, rootCountInArc_def, roots_C_mul P hc]

/-- Scaling by a nonzero complex constant leaves `Polynomial.rootCountInInterval` invariant. -/
theorem rootCountInInterval_smul {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) (α β : ℝ) :
    (c • P).rootCountInInterval α β = P.rootCountInInterval α β := by
  rw [smul_eq_C_mul, rootCountInInterval_def, rootCountInInterval_def, roots_C_mul P hc]

/-- Monotonicity of `Polynomial.rootCountInArc` under interval inclusion. -/
theorem rootCountInArc_mono (P : ℂ[X]) {α₁ β₁ α₂ β₂ : ℝ} (hα : α₂ ≤ α₁) (hβ : β₁ ≤ β₂) :
    P.rootCountInArc α₁ β₁ ≤ P.rootCountInArc α₂ β₂ := by
  rw [rootCountInArc_def, rootCountInArc_def]
  exact @multiset_countP_mono_left ℂ P.roots _ _ (Classical.decPred _) (Classical.decPred _)
    fun _ _ ⟨t, ht, heq⟩ ↦ ⟨t, ⟨hα.trans ht.1, ht.2.trans hβ⟩, heq⟩

/-- On any subinterval $[\alpha, \beta] \subset [0, 2\pi)$ (`β < 2 * π`), `rootCountInInterval`
coincides with `rootCountInArc`. -/
theorem rootCountInInterval_eq_rootCountInArc (P : ℂ[X]) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : β < 2 * Real.pi) :
    P.rootCountInInterval α β = P.rootCountInArc α β := by
  rw [rootCountInInterval_def, rootCountInArc_def]
  refine @multiset_countP_congr_iff ℂ P.roots _ _ (Classical.decPred _) (Classical.decPred _)
    fun z _ ↦ ?_
  constructor
  · intro hz; exact ⟨angleTwoPi z, hz, rfl⟩
  · rintro ⟨t, ⟨htα, htβ⟩, heq⟩
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have him : t = angleTwoPi z + (m : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hm
    have hz0 := angleTwoPi_nonneg z
    have hz2 := angleTwoPi_lt_two_pi z
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hle : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        nlinarith [Real.two_pi_pos]
      · have hge : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        nlinarith [Real.two_pi_pos]
    subst hm0
    simp only [Int.cast_zero, zero_mul, add_zero] at him
    subst him
    exact ⟨htα, htβ⟩

/-- Over $[0, 2\pi]$, `Polynomial.rootCountInInterval` equals `P.natDegree`. -/
theorem rootCountInInterval_zero_two_pi (P : ℂ[X]) :
    P.rootCountInInterval 0 (2 * Real.pi) = P.natDegree := by
  rw [rootCountInInterval_def,
    @multiset_countP_eq_card_of_forall ℂ P.roots _ (Classical.decPred _) fun z _ ↦
      ⟨angleTwoPi_nonneg z, (angleTwoPi_lt_two_pi z).le⟩,
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm]

/-- The circle-supremum Erdős–Turán height never exceeds the $\ell^1$ Erdős–Turán ratio. -/
theorem erdosTuranHeight_le_erdosTuranRatio (P : ℂ[X]) :
    P.erdosTuranHeight ≤ P.erdosTuranRatio := by
  rw [erdosTuranHeight_def, erdosTuranRatio_def]
  exact div_le_div_of_nonneg_right P.circleSupNorm_le_l1Norm (Real.sqrt_nonneg _)

private lemma rootCountInArc_le_sum_periodicTentMajorant (P : ℂ[X]) {δ α β : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi) (hαβ : α ≤ β) :
    (P.rootCountInArc α β : ℝ) ≤
      (P.roots.map
        (fun z ↦ Real.periodicTentMajorant δ (α - δ) (β + δ) (angleTwoPi z))).sum := by
  classical
  let a : ℝ := α - δ
  let b : ℝ := β + δ
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let W : ℝ → ℝ := Real.periodicTentMajorant δ a b
  have hW_nonneg : ∀ θ : ℝ, 0 ≤ W θ := Real.periodicTentMajorant_nonneg hab
  have hW_one : ∀ θ ∈ Set.Icc (a + δ) (b - δ), 1 ≤ W θ :=
    fun θ hθ ↦ Real.one_le_periodicTentMajorant hδ0 hδpi hθ
  have hW_per : Function.Periodic W (2 * Real.pi) := Real.periodic_periodicTentMajorant δ a b
  let p_arc : ℂ → Prop := fun z ↦
    ∃ t ∈ Set.Icc α β, Complex.exp (t * Complex.I) = Complex.exp (angleTwoPi z * Complex.I)
  have hroot_le : ∀ z : ℂ, (if p_arc z then (1 : ℝ) else 0) ≤ W (angleTwoPi z) := fun z ↦ by
    by_cases hz : p_arc z
    · rw [ite_eq_left hz]
      obtain ⟨t, ht, hexp⟩ := hz
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have him : t = angleTwoPi z + (m : ℝ) * (2 * Real.pi) := by
        simpa using congrArg Complex.im hm
      have hper_eq : W t = W (angleTwoPi z) := by
        rw [him]
        simpa [mul_comm] using hW_per.int_mul m (angleTwoPi z)
      rw [← hper_eq]
      exact hW_one t ⟨by dsimp [a]; linarith [ht.1], by dsimp [b]; linarith [ht.2]⟩
    · rw [ite_eq_right hz]
      exact hW_nonneg (angleTwoPi z)
  have h1 : ∀ s : Multiset ℂ,
      ((@Multiset.countP ℂ p_arc (Classical.decPred _) s : ℕ) : ℝ) ≤
        (s.map (fun z ↦ W (angleTwoPi z))).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      simp only [Multiset.countP_cons, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add]
      have hz := hroot_le z
      by_cases h : p_arc z
      · have hz1 : (1 : ℝ) ≤ W (angleTwoPi z) := by simpa [h] using hz
        have hc1 : (@ite ℕ (p_arc z) (Classical.decPred _ z) 1 0 : ℝ) = 1 := by simp [h]
        linarith
      · have hz0 : (0 : ℝ) ≤ W (angleTwoPi z) := by simpa [h] using hz
        have hc0 : (@ite ℕ (p_arc z) (Classical.decPred _ z) 1 0 : ℝ) = 0 := by simp [h]
        linarith
  simpa [rootCountInArc_def, p_arc] using h1 P.roots

private lemma periodicTent_arc_fourierCoeff_norm_le {δ a b : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi) (k : ℕ) :
    let c : ℤ → ℂ := fun n ↦
      AddCircle.fourierCoeff (Real.periodicTentCMap δ) n * ∫ u in a..b, Complex.exp
          (-(n : ℂ) * u * Complex.I)
    ‖c ((k + 1 : ℕ) : ℤ)‖ ≤
      (Real.sin (((k + 1 : ℕ) : ℝ) * δ / 2) / (((k + 1 : ℕ) : ℝ) * δ / 2)) ^ 2 /
        (Real.pi * ((k + 1 : ℕ) : ℝ)) ∧
    ‖c (-((k + 1 : ℕ) : ℤ))‖ ≤
      (Real.sin (((k + 1 : ℕ) : ℝ) * δ / 2) / (((k + 1 : ℕ) : ℝ) * δ / 2)) ^ 2 /
        (Real.pi * ((k + 1 : ℕ) : ℝ)) := by
  intro c
  have hbound_int : ∀ n : ℤ, n ≠ 0 →
      ‖c n‖ ≤ (Real.sin ((n : ℝ) * δ / 2) / ((n : ℝ) * δ / 2)) ^ 2 / (Real.pi * |(n : ℝ)|) :=
    fun n hn ↦ by
      have hint_bound : ‖∫ u in a..b, Complex.exp (-(n : ℂ) * u * Complex.I)‖ ≤
          2 / |(n : ℝ)| := by
        rw [Real.intervalIntegral_exp_neg_int_mul hn, norm_div, norm_mul, norm_neg,
          Complex.norm_intCast, Complex.norm_I, mul_one]
        have htri : ‖Complex.exp (-(n : ℂ) * b * Complex.I) -
              Complex.exp (-(n : ℂ) * a * Complex.I)‖ ≤ 2 := by
          have h1 : ‖Complex.exp (-(n : ℂ) * b * Complex.I)‖ = 1 := by
            simpa [show -(n : ℂ) * b * Complex.I = ((-(n : ℝ) * b : ℝ) : ℂ) * Complex.I by
              push_cast; ring] using Complex.norm_exp_ofReal_mul_I (-(n : ℝ) * b)
          have h2 : ‖Complex.exp (-(n : ℂ) * a * Complex.I)‖ = 1 := by
            simpa [show -(n : ℂ) * a * Complex.I = ((-(n : ℝ) * a : ℝ) : ℂ) * Complex.I by
              push_cast; ring] using Complex.norm_exp_ofReal_mul_I (-(n : ℝ) * a)
          exact (norm_sub_le _ _).trans_eq (by rw [h1, h2]; norm_num)
        exact div_le_div_of_nonneg_right htri (abs_nonneg _)
      dsimp [c]
      rw [norm_mul, Real.fourierCoeff_periodicTentCMap_ne_zero hδ0 hδpi hn,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sq_nonneg _) Real.two_pi_pos.le)]
      have hn_abs : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
      calc
        ((Real.sin ((n : ℝ) * δ / 2) / ((n : ℝ) * δ / 2)) ^ 2 / (2 * Real.pi)) *
            ‖∫ u in a..b, Complex.exp (-(n : ℂ) * u * Complex.I)‖
          ≤ ((Real.sin ((n : ℝ) * δ / 2) / ((n : ℝ) * δ / 2)) ^ 2 / (2 * Real.pi)) *
              (2 / |(n : ℝ)|) := by
            gcongr
        _ = (Real.sin ((n : ℝ) * δ / 2) / ((n : ℝ) * δ / 2)) ^ 2 / (Real.pi * |(n : ℝ)|) := by
            field_simp [Real.pi_ne_zero, hn_abs.ne']
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  refine ⟨?_, ?_⟩
  · have h1 := hbound_int ((k + 1 : ℕ) : ℤ) (by omega)
    rw [Int.cast_natCast, abs_of_pos hk_pos] at h1
    exact h1
  · have h2 := hbound_int (-((k + 1 : ℕ) : ℤ)) (by omega)
    rw [Int.cast_neg, Int.cast_natCast, neg_mul, neg_div, Real.sin_neg, neg_div_neg_eq,
      abs_neg, abs_of_pos hk_pos] at h2
    exact h2

private lemma hasSum_roots_periodicTentMajorant_fourier (P : ℂ[X]) {δ a b : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    let c : ℤ → ℂ := fun n ↦
      AddCircle.fourierCoeff (Real.periodicTentCMap δ) n * ∫ u in a..b, Complex.exp
          (-(n : ℂ) * u * Complex.I)
    let S : ℤ → ℂ := fun n ↦
      (P.roots.map (fun z ↦ Complex.exp ((n : ℂ) * (angleTwoPi z : ℂ) * Complex.I))).sum
    HasSum (fun n : ℤ ↦ (c n * S n).re)
      (P.roots.map (fun z ↦ Real.periodicTentMajorant δ a b (angleTwoPi z))).sum := by
  intro c S
  have hpt : ∀ z : ℂ, HasSum (fun n : ℤ ↦
      (c n * Complex.exp ((n : ℂ) * (angleTwoPi z : ℂ) * Complex.I)).re)
      (Real.periodicTentMajorant δ a b (angleTwoPi z)) := fun z ↦
    (Real.hasSum_periodicTentMajorant_fourier hδ0 hδpi a b (angleTwoPi z)).congr_fun fun _ ↦ rfl
  suffices ∀ m : Multiset ℂ,
      HasSum (fun n : ℤ ↦ (c n * (m.map (fun z ↦
          Complex.exp ((n : ℂ) * (angleTwoPi z : ℂ) * Complex.I))).sum).re)
        (m.map (fun z ↦ Real.periodicTentMajorant δ a b (angleTwoPi z))).sum from this P.roots
  intro m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, Complex.add_re]
    exact (hpt z).add ih

private lemma roots_exp_sum_bound {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) (k : ℕ) :
    let S : ℤ → ℂ := fun n ↦
      (P.roots.map (fun z ↦ Complex.exp ((n : ℂ) * (angleTwoPi z : ℂ) * Complex.I))).sum
    ‖S ((k + 1 : ℕ) : ℤ)‖ ≤ 2 * ((k + 1 : ℕ) : ℝ) * Real.log P.erdosTuranHeight ∧
    ‖S (-((k + 1 : ℕ) : ℤ))‖ ≤ 2 * ((k + 1 : ℕ) : ℝ) * Real.log P.erdosTuranHeight := by
  intro S
  have hpos := norm_sum_exp_roots_le h0 (Nat.succ_pos k)
  have heq_pos : S ((k + 1 : ℕ) : ℤ) =
      (P.roots.map (fun z ↦
        Complex.exp ((((k + 1 : ℕ) : ℝ) * angleTwoPi z : ℝ) * Complex.I))).sum := by
    dsimp [S]; congr 1; refine Multiset.map_congr rfl fun z _ ↦ ?_; push_cast; ring_nf
  have heq_neg : S (-((k + 1 : ℕ) : ℤ)) = starRingEnd ℂ (S ((k + 1 : ℕ) : ℤ)) := by
    dsimp [S]
    rw [map_multiset_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ ↦ ?_)
    simp only [Function.comp_apply, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_I]; ring
  rw [heq_neg, Complex.norm_conj, heq_pos]
  exact ⟨hpos, hpos⟩

/-- **Soundararajan–Erdős–Turán upper bound** on `Polynomial.rootCountInArc` (`C = 4 / √π`):
for every $P \in \mathbb{C}[X]$ of degree $n \ge 1$ with $P(0) \neq 0$ and every closed interval
$[\alpha, \beta] \subseteq \mathbb{R}$ ($\alpha \le \beta$),
$N_{\mathrm{arc}}([\alpha, \beta], P) - \frac{n(\beta - \alpha)}{2\pi} \le
\frac{4}{\sqrt{\pi}} \sqrt{n \log H(P)}$. -/
theorem rootCountInArc_sub_le {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) (hdeg : 1 ≤ P.natDegree)
    {α β : ℝ} (hαβ : α ≤ β) :
    (P.rootCountInArc α β : ℝ) - (P.natDegree : ℝ) * (β - α) / (2 * Real.pi) ≤
      (4 / Real.sqrt Real.pi) * Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight) := by
  classical
  have hN_pos : (0 : ℝ) < P.natDegree := Nat.cast_pos.mpr (by omega)
  have hH_ge : 2 ≤ P.erdosTuranHeight := two_le_erdosTuranHeight h0 hdeg
  have hlogH_pos : 0 < Real.log P.erdosTuranHeight :=
    lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hH_ge)
  let δ : ℝ := 2 * Real.sqrt (Real.pi * Real.log P.erdosTuranHeight / P.natDegree)
  have hδ_pos : 0 < δ := mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))
  have hδ_algebra : (P.natDegree : ℝ) * δ / Real.pi =
      (2 / Real.sqrt Real.pi) * Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight) := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    dsimp [δ]
    rw [div_pow, mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt hpi_pos.le,
      Real.sq_sqrt (mul_nonneg hN_pos.le hlogH_pos.le), Real.sq_sqrt (by positivity)]
    field_simp [hpi_pos.ne', hN_pos.ne']
  by_cases hlarge : 2 * Real.pi ≤ (β - α) + 2 * δ
  · have hle_deg : (P.rootCountInArc α β : ℝ) ≤ P.natDegree := by
      exact_mod_cast P.rootCountInArc_le_natDegree α β
    calc
      (P.rootCountInArc α β : ℝ) - (P.natDegree : ℝ) * (β - α) / (2 * Real.pi)
        ≤ (P.natDegree : ℝ) - (P.natDegree : ℝ) * (β - α) / (2 * Real.pi) := by linarith
      _ = (P.natDegree : ℝ) * (2 * Real.pi - (β - α)) / (2 * Real.pi) := by
          field_simp [Real.two_pi_pos.ne']
      _ ≤ (P.natDegree : ℝ) * (2 * δ) / (2 * Real.pi) := by gcongr; linarith
      _ = (P.natDegree : ℝ) * δ / Real.pi := by field_simp [Real.pi_ne_zero]
      _ = (2 / Real.sqrt Real.pi) * Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight) :=
          hδ_algebra
      _ ≤ (4 / Real.sqrt Real.pi) *
            Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight) := by gcongr; norm_num
  push Not at hlarge
  have hδ_lt_pi : δ < Real.pi := by linarith
  let a : ℝ := α - δ
  let b : ℝ := β + δ
  have hcount_le_sum := rootCountInArc_le_sum_periodicTentMajorant P hδ_pos hδ_lt_pi hαβ
  let c : ℤ → ℂ := fun n ↦
    AddCircle.fourierCoeff (Real.periodicTentCMap δ) n * ∫ u in a..b, Complex.exp
        (-(n : ℂ) * u * Complex.I)
  have hc_zero : c 0 = (((b - a) / (2 * Real.pi) : ℝ) : ℂ) := by
    dsimp [c]
    rw [Real.fourierCoeff_periodicTentCMap_zero hδ_pos hδ_lt_pi]
    simp only [Int.cast_zero, neg_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul]
    push_cast; ring
  have hc_bound : ∀ k : ℕ,
      ‖c ((k + 1 : ℕ) : ℤ)‖ ≤
        (Real.sin (((k + 1 : ℕ) : ℝ) * δ / 2) / (((k + 1 : ℕ) : ℝ) * δ / 2)) ^ 2 /
          (Real.pi * ((k + 1 : ℕ) : ℝ)) ∧
      ‖c (-((k + 1 : ℕ) : ℤ))‖ ≤
        (Real.sin (((k + 1 : ℕ) : ℝ) * δ / 2) / (((k + 1 : ℕ) : ℝ) * δ / 2)) ^ 2 /
          (Real.pi * ((k + 1 : ℕ) : ℝ)) :=
    periodicTent_arc_fourierCoeff_norm_le hδ_pos hδ_lt_pi
  let S : ℤ → ℂ := fun n ↦
    (P.roots.map (fun z ↦ Complex.exp ((n : ℂ) * (angleTwoPi z : ℂ) * Complex.I))).sum
  have hS_zero : S 0 = (P.natDegree : ℂ) := by
    dsimp [S]
    have hmap : P.roots.map (fun z : ℂ ↦
          Complex.exp (((0 : ℤ) : ℂ) * (angleTwoPi z : ℂ) * Complex.I)) =
        Multiset.replicate P.roots.card (1 : ℂ) :=
      Multiset.eq_replicate.mpr ⟨by simp, fun _ hx ↦ by
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; simp⟩
    rw [hmap, Multiset.sum_replicate, nsmul_eq_mul, mul_one,
      (IsAlgClosed.splits P).natDegree_eq_card_roots.symm]
  have hS_bound : ∀ k : ℕ,
      ‖S ((k + 1 : ℕ) : ℤ)‖ ≤ 2 * ((k + 1 : ℕ) : ℝ) * Real.log P.erdosTuranHeight ∧
      ‖S (-((k + 1 : ℕ) : ℤ))‖ ≤ 2 * ((k + 1 : ℕ) : ℝ) * Real.log P.erdosTuranHeight :=
    roots_exp_sum_bound h0
  have hW_hasSum : HasSum (fun n : ℤ ↦ (c n * S n).re)
      (P.roots.map (fun z ↦ Real.periodicTentMajorant δ a b (angleTwoPi z))).sum :=
    hasSum_roots_periodicTentMajorant_fourier P hδ_pos hδ_lt_pi
  have hpair := hW_hasSum.nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at hpair
  have hzero_term : (c 0 * S 0).re = (P.natDegree : ℝ) * (b - a) / (2 * Real.pi) := by
    rw [hc_zero, hS_zero, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, hzero_term] at hpair
  have hsinc_sum :=
    Real.hasSum_sq_sinc_half_mul hδ_pos (by linarith [Real.pi_pos] : δ ≤ 2 * Real.pi)
  have hmajor_sum := hsinc_sum.mul_left (4 * Real.log P.erdosTuranHeight / Real.pi)
  have hterm_le : ∀ k : ℕ,
      (c ((k + 1 : ℕ) : ℤ) * S ((k + 1 : ℕ) : ℤ)).re +
          (c (-((k + 1 : ℕ) : ℤ)) * S (-((k + 1 : ℕ) : ℤ))).re ≤
        (4 * Real.log P.erdosTuranHeight / Real.pi) *
          (Real.sin (((k + 1 : ℕ) : ℝ) * δ / 2) / (((k + 1 : ℕ) : ℝ) * δ / 2)) ^ 2 := fun k ↦ by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have h1 : (c ((k + 1 : ℕ) : ℤ) * S ((k + 1 : ℕ) : ℤ)).re ≤
        ‖c ((k + 1 : ℕ) : ℤ)‖ * ‖S ((k + 1 : ℕ) : ℤ)‖ :=
      (Complex.re_le_norm _).trans_eq (norm_mul _ _)
    have h2 : (c (-((k + 1 : ℕ) : ℤ)) * S (-((k + 1 : ℕ) : ℤ))).re ≤
        ‖c (-((k + 1 : ℕ) : ℤ))‖ * ‖S (-((k + 1 : ℕ) : ℤ))‖ :=
      (Complex.re_le_norm _).trans_eq (norm_mul _ _)
    have hb1 := mul_le_mul (hc_bound k).1 (hS_bound k).1 (norm_nonneg _) (by positivity)
    have hb2 := mul_le_mul (hc_bound k).2 (hS_bound k).2 (norm_nonneg _) (by positivity)
    calc
      (c ((k + 1 : ℕ) : ℤ) * S ((k + 1 : ℕ) : ℤ)).re +
          (c (-((k + 1 : ℕ) : ℤ)) * S (-((k + 1 : ℕ) : ℤ))).re
        ≤ 2 * (((Real.sin (((k + 1 : ℕ) : ℝ) * δ / 2) / (((k + 1 : ℕ) : ℝ) * δ / 2)) ^ 2 /
            (Real.pi * ((k + 1 : ℕ) : ℝ))) *
            (2 * ((k + 1 : ℕ) : ℝ) * Real.log P.erdosTuranHeight)) := by linarith
      _ = (4 * Real.log P.erdosTuranHeight / Real.pi) *
            (Real.sin (((k + 1 : ℕ) : ℝ) * δ / 2) / (((k + 1 : ℕ) : ℝ) * δ / 2)) ^ 2 := by
          field_simp [Real.pi_ne_zero, hk_pos.ne']; ring
  have htail_le := hasSum_le hterm_le hpair hmajor_sum
  have hba : (P.natDegree : ℝ) * (b - a) / (2 * Real.pi) =
      (P.natDegree : ℝ) * (β - α) / (2 * Real.pi) + (P.natDegree : ℝ) * δ / Real.pi := by
    dsimp [a, b]; field_simp [Real.pi_ne_zero]; ring
  have h4log_div : (4 * Real.log P.erdosTuranHeight / Real.pi) * (Real.pi / δ - 1 / 2) ≤
      4 * Real.log P.erdosTuranHeight / δ := by
    have hpos : 0 ≤ 4 * Real.log P.erdosTuranHeight / Real.pi := by positivity
    calc
      (4 * Real.log P.erdosTuranHeight / Real.pi) * (Real.pi / δ - 1 / 2)
        ≤ (4 * Real.log P.erdosTuranHeight / Real.pi) * (Real.pi / δ) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos
      _ = 4 * Real.log P.erdosTuranHeight / δ := by
          field_simp [Real.pi_ne_zero, hδ_pos.ne']
  have h4log_eq : 4 * Real.log P.erdosTuranHeight / δ =
      (2 / Real.sqrt Real.pi) * Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight) := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have harg_nonneg : 0 ≤ Real.pi * Real.log P.erdosTuranHeight / (P.natDegree : ℝ) := by
      positivity
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    dsimp [δ]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt harg_nonneg, mul_pow, div_pow,
      Real.sq_sqrt hpi_pos.le, Real.sq_sqrt (mul_nonneg hN_pos.le hlogH_pos.le)]
    field_simp [hpi_pos.ne', hN_pos.ne', hlogH_pos.ne']; ring
  have hsum_final :
      (2 / Real.sqrt Real.pi) * Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight) +
        (2 / Real.sqrt Real.pi) * Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight) =
      (4 / Real.sqrt Real.pi) * Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight) := by
    ring
  linarith [hcount_le_sum, htail_le, hba, h4log_div, h4log_eq, hδ_algebra, hsum_final]

/-- **Soundararajan–Erdős–Turán upper bound** on `Polynomial.rootCountInInterval`:
for every $P \in \mathbb{C}[X]$ with $P(0) \neq 0$ and every $[\alpha, \beta]$ ($\alpha \le \beta$),
$N([\alpha, \beta], P) - \frac{n(\beta - \alpha)}{2\pi} \le
\frac{4}{\sqrt{\pi}} \sqrt{n \log H(P)}$. -/
theorem rootCountInInterval_sub_le {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) {α β : ℝ} (hαβ : α ≤ β) :
    (P.rootCountInInterval α β : ℝ) - (P.natDegree : ℝ) * (β - α) / (2 * Real.pi) ≤
      (4 / Real.sqrt Real.pi) * Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight) := by
  rcases Nat.eq_zero_or_pos P.natDegree with hdeg0 | hdeg
  · have hroots : P.roots = 0 := by
      have hp : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
      rw [hp, roots_C]
    simp [rootCountInInterval_def, hroots, hdeg0]
  · exact le_trans (by
      have hcnt : (P.rootCountInInterval α β : ℝ) ≤ P.rootCountInArc α β := by
        exact_mod_cast P.rootCountInInterval_le_rootCountInArc α β
      linarith) (rootCountInArc_sub_le h0 hdeg hαβ)

private lemma natDegree_comp_C_mul_X {P : ℂ[X]} {u : ℂ} (hu : u ≠ 0) :
    (P.comp (C u * X)).natDegree = P.natDegree := by
  have hcuX_deg : (C u * X).natDegree = 1 := by
    rw [C_mul_X_eq_monomial, natDegree_monomial, ite_eq_right hu]
  rw [natDegree_comp, hcuX_deg, mul_one]

private lemma roots_comp_C_mul_X {P : ℂ[X]} (hP : P ≠ 0) {u : ℂ} (hu : u ≠ 0) :
    (P.comp (C u * X)).roots = P.roots.map (fun z ↦ u⁻¹ * z) := by
  have hfac : P = C P.leadingCoeff * (P.roots.map (fun α ↦ X - C α)).prod :=
    (IsAlgClosed.splits P).eq_prod_roots
  have hcomp_prod : ∀ m : Multiset ℂ,
      (m.map (fun α ↦ X - C α)).prod.comp (C u * X) =
        C (u ^ m.card) * (m.map (fun α ↦ X - C (u⁻¹ * α))).prod := fun m ↦ by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons α s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comp, ih, sub_comp,
        X_comp, C_comp]
      have hlin : C u * X - C α = C u * (X - C (u⁻¹ * α)) := by
        rw [mul_sub, ← C_mul, mul_inv_cancel_left₀ hu]
      have hpow : C u * C (u ^ s.card) = C (u ^ (s.card + 1)) := by
        rw [← C_mul, pow_succ']
      rw [hlin, mul_assoc, mul_left_comm (X - C (u⁻¹ * α)) (C (u ^ s.card)), ← mul_assoc, hpow]
  have hQ_eq : P.comp (C u * X) =
      C (P.leadingCoeff * u ^ P.roots.card) *
        (P.roots.map (fun α ↦ X - C (u⁻¹ * α))).prod := by
    conv_lhs => rw [hfac, mul_comp, C_comp, hcomp_prod P.roots, ← mul_assoc, ← C_mul]
  rw [hQ_eq]
  have hlc : P.leadingCoeff * u ^ P.roots.card ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (pow_ne_zero _ hu)
  rw [roots_C_mul _ hlc]
  clear hfac hQ_eq hcomp_prod hlc
  induction P.roots using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    have hprod_ne : (s.map (fun β ↦ X - C (u⁻¹ * β))).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h ↦ ?_
      obtain ⟨β, _, h0⟩ := Multiset.mem_map.mp h
      exact X_sub_C_ne_zero _ h0
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hprod_ne), roots_X_sub_C, ih]
    simp

private lemma complement_countP_le_rotated_rootCountInInterval {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 2 * Real.pi)
    (p : ℂ → Prop) [DecidablePred (fun z ↦ ¬ p z)]
    (hp_compl : ∀ z ∈ P.roots, ¬ p z → angleTwoPi z ≤ α ∨ β < angleTwoPi z) :
    P.roots.countP (fun z ↦ ¬ p z) ≤
      (P.comp (C (Complex.exp ((β : ℂ) * Complex.I)) * X)).rootCountInInterval 0
        (2 * Real.pi - (β - α)) := by
  have hP : P ≠ 0 := fun h ↦ h0 (by simp [h])
  let u : ℂ := Complex.exp ((β : ℂ) * Complex.I)
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  let Q : ℂ[X] := P.comp (C u * X)
  have hQ_roots : Q.roots = P.roots.map (fun z ↦ u⁻¹ * z) := roots_comp_C_mul_X hP hu0
  have hmap_mem :
      ∀ z ∈ P.roots, ¬ p z → angleTwoPi (u⁻¹ * z) ∈ Set.Icc 0 (2 * Real.pi - (β - α)) := by
    intro z hz hnp
    have hz0 : z ≠ 0 := fun hzero ↦ h0 (by
      simpa [coeff_zero_eq_eval_zero, IsRoot, hzero] using (mem_roots hP).mp hz)
    have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hzu_eq : ∀ s : ℝ,
        Complex.exp ((s : ℂ) * Complex.I) = u⁻¹ * Complex.exp ((angleTwoPi z : ℂ) * Complex.I) →
        u⁻¹ * z = (‖z‖ : ℂ) * Complex.exp ((s : ℂ) * Complex.I) := fun s hs ↦ by
      rw [hs, mul_left_comm, norm_mul_exp_angleTwoPi_mul_I]
    rcases hp_compl z hz hnp with hle | hgt
    · have hs0 : 0 ≤ angleTwoPi z - β + 2 * Real.pi := by
        linarith [angleTwoPi_nonneg z]
      have hs_hi : angleTwoPi z - β + 2 * Real.pi ≤ 2 * Real.pi - (β - α) := by linarith
      have hs_lt : angleTwoPi z - β + 2 * Real.pi < 2 * Real.pi := by linarith
      have hexp : Complex.exp (((angleTwoPi z - β + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          u⁻¹ * Complex.exp ((angleTwoPi z : ℂ) * Complex.I) := by
        dsimp [u]
        rw [← Complex.exp_neg, ← Complex.exp_add]
        push_cast
        rw [show ((angleTwoPi z : ℂ) - (β : ℂ) + 2 * (Real.pi : ℂ)) * Complex.I =
            (-((β : ℂ) * Complex.I) + (angleTwoPi z : ℂ) * Complex.I) +
              2 * Real.pi * Complex.I by ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [angleTwoPi_eq_of_eq_mul_exp hznorm hs0 hs_lt (hzu_eq _ hexp)]
      exact ⟨hs0, hs_hi⟩
    · have hs0 : 0 ≤ angleTwoPi z - β := by linarith
      have hs_hi : angleTwoPi z - β ≤ 2 * Real.pi - (β - α) := by
        linarith [angleTwoPi_lt_two_pi z]
      have hs_lt : angleTwoPi z - β < 2 * Real.pi := by
        linarith [angleTwoPi_lt_two_pi z]
      have hexp : Complex.exp (((angleTwoPi z - β : ℝ) : ℂ) * Complex.I) =
          u⁻¹ * Complex.exp ((angleTwoPi z : ℂ) * Complex.I) := by
        dsimp [u]
        rw [← Complex.exp_neg, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [angleTwoPi_eq_of_eq_mul_exp hznorm hs0 hs_lt (hzu_eq _ hexp)]
      exact ⟨hs0, hs_hi⟩
  change P.roots.countP (fun z ↦ ¬ p z) ≤ Q.rootCountInInterval 0 (2 * Real.pi - (β - α))
  rw [rootCountInInterval_def, hQ_roots,
    @multiset_countP_map_eq ℂ ℂ P.roots (fun z ↦ u⁻¹ * z) _
      (Classical.decPred _) (Classical.decPred _)]
  exact @multiset_countP_mono_left ℂ P.roots _ _ _ (Classical.decPred _) fun z hz hnp ↦
    hmap_mem z hz hnp

/-- **Soundararajan–Erdős–Turán discrepancy bound** on `Polynomial.rootCountInInterval`
(`C = 4 / √π`): for every $P \in \mathbb{C}[X]$ with $P(0) \neq 0$ and every
$[\alpha, \beta] \subseteq [0, 2\pi]$,
$|N([\alpha, \beta], P) - \frac{n(\beta - \alpha)}{2\pi}| \le
\frac{4}{\sqrt{\pi}} \sqrt{n \log H(P)}$. -/
theorem abs_rootCountInInterval_sub_le {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    |(P.rootCountInInterval α β : ℝ) - (P.natDegree : ℝ) * (β - α) / (2 * Real.pi)| ≤
      (4 / Real.sqrt Real.pi) * Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight) := by
  have hup := rootCountInInterval_sub_le h0 hαβ
  refine abs_sub_le_iff.mpr ⟨hup, ?_⟩
  rcases Nat.eq_zero_or_pos P.natDegree with hdeg0 | hdeg
  · have hroots : P.roots = 0 := by
      have hp : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
      rw [hp, roots_C]
    simp [rootCountInInterval_def, hroots, hdeg0]
  have hN_pos : (0 : ℝ) < P.natDegree := Nat.cast_pos.mpr (by omega)
  have hH_ge : 2 ≤ P.erdosTuranHeight := two_le_erdosTuranHeight h0 hdeg
  have hlog_nonneg : 0 ≤ Real.log P.erdosTuranHeight :=
    Real.log_nonneg (one_le_two.trans hH_ge)
  rcases eq_or_lt_of_le hαβ with rfl | hαβ_lt
  · rw [sub_self, mul_zero, zero_div, zero_sub, neg_le]
    linarith [show (0 : ℝ) ≤ P.rootCountInInterval α α from Nat.cast_nonneg _,
      show (0 : ℝ) ≤ (4 / Real.sqrt Real.pi) *
        Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight) from by positivity]
  rcases eq_or_lt_of_le (show β - α ≤ 2 * Real.pi by linarith) with hfull | hlt
  · have ha0 : α = 0 := by linarith
    have hb2 : β = 2 * Real.pi := by linarith
    subst ha0 hb2
    rw [P.rootCountInInterval_zero_two_pi,
      show (P.natDegree : ℝ) * (2 * Real.pi - 0) / (2 * Real.pi) = P.natDegree from by
        rw [sub_zero]; field_simp [Real.two_pi_pos.ne'],
      sub_self]
    positivity
  · let u : ℂ := Complex.exp ((β : ℂ) * Complex.I)
    have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I β
    have hu0 : u ≠ 0 := Complex.exp_ne_zero _
    let Q : ℂ[X] := P.comp (C u * X)
    have hQ0 : Q.coeff 0 ≠ 0 := by
      simpa [Q, coeff_zero_eq_eval_zero, eval_comp] using h0
    have hQ_deg : Q.natDegree = P.natDegree := natDegree_comp_C_mul_X hu0
    have hQ_height : Q.erdosTuranHeight = P.erdosTuranHeight := erdosTuranHeight_comp_mul_X hu P
    have hcompl : (P.natDegree : ℝ) - P.rootCountInInterval α β ≤
        Q.rootCountInInterval 0 (2 * Real.pi - (β - α)) := by
      have hcnt := @complement_countP_le_rotated_rootCountInInterval P h0 α β hα hαβ_lt hβ
        (fun z ↦ angleTwoPi z ∈ Set.Icc α β) (Classical.decPred _) fun z _ hnp ↦ by
        simp only [Set.mem_Icc, not_and, not_le] at hnp
        rcases lt_or_ge (angleTwoPi z) α with h1 | h1
        · exact Or.inl h1.le
        · exact Or.inr (hnp h1)
      have hsum : P.rootCountInInterval α β +
          @Multiset.countP ℂ (fun z ↦ ¬ angleTwoPi z ∈ Set.Icc α β) (Classical.decPred _) P.roots =
          P.natDegree := by
        rw [rootCountInInterval_def, (IsAlgClosed.splits P).natDegree_eq_card_roots]
        exact @multiset_countP_add_countP_not ℂ P.roots (fun z ↦ angleTwoPi z ∈ Set.Icc α β)
          (Classical.decPred _) (Classical.decPred _)
      have hcnt' : @Multiset.countP ℂ (fun z ↦ ¬ angleTwoPi z ∈ Set.Icc α β)
          (Classical.decPred _) P.roots ≤ Q.rootCountInInterval 0 (2 * Real.pi - (β - α)) := hcnt
      have hcast : P.natDegree - P.rootCountInInterval α β ≤
          Q.rootCountInInterval 0 (2 * Real.pi - (β - α)) := by omega
      have hle_deg : P.rootCountInInterval α β ≤ P.natDegree :=
        P.rootCountInInterval_le_natDegree α β
      calc
        (P.natDegree : ℝ) - P.rootCountInInterval α β
          = ((P.natDegree - P.rootCountInInterval α β : ℕ) : ℝ) := (Nat.cast_sub hle_deg).symm
        _ ≤ Q.rootCountInInterval 0 (2 * Real.pi - (β - α)) := by exact_mod_cast hcast
    have hQ_up := Q.rootCountInInterval_sub_le hQ0
      (show (0 : ℝ) ≤ 2 * Real.pi - (β - α) by linarith)
    rw [hQ_deg, hQ_height, sub_zero] at hQ_up
    have halg : (P.natDegree : ℝ) * (β - α) / (2 * Real.pi) - P.rootCountInInterval α β =
        ((P.natDegree : ℝ) - P.rootCountInInterval α β) -
          (P.natDegree : ℝ) * (2 * Real.pi - (β - α)) / (2 * Real.pi) := by
      field_simp [Real.two_pi_pos.ne']
      ring
    linarith

private lemma four_div_sqrt_pi_lt_eight_div_pi : 4 / Real.sqrt Real.pi < 8 / Real.pi := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  rw [div_lt_div_iff₀ hsqrt_pos hpi_pos]
  have hlt : Real.pi < 2 * Real.sqrt Real.pi := by
    rw [← sq_lt_sq₀ hpi_pos.le (by positivity), mul_pow, Real.sq_sqrt hpi_pos.le]
    nlinarith [Real.pi_lt_four]
  linarith

private lemma eight_div_pi_lt_sixteen : 8 / Real.pi < 16 := by
  rw [div_lt_iff₀ Real.pi_pos]
  nlinarith [Real.two_le_pi]

/-- **Soundararajan's Erdős–Turán inequality** (`C = 8 / π`) on `Polynomial.rootCountInInterval`. -/
theorem abs_rootCountInInterval_sub_le_soundararajan {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    |(P.rootCountInInterval α β : ℝ) - (P.natDegree : ℝ) * (β - α) / (2 * Real.pi)| ≤
      (8 / Real.pi) * Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight) := by
  refine (abs_rootCountInInterval_sub_le h0 hα hαβ hβ).trans ?_
  exact mul_le_mul_of_nonneg_right four_div_sqrt_pi_lt_eight_div_pi.le (Real.sqrt_nonneg _)

/-- **Classical Erdős–Turán inequality** (`C = 16`) on `Polynomial.rootCountInInterval`. -/
theorem abs_rootCountInInterval_sub_le_erdosTuran {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    |(P.rootCountInInterval α β : ℝ) - (P.natDegree : ℝ) * (β - α) / (2 * Real.pi)| ≤
      16 * Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight) := by
  refine (abs_rootCountInInterval_sub_le_soundararajan h0 hα hαβ hβ).trans ?_
  exact mul_le_mul_of_nonneg_right eight_div_pi_lt_sixteen.le (Real.sqrt_nonneg _)

private lemma abs_sector_sub_zeroCountingMeasure_le_of_lt_two_pi {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0)
    (hdeg : 1 ≤ P.natDegree) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β < 2 * Real.pi) :
    |(β - α) / (2 * Real.pi) - P.zeroCountingMeasure.real (Complex.circleSector α β)| ≤
      (4 / Real.sqrt Real.pi) * Real.sqrt (Real.log P.erdosTuranHeight / P.natDegree) := by
  classical
  have hP : P ≠ 0 := fun h ↦ h0 (by simp [h])
  have hN_pos : (0 : ℝ) < P.natDegree := Nat.cast_pos.mpr (by omega)
  have hcnt_mem : ∀ z ∈ P.roots, z ∈ Complex.circleSector α β ↔ angleTwoPi z ∈ Set.Ioc α β := by
    intro z hz
    have hz0 : z ≠ 0 := fun hzero ↦ h0 (by
      simpa [coeff_zero_eq_eval_zero, IsRoot, hzero] using (mem_roots hP).mp hz)
    constructor
    · rintro ⟨t, ⟨htα, htβ⟩, r, hr, rfl⟩
      rw [angleTwoPi_eq_of_eq_mul_exp hr (hα.trans_lt htα).le (htβ.trans_lt hβ) rfl]
      exact ⟨htα, htβ⟩
    · intro hmem
      exact ⟨angleTwoPi z, hmem, ‖z‖, norm_pos_iff.mpr hz0, (norm_mul_exp_angleTwoPi_mul_I z).symm⟩
  have hup_cnt : P.roots.countP (· ∈ Complex.circleSector α β) ≤ P.rootCountInInterval α β := by
    rw [rootCountInInterval_def]
    exact @multiset_countP_mono_left ℂ P.roots _ _ _ (Classical.decPred _) fun z hz hmem ↦
      Set.Ioc_subset_Icc_self ((hcnt_mem z hz).mp hmem)
  have hup_real :
      P.zeroCountingMeasure.real (Complex.circleSector α β) - (β - α) / (2 * Real.pi) ≤
        (4 / Real.sqrt Real.pi) * Real.sqrt (Real.log P.erdosTuranHeight / P.natDegree) := by
    have h1 := rootCountInInterval_sub_le h0 hαβ.le
    rw [P.zeroCountingMeasure_real_apply (Complex.circleSector α β)]
    have hle : (P.roots.countP (· ∈ Complex.circleSector α β) : ℝ) / P.natDegree -
        (β - α) / (2 * Real.pi) ≤
        ((P.rootCountInInterval α β : ℝ) - (P.natDegree : ℝ) * (β - α) / (2 * Real.pi)) /
          P.natDegree := by
      have hcast : (P.roots.countP (· ∈ Complex.circleSector α β) : ℝ) ≤
          P.rootCountInInterval α β := by
        exact_mod_cast hup_cnt
      have hpi_cast :
          2 * Real.pi * (P.roots.countP (· ∈ Complex.circleSector α β) : ℝ) ≤
            2 * Real.pi * P.rootCountInInterval α β :=
        mul_le_mul_of_nonneg_left hcast Real.two_pi_pos.le
      field_simp [hN_pos.ne']
      linarith
    have hrhs_eq :
        ((4 / Real.sqrt Real.pi) * Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight)) /
          P.natDegree =
        (4 / Real.sqrt Real.pi) * Real.sqrt (Real.log P.erdosTuranHeight / P.natDegree) := by
      have hH_ge : 2 ≤ P.erdosTuranHeight := two_le_erdosTuranHeight h0 hdeg
      have hlog : 0 ≤ Real.log P.erdosTuranHeight := Real.log_nonneg (one_le_two.trans hH_ge)
      rw [mul_div_assoc]
      congr 1
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, Real.sq_sqrt (mul_nonneg hN_pos.le hlog),
        Real.sq_sqrt (div_nonneg hlog hN_pos.le)]
      field_simp [hN_pos.ne']
    exact hle.trans ((div_le_div_of_nonneg_right h1 hN_pos.le).trans_eq hrhs_eq)
  have hdown_real :
      (β - α) / (2 * Real.pi) - P.zeroCountingMeasure.real (Complex.circleSector α β) ≤
        (4 / Real.sqrt Real.pi) * Real.sqrt (Real.log P.erdosTuranHeight / P.natDegree) := by
    let u : ℂ := Complex.exp ((β : ℂ) * Complex.I)
    have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I β
    have hu0 : u ≠ 0 := Complex.exp_ne_zero _
    let Q : ℂ[X] := P.comp (C u * X)
    have hQ0 : Q.coeff 0 ≠ 0 := by simpa [Q, coeff_zero_eq_eval_zero, eval_comp] using h0
    have hQ_deg : Q.natDegree = P.natDegree := natDegree_comp_C_mul_X hu0
    have hQ_height : Q.erdosTuranHeight = P.erdosTuranHeight := erdosTuranHeight_comp_mul_X hu P
    have hcnt := @complement_countP_le_rotated_rootCountInInterval P h0 α β hα hαβ hβ.le
      (· ∈ Complex.circleSector α β) (Classical.decPred _) fun z hz hnp ↦ by
      have hnot : angleTwoPi z ∉ Set.Ioc α β := fun hm ↦ hnp ((hcnt_mem z hz).mpr hm)
      simp only [Set.mem_Ioc, not_and] at hnot
      rcases le_or_gt (angleTwoPi z) α with hle | hgt
      · exact Or.inl hle
      · exact Or.inr (lt_of_not_ge (hnot hgt))
    have hsum : @Multiset.countP ℂ (· ∈ Complex.circleSector α β) (Classical.decPred _) P.roots +
        @Multiset.countP ℂ (fun z ↦ ¬ z ∈ Complex.circleSector α β)
          (Classical.decPred _) P.roots = P.natDegree := by
      rw [(IsAlgClosed.splits P).natDegree_eq_card_roots]
      exact @multiset_countP_add_countP_not ℂ P.roots (· ∈ Complex.circleSector α β)
        (Classical.decPred _) (Classical.decPred _)
    have hcnt' : @Multiset.countP ℂ (fun z ↦ ¬ z ∈ Complex.circleSector α β)
        (Classical.decPred _) P.roots ≤ Q.rootCountInInterval 0 (2 * Real.pi - (β - α)) := hcnt
    have hcompl : (P.natDegree : ℝ) - P.roots.countP (· ∈ Complex.circleSector α β) ≤
        Q.rootCountInInterval 0 (2 * Real.pi - (β - α)) := by
      have hsub_nat : P.natDegree - P.roots.countP (· ∈ Complex.circleSector α β) ≤
          Q.rootCountInInterval 0 (2 * Real.pi - (β - α)) := by
        change P.natDegree - @Multiset.countP ℂ (· ∈ Complex.circleSector α β)
          (Classical.decPred _) P.roots ≤ Q.rootCountInInterval 0 (2 * Real.pi - (β - α))
        omega
      have hle_deg : P.roots.countP (· ∈ Complex.circleSector α β) ≤ P.natDegree := by
        change @Multiset.countP ℂ (· ∈ Complex.circleSector α β) (Classical.decPred _) P.roots ≤
          P.natDegree
        omega
      calc
        (P.natDegree : ℝ) - P.roots.countP (· ∈ Complex.circleSector α β)
          = ((P.natDegree - P.roots.countP (· ∈ Complex.circleSector α β) : ℕ) : ℝ) :=
            (Nat.cast_sub hle_deg).symm
        _ ≤ Q.rootCountInInterval 0 (2 * Real.pi - (β - α)) := by exact_mod_cast hsub_nat
    have hQ_up := Q.rootCountInInterval_sub_le hQ0
      (show (0 : ℝ) ≤ 2 * Real.pi - (β - α) by linarith)
    rw [hQ_deg, hQ_height, sub_zero] at hQ_up
    rw [P.zeroCountingMeasure_real_apply (Complex.circleSector α β)]
    have halg : (β - α) / (2 * Real.pi) -
        (P.roots.countP (· ∈ Complex.circleSector α β) : ℝ) / P.natDegree =
        (((P.natDegree : ℝ) - P.roots.countP (· ∈ Complex.circleSector α β)) -
          (P.natDegree : ℝ) * (2 * Real.pi - (β - α)) / (2 * Real.pi)) / P.natDegree := by
      field_simp [Real.two_pi_pos.ne', hN_pos.ne']
      ring
    have hrhs_eq :
        ((4 / Real.sqrt Real.pi) * Real.sqrt ((P.natDegree : ℝ) * Real.log P.erdosTuranHeight)) /
          P.natDegree =
        (4 / Real.sqrt Real.pi) * Real.sqrt (Real.log P.erdosTuranHeight / P.natDegree) := by
      have hH_ge : 2 ≤ P.erdosTuranHeight := two_le_erdosTuranHeight h0 hdeg
      have hlog : 0 ≤ Real.log P.erdosTuranHeight := Real.log_nonneg (one_le_two.trans hH_ge)
      rw [mul_div_assoc]
      congr 1
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, Real.sq_sqrt (mul_nonneg hN_pos.le hlog),
        Real.sq_sqrt (div_nonneg hlog hN_pos.le)]
      field_simp [hN_pos.ne']
    rw [halg]
    exact (div_le_div_of_nonneg_right (by linarith) hN_pos.le).trans_eq hrhs_eq
  exact abs_sub_le_iff.mpr ⟨hdown_real, hup_real⟩

/-- **Soundararajan–Erdős–Turán sector discrepancy** (`C = 4 / √π`): for every $P \in \mathbb{C}[X]$
with $P(0) \neq 0$, $1 \le \deg P$, and $0 \le \alpha < \beta \le 2\pi$,
$|(\beta - \alpha)/(2\pi) - \nu_P(S(\alpha, \beta))| \le
\frac{4}{\sqrt{\pi}} \sqrt{\log H(P) / \deg P}$. -/
theorem abs_sector_sub_zeroCountingMeasure_le {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0)
    (hdeg : 1 ≤ P.natDegree) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 2 * Real.pi) :
    |(β - α) / (2 * Real.pi) - P.zeroCountingMeasure.real (Complex.circleSector α β)| ≤
      (4 / Real.sqrt Real.pi) * Real.sqrt (Real.log P.erdosTuranHeight / P.natDegree) := by
  classical
  rcases eq_or_lt_of_le hβ with rfl | hβ_lt
  · have hP : P ≠ 0 := fun hp ↦ h0 (by simp [hp])
    have hzero_not_root : (0 : ℂ) ∉ P.roots := fun hz ↦
      h0 (by simpa [IsRoot, coeff_zero_eq_eval_zero] using (mem_roots hP).mp hz)
    have hfull : P.zeroCountingMeasure.real (Complex.circleSector 0 (2 * Real.pi)) = 1 := by
      rw [Complex.circleSector_zero_two_pi, P.zeroCountingMeasure_real_apply]
      have hcnt : P.roots.countP (· ∈ ({z : ℂ | z ≠ 0})) = P.roots.card := by
        rw [Multiset.countP_eq_card_filter, Multiset.filter_eq_self.mpr]
        exact fun z hz hzx ↦ hzero_not_root (hzx ▸ hz)
      rw [hcnt, (IsAlgClosed.splits P).natDegree_eq_card_roots.symm,
        div_self (Nat.cast_ne_zero.mpr (by omega))]
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · rw [sub_zero, div_self Real.two_pi_pos.ne', hfull, sub_self, abs_zero]
      positivity
    · have hunion : Complex.circleSector 0 (2 * Real.pi) =
          Complex.circleSector 0 α ∪ Complex.circleSector α (2 * Real.pi) := by
        ext z; simp only [Complex.mem_circleSector_iff, Set.mem_union]
        constructor
        · rintro ⟨t, ⟨ht0, ht2π⟩, r, hr, rfl⟩
          rcases le_or_gt t α with htα | hαt
          · exact Or.inl ⟨t, ⟨ht0, htα⟩, r, hr, rfl⟩
          · exact Or.inr ⟨t, ⟨hαt, ht2π⟩, r, hr, rfl⟩
        · rintro (⟨t, ⟨ht0, htα⟩, r, hr, rfl⟩ | ⟨t, ⟨hαt, ht2π⟩, r, hr, rfl⟩)
          · exact ⟨t, ⟨ht0, htα.trans hαβ.le⟩, r, hr, rfl⟩
          · exact ⟨t, ⟨hα_pos.trans hαt, ht2π⟩, r, hr, rfl⟩
      have : IsProbabilityMeasure P.zeroCountingMeasure :=
        isProbabilityMeasure_zeroCountingMeasure hdeg
      have hmeas : P.zeroCountingMeasure.real (Complex.circleSector 0 (2 * Real.pi)) =
          P.zeroCountingMeasure.real (Complex.circleSector 0 α) +
            P.zeroCountingMeasure.real (Complex.circleSector α (2 * Real.pi)) := by
        rw [hunion, measureReal_union (Complex.disjoint_circleSector le_rfl le_rfl le_rfl)
          (Complex.measurableSet_circleSector _ _)]
      have heq_abs : (2 * Real.pi - α) / (2 * Real.pi) -
            P.zeroCountingMeasure.real (Complex.circleSector α (2 * Real.pi)) =
          -((α - 0) / (2 * Real.pi) - P.zeroCountingMeasure.real (Complex.circleSector 0 α)) := by
        rw [sub_zero, sub_div, div_self Real.two_pi_pos.ne']; linarith [hfull, hmeas]
      rw [heq_abs, abs_neg]
      exact abs_sector_sub_zeroCountingMeasure_le_of_lt_two_pi h0 hdeg le_rfl hα_pos hαβ
  · exact abs_sector_sub_zeroCountingMeasure_le_of_lt_two_pi h0 hdeg hα hαβ hβ_lt

/-- Unconditional validation of `Polynomial.HasErdosTuranAngularBound` with Soundararajan's
sharpened Fourier constant $C = 4 / \sqrt{\pi}$. -/
theorem hasErdosTuranAngularBound_four_div_sqrt_pi :
    HasErdosTuranAngularBound (4 / Real.sqrt Real.pi) := fun P h0 hdeg θ φ hθ hθφ hφ ↦ by
  refine (abs_sector_sub_zeroCountingMeasure_le h0 hdeg hθ hθφ hφ.le).trans ?_
  have hlog : Real.log P.erdosTuranHeight ≤ Real.log P.erdosTuranRatio := by
    have hH : 2 ≤ P.erdosTuranHeight := two_le_erdosTuranHeight h0 hdeg
    exact Real.log_le_log (by linarith) P.erdosTuranHeight_le_erdosTuranRatio
  gcongr

/-- Unconditional validation of `Polynomial.HasErdosTuranAngularBound` with Soundararajan's
constant $C = 8 / \pi$. -/
theorem hasErdosTuranAngularBound_soundararajan : HasErdosTuranAngularBound (8 / Real.pi) :=
  hasErdosTuranAngularBound_four_div_sqrt_pi.mono four_div_sqrt_pi_lt_eight_div_pi.le

/-- Unconditional validation of `Polynomial.HasErdosTuranAngularBound` with Erdős and Turán's
constant $C = 16$. -/
theorem hasErdosTuranAngularBound_sixteen : HasErdosTuranAngularBound 16 :=
  hasErdosTuranAngularBound_soundararajan.mono eight_div_pi_lt_sixteen.le

/-- **Unconditional bounded–Lipschitz discrepancy bound** on the unit circle: for every
$P \in \mathbb{C}[X]$ of degree $N \ge 1$ with $P(0) \neq 0$, and every bounded Lipschitz function
$f \colon \mathbb{C} \to \mathbb{R}$ with $\sup_z |f(z)| \le B$ and Lipschitz constant
$K_{\mathrm{lip}}$, $\left|\int f\,\mathrm{d}\nu_P - \int f\,\mathrm{d}\mu_{\mathbb{T}}\right| \le
31 (K_{\mathrm{lip}} + B) (\log L(P) / N)^{1/4}$. -/
theorem abs_integral_zeroCountingMeasure_sub_unitCircleUniformMeasure_le_unconditional
    {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) (hdeg : 1 ≤ P.natDegree) {K_lip : ℝ≥0} {B : ℝ}
    {f : ℂ → ℝ} (hf_bdd : ∀ z, |f z| ≤ B) (hf_lip : LipschitzWith K_lip f) :
    |∫ z, f z ∂P.zeroCountingMeasure - ∫ z, f z ∂Complex.unitCircleUniformMeasure| ≤
      31 * ((K_lip : ℝ) + B) * (Real.log P.erdosTuranRatio / P.natDegree) ^ (1 / 4 : ℝ) :=
  abs_integral_zeroCountingMeasure_sub_unitCircleUniformMeasure_le h0 hdeg
    hasErdosTuranAngularBound_sixteen hf_bdd hf_lip

end Polynomial
end
