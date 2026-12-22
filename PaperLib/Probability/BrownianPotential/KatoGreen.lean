module

public import PaperLib.Probability.BrownianPotential.GreenKernel

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Kato-Class Weights, Green-Tight Operators, and Three-Dimensional Sharpness

This module develops Chung–Zhao Kato-class weights $K_d$ on $\mathbb{R}^d$, Green-tightness
and the Green-tight norm $\|w\|_D$ on bounded open domains $D \subseteq \mathbb{R}^d$
($d \ge 3$), proves $w$ Green-tight on $D \iff \mathbf{1}_D w \in K_d$ together with the
uniform Green potential bound $|(G_D w)(x)| \le c_d \|w\|_D$, and verifies a 3D radial
sharpness benchmark, proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.katoGreenProfile`, `ProbabilityTheory.IsKatoClass`,
  `ProbabilityTheory.isKatoClass_iff_tendsto_sSup`: dimension-dependent Kato singularity kernel
  $g_d$, the Kato class $K_d$ on $\mathbb{R}^d$, and its uniform small-ball supremum limit
  characterization.
* `ProbabilityTheory.greenTightNorm`, `ProbabilityTheory.IsGreenTight`,
  `ProbabilityTheory.isGreenTight_iff_isKatoClass_indicator`: Green-tight norm $\|w\|_D$,
  Green-tightness on bounded open sets $D \subseteq \mathbb{R}^d$ ($d \ge 3$), $L^1(D)$ inclusion,
  and equivalence $w \text{ Green-tight on } D \iff \mathbf{1}_D w \in K_d$.
* `ProbabilityTheory.abs_brownianGreenPotential_le_greenTightNorm`,
  `ProbabilityTheory.integral_occupation_abs_le_greenTightNorm`: uniform Green potential and
  occupation-time bounds $|(G_D w)(x)| \le c_d \|w\|_D$ for Green-tight weights.
* `ProbabilityTheory.not_isGreenTight_rpow_neg_five_halves_unitBall_three`: explicit benchmark in
  dimension $d = 3$ showing $w(y) = \|y\|^{-5/2}$ on $B(0, 1)$ lies in $L^1(B(0, 1))$ yet fails
  Green-tightness and Kato membership, whereas replacing $\|x - y\|^{2 - d}$ by $\|x - y\|^{d - 2}$
  collapses the small-ball limit to zero.

## References

* Lucian Beznea, Alexandra Teodor, *Positive solutions to semilinear Dirichlet problems with
  general boundary data*, arXiv:2312.00126 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 4. Kato Class, Green-Tight Functions, and Equivalence -/

section KatoAndGreenTight

/-- Dimension-dependent Kato singularity kernel $g_d \colon \mathbb{R}^d \to [0, \infty)$:
$\|u\|^{2 - d}$ for $d \ge 3$, $|\log(1 / \|u\|)|$ for $d = 2$ ($u \neq 0$), $\|u\|$ for $d = 1$,
and $0$ at the origin (and in dimension $d = 0$). -/
noncomputable def katoGreenProfile (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 3 ≤ d then ‖u‖ ^ (2 - (d : ℝ))
  else if d = 2 then if u = 0 then 0 else |Real.log (1 / ‖u‖)|
  else if d = 1 then ‖u‖
  else 0

/-- Definitional formula for `katoGreenProfile`. -/
lemma katoGreenProfile_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    katoGreenProfile d u =
      if 3 ≤ d then ‖u‖ ^ (2 - (d : ℝ))
      else if d = 2 then if u = 0 then 0 else |Real.log (1 / ‖u‖)|
      else if d = 1 then ‖u‖
      else 0 := rfl

/-- In dimensions $d \ge 3$, `katoGreenProfile d u = ‖u‖ ^ (2 - d)`. -/
lemma katoGreenProfile_of_three_le {d : ℕ} (hd : 3 ≤ d)
    (u : EuclideanSpace ℝ (Fin d)) :
    katoGreenProfile d u = ‖u‖ ^ (2 - (d : ℝ)) := by
  simp [katoGreenProfile_def, hd]

/-- In dimension $d = 2$, `katoGreenProfile 2 u` is `|log(1 / ‖u‖)|` away from $0$ and $0$ at $0$.
-/
lemma katoGreenProfile_two (u : EuclideanSpace ℝ (Fin 2)) :
    katoGreenProfile 2 u = if u = 0 then 0 else |Real.log (1 / ‖u‖)| := by
  simp [katoGreenProfile_def]

/-- In dimension $d = 1$, `katoGreenProfile 1 u = ‖u‖`. -/
lemma katoGreenProfile_one (u : EuclideanSpace ℝ (Fin 1)) :
    katoGreenProfile 1 u = ‖u‖ := by
  simp [katoGreenProfile_def]

/-- Nonnegativity of `katoGreenProfile`. -/
theorem katoGreenProfile_nonneg (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ katoGreenProfile d u := by
  rw [katoGreenProfile_def]
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg u) _
  · exact le_rfl
  · exact abs_nonneg _
  · exact norm_nonneg u
  · exact le_rfl

/-- `katoGreenProfile` vanishes at the origin in every dimension. -/
@[simp]
theorem katoGreenProfile_zero (d : ℕ) :
    katoGreenProfile d 0 = 0 := by
  rw [katoGreenProfile_def]
  split_ifs with h3 h2 h1
  · have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast h3
    simp [Real.zero_rpow (by linarith : 2 - (d : ℝ) ≠ 0)]
  · simp
  · simp
  · simp
  · rfl

/-- Difference symmetry `katoGreenProfile d (x - y) = katoGreenProfile d (y - x)`. -/
theorem katoGreenProfile_sub_comm (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    katoGreenProfile d (x - y) = katoGreenProfile d (y - x) := by
  have hzero : (x - y = 0) ↔ (y - x = 0) := by
    rw [sub_eq_zero, sub_eq_zero, eq_comm]
  simp only [katoGreenProfile_def, norm_sub_rev, hzero]

/-- Measurability of `katoGreenProfile d`. -/
lemma measurable_katoGreenProfile (d : ℕ) :
    Measurable (katoGreenProfile d) := by
  unfold katoGreenProfile
  split_ifs
  · fun_prop
  · refine Measurable.ite (MeasurableSet.singleton 0) measurable_const ?_
    exact measurable_norm.comp
      (Real.measurable_log.comp (measurable_const.div measurable_norm))
  · exact measurable_norm
  · exact measurable_const

/-- Membership in Chung–Zhao's Kato class $K_d$ on $\mathbb{R}^d$: $q$ is Borel measurable and
$\sup_{x \in \mathbb{R}^d} \int_{B(x, \alpha)} g_d(x - y) |q(y)|\,\mathrm{d}y \to 0$ as
$\alpha \to 0^+$, guarded with explicit ball integrability so small-ball integrals never vanish by
non-integrability. -/
def IsKatoClass {d : ℕ} (q : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable q ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α → α < δ →
      ∀ x : EuclideanSpace ℝ (Fin d),
        IntegrableOn (fun y ↦ katoGreenProfile d (x - y) * |q y|) (Metric.ball x α) volume ∧
          (∫ y in Metric.ball x α, katoGreenProfile d (x - y) * |q y|) ≤ ε

/-- Definitional unfolding of `IsKatoClass`. -/
lemma isKatoClass_def {d : ℕ} (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsKatoClass q =
      (Measurable q ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α → α < δ →
          ∀ x : EuclideanSpace ℝ (Fin d),
            IntegrableOn (fun y ↦ katoGreenProfile d (x - y) * |q y|) (Metric.ball x α) volume ∧
              (∫ y in Metric.ball x α, katoGreenProfile d (x - y) * |q y|) ≤ ε) := rfl

/-- Definitional characterization of `IsKatoClass`. -/
@[simp, grind =]
lemma isKatoClass_iff {d : ℕ} (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsKatoClass q ↔
      Measurable q ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α → α < δ →
          ∀ x : EuclideanSpace ℝ (Fin d),
            IntegrableOn (fun y ↦ katoGreenProfile d (x - y) * |q y|) (Metric.ball x α) volume ∧
              (∫ y in Metric.ball x α, katoGreenProfile d (x - y) * |q y|) ≤ ε := Iff.rfl

/-- Equivalence of `IsKatoClass` with the small-ball supremum limit
$\lim_{\alpha \to 0^+} \sup_{x \in \mathbb{R}^d} \int_{B(x, \alpha)} g_d(x - y) |q(y)|\,\mathrm{d}y
= 0$ accompanied by uniform boundedness and integrability at some positive radius $\alpha_0 > 0$. -/
theorem isKatoClass_iff_tendsto_sSup {d : ℕ} (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsKatoClass q ↔
      Measurable q ∧
        (∃ α₀ : ℝ, 0 < α₀ ∧
          BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
            ∫ y in Metric.ball x α₀, katoGreenProfile d (x - y) * |q y|) ∧
          ∀ x : EuclideanSpace ℝ (Fin d),
            IntegrableOn (fun y ↦ katoGreenProfile d (x - y) * |q y|)
              (Metric.ball x α₀) volume) ∧
        Tendsto (fun α : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin d),
          ∫ y in Metric.ball x α, katoGreenProfile d (x - y) * |q y|)
          (𝓝[>] 0) (𝓝 0) := by
  constructor
  · rintro ⟨hq_m, hq⟩
    obtain ⟨δ₁, hδ₁, h₁⟩ := hq 1 zero_lt_one
    refine ⟨hq_m, ⟨δ₁ / 2, half_pos hδ₁, ⟨1, ?_⟩, fun x ↦ (h₁ _ (half_pos hδ₁)
      (half_lt_self hδ₁) x).1⟩, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact (h₁ _ (half_pos hδ₁) (half_lt_self hδ₁) x).2
    · rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_bd⟩ := hq (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun {α} hα0 hαδ ↦ ?_⟩
      have hα_pos : 0 < α := hα0
      have hα_lt : α < δ := by
        simpa [Real.dist_eq, abs_of_pos hα_pos] using hαδ
      have hbdd_α : BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
          ∫ y in Metric.ball x α, katoGreenProfile d (x - y) * |q y|) :=
        ⟨ε / 2, by rintro _ ⟨x, rfl⟩; exact (hδ_bd α hα_pos hα_lt x).2⟩
      have hsup_nn : 0 ≤ ⨆ x : EuclideanSpace ℝ (Fin d),
          ∫ y in Metric.ball x α, katoGreenProfile d (x - y) * |q y| :=
        le_trans (integral_nonneg fun y ↦ mul_nonneg (katoGreenProfile_nonneg d _) (abs_nonneg _))
          (le_ciSup hbdd_α 0)
      have hsup_le : (⨆ x : EuclideanSpace ℝ (Fin d),
          ∫ y in Metric.ball x α, katoGreenProfile d (x - y) * |q y|) ≤ ε / 2 :=
        ciSup_le fun x ↦ (hδ_bd α hα_pos hα_lt x).2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
      linarith
  · rintro ⟨hq_m, ⟨α₀, hα₀, ⟨M₀, hM₀⟩, hint₀⟩, htend⟩
    refine ⟨hq_m, fun ε hε ↦ ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := htend ε hε
    refine ⟨min α₀ δ₁, lt_min hα₀ hδ₁, fun α hα0 hα_lt x ↦ ?_⟩
    have hα_le_α₀ : α ≤ α₀ := (hα_lt.trans_le (min_le_left _ _)).le
    have hα_lt_δ₁ : dist α 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα0]
      exact hα_lt.trans_le (min_le_right _ _)
    have hint_α : ∀ z : EuclideanSpace ℝ (Fin d),
        IntegrableOn (fun y ↦ katoGreenProfile d (z - y) * |q y|) (Metric.ball z α) volume :=
      fun z ↦ (hint₀ z).mono_set (Metric.ball_subset_ball hα_le_α₀)
    have hbdd_α : BddAbove (Set.range fun z : EuclideanSpace ℝ (Fin d) ↦
        ∫ y in Metric.ball z α, katoGreenProfile d (z - y) * |q y|) := by
      refine ⟨M₀, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact (setIntegral_mono_set (hint₀ z)
        (ae_of_all _ fun y ↦ mul_nonneg (katoGreenProfile_nonneg d _) (abs_nonneg _))
        (Metric.ball_subset_ball hα_le_α₀).eventuallySubset).trans (hM₀ ⟨z, rfl⟩)
    refine ⟨hint_α x, ?_⟩
    have hle_sup := le_ciSup hbdd_α x
    have hsup_lt := hδ₁_bd hα0 hα_lt_δ₁
    rw [Real.dist_eq, sub_zero] at hsup_lt
    exact hle_sup.trans ((le_abs_self _).trans hsup_lt.le)

private lemma div_norm_rpow_sub_two_eq {d : ℕ} (hd : 3 ≤ d) (a : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    a / ‖x - y‖ ^ ((d : ℝ) - 2) = ‖x - y‖ ^ (2 - (d : ℝ)) * a := by
  have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rcases eq_or_ne x y with rfl | hxy
  · simp [Real.zero_rpow (by linarith : (d : ℝ) - 2 ≠ 0),
      Real.zero_rpow (by linarith : 2 - (d : ℝ) ≠ 0)]
  · rw [show 2 - (d : ℝ) = -((d : ℝ) - 2) by ring, Real.rpow_neg (norm_nonneg (x - y)),
      div_eq_mul_inv, mul_comm]

/-- Green-tight norm $\|w\|_D = \sup_{x \in D} \int_D |w(y)| / \|x - y\|^{d - 2}\,\mathrm{d}y$ of a
weight $w$ on $D \subseteq \mathbb{R}^d$. -/
noncomputable def greenTightNorm {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ⨆ x : D, ∫ y in D, |w y| / ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ ((d : ℝ) - 2)

/-- Definitional formula for `greenTightNorm`. -/
lemma greenTightNorm_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    greenTightNorm D w =
      ⨆ x : D, ∫ y in D, |w y| / ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ ((d : ℝ) - 2) := rfl

/-- `greenTightNorm` on the empty set is $0$. -/
@[simp]
lemma greenTightNorm_empty {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    greenTightNorm ∅ w = 0 := by
  rw [greenTightNorm_def, iSup, Set.range_eq_empty, Real.sSup_empty]

/-- Nonnegativity of `greenTightNorm D w` for every set $D$ and function $w$. -/
theorem greenTightNorm_nonneg {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ greenTightNorm D w := by
  by_cases hne : D.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    by_cases hbdd : BddAbove (Set.range fun x : D ↦
        ∫ y in D, |w y| / ‖(x : EuclideanSpace ℝ (Fin d)) - y‖ ^ ((d : ℝ) - 2))
    · refine le_trans ?_ (le_ciSup hbdd ⟨x₀, hx₀⟩)
      exact integral_nonneg fun y ↦
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [greenTightNorm_def, iSup, Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, greenTightNorm_empty]

/-- Upper bound lemma for `greenTightNorm`: if $0 \le M$ bounds every Newtonian integral over $D$,
then `greenTightNorm D w ≤ M`. -/
lemma greenTightNorm_le_of_forall_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ x ∈ D, (∫ y in D, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) ≤ M) :
    greenTightNorm D w ≤ M := by
  by_cases hne : D.Nonempty
  · have : Nonempty D := hne.to_subtype
    exact ciSup_le fun x ↦ hle x.val x.property
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, greenTightNorm_empty]
    exact hM

/-- Green-tightness of a Borel function $w \colon \mathbb{R}^d \to \mathbb{R}$ on
$D \subseteq \mathbb{R}^d$: $y \mapsto |w(y)| / \|x - y\|^{d - 2}$ is uniformly integrable and
uniformly bounded in $L^1(D)$ across $x \in D$, and its integrals over measurable subsets
$A \subseteq D$ are uniformly absolutely continuous with respect to Lebesgue measure. -/
def IsGreenTight {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable w ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ D,
      IntegrableOn (fun y ↦ |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) D volume ∧
        (∫ y in D, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) ≤ M) ∧
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → A ⊆ D →
        volume A < ENNReal.ofReal η → ∀ x ∈ D,
          (∫ y in A, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) < ε

/-- Definitional unfolding of `IsGreenTight`. -/
lemma isGreenTight_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGreenTight D w =
      (Measurable w ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ D,
          IntegrableOn (fun y ↦ |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) D volume ∧
            (∫ y in D, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) ≤ M) ∧
        ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
          ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → A ⊆ D →
            volume A < ENNReal.ofReal η → ∀ x ∈ D,
              (∫ y in A, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) < ε) := rfl

/-- Definitional characterization of `IsGreenTight`. -/
@[simp, grind =]
lemma isGreenTight_iff {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGreenTight D w ↔
      Measurable w ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ D,
          IntegrableOn (fun y ↦ |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) D volume ∧
            (∫ y in D, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) ≤ M) ∧
        ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
          ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → A ⊆ D →
            volume A < ENNReal.ofReal η → ∀ x ∈ D,
              (∫ y in A, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) < ε := Iff.rfl

/-- Every Borel measurable function is vacuously Green-tight on the empty set. -/
lemma isGreenTight_empty {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : Measurable w) :
    IsGreenTight ∅ w :=
  ⟨hw, ⟨0, le_rfl, fun _ hx ↦ hx.elim⟩, fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ hx ↦ hx.elim⟩⟩

/-- Pointwise domain integrability of $y \mapsto |w(y)| / \|x - y\|^{d - 2}$ for Green-tight $w$. -/
theorem IsGreenTight.integrableOn_div_rpow {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsGreenTight D w)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    IntegrableOn (fun y ↦ |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) D volume := by
  obtain ⟨_, _, hbd⟩ := hw.2.1
  exact (hbd x hx).1

/-- For Green-tight $w$ and $x \in D$, $\int_D |w(y)| / \|x - y\|^{d - 2}\,\mathrm{d}y \le
\|w\|_D$. -/
theorem integral_div_rpow_le_greenTightNorm {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsGreenTight D w)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    (∫ y in D, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) ≤ greenTightNorm D w := by
  obtain ⟨M, _, hM⟩ := hw.2.1
  have hbdd : BddAbove (Set.range fun z : D ↦
      ∫ y in D, |w y| / ‖(z : EuclideanSpace ℝ (Fin d)) - y‖ ^ ((d : ℝ) - 2)) :=
    ⟨M, by rintro _ ⟨z, rfl⟩; exact (hM z.val z.property).2⟩
  exact le_ciSup hbdd ⟨x, hx⟩

/-- Domination stability of `IsGreenTight` and `greenTightNorm`: on a measurable set $D$, if
$|v| \le C |w|$ on $D$ with $C \ge 0$ and $w$ is Green-tight on $D$, then $v$ is Green-tight on
$D$ with $\|v\|_D \le C \|w\|_D$. -/
theorem IsGreenTight.mono_abs {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) {v w : EuclideanSpace ℝ (Fin d) → ℝ} (hv_meas : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ y ∈ D, |v y| ≤ C * |w y|)
    (hw : IsGreenTight D w) :
    IsGreenTight D v ∧ greenTightNorm D v ≤ C * greenTightNorm D w := by
  have hm_div : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ), Measurable u →
      ∀ x, Measurable (fun y ↦ |u y| / ‖x - y‖ ^ ((d : ℝ) - 2)) := fun u hu x ↦
    (continuous_abs.measurable.comp hu).div ((measurable_const.sub measurable_id).norm.pow_const _)
  have hdom : ∀ x, ∀ y ∈ D,
      |v y| / ‖x - y‖ ^ ((d : ℝ) - 2) ≤ C * (|w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) := by
    intro x y hy
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hle y hy) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_v : ∀ x ∈ D, IntegrableOn (fun y ↦ |v y| / ‖x - y‖ ^ ((d : ℝ) - 2)) D volume := by
    intro x hx
    refine ((hw.integrableOn_div_rpow hx).const_mul C).mono'
      (hm_div v hv_meas x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD] with y hy
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact hdom x y hy
  have hbd_D : ∀ x ∈ D,
      (∫ y in D, |v y| / ‖x - y‖ ^ ((d : ℝ) - 2)) ≤ C * greenTightNorm D w := by
    intro x hx
    calc ∫ y in D, |v y| / ‖x - y‖ ^ ((d : ℝ) - 2)
        ≤ ∫ y in D, C * (|w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) :=
          setIntegral_mono_on (hint_v x hx) ((hw.integrableOn_div_rpow hx).const_mul C) hD
            (hdom x)
      _ = C * ∫ y in D, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2) := integral_const_mul C _
      _ ≤ C * greenTightNorm D w :=
          mul_le_mul_of_nonneg_left (integral_div_rpow_le_greenTightNorm hw hx) hC
  refine ⟨⟨hv_meas, ⟨C * greenTightNorm D w, mul_nonneg hC (greenTightNorm_nonneg D w),
    fun x hx ↦ ⟨hint_v x hx, hbd_D x hx⟩⟩, fun ε hε ↦ ?_⟩,
    greenTightNorm_le_of_forall_le (mul_nonneg hC (greenTightNorm_nonneg D w)) hbd_D⟩
  obtain ⟨η, hη, hη_ac⟩ := hw.2.2 (ε / (C + 1)) (div_pos hε (by linarith))
  refine ⟨η, hη, fun A hA_m hAD hvol x hx ↦ ?_⟩
  calc ∫ y in A, |v y| / ‖x - y‖ ^ ((d : ℝ) - 2)
      ≤ ∫ y in A, C * (|w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) :=
        setIntegral_mono_on ((hint_v x hx).mono_set hAD)
          (((hw.integrableOn_div_rpow hx).mono_set hAD).const_mul C) hA_m
          fun y hy ↦ hdom x y (hAD hy)
    _ = C * ∫ y in A, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2) := integral_const_mul C _
    _ ≤ (C + 1) * ∫ y in A, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2) := by
        refine mul_le_mul_of_nonneg_right (by linarith) ?_
        exact integral_nonneg fun y ↦
          div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    _ < (C + 1) * (ε / (C + 1)) :=
        mul_lt_mul_of_pos_left (hη_ac A hA_m hAD hvol x hx) (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Scalar-multiple closure of `IsGreenTight`. -/
theorem IsGreenTight.const_mul {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsGreenTight D w) (c : ℝ) :
    IsGreenTight D (fun y ↦ c * w y) := by
  obtain ⟨M, hM, hbd⟩ := hw.2.1
  have heq : ∀ x, (fun y ↦ |c * w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) =
      fun y ↦ |c| * (|w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) := by
    intro x; ext y; rw [abs_mul, mul_div_assoc]
  refine ⟨hw.1.const_mul c, ⟨|c| * M, mul_nonneg (abs_nonneg c) hM, fun x hx ↦ ?_⟩,
    fun ε hε ↦ ?_⟩
  · rw [heq x, integral_const_mul]
    exact ⟨(hbd x hx).1.const_mul |c|, mul_le_mul_of_nonneg_left (hbd x hx).2 (abs_nonneg c)⟩
  · obtain ⟨η, hη, hη_ac⟩ := hw.2.2 (ε / (|c| + 1)) (div_pos hε (by positivity))
    refine ⟨η, hη, fun A hA_m hAD hvol x hx ↦ ?_⟩
    rw [heq x, integral_const_mul]
    calc |c| * ∫ y in A, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)
        ≤ (|c| + 1) * ∫ y in A, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (integral_nonneg fun _ ↦
              div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      _ < (|c| + 1) * (ε / (|c| + 1)) :=
          mul_lt_mul_of_pos_left (hη_ac A hA_m hAD hvol x hx) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Additive closure of `IsGreenTight`, together with subadditivity of `greenTightNorm`. -/
theorem IsGreenTight.add {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw₁ : IsGreenTight D w₁) (hw₂ : IsGreenTight D w₂) :
    IsGreenTight D (fun y ↦ w₁ y + w₂ y) ∧
      greenTightNorm D (fun y ↦ w₁ y + w₂ y) ≤ greenTightNorm D w₁ + greenTightNorm D w₂ := by
  have hm_sum : ∀ x, Measurable
      (fun y ↦ |w₁ y + w₂ y| / ‖x - y‖ ^ ((d : ℝ) - 2)) := fun x ↦
    (continuous_abs.measurable.comp (hw₁.1.add hw₂.1)).div
      ((measurable_const.sub measurable_id).norm.pow_const _)
  have htri : ∀ x y, |w₁ y + w₂ y| / ‖x - y‖ ^ ((d : ℝ) - 2) ≤
      |w₁ y| / ‖x - y‖ ^ ((d : ℝ) - 2) + |w₂ y| / ‖x - y‖ ^ ((d : ℝ) - 2) := fun x y ↦ by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_sum : ∀ x ∈ D,
      IntegrableOn (fun y ↦ |w₁ y + w₂ y| / ‖x - y‖ ^ ((d : ℝ) - 2)) D volume := by
    intro x hx
    refine ((hw₁.integrableOn_div_rpow hx).add (hw₂.integrableOn_div_rpow hx)).mono'
      (hm_sum x).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact htri x y
  have hbd_D : ∀ x ∈ D,
      (∫ y in D, |w₁ y + w₂ y| / ‖x - y‖ ^ ((d : ℝ) - 2)) ≤
        greenTightNorm D w₁ + greenTightNorm D w₂ := by
    intro x hx
    calc ∫ y in D, |w₁ y + w₂ y| / ‖x - y‖ ^ ((d : ℝ) - 2)
        ≤ ∫ y in D, (|w₁ y| / ‖x - y‖ ^ ((d : ℝ) - 2) +
            |w₂ y| / ‖x - y‖ ^ ((d : ℝ) - 2)) :=
          integral_mono (hint_sum x hx)
            ((hw₁.integrableOn_div_rpow hx).add (hw₂.integrableOn_div_rpow hx)) (htri x)
      _ = (∫ y in D, |w₁ y| / ‖x - y‖ ^ ((d : ℝ) - 2)) +
            ∫ y in D, |w₂ y| / ‖x - y‖ ^ ((d : ℝ) - 2) :=
          integral_add (hw₁.integrableOn_div_rpow hx) (hw₂.integrableOn_div_rpow hx)
      _ ≤ greenTightNorm D w₁ + greenTightNorm D w₂ :=
          add_le_add (integral_div_rpow_le_greenTightNorm hw₁ hx)
            (integral_div_rpow_le_greenTightNorm hw₂ hx)
  have hM_nn : 0 ≤ greenTightNorm D w₁ + greenTightNorm D w₂ :=
    add_nonneg (greenTightNorm_nonneg D w₁) (greenTightNorm_nonneg D w₂)
  refine ⟨⟨hw₁.1.add hw₂.1, ⟨_, hM_nn, fun x hx ↦ ⟨hint_sum x hx, hbd_D x hx⟩⟩,
    fun ε hε ↦ ?_⟩, greenTightNorm_le_of_forall_le hM_nn hbd_D⟩
  obtain ⟨η₁, hη₁, hac₁⟩ := hw₁.2.2 (ε / 2) (half_pos hε)
  obtain ⟨η₂, hη₂, hac₂⟩ := hw₂.2.2 (ε / 2) (half_pos hε)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun A hA_m hAD hvol x hx ↦ ?_⟩
  have hv₁ : volume A < ENNReal.ofReal η₁ :=
    hvol.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hv₂ : volume A < ENNReal.ofReal η₂ :=
    hvol.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  calc ∫ y in A, |w₁ y + w₂ y| / ‖x - y‖ ^ ((d : ℝ) - 2)
      ≤ ∫ y in A, (|w₁ y| / ‖x - y‖ ^ ((d : ℝ) - 2) +
          |w₂ y| / ‖x - y‖ ^ ((d : ℝ) - 2)) :=
        integral_mono ((hint_sum x hx).mono_set hAD)
          (((hw₁.integrableOn_div_rpow hx).mono_set hAD).add
            ((hw₂.integrableOn_div_rpow hx).mono_set hAD)) (htri x)
    _ = (∫ y in A, |w₁ y| / ‖x - y‖ ^ ((d : ℝ) - 2)) +
          ∫ y in A, |w₂ y| / ‖x - y‖ ^ ((d : ℝ) - 2) :=
        integral_add ((hw₁.integrableOn_div_rpow hx).mono_set hAD)
          ((hw₂.integrableOn_div_rpow hx).mono_set hAD)
    _ < ε / 2 + ε / 2 := add_lt_add (hac₁ A hA_m hAD hv₁ x hx) (hac₂ A hA_m hAD hv₂ x hx)
    _ = ε := add_halves ε

/-- Exact radial Newtonian ball integral:
$\int_{B(x, R)} \|x - y\|^{2 - d}\,\mathrm{d}y = \frac{d \omega_d}{2} R^2$ for every $R \ge 0$ and
$x \in \mathbb{R}^d$. -/
theorem integral_norm_sub_rpow_two_sub_dim_ball {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in Metric.ball x R, ‖x - y‖ ^ (2 - (d : ℝ)) =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2 * R ^ 2 := by
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 - (d : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith
  rw [TauCeti.integral_norm_sub_rpow_ball (mu := volume) hs hR x,
    finrank_euclideanSpace_fin, add_sub_cancel, Real.rpow_two]
  ring

/-- Normalized Brownian Newtonian ball integral ($d \ge 3$):
$\int_{B(x, R)} N_d(x - y)\,\mathrm{d}y = R^2 / (d - 2)$ for every $R \ge 0$ and
$x \in \mathbb{R}^d$. -/
theorem integral_brownianNewtonianKernel_ball {d : ℕ} (hd : 3 ≤ d) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in Metric.ball x R, brownianNewtonianKernel d (x - y) =
      R ^ 2 / ((d : ℝ) - 2) := by
  have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hω_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    TauCeti.volume_real_unitBall_pos d
  simp_rw [brownianNewtonianKernel_def]
  rw [integral_const_mul, integral_norm_sub_rpow_two_sub_dim_ball hR x,
    brownianNewtonianConst_eq_two_div_unitBall hd]
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have hd2_ne : (d : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hd_ne, hd2_ne, hω_pos.ne']

/-- Every bounded Borel function on $\mathbb{R}^d$ ($d \ge 3$) belongs to the Kato class $K_d$. -/
theorem isKatoClass_of_bdd {d : ℕ} (hd : 3 ≤ d)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq_meas : Measurable q)
    {M : ℝ} (hq_bdd : ∀ y, |q y| ≤ M) :
    IsKatoClass q := by
  have hM_nn : 0 ≤ M := (abs_nonneg (q 0)).trans (hq_bdd 0)
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 - (d : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith
  let ωd := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hωd_pos : 0 < ωd := TauCeti.volume_real_unitBall_pos d
  refine ⟨hq_meas, fun ε hε ↦ ?_⟩
  let K : ℝ := (d : ℝ) * ωd / 2 * M + 1
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := Real.sqrt (ε / K)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hK_pos)
  refine ⟨δ, hδ_pos, fun α hα0 hα_lt x ↦ ?_⟩
  have hm : Measurable (fun y ↦ katoGreenProfile d (x - y) * |q y|) :=
    ((measurable_katoGreenProfile d).comp (measurable_const.sub measurable_id)).mul
      (continuous_abs.measurable.comp hq_meas)
  have hint_rpow : IntegrableOn (fun y ↦ ‖x - y‖ ^ (2 - (d : ℝ)) * M)
      (Metric.ball x α) volume :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs x).mul_const M
  have hint : IntegrableOn (fun y ↦ katoGreenProfile d (x - y) * |q y|)
      (Metric.ball x α) volume := by
    refine hint_rpow.mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [katoGreenProfile_of_three_le hd,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hq_bdd y) (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨hint, ?_⟩
  have hα_sq : α ^ 2 < ε / K := by
    have h1 := sq_lt_sq' (by linarith) hα_lt
    rwa [Real.sq_sqrt (div_nonneg hε.le hK_pos.le)] at h1
  calc ∫ y in Metric.ball x α, katoGreenProfile d (x - y) * |q y|
      ≤ ∫ y in Metric.ball x α, ‖x - y‖ ^ (2 - (d : ℝ)) * M := by
        refine setIntegral_mono_on hint hint_rpow Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
        rw [katoGreenProfile_of_three_le hd]
        exact mul_le_mul_of_nonneg_left (hq_bdd y) (Real.rpow_nonneg (norm_nonneg _) _)
    _ = ((d : ℝ) * ωd / 2 * α ^ 2) * M := by
        rw [integral_mul_const, integral_norm_sub_rpow_two_sub_dim_ball hα0.le x]
    _ = ((d : ℝ) * ωd / 2 * M) * α ^ 2 := by ring
    _ ≤ K * α ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (sq_nonneg α)
    _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left hα_sq.le hK_pos.le
    _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-- Every Borel function bounded on a bounded measurable set $D \subseteq \mathbb{R}^d$ ($d \ge 3$)
is Green-tight on $D$, with sharp diameter bound
$\|q\|_D \le \frac{d \omega_d}{2} (\mathrm{diam}\,D)^2 M$. -/
theorem isGreenTight_of_bddOn {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D) (hbdd : Bornology.IsBounded D)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq_meas : Measurable q)
    {M : ℝ} (hq_bdd : ∀ y ∈ D, |q y| ≤ M) :
    IsGreenTight D q ∧
      greenTightNorm D q ≤
        (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2 *
          Metric.diam D ^ 2 * M := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 - (d : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith
  by_cases hne : D.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hM_nn : 0 ≤ M := (abs_nonneg (q x₀)).trans (hq_bdd x₀ hx₀)
    let ωd := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    have hωd_pos : 0 < ωd := TauCeti.volume_real_unitBall_pos d
    let R := Metric.diam D
    have hR_nn : 0 ≤ R := Metric.diam_nonneg
    have hcb_int : ∀ x : EuclideanSpace ℝ (Fin d),
        IntegrableOn (fun y ↦ ‖x - y‖ ^ (2 - (d : ℝ)) * M) (Metric.closedBall x R) volume ∧
          (∫ y in Metric.closedBall x R, ‖x - y‖ ^ (2 - (d : ℝ)) * M) =
            (d : ℝ) * ωd / 2 * R ^ 2 * M := by
      intro x
      have hae_ball :=
        (volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_closedBall_ae_eq_ball x R
      refine ⟨?_, ?_⟩
      · rw [IntegrableOn, Measure.restrict_congr_set hae_ball]
        exact (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs x).mul_const M
      · rw [Measure.restrict_congr_set hae_ball, integral_mul_const,
          integral_norm_sub_rpow_two_sub_dim_ball hR_nn x]
    have hm_div : ∀ x, Measurable (fun y ↦ |q y| / ‖x - y‖ ^ ((d : ℝ) - 2)) := fun x ↦
      (continuous_abs.measurable.comp hq_meas).div
        ((measurable_const.sub measurable_id).norm.pow_const _)
    have hint_D : ∀ x ∈ D,
        IntegrableOn (fun y ↦ |q y| / ‖x - y‖ ^ ((d : ℝ) - 2)) D volume ∧
          (∫ y in D, |q y| / ‖x - y‖ ^ ((d : ℝ) - 2)) ≤
            (d : ℝ) * ωd / 2 * R ^ 2 * M := by
      intro x hx
      have hsub : D ⊆ Metric.closedBall x R := fun y hy ↦
        Metric.mem_closedBall.mpr (Metric.dist_le_diam_of_mem hbdd hy hx)
      have hint_dom : IntegrableOn (fun y ↦ ‖x - y‖ ^ (2 - (d : ℝ)) * M) D volume :=
        (hcb_int x).1.mono_set hsub
      have hint_x : IntegrableOn (fun y ↦ |q y| / ‖x - y‖ ^ ((d : ℝ) - 2)) D volume := by
        refine hint_dom.mono' (hm_div x).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hD] with y hy
        rw [div_norm_rpow_sub_two_eq hd,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hq_bdd y hy) (Real.rpow_nonneg (norm_nonneg _) _)
      refine ⟨hint_x, ?_⟩
      calc ∫ y in D, |q y| / ‖x - y‖ ^ ((d : ℝ) - 2)
          ≤ ∫ y in D, ‖x - y‖ ^ (2 - (d : ℝ)) * M := by
            refine setIntegral_mono_on hint_x hint_dom hD fun y hy ↦ ?_
            rw [div_norm_rpow_sub_two_eq hd]
            exact mul_le_mul_of_nonneg_left (hq_bdd y hy) (Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ ∫ y in Metric.closedBall x R, ‖x - y‖ ^ (2 - (d : ℝ)) * M :=
            setIntegral_mono_set (hcb_int x).1
              (ae_of_all _ fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hM_nn)
              hsub.eventuallySubset
        _ = (d : ℝ) * ωd / 2 * R ^ 2 * M := (hcb_int x).2
    have hM_top_nn : 0 ≤ (d : ℝ) * ωd / 2 * R ^ 2 * M := by positivity
    refine ⟨⟨hq_meas, ⟨_, hM_top_nn, hint_D⟩, fun ε hε ↦ ?_⟩,
      greenTightNorm_le_of_forall_le hM_top_nn fun x hx ↦ (hint_D x hx).2⟩
    let K₁ : ℝ := (d : ℝ) * ωd / 2 * M + 1
    have hK₁_pos : 0 < K₁ := by positivity
    let r : ℝ := Real.sqrt ((ε / 2) / K₁)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (half_pos hε) hK₁_pos)
    let K₂ : ℝ := r ^ (2 - (d : ℝ)) * M + 1
    have hK₂_pos : 0 < K₂ := by positivity
    let η : ℝ := (ε / 2) / K₂
    have hη_pos : 0 < η := div_pos (half_pos hε) hK₂_pos
    refine ⟨η, hη_pos, fun A hA_m hAD hvol x hx ↦ ?_⟩
    let A₁ := A ∩ Metric.ball x r
    let A₂ := A \ Metric.ball x r
    have hA₁_m : MeasurableSet A₁ := hA_m.inter Metric.isOpen_ball.measurableSet
    have hA₂_m : MeasurableSet A₂ := hA_m.diff Metric.isOpen_ball.measurableSet
    have hdisj : Disjoint A₁ A₂ := disjoint_sdiff_self_right.mono_left Set.inter_subset_right
    have hunion : A₁ ∪ A₂ = A := Set.inter_union_sdiff A (Metric.ball x r)
    have hint_A : IntegrableOn (fun y ↦ |q y| / ‖x - y‖ ^ ((d : ℝ) - 2)) A volume :=
      (hint_D x hx).1.mono_set hAD
    rw [← hunion, setIntegral_union hdisj hA₂_m (hint_A.mono_set Set.inter_subset_left)
      (hint_A.mono_set Set.sdiff_subset)]
    have hI₁ : (∫ y in A₁, |q y| / ‖x - y‖ ^ ((d : ℝ) - 2)) < ε / 2 := by
      have hint_r : IntegrableOn (fun y ↦ ‖x - y‖ ^ (2 - (d : ℝ)) * M)
          (Metric.ball x r) volume :=
        (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs x).mul_const M
      have hr_sq : r ^ 2 = (ε / 2) / K₁ := Real.sq_sqrt (div_nonneg (half_pos hε).le hK₁_pos.le)
      calc ∫ y in A₁, |q y| / ‖x - y‖ ^ ((d : ℝ) - 2)
          ≤ ∫ y in A₁, ‖x - y‖ ^ (2 - (d : ℝ)) * M := by
            refine setIntegral_mono_on (hint_A.mono_set Set.inter_subset_left)
              (hint_r.mono_set Set.inter_subset_right) hA₁_m fun y hy ↦ ?_
            rw [div_norm_rpow_sub_two_eq hd]
            exact mul_le_mul_of_nonneg_left (hq_bdd y (hAD hy.1))
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ ∫ y in Metric.ball x r, ‖x - y‖ ^ (2 - (d : ℝ)) * M :=
            setIntegral_mono_set hint_r
              (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hM_nn)
              Set.inter_subset_right.eventuallySubset
        _ = ((d : ℝ) * ωd / 2 * M) * r ^ 2 := by
            rw [integral_mul_const, integral_norm_sub_rpow_two_sub_dim_ball hr_pos.le x]; ring
        _ < K₁ * r ^ 2 := mul_lt_mul_of_pos_right (by dsimp [K₁]; linarith) (sq_pos_of_pos hr_pos)
        _ = ε / 2 := by rw [hr_sq, mul_div_cancel₀ _ hK₁_pos.ne']
    have hI₂ : (∫ y in A₂, |q y| / ‖x - y‖ ^ ((d : ℝ) - 2)) < ε / 2 := by
      have hA_fin : volume A < ⊤ := hvol.trans ENNReal.ofReal_lt_top
      have hA₂_fin : volume A₂ < ⊤ := (measure_mono Set.sdiff_subset).trans_lt hA_fin
      have hvol_real : volume.real A₂ < η := by
        have h1 : volume A₂ < ENNReal.ofReal η := (measure_mono Set.sdiff_subset).trans_lt hvol
        rw [Measure.real_def, ← ENNReal.ofReal_lt_ofReal_iff hη_pos,
          ENNReal.ofReal_toReal hA₂_fin.ne]
        exact h1
      have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
      calc ∫ y in A₂, |q y| / ‖x - y‖ ^ ((d : ℝ) - 2)
          ≤ ∫ _ in A₂, r ^ (2 - (d : ℝ)) * M := by
            refine setIntegral_mono_on (hint_A.mono_set Set.sdiff_subset)
              (integrableOn_const (hs := hA₂_fin.ne)) hA₂_m fun y hy ↦ ?_
            rw [div_norm_rpow_sub_two_eq hd]
            have hge_r : r ≤ ‖x - y‖ := by
              have hnot : y ∉ Metric.ball x r := hy.2
              rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hnot
              exact hnot
            exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hr_pos hge_r (by linarith))
              (hq_bdd y (hAD hy.1)) (abs_nonneg _) (by positivity)
        _ = volume.real A₂ * (r ^ (2 - (d : ℝ)) * M) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ volume.real A₂ * K₂ :=
            mul_le_mul_of_nonneg_left (by dsimp [K₂]; linarith) measureReal_nonneg
        _ < η * K₂ := mul_lt_mul_of_pos_right hvol_real hK₂_pos
        _ = ε / 2 := div_mul_cancel₀ _ hK₂_pos.ne'
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨isGreenTight_empty hq_meas, by simp [Metric.diam_empty]⟩

/-- Every Green-tight function on a bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 3$)
belongs to $L^1(D)$. -/
theorem IsGreenTight.integrableOn {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsGreenTight D w) :
    IntegrableOn w D volume := by
  by_cases hne : D.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨R₀, hR₀⟩ := hbdd.subset_ball z₀
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hD_sub : D ⊆ Metric.ball z₀ R := hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
    have hnull : volume.restrict D ({z₀} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
      rw [Measure.restrict_apply (MeasurableSet.singleton z₀)]
      exact measure_mono_null Set.inter_subset_left
        (volume_singleton_euclideanSpace_eq_zero (by omega) z₀)
    refine ((hw.integrableOn_div_rpow hz₀).const_mul (R ^ ((d : ℝ) - 2))).mono'
      hw.1.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD.measurableSet, compl_mem_ae_iff.mpr hnull] with y hy hy_ne
    have hdist_pos : 0 < ‖z₀ - y‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hy_ne (heq ▸ rfl))
    have hdist_le : ‖z₀ - y‖ ≤ R := by
      have hm := hD_sub hy
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hm
      exact hm.le
    have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hrpow_le : ‖z₀ - y‖ ^ ((d : ℝ) - 2) ≤ R ^ ((d : ℝ) - 2) :=
      Real.rpow_le_rpow hdist_pos.le hdist_le (by linarith)
    have hrpow_pos : 0 < ‖z₀ - y‖ ^ ((d : ℝ) - 2) :=
      Real.rpow_pos_of_pos hdist_pos _
    rw [Real.norm_eq_abs, ← mul_div_assoc, le_div_iff₀ hrpow_pos, mul_comm |w y|]
    exact mul_le_mul_of_nonneg_right hrpow_le (abs_nonneg _)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact integrableOn_empty

private lemma exists_setIntegral_lt_of_integrableOn {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ y ∈ D, 0 ≤ g y)
    (hg_int : IntegrableOn g D volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → A ⊆ D →
      volume A < ENNReal.ofReal η → (∫ y in A, g y) < ε := by
  have htend : Tendsto (fun N : ℕ ↦ ∫ y in D, (g y - min (g y) (N : ℝ))) atTop (𝓝 0) := by
    have hlim_pt : ∀ y ∈ D, Tendsto (fun N : ℕ ↦ g y - min (g y) (N : ℝ)) atTop (𝓝 0) := by
      intro y _
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (g y)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hge : g y ≤ (N : ℝ) := hN₀.trans (by exact_mod_cast hN)
      simp [min_eq_left hge]
    have htend0 :
        Tendsto (fun N : ℕ ↦ ∫ y in D, (g y - min (g y) (N : ℝ))) atTop (𝓝 (∫ _y in D, (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence g
        (fun N ↦ (hg_int.aestronglyMeasurable.sub
          (hg_int.aestronglyMeasurable.inf aestronglyMeasurable_const)))
        hg_int
        (fun N ↦ by
          filter_upwards [ae_restrict_mem hD] with y hy
          have hmin_nn : 0 ≤ min (g y) (N : ℝ) := le_min (hg_nn y hy) (Nat.cast_nonneg N)
          have hsub_nn : 0 ≤ g y - min (g y) (N : ℝ) := sub_nonneg.mpr (min_le_left _ _)
          rw [Real.norm_of_nonneg hsub_nn]
          linarith)
        ((ae_restrict_iff' hD).mpr (ae_of_all _ hlim_pt))
    simpa only [integral_zero] using htend0
  obtain ⟨N, hN_lt⟩ :=
    (tendsto_atTop_nhds.mp htend) (Iio (ε / 2)) (half_pos hε) isOpen_Iio
  let M : ℝ := (N : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  let η : ℝ := (ε / 2) / M
  have hη_pos : 0 < η := div_pos (half_pos hε) hM_pos
  refine ⟨η, hη_pos, fun A hA_m hAD hvol ↦ ?_⟩
  have hA_fin : volume A < ⊤ := hvol.trans ENNReal.ofReal_lt_top
  have hvol_real : volume.real A < η := by
    rw [Measure.real_def, ← ENNReal.ofReal_lt_ofReal_iff hη_pos,
      ENNReal.ofReal_toReal hA_fin.ne]
    exact hvol
  have hrem_int : IntegrableOn (fun y ↦ g y - min (g y) (N : ℝ)) D volume := by
    refine hg_int.mono'
      (hg_int.aestronglyMeasurable.sub
        (hg_int.aestronglyMeasurable.inf aestronglyMeasurable_const)) ?_
    filter_upwards [ae_restrict_mem hD] with y hy
    have hmin_nn : 0 ≤ min (g y) (N : ℝ) := le_min (hg_nn y hy) (Nat.cast_nonneg N)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    linarith
  calc ∫ y in A, g y
      ≤ ∫ y in A, ((g y - min (g y) (N : ℝ)) + M) := by
        refine setIntegral_mono_on (hg_int.mono_set hAD)
          ((hrem_int.mono_set hAD).add (integrableOn_const (hs := hA_fin.ne))) hA_m fun y _ ↦ ?_
        have hle_N : min (g y) (N : ℝ) ≤ (N : ℝ) := min_le_right _ _
        dsimp only [M]
        linarith
    _ = (∫ y in A, (g y - min (g y) (N : ℝ))) + ∫ _ in A, M :=
        integral_add (hrem_int.mono_set hAD) (integrableOn_const (hs := hA_fin.ne))
    _ ≤ (∫ y in D, (g y - min (g y) (N : ℝ))) + volume.real A * M := by
        rw [setIntegral_const, smul_eq_mul]
        refine add_le_add_left ?_ _
        refine setIntegral_mono_set hrem_int ?_ hAD.eventuallySubset
        filter_upwards [ae_restrict_mem hD] with y _
        exact sub_nonneg.mpr (min_le_left _ _)
    _ < ε / 2 + η * M := add_lt_add (hN_lt N le_rfl) (mul_lt_mul_of_pos_right hvol_real hM_pos)
    _ = ε := by dsimp [η]; rw [div_mul_cancel₀ _ hM_pos.ne', add_halves]

/-- Equivalence of Green-tightness and localized Kato-class membership: for $d \ge 3$, a bounded
open set $D \subseteq \mathbb{R}^d$, and a Borel measurable function $w \colon \mathbb{R}^d \to
\mathbb{R}$, $w$ is Green-tight on $D$ if and only if $\mathbf{1}_D w \in K_d$. -/
theorem isGreenTight_iff_isKatoClass_indicator {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_meas : Measurable w) :
    IsGreenTight D w ↔ IsKatoClass (D.indicator w) := by
  have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro hw
    by_cases hne : D.Nonempty
    · refine ⟨hw_meas.indicator hD.measurableSet, fun ε hε ↦ ?_⟩
      let c2 : ℝ := (2 : ℝ) ^ ((d : ℝ) - 2)
      have hc2_pos : 0 < c2 := by positivity
      obtain ⟨η, hη_pos, hη_ac⟩ := hw.2.2 (ε / c2) (div_pos hε hc2_pos)
      let ωd := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      have hωd_pos : 0 < ωd := TauCeti.volume_real_unitBall_pos d
      let δ : ℝ := (1 / 4 : ℝ) * (η / (ωd + 1)) ^ (1 / (d : ℝ))
      have hδ_pos : 0 < δ := by positivity
      refine ⟨δ, hδ_pos, fun α hα0 hα_lt x ↦ ?_⟩
      have hcl_comp : IsCompact (closure D) := hbdd.isCompact_closure
      have hcl_ne : (closure D).Nonempty := hne.mono subset_closure
      obtain ⟨x_star, hx_star_cl, hx_min⟩ :=
        hcl_comp.exists_isMinOn hcl_ne (continuous_const.dist continuous_id).continuousOn
      obtain ⟨z, hz_mem, hz_lim⟩ := mem_closure_iff_seq_limit.mp hx_star_cl
      let A_x : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x_star (2 * α) ∩ D
      have hAx_m : MeasurableSet A_x :=
        Metric.isOpen_ball.measurableSet.inter hD.measurableSet
      have hAx_vol : volume A_x < ENNReal.ofReal η := by
        have hball_vol : volume (Metric.ball x_star (2 * α)) =
            ENNReal.ofReal ((2 * α) ^ d * ωd) := by
          rw [Measure.addHaar_ball _ _ (by positivity : 0 ≤ 2 * α),
            finrank_euclideanSpace_fin]
          dsimp only [ωd]
          rw [Measure.real_def, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal measure_ball_lt_top.ne]
        have hpow_lt : (2 * α) ^ d * ωd < η := by
          have h2α : 2 * α < (1 / 2 : ℝ) * (η / (ωd + 1)) ^ (1 / (d : ℝ)) := by
            dsimp only [δ] at hα_lt; linarith
          have hpow1 : (2 * α) ^ d ≤
              ((1 / 2 : ℝ) * (η / (ωd + 1)) ^ (1 / (d : ℝ))) ^ d :=
            pow_le_pow_left₀ (by positivity) h2α.le d
          have hpow2 : ((1 / 2 : ℝ) * (η / (ωd + 1)) ^ (1 / (d : ℝ))) ^ d =
              (1 / 2 : ℝ) ^ d * (η / (ωd + 1)) := by
            rw [mul_pow, ← Real.rpow_natCast (_ ^ _) d, ← Real.rpow_mul (by positivity),
              one_div_mul_cancel (by linarith : (d : ℝ) ≠ 0), Real.rpow_one]
          have hhalf_le : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          calc (2 * α) ^ d * ωd
              ≤ ((1 / 2 : ℝ) ^ d * (η / (ωd + 1))) * ωd :=
                mul_le_mul_of_nonneg_right (hpow1.trans_eq hpow2) hωd_pos.le
            _ ≤ (1 * (η / (ωd + 1))) * ωd := by gcongr
            _ < (η / (ωd + 1)) * (ωd + 1) := by
                rw [one_mul]
                exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
            _ = η := div_mul_cancel₀ η (by positivity)
        exact (measure_mono Set.inter_subset_left).trans_lt
          (hball_vol ▸ (ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr hpow_lt)
      have hfatou : ∫⁻ y in A_x,
          ENNReal.ofReal (|w y| / ‖x_star - y‖ ^ ((d : ℝ) - 2)) ≤
            ENNReal.ofReal (ε / c2) := by
        let Fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
          fun n y ↦ ENNReal.ofReal (|w y| / ‖z n - y‖ ^ ((d : ℝ) - 2))
        have hFn_m : ∀ n, Measurable (Fn n) := fun n ↦
          ENNReal.measurable_ofReal.comp
            ((continuous_abs.measurable.comp hw_meas).div
              ((measurable_const.sub measurable_id).norm.pow_const _))
        have hnull_star : volume.restrict A_x ({x_star} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
          rw [Measure.restrict_apply (MeasurableSet.singleton x_star)]
          exact measure_mono_null Set.inter_subset_left
            (volume_singleton_euclideanSpace_eq_zero (by omega) x_star)
        have hae_lim : (fun y ↦ ENNReal.ofReal (|w y| / ‖x_star - y‖ ^ ((d : ℝ) - 2))) =ᵐ[
            volume.restrict A_x] fun y ↦ liminf (fun n ↦ Fn n y) atTop := by
          filter_upwards [compl_mem_ae_iff.mpr hnull_star] with y hy_ne
          have hne_yx : x_star - y ≠ 0 := sub_ne_zero.mpr fun heq ↦ hy_ne (heq ▸ rfl)
          have hpos_rpow : 0 < ‖x_star - y‖ ^ ((d : ℝ) - 2) :=
            Real.rpow_pos_of_pos (norm_pos_iff.mpr hne_yx) _
          have htend_rpow : Tendsto (fun n ↦ ‖z n - y‖ ^ ((d : ℝ) - 2)) atTop
              (𝓝 (‖x_star - y‖ ^ ((d : ℝ) - 2))) :=
            ((hz_lim.sub tendsto_const_nhds).norm).rpow_const
              (Or.inr (by linarith : 0 ≤ (d : ℝ) - 2))
          have htend_Fn : Tendsto (fun n ↦ Fn n y) atTop
              (𝓝 (ENNReal.ofReal (|w y| / ‖x_star - y‖ ^ ((d : ℝ) - 2)))) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_const_nhds.div htend_rpow hpos_rpow.ne')
          exact htend_Fn.liminf_eq.symm
        have hFn_bd : ∀ n, ∫⁻ y in A_x, Fn n y ≤ ENNReal.ofReal (ε / c2) := by
          intro n
          have hint_n := (hw.integrableOn_div_rpow (hz_mem n)).mono_set
            (Set.inter_subset_right (s := Metric.ball x_star (2 * α)))
          rw [← ofReal_integral_eq_lintegral_ofReal hint_n
            (ae_of_all _ fun _ ↦
              div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
          exact ENNReal.ofReal_le_ofReal
            (hη_ac A_x hAx_m Set.inter_subset_right hAx_vol (z n) (hz_mem n)).le
        calc ∫⁻ y in A_x, ENNReal.ofReal (|w y| / ‖x_star - y‖ ^ ((d : ℝ) - 2))
            = ∫⁻ y in A_x, liminf (fun n ↦ Fn n y) atTop := lintegral_congr_ae hae_lim
          _ ≤ liminf (fun n ↦ ∫⁻ y in A_x, Fn n y) atTop :=
              lintegral_liminf_le hFn_m
          _ ≤ ENNReal.ofReal (ε / c2) :=
              liminf_le_of_frequently_le' (Filter.Frequently.of_forall hFn_bd)
      have hsub_Ax : Metric.ball x α ∩ D ⊆ A_x := by
        intro y ⟨hy_ball, hyD⟩
        refine ⟨?_, hyD⟩
        have hmin_le : dist x x_star ≤ dist x y := hx_min (subset_closure hyD)
        rw [Metric.mem_ball] at hy_ball ⊢
        calc dist y x_star ≤ dist y x + dist x x_star := dist_triangle y x x_star
          _ ≤ dist y x + dist y x := by rw [dist_comm x y] at hmin_le; linarith
          _ < α + α := add_lt_add hy_ball hy_ball
          _ = 2 * α := by ring
      have hball_lint : ∫⁻ y in Metric.ball x α,
          ENNReal.ofReal (katoGreenProfile d (x - y) * |(D.indicator w) y|) ≤
            ENNReal.ofReal ε := by
        have hnull_star : volume.restrict (Metric.ball x α)
            ({x_star} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
          rw [Measure.restrict_apply (MeasurableSet.singleton x_star)]
          exact measure_mono_null Set.inter_subset_left
            (volume_singleton_euclideanSpace_eq_zero (by omega) x_star)
        have hae_pw : ∀ᵐ y ∂(volume.restrict (Metric.ball x α)),
            ENNReal.ofReal (katoGreenProfile d (x - y) * |(D.indicator w) y|) ≤
              A_x.indicator (fun y ↦ ENNReal.ofReal c2 *
                ENNReal.ofReal (|w y| / ‖x_star - y‖ ^ ((d : ℝ) - 2))) y := by
          filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
            compl_mem_ae_iff.mpr hnull_star] with y hy_ball hy_ne
          by_cases hyD : y ∈ D
          · have hyAx : y ∈ A_x := hsub_Ax ⟨hy_ball, hyD⟩
            rw [Set.indicator_of_mem hyAx, Set.indicator_of_mem hyD,
              ← ENNReal.ofReal_mul hc2_pos.le, katoGreenProfile_of_three_le hd,
              ← div_norm_rpow_sub_two_eq hd]
            refine ENNReal.ofReal_le_ofReal ?_
            have hne_yx : y ≠ x := by
              intro rfl
              have h0 : dist y x_star ≤ dist y y := hx_min (subset_closure hyD)
              rw [dist_self] at h0
              exact hy_ne (dist_le_zero.mp h0)
            have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_yx.symm)
            have hxstar_pos : 0 < ‖x_star - y‖ :=
              norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hy_ne (heq ▸ rfl))
            have htri_2 : ‖x_star - y‖ ≤ 2 * ‖x - y‖ := by
              have hmin_le : dist x x_star ≤ dist x y := hx_min (subset_closure hyD)
              have h1 := dist_triangle x_star x y
              rw [dist_comm x_star x] at h1
              simp only [dist_eq_norm] at h1 hmin_le
              calc ‖x_star - y‖ = dist x_star y := (dist_eq_norm x_star y).symm
                _ ≤ ‖x - x_star‖ + ‖x - y‖ := h1
                _ ≤ 2 * ‖x - y‖ := by linarith
            have hrpow_2 : ‖x_star - y‖ ^ ((d : ℝ) - 2) ≤
                c2 * ‖x - y‖ ^ ((d : ℝ) - 2) := by
              calc ‖x_star - y‖ ^ ((d : ℝ) - 2)
                  ≤ (2 * ‖x - y‖) ^ ((d : ℝ) - 2) :=
                    Real.rpow_le_rpow hxstar_pos.le htri_2 (by linarith)
                _ = c2 * ‖x - y‖ ^ ((d : ℝ) - 2) :=
                    Real.mul_rpow two_pos.le hxy_pos.le
            rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hxy_pos _)
              (Real.rpow_pos_of_pos hxstar_pos _)]
            calc |w y| * ‖x_star - y‖ ^ ((d : ℝ) - 2)
                ≤ |w y| * (c2 * ‖x - y‖ ^ ((d : ℝ) - 2)) :=
                  mul_le_mul_of_nonneg_left hrpow_2 (abs_nonneg _)
              _ = c2 * |w y| * ‖x - y‖ ^ ((d : ℝ) - 2) := by ring
          · simp [hyD]
        calc ∫⁻ y in Metric.ball x α,
              ENNReal.ofReal (katoGreenProfile d (x - y) * |(D.indicator w) y|)
            ≤ ∫⁻ y in Metric.ball x α,
                A_x.indicator (fun y ↦ ENNReal.ofReal c2 *
                  ENNReal.ofReal (|w y| / ‖x_star - y‖ ^ ((d : ℝ) - 2))) y :=
              lintegral_mono_ae hae_pw
          _ ≤ ∫⁻ y, A_x.indicator (fun y ↦ ENNReal.ofReal c2 *
                ENNReal.ofReal (|w y| / ‖x_star - y‖ ^ ((d : ℝ) - 2))) y :=
              setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal c2 *
                ∫⁻ y in A_x, ENNReal.ofReal (|w y| / ‖x_star - y‖ ^ ((d : ℝ) - 2)) := by
              rw [lintegral_indicator hAx_m, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal c2 * ENNReal.ofReal (ε / c2) :=
              mul_le_mul_right hfatou _
          _ = ENNReal.ofReal ε := by
              rw [← ENNReal.ofReal_mul hc2_pos.le, mul_div_cancel₀ ε hc2_pos.ne']
      have hm_kato : Measurable (fun y ↦ katoGreenProfile d (x - y) * |(D.indicator w) y|) :=
        ((measurable_katoGreenProfile d).comp (measurable_const.sub measurable_id)).mul
          (continuous_abs.measurable.comp (hw_meas.indicator hD.measurableSet))
      have hint_ball : IntegrableOn
          (fun y ↦ katoGreenProfile d (x - y) * |(D.indicator w) y|)
          (Metric.ball x α) volume := by
        refine ⟨hm_kato.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have heq_n : (∫⁻ y in Metric.ball x α,
              ‖katoGreenProfile d (x - y) * |(D.indicator w) y|‖ₑ) =
            ∫⁻ y in Metric.ball x α,
              ENNReal.ofReal (katoGreenProfile d (x - y) * |(D.indicator w) y|) :=
          lintegral_congr fun y ↦ Real.eNorm_eq_ofReal
            (mul_nonneg (katoGreenProfile_nonneg d _) (abs_nonneg _))
        rw [heq_n]
        exact hball_lint.trans_lt ENNReal.ofReal_lt_top
      refine ⟨hint_ball, ?_⟩
      have hofReal := ofReal_integral_eq_lintegral_ofReal hint_ball
        (ae_of_all _ fun y ↦ mul_nonneg (katoGreenProfile_nonneg d _) (abs_nonneg _))
      exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp (hofReal.trans_le hball_lint)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.indicator_empty]
      exact isKatoClass_of_bdd hd measurable_zero (M := 0) (by simp)
  · intro hkato
    obtain ⟨δ₀, hδ₀, hbd₀⟩ := hkato.2 1 zero_lt_one
    set α₀ : ℝ := δ₀ / 2
    have hα₀_pos : 0 < α₀ := half_pos hδ₀
    have hα₀_lt : α₀ < δ₀ := half_lt_self hδ₀
    have hloc_L1 : ∀ z : EuclideanSpace ℝ (Fin d),
        IntegrableOn w (D ∩ Metric.ball z α₀) volume := by
      intro z
      have hint_z := ((hbd₀ α₀ hα₀_pos hα₀_lt z).1).mono_set
        (Set.inter_subset_right (s := D))
      have hnull_z : volume.restrict (D ∩ Metric.ball z α₀)
          ({z} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
        rw [Measure.restrict_apply (MeasurableSet.singleton z)]
        exact measure_mono_null Set.inter_subset_left
          (volume_singleton_euclideanSpace_eq_zero (by omega) z)
      refine (hint_z.const_mul (α₀ ^ ((d : ℝ) - 2))).mono' hw_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (hD.measurableSet.inter Metric.isOpen_ball.measurableSet),
        compl_mem_ae_iff.mpr hnull_z] with y ⟨hyD, hy_ball⟩ hy_ne
      rw [Real.norm_eq_abs, Set.indicator_of_mem hyD, katoGreenProfile_of_three_le hd]
      have hpos : 0 < ‖z - y‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hy_ne (heq ▸ rfl))
      have hle_α₀ : ‖z - y‖ ≤ α₀ := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy_ball
        exact hy_ball.le
      have hrpow_ge : α₀ ^ (2 - (d : ℝ)) ≤ ‖z - y‖ ^ (2 - (d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos hle_α₀ (by linarith)
      have hprod_one : α₀ ^ ((d : ℝ) - 2) * α₀ ^ (2 - (d : ℝ)) = 1 := by
        rw [← Real.rpow_add hα₀_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero]
      calc |w y| = (α₀ ^ ((d : ℝ) - 2) * α₀ ^ (2 - (d : ℝ))) * |w y| := by
            rw [hprod_one, one_mul]
        _ ≤ (α₀ ^ ((d : ℝ) - 2) * ‖z - y‖ ^ (2 - (d : ℝ))) * |w y| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrpow_ge (by positivity)) (abs_nonneg _)
        _ = α₀ ^ ((d : ℝ) - 2) * (‖z - y‖ ^ (2 - (d : ℝ)) * |w y|) := by ring
    have hw_L1 : IntegrableOn w D volume := by
      obtain ⟨s, hs_cov⟩ := hbdd.isCompact_closure.elim_finite_subcover
        (fun z ↦ Metric.ball z α₀) (fun _ ↦ Metric.isOpen_ball)
        (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self hα₀_pos⟩)
      have hD_eq : D = ⋃ z ∈ s, (D ∩ Metric.ball z α₀) := by
        refine Set.Subset.antisymm (fun y hy ↦ ?_)
          (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)
        obtain ⟨z, hzs, hyz⟩ := Set.mem_iUnion₂.mp (hs_cov (subset_closure hy))
        exact Set.mem_iUnion₂.mpr ⟨z, hzs, hy, hyz⟩
      rw [hD_eq, integrableOn_finset_iUnion]
      intro z _
      exact hloc_L1 z
    have habs_L1 : IntegrableOn (fun y ↦ |w y|) D volume := hw_L1.norm
    have hm_div : ∀ x, Measurable (fun y ↦ |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) := fun x ↦
      (continuous_abs.measurable.comp hw_meas).div
        ((measurable_const.sub measurable_id).norm.pow_const _)
    let M : ℝ := 1 + α₀ ^ (2 - (d : ℝ)) * ∫ y in D, |w y|
    have hM_nn : 0 ≤ M := add_nonneg zero_le_one
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _))
    have hD_split : ∀ x ∈ D,
        IntegrableOn (fun y ↦ |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) D volume ∧
          (∫ y in D, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) ≤ M := by
      intro x _
      let D₁ := D ∩ Metric.ball x α₀
      let D₂ := D \ Metric.ball x α₀
      have hD₁_m : MeasurableSet D₁ := hD.measurableSet.inter Metric.isOpen_ball.measurableSet
      have hD₂_m : MeasurableSet D₂ := hD.measurableSet.diff Metric.isOpen_ball.measurableSet
      have hdisj : Disjoint D₁ D₂ := disjoint_sdiff_self_right.mono_left Set.inter_subset_right
      have hunion : D₁ ∪ D₂ = D := Set.inter_union_sdiff D (Metric.ball x α₀)
      have hint_D₁ : IntegrableOn (fun y ↦ |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) D₁ volume := by
        refine ((hbd₀ α₀ hα₀_pos hα₀_lt x).1.mono_set Set.inter_subset_right).congr_fun
          (fun y hy ↦ ?_) hD₁_m
        dsimp only
        rw [Set.indicator_of_mem hy.1, katoGreenProfile_of_three_le hd,
          ← div_norm_rpow_sub_two_eq hd]
      have hint_D₂ : IntegrableOn (fun y ↦ |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) D₂ volume := by
        refine ((habs_L1.mono_set Set.sdiff_subset).const_mul (α₀ ^ (2 - (d : ℝ)))).mono'
          (hm_div x).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hD₂_m] with y hy
        rw [div_norm_rpow_sub_two_eq hd,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))]
        have hge : α₀ ≤ ‖x - y‖ := by
          have hnot : y ∉ Metric.ball x α₀ := hy.2
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hnot
          exact hnot
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hα₀_pos hge (by linarith)) (abs_nonneg _)
      have hint_all : IntegrableOn (fun y ↦ |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) D volume := by
        rw [← hunion]; exact hint_D₁.union hint_D₂
      refine ⟨hint_all, ?_⟩
      rw [← hunion, setIntegral_union hdisj hD₂_m hint_D₁ hint_D₂]
      have hle₁ : (∫ y in D₁, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) ≤ 1 := by
        have heq₁ : ∫ y in D₁, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2) =
            ∫ y in D₁, katoGreenProfile d (x - y) * |(D.indicator w) y| := by
          refine setIntegral_congr_fun hD₁_m fun y hy ↦ ?_
          rw [Set.indicator_of_mem hy.1, katoGreenProfile_of_three_le hd,
            div_norm_rpow_sub_two_eq hd]
        rw [heq₁]
        exact (setIntegral_mono_set (hbd₀ α₀ hα₀_pos hα₀_lt x).1
          (ae_of_all _ fun _ ↦ mul_nonneg (katoGreenProfile_nonneg d _) (abs_nonneg _))
          Set.inter_subset_right.eventuallySubset).trans (hbd₀ α₀ hα₀_pos hα₀_lt x).2
      have hle₂ : (∫ y in D₂, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) ≤
          α₀ ^ (2 - (d : ℝ)) * ∫ y in D, |w y| := by
        calc ∫ y in D₂, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)
            ≤ ∫ y in D₂, α₀ ^ (2 - (d : ℝ)) * |w y| := by
              refine setIntegral_mono_on hint_D₂
                ((habs_L1.mono_set Set.sdiff_subset).const_mul _) hD₂_m fun y hy ↦ ?_
              rw [div_norm_rpow_sub_two_eq hd]
              have hge : α₀ ≤ ‖x - y‖ := by
                have hnot : y ∉ Metric.ball x α₀ := hy.2
                rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hnot
                exact hnot
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos hα₀_pos hge (by linarith)) (abs_nonneg _)
          _ = α₀ ^ (2 - (d : ℝ)) * ∫ y in D₂, |w y| := integral_const_mul _ _
          _ ≤ α₀ ^ (2 - (d : ℝ)) * ∫ y in D, |w y| :=
              mul_le_mul_of_nonneg_left
                (setIntegral_mono_set habs_L1 (ae_of_all _ fun _ ↦ abs_nonneg _)
                  Set.sdiff_subset.eventuallySubset) (by positivity)
      exact add_le_add hle₁ hle₂
    refine ⟨hw_meas, ⟨M, hM_nn, hD_split⟩, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_bd⟩ := hkato.2 (ε / 3) (by positivity)
    set α : ℝ := δ / 2
    have hα_pos : 0 < α := half_pos hδ
    have hα_lt : α < δ := half_lt_self hδ
    obtain ⟨η, hη_pos, hη_ac⟩ := exists_setIntegral_lt_of_integrableOn hD.measurableSet
      (fun _ _ ↦ abs_nonneg _) habs_L1
      (div_pos (half_pos hε) (Real.rpow_pos_of_pos hα_pos (2 - (d : ℝ))))
    refine ⟨η, hη_pos, fun A hA_m hAD hvol x hx ↦ ?_⟩
    let A₁ := A ∩ Metric.ball x α
    let A₂ := A \ Metric.ball x α
    have hA₁_m : MeasurableSet A₁ := hA_m.inter Metric.isOpen_ball.measurableSet
    have hA₂_m : MeasurableSet A₂ := hA_m.diff Metric.isOpen_ball.measurableSet
    have hdisj : Disjoint A₁ A₂ := disjoint_sdiff_self_right.mono_left Set.inter_subset_right
    have hunion : A₁ ∪ A₂ = A := Set.inter_union_sdiff A (Metric.ball x α)
    have hint_A : IntegrableOn (fun y ↦ |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) A volume :=
      (hD_split x hx).1.mono_set hAD
    rw [← hunion, setIntegral_union hdisj hA₂_m (hint_A.mono_set Set.inter_subset_left)
      (hint_A.mono_set Set.sdiff_subset)]
    have hI₁ : (∫ y in A₁, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) < ε / 2 := by
      have heq₁ : ∫ y in A₁, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2) =
          ∫ y in A₁, katoGreenProfile d (x - y) * |(D.indicator w) y| := by
        refine setIntegral_congr_fun hA₁_m fun y hy ↦ ?_
        rw [Set.indicator_of_mem (hAD hy.1), katoGreenProfile_of_three_le hd,
          div_norm_rpow_sub_two_eq hd]
      rw [heq₁]
      have hle_third : (∫ y in A₁, katoGreenProfile d (x - y) * |(D.indicator w) y|) ≤ ε / 3 :=
        (setIntegral_mono_set (hδ_bd α hα_pos hα_lt x).1
          (ae_of_all _ fun _ ↦ mul_nonneg (katoGreenProfile_nonneg d _) (abs_nonneg _))
          Set.inter_subset_right.eventuallySubset).trans (hδ_bd α hα_pos hα_lt x).2
      linarith
    have hI₂ : (∫ y in A₂, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) < ε / 2 := by
      calc ∫ y in A₂, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2)
          ≤ ∫ y in A₂, α ^ (2 - (d : ℝ)) * |w y| := by
            refine setIntegral_mono_on (hint_A.mono_set Set.sdiff_subset)
              ((habs_L1.mono_set (Set.sdiff_subset.trans hAD)).const_mul _) hA₂_m fun y hy ↦ ?_
            rw [div_norm_rpow_sub_two_eq hd]
            have hge : α ≤ ‖x - y‖ := by
              have hnot : y ∉ Metric.ball x α := hy.2
              rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hnot
              exact hnot
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hα_pos hge (by linarith)) (abs_nonneg _)
        _ = α ^ (2 - (d : ℝ)) * ∫ y in A₂, |w y| := integral_const_mul _ _
        _ ≤ α ^ (2 - (d : ℝ)) * ∫ y in A, |w y| :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set (habs_L1.mono_set hAD) (ae_of_all _ fun _ ↦ abs_nonneg _)
                Set.sdiff_subset.eventuallySubset) (by positivity)
        _ < α ^ (2 - (d : ℝ)) * ((ε / 2) / α ^ (2 - (d : ℝ))) :=
            mul_lt_mul_of_pos_left (hη_ac A hA_m hAD hvol) (Real.rpow_pos_of_pos hα_pos _)
        _ = ε / 2 := mul_div_cancel₀ _ (Real.rpow_pos_of_pos hα_pos _).ne'
    linarith

/-- Uniform Green potential bound for Green-tight weights ($d \ge 3$): for any open set
$D \subseteq \mathbb{R}^d$, Green-tight weight $w$ on $D$, and $x \in \mathbb{R}^d$,
$y \mapsto G_D(x, y) w(y)$ is integrable on $D$ and
$|(G_D w)(x)| \le (G_D |w|)(x) \le c_d \|w\|_D$. -/
theorem abs_brownianGreenPotential_le_greenTightNorm {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (_hD : IsOpen D)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsGreenTight D w)
    (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y ↦ brownianGreenFunction d D x y * w y) D volume ∧
      brownianGreenPotential d D (fun y ↦ |w y|) x ≤
        brownianNewtonianConst d * greenTightNorm D w ∧
      |brownianGreenPotential d D w x| ≤
        brownianNewtonianConst d * greenTightNorm D w := by
  by_cases hx : x ∈ D
  · have hm_Gw : Measurable (fun y ↦ brownianGreenFunction d D x y * w y) :=
      (measurable_brownianGreenFunction_right d D x).mul hw.1
    have hm_Gabs : Measurable (fun y ↦ brownianGreenFunction d D x y * |w y|) :=
      (measurable_brownianGreenFunction_right d D x).mul (continuous_abs.measurable.comp hw.1)
    have hdom_pw : ∀ y, brownianGreenFunction d D x y * |w y| ≤
        brownianNewtonianConst d * (|w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) := by
      intro y
      calc brownianGreenFunction d D x y * |w y|
          ≤ brownianNewtonianKernel d (x - y) * |w y| :=
            mul_le_mul_of_nonneg_right (brownianGreenFunction_le_newtonian hd D x y)
              (abs_nonneg _)
        _ = brownianNewtonianConst d * (|w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) := by
            rw [brownianNewtonianKernel_def, div_norm_rpow_sub_two_eq hd, mul_assoc]
    have hint_dom := (hw.integrableOn_div_rpow hx).const_mul (brownianNewtonianConst d)
    have hint_Gabs : IntegrableOn (fun y ↦ brownianGreenFunction d D x y * |w y|) D volume := by
      refine hint_dom.mono' hm_Gabs.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg
        (mul_nonneg (brownianGreenFunction_nonneg d D x y) (abs_nonneg _))]
      exact hdom_pw y
    have hint_Gw : IntegrableOn (fun y ↦ brownianGreenFunction d D x y * w y) D volume := by
      refine hint_Gabs.mono' hm_Gw.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D x y)]
    have hpot_abs_le : brownianGreenPotential d D (fun y ↦ |w y|) x ≤
        brownianNewtonianConst d * greenTightNorm D w := by
      rw [brownianGreenPotential_def]
      calc ∫ y in D, brownianGreenFunction d D x y * |w y|
          ≤ ∫ y in D, brownianNewtonianConst d * (|w y| / ‖x - y‖ ^ ((d : ℝ) - 2)) :=
            integral_mono hint_Gabs hint_dom hdom_pw
        _ = brownianNewtonianConst d * ∫ y in D, |w y| / ‖x - y‖ ^ ((d : ℝ) - 2) :=
            integral_const_mul _ _
        _ ≤ brownianNewtonianConst d * greenTightNorm D w :=
            mul_le_mul_of_nonneg_left (integral_div_rpow_le_greenTightNorm hw hx)
              (brownianNewtonianConst_pos hd).le
    have habs_le_pot : |brownianGreenPotential d D w x| ≤
        brownianGreenPotential d D (fun y ↦ |w y|) x := by
      rw [brownianGreenPotential_def, brownianGreenPotential_def]
      calc |∫ y in D, brownianGreenFunction d D x y * w y|
          ≤ ∫ y in D, |brownianGreenFunction d D x y * w y| := abs_integral_le_integral_abs
        _ = ∫ y in D, brownianGreenFunction d D x y * |w y| := by
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            dsimp only
            rw [abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D x y)]
    exact ⟨hint_Gw, hpot_abs_le, habs_le_pot.trans hpot_abs_le⟩
  · have hzero : ∀ y, brownianGreenFunction d D x y = 0 := fun y ↦
      brownianGreenFunction_of_notMem d D (Or.inl hx)
    have hnn : 0 ≤ brownianNewtonianConst d * greenTightNorm D w :=
      mul_nonneg (brownianNewtonianConst_pos hd).le (greenTightNorm_nonneg D w)
    refine ⟨?_, ?_, ?_⟩
    · have heq : (fun y ↦ brownianGreenFunction d D x y * w y) = 0 := by
        ext y; rw [hzero y, zero_mul, Pi.zero_apply]
      rw [heq]; exact integrableOn_zero
    · simp only [brownianGreenPotential_def, hzero, zero_mul, integral_zero]
      exact hnn
    · simp only [brownianGreenPotential_def, hzero, zero_mul, integral_zero, abs_zero]
      exact hnn

/-- Occupation-time $L^1$ bound for Green-tight weights on bounded open sets ($d \ge 3$):
$\mathbb{E}^x\bigl[\int_0^{\tau_D} |w(X_t)|\,\mathrm{d}t\bigr] \le c_d \|w\|_D$. -/
theorem integral_occupation_abs_le_greenTightNorm {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsGreenTight D w)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, (∫ t in Ioo 0 (stableExitTime d 2 D ω).toReal,
        |w (stablePathEval d 2 t ω)|) ∂(stablePathMeasure d 2 x)) ≤
      brownianNewtonianConst d * greenTightNorm D w := by
  obtain ⟨hint_w, hpot_le, _⟩ := abs_brownianGreenPotential_le_greenTightNorm hd hD hw x
  have hint_abs : IntegrableOn (fun y ↦ brownianGreenFunction d D x y * |w y|) D volume := by
    refine IntegrableOn.congr_fun hint_w.norm (fun y _ ↦ ?_) hD.measurableSet
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D x y)]
  obtain ⟨_, _, heq⟩ := integral_occupation_eq_brownianGreenPotential (by omega) hD hbdd x
    (f := fun y ↦ |w y|) (continuous_abs.measurable.comp hw.1) hint_abs
  rw [heq]
  exact hpot_le

end KatoAndGreenTight

/-! ### 5. Three-Dimensional Sharpness Benchmark -/

section Benchmarks

/-- In dimension $d = 3$ on the open unit ball $D = B(0, 1) \subset \mathbb{R}^3$, the singular
radial power $w(y) = \|y\|^{-5/2}$:
1. belongs to $L^1(B(0, 1))$ because $-5 / 2 > -3$;
2. is not Green-tight on $B(0, 1)$ (its Newtonian integral at $x = 0$ diverges since
   $-5 / 2 - 1 = -7 / 2 \le -3$);
3. satisfies $\mathbf{1}_{B(0, 1)} w \notin K_3$; and
4. satisfies $\lim_{\alpha \to 0^+} \sup_{x \in \mathbb{R}^3} \int_{B(x, \alpha)} \|x - y\|^{3 - 2}
   |(\mathbf{1}_{B(0, 1)} w)(y)|\,\mathrm{d}y = 0$, demonstrating that replacing the singular Kato
   exponent $2 - d$ by the positive exponent $d - 2$ collapses the small-ball condition to $L^1(D)$
   and wrongly admits non-Green-tight functions. -/
theorem not_isGreenTight_rpow_neg_five_halves_unitBall_three :
    let D : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y‖ ^ (-(5 / 2 : ℝ))
    IntegrableOn w D volume ∧
      ¬ IsGreenTight D w ∧
      ¬ IsKatoClass (D.indicator w) ∧
      Tendsto (fun α : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin 3),
        ∫ y in Metric.ball x α,
          ‖x - y‖ ^ ((3 : ℝ) - 2) * |(D.indicator w) y|)
        (𝓝[>] 0) (𝓝 0) := by
  intro D w
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) := inferInstance
  have hw_meas : Measurable w := by unfold w; fun_prop
  have hw_L1 : IntegrableOn w D volume := by
    refine TauCeti.integrableOn_norm_rpow_ball (mu := volume) ?_
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hnot_gt : ¬ IsGreenTight D w := by
    intro hgt
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ D := Metric.mem_ball_self zero_lt_one
    have hint0 := hgt.integrableOn_div_rpow h0_mem
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
          |w y| / ‖(0 : EuclideanSpace ℝ (Fin 3)) - y‖ ^ (((3 : ℕ) : ℝ) - 2)) =
        fun y ↦ ‖y‖ ^ (-(7 / 2 : ℝ)) := by
      ext y
      rcases eq_or_ne y 0 with rfl | hy
      · simp [w, Real.zero_rpow (by norm_num : -(5 / 2 : ℝ) ≠ 0),
          Real.zero_rpow (by norm_num : -(7 / 2 : ℝ) ≠ 0)]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        dsimp only [w]
        rw [abs_of_nonneg (Real.rpow_nonneg hy_pos.le _), zero_sub, norm_neg,
          show ((3 : ℕ) : ℝ) - 2 = 1 by norm_num, Real.rpow_one,
          div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hy_pos]
        norm_num
    rw [heq, TauCeti.integrableOn_norm_rpow_ball_iff (mu := volume) zero_lt_one,
      finrank_euclideanSpace_fin] at hint0
    norm_num at hint0
  have hnot_kato : ¬ IsKatoClass (D.indicator w) := by
    rw [← isGreenTight_iff_isKatoClass_indicator (by norm_num) Metric.isOpen_ball
      Metric.isBounded_ball hw_meas]
    exact hnot_gt
  refine ⟨hw_L1, hnot_gt, hnot_kato, ?_⟩
  have hind_int : Integrable (fun y ↦ |(D.indicator w) y|) volume :=
    ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hw_L1).norm
  let I : ℝ := ∫ y, |(D.indicator w) y|
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let δ : ℝ := ε / (I + 1)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  refine ⟨δ, hδ_pos, fun {α} hα0 hα_dist ↦ ?_⟩
  have hα_pos : 0 < α := hα0
  have hα_lt : α < δ := by simpa [Real.dist_eq, abs_of_pos hα_pos] using hα_dist
  have hbd_x : ∀ x : EuclideanSpace ℝ (Fin 3),
      (∫ y in Metric.ball x α, ‖x - y‖ ^ ((3 : ℝ) - 2) * |(D.indicator w) y|) ≤ α * I := by
    intro x
    have hm : Measurable (fun y ↦ ‖x - y‖ ^ ((3 : ℝ) - 2) * |(D.indicator w) y|) :=
      ((measurable_const.sub measurable_id).norm.pow_const _).mul
        (continuous_abs.measurable.comp (hw_meas.indicator Metric.isOpen_ball.measurableSet))
    have hdom_ball : ∀ y ∈ Metric.ball x α,
        ‖x - y‖ ^ ((3 : ℝ) - 2) * |(D.indicator w) y| ≤ α * |(D.indicator w) y| := by
      intro y hy
      rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]
      have hdist : ‖x - y‖ ≤ α := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
        exact hy.le
      exact mul_le_mul_of_nonneg_right hdist (abs_nonneg _)
    have hint_ball : IntegrableOn
        (fun y ↦ ‖x - y‖ ^ ((3 : ℝ) - 2) * |(D.indicator w) y|)
        (Metric.ball x α) volume := by
      refine (hind_int.const_mul α).integrableOn.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))]
      exact hdom_ball y hy
    calc ∫ y in Metric.ball x α, ‖x - y‖ ^ ((3 : ℝ) - 2) * |(D.indicator w) y|
        ≤ ∫ y in Metric.ball x α, α * |(D.indicator w) y| :=
          setIntegral_mono_on hint_ball (hind_int.const_mul α).integrableOn
            Metric.isOpen_ball.measurableSet hdom_ball
      _ ≤ ∫ y, α * |(D.indicator w) y| :=
          setIntegral_le_integral (hind_int.const_mul α)
            (ae_of_all _ fun _ ↦ mul_nonneg hα_pos.le (abs_nonneg _))
      _ = α * I := integral_const_mul α _
  have hbdd_α : BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin 3) ↦
      ∫ y in Metric.ball x α, ‖x - y‖ ^ ((3 : ℝ) - 2) * |(D.indicator w) y|) :=
    ⟨α * I, by rintro _ ⟨x, rfl⟩; exact hbd_x x⟩
  have hsup_nn : 0 ≤ ⨆ x : EuclideanSpace ℝ (Fin 3),
      ∫ y in Metric.ball x α, ‖x - y‖ ^ ((3 : ℝ) - 2) * |(D.indicator w) y| :=
    le_trans
      (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
      (le_ciSup hbdd_α 0)
  have hsup_le : (⨆ x : EuclideanSpace ℝ (Fin 3),
      ∫ y in Metric.ball x α, ‖x - y‖ ^ ((3 : ℝ) - 2) * |(D.indicator w) y|) ≤ α * I :=
    ciSup_le hbd_x
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  calc (⨆ x : EuclideanSpace ℝ (Fin 3),
        ∫ y in Metric.ball x α, ‖x - y‖ ^ ((3 : ℝ) - 2) * |(D.indicator w) y|)
      ≤ α * I := hsup_le
    _ ≤ α * (I + 1) := mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
    _ < δ * (I + 1) := mul_lt_mul_of_pos_right hα_lt (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

end Benchmarks

end ProbabilityTheory
