module

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovEntropy

import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovContraction
import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovExistence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Kružkov Multidimensional Scalar Conservation Laws and Shock Admissibility

Formalizes multidimensional scalar conservation laws $\partial_t u + \mathrm{div}_x F(u) = 0$
on $[0, \infty) \times \mathbb{R}^d$ in Kružkov's entropy framework (Kružkov 1970, *Mat. Sb.*
81(123), 228–255): space-time test functions, spatial shifts, one-dimensional shock admissibility
conditions, base cases and sharpness counterexamples, the complete proof in Lean with standard
axioms of Kružkov's
global well-posedness and finite-speed Kato cone contraction theorem, and its standard consequences.

## Main declarations

- Re-exported from `KruzkovEntropy`: `IsSmoothCompactTestOn`, `IsNonnegSmoothCompactTestOn`,
  `spatialShift`, `kruzkovVectorFlux`, `SatisfiesKruzkovEntropyOn`, `IsKruzkovEntropySolution`,
  `kruzkovScalarMaxSpeed`, `KruzkovScalarKatoConeContraction`, `isKruzkovEntropySolution_const`.
- One-dimensional shock admissibility definitions: `SatisfiesRankineHugoniot`,
  `SatisfiesShockEntropyDissipation`, `StrictlyBetween`, `SatisfiesOleinikChordCondition`.
- Base cases and sharpness witnesses: `isKruzkovEntropySolution_spatialShift`,
  `satisfiesKruzkovEntropyOn_linearAdvection`, `exists_kruzkovScalarKatoConeContraction`,
  `exists_not_kruzkovScalarKatoConeContraction`,
  `not_kruzkovScalarKatoConeContraction_without_entropy`, plus predicate witnesses.
- Main theorem and unconditional corollaries:
  `kruzkov_scalar_conservation_wellPosedness`, `kruzkov_exists_entropySolution`,
  `kruzkov_uniqueness_ae`, `kruzkov_kato_cone_contraction`, `kruzkov_comparison_ae_le`,
  `kruzkov_ae_eq_of_ae_eq`, `kruzkov_essInf_le_ae`, `kruzkov_ae_le_essSup`,
  `kruzkov_essInf_le_ae_prod`, `kruzkov_ae_le_essSup_prod`, `kruzkov_eLpNorm_sub_le`,
  `kruzkov_eLpNorm_spatialShift_sub_le`, `kruzkov_ae_eq_on_ball_of_ae_eq_on_cone`.

## References

* Jiangfu Wang, Huazhong Tang, *A second-order direct Eulerian GRP scheme for ten-moment
  Gaussian closure equations with source terms*, arXiv:2407.03712 (2024) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open scoped ContDiff ENNReal

namespace MeasureTheory

section ShockAdmissibilityDefs

/-- Rankine–Hugoniot jump balance $F(u_+) - F(u_-) = \sigma (u_+ - u_-)$ across a shock of speed
$\sigma \in \mathbb{R}$ separating left state $u_-$ and right state $u_+$. -/
def SatisfiesRankineHugoniot {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (σ : ℝ) (uMinus uPlus : E) : Prop :=
  F uPlus - F uMinus = σ • (uPlus - uMinus)

/-- Characterization of `SatisfiesRankineHugoniot` as the jump balance
$F(u_+) - F(u_-) = \sigma (u_+ - u_-)$. -/
@[simp, grind =]
lemma satisfiesRankineHugoniot_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E → E} {σ : ℝ} {uMinus uPlus : E} :
    SatisfiesRankineHugoniot F σ uMinus uPlus ↔ F uPlus - F uMinus = σ • (uPlus - uMinus) := Iff.rfl

/-- Lax shock entropy dissipation inequality $q(u_+) - q(u_-) \le \sigma (\eta(u_+) - \eta(u_-))$
across a shock of speed $\sigma \in \mathbb{R}$. -/
def SatisfiesShockEntropyDissipation {E : Type*} (η q : E → ℝ) (σ : ℝ)
    (uMinus uPlus : E) : Prop :=
  q uPlus - q uMinus ≤ σ * (η uPlus - η uMinus)

/-- Characterization of `SatisfiesShockEntropyDissipation` as the entropy jump inequality
$q(u_+) - q(u_-) \le \sigma (\eta(u_+) - \eta(u_-))$. -/
@[simp, grind =]
lemma satisfiesShockEntropyDissipation_iff {E : Type*} {η q : E → ℝ} {σ : ℝ}
    {uMinus uPlus : E} :
    SatisfiesShockEntropyDissipation η q σ uMinus uPlus ↔
      q uPlus - q uMinus ≤ σ * (η uPlus - η uMinus) := Iff.rfl

/-- Strict open-interval betweenness for $k \in \mathbb{R}$ strictly between $a$ and $b$. -/
def StrictlyBetween (a b k : ℝ) : Prop := (a < k ∧ k < b) ∨ (b < k ∧ k < a)

/-- Characterization of `StrictlyBetween` as membership in the open interval $(a, b)$ or
$(b, a)$. -/
@[simp, grind =]
lemma strictlyBetween_iff {a b k : ℝ} :
    StrictlyBetween a b k ↔ (a < k ∧ k < b) ∨ (b < k ∧ k < a) := Iff.rfl

/-- Oleinik's scalar chord admissibility condition across a shock $(u_-, u_+)$ of speed $\sigma$:
for every $k$ strictly between $u_-$ and $u_+$,
$(F(u_+) - F(k)) / (u_+ - k) \le \sigma \le (F(u_-) - F(k)) / (u_- - k)$. -/
def SatisfiesOleinikChordCondition (F : ℝ → ℝ) (σ uMinus uPlus : ℝ) : Prop :=
  ∀ k : ℝ, StrictlyBetween uMinus uPlus k →
    (F uPlus - F k) / (uPlus - k) ≤ σ ∧ σ ≤ (F uMinus - F k) / (uMinus - k)

/-- Characterization of `SatisfiesOleinikChordCondition` by the two-sided secant slope
inequalities for all intermediate states $k$ strictly between $u_-$ and $u_+$. -/
@[grind =]
lemma satisfiesOleinikChordCondition_iff {F : ℝ → ℝ} {σ uMinus uPlus : ℝ} :
    SatisfiesOleinikChordCondition F σ uMinus uPlus ↔
      ∀ k : ℝ, StrictlyBetween uMinus uPlus k →
        (F uPlus - F k) / (uPlus - k) ≤ σ ∧ σ ≤ (F uMinus - F k) / (uMinus - k) := Iff.rfl

/-- Upper chord-slope bound $(F(u_+) - F(k)) / (u_+ - k) \le \sigma$ extracted from
`SatisfiesOleinikChordCondition` for any $k$ strictly between $u_-$ and $u_+$. -/
lemma SatisfiesOleinikChordCondition.le_sigma {F : ℝ → ℝ} {σ uMinus uPlus : ℝ}
    (h : SatisfiesOleinikChordCondition F σ uMinus uPlus) {k : ℝ}
    (hk : StrictlyBetween uMinus uPlus k) : (F uPlus - F k) / (uPlus - k) ≤ σ := (h k hk).1

/-- Lower chord-slope bound $\sigma \le (F(u_-) - F(k)) / (u_- - k)$ extracted from
`SatisfiesOleinikChordCondition` for any $k$ strictly between $u_-$ and $u_+$. -/
lemma SatisfiesOleinikChordCondition.sigma_le {F : ℝ → ℝ} {σ uMinus uPlus : ℝ}
    (h : SatisfiesOleinikChordCondition F σ uMinus uPlus) {k : ℝ}
    (hk : StrictlyBetween uMinus uPlus k) : σ ≤ (F uMinus - F k) / (uMinus - k) := (h k hk).2

end ShockAdmissibilityDefs

/-! ### Section 3: Base-Case (under standard Lean axioms) Witnesses and Sharpness Counterexamples -/

section StandardAxiomsWitnesses

/-- Non-negative smooth compactly supported bump function on $(0, \infty) \times \mathbb{R}$
taking value $1$ at $(2, 0)$. -/
lemma exists_spaceTimeBumpTest_real :
    ∃ φ : {φ : ℝ × ℝ → ℝ // φ (2, 0) = 1},
      IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) φ.val := by
  let b : ContDiffBump ((2 : ℝ), (0 : ℝ)) := ⟨1, 3 / 2, zero_lt_one, by norm_num⟩
  refine ⟨⟨b, b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)⟩,
    ⟨b.contDiff, b.hasCompactSupport, ?_⟩, fun _ ↦ b.nonneg⟩
  rw [b.tsupport_eq]; intro p hp
  have ht : |p.1 - 2| ≤ 3 / 2 := (le_max_left _ _).trans (Metric.mem_closedBall.mp hp)
  exact ⟨Set.mem_Ioi.mpr (by linarith [(abs_le.mp ht).1]), trivial⟩

/-- Positive non-zero witness for `IsSmoothCompactTestOn` on $(0, \infty) \times \mathbb{R}$. -/
theorem exists_isSmoothCompactTestOn :
    ∃ φ : {φ : ℝ × ℝ → ℝ // φ (2, 0) ≠ 0},
      IsSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) φ.val :=
  let ⟨⟨φ, h1⟩, hφ⟩ := exists_spaceTimeBumpTest_real; ⟨⟨φ, by linarith⟩, hφ.1⟩

/-- Non-tautology witness for `IsSmoothCompactTestOn` on $(0, \infty) \times \mathbb{R}$. -/
theorem exists_not_isSmoothCompactTestOn :
    ∃ φ : ℝ × ℝ → ℝ, ¬ IsSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) φ :=
  ⟨fun _ ↦ 1, fun h ↦ by
    have hlt : (0 : ℝ) < -1 :=
      (h.tsupport_subset (subset_tsupport (f := fun _ : ℝ × ℝ ↦ (1 : ℝ)) (a := (-1, 0))
        one_ne_zero)).1
    linarith⟩

/-- Positive witness for `IsNonnegSmoothCompactTestOn` on $(0, \infty) \times \mathbb{R}$. -/
theorem exists_isNonnegSmoothCompactTestOn :
    ∃ φ : {φ : ℝ × ℝ → ℝ // φ (2, 0) ≠ 0},
      IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) φ.val :=
  let ⟨⟨φ, h1⟩, hφ⟩ := exists_spaceTimeBumpTest_real; ⟨⟨φ, by linarith⟩, hφ⟩

/-- Non-tautology witness for `IsNonnegSmoothCompactTestOn` on $(0, \infty) \times \mathbb{R}$. -/
theorem exists_not_isNonnegSmoothCompactTestOn :
    ∃ φ : ℝ × ℝ → ℝ, ¬ IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) φ :=
  ⟨fun _ ↦ -1, fun h ↦ by linarith [h.nonneg (0, 0)]⟩

/-- Positive distinct-state Burgers shock witness for `SatisfiesRankineHugoniot`. -/
theorem exists_satisfiesRankineHugoniot :
    ∃ (F : ℝ → ℝ) (σ : ℝ) (p : {p : ℝ × ℝ // p.1 ≠ p.2}),
      SatisfiesRankineHugoniot F σ p.val.1 p.val.2 :=
  ⟨fun u ↦ u ^ 2 / 2, 1 / 2, ⟨(1, 0), one_ne_zero⟩,
    by rw [satisfiesRankineHugoniot_iff, smul_eq_mul]; norm_num⟩

/-- Non-tautology witness for `SatisfiesRankineHugoniot` on Burgers flux at speed $\sigma = 0$. -/
theorem exists_not_satisfiesRankineHugoniot :
    ∃ (F : ℝ → ℝ) (σ uMinus uPlus : ℝ), ¬ SatisfiesRankineHugoniot F σ uMinus uPlus :=
  ⟨fun u ↦ u ^ 2 / 2, 0, 1, 0, by rw [satisfiesRankineHugoniot_iff, smul_eq_mul]; norm_num⟩

/-- Positive distinct-state Burgers shock witness for `SatisfiesShockEntropyDissipation`. -/
theorem exists_satisfiesShockEntropyDissipation :
    ∃ (η q : ℝ → ℝ) (σ : ℝ) (p : {p : ℝ × ℝ // p.1 ≠ p.2}),
      SatisfiesShockEntropyDissipation η q σ p.val.1 p.val.2 :=
  ⟨fun u ↦ u ^ 2 / 2, fun u ↦ u ^ 3 / 3, 1 / 2, ⟨(1, 0), one_ne_zero⟩,
    by rw [satisfiesShockEntropyDissipation_iff]; norm_num⟩

/-- Non-tautology witness for `SatisfiesShockEntropyDissipation` on an expansive Burgers jump. -/
theorem exists_not_satisfiesShockEntropyDissipation :
    ∃ (η q : ℝ → ℝ) (σ uMinus uPlus : ℝ),
      ¬ SatisfiesShockEntropyDissipation η q σ uMinus uPlus :=
  ⟨fun u ↦ u ^ 2 / 2, fun u ↦ u ^ 3 / 3, 1 / 2, 0, 1,
    by rw [satisfiesShockEntropyDissipation_iff]; norm_num⟩

/-- Positive witness for `StrictlyBetween`: $1 / 2$ lies strictly between $0$ and $1$. -/
theorem exists_strictlyBetween : ∃ a b k : ℝ, StrictlyBetween a b k :=
  ⟨0, 1, 1 / 2, Or.inl ⟨by norm_num, by norm_num⟩⟩

/-- Non-tautology witness for `StrictlyBetween`: $2$ does not lie strictly between $0$ and $1$. -/
theorem exists_not_strictlyBetween : ∃ a b k : ℝ, ¬ StrictlyBetween a b k :=
  ⟨0, 1, 2, by rw [strictlyBetween_iff]; norm_num⟩

/-- Positive distinct-state compressive Burgers shock witness for
`SatisfiesOleinikChordCondition`. -/
theorem exists_satisfiesOleinikChordCondition :
    ∃ (F : ℝ → ℝ) (σ : ℝ) (p : {p : ℝ × ℝ // p.1 ≠ p.2}),
      SatisfiesOleinikChordCondition F σ p.val.1 p.val.2 := by
  refine ⟨fun u ↦ u ^ 2 / 2, 1 / 2, ⟨(1, 0), one_ne_zero⟩, fun k hk ↦ ?_⟩
  rcases hk with ⟨h1, h0⟩ | ⟨h0, h1⟩
  · linarith
  · have hk0 : 0 - k ≠ 0 := sub_ne_zero.mpr h0.ne
    have hk1 : 1 - k ≠ 0 := sub_ne_zero.mpr h1.ne'
    have eq0 : ((0 : ℝ) ^ 2 / 2 - k ^ 2 / 2) / (0 - k) = k / 2 := by field_simp; ring
    have eq1 : ((1 : ℝ) ^ 2 / 2 - k ^ 2 / 2) / (1 - k) = (1 + k) / 2 := by field_simp; ring
    rw [eq0, eq1]; exact ⟨by linarith, by linarith⟩

/-- Non-tautology expansive Burgers jump witness for `SatisfiesOleinikChordCondition`. -/
theorem exists_not_satisfiesOleinikChordCondition :
    ∃ (F : ℝ → ℝ) (σ : ℝ) (p : {p : ℝ × ℝ // p.1 ≠ p.2}),
      ¬ SatisfiesOleinikChordCondition F σ p.val.1 p.val.2 := by
  refine ⟨fun u ↦ u ^ 2 / 2, 1 / 2, ⟨(0, 1), zero_ne_one⟩, fun h ↦ ?_⟩
  have hmid := h (1 / 2) (Or.inl ⟨by norm_num, by norm_num⟩); norm_num at hmid

private lemma integral_contDiffBump_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {c : E} (b : ContDiffBump c) (hb0 : b c = 1) :
    0 < ∫ x : E, b x := by
  have hb_cd : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
  exact integral_pos_of_integrable_nonneg_ne_zero hb_cd.continuous
    (hb_cd.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
    (fun _ ↦ b.nonneg) (by linarith)

private lemma exists_bump_Ioo_zero_one_integral_mul_deriv_neg :
    ∃ bt : ℝ → ℝ, ContDiff ℝ ∞ bt ∧ HasCompactSupport bt ∧ (∀ t, 0 ≤ bt t) ∧
      tsupport bt ⊆ Set.Ioo (0 : ℝ) 1 ∧ 0 < ∫ t : ℝ, bt t ∧ ∫ t : ℝ, t * deriv bt t < 0 := by
  let bt : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by positivity, by norm_num⟩
  have hbt_cd : ContDiff ℝ ∞ (bt : ℝ → ℝ) := bt.contDiff
  have hbt_ts : tsupport (bt : ℝ → ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := by
    rw [bt.tsupport_eq]; intro t ht; rw [Metric.mem_closedBall, Real.dist_eq] at ht
    exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have hbt_pos : 0 < ∫ t : ℝ, bt t :=
    integral_contDiffBump_pos bt
      (bt.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)))
  refine ⟨bt, hbt_cd, bt.hasCompactSupport, fun _ ↦ bt.nonneg, hbt_ts, hbt_pos, ?_⟩
  linarith [integral_mul_deriv_eq_neg_integral (hbt_cd.of_le (by simp)) bt.hasCompactSupport]

private lemma setIntegral_Ioi_fst_mul_deriv_mul {E : Type*}
    [MeasureSpace E] [SFinite (volume : Measure E)]
    {bt : ℝ → ℝ} (hbt_ts : tsupport bt ⊆ Set.Ioi 0) (bx : E → ℝ) :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), (p.1 * deriv bt p.1) * bx p.2) =
      (∫ t : ℝ, t * deriv bt t) * ∫ x : E, bx x := by
  have hout : ∀ p ∉ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E),
      (p.1 * deriv bt p.1) * bx p.2 = 0 := fun p hp ↦ by
    rw [deriv_eq_zero_of_notMem_tsupport fun hm ↦ hp ⟨hbt_ts hm, trivial⟩, mul_zero, zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout, Measure.volume_eq_prod,
    integral_prod_mul (f := fun t ↦ t * deriv bt t) (g := bx)]

/-- **Base case (under standard Lean axioms) (spatial translation equivariance)**: if $u$ is a
Kružkov entropy
solution for initial datum $u_0$, then $(t, x) \mapsto u(t, x - h)$ is a Kružkov entropy
solution for $\tau_h u_0$. -/
theorem isKruzkovEntropySolution_spatialShift {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (h : EuclideanSpace ℝ (Fin d))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsKruzkovEntropySolution F u₀ u) :
    IsKruzkovEntropySolution F (spatialShift h u₀) (fun t ↦ spatialShift h (u t)) := by
  let D := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
  have hD : IsOpen D := isOpen_Ioi.prod isOpen_univ
  let sh := Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.subRight h)
  have hmpX := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d))) h
  have hmp : MeasurePreserving sh volume volume := by
    rw [Measure.volume_eq_prod]; exact (MeasurePreserving.id _).prod hmpX
  have hpre : sh ⁻¹' D = D := by ext ⟨t, x⟩; simp [D, sh]
  have hmpD : MeasurePreserving sh (volume.restrict D) (volume.restrict D) :=
    hpre ▸ hmp.restrict_preimage (s := D) hD.measurableSet
  refine ⟨hu.memLp_top.comp_measurePreserving hmpD, fun t ht ↦ locallyIntegrableOn_univ.mp
      (locallyIntegrableOn_comp_homeomorph (Homeomorph.subRight h) hmpX isOpen_univ isOpen_univ
        (fun _ _ ↦ trivial) (locallyIntegrableOn_univ.mpr (hu.locallyIntegrable ht))),
    hmpX.quasiMeasurePreserving.ae_eq_comp hu.ae_eq_zero, fun K hK t₀ ht₀ ↦ ?_,
    locallyIntegrableOn_comp_homeomorph sh hmp hD hD (fun p hp ↦ ⟨hp.1, trivial⟩)
      hu.satisfiesKruzkovEntropyOn.locallyIntegrableOn,
    locallyIntegrableOn_comp_homeomorph sh hmp hD hD (fun p hp ↦ ⟨hp.1, trivial⟩)
      hu.satisfiesKruzkovEntropyOn.locallyIntegrableOn_flux, fun k φ hφ ↦ ?_⟩
  · have hKc : IsCompact (Homeomorph.subRight h '' K) := hK.image (Homeomorph.subRight h).continuous
    refine (hu.tendsto_l1 hKc ht₀).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht_neg ↦ ?_)
    have hr := (Homeomorph.subRight h).preimage_image K ▸ hmpX.restrict_preimage hKc.measurableSet
    exact (eLpNorm_comp_measurePreserving (((hu.locallyIntegrable ht_neg).integrableOn_isCompact
      hKc).sub ((hu.locallyIntegrable ht₀).integrableOn_isCompact hKc)).aestronglyMeasurable
      hr).symm
  · have heq : (sh.symm : ℝ × EuclideanSpace ℝ (Fin d) → _) = fun q ↦ (q.1, q.2 + h) := by
      ext ⟨t, x⟩ <;> simp [sh]
    let ψ := φ ∘ sh.symm
    have hψ := isNonnegSmoothCompactTestOn_comp_symm (D₁ := D) (D₂ := D) sh
      (heq ▸ contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
      (fun _ hp hm ↦ hp ⟨hm.1, trivial⟩) hφ
    have hineq := hu.satisfiesKruzkovEntropyOn.entropy_ineq k hψ
    rw [← hmp.setIntegral_preimage_emb sh.measurableEmbedding, hpre] at hineq
    refine hineq.trans_eq (setIntegral_congr_fun hD.measurableSet fun p _ ↦ ?_)
    have hsh_p : sh p = (p.1, p.2 - h) := by ext <;> simp [sh]
    have hdt : deriv (fun t ↦ ψ (t, p.2 - h)) p.1 = deriv (fun t ↦ φ (t, p.2)) p.1 :=
      congrArg (deriv · p.1) (funext fun t ↦ by simp [ψ, sh])
    have h1 : ContDiff ℝ 1 (fun x ↦ ψ (p.1, x)) :=
      (hψ.isSmoothCompactTestOn.contDiff.of_le (by simp)).comp (by fun_prop)
    have hf := ((h1.differentiable one_ne_zero (p.2 - h)).hasFDerivAt.comp p.2
      ((hasFDerivAt_id (𝕜 := ℝ) p.2).sub_const h)).fderiv
    have hc : (fun x ↦ φ (p.1, x)) = (fun x ↦ ψ (p.1, x)) ∘ fun x ↦ id x - h := by
      ext x; simp [ψ, sh]
    have hdx : fderiv ℝ (fun x ↦ ψ (p.1, x)) (p.2 - h) = fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 := by
      rw [← hc] at hf; ext w; simpa using (DFunLike.congr_fun hf w).symm
    dsimp only [Function.uncurry]; simp only [spatialShift_apply]; rw [hsh_p, hdt, hdx]

/-- **Base case (under standard Lean axioms) (linear advection)**: any continuous traveling-wave
profile
$(t, x) \mapsto g(\langle x, v \rangle - t)$ along a unit direction $v \in \mathbb{R}^d$
satisfies Kružkov's distributional scalar entropy inequalities for linear flux $F(w) = w v$. -/
theorem satisfiesKruzkovEntropyOn_linearAdvection {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (fun w ↦ w • v)
      (fun p ↦ g (inner ℝ p.2 v - p.1)) := by
  have hu_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g (inner ℝ p.2 v - p.1)) :=
    hg.comp (by fun_prop)
  refine ⟨hu_cont.locallyIntegrable.locallyIntegrableOn _,
    (hu_cont.smul continuous_const).locallyIntegrable.locallyIntegrableOn _, fun k φ hφ ↦ ?_⟩
  have h1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  let H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ |g (inner ℝ p.2 v - p.1) - k| * fderiv ℝ φ p (1, v)
  have hpoint : ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
      |g (inner ℝ p.2 v - p.1) - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
        fderiv ℝ (fun x ↦ φ (p.1, x)) p.2
          (kruzkovVectorFlux (fun w ↦ w • v) k (g (inner ℝ p.2 v - p.1))) = H p := fun p ↦ by
    have hd := (h1.differentiable one_ne_zero p).hasFDerivAt
    have hx : fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 =
        (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) :=
      (hd.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv
    have hsign : ∀ r : ℝ, Real.sign r * r = |r| := fun r ↦ by
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · rw [Real.sign_of_neg hr, abs_of_neg hr]; ring
      · simp
      · rw [Real.sign_of_pos hr, abs_of_pos hr, one_mul]
    have hfl : kruzkovVectorFlux (fun w ↦ w • v) k (g (inner ℝ p.2 v - p.1)) =
        |g (inner ℝ p.2 v - p.1) - k| • v := by
      rw [kruzkovVectorFlux_apply, ← sub_smul, smul_smul, hsign]
    rw [deriv_fst_eq_fderiv h1 p, hx, hfl, map_smul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, smul_eq_mul, ← mul_add, ← map_add]
    simp [H]
  simp_rw [hpoint]
  have hout : ∀ p ∉ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), H p = 0 :=
    fun p hp ↦ by
      simp [H, fderiv_eq_zero_of_notMem_tsupport
        fun hm ↦ hp (hφ.isSmoothCompactTestOn.tsupport_subset hm)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  have hH_int : Integrable H volume :=
    Continuous.integrable_of_hasCompactSupport
      ((continuous_abs.comp (hu_cont.sub continuous_const)).mul
        ((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      (HasCompactSupport.of_support_subset_isCompact
        hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact fun p hp ↦ by
          by_contra hnot
          exact hp (by simp [H, fderiv_eq_zero_of_notMem_tsupport hnot]))
  let sh : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (p.1, p.2 + p.1 • v)
  have hmp : MeasurePreserving sh volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).skew_product (g := fun t x ↦ x + t • v) (by fun_prop)
      (Filter.Eventually.of_forall fun t ↦ (measurePreserving_add_right volume (t • v)).map_eq)
  have hemb : MeasurableEmbedding sh :=
    (Homeomorph.mk ⟨sh, fun p ↦ (p.1, p.2 - p.1 • v), fun p ↦ by simp [sh],
      fun p ↦ by simp [sh]⟩ (by fun_prop) (by fun_prop)).measurableEmbedding
  rw [← hmp.integral_comp hemb, Measure.volume_eq_prod, integral_prod_symm _
    (by rw [← Measure.volume_eq_prod]; exact (hmp.integrable_comp_emb hemb).mpr hH_int)]
  have hslice : ∀ x : EuclideanSpace ℝ (Fin d), ∫ t : ℝ, H (sh (t, x)) = 0 := fun x ↦ by
    have hline : ∀ t : ℝ, H (sh (t, x)) =
        |g (inner ℝ x v) - k| * deriv (fun s ↦ φ (s, x + s • v)) t := fun t ↦ by
      have hd := (h1.differentiable one_ne_zero (t, x + t • v)).hasFDerivAt
      have hin : HasDerivAt (fun s : ℝ ↦ (s, x + s • v)) (1, v) t := by
        simpa using (hasDerivAt_id t).prodMk
          ((hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v))
      have hinner : inner ℝ (x + t • v) v - t = inner ℝ x v := by
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; simp
      simp only [H, sh, hinner, ← (hd.comp_hasDerivAt t hin).deriv]; rfl
    simp_rw [hline, integral_const_mul]
    have h0 := integral_deriv_eq_zero_of_hasCompactSupport (g := fun s ↦ φ (s, x + s • v))
      (h1.comp (by fun_prop))
      (HasCompactSupport.of_support_subset_isCompact
        (hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact.image continuous_fst)
        fun t ht ↦ ⟨(t, x + t • v), subset_tsupport φ ht, rfl⟩)
    rw [h0, mul_zero]
  simp [hslice]

private noncomputable abbrev originBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by positivity, by norm_num⟩

private lemma originBump_advection_ne :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    originBump (inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) e0 - 0) ≠
      originBump (inner ℝ (2 • e0) e0 - 0) := by
  intro e0
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have h0 : originBump 0 = 1 :=
    originBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have h2 : originBump 2 = 0 := originBump.zero_of_le_dist (by rw [Real.dist_eq]; norm_num)
  have hin2 : inner ℝ (2 • e0) e0 = 2 := by
    rw [two_smul, inner_add_left, real_inner_self_eq_norm_sq, he0]; norm_num
  rw [inner_zero_left, sub_zero, sub_zero, hin2, h0, h2]; exact one_ne_zero

/-- Positive non-constant witness for `SatisfiesKruzkovEntropyOn` on $(0, \infty) \times
\mathbb{R}^2$ via a smooth bump traveling-wave solution of unit-speed linear advection. -/
theorem exists_satisfiesKruzkovEntropyOn :
    ∃ (F : ℝ → EuclideanSpace ℝ (Fin 2))
      (u : {u : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ //
        u (0, 0) ≠ u (0, 2 • EuclideanSpace.single (0 : Fin 2) 1)}),
      SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F u.val :=
  ⟨fun w ↦ w • EuclideanSpace.single 0 1,
    ⟨fun p ↦ originBump (inner ℝ p.2 (EuclideanSpace.single 0 1) - p.1), originBump_advection_ne⟩,
    satisfiesKruzkovEntropyOn_linearAdvection (originBump.contDiff (n := (1 : ℕ∞))).continuous
      (by simp)⟩

private lemma tendsto_eLpNorm_restrict_of_bound {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {f : ℝ → ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {t₀ : ℝ} (hf_cont : Continuous f) (hf0 : f t₀ = 0)
    (haesm : ∀ t, AEStronglyMeasurable (fun x ↦ u t x - u t₀ x) (volume.restrict K))
    (hbound : ∀ t x, ‖u t x - u t₀ x‖ ≤ f t) :
    Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
  have hle : ∀ t, eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K) ≤
      ENNReal.ofReal (f t) * volume K := fun t ↦ by
    calc eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K)
        ≤ (volume.restrict K) Set.univ ^ (1 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (f t) :=
          eLpNorm_le_of_ae_bound (haesm t) (Filter.Eventually.of_forall (hbound t))
      _ = ENNReal.ofReal (f t) * volume K := by
          rw [ENNReal.toReal_one, inv_one, ENNReal.rpow_one, Measure.restrict_apply_univ, mul_comm]
  have ht0 : Filter.Tendsto (fun t ↦ ENNReal.ofReal (f t) * volume K)
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
    simpa [hf0] using ENNReal.Tendsto.mul_const
      (((ENNReal.continuous_ofReal.comp hf_cont).tendsto t₀).mono_left nhdsWithin_le_nhds)
      (Or.inr hK.measure_lt_top.ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0 (fun _ ↦ zero_le) hle

/-- Positive non-constant witness for `IsKruzkovEntropySolution` constructed from a smooth
bump-profile linear advection wave on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem exists_isKruzkovEntropySolution :
    ∃ (F : ℝ → EuclideanSpace ℝ (Fin 2)) (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u : {u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ //
        u 0 0 ≠ u 0 (2 • EuclideanSpace.single (0 : Fin 2) 1)}),
      IsKruzkovEntropySolution F u₀ u.val := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hb_cd : ContDiff ℝ ∞ (originBump : ℝ → ℝ) := originBump.contDiff
  have hb1 : ContDiff ℝ 1 (originBump : ℝ → ℝ) := hb_cd.of_le (by simp)
  let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ originBump (inner ℝ x e0 - t)
  obtain ⟨C, hC⟩ :=
    originBump.hasCompactSupport.deriv.exists_bound_of_continuous (hb1.continuous_deriv le_rfl)
  have hlip : ∀ s₁ s₂ : ℝ, |originBump s₁ - originBump s₂| ≤ max C 0 * |s₁ - s₂| :=
    fun s₁ s₂ ↦ by
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s _ ↦ hb1.differentiable one_ne_zero s)
        (fun s _ ↦ (hC s).trans (le_max_left C 0)) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  refine ⟨fun w ↦ w • e0, u 0, ⟨u, originBump_advection_ne⟩,
    memLp_top_of_bound ((hb_cd.continuous.comp (by fun_prop)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [Function.uncurry, u]
        rw [Real.norm_of_nonneg originBump.nonneg]
        exact originBump.le_one),
    fun t _ ↦ (hb_cd.continuous.comp (by fun_prop)).locallyIntegrable, Filter.EventuallyEq.rfl,
    fun K hK t₀ _ ↦ tendsto_eLpNorm_restrict_of_bound (f := fun t ↦ max C 0 * |t - t₀|) hK
      (by fun_prop) (by simp)
      (fun _ ↦ ((hb_cd.continuous.comp (by fun_prop)).sub
        (hb_cd.continuous.comp (by fun_prop))).aestronglyMeasurable)
      (fun t x ↦ by
        simpa [u, Real.norm_eq_abs, sub_sub_sub_cancel_left, abs_sub_comm] using
          hlip (inner ℝ x e0 - t) (inner ℝ x e0 - t₀)),
    satisfiesKruzkovEntropyOn_linearAdvection hb_cd.continuous he0⟩

/-- Non-tautology witness for `IsKruzkovEntropySolution`: the constant spacetime profile $u = 1$
fails to be a Kružkov entropy solution on $\mathbb{R}^2$ for zero initial data $u_0 = 0$. -/
theorem exists_not_isKruzkovEntropySolution :
    ∃ (F : ℝ → EuclideanSpace ℝ (Fin 2)) (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ), ¬ IsKruzkovEntropySolution F u₀ u := by
  refine ⟨0, 0, fun _ _ ↦ 1, fun h ↦ ?_⟩
  have hball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
  exact hball (measure_mono_null (fun _ _ ↦ one_ne_zero) (ae_iff.mp h.ae_eq_zero))

/-- **Under standard Lean axioms, positive witness** for `KruzkovScalarKatoConeContraction` in
dimension $2$: a
non-constant bump profile under zero flux satisfies finite-speed Kato cone contraction. -/
theorem exists_kruzkovScalarKatoConeContraction :
    ∃ (F : ℝ → EuclideanSpace ℝ (Fin 2)) (u₀ v₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u : {u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ //
        u 0 0 ≠ u 0 (2 • EuclideanSpace.single (0 : Fin 2) 1)})
      (v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ), KruzkovScalarKatoConeContraction F u₀ v₀ u.val v := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by positivity, by norm_num⟩
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ b (x 0)
  have hu_ne : u₀ 0 ≠ u₀ (2 • e0) := by
    have h0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    have h2 : b 2 = 0 := b.zero_of_le_dist (by rw [Real.dist_eq]; norm_num)
    dsimp only [u₀]; simp [e0, h0, h2]
  refine ⟨0, u₀, 0, ⟨fun _ ↦ u₀, hu_ne⟩, fun _ _ ↦ 0, fun x₀ R t _ ht ↦ ?_⟩
  have hM := kruzkovScalarMaxSpeed_nonneg
    (F := (0 : ℝ → EuclideanSpace ℝ (Fin 2))) contDiff_const u₀ 0
  have hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ max (u₀ y - 0) 0)
      (Metric.ball x₀ (R + kruzkovScalarMaxSpeed 0 u₀ 0 * t)) volume :=
    ((((b.contDiff (n := (1 : ℕ∞))).continuous.comp
      (EuclideanSpace.proj (0 : Fin 2)).continuous).sub
      continuous_const).max continuous_const).continuousOn.integrableOn_compact
      (ProperSpace.isCompact_closedBall x₀ _) |>.mono_set Metric.ball_subset_closedBall
  exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
    (Filter.Eventually.of_forall fun _ hy ↦
      Metric.ball_subset_ball (le_add_of_nonneg_right (mul_nonneg hM ht)) hy)

/-- **Under standard Lean axioms, hypothesis-sharpness counterexample**: dropping the
distributional Kružkov entropy
inequality breaks Kato cone contraction even for a bounded, $C([0, \infty); L^1_{\mathrm{loc}})$
profile matching the initial datum $u_0 = 0$ against the genuine Kružkov solution $v = 0$. -/
theorem not_kruzkovScalarKatoConeContraction_without_entropy :
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t _ ↦ min (max t 0) 1
    MemLp (Function.uncurry u) ∞ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) ∧
      (∀ t ≥ 0, LocallyIntegrable (u t) volume) ∧
      u 0 =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → ∀ t₀ ≥ 0,
        Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
          (nhdsWithin t₀ (Set.Ici 0)) (nhds 0)) ∧
      IsKruzkovEntropySolution (0 : ℝ → EuclideanSpace ℝ (Fin 2)) 0 (fun _ _ ↦ 0) ∧
      ¬ SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) 0 (Function.uncurry u) ∧
      ¬ KruzkovScalarKatoConeContraction (0 : ℝ → EuclideanSpace ℝ (Fin 2)) 0 0 u
          (fun _ _ ↦ 0) := by
  intro u
  have hu_cont : Continuous (Function.uncurry u) :=
    (continuous_fst.max continuous_const).min continuous_const
  have hu_mem : MemLp (Function.uncurry u) ∞ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :=
    memLp_top_of_bound hu_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ by
      dsimp only [Function.uncurry, u]
      rw [Real.norm_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
      exact min_le_right _ _)
  have hu_tend : ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → ∀ t₀ ≥ 0,
      Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
        (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := fun K hK t₀ _ ↦
    tendsto_eLpNorm_restrict_of_bound (f := fun t ↦ |min (max t 0) 1 - min (max t₀ 0) 1|) hK
      (continuous_abs.comp (((continuous_id.max continuous_const).min continuous_const).sub
        continuous_const)) (by simp)
      (fun t ↦ aestronglyMeasurable_const (b := min (max t 0) 1 - min (max t₀ 0) 1))
      (fun _ _ ↦ by simp [u, Real.norm_eq_abs])
  have hnot_ent : ¬ SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) 0
      (Function.uncurry u) := by
    obtain ⟨bt, hbt_cd, hbt_cs, hbt_nn, hbt_ts, _, hbt_neg⟩ :=
      exists_bump_Ioo_zero_one_integral_mul_deriv_neg
    have hbt_pos : tsupport bt ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ (hbt_ts ht).1
    let bx : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 2, 1, by positivity, by norm_num⟩
    have hbx_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), bx x :=
      integral_contDiffBump_pos bx
        (bx.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)))
    let φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ bt p.1 * bx p.2
    have hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ :=
      isNonnegSmoothCompactTestOn_mul hbt_cd hbt_cs hbt_nn hbt_pos bx.contDiff
        bx.hasCompactSupport (fun _ ↦ bx.nonneg)
    intro h
    have hineq := h.entropy_ineq 0 hφ
    have hdt : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2),
        deriv (fun t ↦ φ (t, p.2)) p.1 = deriv bt p.1 * bx p.2 := fun p ↦
      (((hbt_cd.of_le (by simp)).differentiable one_ne_zero p.1).hasDerivAt.mul_const
        (bx p.2)).deriv
    have hcongr : Set.EqOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          |Function.uncurry u p - 0| * deriv (fun t ↦ φ (t, p.2)) p.1 +
            fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovVectorFlux 0 0 (Function.uncurry u p)))
        (fun p ↦ (p.1 * deriv bt p.1) * bx p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := fun p _ ↦ by
      by_cases hmem : p.1 ∈ tsupport bt
      · have h01 := hbt_ts hmem
        have hu_eq : min (max p.1 0) 1 = p.1 := by
          rw [max_eq_left h01.1.le, min_eq_left h01.2.le]
        simp only [Function.uncurry, u, hu_eq, sub_zero, abs_of_pos h01.1, hdt p,
          kruzkovVectorFlux_apply, Pi.zero_apply, sub_self, smul_zero, map_zero, add_zero]
        ring
      · simp [hdt p, deriv_eq_zero_of_notMem_tsupport hmem, kruzkovVectorFlux_apply]
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) hcongr,
      setIntegral_Ioi_fst_mul_deriv_mul hbt_pos bx] at hineq
    nlinarith
  have hnot_kato :
      ¬ KruzkovScalarKatoConeContraction (0 : ℝ → EuclideanSpace ℝ (Fin 2)) 0 0 u
        (fun _ _ ↦ 0) := by
    intro h
    have h1 := h 0 1 1 zero_lt_one zero_le_one
    have hu1 : max (min (max (1 : ℝ) 0) 1) 0 = 1 := by norm_num
    simp only [u, Pi.zero_apply, sub_zero, hu1, max_self, setIntegral_const, smul_eq_mul,
      mul_one, integral_zero, Measure.real_def] at h1
    linarith [ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one).ne'
      measure_ball_lt_top.ne]
  exact ⟨hu_mem, fun _ _ ↦ locallyIntegrable_const _,
    Filter.EventuallyEq.of_eq (funext fun _ ↦ by simp [u]), hu_tend,
    isKruzkovEntropySolution_const 0 0, hnot_ent, hnot_kato⟩

/-- Non-tautology witness for `SatisfiesKruzkovEntropyOn`: a time-growing spatially uniform
profile on $(0, \infty) \times \mathbb{R}^2$ violates Kružkov's entropy inequality for zero flux. -/
theorem exists_not_satisfiesKruzkovEntropyOn :
    ∃ (F : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
      ¬ SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F u :=
  ⟨0, _, not_kruzkovScalarKatoConeContraction_without_entropy.2.2.2.2.2.1⟩

/-- **Under standard Lean axioms, negative witness** refuting `KruzkovScalarKatoConeContraction`
in dimension $2$. -/
theorem exists_not_kruzkovScalarKatoConeContraction :
    ∃ (F : ℝ → EuclideanSpace ℝ (Fin 2)) (u₀ v₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u v : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ), ¬ KruzkovScalarKatoConeContraction F u₀ v₀ u v :=
  ⟨0, 0, 0, _, _, not_kruzkovScalarKatoConeContraction_without_entropy.2.2.2.2.2.2⟩

end StandardAxiomsWitnesses

/-! ### Section 4: Canonical Kružkov Well-Posedness Theorem and Unconditional Corollaries -/

section KruzkovWellPosedness

/-- **Kružkov multidimensional scalar conservation-law well-posedness and Kato cone contraction
theorem** (Kružkov 1970, *Mat. Sb.* 81(123), 228–255): for every dimension $d \ge 1$ and flux
$F \in C^1(\mathbb{R}; \mathbb{R}^d)$:
1. for every $u_0 \in L^\infty(\mathbb{R}^d)$, there exists a unique (up to a.e. equality at every
   time slice $t \ge 0$) Kružkov entropy solution $u$ of $\partial_t u + \mathrm{div}_x F(u) = 0$
   with initial datum $u_0$;
2. any two Kružkov entropy solutions $u, v$ for initial data $u_0, v_0 \in L^\infty(\mathbb{R}^d)$
   satisfy the finite-speed Kato cone contraction inequality `KruzkovScalarKatoConeContraction`. -/
theorem kruzkov_scalar_conservation_wellPosedness {d : ℕ} (hd : 1 ≤ d)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    (∀ u₀ : EuclideanSpace ℝ (Fin d) → ℝ, MemLp u₀ ∞ volume →
      ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsKruzkovEntropySolution F u₀ u ∧
        ∀ w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
          IsKruzkovEntropySolution F u₀ w → ∀ t ≥ 0, w t =ᵐ[volume] u t) ∧
    (∀ (u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      MemLp u₀ ∞ volume → MemLp v₀ ∞ volume →
      IsKruzkovEntropySolution F u₀ u → IsKruzkovEntropySolution F v₀ v →
      KruzkovScalarKatoConeContraction F u₀ v₀ u v) :=
  ⟨fun _ hu₀ ↦
    let ⟨u, hu⟩ := kruzkov_exists_entropySolution_proof hd hF hu₀
    ⟨u, hu, fun _ hw _ ht ↦ (kruzkov_uniqueness_ae_proof hF hu₀ hw hu ht).symm⟩,
   fun _ _ _ _ hu₀ hv₀ hu hv ↦ kruzkov_kato_cone_contraction_proof hF hu₀ hv₀ hu hv⟩

variable {d : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
  {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Global existence and time-slice uniqueness of Kružkov scalar entropy solutions for
$F \in C^1(\mathbb{R}; \mathbb{R}^d)$ ($d \ge 1$) and $u_0 \in L^\infty(\mathbb{R}^d)$. -/
theorem kruzkov_exists_entropySolution (hd : 1 ≤ d) (hF : ContDiff ℝ 1 F)
    (hu₀ : MemLp u₀ ∞ volume) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsKruzkovEntropySolution F u₀ u ∧
      ∀ w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        IsKruzkovEntropySolution F u₀ w → ∀ t ≥ 0, w t =ᵐ[volume] u t :=
  (kruzkov_scalar_conservation_wellPosedness hd hF).1 u₀ hu₀

/-- Time-slice a.e. uniqueness of Kružkov scalar entropy solutions sharing an $L^\infty$ initial
datum $u_0$. -/
theorem kruzkov_uniqueness_ae (hd : 1 ≤ d) (hF : ContDiff ℝ 1 F) (hu₀ : MemLp u₀ ∞ volume)
    (hu : IsKruzkovEntropySolution F u₀ u) (hv : IsKruzkovEntropySolution F u₀ v)
    {t : ℝ} (ht : 0 ≤ t) : u t =ᵐ[volume] v t := by
  obtain ⟨w, _, huniq⟩ := kruzkov_exists_entropySolution hd hF hu₀
  exact (huniq u hu t ht).trans (huniq v hv t ht).symm

/-- Finite-speed Kato cone contraction for any pair of Kružkov scalar entropy solutions with
$L^\infty$ initial data. -/
theorem kruzkov_kato_cone_contraction (hd : 1 ≤ d) (hF : ContDiff ℝ 1 F)
    (hu₀ : MemLp u₀ ∞ volume) (hv₀ : MemLp v₀ ∞ volume)
    (hu : IsKruzkovEntropySolution F u₀ u) (hv : IsKruzkovEntropySolution F v₀ v) :
    KruzkovScalarKatoConeContraction F u₀ v₀ u v :=
  (kruzkov_scalar_conservation_wellPosedness hd hF).2 u₀ v₀ u v hu₀ hv₀ hu hv

private lemma lintegral_enorm_eq_iSup_ball {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hloc : LocallyIntegrable g volume) :
    ∫⁻ x, ‖g x‖ₑ ∂volume =
      ⨆ k : ℕ, ENNReal.ofReal (∫ x in Metric.ball 0 (k + 1 : ℝ), ‖g x‖) := by
  have hiSup : (fun x ↦ ‖g x‖ₑ) = fun x ↦
      ⨆ k : ℕ, Set.indicator (Metric.ball 0 (k + 1 : ℝ)) (fun y ↦ ‖g y‖ₑ) x := by
    ext x
    refine le_antisymm ?_ (iSup_le fun k ↦ Set.indicator_le_self _ _ x)
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    have hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (k + 1 : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    exact (Set.indicator_of_mem hmem (fun y ↦ ‖g y‖ₑ)).symm.trans_le
      (le_iSup (fun m : ℕ ↦ Set.indicator (Metric.ball 0 (m + 1 : ℝ)) (fun y ↦ ‖g y‖ₑ) x) k)
  rw [hiSup, lintegral_iSup' (fun k ↦ hloc.aestronglyMeasurable.eNorm.indicator measurableSet_ball)
    (Filter.Eventually.of_forall fun x i j hij ↦ Set.indicator_le_indicator_of_subset
      (Metric.ball_subset_ball (by linarith [Nat.cast_le (α := ℝ).mpr hij]))
      (fun _ ↦ zero_le) x)]
  congr 1; ext k
  have hi := (hloc.integrableOn_isCompact (ProperSpace.isCompact_closedBall 0 (k + 1 : ℝ))).mono_set
    Metric.ball_subset_closedBall
  rw [lintegral_indicator measurableSet_ball, ← ofReal_integral_norm_eq_lintegral_eNorm hi]

/-- Order monotonicity (comparison principle) for Kružkov scalar entropy solutions: if
$u_0 \le v_0$ a.e. on $\mathbb{R}^d$, then $u(t, \cdot) \le v(t, \cdot)$ a.e. on $\mathbb{R}^d$
for every $t \ge 0$. -/
theorem kruzkov_comparison_ae_le (hd : 1 ≤ d) (hF : ContDiff ℝ 1 F)
    (hu₀ : MemLp u₀ ∞ volume) (hv₀ : MemLp v₀ ∞ volume)
    (hu : IsKruzkovEntropySolution F u₀ u) (hv : IsKruzkovEntropySolution F v₀ v)
    (hle₀ : u₀ ≤ᵐ[volume] v₀) {t : ℝ} (ht : 0 ≤ t) : u t ≤ᵐ[volume] v t := by
  have hkato := kruzkov_kato_cone_contraction hd hF hu₀ hv₀ hu hv
  have hmax0 : (fun x ↦ max (u₀ x - v₀ x) 0) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hle₀] with x hx; exact max_eq_right (sub_nonpos.mpr hx)
  have hloc : LocallyIntegrable (fun x ↦ max (u t x - v t x) 0) volume := fun x ↦ by
    obtain ⟨U, hU, hi⟩ := ((hu.locallyIntegrable ht).sub (hv.locallyIntegrable ht)) x
    exact ⟨U ∩ Metric.ball x 1, Filter.inter_mem hU (Metric.ball_mem_nhds x zero_lt_one),
      Integrable.sup (hi.mono_set Set.inter_subset_left) (integrableOn_const
        ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne)⟩
  have hl0 : ∫⁻ x, ‖max (u t x - v t x) 0‖ₑ ∂volume = 0 := by
    rw [lintegral_enorm_eq_iSup_ball hloc]
    refine le_antisymm (iSup_le fun k ↦ (ENNReal.ofReal_eq_zero.mpr ?_).le) zero_le
    have heq : (fun x ↦ ‖max (u t x - v t x) 0‖) = fun x ↦ max (u t x - v t x) 0 :=
      funext fun x ↦ Real.norm_of_nonneg (le_max_right _ _)
    rw [heq]
    exact (hkato 0 (k + 1) t (by positivity) ht).trans_eq
      ((integral_congr_ae (ae_restrict_of_ae hmax0)).trans (by simp))
  filter_upwards [(lintegral_eq_zero_iff' hloc.aestronglyMeasurable.eNorm).mp hl0] with x hx
  exact sub_nonpos.mp (max_eq_right_iff.mp (eNorm_eq_zero.mp hx))

/-- Almost-everywhere uniqueness of Kružkov entropy solutions for a.e.-equal $L^\infty$ initial
data $u_0 =_{\mathrm{a.e.}} v_0$. -/
theorem kruzkov_ae_eq_of_ae_eq (hd : 1 ≤ d) (hF : ContDiff ℝ 1 F)
    (hu₀ : MemLp u₀ ∞ volume) (hv₀ : MemLp v₀ ∞ volume)
    (hu : IsKruzkovEntropySolution F u₀ u) (hv : IsKruzkovEntropySolution F v₀ v)
    (heq₀ : u₀ =ᵐ[volume] v₀) {t : ℝ} (ht : 0 ≤ t) : u t =ᵐ[volume] v t := by
  have h1 := kruzkov_comparison_ae_le hd hF hu₀ hv₀ hu hv heq₀.le ht
  have h2 := kruzkov_comparison_ae_le hd hF hv₀ hu₀ hv hu heq₀.symm.le ht
  filter_upwards [h1, h2] with x h1x h2x; exact le_antisymm h1x h2x

private lemma ae_abs_le_toReal_eLpNorm_top (hu₀ : MemLp u₀ ∞ volume) :
    ∀ᵐ x ∂volume, |u₀ x| ≤ (eLpNorm u₀ ∞ volume).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := u₀) (μ := volume)] with x hx
  rw [← Real.norm_eq_abs, eLpNorm_exponent_top hu₀.aestronglyMeasurable]
  exact ENNReal.toReal_mono
    (eLpNorm_exponent_top hu₀.aestronglyMeasurable ▸ hu₀.eLpNorm_lt_top.ne)
    (by simpa [eNorm_eq_nnNorm] using hx)

/-- Essential infimum bound $\mathrm{ess\,inf}_{\mathbb{R}^d} u_0 \le u(t, x)$ almost everywhere
at every time slice $t \ge 0$ for Kružkov scalar entropy solutions. -/
theorem kruzkov_essInf_le_ae (hd : 1 ≤ d) (hF : ContDiff ℝ 1 F)
    (hu₀ : MemLp u₀ ∞ volume) (hu : IsKruzkovEntropySolution F u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂volume, essInf u₀ volume ≤ u t x :=
  kruzkov_comparison_ae_le hd hF (memLp_top_const _) hu₀
    (isKruzkovEntropySolution_const F (essInf u₀ volume)) hu
    (ae_essInf_le ⟨-(eLpNorm u₀ ∞ volume).toReal, Filter.eventually_map.mpr
      ((ae_abs_le_toReal_eLpNorm_top hu₀).mono fun _ hx ↦ (abs_le.mp hx).1)⟩) ht

/-- Essential supremum bound $u(t, x) \le \mathrm{ess\,sup}_{\mathbb{R}^d} u_0$ almost everywhere
at every time slice $t \ge 0$ for Kružkov scalar entropy solutions. -/
theorem kruzkov_ae_le_essSup (hd : 1 ≤ d) (hF : ContDiff ℝ 1 F)
    (hu₀ : MemLp u₀ ∞ volume) (hu : IsKruzkovEntropySolution F u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂volume, u t x ≤ essSup u₀ volume :=
  kruzkov_comparison_ae_le hd hF hu₀ (memLp_top_const _) hu
    (isKruzkovEntropySolution_const F (essSup u₀ volume))
    (ae_le_essSup ⟨(eLpNorm u₀ ∞ volume).toReal, Filter.eventually_map.mpr
      ((ae_abs_le_toReal_eLpNorm_top hu₀).mono fun _ hx ↦ (abs_le.mp hx).2)⟩) ht

private lemma ae_prod_of_ae_slices
    (haem : AEMeasurable (Function.uncurry u) (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    {P : ℝ → Prop} (hP : MeasurableSet {r : ℝ | P r})
    (hslice : ∀ t > 0, ∀ᵐ x ∂volume, P (u t x)) :
    ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), P (u p.1 p.2) := by
  have hprod_eq : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = (volume.restrict (Set.Ioi 0)).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  let g := haem.mk (Function.uncurry u)
  have hfg : Function.uncurry u =ᵐ[(volume.restrict (Set.Ioi 0)).prod volume] g :=
    hprod_eq ▸ haem.ae_eq_mk
  have hg_prod : ∀ᵐ p ∂(volume.restrict (Set.Ioi 0)).prod volume, g p ∈ {r | P r} := by
    rw [Measure.ae_prod_iff_ae_ae (hP.preimage haem.measurable_mk)]
    filter_upwards [Measure.ae_ae_of_ae_prod hfg, ae_restrict_mem measurableSet_Ioi] with t hteq ht
    filter_upwards [hteq, hslice t ht] with x hxeq hxp
    have hxp' : P (Function.uncurry u (t, x)) := hxp; rwa [hxeq] at hxp'
  rw [hprod_eq]
  filter_upwards [hfg, hg_prod] with p hp hgp
  have hgp' : P (g p) := hgp; rwa [← hp] at hgp'

/-- Space-time $L^\infty$ lower maximum principle $\mathrm{ess\,inf}_{\mathbb{R}^d} u_0 \le u(t, x)$
almost everywhere on $(0, \infty) \times \mathbb{R}^d$. -/
theorem kruzkov_essInf_le_ae_prod (hd : 1 ≤ d) (hF : ContDiff ℝ 1 F)
    (hu₀ : MemLp u₀ ∞ volume) (hu : IsKruzkovEntropySolution F u₀ u) :
    ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), essInf u₀ volume ≤ u p.1 p.2 :=
  ae_prod_of_ae_slices hu.memLp_top.aestronglyMeasurable.aemeasurable measurableSet_Ici
    fun _ ht ↦ kruzkov_essInf_le_ae hd hF hu₀ hu ht.le

/-- Space-time $L^\infty$ upper maximum principle $u(t, x) \le \mathrm{ess\,sup}_{\mathbb{R}^d} u_0$
almost everywhere on $(0, \infty) \times \mathbb{R}^d$. -/
theorem kruzkov_ae_le_essSup_prod (hd : 1 ≤ d) (hF : ContDiff ℝ 1 F)
    (hu₀ : MemLp u₀ ∞ volume) (hu : IsKruzkovEntropySolution F u₀ u) :
    ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), u p.1 p.2 ≤ essSup u₀ volume :=
  ae_prod_of_ae_slices hu.memLp_top.aestronglyMeasurable.aemeasurable measurableSet_Iic
    fun _ ht ↦ kruzkov_ae_le_essSup hd hF hu₀ hu ht.le

/-- Global $L^1(\mathbb{R}^d)$-contraction $\|u(t) - v(t)\|_{L^1} \le \|u_0 - v_0\|_{L^1}$ for
Kružkov scalar entropy solutions with $L^\infty$ initial data. -/
theorem kruzkov_eLpNorm_sub_le (hd : 1 ≤ d) (hF : ContDiff ℝ 1 F)
    (hu₀ : MemLp u₀ ∞ volume) (hv₀ : MemLp v₀ ∞ volume)
    (hu : IsKruzkovEntropySolution F u₀ u) (hv : IsKruzkovEntropySolution F v₀ v)
    {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (fun x ↦ u t x - v t x) 1 volume ≤ eLpNorm (fun x ↦ u₀ x - v₀ x) 1 volume := by
  by_cases htop : eLpNorm (fun x ↦ u₀ x - v₀ x) 1 volume = (∞ : ℝ≥0∞)
  · rw [htop]; exact le_top
  · have haesm₀ : AEStronglyMeasurable (fun x ↦ u₀ x - v₀ x) volume :=
      hu₀.aestronglyMeasurable.sub hv₀.aestronglyMeasurable
    have hint₀ : Integrable (fun x ↦ u₀ x - v₀ x) volume := ⟨haesm₀, by
      rw [hasFiniteIntegral_iff_eNorm, ← eLpNorm_one_eq_lintegral_eNorm haesm₀]
      exact Ne.lt_top htop⟩
    have hk1 := kruzkov_kato_cone_contraction hd hF hu₀ hv₀ hu hv
    have hk2 := kruzkov_kato_cone_contraction hd hF hv₀ hu₀ hv hu
    have habs : ∀ a b : ℝ, max (a - b) 0 + max (b - a) 0 = ‖a - b‖ := fun a b ↦ by
      rw [Real.norm_eq_abs]; rcases le_total (a - b) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h, zero_add, max_eq_left (by linarith), neg_sub]
      · rw [max_eq_left h, abs_of_nonneg h, max_eq_right (by linarith), add_zero]
    have hloc : LocallyIntegrable (fun x ↦ u t x - v t x) volume :=
      (hu.locallyIntegrable ht).sub (hv.locallyIntegrable ht)
    rw [eLpNorm_one_eq_lintegral_eNorm hloc.aestronglyMeasurable, lintegral_enorm_eq_iSup_ball hloc,
      eLpNorm_one_eq_lintegral_eNorm hint₀.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint₀]
    refine iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_
    have hi_u := ((hu.locallyIntegrable ht).integrableOn_isCompact
      (ProperSpace.isCompact_closedBall 0 (k + 1 : ℝ))).mono_set Metric.ball_subset_closedBall
    have hi_v := ((hv.locallyIntegrable ht).integrableOn_isCompact
      (ProperSpace.isCompact_closedBall 0 (k + 1 : ℝ))).mono_set Metric.ball_subset_closedBall
    have h0b : IntegrableOn (fun _ ↦ (0 : ℝ))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (k + 1 : ℝ)) volume :=
      integrableOn_const measure_ball_lt_top.ne
    let R' := (k + 1 : ℝ) + kruzkovScalarMaxSpeed F u₀ v₀ * t
    have h0R : IntegrableOn (fun _ ↦ (0 : ℝ))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R') volume :=
      integrableOn_const measure_ball_lt_top.ne
    have hq2 := Integrable.sup ((hint₀.neg.integrableOn (s := Metric.ball 0 R')).congr_fun
      (fun _ _ ↦ neg_sub _ _) measurableSet_ball) h0R
    have hk2' := hk2 0 (k + 1) t (by positivity) ht
    rw [kruzkovScalarMaxSpeed_comm F v₀ u₀] at hk2'
    calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (k + 1 : ℝ), ‖u t x - v t x‖
        = (∫ x in Metric.ball 0 (k + 1 : ℝ), max (u t x - v t x) 0) +
            ∫ x in Metric.ball 0 (k + 1 : ℝ), max (v t x - u t x) 0 := by
          simp_rw [← habs]; exact integral_add (Integrable.sup (hi_u.sub hi_v) h0b)
            (Integrable.sup (hi_v.sub hi_u) h0b)
      _ ≤ (∫ x in Metric.ball 0 R', max (u₀ x - v₀ x) 0) +
            ∫ x in Metric.ball 0 R', max (v₀ x - u₀ x) 0 :=
          add_le_add (hk1 0 (k + 1) t (by positivity) ht) hk2'
      _ = ∫ x in Metric.ball 0 R', ‖u₀ x - v₀ x‖ := by
          symm; simp_rw [← habs]; exact integral_add (Integrable.sup hint₀.integrableOn h0R) hq2
      _ ≤ ∫ x, ‖u₀ x - v₀ x‖ :=
          setIntegral_le_integral hint₀.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)

/-- Spatial $\mathrm{TVD}$ shift non-expansion
$\|\tau_h u(t) - u(t)\|_{L^1} \le \|\tau_h u_0 - u_0\|_{L^1}$ for Kružkov entropy solutions. -/
theorem kruzkov_eLpNorm_spatialShift_sub_le (hd : 1 ≤ d) (hF : ContDiff ℝ 1 F)
    (hu₀ : MemLp u₀ ∞ volume) (hu : IsKruzkovEntropySolution F u₀ u)
    (h : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (fun x ↦ spatialShift h (u t) x - u t x) 1 volume ≤
      eLpNorm (fun x ↦ spatialShift h u₀ x - u₀ x) 1 volume :=
  kruzkov_eLpNorm_sub_le hd hF (hu₀.comp_measurePreserving (measurePreserving_sub_right volume h))
    hu₀ (isKruzkovEntropySolution_spatialShift h hu) hu ht

private lemma ae_le_on_ball_of_kato_zero (hu : IsKruzkovEntropySolution F u₀ u)
    (hv : IsKruzkovEntropySolution F v₀ v) (hkato : KruzkovScalarKatoConeContraction F u₀ v₀ u v)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t)
    (hle₀ : u₀ ≤ᵐ[volume.restrict (Metric.ball x₀ (R + kruzkovScalarMaxSpeed F u₀ v₀ * t))] v₀) :
    u t ≤ᵐ[volume.restrict (Metric.ball x₀ R)] v t := by
  have hmax0 : (fun x ↦ max (u₀ x - v₀ x) 0) =ᵐ[volume.restrict
      (Metric.ball x₀ (R + kruzkovScalarMaxSpeed F u₀ v₀ * t))] fun _ ↦ (0 : ℝ) :=
    hle₀.mono fun _ hx ↦ max_eq_right (sub_nonpos.mpr hx)
  have hi_u := ((hu.locallyIntegrable ht).integrableOn_isCompact
    (ProperSpace.isCompact_closedBall x₀ R)).mono_set Metric.ball_subset_closedBall
  have hi_v := ((hv.locallyIntegrable ht).integrableOn_isCompact
    (ProperSpace.isCompact_closedBall x₀ R)).mono_set Metric.ball_subset_closedBall
  have hi_pos : Integrable (fun x ↦ max (u t x - v t x) 0) (volume.restrict (Metric.ball x₀ R)) :=
    Integrable.sup (hi_u.sub hi_v) (integrableOn_const (C := (0 : ℝ)) measure_ball_lt_top.ne)
  have hint_eq : ∫ x in Metric.ball x₀ R, max (u t x - v t x) 0 = 0 :=
    le_antisymm ((hkato x₀ R t hR ht).trans_eq ((integral_congr_ae hmax0).trans (by simp)))
      (integral_nonneg fun _ ↦ le_max_right _ _)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _) hi_pos).mp hint_eq
  filter_upwards [hae0] with x hx; exact sub_nonpos.mp (max_eq_right_iff.mp hx)

/-- Finite speed of propagation (domain of dependence) for Kružkov scalar entropy solutions: if
$u_0 = v_0$ a.e. on $B(x_0, R + M t)$, then $u(t) = v(t)$ a.e. on $B(x_0, R)$, where
$M = \mathrm{kruzkovScalarMaxSpeed}(F, u_0, v_0)$. -/
theorem kruzkov_ae_eq_on_ball_of_ae_eq_on_cone (hd : 1 ≤ d) (hF : ContDiff ℝ 1 F)
    (hu₀ : MemLp u₀ ∞ volume) (hv₀ : MemLp v₀ ∞ volume)
    (hu : IsKruzkovEntropySolution F u₀ u) (hv : IsKruzkovEntropySolution F v₀ v)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t)
    (hcone : u₀ =ᵐ[volume.restrict (Metric.ball x₀ (R + kruzkovScalarMaxSpeed F u₀ v₀ * t))] v₀) :
    u t =ᵐ[volume.restrict (Metric.ball x₀ R)] v t := by
  have h1 := ae_le_on_ball_of_kato_zero hu hv
    (kruzkov_kato_cone_contraction hd hF hu₀ hv₀ hu hv) hR ht hcone.le
  have h2 := ae_le_on_ball_of_kato_zero hv hu
    (kruzkov_kato_cone_contraction hd hF hv₀ hu₀ hv hu) hR ht
    (kruzkovScalarMaxSpeed_comm F v₀ u₀ ▸ hcone.symm.le)
  filter_upwards [h1, h2] with x h1x h2x; exact le_antisymm h1x h2x

end KruzkovWellPosedness

end MeasureTheory
