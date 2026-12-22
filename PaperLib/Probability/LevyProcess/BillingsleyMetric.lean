module

public import PaperLib.Probability.SkorokhodSpace.Cylindrical
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.Probability.SkorokhodSpace.Compactness
import Mathlib.Topology.Order.IntermediateValue

/-!
# Billingsley's Complete Metric and Polishness of $\mathcal{D}[0, 1]$

Defines Billingsley's complete metric $d_{J_1}^\circ$ on `ProbabilityTheory.SkorokhodD01`
($\mathcal{D}[0, 1]$) via log-slope bounds on time changes, constructs the homeomorphic metric
space `ProbabilityTheory.SkorokhodBillingsleyD01`, proves its completeness, deduces separability
and Polishness of `ProbabilityTheory.SkorokhodD01`, and provides concrete distance and sharpness
witnesses.

## Main declarations

- `ProbabilityTheory.HasLogSlopeBound`, `ProbabilityTheory.skorokhodBillingsleyDist`,
  `ProbabilityTheory.SkorokhodBillingsleyD01`,
  `ProbabilityTheory.skorokhodJ1Dist_le_exp_sub_one_billingsley`.
- `ProbabilityTheory.skorokhodBillingsleyEquiv`,
  `ProbabilityTheory.SkorokhodBillingsleyD01.instCompleteSpace`,
  `ProbabilityTheory.separableSpace_skorokhodD01`,
  `ProbabilityTheory.SkorokhodBillingsleyD01.instSecondCountableTopology`,
  `ProbabilityTheory.SkorokhodBillingsleyD01.instPolishSpace`,
  `ProbabilityTheory.polishSpace_skorokhodD01`.
- Witnesses: `ProbabilityTheory.isCadlagOnIcc_indicator_Ici`,
  `ProbabilityTheory.SkorokhodBillingsleyD01.dist_zero_const_one`,
  `ProbabilityTheory.skorokhodBillingsleyDist_indicator_quarter_half`,
  `ProbabilityTheory.not_hasLogSlopeBound_indicator_quarter_half`.

## References

* Fausto Colantoni, *Variance Gamma (non-local) equations*, arXiv:2210.09816 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal ProbabilityTheory Uniformity unitInterval

namespace ProbabilityTheory

/-! ### Log-slope bounds and Billingsley's complete metric -/

section BillingsleyMetric

/-- A time change `lam : TimeChange01` has log-slope bound `c ≥ 0` if
`exp (-c) ≤ (lam t - lam s) / (t - s) ≤ exp c` for all `s < t` in `[0, 1]`. -/
def HasLogSlopeBound (lam : TimeChange01) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ ⦃s t : I⦄, s < t →
    Real.exp (-c) * ((t : ℝ) - (s : ℝ)) ≤ (lam t : ℝ) - (lam s : ℝ) ∧
      (lam t : ℝ) - (lam s : ℝ) ≤ Real.exp c * ((t : ℝ) - (s : ℝ))

/-- Definitional characterization of `HasLogSlopeBound`. -/
lemma hasLogSlopeBound_def (lam : TimeChange01) (c : ℝ) :
    HasLogSlopeBound lam c ↔
      0 ≤ c ∧ ∀ ⦃s t : I⦄, s < t →
        Real.exp (-c) * ((t : ℝ) - (s : ℝ)) ≤ (lam t : ℝ) - (lam s : ℝ) ∧
          (lam t : ℝ) - (lam s : ℝ) ≤ Real.exp c * ((t : ℝ) - (s : ℝ)) := by rfl

/-- Unfolding simp characterization of `HasLogSlopeBound`. -/
@[simp, grind =]
lemma hasLogSlopeBound_iff (lam : TimeChange01) (c : ℝ) :
    HasLogSlopeBound lam c ↔
      0 ≤ c ∧ ∀ ⦃s t : I⦄, s < t →
        Real.exp (-c) * ((t : ℝ) - (s : ℝ)) ≤ (lam t : ℝ) - (lam s : ℝ) ∧
          (lam t : ℝ) - (lam s : ℝ) ≤ Real.exp c * ((t : ℝ) - (s : ℝ)) := by rfl

lemma HasLogSlopeBound.nonneg {lam : TimeChange01} {c : ℝ} (h : HasLogSlopeBound lam c) :
    0 ≤ c := h.1

lemma HasLogSlopeBound.le_sub {lam : TimeChange01} {c : ℝ} (h : HasLogSlopeBound lam c)
    {s t : I} (hst : s < t) :
    Real.exp (-c) * ((t : ℝ) - (s : ℝ)) ≤ (lam t : ℝ) - (lam s : ℝ) := (h.2 hst).1

lemma HasLogSlopeBound.sub_le {lam : TimeChange01} {c : ℝ} (h : HasLogSlopeBound lam c)
    {s t : I} (hst : s < t) :
    (lam t : ℝ) - (lam s : ℝ) ≤ Real.exp c * ((t : ℝ) - (s : ℝ)) := (h.2 hst).2

lemma HasLogSlopeBound.mono {lam : TimeChange01} {c c' : ℝ}
    (h : HasLogSlopeBound lam c) (hcc' : c ≤ c') : HasLogSlopeBound lam c' := by
  refine ⟨h.1.trans hcc', fun s t hst ↦ ?_⟩
  have hts : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
  have ⟨hlo, hhi⟩ := h.2 hst
  refine ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hcc')) hts.le).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcc') hts.le)⟩

lemma hasLogSlopeBound_one : HasLogSlopeBound 1 0 := ⟨le_rfl, fun _ _ _ ↦ by simp⟩

lemma HasLogSlopeBound.inv {lam : TimeChange01} {c : ℝ} (h : HasLogSlopeBound lam c) :
    HasLogSlopeBound lam⁻¹ c := by
  refine ⟨h.1, fun s t hst ↦ ?_⟩
  have huv : lam⁻¹ s < lam⁻¹ t := lam.symm.strictMono hst
  have ⟨hlo, hhi⟩ := h.2 huv
  simp only [TimeChange01.apply_inv_apply] at hlo hhi
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hhi (Real.exp_pos (-c)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
  · have := mul_le_mul_of_nonneg_left hlo (Real.exp_pos c).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this

lemma HasLogSlopeBound.mul {lam₁ lam₂ : TimeChange01} {c₁ c₂ : ℝ}
    (h₁ : HasLogSlopeBound lam₁ c₁) (h₂ : HasLogSlopeBound lam₂ c₂) :
    HasLogSlopeBound (lam₁ * lam₂) (c₁ + c₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun s t hst ↦ ?_⟩
  have ⟨h2lo, h2hi⟩ := h₂.2 hst
  have ⟨h1lo, h1hi⟩ := h₁.2 (lam₂.strictMono hst)
  simp only [TimeChange01.mul_apply]
  refine ⟨?_, ?_⟩
  · calc Real.exp (-(c₁ + c₂)) * ((t : ℝ) - (s : ℝ))
      _ = Real.exp (-c₁) * (Real.exp (-c₂) * ((t : ℝ) - (s : ℝ))) := by
          rw [neg_add, Real.exp_add, mul_assoc]
      _ ≤ Real.exp (-c₁) * ((lam₂ t : ℝ) - (lam₂ s : ℝ)) :=
          mul_le_mul_of_nonneg_left h2lo (Real.exp_pos _).le
      _ ≤ (lam₁ (lam₂ t) : ℝ) - (lam₁ (lam₂ s) : ℝ) := h1lo
  · calc (lam₁ (lam₂ t) : ℝ) - (lam₁ (lam₂ s) : ℝ)
      _ ≤ Real.exp c₁ * ((lam₂ t : ℝ) - (lam₂ s : ℝ)) := h1hi
      _ ≤ Real.exp c₁ * (Real.exp c₂ * ((t : ℝ) - (s : ℝ))) :=
          mul_le_mul_of_nonneg_left h2hi (Real.exp_pos _).le
      _ = Real.exp (c₁ + c₂) * ((t : ℝ) - (s : ℝ)) := by rw [Real.exp_add, mul_assoc]

/-- Uniform displacement bound `|lam t - t| ≤ exp c - 1` from `HasLogSlopeBound lam c`. -/
lemma HasLogSlopeBound.abs_sub_le {lam : TimeChange01} {c : ℝ}
    (h : HasLogSlopeBound lam c) (t : I) :
    |(lam t : ℝ) - (t : ℝ)| ≤ Real.exp c - 1 := by
  have hexp_ge : 1 ≤ Real.exp c := Real.one_le_exp h.1
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with h0 | hpos
  · rw [← h0, TimeChange01.map_zero, sub_self, abs_zero]; linarith
  · have ⟨hlo, hhi⟩ := h.2 hpos
    simp only [TimeChange01.map_zero, Set.Icc.coe_zero, sub_zero] at hlo hhi
    have hupper : (lam t : ℝ) - (t : ℝ) ≤ Real.exp c - 1 :=
      (by linarith : (lam t : ℝ) - (t : ℝ) ≤ (Real.exp c - 1) * (t : ℝ)).trans
        (mul_le_of_le_one_right (sub_nonneg.mpr hexp_ge) t.property.2)
    have hlower : (t : ℝ) - (lam t : ℝ) ≤ Real.exp c - 1 := by
      have hle1 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.1)
      have h1_sub : 1 - Real.exp (-c) = Real.exp (-c) * (Real.exp c - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hprod : (1 - Real.exp (-c)) * (t : ℝ) ≤ Real.exp c - 1 :=
        (mul_le_of_le_one_right (sub_nonneg.mpr hle1) t.property.2).trans
          (by rw [h1_sub]; exact mul_le_of_le_one_left (sub_nonneg.mpr hexp_ge) hle1)
      linarith
    exact abs_sub_le_iff.mpr ⟨hupper, hlower⟩

/-- A time change with log-slope bound `c` is `exp c`-Lipschitz on `[0, 1]`. -/
lemma HasLogSlopeBound.lipschitzWith {lam : TimeChange01} {c : ℝ}
    (h : HasLogSlopeBound lam c) :
    LipschitzWith ⟨Real.exp c, (Real.exp_pos c).le⟩ lam := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun s t ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]; exact this t s (le_of_not_ge hst)
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (show (lam s : ℝ) ≤ lam t from lam.monotone hlt.le)),
      Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hlt.le))]
    exact (h.2 hlt).2

/-- Billingsley's complete metric $d_{J_1}^\circ$ on $\mathcal{D}[0, 1]$, defined using log-slope
bounds on time changes. -/
def skorokhodBillingsleyDist (f g : SkorokhodD01) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∃ lam : TimeChange01, HasLogSlopeBound lam c ∧
    ∀ t : I, |f (lam t) - g t| ≤ c}

lemma skorokhodBillingsleyDist_def (f g : SkorokhodD01) :
    skorokhodBillingsleyDist f g =
      sInf {c : ℝ | 0 ≤ c ∧ ∃ lam : TimeChange01, HasLogSlopeBound lam c ∧
        ∀ t : I, |f (lam t) - g t| ≤ c} := by rfl

private lemma skorokhodBillingsleySet_nonempty (f g : SkorokhodD01) :
    {c : ℝ | 0 ≤ c ∧ ∃ lam : TimeChange01, HasLogSlopeBound lam c ∧
      ∀ t : I, |f (lam t) - g t| ≤ c}.Nonempty := by
  refine ⟨supAbsFunctional f + supAbsFunctional g,
    add_nonneg (supAbsFunctional_nonneg f) (supAbsFunctional_nonneg g), 1,
    hasLogSlopeBound_one.mono
      (add_nonneg (supAbsFunctional_nonneg f) (supAbsFunctional_nonneg g)), fun t ↦ ?_⟩
  rw [TimeChange01.one_apply]
  exact (abs_sub (f t) (g t)).trans
    (add_le_add (abs_apply_le_supAbsFunctional f t) (abs_apply_le_supAbsFunctional g t))

lemma skorokhodBillingsleyDist_nonneg (f g : SkorokhodD01) :
    0 ≤ skorokhodBillingsleyDist f g := Real.sInf_nonneg fun _ hc ↦ hc.1

@[simp]
lemma skorokhodBillingsleyDist_self (f : SkorokhodD01) :
    skorokhodBillingsleyDist f f = 0 :=
  le_antisymm
    (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, 1, hasLogSlopeBound_one, fun t ↦ by simp⟩)
    (skorokhodBillingsleyDist_nonneg f f)

lemma skorokhodBillingsleyDist_comm (f g : SkorokhodD01) :
    skorokhodBillingsleyDist f g = skorokhodBillingsleyDist g f := by
  rw [skorokhodBillingsleyDist_def, skorokhodBillingsleyDist_def]; congr 1; ext c
  constructor <;> rintro ⟨hc0, lam, hlam, hval⟩ <;> refine ⟨hc0, lam⁻¹, hlam.inv, fun t ↦ ?_⟩ <;>
    simpa [abs_sub_comm] using hval (lam⁻¹ t)

lemma skorokhodBillingsleyDist_triangle (f g h : SkorokhodD01) :
    skorokhodBillingsleyDist f h ≤
      skorokhodBillingsleyDist f g + skorokhodBillingsleyDist g h := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases exists_lt_of_csInf_lt (skorokhodBillingsleySet_nonempty f g)
      (lt_add_of_pos_right (skorokhodBillingsleyDist f g) (half_pos hε)) with
    ⟨c₁, ⟨hc₁, lam₁, hlam₁, hval₁⟩, hc₁_lt⟩
  rcases exists_lt_of_csInf_lt (skorokhodBillingsleySet_nonempty g h)
      (lt_add_of_pos_right (skorokhodBillingsleyDist g h) (half_pos hε)) with
    ⟨c₂, ⟨hc₂, lam₂, hlam₂, hval₂⟩, hc₂_lt⟩
  have hle : skorokhodBillingsleyDist f h ≤ c₁ + c₂ :=
    csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨add_nonneg hc₁ hc₂, lam₁ * lam₂, hlam₁.mul hlam₂, fun t ↦
      (abs_sub_le (f (lam₁ (lam₂ t))) (g (lam₂ t)) (h t)).trans
        (add_le_add (hval₁ (lam₂ t)) (hval₂ t))⟩
  linarith

lemma skorokhodBillingsleyDist_le {f g : SkorokhodD01} {c : ℝ} {lam : TimeChange01}
    (hc : 0 ≤ c) (hlam : HasLogSlopeBound lam c) (hval : ∀ t : I, |f (lam t) - g t| ≤ c) :
    skorokhodBillingsleyDist f g ≤ c :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hc, lam, hlam, hval⟩

lemma skorokhodBillingsleyDist_le_sup_abs {f g : SkorokhodD01} {c : ℝ} (hc : 0 ≤ c)
    (hval : ∀ t : I, |f t - g t| ≤ c) : skorokhodBillingsleyDist f g ≤ c :=
  skorokhodBillingsleyDist_le hc (hasLogSlopeBound_one.mono hc) fun t ↦ by simpa using hval t

lemma exists_timeChange01_hasLogSlopeBound_lt {f g : SkorokhodD01} {r : ℝ}
    (h : skorokhodBillingsleyDist f g < r) :
    ∃ c < r, ∃ lam : TimeChange01, HasLogSlopeBound lam c ∧ ∀ t : I, |f (lam t) - g t| ≤ c := by
  rcases exists_lt_of_csInf_lt (skorokhodBillingsleySet_nonempty f g) h with
    ⟨c, ⟨_, lam, hlam, hval⟩, hcr⟩
  exact ⟨c, hcr, lam, hlam, hval⟩

lemma abs_apply_zero_sub_le_skorokhodBillingsleyDist (f g : SkorokhodD01) :
    |f 0 - g 0| ≤ skorokhodBillingsleyDist f g :=
  le_csInf (skorokhodBillingsleySet_nonempty f g) fun _ ⟨_, _, _, hval⟩ ↦ by simpa using hval 0

lemma abs_apply_one_sub_le_skorokhodBillingsleyDist (f g : SkorokhodD01) :
    |f 1 - g 1| ≤ skorokhodBillingsleyDist f g :=
  le_csInf (skorokhodBillingsleySet_nonempty f g) fun _ ⟨_, _, _, hval⟩ ↦ by simpa using hval 1

/-- Comparison bound `d_{J_1}(f, g) ≤ exp(d_{J_1}^\circ(f, g)) - 1`. -/
lemma skorokhodJ1Dist_le_exp_sub_one_billingsley (f g : SkorokhodD01) :
    skorokhodJ1Dist f g ≤ Real.exp (skorokhodBillingsleyDist f g) - 1 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have htend : Tendsto (fun c : ℝ ↦ Real.exp c - 1) (𝓝 (skorokhodBillingsleyDist f g))
      (𝓝 (Real.exp (skorokhodBillingsleyDist f g) - 1)) :=
    (Real.continuous_exp.sub continuous_const).continuousAt.tendsto
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
  rcases exists_lt_of_csInf_lt (skorokhodBillingsleySet_nonempty f g)
      (lt_add_of_pos_right (skorokhodBillingsleyDist f g) hδ) with
    ⟨c, ⟨hc0, lam, hlam, hval⟩, hc_lt⟩
  have hj1_le : skorokhodJ1Dist f g ≤ Real.exp c - 1 :=
    (skorokhodJ1Dist_le_cost f g lam).trans (skorokhodJ1Cost_le (fun t ↦ hlam.abs_sub_le t)
      fun t ↦ (hval t).trans (by linarith [Real.add_one_le_exp c]))
  have hc_ge : skorokhodBillingsleyDist f g ≤ c := skorokhodBillingsleyDist_le hc0 hlam hval
  have hball := hδ_lt (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc_ge)]; linarith)
  rw [Real.dist_eq] at hball
  linarith [(abs_lt.mp hball).2]

lemma eq_of_skorokhodBillingsleyDist_eq_zero {f g : SkorokhodD01}
    (h : skorokhodBillingsleyDist f g = 0) : f = g := by
  have hj1 := skorokhodJ1Dist_le_exp_sub_one_billingsley f g
  rw [h, Real.exp_zero, sub_self] at hj1
  exact eq_of_skorokhodJ1Dist_eq_zero (le_antisymm hj1 (skorokhodJ1Dist_nonneg f g))

@[simp, grind =]
lemma skorokhodBillingsleyDist_eq_zero_iff {f g : SkorokhodD01} :
    skorokhodBillingsleyDist f g = 0 ↔ f = g :=
  ⟨eq_of_skorokhodBillingsleyDist_eq_zero,
    fun h ↦ by subst h; exact skorokhodBillingsleyDist_self f⟩

/-- Copy of `SkorokhodD01` equipped with Billingsley's complete metric `skorokhodBillingsleyDist`.
-/
@[ext]
structure SkorokhodBillingsleyD01 where
  /-- Underlying càdlàg function in `SkorokhodD01`. -/
  toSkorokhodD01 : SkorokhodD01

namespace SkorokhodBillingsleyD01

/-- Canonical map from `SkorokhodD01` into `SkorokhodBillingsleyD01`. -/
def ofSkorokhodD01 (f : SkorokhodD01) : SkorokhodBillingsleyD01 := ⟨f⟩

@[simp, grind =]
lemma toSkorokhodD01_ofSkorokhodD01 (f : SkorokhodD01) :
    (ofSkorokhodD01 f).toSkorokhodD01 = f := by rfl

@[simp, grind =]
lemma ofSkorokhodD01_toSkorokhodD01 (x : SkorokhodBillingsleyD01) :
    ofSkorokhodD01 x.toSkorokhodD01 = x := by rfl

lemma ofSkorokhodD01_injective : Function.Injective ofSkorokhodD01 :=
  fun _ _ h ↦ congrArg toSkorokhodD01 h

@[simp]
lemma ofSkorokhodD01_inj {f g : SkorokhodD01} :
    ofSkorokhodD01 f = ofSkorokhodD01 g ↔ f = g := ofSkorokhodD01_injective.eq_iff

instance instInhabited : Inhabited SkorokhodBillingsleyD01 := ⟨ofSkorokhodD01 0⟩

instance instNontrivial : Nontrivial SkorokhodBillingsleyD01 :=
  ⟨ofSkorokhodD01 0, ofSkorokhodD01 (SkorokhodD01.const 1), by simp [SkorokhodD01.ext_iff]⟩

/-- Metric space structure on `SkorokhodBillingsleyD01` induced by `skorokhodBillingsleyDist`. -/
instance instMetricSpace : MetricSpace SkorokhodBillingsleyD01 where
  dist x y := skorokhodBillingsleyDist x.toSkorokhodD01 y.toSkorokhodD01
  dist_self x := skorokhodBillingsleyDist_self x.toSkorokhodD01
  dist_comm x y := skorokhodBillingsleyDist_comm x.toSkorokhodD01 y.toSkorokhodD01
  dist_triangle x y z :=
    skorokhodBillingsleyDist_triangle x.toSkorokhodD01 y.toSkorokhodD01 z.toSkorokhodD01
  eq_of_dist_eq_zero {x y} h :=
    SkorokhodBillingsleyD01.ext (eq_of_skorokhodBillingsleyDist_eq_zero h)

@[simp, grind =]
lemma dist_eq (x y : SkorokhodBillingsleyD01) :
    dist x y = skorokhodBillingsleyDist x.toSkorokhodD01 y.toSkorokhodD01 := by rfl

end SkorokhodBillingsleyD01

/-! ### Piecewise-linear log-slope helpers and homeomorphism to `SkorokhodD01` -/

private lemma fin_sum_succ_sub_castSucc {k : ℕ} (F : Fin (k + 2) → ℝ) :
    ∑ j : Fin (k + 1), (F j.succ - F j.castSucc) = F (Fin.last (k + 1)) - F 0 := by
  induction k with
  | zero => simp [Fin.last]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [ih (fun i ↦ F i.castSucc)]; simp [Fin.last]

private def pwLinMap {k : ℕ} (s t : Fin (k + 2) → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (k + 1), (t j.succ - t j.castSucc) / (s j.succ - s j.castSucc) *
    (max (s j.castSucc) (min (s j.succ) x) - s j.castSucc)

private lemma max_min_sub_eq_min_sub {a b x : ℝ} (hab : a ≤ b) :
    max a (min b x) - a = min b x - min a x := by
  rcases le_total x a with hxa | hax
  · rw [min_eq_right (hxa.trans hab), max_eq_left hxa, min_eq_right hxa, sub_self, sub_self]
  · rcases le_total x b with hxb | hbx
    · rw [min_eq_right hxb, max_eq_right hax, min_eq_left hax]
    · rw [min_eq_left hbx, max_eq_right hab, min_eq_left hax]

private lemma sum_piece_increment_eq {k : ℕ} {s : Fin (k + 2) → ℝ} (hs : StrictMono s)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) {x : ℝ} (hx : x ∈ I) :
    ∑ j : Fin (k + 1), (max (s j.castSucc) (min (s j.succ) x) - s j.castSucc) = x := by
  have hcongr : ∀ j : Fin (k + 1),
      max (s j.castSucc) (min (s j.succ) x) - s j.castSucc =
        min (s j.succ) x - min (s j.castSucc) x :=
    fun j ↦ max_min_sub_eq_min_sub (hs.monotone (Fin.castSucc_le_succ j))
  simp_rw [hcongr]
  rw [fin_sum_succ_sub_castSucc (fun i ↦ min (s i) x), hs0, hs1, min_eq_right hx.2,
    min_eq_left hx.1, sub_zero]

private lemma pwLinMap_slope_bounds {k : ℕ} {s t : Fin (k + 2) → ℝ}
    (hs : StrictMono s) (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1)
    {a b : ℝ} (hslope : ∀ j : Fin (k + 1),
      a ≤ (t j.succ - t j.castSucc) / (s j.succ - s j.castSucc) ∧
      (t j.succ - t j.castSucc) / (s j.succ - s j.castSucc) ≤ b) {x y : I} (hxy : x ≤ y) :
    a * ((y : ℝ) - (x : ℝ)) ≤ pwLinMap s t y - pwLinMap s t x ∧
      pwLinMap s t y - pwLinMap s t x ≤ b * ((y : ℝ) - (x : ℝ)) := by
  let Δ : Fin (k + 1) → ℝ := fun j ↦
    (max (s j.castSucc) (min (s j.succ) (y : ℝ)) - s j.castSucc) -
      (max (s j.castSucc) (min (s j.succ) (x : ℝ)) - s j.castSucc)
  have hΔ_nn : ∀ j, 0 ≤ Δ j := fun j ↦ by
    dsimp only [Δ]
    linarith [max_le_max (le_refl (s j.castSucc)) (min_le_min (le_refl (s j.succ)) hxy)]
  have hΔ_sum : ∑ j : Fin (k + 1), Δ j = (y : ℝ) - (x : ℝ) := by
    simp only [Δ, Finset.sum_sub_distrib, sum_piece_increment_eq hs hs0 hs1 y.property,
      sum_piece_increment_eq hs hs0 hs1 x.property]
  have hdiff : pwLinMap s t y - pwLinMap s t x =
      ∑ j : Fin (k + 1), (t j.succ - t j.castSucc) / (s j.succ - s j.castSucc) * Δ j := by
    simp only [pwLinMap, Δ, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff, ← hΔ_sum, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hslope j).1 (hΔ_nn j),
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hslope j).2 (hΔ_nn j)⟩

private lemma pwLinMap_apply_node {k : ℕ} {s t : Fin (k + 2) → ℝ} (hs : StrictMono s)
    (ht0 : t 0 = 0) (i : Fin (k + 2)) : pwLinMap s t (s i) = t i := by
  have hle : ∀ j : Fin (k + 1), j.succ ≤ i →
      (t j.succ - t j.castSucc) / (s j.succ - s j.castSucc) *
        (max (s j.castSucc) (min (s j.succ) (s i)) - s j.castSucc) = t j.succ - t j.castSucc :=
    fun j hj ↦ by
      rw [min_eq_left (hs.monotone hj), max_eq_right (hs.monotone (Fin.castSucc_le_succ j)),
        div_mul_cancel₀ _ (sub_ne_zero.mpr (hs j.castSucc_lt_succ).ne')]
  have hge : ∀ j : Fin (k + 1), i ≤ j.castSucc →
      (t j.succ - t j.castSucc) / (s j.succ - s j.castSucc) *
        (max (s j.castSucc) (min (s j.succ) (s i)) - s j.castSucc) = 0 := fun j hj ↦ by
    rw [min_eq_right (hs.monotone (hj.trans (Fin.castSucc_le_succ j))),
      max_eq_left (hs.monotone hj), sub_self, mul_zero]
  let F : Fin (k + 2) → ℝ := fun r ↦ if r ≤ i then t r else t i
  have hterms : ∀ j : Fin (k + 1),
      (t j.succ - t j.castSucc) / (s j.succ - s j.castSucc) *
        (max (s j.castSucc) (min (s j.succ) (s i)) - s j.castSucc) = F j.succ - F j.castSucc := by
    intro j; dsimp only [F]
    by_cases hj : j.succ ≤ i
    · simp only [hj, (Fin.castSucc_le_succ j).trans hj, ↓reduceIte]; exact hle j hj
    · have hij : i ≤ j.castSucc := Fin.le_castSucc_iff.mpr (lt_of_not_ge hj)
      simp only [hj, ↓reduceIte]
      by_cases hij_lt : i < j.castSucc
      · simp only [not_le.mpr hij_lt, ↓reduceIte, sub_self]; exact hge j hij
      · have heq : j.castSucc = i := le_antisymm (not_lt.mp hij_lt) hij
        rw [hge j hij, heq]; simp
  change (∑ j : Fin (k + 1), _) = t i
  rw [Finset.sum_congr rfl fun j _ ↦ hterms j, fin_sum_succ_sub_castSucc F]
  by_cases hi : i = Fin.last (k + 1) <;> simp [F, ht0, hi]

private def timeChangeOfContinuousStrictMono (φ : I → ℝ) (hmem : ∀ t : I, φ t ∈ I)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) (hmono : StrictMono φ) (hcont : Continuous φ) :
    TimeChange01 := by
  let f : I → I := fun t ↦ ⟨φ t, hmem t⟩
  have hf_mono : StrictMono f := fun _ _ h ↦ hmono h
  have hf_surj : Function.Surjective f := fun y ↦ by
    have hy : y.val ∈ Icc (φ 0) (φ 1) := by rw [h0, h1]; exact y.property
    rcases intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) hcont.continuousOn hy with
      ⟨x, _, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨(hf_mono.orderIsoOfSurjective f hf_surj).toHomeomorph, hf_mono⟩

private lemma timeChangeOfContinuousStrictMono_apply (φ : I → ℝ) (hmem : ∀ t : I, φ t ∈ I)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) (hmono : StrictMono φ) (hcont : Continuous φ) (t : I) :
    (timeChangeOfContinuousStrictMono φ hmem h0 h1 hmono hcont t : ℝ) = φ t := by rfl

private def pwLinTimeChange {k : ℕ} {s t : Fin (k + 2) → ℝ} (hs : StrictMono s)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (ht : StrictMono t) (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (k + 1)) = 1) : TimeChange01 := by
  let f : Fin (k + 1) → ℝ := fun j ↦ (t j.succ - t j.castSucc) / (s j.succ - s j.castSucc)
  let a : ℝ := Finset.univ.inf' Finset.univ_nonempty f
  let b : ℝ := Finset.univ.sup' Finset.univ_nonempty f
  have ha_pos : 0 < a := (Finset.lt_inf'_iff _).mpr fun j _ ↦
    div_pos (sub_pos.mpr (ht j.castSucc_lt_succ)) (sub_pos.mpr (hs j.castSucc_lt_succ))
  have hslope : ∀ j, a ≤ f j ∧ f j ≤ b :=
    fun j ↦ ⟨Finset.inf'_le f (Finset.mem_univ j), Finset.le_sup' f (Finset.mem_univ j)⟩
  have h0 : pwLinMap s t (0 : I) = 0 := by simpa [hs0, ht0] using pwLinMap_apply_node hs ht0 0
  have h1 : pwLinMap s t (1 : I) = 1 := by
    simpa [hs1, ht1] using pwLinMap_apply_node hs ht0 (Fin.last (k + 1))
  have hmono : StrictMono (fun x : I ↦ pwLinMap s t x) := fun x y hxy ↦ by
    have hlo := (pwLinMap_slope_bounds hs hs0 hs1 hslope hxy.le).1
    have hpos : 0 < a * ((y : ℝ) - (x : ℝ)) := mul_pos ha_pos (sub_pos.mpr hxy)
    linarith
  have hmem : ∀ x : I, pwLinMap s t x ∈ I := fun x ↦
    ⟨h0 ▸ hmono.monotone (unitInterval.nonneg' (t := x)),
      h1 ▸ hmono.monotone (unitInterval.le_one' (t := x))⟩
  have hcont : Continuous (fun x : I ↦ pwLinMap s t x) := by
    classical
    change Continuous fun x : I ↦ ∑ j ∈ (Finset.univ : Finset (Fin (k + 1))), _
    induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction with
    | empty => simp [continuous_const]
    | @insert j S hjS ih =>
      simp only [Finset.sum_insert hjS]
      exact (continuous_const.mul ((continuous_const.max
        (continuous_const.min continuous_subtypeVal)).sub continuous_const)).add ih
  exact timeChangeOfContinuousStrictMono (fun x : I ↦ pwLinMap s t x) hmem h0 h1 hmono hcont

private lemma pwLinTimeChange_apply {k : ℕ} {s t : Fin (k + 2) → ℝ} (hs : StrictMono s)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (ht : StrictMono t) (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (k + 1)) = 1) (x : I) :
    (pwLinTimeChange hs hs0 hs1 ht ht0 ht1 x : ℝ) = pwLinMap s t x := by
  unfold pwLinTimeChange
  exact timeChangeOfContinuousStrictMono_apply _ _ _ _ _ _ x

private lemma pwLinTimeChange_apply_node {k : ℕ} {s t : Fin (k + 2) → ℝ} (hs : StrictMono s)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (ht : StrictMono t) (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (k + 1)) = 1) (sI tI : Fin (k + 2) → I)
    (hsI : ∀ i, (sI i : ℝ) = s i) (htI : ∀ i, (tI i : ℝ) = t i) (i : Fin (k + 2)) :
    pwLinTimeChange hs hs0 hs1 ht ht0 ht1 (sI i) = tI i := by
  ext; rw [pwLinTimeChange_apply, hsI i, pwLinMap_apply_node hs ht0 i, htI i]

private lemma pwLinTimeChange_hasLogSlopeBound {k : ℕ} {s t : Fin (k + 2) → ℝ}
    (hs : StrictMono s) (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1)
    (ht : StrictMono t) (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) {c : ℝ} (hc : 0 ≤ c)
    (hslope : ∀ j : Fin (k + 1),
      Real.exp (-c) ≤ (t j.succ - t j.castSucc) / (s j.succ - s j.castSucc) ∧
      (t j.succ - t j.castSucc) / (s j.succ - s j.castSucc) ≤ Real.exp c) :
    HasLogSlopeBound (pwLinTimeChange hs hs0 hs1 ht ht0 ht1) c := by
  refine ⟨hc, fun _ _ hxy ↦ ?_⟩
  simp_rw [pwLinTimeChange_apply]
  exact pwLinMap_slope_bounds hs hs0 hs1 hslope hxy.le

/-- Homeomorphism between `(SkorokhodBillingsleyD01, d_{J_1}^\circ)` and
`(SkorokhodD01, d_{J_1})`. -/
def skorokhodBillingsleyEquiv : SkorokhodBillingsleyD01 ≃ₜ SkorokhodD01 where
  toFun := SkorokhodBillingsleyD01.toSkorokhodD01
  invFun := SkorokhodBillingsleyD01.ofSkorokhodD01
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Metric.continuous_iff.mpr fun f ε hε ↦
    ⟨Real.log (1 + ε), Real.log_pos (by linarith), fun g hdist ↦
      (skorokhodJ1Dist_le_exp_sub_one_billingsley g.toSkorokhodD01 f.toSkorokhodD01).trans_lt (by
        have hexp : Real.exp (dist g f) < 1 + ε := by
          rw [← Real.exp_log (by linarith : 0 < 1 + ε)]
          exact Real.exp_lt_exp.mpr hdist
        rw [SkorokhodBillingsleyD01.dist_eq] at hexp; linarith)⟩
  continuous_invFun := Metric.continuous_iff.mpr fun f ε hε ↦ by
    rcases SkorokhodD01.exists_osc_partition f (by linarith : 0 < ε / 4) with
      ⟨k, t, ht0, ht1, ht_mono, ht_osc⟩
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty
      fun j : Fin (k + 1) ↦ (t j.succ : ℝ) - (t j.castSucc : ℝ)
    have hm_pos : 0 < m :=
      (Finset.lt_inf'_iff _).mpr fun j _ ↦ sub_pos.mpr (ht_mono j.castSucc_lt_succ)
    let η : ℝ := min (1 - Real.exp (-(ε / 2))) (Real.exp (ε / 2) - 1)
    have hη_pos : 0 < η := lt_min (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
    have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by linarith [Real.exp_pos (-(ε / 2))])
    let δ : ℝ := min (ε / 4) (η * m / 3)
    refine ⟨δ, lt_min (by linarith) (by positivity), fun g hgf ↦ ?_⟩
    have hfg_j1 : skorokhodJ1Dist f g < δ := by
      simpa [SkorokhodD01.dist_eq, skorokhodJ1Dist_comm] using hgf
    rcases exists_timeChange01_skorokhodJ1Cost_lt hfg_j1 with ⟨lam, hlam⟩
    let sI : Fin (k + 2) → I := fun i ↦ lam⁻¹ (t i)
    have hs_mono : StrictMono (fun i ↦ (sI i : ℝ)) := fun _ _ h ↦ lam.symm.strictMono (ht_mono h)
    have ht_mono' : StrictMono (fun i ↦ (t i : ℝ)) := fun _ _ hij ↦ ht_mono hij
    have hs0 : (sI 0 : ℝ) = 0 := by simp [sI, ht0]
    have hs1 : (sI (Fin.last (k + 1)) : ℝ) = 1 := by simp [sI, ht1]
    have ht0' : (t 0 : ℝ) = 0 := by simp [ht0]
    have ht1' : (t (Fin.last (k + 1)) : ℝ) = 1 := by simp [ht1]
    let mu : TimeChange01 := pwLinTimeChange hs_mono hs0 hs1 ht_mono' ht0' ht1'
    have hdt : ∀ i, |(sI i : ℝ) - (t i : ℝ)| < δ := fun i ↦
      ((abs_sub_le_timeChangeDist lam⁻¹ (t i)).trans_eq (timeChangeDist_inv lam)).trans_lt
        ((timeChangeDist_le_skorokhodJ1Cost f g lam).trans_lt hlam)
    have hmu_bound : HasLogSlopeBound mu (ε / 2) := by
      refine pwLinTimeChange_hasLogSlopeBound hs_mono hs0 hs1 ht_mono' ht0' ht1'
        (by linarith) fun j ↦ ?_
      have hmj : m ≤ (t j.succ : ℝ) - (t j.castSucc : ℝ) := Finset.inf'_le _ (Finset.mem_univ j)
      have h2δ : 2 * δ ≤ η * ((t j.succ : ℝ) - (t j.castSucc : ℝ)) := by
        have hδ2 : δ ≤ η * m / 3 := min_le_right _ _; nlinarith
      have hdt_j := abs_lt.mp (hdt j.castSucc)
      have hdt_j1 := abs_lt.mp (hdt j.succ)
      have hnum_pos : 0 < (t j.succ : ℝ) - (t j.castSucc : ℝ) :=
        sub_pos.mpr (ht_mono j.castSucc_lt_succ)
      have hden_pos : 0 < (sI j.succ : ℝ) - (sI j.castSucc : ℝ) :=
        sub_pos.mpr (hs_mono j.castSucc_lt_succ)
      have hlo_den : (1 - η) * ((t j.succ : ℝ) - (t j.castSucc : ℝ)) ≤
          (sI j.succ : ℝ) - (sI j.castSucc : ℝ) := by linarith
      have hhi_den : (sI j.succ : ℝ) - (sI j.castSucc : ℝ) ≤
          (1 + η) * ((t j.succ : ℝ) - (t j.castSucc : ℝ)) := by linarith
      have h1_η_ge : Real.exp (-(ε / 2)) ≤ 1 - η := by
        linarith [min_le_left (1 - Real.exp (-(ε / 2))) (Real.exp (ε / 2) - 1)]
      have h1_p_le : 1 + η ≤ Real.exp (ε / 2) := by
        linarith [min_le_right (1 - Real.exp (-(ε / 2))) (Real.exp (ε / 2) - 1)]
      refine ⟨?_, ?_⟩
      · calc Real.exp (-(ε / 2)) = (Real.exp (ε / 2))⁻¹ := Real.exp_neg (ε / 2)
          _ ≤ (1 + η)⁻¹ := inv_anti₀ (by linarith) h1_p_le
          _ = ((t j.succ : ℝ) - (t j.castSucc : ℝ)) /
                ((1 + η) * ((t j.succ : ℝ) - (t j.castSucc : ℝ))) := by field_simp [hnum_pos.ne']
          _ ≤ ((t j.succ : ℝ) - (t j.castSucc : ℝ)) / ((sI j.succ : ℝ) - (sI j.castSucc : ℝ)) :=
              div_le_div_of_nonneg_left hnum_pos.le hden_pos hhi_den
      · calc ((t j.succ : ℝ) - (t j.castSucc : ℝ)) / ((sI j.succ : ℝ) - (sI j.castSucc : ℝ))
          _ ≤ ((t j.succ : ℝ) - (t j.castSucc : ℝ)) /
                ((1 - η) * ((t j.succ : ℝ) - (t j.castSucc : ℝ))) :=
              div_le_div_of_nonneg_left hnum_pos.le
                (mul_pos (sub_pos.mpr hη_lt1) hnum_pos) hlo_den
          _ = (1 - η)⁻¹ := by field_simp [hnum_pos.ne']
          _ ≤ (Real.exp (-(ε / 2)))⁻¹ := inv_anti₀ (Real.exp_pos _) h1_η_ge
          _ = Real.exp (ε / 2) := by rw [← Real.exp_neg, neg_neg]
    have hval_bound : ∀ x : I, |f (mu x) - g x| ≤ ε / 2 := fun x ↦ by
      have hfg_x : |f (lam x) - g x| < δ :=
        (abs_apply_sub_le_skorokhodJ1Cost f g lam x).trans_lt hlam
      have hδ_le : δ ≤ ε / 4 := min_le_left _ _
      have hf_diff : |f (mu x) - f (lam x)| ≤ ε / 4 := by
        rcases eq_or_lt_of_le (unitInterval.le_one' (t := x)) with rfl | hx1
        · simp [mu.map_one, lam.map_one]; linarith
        · classical
          let S := Finset.univ.filter fun i : Fin (k + 2) ↦ sI i ≤ x
          have hSne : S.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [sI, ht0]⟩⟩
          let m₀ := S.max' hSne
          have hm₀_le : sI m₀ ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
          have hm₀_lt : m₀ < Fin.last (k + 1) := by
            by_contra! hge
            have hm1 : sI m₀ = 1 := by rw [le_antisymm (Fin.le_last m₀) hge]; simp [sI, ht1]
            exact absurd (hm1 ▸ hm₀_le) (not_le.mpr hx1)
          let j : Fin (k + 1) := ⟨m₀.val, hm₀_lt⟩
          have hcs : j.castSucc = m₀ := Fin.ext rfl
          have hx_ge : sI j.castSucc ≤ x := hcs.symm ▸ hm₀_le
          have hx_lt : x < sI j.succ := by
            by_contra! hle
            exact not_lt_of_ge (Finset.le_max' S j.succ
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
              (show m₀ < j.succ from hcs ▸ j.castSucc_lt_succ)
          have hmu_ge : t j.castSucc ≤ mu x := by
            rw [← pwLinTimeChange_apply_node hs_mono hs0 hs1 ht_mono' ht0' ht1' sI t
              (fun _ ↦ rfl) (fun _ ↦ rfl) j.castSucc]
            exact mu.monotone hx_ge
          have hmu_lt : mu x < t j.succ := by
            rw [← pwLinTimeChange_apply_node hs_mono hs0 hs1 ht_mono' ht0' ht1' sI t
              (fun _ ↦ rfl) (fun _ ↦ rfl) j.succ]
            exact mu.strictMono hx_lt
          exact (ht_osc j (mu x) (lam x) hmu_ge hmu_lt
            (by simpa [sI] using lam.monotone hx_ge)
            (by simpa [sI] using lam.strictMono hx_lt)).le
      linarith [abs_sub_le (f (mu x)) (f (lam x)) (g x)]
    have hbill : skorokhodBillingsleyDist f g ≤ ε / 2 :=
      skorokhodBillingsleyDist_le (by linarith) hmu_bound hval_bound
    rw [SkorokhodBillingsleyD01.dist_eq, SkorokhodBillingsleyD01.toSkorokhodD01_ofSkorokhodD01,
      SkorokhodBillingsleyD01.toSkorokhodD01_ofSkorokhodD01, skorokhodBillingsleyDist_comm]
    linarith

@[simp, grind =]
lemma skorokhodBillingsleyEquiv_apply (x : SkorokhodBillingsleyD01) :
    skorokhodBillingsleyEquiv x = x.toSkorokhodD01 := by rfl

@[simp, grind =]
lemma skorokhodBillingsleyEquiv_symm_apply (f : SkorokhodD01) :
    skorokhodBillingsleyEquiv.symm f = SkorokhodBillingsleyD01.ofSkorokhodD01 f := by rfl

@[continuity, fun_prop]
lemma continuous_toSkorokhodD01 : Continuous SkorokhodBillingsleyD01.toSkorokhodD01 :=
  skorokhodBillingsleyEquiv.continuous

@[continuity, fun_prop]
lemma continuous_ofSkorokhodD01 : Continuous SkorokhodBillingsleyD01.ofSkorokhodD01 :=
  skorokhodBillingsleyEquiv.symm.continuous

/-! ### Completeness of `SkorokhodBillingsleyD01` and Polishness of `SkorokhodD01` -/

private lemma isCadlagOnIcc_of_tendstoUniformly {g : ℕ → SkorokhodD01} {f : I → ℝ}
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ t : I, |f t - g m t| ≤ ε) : IsCadlagOnIcc f := by
  refine ⟨fun t ht ↦ Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨m, hm⟩ := h (ε / 3) (by linarith)
    rcases Metric.tendsto_nhdsWithin_nhds.mp ((g m).isCadlag.tendsto_nhdsGT ht)
        (ε / 3) (by linarith) with ⟨δ, hδ, hgm⟩
    refine ⟨δ, hδ, fun s hts hdist ↦ ?_⟩
    have h3 : |g m s - g m t| < ε / 3 := by simpa [Real.dist_eq] using hgm hts hdist
    rw [Real.dist_eq]
    linarith [abs_sub_le (f s) (g m s) (f t), abs_sub_le (g m s) (g m t) (f t),
      abs_sub_comm (f t) (g m t), hm m le_rfl s, hm m le_rfl t]
  · choose L hL using fun m ↦ (g m).isCadlag.exists_tendsto_nhdsLT ht
    obtain ⟨Lstar, hLstar⟩ := cauchySeq_tendsto_of_complete
      (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := h (ε / 3) (by linarith)
        refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
        have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
        have hle : |L m₁ - L m₂| ≤ ε / 3 + ε / 3 :=
          le_of_tendsto (((hL m₁).sub (hL m₂)).abs) (Eventually.of_forall fun s ↦ by
            linarith [abs_sub_le (g m₁ s) (f s) (g m₂ s), abs_sub_comm (g m₁ s) (f s),
              hN m₁ hm₁ s, hN m₂ hm₂ s])
        rw [Real.dist_eq]; linarith)
    refine ⟨Lstar, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := h (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hLstar (ε / 3) (by linarith)
    let m := max N₁ N₂
    rcases Metric.tendsto_nhdsWithin_nhds.mp (hL m) (ε / 3) (by linarith) with ⟨δ, hδ, hgm⟩
    refine ⟨δ, hδ, fun s hst hdist ↦ ?_⟩
    have h2 : |g m s - L m| < ε / 3 := by simpa [Real.dist_eq] using hgm hst hdist
    have h3 : |L m - Lstar| < ε / 3 := by simpa [Real.dist_eq] using hN₂ m (le_max_right _ _)
    rw [Real.dist_eq]
    linarith [abs_sub_le (f s) (g m s) Lstar, abs_sub_le (g m s) (L m) Lstar,
      hN₁ m (le_max_left _ _) s]

private lemma sum_half_pow_shift_le (k n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + j + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  have hgeo : ∀ r : ℕ, ∑ j ∈ Finset.range r, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ r := by
    intro r
    induction r with | zero => simp | succ r ih => rw [Finset.sum_range_succ, ih]; ring
  calc ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + j + 2)
      = (1 / 2 : ℝ) ^ (k + 1) * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [show k + j + 2 = (k + 1) + (j + 1) by omega, pow_add]
    _ = (1 / 2 : ℝ) ^ (k + 1) * (1 - (1 / 2 : ℝ) ^ n) := by rw [hgeo n]
    _ ≤ (1 / 2 : ℝ) ^ (k + 1) := mul_le_of_le_one_right (by positivity)
        (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : 0 < 1 - x := by linarith
  have h3 : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]; exact inv_anti₀ h2 h1
  have h4 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [inv_eq_one_div, div_sub_one h2.ne', div_le_iff₀ h2]; nlinarith
  linarith

/-- Completeness of `(SkorokhodBillingsleyD01, d_{J_1}^\circ)`. -/
instance SkorokhodBillingsleyD01.instCompleteSpace : CompleteSpace SkorokhodBillingsleyD01 := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hV : ∀ n : ℕ, {p : SkorokhodBillingsleyD01 × SkorokhodBillingsleyD01 |
      dist p.1 p.2 < (1 / 2 : ℝ) ^ (n + 2)} ∈ 𝓤 SkorokhodBillingsleyD01 :=
    fun n ↦ Metric.dist_mem_uniformity (by positivity)
  rcases hu.subseq_mem hV with ⟨φ, hφ_mono, hφ_dist⟩
  let g : ℕ → SkorokhodD01 := fun k ↦ (u (φ k)).toSkorokhodD01
  have hstep_ex : ∀ k : ℕ, ∃ c < (1 / 2 : ℝ) ^ (k + 2),
      ∃ μ : TimeChange01, HasLogSlopeBound μ c ∧ ∀ t : I, |g k (μ t) - g (k + 1) t| ≤ c :=
    fun k ↦ by
      have hk : dist (u (φ (k + 1))) (u (φ k)) < (1 / 2 : ℝ) ^ (k + 2) := hφ_dist k
      have hdist_k : skorokhodBillingsleyDist (g k) (g (k + 1)) < (1 / 2 : ℝ) ^ (k + 2) := by
        simpa only [g, ← SkorokhodBillingsleyD01.dist_eq, dist_comm] using hk
      exact exists_timeChange01_hasLogSlopeBound_lt hdist_k
  choose c hc_lt μ hμ hval using hstep_ex
  let tcProd : ℕ → ℕ → TimeChange01 := fun k n ↦ Nat.rec 1 (fun j acc ↦ acc * μ (k + j)) n
  have htc_succ : ∀ k n, tcProd k (n + 1) = tcProd k n * μ (k + n) := fun _ _ ↦ rfl
  have htc_shift : ∀ k n, tcProd k (n + 1) = μ k * tcProd (k + 1) n := by
    intro k n; induction n with
    | zero => simp [tcProd]
    | succ n ih =>
      rw [htc_succ k (n + 1), ih, mul_assoc, show k + (n + 1) = k + 1 + n by omega, ← htc_succ]
  have htc_bound : ∀ k n, HasLogSlopeBound (tcProd k n) ((1 / 2 : ℝ) ^ (k + 1)) := fun k n ↦ by
    have hsum : ∀ m, HasLogSlopeBound (tcProd k m) (∑ j ∈ Finset.range m, c (k + j)) := fun m ↦ by
      induction m with
      | zero => simp [tcProd]
      | succ m ih => rw [Finset.sum_range_succ, htc_succ]; exact ih.mul (hμ (k + m))
    exact (hsum n).mono (le_trans (Finset.sum_le_sum fun j _ ↦ (hc_lt (k + j)).le)
      (sum_half_pow_shift_le k n))
  have htc_step : ∀ k n (t : I), |(tcProd k (n + 1) t : ℝ) - (tcProd k n t : ℝ)| ≤
      2 * Real.exp (1 / 2) * (1 / 2 : ℝ) ^ (k + n + 2) := fun k n t ↦ by
    have hbk : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (show 1 ≤ k + 1 by omega)
    have hd := ((htc_bound k n).mono hbk |>.lipschitzWith).dist_le_mul (μ (k + n) t) t
    have hdisp : |(μ (k + n) t : ℝ) - (t : ℝ)| ≤ 2 * (1 / 2 : ℝ) ^ (k + n + 2) := by
      have hc_half : c (k + n) ≤ 1 / 2 := (hc_lt (k + n)).le.trans (by
        simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (show 1 ≤ k + n + 2 by omega))
      exact ((hμ (k + n)).abs_sub_le t).trans
        ((exp_sub_one_le_two_mul (hμ (k + n)).1 hc_half).trans (by linarith [hc_lt (k + n)]))
    calc |(tcProd k (n + 1) t : ℝ) - (tcProd k n t : ℝ)|
        = dist (tcProd k n (μ (k + n) t)) (tcProd k n t) := by
          rw [htc_succ, TimeChange01.mul_apply, Subtype.dist_eq, Real.dist_eq]
      _ ≤ Real.exp (1 / 2) * |(μ (k + n) t : ℝ) - (t : ℝ)| := by
          change dist (tcProd k n (μ (k + n) t)) (tcProd k n t) ≤
            Real.exp (1 / 2) * dist (μ (k + n) t) t at hd
          simpa only [Subtype.dist_eq, Real.dist_eq] using hd
      _ ≤ Real.exp (1 / 2) * (2 * (1 / 2 : ℝ) ^ (k + n + 2)) :=
          mul_le_mul_of_nonneg_left hdisp (Real.exp_pos _).le
      _ = 2 * Real.exp (1 / 2) * (1 / 2 : ℝ) ^ (k + n + 2) := by ring
  have htc_cauchy : ∀ k (t : I), CauchySeq fun n ↦ (tcProd k n t : ℝ) := fun k t ↦ by
    refine cauchySeq_of_le_geometric (1 / 2) (2 * Real.exp (1 / 2) * (1 / 2 : ℝ) ^ (k + 2))
      (by norm_num) fun n ↦ ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact (htc_step k n t).trans_eq (by rw [show k + n + 2 = (k + 2) + n by omega, pow_add]; ring)
  choose φVal hφVal using fun k (t : I) ↦ cauchySeq_tendsto_of_complete (htc_cauchy k t)
  have hφ_tc_ex : ∀ k : ℕ, ∃ ψ : TimeChange01,
      (∀ t : I, (ψ t : ℝ) = φVal k t) ∧ HasLogSlopeBound ψ ((1 / 2 : ℝ) ^ (k + 1)) := fun k ↦ by
    have hmem : ∀ t : I, φVal k t ∈ I := fun t ↦
      isClosed_Icc.mem_of_tendsto (hφVal k t) (Eventually.of_forall fun n ↦ (tcProd k n t).property)
    have h0 : φVal k 0 = 0 := tendsto_nhds_unique (hφVal k 0) (by simp [tcProd])
    have h1 : φVal k 1 = 1 := tendsto_nhds_unique (hφVal k 1) (by simp [tcProd])
    have hsl : ∀ ⦃s t : I⦄, s < t →
        Real.exp (-((1 / 2 : ℝ) ^ (k + 1))) * ((t : ℝ) - (s : ℝ)) ≤ φVal k t - φVal k s ∧
        φVal k t - φVal k s ≤ Real.exp ((1 / 2 : ℝ) ^ (k + 1)) * ((t : ℝ) - (s : ℝ)) :=
      fun s t hst ↦
        ⟨ge_of_tendsto ((hφVal k t).sub (hφVal k s))
          (Eventually.of_forall fun n ↦ ((htc_bound k n).2 hst).1),
         le_of_tendsto ((hφVal k t).sub (hφVal k s))
          (Eventually.of_forall fun n ↦ ((htc_bound k n).2 hst).2)⟩
    have hmono : StrictMono (fun t : I ↦ φVal k t) := fun s t hst ↦ by
      have hpos : 0 < Real.exp (-((1 / 2 : ℝ) ^ (k + 1))) * ((t : ℝ) - (s : ℝ)) :=
        mul_pos (Real.exp_pos _) (sub_pos.mpr hst)
      linarith [(hsl hst).1]
    have hcont : Continuous (fun t : I ↦ φVal k t) :=
      Metric.continuous_iff.mpr fun t ε hε ↦ by
        refine ⟨ε / Real.exp ((1 / 2 : ℝ) ^ (k + 1)), div_pos hε (Real.exp_pos _), fun s hst ↦ ?_⟩
        wlog hle : s ≤ t generalizing s t
        · rw [dist_comm]; exact this s t (by rwa [dist_comm]) (not_le.mp hle).le
        rcases eq_or_lt_of_le hle with rfl | hlt
        · simpa using hε
        · rw [Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hlt.le))]
          have hdt : (t : ℝ) - (s : ℝ) < ε / Real.exp ((1 / 2 : ℝ) ^ (k + 1)) := by
            simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hlt.le))] using hst
          exact (hsl hlt).2.trans_lt ((lt_div_iff₀' (Real.exp_pos _)).mp hdt)
    let ψ := timeChangeOfContinuousStrictMono (φVal k) hmem h0 h1 hmono hcont
    have hψ : ∀ t : I, (ψ t : ℝ) = φVal k t :=
      timeChangeOfContinuousStrictMono_apply (φVal k) hmem h0 h1 hmono hcont
    exact ⟨ψ, hψ, ⟨by positivity, fun s t hst ↦ by simp only [hψ]; exact hsl hst⟩⟩
  choose φTc hφTc_eq hφTc_bound using hφ_tc_ex
  have hφ_rel : ∀ k : ℕ, φTc k = μ k * φTc (k + 1) := fun k ↦ by
    ext t
    have htend1 : Tendsto (fun n ↦ (tcProd k (n + 1) t : ℝ)) atTop (𝓝 (φTc k t : ℝ)) := by
      rw [hφTc_eq k t]; exact (hφVal k t).comp (tendsto_add_atTop_nat 1)
    have htend2 : Tendsto (fun n ↦ (tcProd k (n + 1) t : ℝ)) atTop
        (𝓝 (μ k (φTc (k + 1) t) : ℝ)) := by
      simp_rw [htc_shift k, TimeChange01.mul_apply]
      have hsub : Tendsto (fun n ↦ tcProd (k + 1) n t) atTop (𝓝 (φTc (k + 1) t)) :=
        tendsto_subtype_rng.mpr (by simpa [hφTc_eq] using hφVal (k + 1) t)
      exact (continuous_subtypeVal.comp (μ k).continuous).continuousAt.tendsto.comp hsub
    exact tendsto_nhds_unique htend1 htend2
  let h : ℕ → SkorokhodD01 :=
    fun k ↦ ⟨fun t ↦ g k (φTc k t), (φTc k).isCadlagOnIcc_comp (g k).isCadlag⟩
  have hh_step : ∀ k (t : I), |h k t - h (k + 1) t| ≤ (1 / 2 : ℝ) ^ (k + 2) := fun k t ↦ by
    change |g k (φTc k t) - g (k + 1) (φTc (k + 1) t)| ≤ _
    rw [hφ_rel k, TimeChange01.mul_apply]
    exact (hval k (φTc (k + 1) t)).trans (hc_lt k).le
  have hh_cauchy : ∀ (t : I), CauchySeq fun k ↦ h k t := fun t ↦
    cauchySeq_of_le_geometric (1 / 2) ((1 / 2 : ℝ) ^ 2) (by norm_num) fun k ↦ by
      rw [Real.dist_eq]
      exact (hh_step k t).trans_eq (by rw [show k + 2 = 2 + k by omega, pow_add])
  choose fVal hfVal using fun t : I ↦ cauchySeq_tendsto_of_complete (hh_cauchy t)
  have hf_unif : ∀ k : ℕ, ∀ t : I, |fVal t - h k t| ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k t ↦ by
    have htail : ∀ m : ℕ, |h (k + m) t - h k t| ≤ (1 / 2 : ℝ) ^ (k + 1) := fun m ↦ by
      have htri :
          |h (k + m) t - h k t| ≤ ∑ j ∈ Finset.range m, |h (k + j + 1) t - h (k + j) t| := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have h1 := abs_sub_le (h (k + (m + 1)) t) (h (k + m) t) (h k t)
          rw [show k + (m + 1) = k + m + 1 by omega] at h1 ⊢; linarith
      exact htri.trans ((Finset.sum_le_sum fun j _ ↦ by
        rw [abs_sub_comm]; exact hh_step (k + j) t).trans (sum_half_pow_shift_le k m))
    exact le_of_tendsto (((hfVal t).comp (tendsto_add_atTop_nat k)).sub tendsto_const_nhds).abs
      (Eventually.of_forall fun m ↦ by dsimp only [comp_apply]; rw [add_comm m k]; exact htail m)
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hf_cad : IsCadlagOnIcc fVal := isCadlagOnIcc_of_tendstoUniformly fun ε hε ↦ by
    obtain ⟨N, hN⟩ := (hpow.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
    exact ⟨N, fun k hk t ↦ (hf_unif k t).trans (hN k hk).le⟩
  let f : SkorokhodD01 := ⟨fVal, hf_cad⟩
  have hsub_tend : Tendsto (u ∘ φ) atTop (𝓝 (SkorokhodBillingsleyD01.ofSkorokhodD01 f)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (hpow.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdist : skorokhodBillingsleyDist (g k) f ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      skorokhodBillingsleyDist_le (by positivity) (hφTc_bound k) fun t ↦ by
        rw [abs_sub_comm]; exact hf_unif k t
    rw [Function.comp_apply, SkorokhodBillingsleyD01.dist_eq,
      SkorokhodBillingsleyD01.toSkorokhodD01_ofSkorokhodD01]
    exact hdist.trans_lt (hN k hk)
  exact ⟨SkorokhodBillingsleyD01.ofSkorokhodD01 f,
    tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop hsub_tend⟩

theorem separableSpace_skorokhodD01 : SeparableSpace SkorokhodD01 := inferInstance

instance SkorokhodBillingsleyD01.instSecondCountableTopology :
    SecondCountableTopology SkorokhodBillingsleyD01 :=
  skorokhodBillingsleyEquiv.isInducing.secondCountableTopology

instance SkorokhodBillingsleyD01.instPolishSpace : PolishSpace SkorokhodBillingsleyD01 :=
  inferInstance

/-- `SkorokhodD01` equipped with Billingsley's $J_1$ topology is a Polish space. -/
instance polishSpace_skorokhodD01 : PolishSpace SkorokhodD01 := by
  have hpol : @PolishSpace SkorokhodD01
      (TopologicalSpace.induced skorokhodBillingsleyEquiv.symm inferInstance) :=
    Equiv.polishSpace_induced skorokhodBillingsleyEquiv.symm.toEquiv
  rwa [← skorokhodBillingsleyEquiv.symm.isInducing.eq_induced] at hpol

end BillingsleyMetric

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Every right-closed indicator `1_{[a, 1]}` on `[0, 1]` is càdlàg. -/
lemma isCadlagOnIcc_indicator_Ici (a : ℝ) :
    IsCadlagOnIcc (fun t : I ↦ if a ≤ (t : ℝ) then (1 : ℝ) else 0) := by
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · by_cases ht : a ≤ (t : ℝ) <;> simp only [ht, ↓reduceIte] <;> refine tendsto_const_nhds.congr' ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [ht.trans (show (t : ℝ) < (s : ℝ) from hs).le, ↓reduceIte]
    · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_subtypeVal
        continuous_const).mem_nhds (not_le.mp ht))] with s hs
      simp only [not_le_of_gt hs, ↓reduceIte]
  · by_cases ht : a < (t : ℝ)
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const
        continuous_subtypeVal).mem_nhds ht)] with s hs
      simp only [le_of_lt hs, ↓reduceIte]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [not_le_of_gt (lt_of_lt_of_le (show (s : ℝ) < (t : ℝ) from hs) (not_lt.mp ht)),
        ↓reduceIte]

/-- Positive distance witness on `SkorokhodBillingsleyD01`: `d_{J_1}^\circ(0, 1) = 1`. -/
theorem SkorokhodBillingsleyD01.dist_zero_const_one :
    dist (SkorokhodBillingsleyD01.ofSkorokhodD01 0)
      (SkorokhodBillingsleyD01.ofSkorokhodD01 (SkorokhodD01.const 1)) = 1 := by
  rw [SkorokhodBillingsleyD01.dist_eq, SkorokhodBillingsleyD01.toSkorokhodD01_ofSkorokhodD01,
    SkorokhodBillingsleyD01.toSkorokhodD01_ofSkorokhodD01]
  refine le_antisymm (skorokhodBillingsleyDist_le_sup_abs zero_le_one fun t ↦ by simp) ?_
  simpa using abs_apply_zero_sub_le_skorokhodBillingsleyDist 0 (SkorokhodD01.const 1)

/-- Exact non-trivial jump time-change distance witness: aligning `1_{[1/2, 1]}` and
`1_{[1/4, 1]}` has exact Billingsley distance `log 2` (`< 1`). -/
theorem skorokhodBillingsleyDist_indicator_quarter_half :
    skorokhodBillingsleyDist
      ⟨fun t : I ↦ if (1 / 2 : ℝ) ≤ t.val then 1 else 0, isCadlagOnIcc_indicator_Ici (1 / 2)⟩
      ⟨fun t : I ↦ if (1 / 4 : ℝ) ≤ t.val then 1 else 0, isCadlagOnIcc_indicator_Ici (1 / 4)⟩ =
      Real.log 2 := by
  let f : SkorokhodD01 :=
    ⟨fun t : I ↦ if (1 / 2 : ℝ) ≤ t.val then 1 else 0, isCadlagOnIcc_indicator_Ici (1 / 2)⟩
  let g : SkorokhodD01 :=
    ⟨fun t : I ↦ if (1 / 4 : ℝ) ≤ t.val then 1 else 0, isCadlagOnIcc_indicator_Ici (1 / 4)⟩
  let s : Fin 3 → ℝ := ![0, 1 / 4, 1]
  let t : Fin 3 → ℝ := ![0, 1 / 2, 1]
  have hs : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j <;> norm_num [s]
  have ht : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j <;> norm_num [t]
  let lam : TimeChange01 := pwLinTimeChange hs rfl rfl ht rfl rfl
  let q : I := ⟨1 / 4, by norm_num, by norm_num⟩
  let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlam_q : lam q = h := pwLinTimeChange_apply_node hs rfl rfl ht rfl rfl ![0, q, 1]
    ![0, h, 1] (fun i ↦ by fin_cases i <;> simp [s, q])
    (fun i ↦ by fin_cases i <;> simp [t, h]) 1
  have hlog_pos : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hlam_bound : HasLogSlopeBound lam (Real.log 2) := by
    refine pwLinTimeChange_hasLogSlopeBound hs rfl rfl ht rfl rfl hlog_pos fun j ↦ ?_
    rw [Real.exp_neg, Real.exp_log zero_lt_two]; fin_cases j <;> simp [s, t] <;> norm_num
  have hval : ∀ x : I, |f (lam x) - g x| ≤ Real.log 2 := fun x ↦ by
    have hiff : (1 / 2 : ℝ) ≤ (lam x : ℝ) ↔ (1 / 4 : ℝ) ≤ (x : ℝ) := by
      simpa only [← Subtype.coe_le_coe] using (by rw [← hlam_q, lam.strictMono.le_iff_le] :
        h ≤ lam x ↔ q ≤ x)
    dsimp only [f, g, SkorokhodD01.mk_apply]
    simp only [hiff]
    split_ifs <;> simp [hlog_pos]
  refine le_antisymm (skorokhodBillingsleyDist_le hlog_pos hlam_bound hval)
    (le_csInf (skorokhodBillingsleySet_nonempty f g) ?_)
  rintro c ⟨hc0, mu, hmu, hcval⟩
  have hlog_lt1 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.add_one_lt_exp one_ne_zero])
  by_cases hc1 : 1 ≤ c
  · exact hlog_lt1.le.trans hc1
  · have hge_half : (1 / 2 : ℝ) ≤ (mu q : ℝ) := by
      by_contra hlt
      have hbd := (hcval q).trans_lt (not_le.mp hc1)
      dsimp only [f, g, SkorokhodD01.mk_apply] at hbd
      simp only [hlt, ↓reduceIte, q, le_refl, zero_sub, abs_neg, abs_one] at hbd; linarith
    have hslope := hmu.sub_le (by change (0 : ℝ) < 1 / 4; norm_num : (0 : I) < q)
    simp only [TimeChange01.map_zero, Set.Icc.coe_zero, sub_zero] at hslope
    exact (Real.log_le_iff_le_exp zero_lt_two).mpr (by
      rw [show (q : ℝ) = 1 / 4 from rfl] at hslope; linarith)

/-- Sharpness witness for `HasLogSlopeBound`: no time change with log-slope bound `< log 2` can
keep `1_{[1/2, 1]}` and `1_{[1/4, 1]}` within pointwise distance `< 1`. -/
theorem not_hasLogSlopeBound_indicator_quarter_half (lam : TimeChange01) :
    ¬ (HasLogSlopeBound lam (Real.log 2 / 2) ∧ ∀ t : I,
      |(if (1 / 2 : ℝ) ≤ (lam t : ℝ) then (1 : ℝ) else 0) -
        (if (1 / 4 : ℝ) ≤ (t : ℝ) then 1 else 0)| < 1) := by
  rintro ⟨hlam, hval⟩
  let q : I := ⟨1 / 4, by norm_num, by norm_num⟩
  have hbd := hval q
  have hge : (1 / 2 : ℝ) ≤ (lam q : ℝ) := by
    by_contra hlt
    simp only [hlt, ↓reduceIte, q, le_refl, zero_sub, abs_neg, abs_one, lt_self_iff_false] at hbd
  have hslope := hlam.sub_le (by change (0 : ℝ) < 1 / 4; norm_num : (0 : I) < q)
  simp only [TimeChange01.map_zero, Set.Icc.coe_zero, sub_zero] at hslope
  have hle : Real.log 2 ≤ Real.log 2 / 2 := (Real.log_le_iff_le_exp zero_lt_two).mpr (by
    rw [show (q : ℝ) = 1 / 4 from rfl] at hslope; linarith)
  linarith [Real.log_pos one_lt_two]

end Witnesses

end ProbabilityTheory
