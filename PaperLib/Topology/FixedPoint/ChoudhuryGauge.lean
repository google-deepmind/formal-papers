module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Choudhury Altering Distance Gauges and Zero-Detecting Control Functions

This module develops Choudhury's class of continuous, nondecreasing, sub-additive, positively
homogeneous altering distance gauges on $[0, \infty)$ together with continuous two- and
three-variable zero-detecting control functions on $[0, \infty)^2$ and $[0, \infty)^3$.

## Main declarations

- `IsChoudhuryGauge`, `isChoudhuryGauge_iff`, `isChoudhuryGauge_comp_toNNReal_iff`,
  `IsChoudhuryGauge.degree_le_one`, `IsChoudhuryGauge.apply_eq_rpow_mul_map_one`,
  `IsChoudhuryGauge.strictMonoOn`, `IsChoudhuryGauge.map_sum_le`,
  `IsChoudhuryGauge.tendsto_atTop_zero_iff`: Choudhury homogeneous sub-additive gauges on
  $[0, \infty)$, `ℝ≥0` bridge, automatic exponent bound $0 < s \le 1$, exact power-form
  classification, strict monotonicity, finite-sum sub-additivity, and sequential zero reflection.
- `isChoudhuryGauge_const_mul_rpow`, `isChoudhuryGauge_rpow`,
  `isChoudhuryGauge_iff_exists_pos_eqOn_rpow`, `isChoudhuryGauge_id`, `isChoudhuryGauge_sqrt`,
  `not_isChoudhuryGauge_rpow_of_gt_one`, `not_isChoudhuryGauge_sq`: canonical power-gauge
  classification for $s \in (0, 1]$ and counterexamples for $s > 1$.
- `IsZeroDetecting2`, `isZeroDetecting2_iff`, `isZeroDetecting2_add`, `IsZeroDetecting3`,
  `isZeroDetecting3_iff`, `isZeroDetecting3_add`: two- and three-variable continuous
  zero-detecting control functions on $[0, \infty)^2$ and $[0, \infty)^3$ with positive and
  negative witnesses.
-/

@[expose] public section

section ChoudhuryGauges

open Set Filter
open scoped NNReal

/-- Homogeneous sub-additive altering distance gauge of degree $s$: a real function
$F : \mathbb{R} \to \mathbb{R}$ satisfies `IsChoudhuryGauge` of degree $s$ if $s > 0$ and on
$[0, \infty)$ the map $F$ takes nonnegative values, is continuous, nondecreasing, sub-additive,
positively homogeneous of degree $s$, and vanishes solely at $0$. -/
def IsChoudhuryGauge (s : ℝ) (F : ℝ → ℝ) : Prop :=
  0 < s ∧ MapsTo F (Ici 0) (Ici 0) ∧ ContinuousOn F (Ici 0) ∧ MonotoneOn F (Ici 0) ∧
    (∀ x ≥ 0, ∀ y ≥ 0, F (x + y) ≤ F x + F y) ∧
    (∀ c ≥ 0, ∀ x ≥ 0, F (c * x) = c ^ s * F x) ∧
    ∀ x ≥ 0, F x = 0 ↔ x = 0

/-- Unfolding characterization of `IsChoudhuryGauge s F`. -/
@[grind =]
lemma isChoudhuryGauge_iff {s : ℝ} {F : ℝ → ℝ} :
    IsChoudhuryGauge s F ↔
      0 < s ∧ MapsTo F (Ici 0) (Ici 0) ∧ ContinuousOn F (Ici 0) ∧ MonotoneOn F (Ici 0) ∧
        (∀ x ≥ 0, ∀ y ≥ 0, F (x + y) ≤ F x + F y) ∧
        (∀ c ≥ 0, ∀ x ≥ 0, F (c * x) = c ^ s * F x) ∧
        ∀ x ≥ 0, F x = 0 ↔ x = 0 :=
  Iff.rfl

/-- The homogeneity degree $s$ of a Choudhury gauge is strictly positive. -/
theorem IsChoudhuryGauge.degree_pos {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F) : 0 < s :=
  hF.1

/-- Every Choudhury gauge maps $[0, \infty)$ into $[0, \infty)$. -/
theorem IsChoudhuryGauge.mapsTo {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F) :
    MapsTo F (Ici 0) (Ici 0) :=
  hF.2.1

/-- Every Choudhury gauge is continuous on $[0, \infty)$. -/
theorem IsChoudhuryGauge.continuousOn {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F) :
    ContinuousOn F (Ici 0) :=
  hF.2.2.1

/-- Every Choudhury gauge is nondecreasing on $[0, \infty)$. -/
theorem IsChoudhuryGauge.monotoneOn {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F) :
    MonotoneOn F (Ici 0) :=
  hF.2.2.2.1

/-- Every Choudhury gauge is sub-additive on $[0, \infty)$. -/
theorem IsChoudhuryGauge.map_add_le {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : F (x + y) ≤ F x + F y :=
  hF.2.2.2.2.1 x hx y hy

/-- Every Choudhury gauge of degree $s$ is positively homogeneous of degree $s$ on $[0, \infty)$. -/
theorem IsChoudhuryGauge.map_mul {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F)
    {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) : F (c * x) = c ^ s * F x :=
  hF.2.2.2.2.2.1 c hc x hx

/-- On $[0, \infty)$, a Choudhury gauge vanishes exclusively at $0$. -/
theorem IsChoudhuryGauge.map_eq_zero_iff {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F)
    {x : ℝ} (hx : 0 ≤ x) : F x = 0 ↔ x = 0 :=
  hF.2.2.2.2.2.2 x hx

/-- Equivalence between `IsChoudhuryGauge` on $\mathbb{R}$ (extended via `Real.toNNReal`) and
continuous, monotone, sub-additive, degree-$s$ homogeneous maps
$F_0 : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ with $F_0^{-1}(\{0\}) = \{0\}$. -/
theorem isChoudhuryGauge_comp_toNNReal_iff {s : ℝ} (F₀ : ℝ≥0 → ℝ≥0) :
    IsChoudhuryGauge s (fun x : ℝ ↦ (F₀ (Real.toNNReal x) : ℝ)) ↔
      0 < s ∧ Continuous F₀ ∧ Monotone F₀ ∧ (∀ x y, F₀ (x + y) ≤ F₀ x + F₀ y) ∧
        (∀ c x, F₀ (c * x) = c ^ s * F₀ x) ∧ ∀ x, F₀ x = 0 ↔ x = 0 := by
  constructor
  · rintro ⟨hs, _, hcont, hmono, hadd, hhom, hzero⟩
    refine ⟨hs, ?_, ?_, ?_, ?_, ?_⟩
    · have h3 := hcont.comp_continuous NNReal.continuous_coe fun x : ℝ≥0 ↦ x.val_nonneg
      have h4 := continuous_real_toNNReal.comp h3
      simpa [Function.comp_def, Real.toNNReal_coe] using h4
    · intro x y hxy
      exact NNReal.coe_le_coe.mp (by
        simpa [Real.toNNReal_coe] using
          hmono x.val_nonneg y.val_nonneg (NNReal.coe_le_coe.mpr hxy))
    · intro x y
      exact NNReal.coe_le_coe.mp (by
        simpa [← NNReal.coe_add, Real.toNNReal_coe] using
          hadd x.val x.val_nonneg y.val y.val_nonneg)
    · intro c x
      apply NNReal.eq
      rw [NNReal.coe_mul, NNReal.coe_rpow]
      simpa [← NNReal.coe_mul, Real.toNNReal_coe] using hhom c.val c.val_nonneg x.val x.val_nonneg
    · intro x
      simpa [Real.toNNReal_coe, NNReal.coe_eq_zero] using hzero x.val x.val_nonneg
  · rintro ⟨hs, hcont, hmono, hadd, hhom, hzero⟩
    refine ⟨hs, fun x _ ↦ NNReal.coe_nonneg _, ?_, ?_, ?_, ?_, ?_⟩
    · exact (NNReal.continuous_coe.comp (hcont.comp continuous_real_toNNReal)).continuousOn
    · intro x _ y _ hxy
      exact NNReal.coe_le_coe.mpr (hmono (Real.toNNReal_le_toNNReal hxy))
    · intro x hx y hy
      dsimp only
      rw [Real.toNNReal_add hx hy, ← NNReal.coe_add]
      exact NNReal.coe_le_coe.mpr (hadd _ _)
    · intro c hc x _
      dsimp only
      rw [Real.toNNReal_mul hc, hhom, NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal c hc]
    · intro x hx
      dsimp only
      rw [NNReal.coe_eq_zero, hzero, Real.toNNReal_eq_zero]
      exact ⟨fun h ↦ le_antisymm h hx, fun h ↦ h.le⟩

/-- Congruence of `IsChoudhuryGauge` under agreement on $[0, \infty)$. -/
theorem IsChoudhuryGauge.congr {s : ℝ} {F₁ F₂ : ℝ → ℝ} (hF : IsChoudhuryGauge s F₁)
    (heq : EqOn F₁ F₂ (Ici 0)) : IsChoudhuryGauge s F₂ := by
  refine ⟨hF.degree_pos, hF.mapsTo.congr heq, hF.continuousOn.congr heq.symm,
    hF.monotoneOn.congr heq, ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [← heq (add_nonneg hx hy), ← heq hx, ← heq hy]
    exact hF.map_add_le hx hy
  · intro c hc x hx
    rw [← heq (mul_nonneg hc hx), ← heq hx]
    exact hF.map_mul hc hx
  · intro x hx
    rw [← heq hx]
    exact hF.map_eq_zero_iff hx

/-- Two functions agreeing on $[0, \infty)$ satisfy `IsChoudhuryGauge` simultaneously. -/
theorem isChoudhuryGauge_congr {s : ℝ} {F₁ F₂ : ℝ → ℝ} (heq : EqOn F₁ F₂ (Ici 0)) :
    IsChoudhuryGauge s F₁ ↔ IsChoudhuryGauge s F₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Every Choudhury gauge takes nonnegative values on $[0, \infty)$. -/
theorem IsChoudhuryGauge.map_nonneg {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F x :=
  hF.mapsTo hx

/-- Every Choudhury gauge vanishes at $0$. -/
theorem IsChoudhuryGauge.map_zero {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F) : F 0 = 0 :=
  (hF.map_eq_zero_iff le_rfl).mpr rfl

/-- Every Choudhury gauge takes strictly positive values on $(0, \infty)$. -/
theorem IsChoudhuryGauge.map_pos {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F)
    {x : ℝ} (hx : 0 < x) : 0 < F x :=
  lt_of_le_of_ne (hF.map_nonneg hx.le) fun h ↦ hx.ne' ((hF.map_eq_zero_iff hx.le).mp h.symm)

/-- Power-form representation: every Choudhury gauge $F$ of degree $s$ satisfies
$F(x) = x^s F(1)$ for all $x \ge 0$. -/
theorem IsChoudhuryGauge.apply_eq_rpow_mul_map_one {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F)
    {x : ℝ} (hx : 0 ≤ x) : F x = x ^ s * F 1 := by
  simpa using hF.map_mul hx zero_le_one

/-- Sub-additivity and positive homogeneity force the degree $s$ of any Choudhury gauge to satisfy
$s \le 1$, since $2^s F(1) = F(2) \le F(1) + F(1) = 2 F(1)$ with $F(1) > 0$. -/
theorem IsChoudhuryGauge.degree_le_one {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F) :
    s ≤ 1 := by
  have hF1 : 0 < F 1 := hF.map_pos zero_lt_one
  have h2 : (2 : ℝ) ^ s * F 1 ≤ 2 * F 1 := by
    calc
      (2 : ℝ) ^ s * F 1 = F 2 := (hF.apply_eq_rpow_mul_map_one (by norm_num)).symm
      _ = F (1 + 1) := by norm_num
      _ ≤ F 1 + F 1 := hF.map_add_le zero_le_one zero_le_one
      _ = 2 * F 1 := (two_mul (F 1)).symm
  have hpow : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact le_of_mul_le_mul_right h2 hF1
  exact (Real.rpow_le_rpow_left_iff one_lt_two).mp hpow

/-- The homogeneity degree $s$ of any Choudhury gauge belongs to $(0, 1]$. -/
theorem IsChoudhuryGauge.degree_mem_Ioc {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F) :
    s ∈ Ioc 0 1 :=
  ⟨hF.degree_pos, hF.degree_le_one⟩

/-- Every Choudhury gauge is strictly increasing on $[0, \infty)$. -/
theorem IsChoudhuryGauge.strictMonoOn {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F) :
    StrictMonoOn F (Ici 0) := by
  intro x hx y hy hxy
  rw [hF.apply_eq_rpow_mul_map_one hx, hF.apply_eq_rpow_mul_map_one hy]
  exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hx hxy hF.degree_pos) (hF.map_pos zero_lt_one)

/-- Iterated sub-additivity of a Choudhury gauge over any finite sum of nonnegative terms. -/
theorem IsChoudhuryGauge.map_sum_le {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F)
    {ι : Type*} (t : Finset ι) (g : ι → ℝ) (hg : ∀ i ∈ t, 0 ≤ g i) :
    F (∑ i ∈ t, g i) ≤ ∑ i ∈ t, F (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hF.map_zero]
  | insert a u hau ih =>
    rw [Finset.sum_insert hau, Finset.sum_insert hau]
    have ha0 : 0 ≤ g a := hg a (Finset.mem_insert_self a u)
    have hu0 : ∀ i ∈ u, 0 ≤ g i := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (hF.map_add_le ha0 (Finset.sum_nonneg hu0)).trans (add_le_add_right (ih hu0) (F (g a)))

/-- Combined homogeneity and finite-sum sub-additivity: for $K \ge 0$ and $g_i \ge 0$,
$F\bigl(K \sum_{i \in t} g_i\bigr) \le K^s \sum_{i \in t} F(g_i)$. -/
theorem IsChoudhuryGauge.map_mul_sum_le {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F)
    {K : ℝ} (hK : 0 ≤ K) {ι : Type*} (t : Finset ι) (g : ι → ℝ) (hg : ∀ i ∈ t, 0 ≤ g i) :
    F (K * ∑ i ∈ t, g i) ≤ K ^ s * ∑ i ∈ t, F (g i) := by
  rw [hF.map_mul hK (Finset.sum_nonneg hg)]
  exact mul_le_mul_of_nonneg_left (hF.map_sum_le t g hg) (Real.rpow_nonneg hK s)

/-- Sequential zero reflection: for any nonnegative sequence $u : \mathbb{N} \to \mathbb{R}$ and
Choudhury gauge $F$, $F(u_n) \to 0$ as $n \to \infty$ if and only if $u_n \to 0$. -/
theorem IsChoudhuryGauge.tendsto_atTop_zero_iff {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    Tendsto (fun n ↦ F (u n)) atTop (nhds 0) ↔ Tendsto u atTop (nhds 0) := by
  constructor
  · intro hFu
    have hF1 : 0 < F 1 := hF.map_pos zero_lt_one
    have hrs : Tendsto (fun n ↦ (u n) ^ s) atTop (nhds 0) := by
      have hdiv := hFu.div_const (F 1)
      rw [zero_div] at hdiv
      refine hdiv.congr fun n ↦ ?_
      rw [hF.apply_eq_rpow_mul_map_one (hu n), mul_div_cancel_right₀ _ hF1.ne']
    have hinv := hrs.rpow_const (p := s⁻¹) (Or.inr (inv_nonneg.mpr hF.degree_pos.le))
    rw [Real.zero_rpow (inv_ne_zero hF.degree_pos.ne')] at hinv
    refine hinv.congr fun n ↦ ?_
    rw [← Real.rpow_mul (hu n), mul_inv_cancel₀ hF.degree_pos.ne', Real.rpow_one]
  · intro hu0
    have hcont0 := (hF.continuousOn 0 le_rfl).tendsto
    rw [hF.map_zero] at hcont0
    exact hcont0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu0
      (Eventually.of_forall hu))

/-- For any Choudhury gauge of degree $s$ and $\delta \in [0, 1)$, $\delta^s < 1$. -/
theorem IsChoudhuryGauge.rpow_lt_one {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) : δ ^ s < 1 :=
  Real.rpow_lt_one hδ0 hδ1 hF.degree_pos

/-- Contraction step absorption under a Choudhury gauge: if $a, b \ge 0$, $\delta \in [0, 1)$,
and $F(b) \le F(\delta (a + b))$, then $F(b) \le \frac{\delta^s}{1 - \delta^s} F(a)$. -/
theorem IsChoudhuryGauge.le_div_one_sub_rpow_mul_of_le_map_mul_add {s : ℝ} {F : ℝ → ℝ}
    (hF : IsChoudhuryGauge s F) {δ a b : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hle : F b ≤ F (δ * (a + b))) :
    F b ≤ δ ^ s / (1 - δ ^ s) * F a := by
  have h1 : 0 < 1 - δ ^ s := sub_pos.mpr (hF.rpow_lt_one hδ0 hδ1)
  have hstep : F b ≤ δ ^ s * (F a + F b) := by
    calc
      F b ≤ F (δ * (a + b)) := hle
      _ = δ ^ s * F (a + b) := hF.map_mul hδ0 (add_nonneg ha hb)
      _ ≤ δ ^ s * (F a + F b) :=
        mul_le_mul_of_nonneg_left (hF.map_add_le ha hb) (Real.rpow_nonneg hδ0 s)
  have hsub : (1 - δ ^ s) * F b ≤ δ ^ s * F a := by linarith
  rwa [div_mul_eq_mul_div, le_div_iff₀ h1, mul_comm (F b)]

/-- Scaling a Choudhury gauge of degree $s$ by $c > 0$ preserves `IsChoudhuryGauge`. -/
theorem IsChoudhuryGauge.const_mul {s : ℝ} {F : ℝ → ℝ} (hF : IsChoudhuryGauge s F)
    {c : ℝ} (hc : 0 < c) : IsChoudhuryGauge s (fun x ↦ c * F x) := by
  refine ⟨hF.degree_pos, fun x hx ↦ mul_nonneg hc.le (hF.map_nonneg hx),
    continuousOn_const.mul hF.continuousOn,
    fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hF.monotoneOn hx hy hxy) hc.le, ?_, ?_, ?_⟩
  · intro x hx y hy
    calc
      c * F (x + y) ≤ c * (F x + F y) := mul_le_mul_of_nonneg_left (hF.map_add_le hx hy) hc.le
      _ = c * F x + c * F y := mul_add c (F x) (F y)
  · intro d hd x hx
    dsimp only
    rw [hF.map_mul hd hx]
    ring
  · intro x hx
    rw [mul_eq_zero, or_iff_right hc.ne', hF.map_eq_zero_iff hx]

/-- For every $s \in (0, 1]$, the power function $x \mapsto x^s$ satisfies `IsChoudhuryGauge` of
degree $s$. -/
theorem isChoudhuryGauge_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IsChoudhuryGauge s (fun x : ℝ ↦ x ^ s) := by
  rw [isChoudhuryGauge_iff]
  refine ⟨hs0, fun x hx ↦ Real.rpow_nonneg hx s,
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hs0.le,
    fun x hx y _ hxy ↦ Real.rpow_le_rpow hx hxy hs0.le,
    fun x hx y hy ↦ Real.rpow_add_le_add_rpow hx hy hs0.le hs1,
    fun c hc x hx ↦ Real.mul_rpow hc hx,
    fun x hx ↦ Real.rpow_eq_zero hx hs0.ne'⟩

/-- For every $c > 0$ and $s \in (0, 1]$, the scaled power map $x \mapsto c x^s$ satisfies
`IsChoudhuryGauge` of degree $s$. -/
theorem isChoudhuryGauge_const_mul_rpow {c s : ℝ} (hc : 0 < c) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IsChoudhuryGauge s (fun x : ℝ ↦ c * x ^ s) :=
  (isChoudhuryGauge_rpow hs0 hs1).const_mul hc

/-- Complete classification of Choudhury gauges: `IsChoudhuryGauge` of degree $s$ holds if and
only if $0 < s \le 1$ and there exists $c > 0$ such that $F(x) = c x^s$ for all $x \ge 0$. -/
theorem isChoudhuryGauge_iff_exists_pos_eqOn_rpow {s : ℝ} {F : ℝ → ℝ} :
    IsChoudhuryGauge s F ↔
      0 < s ∧ s ≤ 1 ∧ ∃ c : ℝ, 0 < c ∧ EqOn F (fun x ↦ c * x ^ s) (Ici 0) := by
  constructor
  · intro hF
    refine ⟨hF.degree_pos, hF.degree_le_one, F 1, hF.map_pos zero_lt_one, fun x hx ↦ ?_⟩
    rw [hF.apply_eq_rpow_mul_map_one hx, mul_comm]
  · rintro ⟨hs0, hs1, c, hc, heq⟩
    exact (isChoudhuryGauge_const_mul_rpow hc hs0 hs1).congr heq.symm

/-- The identity map on $\mathbb{R}$ is a Choudhury gauge of degree $1$. -/
@[simp]
theorem isChoudhuryGauge_id : IsChoudhuryGauge 1 id := by
  refine (isChoudhuryGauge_rpow zero_lt_one le_rfl).congr fun x _ ↦ ?_
  simp

/-- The square-root function `Real.sqrt` is a Choudhury gauge of degree $1/2$. -/
theorem isChoudhuryGauge_sqrt : IsChoudhuryGauge (1 / 2) Real.sqrt := by
  refine (isChoudhuryGauge_rpow (by norm_num) (by norm_num)).congr fun x _ ↦ ?_
  exact (Real.sqrt_eq_rpow x).symm

/-- Non-vacuity witness: there exists a Choudhury gauge on the nontrivial carrier
$\mathbb{R} \to \mathbb{R}$. -/
theorem exists_isChoudhuryGauge : ∃ (s : ℝ) (F : ℝ → ℝ), IsChoudhuryGauge s F :=
  ⟨1 / 2, Real.sqrt, isChoudhuryGauge_sqrt⟩

/-- For every $s > 1$, the power map $x \mapsto x^s$ fails to be a Choudhury gauge of degree $s$
because sub-additivity fails on $[0, \infty)$. -/
theorem not_isChoudhuryGauge_rpow_of_gt_one {s : ℝ} (hs : 1 < s) :
    ¬ IsChoudhuryGauge s (fun x : ℝ ↦ x ^ s) := fun hF ↦
  not_le_of_gt hs hF.degree_le_one

/-- The quadratic function $x \mapsto x^2$ is not a Choudhury gauge of degree $2$. -/
theorem not_isChoudhuryGauge_sq : ¬ IsChoudhuryGauge 2 (fun x : ℝ ↦ x ^ 2) := by
  intro hF
  have h := hF.congr (F₂ := fun x : ℝ ↦ x ^ (2 : ℝ)) fun x _ ↦ (Real.rpow_two x).symm
  exact not_isChoudhuryGauge_rpow_of_gt_one one_lt_two h

/-- For any degree $s$, the constant zero function is not a Choudhury gauge. -/
@[simp]
theorem not_isChoudhuryGauge_const_zero (s : ℝ) : ¬ IsChoudhuryGauge s (fun _ : ℝ ↦ 0) :=
  fun hF ↦ one_ne_zero ((hF.map_eq_zero_iff zero_le_one).mp rfl)

/-- Non-tautology witness: there exist $s \in \mathbb{R}$ and $F : \mathbb{R} \to \mathbb{R}$
failing `IsChoudhuryGauge`. -/
theorem exists_not_isChoudhuryGauge : ∃ (s : ℝ) (F : ℝ → ℝ), ¬ IsChoudhuryGauge s F :=
  ⟨2, fun x ↦ x ^ 2, not_isChoudhuryGauge_sq⟩

end ChoudhuryGauges

section ZeroDetectingControls

open Set

/-- A two-variable control function $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ satisfies
`IsZeroDetecting2` if it is continuous and nonnegative on $[0, \infty)^2$ and vanishes on
$[0, \infty)^2$ precisely at $(0, 0)$. -/
def IsZeroDetecting2 (ψ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry ψ) (Ici 0 ×ˢ Ici 0) ∧
    (∀ x ≥ 0, ∀ y ≥ 0, 0 ≤ ψ x y) ∧
    ∀ x ≥ 0, ∀ y ≥ 0, ψ x y = 0 ↔ x = 0 ∧ y = 0

/-- Unfolding characterization of `IsZeroDetecting2 ψ`. -/
@[grind =]
lemma isZeroDetecting2_iff {ψ : ℝ → ℝ → ℝ} :
    IsZeroDetecting2 ψ ↔
      ContinuousOn (Function.uncurry ψ) (Ici 0 ×ˢ Ici 0) ∧
        (∀ x ≥ 0, ∀ y ≥ 0, 0 ≤ ψ x y) ∧
        ∀ x ≥ 0, ∀ y ≥ 0, ψ x y = 0 ↔ x = 0 ∧ y = 0 :=
  Iff.rfl

/-- Every `IsZeroDetecting2` control function is continuous on $[0, \infty)^2$. -/
theorem IsZeroDetecting2.continuousOn {ψ : ℝ → ℝ → ℝ} (hψ : IsZeroDetecting2 ψ) :
    ContinuousOn (Function.uncurry ψ) (Ici 0 ×ˢ Ici 0) :=
  hψ.1

/-- Every `IsZeroDetecting2` control function is nonnegative on $[0, \infty)^2$. -/
theorem IsZeroDetecting2.nonneg {ψ : ℝ → ℝ → ℝ} (hψ : IsZeroDetecting2 ψ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ ψ x y :=
  hψ.2.1 x hx y hy

/-- On $[0, \infty)^2$, a two-variable zero-detecting control function vanishes if and only if
both arguments vanish. -/
theorem IsZeroDetecting2.eq_zero_iff {ψ : ℝ → ℝ → ℝ} (hψ : IsZeroDetecting2 ψ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ψ x y = 0 ↔ x = 0 ∧ y = 0 :=
  hψ.2.2 x hx y hy

/-- Every `IsZeroDetecting2` control function maps $(0, 0)$ to $0$. -/
theorem IsZeroDetecting2.map_zero {ψ : ℝ → ℝ → ℝ} (hψ : IsZeroDetecting2 ψ) : ψ 0 0 = 0 :=
  (hψ.eq_zero_iff le_rfl le_rfl).mpr ⟨rfl, rfl⟩

/-- On $[0, \infty)^2 \setminus \{(0, 0)\}$, a two-variable zero-detecting control function is
strictly positive. -/
theorem IsZeroDetecting2.pos_of_ne_zero {ψ : ℝ → ℝ → ℝ} (hψ : IsZeroDetecting2 ψ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ 0 ∨ y ≠ 0) : 0 < ψ x y := by
  refine lt_of_le_of_ne (hψ.nonneg hx hy) fun h0 ↦ ?_
  rcases (hψ.eq_zero_iff hx hy).mp h0.symm with ⟨rfl, rfl⟩
  exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)

/-- Congruence of `IsZeroDetecting2` under agreement on $[0, \infty)^2$. -/
theorem IsZeroDetecting2.congr {ψ₁ ψ₂ : ℝ → ℝ → ℝ} (hψ : IsZeroDetecting2 ψ₁)
    (heq : ∀ x ≥ 0, ∀ y ≥ 0, ψ₁ x y = ψ₂ x y) : IsZeroDetecting2 ψ₂ := by
  refine ⟨hψ.continuousOn.congr fun p hp ↦ (heq p.1 hp.1 p.2 hp.2).symm,
    fun x hx y hy ↦ heq x hx y hy ▸ hψ.nonneg hx hy,
    fun x hx y hy ↦ ?_⟩
  rw [← heq x hx y hy]
  exact hψ.eq_zero_iff hx hy

/-- Pointwise agreement on $[0, \infty)^2$ preserves `IsZeroDetecting2` in both directions. -/
theorem isZeroDetecting2_congr {ψ₁ ψ₂ : ℝ → ℝ → ℝ}
    (heq : ∀ x ≥ 0, ∀ y ≥ 0, ψ₁ x y = ψ₂ x y) :
    IsZeroDetecting2 ψ₁ ↔ IsZeroDetecting2 ψ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr fun x hx y hy ↦ (heq x hx y hy).symm⟩

/-- Positive linear combinations $(x, y) \mapsto a x + b y$ with $a, b > 0$ satisfy
`IsZeroDetecting2`. -/
theorem isZeroDetecting2_const_mul_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsZeroDetecting2 (fun x y : ℝ ↦ a * x + b * y) := by
  rw [isZeroDetecting2_iff]
  refine ⟨((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)).continuousOn,
    fun x hx y hy ↦ by positivity, fun x hx y hy ↦ ?_⟩
  constructor
  · intro h
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- Addition $(x, y) \mapsto x + y$ satisfies `IsZeroDetecting2`. -/
theorem isZeroDetecting2_add : IsZeroDetecting2 (fun x y : ℝ ↦ x + y) := by
  refine (isZeroDetecting2_const_mul_add zero_lt_one zero_lt_one).congr fun x _ y _ ↦ ?_
  ring

/-- The identically zero map fails `IsZeroDetecting2`. -/
theorem not_isZeroDetecting2_const_zero : ¬ IsZeroDetecting2 (fun _ _ : ℝ ↦ 0) :=
  fun hψ ↦ one_ne_zero ((hψ.eq_zero_iff zero_le_one zero_le_one).mp rfl).1

/-- The first coordinate projection $(x, y) \mapsto x$ fails `IsZeroDetecting2` because it vanishes
at $(0, 1)$. -/
theorem not_isZeroDetecting2_fst : ¬ IsZeroDetecting2 (fun x _ : ℝ ↦ x) :=
  fun hψ ↦ one_ne_zero ((hψ.eq_zero_iff le_rfl zero_le_one).mp rfl).2

/-- Non-vacuity witness: there exists a two-variable zero-detecting control function. -/
theorem exists_isZeroDetecting2 : ∃ ψ : ℝ → ℝ → ℝ, IsZeroDetecting2 ψ :=
  ⟨fun x y ↦ x + y, isZeroDetecting2_add⟩

/-- Non-tautology witness: there exists a function failing `IsZeroDetecting2`. -/
theorem exists_not_isZeroDetecting2 : ∃ ψ : ℝ → ℝ → ℝ, ¬ IsZeroDetecting2 ψ :=
  ⟨fun x _ ↦ x, not_isZeroDetecting2_fst⟩

/-- A three-variable control function $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ satisfies `IsZeroDetecting3` if it is continuous and nonnegative on $[0, \infty)^3$
and vanishes on $[0, \infty)^3$ precisely at $(0, 0, 0)$. -/
def IsZeroDetecting3 (ψ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ Ici 0 ×ˢ Ici 0) ∧
    (∀ x ≥ 0, ∀ y ≥ 0, ∀ z ≥ 0, 0 ≤ ψ x y z) ∧
    ∀ x ≥ 0, ∀ y ≥ 0, ∀ z ≥ 0, ψ x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0

/-- Unfolding characterization of `IsZeroDetecting3 ψ`. -/
@[grind =]
lemma isZeroDetecting3_iff {ψ : ℝ → ℝ → ℝ → ℝ} :
    IsZeroDetecting3 ψ ↔
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ Ici 0 ×ˢ Ici 0) ∧
        (∀ x ≥ 0, ∀ y ≥ 0, ∀ z ≥ 0, 0 ≤ ψ x y z) ∧
        ∀ x ≥ 0, ∀ y ≥ 0, ∀ z ≥ 0, ψ x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 :=
  Iff.rfl

/-- Every `IsZeroDetecting3` control function is continuous on $[0, \infty)^3$. -/
theorem IsZeroDetecting3.continuousOn {ψ : ℝ → ℝ → ℝ → ℝ} (hψ : IsZeroDetecting3 ψ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ Ici 0 ×ˢ Ici 0) :=
  hψ.1

/-- Every `IsZeroDetecting3` control function is nonnegative on $[0, \infty)^3$. -/
theorem IsZeroDetecting3.nonneg {ψ : ℝ → ℝ → ℝ → ℝ} (hψ : IsZeroDetecting3 ψ)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ ψ x y z :=
  hψ.2.1 x hx y hy z hz

/-- On $[0, \infty)^3$, a three-variable zero-detecting control function vanishes if and only if
all three arguments vanish. -/
theorem IsZeroDetecting3.eq_zero_iff {ψ : ℝ → ℝ → ℝ → ℝ} (hψ : IsZeroDetecting3 ψ)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ψ x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 :=
  hψ.2.2 x hx y hy z hz

/-- Every `IsZeroDetecting3` control function maps $(0, 0, 0)$ to $0$. -/
theorem IsZeroDetecting3.map_zero {ψ : ℝ → ℝ → ℝ → ℝ} (hψ : IsZeroDetecting3 ψ) :
    ψ 0 0 0 = 0 :=
  (hψ.eq_zero_iff le_rfl le_rfl le_rfl).mpr ⟨rfl, rfl, rfl⟩

/-- On $[0, \infty)^3 \setminus \{(0, 0, 0)\}$, a three-variable zero-detecting control function is
strictly positive. -/
theorem IsZeroDetecting3.pos_of_ne_zero {ψ : ℝ → ℝ → ℝ → ℝ} (hψ : IsZeroDetecting3 ψ)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < ψ x y z := by
  refine lt_of_le_of_ne (hψ.nonneg hx hy hz) fun h0 ↦ ?_
  rcases (hψ.eq_zero_iff hx hy hz).mp h0.symm with ⟨rfl, rfl, rfl⟩
  rcases hne with h | h | h <;> exact h rfl

/-- Congruence of `IsZeroDetecting3` under agreement on $[0, \infty)^3$. -/
theorem IsZeroDetecting3.congr {ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ} (hψ : IsZeroDetecting3 ψ₁)
    (heq : ∀ x ≥ 0, ∀ y ≥ 0, ∀ z ≥ 0, ψ₁ x y z = ψ₂ x y z) : IsZeroDetecting3 ψ₂ := by
  refine ⟨hψ.continuousOn.congr fun p hp ↦ (heq p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).symm,
    fun x hx y hy z hz ↦ heq x hx y hy z hz ▸ hψ.nonneg hx hy hz,
    fun x hx y hy z hz ↦ ?_⟩
  rw [← heq x hx y hy z hz]
  exact hψ.eq_zero_iff hx hy hz

/-- Pointwise agreement on $[0, \infty)^3$ preserves `IsZeroDetecting3` in both directions. -/
theorem isZeroDetecting3_congr {ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℝ}
    (heq : ∀ x ≥ 0, ∀ y ≥ 0, ∀ z ≥ 0, ψ₁ x y z = ψ₂ x y z) :
    IsZeroDetecting3 ψ₁ ↔ IsZeroDetecting3 ψ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr fun x hx y hy z hz ↦ (heq x hx y hy z hz).symm⟩

/-- Positive linear combinations $(x, y, z) \mapsto a x + b y + c z$ with $a, b, c > 0$ satisfy
`IsZeroDetecting3`. -/
theorem isZeroDetecting3_const_mul_add {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsZeroDetecting3 (fun x y z : ℝ ↦ a * x + b * y + c * z) := by
  rw [isZeroDetecting3_iff]
  refine ⟨(((continuous_const.mul continuous_fst).add
      (continuous_const.mul (continuous_fst.comp continuous_snd))).add
      (continuous_const.mul (continuous_snd.comp continuous_snd))).continuousOn,
    fun x hx y hy z hz ↦ by positivity, fun x hx y hy z hz ↦ ?_⟩
  constructor
  · intro h
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ring

/-- Three-variable addition $(x, y, z) \mapsto x + y + z$ satisfies `IsZeroDetecting3`. -/
theorem isZeroDetecting3_add : IsZeroDetecting3 (fun x y z : ℝ ↦ x + y + z) := by
  refine (isZeroDetecting3_const_mul_add zero_lt_one zero_lt_one zero_lt_one).congr
    fun x _ y _ z _ ↦ ?_
  ring

/-- The identically zero map fails `IsZeroDetecting3`. -/
theorem not_isZeroDetecting3_const_zero : ¬ IsZeroDetecting3 (fun _ _ _ : ℝ ↦ 0) :=
  fun hψ ↦ one_ne_zero ((hψ.eq_zero_iff zero_le_one zero_le_one zero_le_one).mp rfl).1

/-- The partial sum $(x, y, z) \mapsto x + y$ fails `IsZeroDetecting3` because it vanishes at
$(0, 0, 1)$. -/
theorem not_isZeroDetecting3_fst_add_snd : ¬ IsZeroDetecting3 (fun x y _ : ℝ ↦ x + y) := by
  intro hψ
  have h := (hψ.eq_zero_iff le_rfl le_rfl zero_le_one).mp (add_zero 0)
  exact one_ne_zero h.2.2

/-- Non-vacuity witness: there exists a three-variable zero-detecting control function. -/
theorem exists_isZeroDetecting3 : ∃ ψ : ℝ → ℝ → ℝ → ℝ, IsZeroDetecting3 ψ :=
  ⟨fun x y z ↦ x + y + z, isZeroDetecting3_add⟩

/-- Non-tautology witness: there exists a three-variable function failing `IsZeroDetecting3`. -/
theorem exists_not_isZeroDetecting3 : ∃ ψ : ℝ → ℝ → ℝ → ℝ, ¬ IsZeroDetecting3 ψ :=
  ⟨fun x y _ ↦ x + y, not_isZeroDetecting3_fst_add_snd⟩

end ZeroDetectingControls
