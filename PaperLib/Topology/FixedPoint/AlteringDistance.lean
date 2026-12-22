module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Altering Distance Functions, Contractive Gauges, and USC Majorization

This module develops unary distance-control gauges on $\mathbb{R}_{\ge 0}$ for metric fixed-point
theory:

1. **Khan–Swaleh–Sessa altering distance functions** (`IsAlteringDistance`, `alteringDistanceSet`),
   sequential zero reflection, closure under composition and positive scaling, and the sharp power
   classification $t \mapsto t^p \in \mathrm{IsAlteringDistance} \iff p > 0$.
2. **Sublinear and continuous contractive gauges** (`IsSublinearGauge`, `IsContractiveGauge`,
   `contractiveGaugeSet`), fixed-point elimination, and canonical linear and rational gauges.
3. **Upper semicontinuous contractive-gauge majorization**
   (`exists_contractiveGauge_of_upperSemicontinuous`,
   `exists_monotone_continuous_lt_id_iff_map_zero`)
   via infimal convolution, together with the boundary jump-at-zero obstruction (`uscJumpAtZero`).

## Main declarations

- `IsAlteringDistance`, `alteringDistanceSet`, `IsAlteringDistance.tendsto_atTop_zero_iff`,
  `isAlteringDistance_rpow_iff`: altering distance functions on $\mathbb{R}_{\ge 0}$.
- `IsContractiveGauge`, `contractiveGaugeSet`, `IsSublinearGauge`,
  `isContractiveGauge_const_mul_iff`, `isContractiveGauge_div_one_add`: contractive and sublinear
  comparison gauges on $\mathbb{R}_{\ge 0}$.
- `exists_contractiveGauge_of_upperSemicontinuous`, `map_zero_eq_zero_of_continuous_ge_lt_id`,
  `exists_monotone_continuous_lt_id_iff_map_zero`, `uscJumpAtZero`,
  `not_exists_continuous_ge_uscJumpAtZero_lt_id`: upper semicontinuous contractive-gauge
  majorization and boundary necessity at $0$.

## References

* Babu G. V. R., Alemayehu G. Negash, Meaza F. Bogale, *Common Fixed Points for Weakly
  Compatible Mappings via Bivariate Auxiliary Functions*, arXiv:2508.08260 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Function
open scoped NNReal

section AlteringDistance

variable {φ : ℝ≥0 → ℝ≥0}

/-- A map $\varphi : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ is a *Khan–Swaleh–Sessa altering
distance function* if $\varphi(t) = 0 \iff t = 0$ for all $t \in \mathbb{R}_{\ge 0}$, $\varphi$ is
continuous, and $\varphi$ is nondecreasing. -/
def IsAlteringDistance (φ : ℝ≥0 → ℝ≥0) : Prop :=
  (∀ t, φ t = 0 ↔ t = 0) ∧ Continuous φ ∧ Monotone φ

/-- Unfolding identity for `IsAlteringDistance`. -/
lemma isAlteringDistance_def (φ : ℝ≥0 → ℝ≥0) :
    IsAlteringDistance φ = ((∀ t, φ t = 0 ↔ t = 0) ∧ Continuous φ ∧ Monotone φ) := rfl

/-- Unfolding characterization of `IsAlteringDistance φ`. -/
@[grind =]
lemma isAlteringDistance_iff :
    IsAlteringDistance φ ↔ (∀ t, φ t = 0 ↔ t = 0) ∧ Continuous φ ∧ Monotone φ := Iff.rfl

/-- The set of all Khan–Swaleh–Sessa altering distance functions on $\mathbb{R}_{\ge 0}$. -/
def alteringDistanceSet : Set (ℝ≥0 → ℝ≥0) := {φ | IsAlteringDistance φ}

/-- Unfolding identity for `alteringDistanceSet`. -/
lemma alteringDistanceSet_def : alteringDistanceSet = {φ | IsAlteringDistance φ} := rfl

/-- Membership characterization for `alteringDistanceSet`. -/
@[simp, grind =] lemma mem_alteringDistanceSet_iff :
    φ ∈ alteringDistanceSet ↔ IsAlteringDistance φ := Iff.rfl

/-- An altering distance function vanishes at $t$ if and only if $t = 0$. -/
theorem IsAlteringDistance.map_eq_zero_iff (hφ : IsAlteringDistance φ) {t : ℝ≥0} :
    φ t = 0 ↔ t = 0 := hφ.1 t

/-- Every altering distance function is continuous on $\mathbb{R}_{\ge 0}$. -/
theorem IsAlteringDistance.continuous (hφ : IsAlteringDistance φ) : Continuous φ := hφ.2.1

/-- Every altering distance function is nondecreasing on $\mathbb{R}_{\ge 0}$. -/
theorem IsAlteringDistance.monotone (hφ : IsAlteringDistance φ) : Monotone φ := hφ.2.2

/-- Every altering distance function maps $0$ to $0$. -/
theorem IsAlteringDistance.map_zero (hφ : IsAlteringDistance φ) : φ 0 = 0 :=
  hφ.map_eq_zero_iff.mpr rfl

/-- An altering distance function is strictly positive at $t$ if and only if $t > 0$. -/
theorem IsAlteringDistance.pos_iff (hφ : IsAlteringDistance φ) {t : ℝ≥0} : 0 < φ t ↔ 0 < t := by
  simp only [pos_iff_ne_zero, ne_eq, hφ.map_eq_zero_iff]

/-- Sequential zero reflection for altering distance gauges: $\varphi(u_n) \to 0 \iff u_n \to 0$. -/
theorem IsAlteringDistance.tendsto_atTop_zero_iff (hφ : IsAlteringDistance φ) {u : ℕ → ℝ≥0} :
    Tendsto (fun n ↦ φ (u n)) atTop (nhds 0) ↔ Tendsto u atTop (nhds 0) := by
  refine ⟨fun hφu ↦ tendsto_order.mpr ⟨fun b hb ↦ (not_lt_of_ge zero_le hb).elim, fun b hb ↦ ?_⟩,
    fun hu ↦ by simpa only [Function.comp_def, hφ.map_zero] using (hφ.continuous.tendsto 0).comp hu⟩
  filter_upwards [hφu.eventually (Iio_mem_nhds (hφ.pos_iff.mpr hb))] with n hn
  exact lt_of_not_ge fun hge ↦ not_le_of_gt hn (hφ.monotone hge)

/-- Composition of two altering distance functions is an altering distance function. -/
theorem IsAlteringDistance.comp {φ₁ φ₂ : ℝ≥0 → ℝ≥0} (hφ₁ : IsAlteringDistance φ₁)
    (hφ₂ : IsAlteringDistance φ₂) : IsAlteringDistance (φ₁ ∘ φ₂) :=
  ⟨fun t ↦ (hφ₁.map_eq_zero_iff (t := φ₂ t)).trans hφ₂.map_eq_zero_iff,
    hφ₁.continuous.comp hφ₂.continuous, hφ₁.monotone.comp hφ₂.monotone⟩

/-- Scaling an altering distance function by $c > 0$ preserves `IsAlteringDistance`. -/
theorem IsAlteringDistance.const_mul (hφ : IsAlteringDistance φ) {c : ℝ≥0} (hc : 0 < c) :
    IsAlteringDistance (fun t ↦ c * φ t) :=
  ⟨fun _ ↦ (mul_eq_zero.trans (or_iff_right hc.ne')).trans hφ.map_eq_zero_iff,
    continuous_const.mul hφ.continuous,
    fun _ _ hst ↦ mul_le_mul_of_nonneg_left (hφ.monotone hst) zero_le⟩

/-- The identity function on $\mathbb{R}_{\ge 0}$ is an altering distance function. -/
@[simp] theorem isAlteringDistance_id : IsAlteringDistance id :=
  ⟨fun _ ↦ Iff.rfl, continuous_id, monotone_id⟩

/-- For every $p > 0$, $t \mapsto t^p$ on $\mathbb{R}_{\ge 0}$ is an altering distance function. -/
theorem isAlteringDistance_rpow {p : ℝ} (hp : 0 < p) :
    IsAlteringDistance (fun t : ℝ≥0 ↦ t ^ p) :=
  ⟨fun _ ↦ NNReal.rpow_eq_zero hp.ne', NNReal.continuous_rpow_const hp.le,
    fun _ _ hst ↦ NNReal.rpow_le_rpow hst hp.le⟩

/-- For $p \le 0$, $t \mapsto t^p$ on $\mathbb{R}_{\ge 0}$ fails `IsAlteringDistance`. -/
theorem not_isAlteringDistance_rpow_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    ¬ IsAlteringDistance (fun t : ℝ≥0 ↦ t ^ p) := by
  intro hφ
  rcases eq_or_lt_of_le hp with rfl | hneg
  · have h0 := hφ.map_zero; simp at h0
  · have hlt : (2 : ℝ) ^ p < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hneg
    have hle : (1 : ℝ) ≤ (2 : ℝ) ^ p := by
      simpa using NNReal.coe_le_coe.mpr (hφ.monotone one_le_two)
    linarith

/-- Exact parameter classification: $t \mapsto t^p$ satisfies `IsAlteringDistance` iff $p > 0$. -/
theorem isAlteringDistance_rpow_iff {p : ℝ} :
    IsAlteringDistance (fun t : ℝ≥0 ↦ t ^ p) ↔ 0 < p :=
  ⟨fun h ↦ lt_of_not_ge fun hp ↦ not_isAlteringDistance_rpow_of_nonpos hp h,
    isAlteringDistance_rpow⟩

/-- The identically zero map on $\mathbb{R}_{\ge 0}$ is not an altering distance function. -/
@[simp] theorem not_isAlteringDistance_const_zero : ¬ IsAlteringDistance (fun _ : ℝ≥0 ↦ 0) :=
  fun hφ ↦ one_ne_zero (hφ.map_eq_zero_iff.mp rfl)

end AlteringDistance

section ContractiveAndSublinearGauges

variable {φ : ℝ≥0 → ℝ≥0}

/-- A map $\varphi : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ is a *contractive gauge* if it is
nondecreasing and continuous and satisfies $0 < \varphi(t) < t$ for every $t > 0$. -/
def IsContractiveGauge (φ : ℝ≥0 → ℝ≥0) : Prop :=
  (Monotone φ ∧ Continuous φ) ∧ ∀ t > 0, 0 < φ t ∧ φ t < t

/-- Unfolding identity for `IsContractiveGauge`. -/
lemma isContractiveGauge_def (φ : ℝ≥0 → ℝ≥0) :
    IsContractiveGauge φ = ((Monotone φ ∧ Continuous φ) ∧ ∀ t > 0, 0 < φ t ∧ φ t < t) := rfl

/-- Unfolding characterization of `IsContractiveGauge φ`. -/
@[grind =] lemma isContractiveGauge_iff :
    IsContractiveGauge φ ↔ (Monotone φ ∧ Continuous φ) ∧ ∀ t > 0, 0 < φ t ∧ φ t < t := Iff.rfl

/-- The set $\Phi$ of all contractive gauges on $\mathbb{R}_{\ge 0}$. -/
def contractiveGaugeSet : Set (ℝ≥0 → ℝ≥0) := {φ | IsContractiveGauge φ}

/-- Unfolding identity for `contractiveGaugeSet`. -/
lemma contractiveGaugeSet_def : contractiveGaugeSet = {φ | IsContractiveGauge φ} := rfl

/-- Membership characterization for `contractiveGaugeSet`. -/
@[simp, grind =] lemma mem_contractiveGaugeSet_iff :
    φ ∈ contractiveGaugeSet ↔ IsContractiveGauge φ := Iff.rfl

/-- A map $\varphi : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ is a *sublinear gauge* if it is
nondecreasing and continuous and satisfies $\varphi(t) < t$ for every $t > 0$. -/
def IsSublinearGauge (φ : ℝ≥0 → ℝ≥0) : Prop :=
  Monotone φ ∧ Continuous φ ∧ ∀ t > 0, φ t < t

/-- Unfolding identity for `IsSublinearGauge`. -/
lemma isSublinearGauge_def (φ : ℝ≥0 → ℝ≥0) :
    IsSublinearGauge φ = (Monotone φ ∧ Continuous φ ∧ ∀ t > 0, φ t < t) := rfl

/-- Unfolding characterization of `IsSublinearGauge φ`. -/
@[grind =] lemma isSublinearGauge_iff :
    IsSublinearGauge φ ↔ Monotone φ ∧ Continuous φ ∧ ∀ t > 0, φ t < t := Iff.rfl

/-- Every contractive gauge is nondecreasing. -/
theorem IsContractiveGauge.monotone (hφ : IsContractiveGauge φ) : Monotone φ := hφ.1.1

/-- Every contractive gauge is continuous. -/
theorem IsContractiveGauge.continuous (hφ : IsContractiveGauge φ) : Continuous φ := hφ.1.2

/-- Every contractive gauge takes strictly positive values on $(0, \infty)$. -/
theorem IsContractiveGauge.pos (hφ : IsContractiveGauge φ) {t : ℝ≥0} (ht : 0 < t) : 0 < φ t :=
  (hφ.2 t ht).1

/-- Every contractive gauge satisfies $\varphi(t) < t$ for all $t > 0$. -/
theorem IsContractiveGauge.lt_self (hφ : IsContractiveGauge φ) {t : ℝ≥0} (ht : 0 < t) : φ t < t :=
  (hφ.2 t ht).2

/-- Every sublinear gauge is nondecreasing. -/
theorem IsSublinearGauge.monotone (hφ : IsSublinearGauge φ) : Monotone φ := hφ.1

/-- Every sublinear gauge is continuous. -/
theorem IsSublinearGauge.continuous (hφ : IsSublinearGauge φ) : Continuous φ := hφ.2.1

/-- Every sublinear gauge satisfies $\varphi(t) < t$ for all $t > 0$. -/
theorem IsSublinearGauge.lt_self (hφ : IsSublinearGauge φ) {t : ℝ≥0} (ht : 0 < t) : φ t < t :=
  hφ.2.2 t ht

/-- Every contractive gauge is a sublinear gauge. -/
theorem IsContractiveGauge.isSublinearGauge (hφ : IsContractiveGauge φ) : IsSublinearGauge φ :=
  ⟨hφ.monotone, hφ.continuous, fun _ ht ↦ hφ.lt_self ht⟩

/-- Every sublinear gauge vanishes at $0$. -/
theorem IsSublinearGauge.map_zero (hφ : IsSublinearGauge φ) : φ 0 = 0 :=
  by_contra fun hne ↦ (lt_of_le_of_lt (hφ.monotone zero_le)
    (hφ.lt_self (pos_iff_ne_zero.mpr hne))).false

/-- Every contractive gauge vanishes at $0$. -/
theorem IsContractiveGauge.map_zero (hφ : IsContractiveGauge φ) : φ 0 = 0 :=
  hφ.isSublinearGauge.map_zero

/-- Every contractive gauge is a Khan–Swaleh–Sessa altering distance function. -/
theorem IsContractiveGauge.isAlteringDistance (hφ : IsContractiveGauge φ) :
    IsAlteringDistance φ :=
  ⟨fun _ ↦ ⟨fun h0 ↦ by_contra fun hne ↦ (hφ.pos (pos_iff_ne_zero.mpr hne)).ne' h0,
      fun ht ↦ ht ▸ hφ.map_zero⟩, hφ.continuous, hφ.monotone⟩

/-- Every sublinear gauge satisfies $\varphi(t) \le t$ for all $t \in \mathbb{R}_{\ge 0}$. -/
theorem IsSublinearGauge.apply_le_self (hφ : IsSublinearGauge φ) (t : ℝ≥0) : φ t ≤ t :=
  (eq_or_lt_of_le (zero_le : 0 ≤ t)).elim (fun h ↦ by simp [← h, hφ.map_zero])
    fun ht ↦ (hφ.lt_self ht).le

/-- Every contractive gauge satisfies $\varphi(t) \le t$ for all $t \in \mathbb{R}_{\ge 0}$. -/
theorem IsContractiveGauge.apply_le_self (hφ : IsContractiveGauge φ) (t : ℝ≥0) : φ t ≤ t :=
  hφ.isSublinearGauge.apply_le_self t

/-- Post-fixed-point elimination for sublinear gauges: if $t \le \varphi(t)$, then $t = 0$. -/
theorem IsSublinearGauge.eq_zero_of_le_apply (hφ : IsSublinearGauge φ) {t : ℝ≥0} (h : t ≤ φ t) :
    t = 0 := by_contra fun hne ↦ (lt_of_le_of_lt h (hφ.lt_self (pos_iff_ne_zero.mpr hne))).false

/-- Post-fixed-point elimination for contractive gauges: if $t \le \varphi(t)$, then $t = 0$. -/
theorem IsContractiveGauge.eq_zero_of_le_apply (hφ : IsContractiveGauge φ) {t : ℝ≥0}
    (h : t ≤ φ t) : t = 0 := hφ.isSublinearGauge.eq_zero_of_le_apply h

/-- For $r < 1$, the linear map $t \mapsto r t$ is a sublinear gauge on $\mathbb{R}_{\ge 0}$. -/
theorem isSublinearGauge_const_mul {r : ℝ≥0} (hr : r < 1) :
    IsSublinearGauge (fun t : ℝ≥0 ↦ r * t) :=
  ⟨fun _ _ hst ↦ mul_le_mul_of_nonneg_left hst zero_le, continuous_const.mul continuous_id,
    fun _ ht ↦ by simpa using mul_lt_mul_of_pos_right hr ht⟩

/-- The identically zero map $t \mapsto 0$ on $\mathbb{R}_{\ge 0}$ is a sublinear gauge. -/
theorem isSublinearGauge_const_zero : IsSublinearGauge (fun _ : ℝ≥0 ↦ 0) := by
  simpa using isSublinearGauge_const_mul (r := 0) zero_lt_one

/-- The identity map on $\mathbb{R}_{\ge 0}$ is not a sublinear gauge. -/
@[simp] theorem not_isSublinearGauge_id : ¬ IsSublinearGauge id :=
  fun hφ ↦ (hφ.lt_self zero_lt_one).false

/-- The identically zero map on $\mathbb{R}_{\ge 0}$ is not a contractive gauge. -/
@[simp] theorem not_isContractiveGauge_const_zero : ¬ IsContractiveGauge (fun _ : ℝ≥0 ↦ 0) :=
  fun hφ ↦ (hφ.pos zero_lt_one).false

/-- For $0 < r < 1$, the linear map $t \mapsto r t$ is a contractive gauge. -/
theorem isContractiveGauge_const_mul {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r < 1) :
    IsContractiveGauge (fun t : ℝ≥0 ↦ r * t) :=
  ⟨⟨fun _ _ hst ↦ mul_le_mul_of_nonneg_left hst zero_le, continuous_const.mul continuous_id⟩,
    fun _ ht ↦ ⟨mul_pos hr0 ht, by simpa using mul_lt_mul_of_pos_right hr1 ht⟩⟩

/-- Parameter classification: $t \mapsto r t$ satisfies `IsContractiveGauge` iff $0 < r < 1$. -/
theorem isContractiveGauge_const_mul_iff {r : ℝ≥0} :
    IsContractiveGauge (fun t : ℝ≥0 ↦ r * t) ↔ 0 < r ∧ r < 1 :=
  ⟨fun hφ ↦ ⟨by simpa using hφ.pos zero_lt_one, by simpa using hφ.lt_self zero_lt_one⟩,
    fun ⟨hr0, hr1⟩ ↦ isContractiveGauge_const_mul hr0 hr1⟩

/-- The rational gauge $t \mapsto t / (1 + t)$ belongs to `contractiveGaugeSet`. -/
theorem isContractiveGauge_div_one_add :
    IsContractiveGauge (fun t : ℝ≥0 ↦ t / (1 + t)) := by
  refine ⟨⟨fun a b hab ↦ ?_,
      continuous_id.div (continuous_const.add continuous_id) fun _ ↦ by positivity⟩,
    fun t ht ↦ ?_⟩
  · rw [← NNReal.coe_le_coe]; push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [NNReal.coe_le_coe.mpr hab]
  · have hden : (1 : ℝ≥0) < 1 + t := lt_add_of_pos_right 1 ht
    exact ⟨div_pos ht (zero_lt_one.trans hden), div_lt_self ht hden⟩

end ContractiveAndSublinearGauges

section USCMajorization

/-- **Upper Semicontinuous Contractive-Gauge Majorization**: if $\psi : \mathbb{R}_{\ge 0} \to
\mathbb{R}_{\ge 0}$ is upper semicontinuous, satisfies $\psi(0) = 0$, and satisfies $\psi(t) < t$
for all $t \ne 0$, then there exists a contractive gauge $\varphi \in \Phi$ (`contractiveGaugeSet`)
such that $\psi(t) \le \varphi(t)$ for every $t \in \mathbb{R}_{\ge 0}$. -/
theorem exists_contractiveGauge_of_upperSemicontinuous {ψ : ℝ≥0 → ℝ≥0}
    (hψ_usc : UpperSemicontinuous ψ) (hψ0 : ψ 0 = 0) (hψ_lt : ∀ t : ℝ≥0, t ≠ 0 → ψ t < t) :
    ∃ φ ∈ contractiveGaugeSet, ∀ t : ℝ≥0, ψ t ≤ φ t := by
  have hψ_le : ∀ s : ℝ≥0, (ψ s : ℝ) ≤ (s : ℝ) := fun s ↦
    if hs : s = 0 then by simp [hs, hψ0] else NNReal.coe_le_coe.mpr (hψ_lt s hs).le
  let F : ℝ≥0 → ℝ≥0 → ℝ := fun t s ↦ ((s : ℝ) - (ψ s : ℝ)) / 2 + |(t : ℝ) - (s : ℝ)| / 2
  have hF_nonneg : ∀ t s : ℝ≥0, 0 ≤ F t s := fun _ s ↦
    add_nonneg (div_nonneg (sub_nonneg.mpr (hψ_le s)) zero_le_two)
      (div_nonneg (abs_nonneg _) zero_le_two)
  have hbdd : ∀ t : ℝ≥0, BddBelow (range (F t)) := fun t ↦
    ⟨0, by rintro _ ⟨s, rfl⟩; exact hF_nonneg t s⟩
  let h : ℝ≥0 → ℝ := fun t ↦ sInf (range (F t))
  have hh_le_half : ∀ t : ℝ≥0, h t ≤ (t : ℝ) / 2 := fun t ↦
    (csInf_le (hbdd t) ⟨0, rfl⟩).trans_eq (by simp [F, hψ0])
  have hh_le_gap : ∀ t : ℝ≥0, h t ≤ (t : ℝ) - (ψ t : ℝ) := fun t ↦ by
    have hlet : h t ≤ ((t : ℝ) - (ψ t : ℝ)) / 2 :=
      (csInf_le (hbdd t) ⟨t, rfl⟩).trans_eq (by simp [F])
    linarith [sub_nonneg.mpr (hψ_le t)]
  have hh_lip_sub : ∀ t₁ t₂ : ℝ≥0, h t₁ - h t₂ ≤ |(t₁ : ℝ) - (t₂ : ℝ)| / 2 := fun t₁ t₂ ↦ by
    suffices h t₁ - |(t₁ : ℝ) - (t₂ : ℝ)| / 2 ≤ h t₂ by linarith
    refine le_csInf (range_nonempty (F t₂)) ?_
    rintro _ ⟨s, rfl⟩
    have h1 : h t₁ ≤ F t₁ s := csInf_le (hbdd t₁) ⟨s, rfl⟩
    have htri := abs_sub_le (t₁ : ℝ) (t₂ : ℝ) (s : ℝ)
    dsimp only [F] at h1 ⊢; linarith
  have hh_cont : Continuous h := Metric.continuous_iff.mpr fun t₁ ε hε ↦ ⟨ε, hε, fun t₂ ht₂ ↦ by
    rw [NNReal.dist_eq] at ht₂; rw [Real.dist_eq]
    have h2 := hh_lip_sub t₁ t₂; rw [abs_sub_comm (t₁ : ℝ) (t₂ : ℝ)] at h2
    have habs := abs_sub_le_iff.mpr ⟨hh_lip_sub t₂ t₁, h2⟩
    linarith [abs_nonneg ((t₂ : ℝ) - (t₁ : ℝ))]⟩
  let φ : ℝ≥0 → ℝ≥0 := fun t ↦ Real.toNNReal ((t : ℝ) - h t)
  have hφ_coe : ∀ t : ℝ≥0, (φ t : ℝ) = (t : ℝ) - h t := fun t ↦
    Real.coe_toNNReal _ (by linarith [hh_le_half t, NNReal.coe_nonneg t])
  have hφ_mono : Monotone φ := fun t₁ t₂ ht ↦ by
    rw [← NNReal.coe_le_coe, hφ_coe, hφ_coe]
    have ht_real : (t₁ : ℝ) ≤ (t₂ : ℝ) := NNReal.coe_le_coe.mpr ht
    have hdiff := hh_lip_sub t₂ t₁
    rw [abs_of_nonneg (sub_nonneg.mpr ht_real)] at hdiff; linarith
  have hφ_cont : Continuous φ :=
    continuous_real_toNNReal.comp (NNReal.continuous_coe.sub hh_cont)
  have hφ_ge : ∀ t : ℝ≥0, ψ t ≤ φ t := fun t ↦ by
    rw [← NNReal.coe_le_coe, hφ_coe]; linarith [hh_le_gap t]
  have hφ_pos : ∀ t : ℝ≥0, 0 < t → 0 < φ t := fun t ht ↦ by
    rw [← NNReal.coe_pos, hφ_coe]; linarith [hh_le_half t, NNReal.coe_pos.mpr ht]
  have hneg_lsc : LowerSemicontinuous (fun s : ℝ≥0 ↦ -(ψ s : ℝ)) :=
    continuous_neg.comp_upperSemicontinuous_antitone
      (NNReal.continuous_coe.comp_upperSemicontinuous hψ_usc fun _ _ hxy ↦ hxy)
      fun _ _ hxy ↦ neg_le_neg hxy
  have hgap_lsc : LowerSemicontinuous (fun s : ℝ≥0 ↦ ((s : ℝ) - (ψ s : ℝ)) / 2) := by
    have hdiv := (continuous_id.div_const (2 : ℝ)).comp_lowerSemicontinuous
      (NNReal.continuous_coe.lowerSemicontinuous.add hneg_lsc)
      fun _ _ hxy ↦ div_le_div_of_nonneg_right hxy zero_le_two
    simpa [Function.comp_def, sub_eq_add_neg] using hdiv
  have hh_pos : ∀ t : ℝ≥0, 0 < t → 0 < h t := fun t ht ↦ by
    have ht_real : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
    have hFt_lsc : LowerSemicontinuous (F t) := hgap_lsc.add
      ((((continuous_const.sub NNReal.continuous_coe).abs).div_const 2).lowerSemicontinuous)
    let K : Set ℝ≥0 := Icc (t / 2) (3 * t / 2)
    have hK_ne : K.Nonempty := ⟨t, by
      refine ⟨?_, ?_⟩ <;> · rw [← NNReal.coe_le_coe]; push_cast; linarith⟩
    obtain ⟨s₀, hs₀K, hs₀_min⟩ :=
      (hFt_lsc.lowerSemicontinuousOn K).exists_isMinOn hK_ne isCompact_Icc
    have hs₀_lt : (ψ s₀ : ℝ) < (s₀ : ℝ) :=
      NNReal.coe_lt_coe.mpr (hψ_lt s₀ (lt_of_lt_of_le (half_pos ht) hs₀K.1).ne')
    have hFs₀_pos : 0 < F t s₀ := by
      have h1 := half_pos (sub_pos.mpr hs₀_lt)
      have h2 : 0 ≤ |(t : ℝ) - (s₀ : ℝ)| / 2 := div_nonneg (abs_nonneg _) zero_le_two
      dsimp only [F]; linarith
    refine lt_of_lt_of_le (lt_min hFs₀_pos (by positivity : 0 < (t : ℝ) / 4))
      (le_csInf (range_nonempty (F t)) ?_)
    rintro _ ⟨s, rfl⟩
    by_cases hsK : s ∈ K
    · exact (min_le_left _ _).trans (hs₀_min hsK)
    · refine (min_le_right _ _).trans ?_
      have hout : s < t / 2 ∨ 3 * t / 2 < s := by
        rw [mem_Icc, not_and_or] at hsK; exact hsK.imp not_le.mp not_le.mp
      have habs : (t : ℝ) / 2 ≤ |(t : ℝ) - (s : ℝ)| := by
        rcases hout with hlt | hgt
        · have hlt_r : (s : ℝ) < (t : ℝ) / 2 := by simpa using NNReal.coe_lt_coe.mpr hlt
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hgt_r : 3 * (t : ℝ) / 2 < (s : ℝ) := by simpa using NNReal.coe_lt_coe.mpr hgt
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      have hgap := div_nonneg (sub_nonneg.mpr (hψ_le s)) zero_le_two
      dsimp only [F]; linarith
  refine ⟨φ, mem_contractiveGaugeSet_iff.mpr ⟨⟨hφ_mono, hφ_cont⟩, fun t ht ↦ ⟨hφ_pos t ht, ?_⟩⟩,
    hφ_ge⟩
  rw [← NNReal.coe_lt_coe, hφ_coe]; linarith [hh_pos t ht]

/-- Boundary necessity at $0$: if a continuous map $\varphi : \mathbb{R}_{\ge 0} \to
\mathbb{R}_{\ge 0}$ majorizes $\psi$ everywhere and satisfies $\varphi(t) < t$ for all $t \ne 0$,
then $\psi(0) = 0$. -/
theorem map_zero_eq_zero_of_continuous_ge_lt_id {ψ φ : ℝ≥0 → ℝ≥0} (hcont : Continuous φ)
    (hle : ∀ t, ψ t ≤ φ t) (hlt : ∀ t, t ≠ 0 → φ t < t) : ψ 0 = 0 := by
  let u : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1)⁻¹
  have hu_ne : ∀ n, u n ≠ 0 := fun _ ↦ inv_ne_zero (by positivity)
  have hu_zero : Tendsto u atTop (nhds 0) :=
    NNReal.tendsto_coe.mp (by simpa [u] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hφ_zero : φ 0 ≤ 0 :=
    le_of_tendsto_of_tendsto ((hcont.tendsto 0).comp hu_zero) hu_zero
      (Eventually.of_forall fun n ↦ (hlt (u n) (hu_ne n)).le)
  exact le_antisymm ((hle 0).trans hφ_zero) zero_le

/-- Sharp characterization of monotone continuous strict-diagonal majorization for upper
semicontinuous maps $\psi : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ satisfying $\psi(t) < t$ on
$(0, \infty)$: a monotone continuous majorant $\varphi$ with $\varphi(t) < t$ for $t \ne 0$ exists
if and only if $\psi(0) = 0$. -/
theorem exists_monotone_continuous_lt_id_iff_map_zero {ψ : ℝ≥0 → ℝ≥0}
    (hψ_usc : UpperSemicontinuous ψ) (hψ_lt : ∀ t : ℝ≥0, t ≠ 0 → ψ t < t) :
    (∃ φ : ℝ≥0 → ℝ≥0, Monotone φ ∧ Continuous φ ∧ (∀ t, ψ t ≤ φ t) ∧ ∀ t, t ≠ 0 → φ t < t) ↔
      ψ 0 = 0 := by
  refine ⟨fun ⟨φ, _, hcont, hle, hlt⟩ ↦ map_zero_eq_zero_of_continuous_ge_lt_id hcont hle hlt,
    fun hψ0 ↦ ?_⟩
  obtain ⟨φ, hφ_mem, hle⟩ := exists_contractiveGauge_of_upperSemicontinuous hψ_usc hψ0 hψ_lt
  have hφ : IsContractiveGauge φ := mem_contractiveGaugeSet_iff.mp hφ_mem
  exact ⟨φ, hφ.monotone, hφ.continuous, hle, fun _ ht ↦ hφ.lt_self (pos_iff_ne_zero.mpr ht)⟩

/-- Canonical jump-at-zero upper semicontinuous map $\psi_0(t) = 1$ for $t = 0$ and $t / 2$ for
$t \ne 0$ demonstrating the necessity of $\psi(0) = 0$ for continuous sub-diagonal majorization. -/
noncomputable def uscJumpAtZero (t : ℝ≥0) : ℝ≥0 := if t = 0 then 1 else t / 2

/-- Unfolding identity for `uscJumpAtZero`. -/
lemma uscJumpAtZero_def : uscJumpAtZero = fun t : ℝ≥0 ↦ if t = 0 then 1 else t / 2 := rfl

/-- Evaluation formula for `uscJumpAtZero t`. -/
lemma uscJumpAtZero_apply (t : ℝ≥0) : uscJumpAtZero t = if t = 0 then 1 else t / 2 := rfl

/-- At $t = 0$, `uscJumpAtZero` evaluates to $1$. -/
@[simp, grind =] lemma uscJumpAtZero_zero : uscJumpAtZero 0 = 1 := by
  simp [uscJumpAtZero_apply]

/-- For $t \ne 0$, `uscJumpAtZero t` evaluates to $t / 2$. -/
@[simp, grind =] lemma uscJumpAtZero_of_ne_zero {t : ℝ≥0} (ht : t ≠ 0) :
    uscJumpAtZero t = t / 2 := by
  simp [uscJumpAtZero_apply, ht]

/-- `uscJumpAtZero` is upper semicontinuous on $\mathbb{R}_{\ge 0}$. -/
theorem upperSemicontinuous_uscJumpAtZero : UpperSemicontinuous uscJumpAtZero := by
  intro x y hxy
  have hhalf_cont : Continuous (fun t : ℝ≥0 ↦ t / 2) := continuous_id.div_const 2
  by_cases hx : x = 0
  · subst hx; rw [uscJumpAtZero_zero] at hxy
    have h0y : (0 : ℝ≥0) / 2 < y := by simpa using zero_lt_one.trans hxy
    filter_upwards [(hhalf_cont.tendsto 0).eventually (isOpen_Iio.mem_nhds h0y)] with t ht
    by_cases ht0 : t = 0 <;> simp [ht0, hxy, ht]
  · rw [uscJumpAtZero_of_ne_zero hx] at hxy
    filter_upwards [compl_singleton_mem_nhds hx,
      (hhalf_cont.tendsto x).eventually (isOpen_Iio.mem_nhds hxy)] with t ht_ne ht_lt
    rwa [uscJumpAtZero_of_ne_zero ht_ne]

/-- For every $t \ne 0$, `uscJumpAtZero t < t`. -/
theorem uscJumpAtZero_lt_self {t : ℝ≥0} (ht : t ≠ 0) : uscJumpAtZero t < t := by
  rw [uscJumpAtZero_of_ne_zero ht]; exact NNReal.half_lt_self ht

/-- Despite `uscJumpAtZero` being upper semicontinuous and satisfying `uscJumpAtZero t < t` on
$(0, \infty)$, no continuous function $\varphi : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ can
satisfy both $\psi_0 \le \varphi$ everywhere and $\varphi(t) < t$ for all $t \ne 0$. -/
theorem not_exists_continuous_ge_uscJumpAtZero_lt_id :
    ¬ ∃ φ : ℝ≥0 → ℝ≥0,
      Continuous φ ∧ (∀ t, uscJumpAtZero t ≤ φ t) ∧ ∀ t, t ≠ 0 → φ t < t :=
  fun ⟨_, hcont, hle, hlt⟩ ↦ one_ne_zero
    (uscJumpAtZero_zero.symm.trans (map_zero_eq_zero_of_continuous_ge_lt_id hcont hle hlt))

end USCMajorization
