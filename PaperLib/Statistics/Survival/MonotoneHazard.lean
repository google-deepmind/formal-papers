module

public import PaperLib.Statistics.Survival.Defs

import Mathlib.Analysis.Convex.Deriv

/-!
# Monotone Failure Rates (IFR and DFR)

Division-free, totalized-value-safe formulations of the increasing failure rate (`IsIFR`) and
decreasing failure rate (`IsDFR`) aging classes for real measures on `ℝ`, together with their
residual-survival quotient, cumulative-hazard convexity/concavity, and hazard-rate monotonicity
characterizations, aging-hierarchy implications (`IsIFR → IsNBU` under unit initial survival,
`IsDFR → IsNWU` unconditionally), closure under nonempty finite independent minima, and canonical
separation and sharpness witnesses.

## Main declarations

- `ProbabilityTheory.IsIFR`, `ProbabilityTheory.IsDFR`: division-free monotone failure rate classes
  on `Measure ℝ`.
- `ProbabilityTheory.isIFR_iff_antitoneOn_div`, `ProbabilityTheory.isDFR_iff_monotoneOn_div`:
  residual-survival quotient characterizations with explicit positivity guards.
- `ProbabilityTheory.isNBU_of_isIFR`, `ProbabilityTheory.isNWU_of_isDFR`,
  `ProbabilityTheory.survivalFun_pos_of_isDFR`: aging-hierarchy implications and global positivity.
- `ProbabilityTheory.isIFR_iff_convexOn_cumHazardFun`,
  `ProbabilityTheory.isDFR_iff_concaveOn_cumHazardFun`: cumulative-hazard convexity/concavity
  equivalences.
- `ProbabilityTheory.isIFR_iff_monotoneOn_hazard`,
  `ProbabilityTheory.isDFR_iff_antitoneOn_hazard`: hazard-rate monotonicity equivalences.
- `ProbabilityTheory.isIFR_min_indep`, `ProbabilityTheory.isDFR_min_indep`: closure under
  independent finite minima.
- `ProbabilityTheory.exists_isIFR_and_not_isDFR`, `ProbabilityTheory.exists_isDFR_and_not_isIFR`,
  `ProbabilityTheory.exists_isIFR_and_not_isNBU`: strict separation and sharpness witnesses.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Division-free `IsIFR` and `IsDFR` classes and aging hierarchy -/

section MonotoneHazardClasses

/-- Increasing failure rate (IFR) aging class: for all $0 \le s \le t$ and $\delta \ge 0$,
$S_\mu(t + \delta) S_\mu(s) \le S_\mu(s + \delta) S_\mu(t)$. -/
class IsIFR (μ : Measure ℝ) : Prop where
  /-- Cross-multiplied residual-survival antitonicity on `[0, ∞)`. -/
  survivalFun_mul_le :
    ∀ ⦃s t δ : ℝ⦄, 0 ≤ s → s ≤ t → 0 ≤ δ →
      survivalFun μ (t + δ) * survivalFun μ s ≤ survivalFun μ (s + δ) * survivalFun μ t

/-- Decreasing failure rate (DFR) aging class: for all $0 \le s \le t$ and $\delta \ge 0$,
$S_\mu(s + \delta) S_\mu(t) \le S_\mu(t + \delta) S_\mu(s)$. -/
class IsDFR (μ : Measure ℝ) : Prop where
  /-- Cross-multiplied residual-survival monotonicity on `[0, ∞)`. -/
  survivalFun_mul_le :
    ∀ ⦃s t δ : ℝ⦄, 0 ≤ s → s ≤ t → 0 ≤ δ →
      survivalFun μ (s + δ) * survivalFun μ t ≤ survivalFun μ (t + δ) * survivalFun μ s

/-- Characterization of `IsIFR μ` via cross-multiplied survival inequalities on `[0, ∞)`. -/
@[simp, grind =]
theorem isIFR_iff {μ : Measure ℝ} :
    IsIFR μ ↔ ∀ ⦃s t δ : ℝ⦄, 0 ≤ s → s ≤ t → 0 ≤ δ →
      survivalFun μ (t + δ) * survivalFun μ s ≤ survivalFun μ (s + δ) * survivalFun μ t :=
  ⟨fun h ↦ h.survivalFun_mul_le, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsDFR μ` via cross-multiplied survival inequalities on `[0, ∞)`. -/
@[simp, grind =]
theorem isDFR_iff {μ : Measure ℝ} :
    IsDFR μ ↔ ∀ ⦃s t δ : ℝ⦄, 0 ≤ s → s ≤ t → 0 ≤ δ →
      survivalFun μ (s + δ) * survivalFun μ t ≤ survivalFun μ (t + δ) * survivalFun μ s :=
  ⟨fun h ↦ h.survivalFun_mul_le, fun h ↦ ⟨h⟩⟩

/-- Cross-multiplied IFR survival inequality under `[IsIFR μ]`. -/
theorem survivalFun_add_mul_le (μ : Measure ℝ) [IsIFR μ] {s t δ : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hδ : 0 ≤ δ) :
    survivalFun μ (t + δ) * survivalFun μ s ≤ survivalFun μ (s + δ) * survivalFun μ t :=
  IsIFR.survivalFun_mul_le hs hst hδ

/-- Cross-multiplied DFR survival inequality under `[IsDFR μ]`. -/
theorem survivalFun_mul_le_add_mul (μ : Measure ℝ) [IsDFR μ] {s t δ : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hδ : 0 ≤ δ) :
    survivalFun μ (s + δ) * survivalFun μ t ≤ survivalFun μ (t + δ) * survivalFun μ s :=
  IsDFR.survivalFun_mul_le hs hst hδ

/-- Every `IsIFR` measure with unit initial survival `survivalFun μ 0 = 1` is `IsNBU`. -/
theorem isNBU_of_isIFR {μ : Measure ℝ} [IsIFR μ] (h0 : survivalFun μ 0 = 1) : IsNBU μ := by
  rw [isNBU_iff]; intro s t hs ht
  have h := survivalFun_add_mul_le μ (s := 0) (t := s) (δ := t) le_rfl hs ht
  rw [h0, mul_one, zero_add, mul_comm] at h
  exact h

/-- Every `IsDFR` measure is unconditionally `IsNWU`. -/
theorem isNWU_of_isDFR {μ : Measure ℝ} [IsDFR μ] : IsNWU μ := by
  rw [isNWU_iff]; intro s t hs ht
  have h := survivalFun_mul_le_add_mul μ (s := 0) (t := s) (δ := t) le_rfl hs ht
  rw [zero_add, mul_comm (survivalFun μ t)] at h
  exact h.trans (mul_le_of_le_one_right (survivalFun_nonneg μ (s + t)) (survivalFun_le_one μ 0))

/-- Any `IsDFR` measure with `0 < survivalFun μ 0` has strictly positive survival everywhere. -/
theorem survivalFun_pos_of_isDFR {μ : Measure ℝ} [IsDFR μ] (h0 : 0 < survivalFun μ 0) (t : ℝ) :
    0 < survivalFun μ t := by
  let _ : IsNWU μ := isNWU_of_isDFR
  exact survivalFun_pos_of_isNWU h0 t

/-- Residual-survival quotient characterization of `IsIFR` on `{t | 0 ≤ t ∧ 0 < survivalFun μ t}`.
-/
theorem isIFR_iff_antitoneOn_div {μ : Measure ℝ} :
    IsIFR μ ↔ ∀ ⦃δ : ℝ⦄, 0 ≤ δ →
      AntitoneOn (fun t ↦ survivalFun μ (t + δ) / survivalFun μ t)
        {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} := by
  rw [isIFR_iff]
  constructor
  · intro h δ hδ s hs t ht hst
    exact (div_le_div_iff₀ ht.2 hs.2).mpr (h hs.1 hst hδ)
  · intro h s t δ hs hst hδ
    rcases (survivalFun_nonneg μ t).eq_or_lt with ht0 | ht_pos
    · have htd0 : survivalFun μ (t + δ) = 0 :=
        le_antisymm ((antitone_survivalFun μ (le_add_of_nonneg_right hδ)).trans ht0.symm.le)
          (survivalFun_nonneg μ (t + δ))
      rw [htd0, zero_mul]
      exact mul_nonneg (survivalFun_nonneg μ (s + δ)) (survivalFun_nonneg μ t)
    · have hs_pos : 0 < survivalFun μ s := ht_pos.trans_le (antitone_survivalFun μ hst)
      exact (div_le_div_iff₀ ht_pos hs_pos).mp (h hδ ⟨hs, hs_pos⟩ ⟨hs.trans hst, ht_pos⟩ hst)

/-- Residual-survival quotient characterization of `IsDFR` when `0 < survivalFun μ 0`. -/
theorem isDFR_iff_monotoneOn_div {μ : Measure ℝ} (h0 : 0 < survivalFun μ 0) :
    IsDFR μ ↔ (∀ t ≥ 0, 0 < survivalFun μ t) ∧
      ∀ ⦃δ : ℝ⦄, 0 ≤ δ →
        MonotoneOn (fun t ↦ survivalFun μ (t + δ) / survivalFun μ t) (Set.Ici 0) := by
  constructor
  · intro h
    have hpos : ∀ t ≥ 0, 0 < survivalFun μ t := fun t _ ↦ survivalFun_pos_of_isDFR h0 t
    refine ⟨hpos, fun δ hδ s hs t ht hst ↦ ?_⟩
    exact (div_le_div_iff₀ (hpos s hs) (hpos t ht)).mpr (survivalFun_mul_le_add_mul μ hs hst hδ)
  · rintro ⟨hpos, hmono⟩
    rw [isDFR_iff]; intro s t δ hs hst hδ
    have ht : 0 ≤ t := hs.trans hst
    exact (div_le_div_iff₀ (hpos s hs) (hpos t ht)).mp (hmono hδ hs ht hst)

end MonotoneHazardClasses

/-! ### Cumulative-hazard convexity/concavity and hazard-rate monotonicity -/

section ConvexityAndHazard

private theorem convex_posSurvivalDomain (μ : Measure ℝ) :
    Convex ℝ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} :=
  Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans hz.1, hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩

private theorem convex_posPosSurvivalDomain (μ : Measure ℝ) :
    Convex ℝ {t : ℝ | 0 < t ∧ 0 < survivalFun μ t} :=
  Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans_le hz.1, hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩

private theorem rightContinuous_cumHazardFun {μ : Measure ℝ} {t : ℝ}
    (ht : 0 < survivalFun μ t) : ContinuousWithinAt (cumHazardFun μ) (Set.Ici t) t := by
  have heq : cumHazardFun μ = fun s ↦ -Real.log (survivalFun μ s) :=
    funext (cumHazardFun_def μ)
  rw [heq]
  exact ((rightContinuous_survivalFun μ t).log ht.ne').neg

private theorem dyadic_le_of_midpoint_convex {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hmid : ∀ ⦃x y : ℝ⦄, x ∈ D → y ∈ D → f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ∀ (n k : ℕ), k ≤ 2 ^ n → ∀ ⦃x y : ℝ⦄, x ∈ D → y ∈ D →
      f ((1 - (k : ℝ) / (2 : ℝ) ^ n) * x + ((k : ℝ) / (2 : ℝ) ^ n) * y) ≤
        (1 - (k : ℝ) / (2 : ℝ) ^ n) * f x + ((k : ℝ) / (2 : ℝ) ^ n) * f y := by
  intro n
  induction n with
  | zero =>
    intro k hk x y _ _
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp
  | succ n ih =>
    intro k hk x y hx hy
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmD : (x + y) / 2 ∈ D := by
      have hhalf : (2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹ * y = (x + y) / 2 := by ring
      rw [← hhalf]
      exact hD hx hy (by positivity) (by positivity) (by norm_num)
    by_cases hle : k ≤ 2 ^ n
    · have hstep := ih k hle hx hmD
      have harg : (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * x + ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * y =
          (1 - (k : ℝ) / (2 : ℝ) ^ n) * x + ((k : ℝ) / (2 : ℝ) ^ n) * ((x + y) / 2) := by
        rw [pow_succ]; field_simp; ring
      have hrhs : (1 - (k : ℝ) / (2 : ℝ) ^ n) * f x + ((k : ℝ) / (2 : ℝ) ^ n) * ((f x + f y) / 2) =
          (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * f x + ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * f y := by
        rw [pow_succ]; field_simp; ring
      rw [harg]
      refine hstep.trans (le_trans ?_ hrhs.le)
      gcongr
      exact hmid hx hy
    · push Not at hle
      set k' : ℕ := k - 2 ^ n
      have hk'le : k' ≤ 2 ^ n := by omega
      have hkcast : (k : ℝ) = (2 : ℝ) ^ n + (k' : ℝ) := by
        have hk_eq : k = 2 ^ n + k' := by omega
        exact_mod_cast hk_eq
      have hstep := ih k' hk'le hmD hy
      have harg : (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * x + ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * y =
          (1 - (k' : ℝ) / (2 : ℝ) ^ n) * ((x + y) / 2) + ((k' : ℝ) / (2 : ℝ) ^ n) * y := by
        rw [hkcast, pow_succ]; field_simp; ring
      have hrhs : (1 - (k' : ℝ) / (2 : ℝ) ^ n) * ((f x + f y) / 2) +
            ((k' : ℝ) / (2 : ℝ) ^ n) * f y =
          (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * f x + ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * f y := by
        rw [hkcast, pow_succ]; field_simp; ring
      have hcoeff : 0 ≤ 1 - (k' : ℝ) / (2 : ℝ) ^ n := by
        have : (k' : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk'le
        exact sub_nonneg.mpr ((div_le_one hpow).mpr this)
      rw [harg]
      refine hstep.trans (le_trans ?_ hrhs.le)
      gcongr
      exact hmid hx hy

private theorem convexOn_of_midpoint_of_rightContinuous {D : Set ℝ} (hD : Convex ℝ D)
    {f : ℝ → ℝ}
    (hmid : ∀ ⦃x y : ℝ⦄, x ∈ D → y ∈ D → f ((x + y) / 2) ≤ (f x + f y) / 2)
    (hrc : ∀ t ∈ D, ContinuousWithinAt f (Set.Ici t) t) : ConvexOn ℝ D f := by
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcase : ∀ ⦃u v : ℝ⦄, u ∈ D → v ∈ D → u < v → ∀ ⦃c d : ℝ⦄, 0 ≤ c → 0 ≤ d → c + d = 1 →
      f (c • u + d • v) ≤ c • f u + d • f v := by
    intro u v hu hv huv c d hc hd hcd
    have hc_eq : c = 1 - d := by linarith
    subst hc_eq
    rcases hd.eq_or_lt with rfl | hd_pos
    · simp
    · rcases (show d ≤ 1 by linarith).eq_or_lt with rfl | hd_lt
      · simp
      · set z : ℝ := (1 - d) * u + d * v
        have hzD : z ∈ D := hD hu hv (by linarith) hd_pos.le (by ring)
        let q : ℕ → ℝ := fun n ↦ ((Nat.ceil ((2 : ℝ) ^ n * d) : ℕ) : ℝ) / (2 : ℝ) ^ n
        have hq_ge : ∀ n, d ≤ q n := fun n ↦ by
          have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          exact (le_div_iff₀ hpow).mpr (by rw [mul_comm]; exact Nat.le_ceil _)
        have hq_le_one : ∀ n, Nat.ceil ((2 : ℝ) ^ n * d) ≤ 2 ^ n := fun n ↦ by
          refine Nat.ceil_le.mpr ?_
          have h1 : (2 : ℝ) ^ n * d ≤ (2 : ℝ) ^ n * 1 :=
            mul_le_mul_of_nonneg_left hd_lt.le (by positivity)
          simpa using h1
        have hq_lt : ∀ n, q n < d + (2⁻¹ : ℝ) ^ n := fun n ↦ by
          have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hlt := Nat.ceil_lt_add_one
            (mul_nonneg (by positivity) hd_pos.le : 0 ≤ (2 : ℝ) ^ n * d)
          have hdiv : q n < ((2 : ℝ) ^ n * d + 1) / (2 : ℝ) ^ n :=
            div_lt_div_of_pos_right hlt hpow
          refine hdiv.trans_eq ?_
          rw [add_div, mul_div_cancel_left₀ _ hpow.ne', one_div, inv_pow]
        have hq_tendsto : Tendsto q atTop (𝓝 d) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
            hq_ge (fun n ↦ (hq_lt n).le)
          simpa using tendsto_const_nhds.add
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))
        let zseq : ℕ → ℝ := fun n ↦ (1 - q n) * u + q n * v
        have hzseq_ge : ∀ n, z ≤ zseq n := fun n ↦ by
          have hdiff : zseq n - z = (q n - d) * (v - u) := by ring
          have : 0 ≤ (q n - d) * (v - u) :=
            mul_nonneg (sub_nonneg.mpr (hq_ge n)) (sub_nonneg.mpr huv.le)
          linarith
        have hzseq_tendsto : Tendsto zseq atTop (𝓝[≥] z) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall hzseq_ge)
          exact ((tendsto_const_nhds.sub hq_tendsto).mul_const u).add (hq_tendsto.mul_const v)
        have hfz_tendsto : Tendsto (fun n ↦ f (zseq n)) atTop (𝓝 (f z)) :=
          (hrc z hzD).tendsto.comp hzseq_tendsto
        have hrhs_tendsto :
            Tendsto (fun n ↦ (1 - q n) * f u + q n * f v) atTop (𝓝 ((1 - d) * f u + d * f v)) :=
          ((tendsto_const_nhds.sub hq_tendsto).mul_const (f u)).add (hq_tendsto.mul_const (f v))
        have hle_seq : ∀ n, f (zseq n) ≤ (1 - q n) * f u + q n * f v := fun n ↦
          dyadic_le_of_midpoint_convex hD hmid n (Nat.ceil ((2 : ℝ) ^ n * d)) (hq_le_one n) hu hv
        simpa only [smul_eq_mul, z] using
          le_of_tendsto_of_tendsto hfz_tendsto hrhs_tendsto (Eventually.of_forall hle_seq)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hcase hx hy hxy ha hb hab
  · rw [← add_smul, ← add_smul, hab, one_smul, one_smul]
  · rw [add_comm (a • x), add_comm (a • f x)]
    exact hcase hy hx hyx hb ha (by linarith)

private theorem cumHazardFun_quad_le_iff {μ : Measure ℝ} {s t δ : ℝ}
    (hst : s ≤ t) (hδ : 0 ≤ δ) (htd : 0 < survivalFun μ (t + δ)) :
    cumHazardFun μ (s + δ) + cumHazardFun μ t ≤ cumHazardFun μ (t + δ) + cumHazardFun μ s ↔
      survivalFun μ (t + δ) * survivalFun μ s ≤ survivalFun μ (s + δ) * survivalFun μ t := by
  have hs_pos : 0 < survivalFun μ s :=
    htd.trans_le (antitone_survivalFun μ (hst.trans (le_add_of_nonneg_right hδ)))
  have ht_pos : 0 < survivalFun μ t :=
    htd.trans_le (antitone_survivalFun μ (le_add_of_nonneg_right hδ))
  have hsd_pos : 0 < survivalFun μ (s + δ) :=
    htd.trans_le (antitone_survivalFun μ (add_le_add_left hst δ))
  rw [cumHazardFun_def, cumHazardFun_def, cumHazardFun_def, cumHazardFun_def,
    ← Real.log_le_log_iff (mul_pos htd hs_pos) (mul_pos hsd_pos ht_pos),
    Real.log_mul htd.ne' hs_pos.ne', Real.log_mul hsd_pos.ne' ht_pos.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem cumHazardFun_quad_ge_iff {μ : Measure ℝ} {s t δ : ℝ}
    (hst : s ≤ t) (hδ : 0 ≤ δ) (htd : 0 < survivalFun μ (t + δ)) :
    cumHazardFun μ (t + δ) + cumHazardFun μ s ≤ cumHazardFun μ (s + δ) + cumHazardFun μ t ↔
      survivalFun μ (s + δ) * survivalFun μ t ≤ survivalFun μ (t + δ) * survivalFun μ s := by
  have hs_pos : 0 < survivalFun μ s :=
    htd.trans_le (antitone_survivalFun μ (hst.trans (le_add_of_nonneg_right hδ)))
  have ht_pos : 0 < survivalFun μ t :=
    htd.trans_le (antitone_survivalFun μ (le_add_of_nonneg_right hδ))
  have hsd_pos : 0 < survivalFun μ (s + δ) :=
    htd.trans_le (antitone_survivalFun μ (add_le_add_left hst δ))
  rw [cumHazardFun_def, cumHazardFun_def, cumHazardFun_def, cumHazardFun_def,
    ← Real.log_le_log_iff (mul_pos hsd_pos ht_pos) (mul_pos htd hs_pos),
    Real.log_mul hsd_pos.ne' ht_pos.ne', Real.log_mul htd.ne' hs_pos.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem quad_le_of_convexOn {D : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ D f)
    {s t δ : ℝ} (hsD : s ∈ D) (htdD : t + δ ∈ D) (hst : s ≤ t) (hδ : 0 ≤ δ) :
    f (s + δ) + f t ≤ f (t + δ) + f s := by
  rcases hst.eq_or_lt with rfl | hst'
  · linarith
  rcases hδ.eq_or_lt with rfl | hδ'
  · simp [add_comm]
  have hden : 0 < t + δ - s := by linarith
  set lam : ℝ := (t - s) / (t + δ - s)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
  have hlam1 : 0 ≤ 1 - lam := by
    have : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
    linarith
  have ht_eq : (1 - lam) • s + lam • (t + δ) = t := by
    simp only [smul_eq_mul, lam]; field_simp; ring
  have hsd_eq : lam • s + (1 - lam) • (t + δ) = s + δ := by
    simp only [smul_eq_mul, lam]; field_simp; ring
  have h1 := hf.2 hsD htdD hlam1 hlam0 (by ring)
  have h2 := hf.2 hsD htdD hlam0 hlam1 (by ring)
  rw [ht_eq] at h1
  rw [hsd_eq] at h2
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- `IsIFR μ` is equivalent to convexity of `cumHazardFun μ` on
`{t | 0 ≤ t ∧ 0 < survivalFun μ t}`. -/
theorem isIFR_iff_convexOn_cumHazardFun {μ : Measure ℝ} :
    IsIFR μ ↔ ConvexOn ℝ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} (cumHazardFun μ) := by
  set D : Set ℝ := {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}
  constructor
  · intro h
    refine convexOn_of_midpoint_of_rightContinuous (convex_posSurvivalDomain μ) ?_
      (fun t ht ↦ rightContinuous_cumHazardFun ht.2)
    intro x y hx hy
    have hmid_ord : ∀ ⦃u v : ℝ⦄, u ∈ D → v ∈ D → u ≤ v →
        cumHazardFun μ ((u + v) / 2) ≤ (cumHazardFun μ u + cumHazardFun μ v) / 2 := by
      intro u v hu hv huv
      have hδ : 0 ≤ (v - u) / 2 := by linarith
      have h1 : u + (v - u) / 2 = (u + v) / 2 := by ring
      have h2 : (u + v) / 2 + (v - u) / 2 = v := by ring
      have hquad := (cumHazardFun_quad_le_iff (s := u) (t := (u + v) / 2) (δ := (v - u) / 2)
        (by linarith) hδ (h2.symm ▸ hv.2)).mpr
        (survivalFun_add_mul_le μ hu.1 (by linarith) hδ)
      rw [h1, h2] at hquad
      linarith
    rcases le_total x y with hxy | hyx
    · exact hmid_ord hx hy hxy
    · rw [add_comm x y, add_comm (cumHazardFun μ x)]
      exact hmid_ord hy hx hyx
  · intro hconv
    rw [isIFR_iff]; intro s t δ hs hst hδ
    rcases (survivalFun_nonneg μ (t + δ)).eq_or_lt with htd0 | htd_pos
    · rw [← htd0, zero_mul]
      exact mul_nonneg (survivalFun_nonneg μ (s + δ)) (survivalFun_nonneg μ t)
    · have hs_pos : 0 < survivalFun μ s :=
        htd_pos.trans_le (antitone_survivalFun μ (hst.trans (le_add_of_nonneg_right hδ)))
      have hsD : s ∈ D := ⟨hs, hs_pos⟩
      have htdD : t + δ ∈ D := ⟨add_nonneg (hs.trans hst) hδ, htd_pos⟩
      exact (cumHazardFun_quad_le_iff hst hδ htd_pos).mp
        (quad_le_of_convexOn hconv hsD htdD hst hδ)

/-- Under `0 < survivalFun μ 0`, `IsDFR μ` is equivalent to global positivity on `[0, ∞)` together
with concavity of `cumHazardFun μ` on `[0, ∞)`. -/
theorem isDFR_iff_concaveOn_cumHazardFun {μ : Measure ℝ} (h0 : 0 < survivalFun μ 0) :
    IsDFR μ ↔ (∀ t ≥ 0, 0 < survivalFun μ t) ∧ ConcaveOn ℝ (Set.Ici 0) (cumHazardFun μ) := by
  constructor
  · intro h
    have hpos : ∀ t ≥ 0, 0 < survivalFun μ t := fun t _ ↦ survivalFun_pos_of_isDFR h0 t
    refine ⟨hpos, neg_convexOn_iff.mp ?_⟩
    refine convexOn_of_midpoint_of_rightContinuous (convex_Ici 0) ?_
      (fun t ht ↦ (rightContinuous_cumHazardFun (hpos t ht)).neg)
    intro x y hx hy
    have hmid_ord : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v → u ≤ v →
        -cumHazardFun μ ((u + v) / 2) ≤ (-cumHazardFun μ u + -cumHazardFun μ v) / 2 := by
      intro u v hu hv huv
      have hδ : 0 ≤ (v - u) / 2 := by linarith
      have h1 : u + (v - u) / 2 = (u + v) / 2 := by ring
      have h2 : (u + v) / 2 + (v - u) / 2 = v := by ring
      have hquad := (cumHazardFun_quad_ge_iff (s := u) (t := (u + v) / 2) (δ := (v - u) / 2)
        (by linarith) hδ (h2.symm ▸ hpos v hv)).mpr
        (survivalFun_mul_le_add_mul μ hu (by linarith) hδ)
      rw [h1, h2] at hquad
      linarith
    simp only [Pi.neg_apply]
    rcases le_total x y with hxy | hyx
    · exact hmid_ord hx hy hxy
    · rw [add_comm x y, add_comm (-cumHazardFun μ x)]
      exact hmid_ord hy hx hyx
  · rintro ⟨hpos, hconc⟩
    rw [isDFR_iff]; intro s t δ hs hst hδ
    have htd : 0 ≤ t + δ := add_nonneg (hs.trans hst) hδ
    have hquad := quad_le_of_convexOn hconc.neg hs htd hst hδ
    simp only [Pi.neg_apply] at hquad
    exact (cumHazardFun_quad_ge_iff hst hδ (hpos (t + δ) htd)).mp (by linarith)

/-- Hazard-rate monotonicity characterization of `IsIFR`: when `survivalFun μ` is continuous on
`{t | 0 ≤ t ∧ 0 < survivalFun μ t}` and `cdf μ` has derivative `f t` on
`{t | 0 < t ∧ 0 < survivalFun μ t}`, `IsIFR μ` holds if and only if the hazard rate
`f t / survivalFun μ t` is monotone on `{t | 0 < t ∧ 0 < survivalFun μ t}`. -/
theorem isIFR_iff_monotoneOn_hazard {μ : Measure ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn (survivalFun μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t})
    (hderiv : ∀ t, 0 < t → 0 < survivalFun μ t → HasDerivAt (cdf μ) (f t) t) :
    IsIFR μ ↔
      MonotoneOn (fun t ↦ f t / survivalFun μ t) {t : ℝ | 0 < t ∧ 0 < survivalFun μ t} := by
  set D : Set ℝ := {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}
  set D' : Set ℝ := {t : ℝ | 0 < t ∧ 0 < survivalFun μ t}
  have hD'_sub : D' ⊆ D := fun _ ht ↦ ⟨ht.1.le, ht.2⟩
  have hderiv_Λ : ∀ t ∈ D', HasDerivAt (cumHazardFun μ) (f t / survivalFun μ t) t :=
    fun t ht ↦ hasDerivAt_cumHazardFun (hderiv t ht.1 ht.2) ht.2
  rw [isIFR_iff_convexOn_cumHazardFun]
  constructor
  · intro hconv
    have hconv' : ConvexOn ℝ D' (cumHazardFun μ) :=
      hconv.subset hD'_sub (convex_posPosSurvivalDomain μ)
    have hmono := hconv'.monotoneOn_deriv (fun t ht ↦ (hderiv_Λ t ht).differentiableAt)
    intro x hx y hy hxy
    dsimp only
    rw [← (hderiv_Λ x hx).deriv, ← (hderiv_Λ y hy).deriv]
    exact hmono hx hy hxy
  · intro hmono
    have hint_sub : interior D ⊆ D' := fun x hx ↦ by
      obtain ⟨y, hyx, hyD⟩ := Eventually.exists_lt (mem_interior_iff_mem_nhds.mp hx)
      exact ⟨hyD.1.trans_lt hyx, (interior_subset hx).2⟩
    have hcont_Λ : ContinuousOn (cumHazardFun μ) D := by
      have heq : cumHazardFun μ = fun t ↦ -Real.log (survivalFun μ t) :=
        funext (cumHazardFun_def μ)
      rw [heq]
      exact (hcont.log fun t ht ↦ ht.2.ne').neg
    have hdiff_Λ : DifferentiableOn ℝ (cumHazardFun μ) (interior D) :=
      fun t ht ↦ (hderiv_Λ t (hint_sub ht)).differentiableAt.differentiableWithinAt
    have hmono_deriv : MonotoneOn (deriv (cumHazardFun μ)) (interior D) := by
      intro x hx y hy hxy
      rw [(hderiv_Λ x (hint_sub hx)).deriv, (hderiv_Λ y (hint_sub hy)).deriv]
      exact hmono (hint_sub hx) (hint_sub hy) hxy
    exact hmono_deriv.convexOn_of_deriv (convex_posSurvivalDomain μ) hcont_Λ hdiff_Λ

/-- Hazard-rate antitonicity characterization of `IsDFR`: when `survivalFun μ` is positive and
continuous on `[0, ∞)` and `cdf μ` has derivative `f t` on `(0, ∞)`, `IsDFR μ` holds if and only
if the hazard rate `f t / survivalFun μ t` is antitone on `(0, ∞)`. -/
theorem isDFR_iff_antitoneOn_hazard {μ : Measure ℝ} {f : ℝ → ℝ}
    (hpos : ∀ t ≥ 0, 0 < survivalFun μ t)
    (hcont : ContinuousOn (survivalFun μ) (Set.Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt (cdf μ) (f t) t) :
    IsDFR μ ↔ AntitoneOn (fun t ↦ f t / survivalFun μ t) (Set.Ioi 0) := by
  have hderiv_Λ : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (cumHazardFun μ) (f t / survivalFun μ t) t :=
    fun t ht ↦ hasDerivAt_cumHazardFun (hderiv t ht) (hpos t ht.le)
  rw [isDFR_iff_concaveOn_cumHazardFun (hpos 0 le_rfl)]
  constructor
  · rintro ⟨_, hconc⟩
    have hconc' : ConcaveOn ℝ (Set.Ioi 0) (cumHazardFun μ) :=
      hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)
    have hanti := hconc'.antitoneOn_deriv (fun t ht ↦ (hderiv_Λ t ht).differentiableAt)
    intro x hx y hy hxy
    dsimp only
    rw [← (hderiv_Λ x hx).deriv, ← (hderiv_Λ y hy).deriv]
    exact hanti hx hy hxy
  · intro hanti
    refine ⟨hpos, ?_⟩
    have hcont_Λ : ContinuousOn (cumHazardFun μ) (Set.Ici 0) := by
      have heq : cumHazardFun μ = fun t ↦ -Real.log (survivalFun μ t) :=
        funext (cumHazardFun_def μ)
      rw [heq]
      exact (hcont.log fun t ht ↦ (hpos t ht).ne').neg
    have hdiff_Λ : DifferentiableOn ℝ (cumHazardFun μ) (interior (Set.Ici 0)) := by
      rw [interior_Ici]
      exact fun t ht ↦ (hderiv_Λ t ht).differentiableAt.differentiableWithinAt
    have hanti_deriv : AntitoneOn (deriv (cumHazardFun μ)) (interior (Set.Ici 0)) := by
      rw [interior_Ici]
      intro x hx y hy hxy
      rw [(hderiv_Λ x hx).deriv, (hderiv_Λ y hy).deriv]
      exact hanti hx hy hxy
    exact hanti_deriv.concaveOn_of_deriv (convex_Ici 0) hcont_Λ hdiff_Λ

end ConvexityAndHazard

/-! ### Closure under nonempty finite independent minima -/

section MinimaClosure

/-- Closure of `IsIFR` under nonempty finite independent minima. -/
theorem isIFR_min_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsIFR (μ i)]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P) :
    IsIFR (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) := by
  rw [isIFR_iff]; intro s t δ hs hst hδ
  rw [survivalFun_min_indep hindep hlaw (t + δ), survivalFun_min_indep hindep hlaw s,
    survivalFun_min_indep hindep hlaw (s + δ), survivalFun_min_indep hindep hlaw t,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀
    (fun i _ ↦ mul_nonneg (survivalFun_nonneg (μ i) (t + δ)) (survivalFun_nonneg (μ i) s))
    (fun i _ ↦ survivalFun_add_mul_le (μ i) hs hst hδ)

/-- Closure of `IsDFR` under nonempty finite independent minima. -/
theorem isDFR_min_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsDFR (μ i)]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P) :
    IsDFR (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) := by
  rw [isDFR_iff]; intro s t δ hs hst hδ
  rw [survivalFun_min_indep hindep hlaw (s + δ), survivalFun_min_indep hindep hlaw t,
    survivalFun_min_indep hindep hlaw (t + δ), survivalFun_min_indep hindep hlaw s,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀
    (fun i _ ↦ mul_nonneg (survivalFun_nonneg (μ i) (s + δ)) (survivalFun_nonneg (μ i) t))
    (fun i _ ↦ survivalFun_mul_le_add_mul (μ i) hs hst hδ)

/-- Product-measure closure of `IsIFR` under coordinate minima. -/
instance isIFR_map_min_pi {ι : Type*} [Fintype ι] [Nonempty ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsIFR (μ i)] :
    IsIFR ((Measure.pi μ).map fun z ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ z i) :=
  isIFR_min_indep (iIndepFun_pi (μ := μ) fun _ ↦ measurable_id.aemeasurable)
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval μ i).map_eq⟩

/-- Product-measure closure of `IsDFR` under coordinate minima. -/
instance isDFR_map_min_pi {ι : Type*} [Fintype ι] [Nonempty ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsDFR (μ i)] :
    IsDFR ((Measure.pi μ).map fun z ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ z i) :=
  isDFR_min_indep (iIndepFun_pi (μ := μ) fun _ ↦ measurable_id.aemeasurable)
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval μ i).map_eq⟩

end MinimaClosure

/-! ### Canonical separation and sharpness witnesses -/

section MonotoneHazardWitnesses

/-- Every positive-rate exponential law is IFR (constant-hazard boundary `IsIFR ∧ IsDFR`). -/
theorem isIFR_expMeasure {r : ℝ} (hr : 0 < r) : IsIFR (expMeasure r) := by
  rw [isIFR_iff]; intro s t δ hs hst hδ
  have ht : 0 ≤ t := hs.trans hst
  rw [survivalFun_expMeasure_add hr ht hδ, survivalFun_expMeasure_add hr hs hδ]
  linarith

/-- Every positive-rate exponential law is DFR (constant-hazard boundary `IsIFR ∧ IsDFR`). -/
theorem isDFR_expMeasure {r : ℝ} (hr : 0 < r) : IsDFR (expMeasure r) := by
  rw [isDFR_iff]; intro s t δ hs hst hδ
  have ht : 0 ≤ t := hs.trans hst
  rw [survivalFun_expMeasure_add hr hs hδ, survivalFun_expMeasure_add hr ht hδ]
  linarith

/-- Every Dirac point mass `Measure.dirac a` on `ℝ` is IFR. -/
instance isIFR_dirac (a : ℝ) : IsIFR (Measure.dirac a) := by
  rw [isIFR_iff]; intro s t δ hs hst hδ
  rw [survivalFun_dirac, survivalFun_dirac, survivalFun_dirac, survivalFun_dirac]
  by_cases htd : t + δ < a
  · rw [ite_eq_left htd, ite_eq_left (by linarith), ite_eq_left (by linarith),
      ite_eq_left (by linarith)]
  · rw [ite_eq_right htd, zero_mul]
    split_ifs <;> norm_num

/-- A Dirac point mass `Measure.dirac a` at any `0 < a` is *not* DFR. -/
theorem not_isDFR_dirac_of_pos {a : ℝ} (ha : 0 < a) : ¬ IsDFR (Measure.dirac a) := fun h ↦
  not_isNWU_dirac_of_pos ha (@isNWU_of_isDFR _ h)

/-- `Measure.dirac a` is DFR if and only if `a ≤ 0` (so survival vanishes on `[0, ∞)`). -/
theorem isDFR_dirac_iff {a : ℝ} : IsDFR (Measure.dirac a) ↔ a ≤ 0 := by
  refine ⟨fun h ↦ not_lt.mp fun ha ↦ not_isDFR_dirac_of_pos ha h, fun ha ↦ ?_⟩
  rw [isDFR_iff]; intro s t δ hs hst hδ
  rw [survivalFun_dirac, survivalFun_dirac, survivalFun_dirac, survivalFun_dirac,
    ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (by linarith), ite_eq_right (by linarith)]

private theorem survivalFun_twoExpMixture_cross_sub {s t δ : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hδ : 0 ≤ δ) :
    survivalFun twoExpMixture (t + δ) * survivalFun twoExpMixture s -
      survivalFun twoExpMixture (s + δ) * survivalFun twoExpMixture t =
        Real.exp (-s) * Real.exp (-t) * Real.exp (-δ) *
          (Real.exp (-s) - Real.exp (-t)) * (1 - Real.exp (-δ)) / 4 := by
  have ht : 0 ≤ t := hs.trans hst
  rw [survivalFun_twoExpMixture_of_nonneg (add_nonneg ht hδ),
    survivalFun_twoExpMixture_of_nonneg hs,
    survivalFun_twoExpMixture_of_nonneg (add_nonneg hs hδ),
    survivalFun_twoExpMixture_of_nonneg ht]
  have hu2 : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have hv2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have hsd : Real.exp (-(s + δ)) = Real.exp (-s) * Real.exp (-δ) := by rw [neg_add, Real.exp_add]
  have htd : Real.exp (-(t + δ)) = Real.exp (-t) * Real.exp (-δ) := by rw [neg_add, Real.exp_add]
  have hsd2 : Real.exp (-2 * (s + δ)) = Real.exp (-s) ^ 2 * Real.exp (-δ) ^ 2 := by
    rw [show -2 * (s + δ) = -2 * s + -2 * δ by ring, Real.exp_add, hu2,
      show -2 * δ = ((2 : ℕ) : ℝ) * (-δ) by push_cast; ring, Real.exp_natCast_mul]
  have htd2 : Real.exp (-2 * (t + δ)) = Real.exp (-t) ^ 2 * Real.exp (-δ) ^ 2 := by
    rw [show -2 * (t + δ) = -2 * t + -2 * δ by ring, Real.exp_add, hv2,
      show -2 * δ = ((2 : ℕ) : ℝ) * (-δ) by push_cast; ring, Real.exp_natCast_mul]
  rw [hu2, hv2, hsd, htd, hsd2, htd2]; ring

/-- The exponential mixture `twoExpMixture` satisfies `IsDFR`. -/
instance isDFR_twoExpMixture : IsDFR twoExpMixture := by
  rw [isDFR_iff]; intro s t δ hs hst hδ
  have h1 : 0 ≤ Real.exp (-s) - Real.exp (-t) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hst))
  have h2 : 0 ≤ 1 - Real.exp (-δ) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ))
  have hgap : 0 ≤ survivalFun twoExpMixture (t + δ) * survivalFun twoExpMixture s -
      survivalFun twoExpMixture (s + δ) * survivalFun twoExpMixture t := by
    rw [survivalFun_twoExpMixture_cross_sub hs hst hδ]
    have := Real.exp_pos (-s); have := Real.exp_pos (-t); have := Real.exp_pos (-δ)
    positivity
  linarith

/-- The exponential mixture `twoExpMixture` is *not* IFR. -/
theorem not_isIFR_twoExpMixture : ¬ IsIFR twoExpMixture := fun h ↦ by
  have h0 : survivalFun twoExpMixture 0 = 1 := by
    rw [survivalFun_twoExpMixture_of_nonneg le_rfl]; norm_num
  exact not_isNBU_twoExpMixture (@isNBU_of_isIFR _ h h0)

/-- Strict separation witness: a probability measure on `[0, ∞)` that is IFR and not DFR. -/
theorem exists_isIFR_and_not_isDFR :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ IsIFR μ ∧ ¬ IsDFR μ :=
  ⟨Measure.dirac 1, inferInstance, by simp, inferInstance, not_isDFR_dirac_of_pos one_pos⟩

/-- Strict separation witness: a probability measure on `[0, ∞)` that is DFR and not IFR. -/
theorem exists_isDFR_and_not_isIFR :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ IsDFR μ ∧ ¬ IsIFR μ :=
  ⟨twoExpMixture, inferInstance, twoExpMixture_Iio_zero, inferInstance, not_isIFR_twoExpMixture⟩

/-- Sharpness witness for `h0 : survivalFun μ 0 = 1` in `isNBU_of_isIFR`: a probability measure
carried on `[0, ∞)` (with an atom at `0`) that is `IsIFR` yet not `IsNBU`. -/
theorem exists_isIFR_and_not_isNBU :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ IsIFR μ ∧ ¬ IsNBU μ := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • expMeasure 1
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩; simp [μ, ENNReal.inv_two_add_inv_two]
  have hexp0 : expMeasure 1 (Set.Iio 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx hlt ↦ hx.not_gt hlt)
  have hIio : μ (Set.Iio 0) = 0 := by simp [μ, hexp0]
  have hS : ∀ t : ℝ, 0 ≤ t → survivalFun μ t = Real.exp (-t) / 2 := fun t ht ↦ by
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def]
    simp only [μ, add_apply, smul_apply, smul_eq_mul]
    have hfin1 : (2⁻¹ : ℝ≥0∞) * Measure.dirac (0 : ℝ) (Set.Ioi t) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
    have hfin2 : (2⁻¹ : ℝ≥0∞) * expMeasure 1 (Set.Ioi t) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
    rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← measureReal_def, ← measureReal_def,
      ← survivalFun_eq_measureReal_Ioi, ← survivalFun_eq_measureReal_Ioi,
      survivalFun_dirac, ite_eq_right (not_lt.mpr ht),
      survivalFun_expMeasure_of_nonneg one_pos ht, neg_one_mul]
    ring
  have hIFR : IsIFR μ := by
    rw [isIFR_iff]; intro s t δ hs hst hδ
    have ht : 0 ≤ t := hs.trans hst
    rw [hS (t + δ) (add_nonneg ht hδ), hS s hs, hS (s + δ) (add_nonneg hs hδ), hS t ht,
      div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add]
    have : -(t + δ) + -s = -(s + δ) + -t := by ring
    rw [this]
  have hnotNBU : ¬ IsNBU μ := by
    rw [isNBU_iff]; intro h
    have hle := h (s := 0) (t := 0) le_rfl le_rfl
    rw [add_zero, hS 0 le_rfl] at hle
    norm_num at hle
  exact ⟨μ, hprob, hIio, hIFR, hnotNBU⟩

end MonotoneHazardWitnesses

end ProbabilityTheory
