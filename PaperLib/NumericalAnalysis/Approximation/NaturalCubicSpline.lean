module

public import PaperLib.Analysis.Sobolev.DirichletCurvature.Defs

import PaperLib.Analysis.Sobolev.DirichletCurvature.GreenIsometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Natural Cubic Splines and Curvature Orthogonality

This module formalizes natural cubic splines on strict partitions $a = t_0 < t_1 < \dots < t_m = b$
of $[a, b]$, their two-endpoint characterization as affine boundary interpolants, and the
integration-by-parts curvature orthogonality identity against functions vanishing at the knots.

## Main declarations

* Natural cubic splines & two-endpoint characterization (`def:dc-natural-spline`,
  `rem:dc-affine-spline`):
  `DirichletCurvature.IsNaturalCubicSpline`,
  `DirichletCurvature.isNaturalCubicSpline_def`,
  `DirichletCurvature.isNaturalCubicSpline_iff`,
  `DirichletCurvature.IsNaturalCubicSpline.hasCurvatureSobolev`,
  `DirichletCurvature.isNaturalCubicSpline_affineBoundaryInterp`,
  `DirichletCurvature.isNaturalCubicSpline_two_endpoint_iff`.
* Curvature orthogonality (`lem:dc-spline-orthogonality`):
  `DirichletCurvature.integral_deriv2_mul_eq_zero_of_isNaturalCubicSpline`.

## References

* Patricia Díaz de Alba, Luisa Fermo, Federica Pes, Giuseppe Rodriguez, *Regularized
  minimal-norm solution of an overdetermined system of first kind integral equations*,
  arXiv:2201.12054 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Real Topology

namespace DirichletCurvature

/-! ### Section 1: Natural cubic splines and two-endpoint affine characterization -/

section NaturalCubicSpline

/-- A function `s : ℝ → ℝ` is a **natural cubic spline** on a knot tuple
`t : Fin (m + 1) → ℝ` with endpoints `a` and `b` if:
1. `s` and `derivWithin s (Icc a b)` are absolutely continuous on `[a, b]`;
2. `derivWithin (derivWithin s (Icc a b)) (Icc a b)` is continuous on `[a, b]` and vanishes at
   both `a` and `b`;
3. on each subinterval `[t k.castSucc, t k.succ]` (`k : Fin m`), the iterated relative second
   derivative agrees with an affine function `x ↦ α * x + β`. -/
def IsNaturalCubicSpline {m : ℕ} (a b : ℝ) (t : Fin (m + 1) → ℝ) (s : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval s a b ∧
    AbsolutelyContinuousOnInterval (derivWithin s (Icc a b)) a b ∧
    ContinuousOn (derivWithin (derivWithin s (Icc a b)) (Icc a b)) (Icc a b) ∧
    derivWithin (derivWithin s (Icc a b)) (Icc a b) a = 0 ∧
    derivWithin (derivWithin s (Icc a b)) (Icc a b) b = 0 ∧
    ∀ k : Fin m, ∃ α β : ℝ, ∀ x ∈ Icc (t k.castSucc) (t k.succ),
      derivWithin (derivWithin s (Icc a b)) (Icc a b) x = α * x + β

/-- Definitional unfolding of `IsNaturalCubicSpline`. -/
theorem isNaturalCubicSpline_def {m : ℕ} (a b : ℝ) (t : Fin (m + 1) → ℝ) (s : ℝ → ℝ) :
    IsNaturalCubicSpline a b t s =
      (AbsolutelyContinuousOnInterval s a b ∧
        AbsolutelyContinuousOnInterval (derivWithin s (Icc a b)) a b ∧
        ContinuousOn (derivWithin (derivWithin s (Icc a b)) (Icc a b)) (Icc a b) ∧
        derivWithin (derivWithin s (Icc a b)) (Icc a b) a = 0 ∧
        derivWithin (derivWithin s (Icc a b)) (Icc a b) b = 0 ∧
        ∀ k : Fin m, ∃ α β : ℝ, ∀ x ∈ Icc (t k.castSucc) (t k.succ),
          derivWithin (derivWithin s (Icc a b)) (Icc a b) x = α * x + β) := rfl

@[simp, grind =]
theorem isNaturalCubicSpline_iff {m : ℕ} {a b : ℝ} {t : Fin (m + 1) → ℝ} {s : ℝ → ℝ} :
    IsNaturalCubicSpline a b t s ↔
      AbsolutelyContinuousOnInterval s a b ∧
        AbsolutelyContinuousOnInterval (derivWithin s (Icc a b)) a b ∧
        ContinuousOn (derivWithin (derivWithin s (Icc a b)) (Icc a b)) (Icc a b) ∧
        derivWithin (derivWithin s (Icc a b)) (Icc a b) a = 0 ∧
        derivWithin (derivWithin s (Icc a b)) (Icc a b) b = 0 ∧
        ∀ k : Fin m, ∃ α β : ℝ, ∀ x ∈ Icc (t k.castSucc) (t k.succ),
          derivWithin (derivWithin s (Icc a b)) (Icc a b) x = α * x + β := Iff.rfl

/-- Every natural cubic spline on `[a, b]` satisfies `HasCurvatureSobolev a b s`. -/
theorem IsNaturalCubicSpline.hasCurvatureSobolev {m : ℕ} {a b : ℝ} {t : Fin (m + 1) → ℝ}
    {s : ℝ → ℝ} (hs : IsNaturalCubicSpline a b t s) :
    HasCurvatureSobolev a b s := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hs.2.2.1
  refine ⟨hs.1, hs.2.1, MemLp.of_bound (hs.2.2.1.aestronglyMeasurable measurableSet_Icc) C ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC x hx

/-- `IsNaturalCubicSpline` depends only on the values of `s` on `Icc a b` for any monotone
partition `t` with `t 0 = a` and `t (Fin.last m) = b`. -/
theorem IsNaturalCubicSpline.congr_Icc {m : ℕ} {a b : ℝ} {t : Fin (m + 1) → ℝ}
    (ht0 : t 0 = a) (htm : t (Fin.last m) = b) (ht_mono : Monotone t)
    {s₁ s₂ : ℝ → ℝ} (hs₁ : IsNaturalCubicSpline a b t s₁) (hEq : EqOn s₁ s₂ (Icc a b)) :
    IsNaturalCubicSpline a b t s₂ := by
  have hab : a ≤ b := ht0 ▸ htm ▸ ht_mono (Fin.zero_le _)
  have hD1 : EqOn (derivWithin s₁ (Icc a b)) (derivWithin s₂ (Icc a b)) (Icc a b) :=
    fun x hx ↦ derivWithin_congr hEq (hEq hx)
  have hD2 : EqOn (derivWithin (derivWithin s₁ (Icc a b)) (Icc a b))
      (derivWithin (derivWithin s₂ (Icc a b)) (Icc a b)) (Icc a b) :=
    fun x hx ↦ derivWithin_congr hD1 (hD1 hx)
  refine ⟨hs₁.1.congr (uIcc_of_le hab ▸ hEq),
    hs₁.2.1.congr (uIcc_of_le hab ▸ hD1),
    hs₁.2.2.1.congr hD2.symm,
    (hD2 (left_mem_Icc.mpr hab)).symm.trans hs₁.2.2.2.1,
    (hD2 (right_mem_Icc.mpr hab)).symm.trans hs₁.2.2.2.2.1,
    fun k ↦ ?_⟩
  obtain ⟨α, β, hαβ⟩ := hs₁.2.2.2.2.2 k
  refine ⟨α, β, fun x hx ↦ ?_⟩
  have hx_ab : x ∈ Icc a b :=
    ⟨ht0 ▸ (ht_mono (Fin.zero_le _)).trans hx.1,
      htm ▸ hx.2.trans (ht_mono (Fin.le_last _))⟩
  exact (hD2 hx_ab).symm.trans (hαβ x hx)

/-- Every affine boundary interpolant `affineBoundaryInterp a b F` (`a < b`) is a natural cubic
spline on any knot tuple `t : Fin (m + 1) → ℝ` whose knots lie in `[a, b]`. -/
theorem isNaturalCubicSpline_affineBoundaryInterp {m : ℕ} {a b : ℝ} (hab : a < b)
    {t : Fin (m + 1) → ℝ} (ht : ∀ i : Fin (m + 1), t i ∈ Icc a b) (F : ℝ → ℝ) :
    IsNaturalCubicSpline a b t (affineBoundaryInterp a b F) := by
  have hS := hasCurvatureSobolev_affineBoundaryInterp hab F
  have hD2_zero : ∀ x ∈ Icc a b,
      derivWithin (derivWithin (affineBoundaryInterp a b F) (Icc a b)) (Icc a b) x = 0 :=
    fun _ hx ↦ derivWithin_derivWithin_affineBoundaryInterp_eq_zero hab F hx
  refine ⟨hS.1, hS.2.1, (continuousOn_const (c := (0 : ℝ))).congr fun _ hx ↦ hD2_zero _ hx,
    hD2_zero a (left_mem_Icc.mpr hab.le), hD2_zero b (right_mem_Icc.mpr hab.le),
    fun k ↦ ⟨0, 0, fun x hx ↦ ?_⟩⟩
  have hx_ab : x ∈ Icc a b := ⟨(ht k.castSucc).1.trans hx.1, hx.2.trans (ht k.succ).2⟩
  rw [hD2_zero x hx_ab]
  ring

/-- **Two-endpoint specialization**: for `m = 1` and `t = ![a, b]` (`a < b`), a function
`s : ℝ → ℝ` is a natural cubic spline on `t` if and only if `s` agrees on `[a, b]` with its affine
boundary interpolant `affineBoundaryInterp a b s`. -/
theorem isNaturalCubicSpline_two_endpoint_iff {a b : ℝ} (hab : a < b) {s : ℝ → ℝ} :
    IsNaturalCubicSpline a b ![a, b] s ↔ EqOn s (affineBoundaryInterp a b s) (Icc a b) := by
  have ht0 : (![a, b] : Fin 2 → ℝ) 0 = a := rfl
  have ht1 : (![a, b] : Fin 2 → ℝ) (Fin.last 1) = b := rfl
  have ht_mono : Monotone (![a, b] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [hab.le]
  constructor
  · intro hs
    obtain ⟨α, β, hαβ⟩ := hs.2.2.2.2.2 0
    have hαβ_Icc : ∀ x ∈ Icc a b,
        derivWithin (derivWithin s (Icc a b)) (Icc a b) x = α * x + β :=
      fun x hx ↦ hαβ x hx
    have ha0 : α * a + β = 0 :=
      (hαβ_Icc a (left_mem_Icc.mpr hab.le)).symm.trans hs.2.2.2.1
    have hb0 : α * b + β = 0 :=
      (hαβ_Icc b (right_mem_Icc.mpr hab.le)).symm.trans hs.2.2.2.2.1
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hα : α = 0 := by
      have hdiff : α * (b - a) = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_right hba
    have hβ : β = 0 := by subst hα; linarith
    have hD2_zero : ∀ x ∈ Icc a b,
        derivWithin (derivWithin s (Icc a b)) (Icc a b) x = 0 := fun x hx ↦ by
      rw [hαβ_Icc x hx, hα, hβ]
      ring
    obtain ⟨hDir, hD2_sub⟩ := hasDirichletCurvature_sub_affineBoundaryInterp hab
      hs.hasCurvatureSobolev
    let f₀ : DirichletCurvatureSpace a b hab :=
      DirichletCurvatureSpace.ofHasDirichletCurvature hDir
    have hf₀_zero : f₀ = 0 := by
      apply DirichletCurvatureSpace.secondDerivLp_injective
      rw [DirichletCurvatureSpace.secondDerivLp_ofHasDirichletCurvature,
        DirichletCurvatureSpace.secondDerivLp_zero]
      apply Lp.ext
      refine hDir.2.2.2.2.coeFn_toLp.trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 (volume.restrict (Icc a b))).symm
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [hD2_sub x hx, hD2_zero x hx, Pi.zero_apply]
    intro x hx
    have hval : f₀ ⟨x, hx⟩ = 0 := by rw [hf₀_zero]; rfl
    change (s - affineBoundaryInterp a b s) x = 0 at hval
    exact sub_eq_zero.mp hval
  · intro hEq
    have ht_mem : ∀ i : Fin 2, (![a, b] : Fin 2 → ℝ) i ∈ Icc a b := fun i ↦ by
      fin_cases i <;> simp [hab.le]
    exact (isNaturalCubicSpline_affineBoundaryInterp hab ht_mem s).congr_Icc
      ht0 ht1 ht_mono hEq.symm

end NaturalCubicSpline

/-! ### Section 2: Curvature orthogonality and Holladay's minimum-curvature theorem -/

section Holladay

private lemma subinterval_step_orthogonality {a b u v α β : ℝ} (hab : a < b)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v)
    {g : ℝ → ℝ} (hg : HasCurvatureSobolev a b g) :
    (∫ x in u..v, (α * x + β) * derivWithin (derivWithin g (Icc a b)) (Icc a b) x) =
      (α * v + β) * derivWithin g (Icc a b) v -
        (α * u + β) * derivWithin g (Icc a b) u -
        α * (g v - g u) := by
  let g₁ : ℝ → ℝ := derivWithin g (Icc a b)
  let φ : ℝ → ℝ := fun x ↦ α * x + β
  have hsub_uv : uIcc u v ⊆ uIcc a b := by
    rw [uIcc_of_le huv, uIcc_of_le hab.le]
    exact Icc_subset_Icc hu.1 hv.2
  have hg₁_ac_uv : AbsolutelyContinuousOnInterval g₁ u v := hg.2.1.mono hsub_uv
  have hφ_lip : LipschitzWith (Real.toNNReal |α|) φ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [φ, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg α)]
    rw [show α * x + β - (α * y + β) = α * (x - y) by ring, abs_mul]
  have hφ_ac_uv : AbsolutelyContinuousOnInterval φ u v :=
    hφ_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hφ_ac_uv hg₁_ac_uv
  have hL : (∫ x in u..v, φ x * deriv g₁ x) =
      ∫ x in u..v, (α * x + β) * derivWithin g₁ (Icc a b) x := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le huv]
    have hnb : ∀ᵐ x : ℝ, x ≠ a ∧ x ≠ b := by
      have ha : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
      have hb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
      exact ha.and hb
    filter_upwards [hnb] with x hx hx_uv
    have hx_oo : x ∈ Ioo a b :=
      ⟨lt_of_le_of_ne (hu.1.trans hx_uv.1.le) hx.1.symm,
        lt_of_le_of_ne (hx_uv.2.trans hv.2) hx.2⟩
    dsimp only [φ]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx_oo.1 hx_oo.2)]
  have hR : (∫ x in u..v, deriv φ x * g₁ x) = α * (g v - g u) := by
    have hderiv_φ : ∀ x : ℝ, deriv φ x = α := fun x ↦ by
      have hd : HasDerivAt φ α x := by
        simpa [φ] using ((hasDerivAt_id x).const_mul α).add_const β
      exact hd.deriv
    have hcongr : (fun x ↦ deriv φ x * g₁ x) = fun x ↦ α * g₁ x := by
      ext x; rw [hderiv_φ]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hgu := sub_eq_intervalIntegral_derivWithin hab hg.1 hu
    have hgv := sub_eq_intervalIntegral_derivWithin hab hg.1 hv
    have hint_au : IntervalIntegrable g₁ volume a u :=
      hg.2.1.continuousOn.intervalIntegrable.mono_set
        (by rw [uIcc_of_le hu.1, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl hu.2)
    have hint_uv : IntervalIntegrable g₁ volume u v :=
      hg.2.1.continuousOn.intervalIntegrable.mono_set hsub_uv
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_au hint_uv
    dsimp only [g₁] at hsplit ⊢
    have huv_eq : (∫ x in u..v, derivWithin g (Icc a b) x) = g v - g u := by linarith
    rw [huv_eq]
  dsimp only [g₁, φ] at hibp hL hR
  linarith

/-- **Curvature orthogonality identity**: if `s` is a natural cubic spline on a strict partition
`a = t 0 < t 1 < ⋯ < t m = b` (`m ≥ 1`), and `g : ℝ → ℝ` has `HasCurvatureSobolev a b g` and
vanishes at every knot `t i`, then
`∫ x in a..b, derivWithin² s x * derivWithin² g x = 0`. -/
theorem integral_deriv2_mul_eq_zero_of_isNaturalCubicSpline {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {t : Fin (m + 1) → ℝ} (ht0 : t 0 = a) (htm : t (Fin.last m) = b)
    (ht_strict : StrictMono t) {s g : ℝ → ℝ}
    (hs : IsNaturalCubicSpline a b t s) (hg : HasCurvatureSobolev a b g)
    (hg_knots : ∀ i : Fin (m + 1), g (t i) = 0) :
    (∫ x in a..b,
        derivWithin (derivWithin s (Icc a b)) (Icc a b) x *
          derivWithin (derivWithin g (Icc a b)) (Icc a b) x) = 0 := by
  have hab : a < b := by
    rw [← ht0, ← htm]
    exact ht_strict (show (0 : Fin (m + 1)) < Fin.last m from Fin.mk_lt_mk.mpr hm)
  let s₂ : ℝ → ℝ := derivWithin (derivWithin s (Icc a b)) (Icc a b)
  let g₁ : ℝ → ℝ := derivWithin g (Icc a b)
  let g₂ : ℝ → ℝ := derivWithin g₁ (Icc a b)
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hg₂_int : IntervalIntegrable g₂ volume a b := by
    have hi : IntegrableOn g₂ (Icc a b) := hg.2.2.integrable one_le_two
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (hi.mono_set Ioc_subset_Icc_self)
  have hprod_int : IntervalIntegrable (fun x ↦ s₂ x * g₂ x) volume a b :=
    hg₂_int.continuousOn_mul (uIcc_of_le hab.le ▸ hs.2.2.1)
  let T : ℕ → ℝ := fun k ↦ if hk : k < m + 1 then t ⟨k, hk⟩ else b
  have hT_lt : ∀ k (hk : k < m + 1), T k = t ⟨k, hk⟩ :=
    fun k hk ↦ dite_eq_left hk
  have hT_sub_int : ∀ k < m, IntervalIntegrable (fun x ↦ s₂ x * g₂ x) volume (T k) (T (k + 1)) :=
    fun k hk ↦ by
      rw [hT_lt k (by omega), hT_lt (k + 1) (by omega)]
      have hle : t ⟨k, by omega⟩ ≤ t ⟨k + 1, by omega⟩ :=
        ht_strict.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))
      have ha_le : a ≤ t ⟨k, by omega⟩ := ht0 ▸ ht_strict.monotone (Fin.zero_le _)
      have hb_ge : t ⟨k + 1, by omega⟩ ≤ b := htm ▸ ht_strict.monotone (Fin.le_last _)
      exact hprod_int.mono_set
        (by rw [uIcc_of_le hle, uIcc_of_le hab.le]; exact Icc_subset_Icc ha_le hb_ge)
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals hT_sub_int
  have hT0 : T 0 = a := (hT_lt 0 (by omega)).trans ht0
  have hTm : T m = b := (hT_lt m (by omega)).trans htm
  rw [hT0, hTm] at hsum_adj
  change (∫ x in a..b, s₂ x * g₂ x) = 0
  rw [← hsum_adj]
  have hterm : ∀ k ∈ Finset.range m,
      (∫ x in T k..T (k + 1), s₂ x * g₂ x) =
        s₂ (T (k + 1)) * g₁ (T (k + 1)) - s₂ (T k) * g₁ (T k) := by
    intro k hk_mem
    have hk : k < m := Finset.mem_range.mp hk_mem
    let idx : Fin m := ⟨k, hk⟩
    have hk0 : T k = t idx.castSucc := hT_lt k (by omega)
    have hk1 : T (k + 1) = t idx.succ := hT_lt (k + 1) (by omega)
    rw [hk0, hk1]
    obtain ⟨α, β, hαβ⟩ := hs.2.2.2.2.2 idx
    have hle : t idx.castSucc ≤ t idx.succ :=
      (ht_strict idx.castSucc_lt_succ).le
    have hu_ab : t idx.castSucc ∈ Icc a b :=
      ⟨ht0 ▸ ht_strict.monotone (Fin.zero_le _), htm ▸ ht_strict.monotone (Fin.le_last _)⟩
    have hv_ab : t idx.succ ∈ Icc a b :=
      ⟨ht0 ▸ ht_strict.monotone (Fin.zero_le _), htm ▸ ht_strict.monotone (Fin.le_last _)⟩
    have hcongr : EqOn (fun x ↦ s₂ x * g₂ x)
        (fun x ↦ (α * x + β) * g₂ x) (uIcc (t idx.castSucc) (t idx.succ)) := fun x hx ↦ by
      rw [uIcc_of_le hle] at hx
      dsimp only [s₂]
      rw [hαβ x hx]
    rw [intervalIntegral.integral_congr hcongr,
      subinterval_step_orthogonality hab hu_ab hv_ab hle hg,
      hg_knots idx.succ, hg_knots idx.castSucc, sub_self, mul_zero, sub_zero,
      ← hαβ (t idx.succ) (right_mem_Icc.mpr hle),
      ← hαβ (t idx.castSucc) (left_mem_Icc.mpr hle)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun k ↦ s₂ (T k) * g₁ (T k)) m,
    hT0, hTm]
  dsimp only [s₂]
  rw [hs.2.2.2.2.1, hs.2.2.2.1]
  ring


end Holladay

end DirichletCurvature
