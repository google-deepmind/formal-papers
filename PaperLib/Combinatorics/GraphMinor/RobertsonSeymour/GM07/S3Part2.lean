/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S3Part1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.Open
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11f
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CutParallel

/-!
Part 2 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S3`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S3Part1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM07
open Set Function Topology PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM11
universe u v w
variable {S : Type u} [TopologicalSpace S]
open unitInterval

theorem CurvesHomotopicIn.symm {Z : Set S} {φ₀ φ₁ : Curve S}
    (h : CurvesHomotopicIn Z φ₀ φ₁) : CurvesHomotopicIn Z φ₁ φ₀ := by
  rcases h with ⟨ψ, hZ, h0, h1, hy0, hy0', hy1, hy1'⟩
  refine ⟨ψ.comp ⟨fun p => (p.1, unitInterval.symm p.2), by fun_prop⟩,
    fun p => hZ _, fun x => by simpa using h1 x, fun x => by simpa using h0 x,
    fun y => hy0' _, fun y => hy0 _, fun y => hy1' _, fun y => hy1 _⟩

theorem CurvesHomotopicIn.trans {Z : Set S} {φ₀ φ₁ φ₂ : Curve S}
    (h₁ : CurvesHomotopicIn Z φ₀ φ₁) (h₂ : CurvesHomotopicIn Z φ₁ φ₂) :
    CurvesHomotopicIn Z φ₀ φ₂ := by
  rcases h₁ with ⟨ψ₁, hZ₁, h₁0, h₁1, h₁y0, h₁y0', h₁y1, h₁y1'⟩
  rcases h₂ with ⟨ψ₂, hZ₂, h₂0, h₂1, h₂y0, h₂y0', h₂y1, h₂y1'⟩
  let f₁ : C(unitInterval × unitInterval, S) :=
    ψ₁.comp ⟨fun p => (p.1, projIcc 0 1 zero_le_one (2 * p.2.val)), by fun_prop⟩
  let f₂ : C(unitInterval × unitInterval, S) :=
    ψ₂.comp ⟨fun p => (p.1, projIcc 0 1 zero_le_one (2 * p.2.val - 1)), by fun_prop⟩
  have hcont : Continuous (fun p : unitInterval × unitInterval =>
      if p.2.val ≤ 1 / 2 then f₁ p else f₂ p) := by
    refine Continuous.if_le f₁.continuous f₂.continuous
      (continuous_subtypeVal.comp continuous_snd) continuous_const (fun p hp => ?_)
    have hp1 : projIcc 0 1 zero_le_one (2 * p.2.val) = 1 := by
      ext; change max (0 : ℝ) (min 1 (2 * p.2.val)) = 1; rw [hp]; norm_num
    have hp0 : projIcc 0 1 zero_le_one (2 * p.2.val - 1) = 0 := by
      ext; change max (0 : ℝ) (min 1 (2 * p.2.val - 1)) = 0; rw [hp]; norm_num
    change ψ₁ (p.1, projIcc 0 1 zero_le_one (2 * p.2.val)) =
      ψ₂ (p.1, projIcc 0 1 zero_le_one (2 * p.2.val - 1))
    rw [hp1, hp0, h₁1 p.1, h₂0 p.1]
  refine ⟨⟨fun p => if p.2.val ≤ 1 / 2 then f₁ p else f₂ p, hcont⟩,
    fun p => by
      change (if p.2.val ≤ 1 / 2 then f₁ p else f₂ p) ∈ Z
      by_cases hp : p.2.val ≤ 1 / 2 <;> simp only [hp, ↓reduceIte]
      · exact hZ₁ _
      · exact hZ₂ _,
    fun x => ?_, fun x => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then f₁ (x, 0) else f₂ (x, 0)) = φ₀ x
    have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hle, ↓reduceIte, f₁]
    have hp0 : projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 := by
      ext; change max (0 : ℝ) (min 1 (2 * 0)) = 0; norm_num
    change ψ₁ (x, projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ))) = φ₀ x
    rw [hp0, h₁0 x]
  · change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then f₁ (x, 1) else f₂ (x, 1)) = φ₂ x
    have hnot : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
    simp only [hnot, ↓reduceIte, f₂]
    have hp1 : projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
      ext; change max (0 : ℝ) (min 1 (2 * 1 - 1)) = 1; norm_num
    change ψ₂ (x, projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1)) = φ₂ x
    rw [hp1, h₂1 x]
  · change (if y.val ≤ 1 / 2 then f₁ (0, y) else f₂ (0, y)) = φ₀ 0
    by_cases hy : y.val ≤ 1 / 2 <;> simp only [hy, ↓reduceIte]
    · exact h₁y0 _
    · exact (h₂y0 _).trans ((h₁y0' 0).symm.trans (h₁y0 0))
  · change (if y.val ≤ 1 / 2 then f₁ (0, y) else f₂ (0, y)) = φ₂ 0
    by_cases hy : y.val ≤ 1 / 2 <;> simp only [hy, ↓reduceIte]
    · exact (h₁y0' _).trans ((h₂y0 0).symm.trans (h₂y0' 0))
    · exact h₂y0' _
  · change (if y.val ≤ 1 / 2 then f₁ (1, y) else f₂ (1, y)) = φ₀ 1
    by_cases hy : y.val ≤ 1 / 2 <;> simp only [hy, ↓reduceIte]
    · exact h₁y1 _
    · exact (h₂y1 _).trans ((h₁y1' 0).symm.trans (h₁y1 0))
  · change (if y.val ≤ 1 / 2 then f₁ (1, y) else f₂ (1, y)) = φ₂ 1
    by_cases hy : y.val ≤ 1 / 2 <;> simp only [hy, ↓reduceIte]
    · exact (h₁y1' _).trans ((h₂y1 0).symm.trans (h₂y1' 0))
    · exact h₂y1' _

theorem CurvesHomotopic.refl (φ : Curve S) : CurvesHomotopic φ φ :=
  CurvesHomotopicIn.refl (subset_univ _)

theorem CurvesHomotopic.symm {φ₀ φ₁ : Curve S} (h : CurvesHomotopic φ₀ φ₁) :
    CurvesHomotopic φ₁ φ₀ :=
  CurvesHomotopicIn.symm h

theorem CurvesHomotopic.trans {φ₀ φ₁ φ₂ : Curve S}
    (h₁ : CurvesHomotopic φ₀ φ₁) (h₂ : CurvesHomotopic φ₁ φ₂) :
    CurvesHomotopic φ₀ φ₂ :=
  CurvesHomotopicIn.trans h₁ h₂

theorem CurvesHomotopic.map_homeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S')
    {φ₀ φ₁ : Curve S} (h : CurvesHomotopic φ₀ φ₁) :
    CurvesHomotopic (ContinuousMap.comp ⟨α, α.continuous⟩ φ₀)
      (ContinuousMap.comp ⟨α, α.continuous⟩ φ₁) := by
  rcases h with ⟨ψ, _, h0, h1, hy0, hy0', hy1, hy1'⟩
  refine ⟨ContinuousMap.comp ⟨α, α.continuous⟩ ψ, fun _ => mem_univ _,
    fun x => congrArg α (h0 x), fun x => congrArg α (h1 x),
    fun y => congrArg α (hy0 y), fun y => congrArg α (hy0' y),
    fun y => congrArg α (hy1 y), fun y => congrArg α (hy1' y)⟩

/-- Any curve `φ : Curve S` is homotopic to its 3-interval reparameterization
`x ↦ φ (projIcc 0 1 zero_le_one (3 * x.1 - 1))`. -/
theorem curvesHomotopic_reparam_three (φ : Curve S) :
    CurvesHomotopic φ
      ⟨fun x => φ (projIcc 0 1 zero_le_one (3 * x.val - 1)),
        φ.continuous.comp (continuous_projIcc.comp (by fun_prop))⟩ := by
  let m : unitInterval → unitInterval := fun x => projIcc 0 1 zero_le_one (3 * x.val - 1)
  have hm_cont : Continuous m := continuous_projIcc.comp (by fun_prop)
  have hm0 : m 0 = 0 := by ext; change max (0 : ℝ) (min 1 (3 * 0 - 1)) = 0; norm_num
  have hm1 : m 1 = 1 := by ext; change max (0 : ℝ) (min 1 (3 * 1 - 1)) = 1; norm_num
  let interp : unitInterval × unitInterval → unitInterval :=
    fun p => projIcc 0 1 zero_le_one ((1 - p.2.val) * p.1.val + p.2.val * (m p.1).val)
  have hinterp_cont : Continuous interp := continuous_projIcc.comp (by fun_prop)
  refine ⟨φ.comp ⟨interp, hinterp_cont⟩, fun _ => mem_univ _,
    fun x => ?_, fun x => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · change φ (projIcc 0 1 zero_le_one ((1 - 0) * x.val + 0 * (m x).val)) = φ x
    congr 1; ext; change max (0 : ℝ) (min 1 ((1 - 0) * x.val + 0 * (m x).val)) = x.val
    simp [x.property.1, x.property.2]
  · change φ (projIcc 0 1 zero_le_one ((1 - 1) * x.val + 1 * (m x).val)) = φ (m x)
    congr 1; ext; change max (0 : ℝ) (min 1 ((1 - 1) * x.val + 1 * (m x).val)) = (m x).val
    simp [(m x).property.1, (m x).property.2]
  · change φ (projIcc 0 1 zero_le_one ((1 - y.val) * 0 + y.val * (m 0).val)) = φ 0
    rw [hm0]; congr 1; ext; change max (0 : ℝ) (min 1 ((1 - y.val) * 0 + y.val * 0)) = 0; norm_num
  · change φ (projIcc 0 1 zero_le_one ((1 - y.val) * 0 + y.val * (m 0).val)) = φ (m 0)
    rw [hm0]; congr 1; ext; change max (0 : ℝ) (min 1 ((1 - y.val) * 0 + y.val * 0)) = 0; norm_num
  · change φ (projIcc 0 1 zero_le_one ((1 - y.val) * 1 + y.val * (m 1).val)) = φ 1
    rw [hm1]; congr 1; ext; change max (0 : ℝ) (min 1 ((1 - y.val) * 1 + y.val * 1)) =
        1; ring_nf; norm_num
  · change φ (projIcc 0 1 zero_le_one ((1 - y.val) * 1 + y.val * (m 1).val)) = φ (m 1)
    rw [hm1]; congr 1; ext; change max (0 : ℝ) (min 1 ((1 - y.val) * 1 + y.val * 1)) =
        1; ring_nf; norm_num

/-- In a flat subset `Z ⊆ S` (`IsFlat Z`), any two curves `φ₁, φ₂ : Curve S` with `range φ₁ ⊆ Z`,
`range φ₂ ⊆ Z`, `φ₁ 0 = φ₂ 0`, and `φ₁ 1 = φ₂ 1` are homotopic in `S` (`CurvesHomotopic φ₁ φ₂`). -/
theorem IsFlat.curvesHomotopic {Z : Set S} (hZ : IsFlat Z) {φ₁ φ₂ : Curve S}
    (hφ₁ : range φ₁ ⊆ Z) (hφ₂ : range φ₂ ⊆ Z) (h0 : φ₁ 0 = φ₂ 0) (h1 : φ₁ 1 = φ₂ 1) :
    CurvesHomotopic φ₁ φ₂ := by
  have htwo : 0 < 2 := by decide
  let rev₂ : Curve S := φ₂.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  let γ : Fin 2 → Curve S := ![φ₁, rev₂]
  have hmatch : ∀ i : Fin 2, γ i 1 = γ (finNext htwo i) 0 := by
    intro i
    fin_cases i
    · change φ₁ 1 = φ₂ (unitInterval.symm 0)
      simpa using h1
    · change φ₂ (unitInterval.symm 1) = φ₁ 0
      simpa using h0.symm
  let L : C(Circle, S) := concatLoop htwo γ hmatch
  have hL_range : range L ⊆ Z := by
    dsimp [L]
    rw [range_concatLoop]
    refine iUnion_subset fun i => ?_
    fin_cases i
    · exact hφ₁
    · rintro _ ⟨x, rfl⟩
      exact hφ₂ (mem_range_self _)
  obtain ⟨c, _, H, _, hH0, hH1⟩ := hZ L hL_range
  have hH_arc₁ : ∀ t : unitInterval, H (Circle.exp (Real.pi * t.val), 0) = φ₁ t := by
    intro t
    have hp := concatLoop_exp_piece htwo γ hmatch 0 t
    have hexp : 2 * Real.pi * (((0 : Fin 2).val : ℝ) + t.val) / (2 : ℕ) = Real.pi * t.val := by
      simp only [Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_ofNat]
      ring
    rw [hexp] at hp
    exact (hH0 _).trans hp
  have hH_arc₂ : ∀ t : unitInterval, H (Circle.exp (Real.pi * (2 - t.val)), 0) = φ₂ t := by
    intro t
    have hp := concatLoop_exp_piece htwo γ hmatch 1 (unitInterval.symm t)
    have hexp : 2 * Real.pi * (((1 : Fin 2).val : ℝ) + (unitInterval.symm t).val) / (2 : ℕ) =
        Real.pi * (2 - t.val) := by
      simp only [Fin.val_one, Nat.cast_one, coe_symm_eq, Nat.cast_ofNat]
      ring
    rw [hexp] at hp
    have hγ1 : γ 1 (unitInterval.symm t) = φ₂ t := by
      change φ₂ (unitInterval.symm (unitInterval.symm t)) = φ₂ t
      rw [unitInterval.symm_symm]
    rw [hγ1] at hp
    exact (hH0 _).trans hp
  let m : unitInterval → unitInterval := fun x => projIcc 0 1 zero_le_one (3 * x.val - 1)
  have hm_cont : Continuous m := continuous_projIcc.comp (by fun_prop)
  have hm0 : m 0 = 0 := by ext; change max (0 : ℝ) (min 1 (3 * 0 - 1)) = 0; norm_num
  have hm1 : m 1 = 1 := by ext; change max (0 : ℝ) (min 1 (3 * 1 - 1)) = 1; norm_num
  let k : unitInterval → ℝ := fun x => min (3 * x.val) (min 1 (3 * (1 - x.val)))
  have hk_cont : Continuous k := by fun_prop
  have hk0 : k 0 = 0 := by change min (3 * (0 : ℝ)) (min 1 (3 * (1 - 0))) = 0; norm_num
  have hk1 : k 1 = 0 := by change min (3 * (1 : ℝ)) (min 1 (3 * (1 - 1))) = 0; norm_num
  let τ : unitInterval × unitInterval → unitInterval :=
    fun p => projIcc 0 1 zero_le_one (k p.1 * p.2.val)
  have hτ_cont : Continuous τ := continuous_projIcc.comp (by fun_prop)
  have hτ_y0 : ∀ x : unitInterval, τ (x, 0) = 0 := by
    intro x; ext; change max (0 : ℝ) (min 1 (k x * 0)) = 0; norm_num
  have hτ_0y : ∀ y : unitInterval, τ (0, y) = 0 := by
    intro y; ext; change max (0 : ℝ) (min 1 (k 0 * y.val)) = 0; rw [hk0]; norm_num
  have hτ_1y : ∀ y : unitInterval, τ (1, y) = 0 := by
    intro y; ext; change max (0 : ℝ) (min 1 (k 1 * y.val)) = 0; rw [hk1]; norm_num
  let φ₁' : Curve S := ⟨fun x => φ₁ (m x), φ₁.continuous.comp hm_cont⟩
  let φ₂' : Curve S := ⟨fun x => φ₂ (m x), φ₂.continuous.comp hm_cont⟩
  let midCurve : Curve S :=
    ⟨fun x => H (Circle.exp (Real.pi * (m x).val), τ (x, 1)),
      H.continuous.comp (Continuous.prodMk (by fun_prop) (hτ_cont.comp (by fun_prop)))⟩
  have hmid_eq : ∀ x : unitInterval,
      H (Circle.exp (Real.pi * (2 - (m x).val)), τ (x, 1)) = midCurve x := by
    intro x
    by_cases hx1 : x.val ≤ 1 / 3
    · have hmx : (m x).val = 0 := by
        change max (0 : ℝ) (min 1 (3 * x.val - 1)) = 0
        have : min 1 (3 * x.val - 1) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
        exact max_eq_left this
      change H (Circle.exp (Real.pi * (2 - (m x).val)), τ (x, 1)) =
        H (Circle.exp (Real.pi * (m x).val), τ (x, 1))
      rw [hmx]
      have hexp : Circle.exp (Real.pi * (2 - 0)) = Circle.exp (Real.pi * 0) := by
        have h2pi : Real.pi * (2 - 0) = 2 * Real.pi := by ring
        rw [h2pi, mul_zero, Circle.exp_two_pi, Circle.exp_zero]
      rw [hexp]
    · by_cases hx2 : 2 / 3 ≤ x.val
      · have hmx : (m x).val = 1 := by
          change max (0 : ℝ) (min 1 (3 * x.val - 1)) = 1
          have hmin : min 1 (3 * x.val - 1) = 1 := min_eq_left (by linarith)
          rw [hmin]
          exact max_eq_right zero_le_one
        change H (Circle.exp (Real.pi * (2 - (m x).val)), τ (x, 1)) =
          H (Circle.exp (Real.pi * (m x).val), τ (x, 1))
        rw [hmx]
        ring_nf
      · have hkx : k x = 1 := by
          change min (3 * x.val) (min 1 (3 * (1 - x.val))) = 1
          have hmin1 : min 1 (3 * (1 - x.val)) = 1 := min_eq_left (by linarith)
          rw [hmin1]
          exact min_eq_right (by linarith)
        have hτ1 : τ (x, 1) = 1 := by
          ext; change max (0 : ℝ) (min 1 (k x * 1)) = 1
          rw [hkx]; norm_num
        change H (Circle.exp (Real.pi * (2 - (m x).val)), τ (x, 1)) =
          H (Circle.exp (Real.pi * (m x).val), τ (x, 1))
        rw [hτ1, hH1, hH1]
        rfl
  have hmid0 : midCurve 0 = φ₁ 0 := by
    change H (Circle.exp (Real.pi * (m 0).val), τ (0, 1)) = φ₁ 0
    rw [hm0, hτ_0y 1]
    exact hH_arc₁ 0
  have hmid1 : midCurve 1 = φ₁ 1 := by
    change H (Circle.exp (Real.pi * (m 1).val), τ (1, 1)) = φ₁ 1
    rw [hm1, hτ_1y 1]
    exact hH_arc₁ 1
  have hhom₁' : CurvesHomotopic φ₁' midCurve := by
    refine ⟨⟨fun p => H (Circle.exp (Real.pi * (m p.1).val), τ p),
      H.continuous.comp (Continuous.prodMk (by fun_prop) hτ_cont)⟩,
      fun _ => mem_univ _, fun x => ?_, fun _ => rfl,
      fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
    · change H (Circle.exp (Real.pi * (m x).val), τ (x, 0)) = φ₁ (m x)
      rw [hτ_y0 x]
      exact hH_arc₁ (m x)
    · change H (Circle.exp (Real.pi * (m 0).val), τ (0, y)) = φ₁ (m 0)
      rw [hm0, hτ_0y y]
      exact hH_arc₁ 0
    · change H (Circle.exp (Real.pi * (m 0).val), τ (0, y)) = midCurve 0
      rw [hm0, hτ_0y y, hmid0]
      exact hH_arc₁ 0
    · change H (Circle.exp (Real.pi * (m 1).val), τ (1, y)) = φ₁ (m 1)
      rw [hm1, hτ_1y y]
      exact hH_arc₁ 1
    · change H (Circle.exp (Real.pi * (m 1).val), τ (1, y)) = midCurve 1
      rw [hm1, hτ_1y y, hmid1]
      exact hH_arc₁ 1
  have hhom₂' : CurvesHomotopic φ₂' midCurve := by
    refine ⟨⟨fun p => H (Circle.exp (Real.pi * (2 - (m p.1).val)), τ p),
      H.continuous.comp (Continuous.prodMk (by fun_prop) hτ_cont)⟩,
      fun _ => mem_univ _, fun x => ?_, fun x => hmid_eq x,
      fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
    · change H (Circle.exp (Real.pi * (2 - (m x).val)), τ (x, 0)) = φ₂ (m x)
      rw [hτ_y0 x]
      exact hH_arc₂ (m x)
    · change H (Circle.exp (Real.pi * (2 - (m 0).val)), τ (0, y)) = φ₂ (m 0)
      rw [hm0, hτ_0y y]
      exact hH_arc₂ 0
    · change H (Circle.exp (Real.pi * (2 - (m 0).val)), τ (0, y)) = midCurve 0
      rw [hm0, hτ_0y y, hmid0, h0]
      exact hH_arc₂ 0
    · change H (Circle.exp (Real.pi * (2 - (m 1).val)), τ (1, y)) = φ₂ (m 1)
      rw [hm1, hτ_1y y]
      exact hH_arc₂ 1
    · change H (Circle.exp (Real.pi * (2 - (m 1).val)), τ (1, y)) = midCurve 1
      rw [hm1, hτ_1y y, hmid1, h1]
      exact hH_arc₂ 1
  exact CurvesHomotopic.trans (curvesHomotopic_reparam_three φ₁)
    (CurvesHomotopic.trans hhom₁'
      (CurvesHomotopic.trans (CurvesHomotopic.symm hhom₂')
        (CurvesHomotopic.symm (curvesHomotopic_reparam_three φ₂))))

/-! ## 7. Equivalence of `ForestsHomotopic` and `ForestsHomoplastic`, and Theorems (3.4)–(3.5) -/

theorem pullback_isLink_homeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S') {Γ : Drawing S}
    {e' : Set S'} {u' v' : S'} (h : (mapDrawingHomeo α Γ).toGraph.IsLink e' u' v') :
    Γ.toGraph.IsLink (α.symm '' e') (α.symm u') (α.symm v') := by
  rcases h with ⟨he', hu', hv', hcap'⟩
  rw [mapDrawingHomeo_E] at he'
  rcases he' with ⟨e, he, rfl⟩
  rcases hu' with ⟨u, hu, rfl⟩
  rcases hv' with ⟨v, hv, rfl⟩
  have h_e : α.symm '' (α '' e) = e := α.symm_image_image e
  rw [h_e, α.symm_apply_apply, α.symm_apply_apply]
  refine ⟨he, hu, hv, ?_⟩
  have h1 : α.symm '' (closure (α '' e) ∩ α '' Γ.V) = α.symm '' {α u, α v} :=
    congrArg (image α.symm) hcap'
  have h2 : α.symm '' (closure (α '' e) ∩ α '' Γ.V) = closure e ∩ Γ.V := by
    rw [← α.image_closure, ← image_inter α.injective]
    exact α.symm_image_image _
  rw [h2, image_pair, α.symm_apply_apply, α.symm_apply_apply] at h1
  exact h1

/-- Pullback of a walk `W'` in `(mapDrawingHomeo α Γ).toGraph` to `Γ.toGraph`. -/
def pullbackWalkHomeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S') {Γ : Drawing S}
    {u' v' : S'} :
    GraphWalk (mapDrawingHomeo α Γ).toGraph u' v' →
      GraphWalk Γ.toGraph (α.symm u') (α.symm v')
  | .nil hv' => .nil (by
      rcases hv' with ⟨v, hv, rfl⟩
      change α.symm (α v) ∈ Γ.V
      rwa [α.symm_apply_apply])
  | .cons hlink rest => .cons (pullback_isLink_homeo α hlink) (pullbackWalkHomeo α rest)

theorem support_pullbackWalkHomeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S')
    {Γ : Drawing S} {u' v' : S'} (W' : GraphWalk (mapDrawingHomeo α Γ).toGraph u' v') :
    (pullbackWalkHomeo α W').support = W'.support.map α.symm := by
  induction W' with
  | nil _ => rfl
  | cons _ _ ih => simp [pullbackWalkHomeo, GraphWalk.support, ih]

theorem edges_pullbackWalkHomeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S')
    {Γ : Drawing S} {u' v' : S'} (W' : GraphWalk (mapDrawingHomeo α Γ).toGraph u' v') :
    (pullbackWalkHomeo α W').edges = W'.edges.map (image α.symm) := by
  induction W' with
  | nil _ => rfl
  | cons _ _ ih => simp [pullbackWalkHomeo, GraphWalk.edges, ih]

theorem length_pullbackWalkHomeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S')
    {Γ : Drawing S} {u' v' : S'} (W' : GraphWalk (mapDrawingHomeo α Γ).toGraph u' v') :
    (pullbackWalkHomeo α W').length = W'.length := by
  simp [GraphWalk.length, edges_pullbackWalkHomeo]

theorem isSimple_pullbackWalkHomeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S')
    {Γ : Drawing S} {u' v' : S'} {W' : GraphWalk (mapDrawingHomeo α Γ).toGraph u' v'}
    (hW' : W'.IsSimple) : (pullbackWalkHomeo α W').IsSimple := by
  unfold GraphWalk.IsSimple at hW' ⊢
  rw [support_pullbackWalkHomeo]
  exact hW'.map α.symm.injective

theorem isSimpleClosed_pullbackWalkHomeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S')
    {Γ : Drawing S} {u' : S'} {W' : GraphWalk (mapDrawingHomeo α Γ).toGraph u' u'}
    (hW' : W'.IsSimpleClosed) : (pullbackWalkHomeo α W').IsSimpleClosed := by
  rcases hW' with ⟨hs, he⟩
  refine ⟨?_, ?_⟩
  · rw [support_pullbackWalkHomeo, ← List.map_tail]
    exact hs.map α.symm.injective
  · rw [edges_pullbackWalkHomeo]
    exact he.map (image_injective.mpr α.symm.injective)

theorem _root_.PaperLib.GraphMinor.Surface.CurveTracesWalk.pullback_homeo {S' : Type v}
    [TopologicalSpace S'] (α : S ≃ₜ S')
    {Γ : Drawing S} {u' v' : S'} {φ' : Curve S'}
    {W' : GraphWalk (mapDrawingHomeo α Γ).toGraph u' v'}
    (h : CurveTracesWalk (mapDrawingHomeo α Γ) φ' W') :
    CurveTracesWalk Γ
      (ContinuousMap.comp ⟨α.symm, α.symm.continuous⟩ φ') (pullbackWalkHomeo α W') := by
  induction h with
  | @nil w' hv' φ' hconst =>
    have hv : α.symm w' ∈ Γ.V := by
      rcases hv' with ⟨v, hv, rfl⟩
      rwa [α.symm_apply_apply]
    refine .nil hv _ (fun x => ?_)
    change α.symm (φ' x) = α.symm w'
    rw [hconst x]
  | cons hlink φ₁ φ₂ φ hφ₁ hφ₂ hconcat ih =>
    rcases hconcat with ⟨t₀, ht0, ht1, h0, htv, h1, hle, hge⟩
    refine .cons (pullback_isLink_homeo α hlink)
      (ContinuousMap.comp ⟨α.symm, α.symm.continuous⟩ φ₁)
      (ContinuousMap.comp ⟨α.symm, α.symm.continuous⟩ φ₂)
      (ContinuousMap.comp ⟨α.symm, α.symm.continuous⟩ φ)
      ⟨by change α.symm (φ₁ 0) = _; rw [hφ₁.1],
       by change α.symm (φ₁ 1) = _; rw [hφ₁.2.1], ?_⟩
      ih
      ⟨t₀, ht0, ht1,
       by change α.symm (φ 0) = _; rw [h0],
       by change α.symm (φ t₀) = _; rw [htv],
       by change α.symm (φ 1) = _; rw [h1], ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      rw [← α.symm.image_closure]
      exact mem_image_of_mem α.symm (hφ₁.2.2 (mem_range_self x))
    · intro x hx
      rw [← α.symm.image_closure]
      exact mem_image_of_mem α.symm (hle x hx)
    · intro x hx
      obtain ⟨y, hy⟩ := hge x hx
      exact ⟨y, by change α.symm (φ₂ y) = α.symm (φ x); rw [hy]⟩

theorem IsProper.map_homeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S') {Γ : Drawing S}
    (h : Γ.IsProper) : (mapDrawingHomeo α Γ).IsProper := by
  rintro y ⟨hy_bd, x, hxU, rfl⟩
  have hx_bd : x ∈ bd S := by
    have : α x ∈ α '' bd S := by rwa [image_bd_homeomorph α]
    rcases this with ⟨z, hz, hzx⟩
    exact α.injective hzx ▸ hz
  exact mem_image_of_mem α (h ⟨hx_bd, hxU⟩)

theorem IsGraphForest.map_homeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S') {Γ : Drawing S}
    (h : IsGraphForest Γ.toGraph) : IsGraphForest (mapDrawingHomeo α Γ).toGraph := by
  intro u' W' hW'
  rw [← length_pullbackWalkHomeo α W']
  exact h (α.symm u') (pullbackWalkHomeo α W') (isSimpleClosed_pullbackWalkHomeo α hW')

theorem IsSurfaceForest.map_homeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S') {H : Drawing S}
    (h : IsSurfaceForest H) : IsSurfaceForest (mapDrawingHomeo α H) :=
  ⟨IsProper.map_homeo α h.1, IsGraphForest.map_homeo α h.2⟩

theorem ForestsHomotopic.refl {H : Drawing S} (hH : IsSurfaceForest H)
    (hpath : ∀ s ∈ H.V ∩ bd S, ∀ t ∈ H.V ∩ bd S, s ≠ t →
      ∀ (P₁ P₂ : GraphWalk H.toGraph s t) (φ₁ φ₂ : Curve S),
        P₁.IsSimple → P₂.IsSimple →
        CurveTracesWalk H φ₁ P₁ → CurveTracesWalk H φ₂ P₂ →
        CurvesHomotopic φ₁ φ₂) :
    ForestsHomotopic H H :=
  ⟨hH.1, hH.1, hH.2, hH.2, rfl, fun s hs t ht hne => ⟨Iff.rfl, hpath s hs t ht hne⟩⟩

theorem ForestsHomotopic.symm {H₁ H₂ : Drawing S}
    (h : ForestsHomotopic H₁ H₂) : ForestsHomotopic H₂ H₁ := by
  rcases h with ⟨hp1, hp2, hf1, hf2, hbd, hpaths⟩
  refine ⟨hp2, hp1, hf2, hf1, hbd.symm, fun s hs t ht hne => ?_⟩
  have hs1 : s ∈ H₁.V ∩ bd S := hbd.symm ▸ hs
  have ht1 : t ∈ H₁.V ∩ bd S := hbd.symm ▸ ht
  obtain ⟨hiff, hhom⟩ := hpaths s hs1 t ht1 hne
  refine ⟨hiff.symm, fun P₂ P₁ φ₂ φ₁ hP₂ hP₁ hφ₂ hφ₁ => ?_⟩
  exact CurvesHomotopic.symm (hhom P₁ P₂ φ₁ φ₂ hP₁ hP₂ hφ₁ hφ₂)

theorem ForestsHomotopic.trans {H₁ H₂ H₃ : Drawing S}
    (h₁₂ : ForestsHomotopic H₁ H₂) (h₂₃ : ForestsHomotopic H₂ H₃) :
    ForestsHomotopic H₁ H₃ := by
  rcases h₁₂ with ⟨hp1, _, hf1, _, hbd12, hpaths12⟩
  rcases h₂₃ with ⟨_, hp3, _, hf3, hbd23, hpaths23⟩
  refine ⟨hp1, hp3, hf1, hf3, hbd12.trans hbd23, fun s hs1 t ht1 hne => ?_⟩
  have hs2 : s ∈ H₂.V ∩ bd S := hbd12 ▸ hs1
  have ht2 : t ∈ H₂.V ∩ bd S := hbd12 ▸ ht1
  obtain ⟨hiff12, hhom12⟩ := hpaths12 s hs1 t ht1 hne
  obtain ⟨hiff23, hhom23⟩ := hpaths23 s hs2 t ht2 hne
  refine ⟨hiff12.trans hiff23, fun P₁ P₃ φ₁ φ₃ hP₁ hP₃ hφ₁ hφ₃ => ?_⟩
  obtain ⟨P₂, hP₂⟩ := hiff12.mp ⟨P₁, hP₁⟩
  obtain ⟨φ₂, hφ₂⟩ := exists_curveTracesWalk P₂
  exact CurvesHomotopic.trans
    (hhom12 P₁ P₂ φ₁ φ₂ hP₁ hP₂ hφ₁ hφ₂)
    (hhom23 P₂ P₃ φ₂ φ₃ hP₂ hP₃ hφ₂ hφ₃)

theorem pullback_simple_walk_aux {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S')
    {Γ : Drawing S} {s t : S} {s' t' : S'} (hs : α.symm s' = s) (ht : α.symm t' = t)
    (P' : GraphWalk (mapDrawingHomeo α Γ).toGraph s' t') (hP' : P'.IsSimple) :
    ∃ P : GraphWalk Γ.toGraph s t, P.IsSimple := by
  subst hs ht
  exact ⟨pullbackWalkHomeo α P', isSimple_pullbackWalkHomeo α hP'⟩

theorem pullback_walk_and_trace_aux {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S')
    {Γ : Drawing S} {s t : S} {s' t' : S'} (hs : α.symm s' = s) (ht : α.symm t' = t)
    (P' : GraphWalk (mapDrawingHomeo α Γ).toGraph s' t') (hP' : P'.IsSimple)
    (φ' : Curve S') (hφ' : CurveTracesWalk (mapDrawingHomeo α Γ) φ' P') :
    ∃ P : GraphWalk Γ.toGraph s t, P.IsSimple ∧
      CurveTracesWalk Γ (ContinuousMap.comp ⟨α.symm, α.symm.continuous⟩ φ') P := by
  subst hs ht
  exact ⟨pullbackWalkHomeo α P', isSimple_pullbackWalkHomeo α hP',
    CurveTracesWalk.pullback_homeo α hφ'⟩

theorem ForestsHomotopic.map_homeo {S' : Type v} [TopologicalSpace S'] (α : S ≃ₜ S')
    {H₁ H₂ : Drawing S} (h : ForestsHomotopic H₁ H₂) :
    ForestsHomotopic (mapDrawingHomeo α H₁) (mapDrawingHomeo α H₂) := by
  rcases h with ⟨hp1, hp2, hf1, hf2, hbd, hpaths⟩
  have hbd_img : ∀ H : Drawing S, (mapDrawingHomeo α H).V ∩ bd S' = α '' (H.V ∩ bd S) := by
    intro H
    change α '' H.V ∩ bd S' = α '' (H.V ∩ bd S)
    rw [← image_bd_homeomorph α, ← image_inter α.injective]
  refine ⟨IsProper.map_homeo α hp1, IsProper.map_homeo α hp2,
    IsGraphForest.map_homeo α hf1, IsGraphForest.map_homeo α hf2,
    by rw [hbd_img, hbd_img, hbd], fun s' hs' t' ht' hne' => ?_⟩
  rw [hbd_img] at hs' ht'
  rcases hs' with ⟨s, hs, rfl⟩
  rcases ht' with ⟨t, ht, rfl⟩
  have hne : s ≠ t := fun h_eq => hne' (congrArg α h_eq)
  obtain ⟨hiff, hhom⟩ := hpaths s hs t ht hne
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨P₁', hP₁'⟩
      obtain ⟨P₁, hP₁⟩ := pullback_simple_walk_aux α (α.symm_apply_apply s)
          (α.symm_apply_apply t) P₁' hP₁'
      obtain ⟨P₂, hP₂⟩ := hiff.mp ⟨P₁, hP₁⟩
      exact ⟨mapWalkHomeo α P₂, isSimple_mapWalkHomeo α hP₂⟩
    · rintro ⟨P₂', hP₂'⟩
      obtain ⟨P₂, hP₂⟩ := pullback_simple_walk_aux α (α.symm_apply_apply s)
          (α.symm_apply_apply t) P₂' hP₂'
      obtain ⟨P₁, hP₁⟩ := hiff.mpr ⟨P₂, hP₂⟩
      exact ⟨mapWalkHomeo α P₁, isSimple_mapWalkHomeo α hP₁⟩
  · intro P₁' P₂' φ₁' φ₂' hP₁' hP₂' hφ₁' hφ₂'
    obtain ⟨P₁, hP₁, htr₁⟩ :=
      pullback_walk_and_trace_aux α (α.symm_apply_apply s) (α.symm_apply_apply t) P₁' hP₁' φ₁' hφ₁'
    obtain ⟨P₂, hP₂, htr₂⟩ :=
      pullback_walk_and_trace_aux α (α.symm_apply_apply s) (α.symm_apply_apply t) P₂' hP₂' φ₂' hφ₂'
    have hhom_pull := hhom P₁ P₂ _ _ hP₁ hP₂ htr₁ htr₂
    have hhom_push := CurvesHomotopic.map_homeo α hhom_pull
    have h_comp₁ : ContinuousMap.comp ⟨α, α.continuous⟩
        (ContinuousMap.comp ⟨α.symm, α.symm.continuous⟩ φ₁') = φ₁' := by
      ext x; simp
    have h_comp₂ : ContinuousMap.comp ⟨α, α.continuous⟩
        (ContinuousMap.comp ⟨α.symm, α.symm.continuous⟩ φ₂') = φ₂' := by
      ext x; simp
    rwa [h_comp₁, h_comp₂] at hhom_push

theorem mapDrawingHomeo_trans {S' : Type v} {S'' : Type w} [TopologicalSpace S']
    [TopologicalSpace S'']
    (α : S ≃ₜ S') (β : S' ≃ₜ S'') (Γ : Drawing S) :
    mapDrawingHomeo β (mapDrawingHomeo α Γ) = mapDrawingHomeo (α.trans β) Γ := by
  cases Γ
  simp only [mapDrawingHomeo, Drawing.mk.injEq]
  constructor <;> ext z <;> simp [Homeomorph.trans_apply]

theorem mapDrawingHomeo_refl (Γ : Drawing S) :
    mapDrawingHomeo (Homeomorph.refl S) Γ = Γ := by
  cases Γ
  simp [mapDrawingHomeo]

theorem ForestsHomoplastic.symm {H₁ H₂ : Drawing S}
    (h : ForestsHomoplastic H₁ H₂) : ForestsHomoplastic H₂ H₁ := by
  rcases h with ⟨α, hα_bd, hhom⟩
  refine ⟨α.symm, fun x hx => (α.symm_apply_eq).mpr (hα_bd x hx).symm, ?_⟩
  have hhom' := ForestsHomotopic.map_homeo α.symm (ForestsHomotopic.symm hhom)
  rwa [mapDrawingHomeo_symm_mapDrawingHomeo] at hhom'

theorem ForestsHomoplastic.trans {H₁ H₂ H₃ : Drawing S}
    (h₁₂ : ForestsHomoplastic H₁ H₂) (h₂₃ : ForestsHomoplastic H₂ H₃) :
    ForestsHomoplastic H₁ H₃ := by
  rcases h₁₂ with ⟨α, hα_bd, hhom₁₂⟩
  rcases h₂₃ with ⟨β, hβ_bd, hhom₂₃⟩
  refine ⟨α.trans β, fun x hx => by simp [Homeomorph.trans_apply, hα_bd x hx, hβ_bd x hx], ?_⟩
  rw [← mapDrawingHomeo_trans]
  exact ForestsHomotopic.trans (ForestsHomotopic.map_homeo β hhom₁₂) hhom₂₃

/-! ## 8. Proof of Theorem (3.4) and Theorem (3.5) -/

/-- For any vertex `s ∈ H.V`, `H.span {s} ∅` is a connected subdrawing of `H` with `V = {s}` and
`U = {s}`. -/
theorem span_singleton_empty [T1Space S] {H : Drawing S} {s : S} (hs : s ∈ H.V) :
    (H.span {s} ∅).V = {s} ∧ (H.span {s} ∅).U = {s} ∧
      (H.span {s} ∅).IsSubdrawing H ∧ (H.span {s} ∅).IsConnected := by
  have hV : (H.span {s} ∅).V = {s} := by
    change ({s} ∩ H.V) ∪ ⋃ e ∈ (∅ : Set (Set S)) ∩ H.E, closure e ∩ H.V = {s}
    simp [inter_eq_self_of_subset_left (singleton_subset_iff.mpr hs)]
  have hU : (H.span {s} ∅).U = {s} := by
    change H.spanV {s} ∅ ∪ ⋃ e ∈ (∅ : Set (Set S)) ∩ H.E, closure e = {s}
    rw [show H.spanV {s} ∅ = (H.span {s} ∅).V from rfl, hV]
    simp
  have hE : (H.span {s} ∅).E = ∅ := by
    rw [H.span_E, empty_inter]
  refine ⟨hV, hU, ⟨by rw [hV]; exact singleton_subset_iff.mpr hs, by rw [hE]; exact empty_subset _⟩,
    ⟨⟨s, by rw [hV]; exact mem_singleton s⟩, ?_⟩⟩
  intro u hu v hv
  have hu' : u = s := by rw [hV] at hu; exact mem_singleton_iff.mp hu
  have hv' : v = s := by rw [hV] at hv; exact mem_singleton_iff.mp hv
  rw [hu', hv']
  have hs' : s ∈ (H.span {s} ∅).toGraph.vertexSet := by
    change s ∈ (H.span {s} ∅).V
    rw [hV]
    exact mem_singleton s
  exact ⟨.nil hs'⟩

/-- Graph Minors VII, (3.4), Claim (2) (page 220):
"(2) *If $G$ is an $X$-matching surrounding $Y$-forests $H, H'$ then $H$ and $H'$ are
homotopic.*" -/
theorem theorem_3_4_claim_2 (hS : IsSurface S) {Y : Set S} {G H₁ H₂ : Drawing S}
    (hH₁ : IsYForest Y H₁) (hH₂ : IsYForest Y H₂)
    (hG₁ : MatchingStrictlySurroundsForest G H₁)
    (hG₂ : MatchingStrictlySurroundsForest G H₂) :
    ForestsHomotopic H₁ H₂ := by
  have : T2Space S := hS.2.1
  rcases hH₁ with ⟨⟨hp₁, hf₁⟩, hY₁⟩
  rcases hH₂ with ⟨⟨hp₂, hf₂⟩, hY₂⟩
  rcases hG₁ with ⟨⟨hdisj₁, hsurr₁⟩, hstrict₁⟩
  rcases hG₂ with ⟨⟨hdisj₂, hsurr₂⟩, hstrict₂⟩
  refine ⟨hp₁, hp₂, hf₁, hf₂, hY₁.trans hY₂.symm, fun s hs t ht hne => ?_⟩
  have hs₂ : s ∈ H₂.V ∩ bd S := hY₂.symm ▸ hY₁ ▸ hs
  have ht₂ : t ∈ H₂.V ∩ bd S := hY₂.symm ▸ hY₁ ▸ ht
  obtain ⟨hVs, hUs, hsub_s, hconn_s⟩ := span_singleton_empty hs.1
  have hne_s : ((H₁.span {s} ∅).V ∩ bd S).Nonempty := ⟨s, by rw [hVs]; exact ⟨rfl, hs.2⟩⟩
  obtain ⟨r, hr_mem, hr_sc, hUs_r⟩ := hsurr₁ (H₁.span {s} ∅) hsub_s hconn_s hne_s
  have hs_r : s ∈ r := hUs_r (by rw [hUs]; exact mem_singleton s)
  have hr_eq : r = connectedComponentIn (univ \ G.U) s := by
    rcases hr_mem with ⟨z, _, rfl⟩
    exact connectedComponentIn_eq hs_r
  have h_curve_in_r : ∀ {H : Drawing S} {P : GraphWalk H.toGraph s t} {φ : Curve S},
      G.U ∩ H.U = ∅ → CurveTracesWalk H φ P → range φ ⊆ r ∧ t ∈ r := by
    intro H P φ hdisj hφ
    have hφ_ends := hφ.endpoints
    have hφ_U : range φ ⊆ univ \ G.U := by
      intro x hx
      refine ⟨mem_univ x, fun hxG => ?_⟩
      exact eq_empty_iff_forall_notMem.mp hdisj x ⟨hxG, hφ.range_subset_U hx⟩
    have hφ_sub_r : range φ ⊆ r := by
      rw [hr_eq]
      exact (isPreconnected_range φ.continuous).subset_connectedComponentIn
        ⟨0, hφ_ends.1⟩ hφ_U
    exact ⟨hφ_sub_r, hφ_sub_r ⟨1, hφ_ends.2⟩⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨P₁, hP₁⟩
    obtain ⟨φ₁, hφ₁⟩ := exists_curveTracesWalk P₁
    have ht_r : t ∈ r := (h_curve_in_r hdisj₁ hφ₁).2
    exact hstrict₂ s hs₂ t ht₂ hne r hr_mem hs_r ht_r
  · rintro ⟨P₂, hP₂⟩
    obtain ⟨φ₂, hφ₂⟩ := exists_curveTracesWalk P₂
    have ht_r : t ∈ r := (h_curve_in_r hdisj₂ hφ₂).2
    exact hstrict₁ s hs t ht hne r hr_mem hs_r ht_r
  · intro P₁ P₂ φ₁ φ₂ _ _ hφ₁ hφ₂
    have hφ₁_r : range φ₁ ⊆ r := (h_curve_in_r hdisj₁ hφ₁).1
    have hφ₂_r : range φ₂ ⊆ r := (h_curve_in_r hdisj₂ hφ₂).1
    have hr_flat : IsFlat r := IsSimplyConnectedSubset.isFlat hS hr_sc
    exact IsFlat.curvesHomotopic hr_flat hφ₁_r hφ₂_r
      (hφ₁.endpoints.1.trans hφ₂.endpoints.1.symm)
      (hφ₁.endpoints.2.trans hφ₂.endpoints.2.symm)

/-- Transport of `MatchingStrictlySurroundsForest` along a homeomorphism `α : S ≃ₜ S'`. -/
theorem MatchingStrictlySurroundsForest.map_homeo {S' : Type v} [TopologicalSpace S'] [T2Space S]
    (α : S ≃ₜ S') {G : Drawing S} {G' : Drawing S'} {H : Drawing S}
    (hU : α '' G.U = G'.U) (hsurr : MatchingStrictlySurroundsForest G H) :
    MatchingStrictlySurroundsForest G' (mapDrawingHomeo α H) := by
  have : T2Space S' := α.symm.isEmbedding.t2Space
  rcases hsurr with ⟨⟨hdisj, hcomp⟩, hstrict⟩
  have hR_eq : ∀ r' ∈ G'.R, ∃ r ∈ G.R, r' = α '' r := by
    rintro r' ⟨y', hy', rfl⟩
    let y := α.symm y'
    have hy : y ∈ univ \ G.U := by
      refine ⟨mem_univ y, fun hyG => hy'.2 ?_⟩
      rw [← hU]
      exact ⟨y, hyG, α.apply_symm_apply y'⟩
    refine ⟨connectedComponentIn (univ \ G.U) y, ⟨y, hy, rfl⟩, ?_⟩
    apply Subset.antisymm
    · have hpre : IsPreconnected (α.symm '' connectedComponentIn (univ \ G'.U) y') :=
        isPreconnected_connectedComponentIn.image α.symm α.symm.continuous.continuousOn
      have hsub : α.symm '' connectedComponentIn (univ \ G'.U) y' ⊆ univ \ G.U := by
        rintro _ ⟨z', hz', rfl⟩
        have hz'_compl : z' ∈ univ \ G'.U := connectedComponentIn_subset _ _ hz'
        refine ⟨mem_univ _, fun hzG => hz'_compl.2 ?_⟩
        rw [← hU]
        exact ⟨α.symm z', hzG, α.apply_symm_apply z'⟩
      have hmem : y ∈ α.symm '' connectedComponentIn (univ \ G'.U) y' :=
        mem_image_of_mem α.symm (mem_connectedComponentIn hy')
      have h_in := hpre.subset_connectedComponentIn hmem hsub
      intro z' hz'
      exact ⟨α.symm z', h_in (mem_image_of_mem α.symm hz'), α.apply_symm_apply z'⟩
    · have hpre : IsPreconnected (α '' connectedComponentIn (univ \ G.U) y) :=
        isPreconnected_connectedComponentIn.image α α.continuous.continuousOn
      have hsub : α '' connectedComponentIn (univ \ G.U) y ⊆ univ \ G'.U := by
        rintro _ ⟨z, hz, rfl⟩
        have hz_compl : z ∈ univ \ G.U := connectedComponentIn_subset _ _ hz
        refine ⟨mem_univ _, fun hzG' => hz_compl.2 ?_⟩
        rw [← hU] at hzG'
        rcases hzG' with ⟨w, hw, hwz⟩
        exact α.injective hwz ▸ hw
      have hmem : y' ∈ α '' connectedComponentIn (univ \ G.U) y :=
        ⟨y, mem_connectedComponentIn hy, α.apply_symm_apply y'⟩
      exact hpre.subset_connectedComponentIn hmem hsub
  have hR_img : ∀ r ∈ G.R, α '' r ∈ G'.R := by
    rintro r ⟨z, hz, rfl⟩
    have hαz : α z ∈ univ \ G'.U := by
      refine ⟨mem_univ _, fun h_in => hz.2 ?_⟩
      rw [← hU] at h_in
      rcases h_in with ⟨w, hw, hwz⟩
      exact α.injective hwz ▸ hw
    refine ⟨α z, hαz, ?_⟩
    apply Subset.antisymm
    · have hpre : IsPreconnected (α.symm '' connectedComponentIn (univ \ G'.U) (α z)) :=
        isPreconnected_connectedComponentIn.image α.symm α.symm.continuous.continuousOn
      have hsub : α.symm '' connectedComponentIn (univ \ G'.U) (α z) ⊆ univ \ G.U := by
        rintro _ ⟨w', hw', rfl⟩
        have hw'_c := connectedComponentIn_subset _ _ hw'
        refine ⟨mem_univ _, fun hw => hw'_c.2 ?_⟩
        rw [← hU]
        exact ⟨α.symm w', hw, α.apply_symm_apply w'⟩
      have hz_in : z ∈ α.symm '' connectedComponentIn (univ \ G'.U) (α z) :=
        ⟨α z, mem_connectedComponentIn hαz, α.symm_apply_apply z⟩
      intro y' hy'
      exact ⟨α.symm y', hpre.subset_connectedComponentIn hz_in hsub (mem_image_of_mem α.symm hy'),
        α.apply_symm_apply y'⟩
    · have hpre : IsPreconnected (α '' connectedComponentIn (univ \ G.U) z) :=
        isPreconnected_connectedComponentIn.image α α.continuous.continuousOn
      have hsub : α '' connectedComponentIn (univ \ G.U) z ⊆ univ \ G'.U := by
        rintro _ ⟨w, hw, rfl⟩
        have hw_c := connectedComponentIn_subset _ _ hw
        refine ⟨mem_univ _, fun hαw => hw_c.2 ?_⟩
        rw [← hU] at hαw
        rcases hαw with ⟨q, hq, hqw⟩
        exact α.injective hqw ▸ hq
      exact hpre.subset_connectedComponentIn
        (mem_image_of_mem α (mem_connectedComponentIn hz)) hsub
  have hsc_map : ∀ {r : Set S}, IsSimplyConnectedSubset r → IsSimplyConnectedSubset (α '' r) := by
    rintro r ⟨harc, hoarc⟩
    refine ⟨?_, ?_⟩
    · rintro a' ⟨a, ha, rfl⟩ b' ⟨b, hb, rfl⟩ hne'
      obtain ⟨L, hLr, hL⟩ := harc a ha b hb (fun h => hne' (congrArg α h))
      refine ⟨α '' L, image_mono hLr, ?_⟩
      obtain ⟨γ, hγ, rfl, rfl, rfl⟩ := hL.exists_arc
      have h1 : IsArcMap (α ∘ γ) := ⟨α.continuous.comp hγ.1, α.injective.comp hγ.2⟩
      simpa [range_comp] using h1.isLineWithEnds
    · intro F' ⟨f'⟩ hF'r
      have hF_sub : α.symm '' F' ⊆ r := by
        rintro _ ⟨y', hy', rfl⟩
        rcases hF'r hy' with ⟨x, hx, rfl⟩
        simpa using hx
      have hF_oarc : IsOArc (α.symm '' F') := ⟨f'.trans (α.symm.image F')⟩
      obtain ⟨Δ, ⟨eΔ⟩, hbdΔ, hΔr⟩ := hoarc (α.symm '' F') hF_oarc hF_sub
      refine ⟨α '' Δ, ⟨eΔ.trans (α.image Δ)⟩, ?_, image_mono hΔr⟩
      calc
        discBd (α '' Δ) = α '' discBd Δ := by
          unfold discBd
          have hbd_eq := image_bd_homeomorph (α.image Δ)
          ext z
          simp only [mem_image, Subtype.exists]
          constructor
          · rintro ⟨w, hw, hw_bd, rfl⟩
            have : ⟨w, hw⟩ ∈ (α.image Δ) '' bd Δ := hbd_eq ▸ hw_bd
            rcases this with ⟨⟨x, hx⟩, hx_bd, hxw⟩
            refine ⟨x, ⟨x, hx, hx_bd, rfl⟩, ?_⟩
            exact congrArg Subtype.val hxw
          · rintro ⟨_, ⟨x, hx, hx_bd, rfl⟩, rfl⟩
            refine ⟨α x, mem_image_of_mem α hx, ?_, rfl⟩
            rw [← hbd_eq]
            exact ⟨⟨x, hx⟩, hx_bd, rfl⟩
        _ = α '' (α.symm '' F') := by rw [hbdΔ]
        _ = F' := α.image_symm_image F'
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← hU]
    change α '' G.U ∩ α '' H.U = ∅
    rw [← image_inter α.injective, hdisj, image_empty]
  · intro H' hsub' hconn' ⟨s', hs'V, hs'bd⟩
    let H₀ := mapDrawingHomeo α.symm H'
    have hH₀_sub : H₀.IsSubdrawing H := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨y', hy'V, rfl⟩
        rcases hsub'.1 hy'V with ⟨x, hx, rfl⟩
        simpa using hx
      · rw [mapDrawingHomeo_E]
        rintro _ ⟨e', he'E, rfl⟩
        have he' := hsub'.2 he'E
        rw [mapDrawingHomeo_E] at he'
        rcases he' with ⟨e, he, rfl⟩
        have : α.symm '' (α '' e) = e := α.symm_image_image e
        rwa [this]
    have hH₀_conn : H₀.IsConnected := by
      refine ⟨hconn'.1.image α.symm, ?_⟩
      rintro _ ⟨u', hu', rfl⟩ _ ⟨v', hv', rfl⟩
      obtain ⟨W'⟩ := hconn'.2 u' hu' v' hv'
      exact ⟨mapWalkHomeo α.symm W'⟩
    have hH₀_bd : (H₀.V ∩ bd S).Nonempty := by
      refine ⟨α.symm s', mem_image_of_mem α.symm hs'V, ?_⟩
      have : α.symm s' ∈ α.symm '' bd S' := mem_image_of_mem α.symm hs'bd
      rwa [image_bd_homeomorph α.symm] at this
    obtain ⟨r, hr_mem, hr_sc, hH₀_r⟩ := hcomp H₀ hH₀_sub hH₀_conn hH₀_bd
    refine ⟨α '' r, hR_img r hr_mem, hsc_map hr_sc, ?_⟩
    calc
      H'.U = α '' (α.symm '' H'.U) := (α.image_symm_image H'.U).symm
      _ = α '' H₀.U := rfl
      _ ⊆ α '' r := image_mono hH₀_r
  · intro s' hs' t' ht' hne' r' hr' hs'r' ht'r'
    obtain ⟨r, hr, rfl⟩ := hR_eq r' hr'
    rcases hs' with ⟨⟨s, hsV, rfl⟩, hs'_bd⟩
    rcases ht' with ⟨⟨t, htV, rfl⟩, ht'_bd⟩
    have hs_bd : s ∈ bd S := by
      have : α s ∈ α '' bd S := by rwa [image_bd_homeomorph α]
      rcases this with ⟨z, hz, hzs⟩
      exact α.injective hzs ▸ hz
    have ht_bd : t ∈ bd S := by
      have : α t ∈ α '' bd S := by rwa [image_bd_homeomorph α]
      rcases this with ⟨z, hz, hzt⟩
      exact α.injective hzt ▸ hz
    rcases hs'r' with ⟨s₁, hs₁r, hs₁_eq⟩
    rcases ht'r' with ⟨t₁, ht₁r, ht₁_eq⟩
    have hs_r : s ∈ r := α.injective hs₁_eq ▸ hs₁r
    have ht_r : t ∈ r := α.injective ht₁_eq ▸ ht₁r
    obtain ⟨P, hP⟩ := hstrict s ⟨hsV, hs_bd⟩ t ⟨htV, ht_bd⟩
      (fun h => hne' (congrArg α h)) r hr hs_r ht_r
    exact ⟨mapWalkHomeo α P, isSimple_mapWalkHomeo α hP⟩

/-- Graph Minors VII, (3.4), Claim (3) (page 220):
"(3) *If $H, H'$ are $Y$-forests surrounded by $X$-matchings $G, G'$, respectively, and $G$ and $G'$
are congruent, then $H$ and $H'$ are homoplastic.*" -/
theorem theorem_3_4_claim_3 (hS : IsSurface S) {Y : Set S} (hY : Y ⊆ bd S)
    {G G' H H' : Drawing S} (hH : IsYForest Y H) (hH' : IsYForest Y H')
    (hsurr : MatchingStrictlySurroundsForest G H)
    (hsurr' : MatchingStrictlySurroundsForest G' H')
    (hcongr : AreCongruentMatchings G G') :
    ForestsHomoplastic H H' := by
  have : T2Space S := hS.2.1
  rcases hcongr with ⟨α, hU, hα_bd⟩
  have hαH_Y : IsYForest Y (mapDrawingHomeo α H) := by
    refine ⟨IsSurfaceForest.map_homeo α hH.1, ?_⟩
    calc
      (mapDrawingHomeo α H).V ∩ bd S = α '' H.V ∩ α '' bd S := by
        rw [image_bd_homeomorph α]; rfl
      _ = α '' (H.V ∩ bd S) := (image_inter α.injective).symm
      _ = α '' Y := by rw [hH.2]
      _ = Y := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [hα_bd x (hY hx)]
          exact hx
        · intro hy
          exact ⟨y, hy, hα_bd y (hY hy)⟩
  have hsurr_α : MatchingStrictlySurroundsForest G' (mapDrawingHomeo α H) :=
    MatchingStrictlySurroundsForest.map_homeo α hU hsurr
  exact ⟨α, hα_bd, theorem_3_4_claim_2 hS hαH_Y hH' hsurr_α hsurr'⟩

/-! ## 9. Canonical Boundary Subsets and Proof of Theorem (3.6) -/

/-- Finite hierarchy of canonical parameters in `Ico (0 : ℝ) 1` closed under taking midpoints with
`insert 1 (canonParams m)`. -/
noncomputable def canonParams : ℕ → Set ℝ
  | 0 => ∅
  | m + 1 =>
      insert 0 (canonParams m ∪
        (fun p : ℝ × ℝ => (p.1 + p.2) / 2) '' (canonParams m ×ˢ insert 1 (canonParams m)))

theorem canonParams_finite (m : ℕ) : (canonParams m).Finite := by
  induction m with
  | zero => exact finite_empty
  | succ m ih =>
    exact (ih.union ((ih.prod (ih.insert 1)).image _)).insert 0

theorem canonParams_subset_Ico (m : ℕ) : canonParams m ⊆ Ico (0 : ℝ) 1 := by
  induction m with
  | zero => exact empty_subset _
  | succ m ih =>
    rintro x (rfl | hx | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩)
    · exact ⟨le_rfl, zero_lt_one⟩
    · exact ih hx
    · have ha' := ih ha
      have hb' : b ∈ Icc (0 : ℝ) 1 := by
        rcases hb with rfl | hb
        · exact ⟨zero_le_one, le_rfl⟩
        · exact Ico_subset_Icc_self (ih hb)
      exact ⟨by linarith [ha'.1, hb'.1], by linarith [ha'.2, hb'.2]⟩

theorem canonParams_mono {m n : ℕ} (h : m ≤ n) : canonParams m ⊆ canonParams n := by
  induction h with
  | refl => exact Subset.rfl
  | @step k _ ih =>
    exact ih.trans (subset_union_left.trans (subset_insert 0 _))

/-- Piecewise linear homeomorphism of `ℝ` fixing `(-∞, a] ∪ [b, ∞)` and mapping `u₀ ∈ (a, b)` to
`(a + b) / 2`. -/
noncomputable def bumpMid (a u₀ b u : ℝ) : ℝ :=
  if u ≤ a then u
  else if u ≤ u₀ then a + (b - a) / 2 * ((u - a) / (u₀ - a))
  else if u ≤ b then (a + b) / 2 + (b - a) / 2 * ((u - u₀) / (b - u₀))
  else u

theorem continuous_bumpMid {a u₀ b : ℝ} (ha : a < u₀) (hb : u₀ < b) :
    Continuous (bumpMid a u₀ b) := by
  have hau : u₀ - a ≠ 0 := by linarith
  have hbu : b - u₀ ≠ 0 := by linarith
  unfold bumpMid
  refine Continuous.if_le continuous_id ?_ continuous_id continuous_const (fun x hx => ?_)
  · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun x hx => ?_)
    · refine Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const
        (fun x hx => ?_)
      rw [hx, div_self hbu]
      ring
    · simp only [hx, hb.le, ↓reduceIte, div_self hau, sub_self, zero_div]
      ring
  · simp only [hx, ha.le, ↓reduceIte, sub_self, zero_div]
    ring

theorem strictMono_bumpMid {a u₀ b : ℝ} (ha : a < u₀) (hb : u₀ < b) :
    StrictMono (bumpMid a u₀ b) := by
  have hau : 0 < u₀ - a := by linarith
  have hbu : 0 < b - u₀ := by linarith
  have hba : 0 < (b - a) / 2 := by linarith
  have h_val_a : bumpMid a u₀ b a = a := by simp [bumpMid]
  have h_val_u₀ : bumpMid a u₀ b u₀ = (a + b) / 2 := by
    unfold bumpMid
    have h1 : ¬ (u₀ ≤ a) := by linarith
    simp [h1, div_self hau.ne']
    ring
  have h_val_b : bumpMid a u₀ b b = b := by
    unfold bumpMid
    have h1 : ¬ (b ≤ a) := by linarith
    have h2 : ¬ (b ≤ u₀) := by linarith
    simp [h1, h2, div_self hbu.ne']
    ring
  have h_piece1 : ∀ {x y : ℝ}, x < y → y ≤ a → bumpMid a u₀ b x < bumpMid a u₀ b y := by
    intro x y hxy hy
    have hx : x ≤ a := hxy.le.trans hy
    simp [bumpMid, hx, hy, hxy]
  have h_piece2 : ∀ {x y : ℝ}, a ≤ x → x < y → y ≤ u₀ → bumpMid a u₀ b x < bumpMid a u₀ b y := by
    intro x y hx hxy hy
    rcases eq_or_lt_of_le hx with rfl | hx'
    · rw [h_val_a]
      have hy_not_a : ¬ (y ≤ a) := by linarith
      unfold bumpMid
      simp only [hy_not_a, hy, ↓reduceIte]
      have hpos : 0 < (b - a) / 2 * ((y - a) / (u₀ - a)) :=
        mul_pos hba (div_pos (by linarith) hau)
      linarith
    · have hx_not_a : ¬ (x ≤ a) := by linarith
      have hy_not_a : ¬ (y ≤ a) := by linarith
      have hx_u₀ : x ≤ u₀ := hxy.le.trans hy
      unfold bumpMid
      simp only [hx_not_a, hy_not_a, hx_u₀, hy, ↓reduceIte]
      have hdiv : (x - a) / (u₀ - a) < (y - a) / (u₀ - a) :=
        div_lt_div_of_pos_right (by linarith) hau
      have hmul : (b - a) / 2 * ((x - a) / (u₀ - a)) < (b - a) / 2 * ((y - a) / (u₀ - a)) :=
        mul_lt_mul_of_pos_left hdiv hba
      linarith
  have h_piece3 : ∀ {x y : ℝ}, u₀ ≤ x → x < y → y ≤ b → bumpMid a u₀ b x < bumpMid a u₀ b y := by
    intro x y hx hxy hy
    rcases eq_or_lt_of_le hx with rfl | hx'
    · rw [h_val_u₀]
      have hy_not_a : ¬ (y ≤ a) := by linarith
      have hy_not_u₀ : ¬ (y ≤ u₀) := by linarith
      unfold bumpMid
      simp only [hy_not_a, hy_not_u₀, hy, ↓reduceIte]
      have hpos : 0 < (b - a) / 2 * ((y - u₀) / (b - u₀)) :=
        mul_pos hba (div_pos (by linarith) hbu)
      linarith
    · have hx_not_a : ¬ (x ≤ a) := by linarith
      have hy_not_a : ¬ (y ≤ a) := by linarith
      have hx_not_u₀ : ¬ (x ≤ u₀) := by linarith
      have hy_not_u₀ : ¬ (y ≤ u₀) := by linarith
      have hx_b : x ≤ b := hxy.le.trans hy
      unfold bumpMid
      simp only [hx_not_a, hy_not_a, hx_not_u₀, hy_not_u₀, hx_b, hy, ↓reduceIte]
      have hdiv : (x - u₀) / (b - u₀) < (y - u₀) / (b - u₀) :=
        div_lt_div_of_pos_right (by linarith) hbu
      have hmul : (b - a) / 2 * ((x - u₀) / (b - u₀)) < (b - a) / 2 * ((y - u₀) / (b - u₀)) :=
        mul_lt_mul_of_pos_left hdiv hba
      linarith
  have h_piece4 : ∀ {x y : ℝ}, b ≤ x → x < y → bumpMid a u₀ b x < bumpMid a u₀ b y := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hx with rfl | hx'
    · rw [h_val_b]
      have hy_not_a : ¬ (y ≤ a) := by linarith
      have hy_not_u₀ : ¬ (y ≤ u₀) := by linarith
      have hy_not_b : ¬ (y ≤ b) := by linarith
      unfold bumpMid
      simp [hy_not_a, hy_not_u₀, hy_not_b, hxy]
    · have hx_not_a : ¬ (x ≤ a) := by linarith
      have hy_not_a : ¬ (y ≤ a) := by linarith
      have hx_not_u₀ : ¬ (x ≤ u₀) := by linarith
      have hy_not_u₀ : ¬ (y ≤ u₀) := by linarith
      have hx_not_b : ¬ (x ≤ b) := by linarith
      have hy_not_b : ¬ (y ≤ b) := by linarith
      unfold bumpMid
      simp [hx_not_a, hy_not_a, hx_not_u₀, hy_not_u₀, hx_not_b, hy_not_b, hxy]
  intro x y hxy
  by_cases hy_a : y ≤ a
  · exact h_piece1 hxy hy_a
  · by_cases hy_u₀ : y ≤ u₀
    · by_cases hx_a : x < a
      · exact (h_piece1 hx_a le_rfl).trans (h_piece2 le_rfl (by linarith) hy_u₀)
      · exact h_piece2 (not_lt.mp hx_a) hxy hy_u₀
    · by_cases hy_b : y ≤ b
      · by_cases hx_u₀ : x < u₀
        · have h1 : bumpMid a u₀ b x < bumpMid a u₀ b u₀ := by
            by_cases hx_a : x < a
            · exact (h_piece1 hx_a le_rfl).trans (h_piece2 le_rfl ha le_rfl)
            · exact h_piece2 (not_lt.mp hx_a) hx_u₀ le_rfl
          exact h1.trans (h_piece3 le_rfl (by linarith) hy_b)
        · exact h_piece3 (not_lt.mp hx_u₀) hxy hy_b
      · by_cases hx_b : x < b
        · have h1 : bumpMid a u₀ b x < bumpMid a u₀ b b := by
            by_cases hx_u₀ : x < u₀
            · have h0 : bumpMid a u₀ b x < bumpMid a u₀ b u₀ := by
                by_cases hx_a : x < a
                · exact (h_piece1 hx_a le_rfl).trans (h_piece2 le_rfl ha le_rfl)
                · exact h_piece2 (not_lt.mp hx_a) hx_u₀ le_rfl
              exact h0.trans (h_piece3 le_rfl hb le_rfl)
            · exact h_piece3 (not_lt.mp hx_u₀) hx_b le_rfl
          exact h1.trans (h_piece4 le_rfl (by linarith))
        · exact h_piece4 (not_lt.mp hx_b) hxy

theorem bumpMid_apply_u₀ {a u₀ b : ℝ} (ha : a < u₀) :
    bumpMid a u₀ b u₀ = (a + b) / 2 := by
  have hau : u₀ - a ≠ 0 := by linarith
  have h1 : ¬ (u₀ ≤ a) := by linarith
  unfold bumpMid
  simp [h1, div_self hau]
  ring

theorem bumpMid_fix {a u₀ b z : ℝ} (ha : a < u₀) (hb : u₀ < b) (hz : z ≤ a ∨ b ≤ z) :
    bumpMid a u₀ b z = z := by
  rcases hz with hza | hbz
  · simp [bumpMid, hza]
  · rcases eq_or_lt_of_le hbz with rfl | hbz'
    · have h1 : ¬ (b ≤ a) := by linarith
      have h2 : ¬ (b ≤ u₀) := by linarith
      have hbu : b - u₀ ≠ 0 := by linarith
      unfold bumpMid
      simp [h1, h2, div_self hbu]
      ring
    · have h1 : ¬ (z ≤ a) := by linarith
      have h2 : ¬ (z ≤ u₀) := by linarith
      have h3 : ¬ (z ≤ b) := by linarith
      simp [bumpMid, h1, h2, h3]

theorem exists_Ico_param_of_mem_cuff {C : Set S} (φ : Circle ≃ₜ C) {x : S} (hx : x ∈ C) :
    ∃ u ∈ Ico (0 : ℝ) 1, (φ (ee u)).val = x := by
  obtain ⟨r, hr⟩ := ee_surjective (φ.symm ⟨x, hx⟩)
  refine ⟨Int.fract r, ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩, ?_⟩
  have h1 : ee (Int.fract r) = ee r := by
    have h2 := (Int.fract_add_floor r).symm
    have h3 := ee_add_int (Int.fract r) ⌊r⌋
    rw [← h2] at h3
    exact h3.symm
  rw [h1, hr]
  simp

theorem move_one_point_on_cuff (hS : IsSurface S) {C U : Set S} (hC : IsCuff C) (hU : IsOpen U)
    (hCU : C ⊆ U) (φ : Circle ≃ₜ C) (m : ℕ) {F : Set ℝ}
    (hF : F ⊆ canonParams m) (hF0 : 0 < m → 0 ∈ F) {x₀ : S} (hx₀ : x₀ ∈ C) :
    ∃ (α : S ≃ₜ S) (F' : Set ℝ),
      F ⊆ F' ∧ F' ⊆ canonParams (m + 1) ∧ 0 ∈ F' ∧
      α x₀ ∈ (fun u => (φ (ee u)).val) '' F' ∧
      (∀ y ∈ (fun u => (φ (ee u)).val) '' F, α y = y) ∧
      (∀ x ∈ C, α x ∈ C) ∧
      (∀ x ∉ U, α x = x) := by
  let ψ : ℝ → S := fun u => (φ (ee u)).val
  have hC_map : ∀ {τ : ℝ → ℝ} {α : S ≃ₜ S},
      (∀ u ∈ Icc (0 : ℝ) 1, α (ψ u) = ψ (τ u)) → ∀ x ∈ C, α x ∈ C := by
    intro τ α hα x hx
    obtain ⟨u, hu, rfl⟩ := exists_Ico_param_of_mem_cuff φ hx
    rw [hα u (Ico_subset_Icc_self hu)]
    exact (φ _).property
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hF_empty : F = ∅ := subset_empty_iff.mp hF
    obtain ⟨u₀, hu₀, hψu₀⟩ := exists_Ico_param_of_mem_cuff φ hx₀
    let τ : ℝ → ℝ := fun u => u - u₀
    have hc : ContinuousOn τ (Icc 0 1) := by fun_prop
    have hm_tau : StrictMonoOn τ (Icc 0 1) := fun a _ b _ hab => sub_lt_sub_right hab u₀
    have h1 : τ 1 = τ 0 + 1 := by dsimp [τ]; ring
    obtain ⟨α, hα_cuff, hα_out⟩ := exists_move_loop hS hC hU hCU φ hc hm_tau h1
    refine ⟨α, {0}, by simp [hF_empty], ?_, mem_singleton 0, ?_, ?_, hC_map hα_cuff, hα_out⟩
    · intro z hz
      rw [mem_singleton_iff.mp hz]
      exact mem_insert 0 _
    · refine ⟨0, mem_singleton 0, ?_⟩
      have hαx₀ := hα_cuff u₀ (Ico_subset_Icc_self hu₀)
      rw [hψu₀] at hαx₀
      dsimp [τ] at hαx₀
      rw [sub_self] at hαx₀
      exact hαx₀.symm
    · simp [hF_empty]
  · have h0F : (0 : ℝ) ∈ F := hF0 hm
    by_cases hx₀_in : x₀ ∈ ψ '' F
    · refine ⟨Homeomorph.refl S, F, Subset.rfl, hF.trans (canonParams_mono (Nat.le_succ m)),
        h0F, hx₀_in, fun y _ => rfl, fun x hx => hx, fun x _ => rfl⟩
    · obtain ⟨u₀, hu₀, hψu₀⟩ := exists_Ico_param_of_mem_cuff φ hx₀
      have hu₀_not_F : u₀ ∉ F := fun huF => hx₀_in ⟨u₀, huF, hψu₀⟩
      have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀.1 (fun h => hu₀_not_F (h ▸ h0F))
      have hu₀_lt_one : u₀ < 1 := hu₀.2
      have hF_fin : F.Finite := (canonParams_finite m).subset hF
      let F_left := {z ∈ F | z < u₀}
      have hFl_fin : F_left.Finite := hF_fin.subset (fun z hz => hz.1)
      have hFl_ne : F_left.Nonempty := ⟨0, h0F, hu₀_pos⟩
      let a := hFl_fin.toFinset.max' (hFl_fin.toFinset_nonempty.mpr hFl_ne)
      have ha_mem : a ∈ F_left := hFl_fin.mem_toFinset.mp (Finset.max'_mem _ _)
      have ha_F : a ∈ F := ha_mem.1
      have ha_lt : a < u₀ := ha_mem.2
      have ha_ge : ∀ z ∈ F, z < u₀ → z ≤ a := fun z hz hzu =>
        Finset.le_max' _ _ (hFl_fin.mem_toFinset.mpr ⟨hz, hzu⟩)
      let F_right := insert (1 : ℝ) {z ∈ F | u₀ < z}
      have hFr_fin : F_right.Finite := (hF_fin.sep _).insert 1
      have hFr_ne : F_right.Nonempty := ⟨1, mem_insert 1 _⟩
      let b := hFr_fin.toFinset.min' (hFr_fin.toFinset_nonempty.mpr hFr_ne)
      have hb_mem : b ∈ F_right := hFr_fin.mem_toFinset.mp (Finset.min'_mem _ _)
      have hb_gt : u₀ < b := by
        rcases hb_mem with hb1 | hb'
        · exact hb1.symm ▸ hu₀_lt_one
        · exact hb'.2
      have hb_le_one : b ≤ 1 :=
        Finset.min'_le _ _ (hFr_fin.mem_toFinset.mpr (mem_insert 1 _))
      have hb_le : ∀ z ∈ F, u₀ < z → b ≤ z := fun z hz huz =>
        Finset.min'_le _ _ (hFr_fin.mem_toFinset.mpr (Or.inr ⟨hz, huz⟩))
      have ha_nonneg : 0 ≤ a := (canonParams_subset_Ico m (hF ha_F)).1
      let τ := bumpMid a u₀ b
      have hc : ContinuousOn τ (Icc 0 1) := (continuous_bumpMid ha_lt hb_gt).continuousOn
      have hm_tau : StrictMonoOn τ (Icc 0 1) := (strictMono_bumpMid ha_lt hb_gt).strictMonoOn _
      have hτ0 : τ 0 = 0 := bumpMid_fix ha_lt hb_gt (Or.inl ha_nonneg)
      have hτ1 : τ 1 = 1 := bumpMid_fix ha_lt hb_gt (Or.inr hb_le_one)
      have h1 : τ 1 = τ 0 + 1 := by rw [hτ0, hτ1, zero_add]
      obtain ⟨α, hα_cuff, hα_out⟩ := exists_move_loop hS hC hU hCU φ hc hm_tau h1
      let mid := (a + b) / 2
      have hmid_mem : mid ∈ canonParams (m + 1) := by
        refine Or.inr (Or.inr ⟨(a, b), ⟨hF ha_F, ?_⟩, rfl⟩)
        rcases hb_mem with hb1 | hb'
        · exact Or.inl hb1
        · exact Or.inr (hF hb'.1)
      refine ⟨α, insert mid F, subset_insert mid F, ?_, Or.inr h0F, ?_, ?_, hC_map hα_cuff, hα_out⟩
      · rintro z (rfl | hz)
        · exact hmid_mem
        · exact canonParams_mono (Nat.le_succ m) (hF hz)
      · refine ⟨mid, mem_insert mid F, ?_⟩
        have hαx₀ := hα_cuff u₀ (Ico_subset_Icc_self hu₀)
        rw [hψu₀] at hαx₀
        dsimp [τ] at hαx₀
        rw [bumpMid_apply_u₀ ha_lt] at hαx₀
        exact hαx₀.symm
      · rintro _ ⟨z, hzF, rfl⟩
        have hz_Ico := canonParams_subset_Ico m (hF hzF)
        have hαz := hα_cuff z (Ico_subset_Icc_self hz_Ico)
        change α (ψ z) = ψ (τ z) at hαz
        have hz_ne : z ≠ u₀ := fun h => hu₀_not_F (h ▸ hzF)
        have hz_fix : τ z = z := by
          rcases lt_or_gt_of_ne hz_ne with hlt | hgt
          · exact bumpMid_fix ha_lt hb_gt (Or.inl (ha_ge z hzF hlt))
          · exact bumpMid_fix ha_lt hb_gt (Or.inr (hb_le z hzF hgt))
        rw [hαz, hz_fix]

theorem move_finite_set_on_cuff (hS : IsSurface S) {C U : Set S} (hC : IsCuff C) (hU : IsOpen U)
    (hCU : C ⊆ U) (φ : Circle ≃ₜ C) :
    ∀ (k : ℕ) {Z : Set S}, Z ⊆ C → Z.Finite → Z.ncard ≤ k →
      ∃ (α : S ≃ₜ S) (F : Set ℝ),
        F ⊆ canonParams k ∧ (0 < k → 0 ∈ F) ∧
        α '' Z ⊆ (fun u => (φ (ee u)).val) '' F ∧
        (∀ x ∈ C, α x ∈ C) ∧
        (∀ x ∉ U, α x = x) := by
  intro k
  induction k with
  | zero =>
    intro Z _ hZfin hZcard
    have hZ_empty : Z = ∅ := (ncard_eq_zero hZfin).mp (Nat.le_zero.mp hZcard)
    refine ⟨Homeomorph.refl S, ∅, Subset.rfl, fun h => (lt_irrefl 0 h).elim, ?_,
      fun x hx => hx, fun x _ => rfl⟩
    simp [hZ_empty]
  | succ k ih =>
    intro Z hZC hZfin hZcard
    rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · refine ⟨Homeomorph.refl S, {0}, ?_, fun _ => mem_singleton 0, by simp,
        fun x hx => hx, fun x _ => rfl⟩
      intro z hz
      rw [mem_singleton_iff.mp hz]
      exact mem_insert 0 _
    · let Z' := Z \ {x₀}
      have hZ'C : Z' ⊆ C := sdiff_subset.trans hZC
      have hZ'fin : Z'.Finite := hZfin.sdiff
      have hZ'card : Z'.ncard ≤ k := by
        have h1 : (insert x₀ Z').ncard ≤ k + 1 := by
          rwa [insert_sdiff_singleton, insert_eq_of_mem hx₀]
        rw [ncard_insert_of_notMem (fun (h : x₀ ∈ Z') => h.2 rfl) hZ'fin] at h1
        exact Nat.le_of_succ_le_succ h1
      obtain ⟨α₁, F₁, hF₁_sub, hF₁_0, hα₁_Z', hα₁_C, hα₁_out⟩ := ih hZ'C hZ'fin hZ'card
      have hα₁x₀ : α₁ x₀ ∈ C := hα₁_C x₀ (hZC hx₀)
      obtain ⟨α₂, F', hF₁_F', hF'_sub, hF'_0, hα₂_x₀, hα₂_fix, hα₂_C, hα₂_out⟩ :=
        move_one_point_on_cuff hS hC hU hCU φ k hF₁_sub hF₁_0 hα₁x₀
      refine ⟨α₁.trans α₂, F', hF'_sub, fun _ => hF'_0, ?_,
        fun x hx => hα₂_C (α₁ x) (hα₁_C x hx),
        fun x hx => by simp [Homeomorph.trans_apply, hα₁_out x hx, hα₂_out x hx]⟩
      rintro _ ⟨z, hz, rfl⟩
      simp only [Homeomorph.trans_apply]
      by_cases hzx₀ : z = x₀
      · subst hzx₀
        exact hα₂_x₀
      · have hz' : z ∈ Z' := ⟨hz, hzx₀⟩
        have hα₁z : α₁ z ∈ (fun u => (φ (ee u)).val) '' F₁ := hα₁_Z' (mem_image_of_mem α₁ hz')
        rw [hα₂_fix (α₁ z) hα₁z]
        exact image_mono hF₁_F' hα₁z

theorem isClosed_of_mem_cuffs (hS : IsSurface S) {C : Set S} (hC : C ∈ cuffs S) :
    IsClosed C := by
  have : T2Space S := hS.2.1
  have ⟨φ⟩ := (cuff_statement.{u} S hS).2.2 C hC
  have h_eq : C = range (Subtype.val ∘ φ) := by
    ext x
    constructor
    · intro hx
      exact ⟨φ.symm ⟨x, hx⟩, by simp⟩
    · rintro ⟨z, rfl⟩
      exact (φ z).property
  rw [h_eq]
  exact (isCompact_range (continuous_subtypeVal.comp φ.continuous)).isClosed

theorem disjoint_of_mem_cuffs {C₁ C₂ : Set S} (hC₁ : C₁ ∈ cuffs S) (hC₂ : C₂ ∈ cuffs S)
    (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [disjoint_iff_inter_eq_empty]
  by_contra h
  obtain ⟨z, hz₁, hz₂⟩ := ne_empty_iff_nonempty.mp h
  rcases hC₁ with ⟨x₁, _, rfl⟩
  rcases hC₂ with ⟨x₂, _, rfl⟩
  have e₁ := connectedComponentIn_eq hz₁
  have e₂ := connectedComponentIn_eq hz₂
  exact hne (e₁.trans e₂.symm)

/-- For any surface `S` and bound `M : ℕ`, there exists a finite canonical subset
`Z_canon ⊆ bd S` such that any subset `Z ⊆ bd S` of cardinality at most `M` can be mapped into
`Z_canon` by a self-homeomorphism of `S`. -/
theorem exists_canon_bd_homeo (hS : IsSurface S) (M : ℕ) :
    ∃ Z_canon : Set S, Z_canon ⊆ bd S ∧ Z_canon.Finite ∧
      ∀ Z : Set S, Z ⊆ bd S → Z.Finite → Z.ncard ≤ M →
        ∃ β : S ≃ₜ S, β '' Z ⊆ Z_canon := by
  classical
  have hcuffs := cuff_statement.{u} S hS
  have hcuffs_fin := hcuffs.2.1
  have hcuffs_oarc := hcuffs.2.2
  let cuffCanon (C : Set S) : Set S :=
    if hC : C ∈ cuffs S then
      (fun u => ((hcuffs_oarc C hC).some (ee u)).val) '' canonParams M
    else ∅
  have hcuffCanon_sub : ∀ C ∈ cuffs S, cuffCanon C ⊆ C := by
    intro C hC
    dsimp [cuffCanon]
    rw [dite_eq_left_of_eq_true (eq_true hC)]
    rintro _ ⟨u, _, rfl⟩
    exact ((hcuffs_oarc C hC).some (ee u)).property
  have hcuffCanon_fin : ∀ C, (cuffCanon C).Finite := by
    intro C
    dsimp [cuffCanon]
    split_ifs with hC
    · exact (canonParams_finite M).image _
    · exact finite_empty
  have hC_sub_bd : ∀ C ∈ cuffs S, C ⊆ bd S := by
    rintro C ⟨x, _, rfl⟩
    exact connectedComponentIn_subset (bd S) x
  let Z_canon := ⋃ C ∈ cuffs S, cuffCanon C
  refine ⟨Z_canon, iUnion₂_subset (fun C hC => (hcuffCanon_sub C hC).trans (hC_sub_bd C hC)),
    hcuffs_fin.biUnion (fun C _ => hcuffCanon_fin C), ?_⟩
  intro Z hZ_bd hZ_fin hZ_card
  have h_ind : ∀ (𝒜 : Finset (Set S)), (∀ C ∈ 𝒜, C ∈ cuffs S) →
      ∃ α : S ≃ₜ S,
        α '' (Z ∩ ⋃ C ∈ 𝒜, C) ⊆ ⋃ C ∈ 𝒜, cuffCanon C ∧
        ∀ x ∈ bd S \ (⋃ C ∈ 𝒜, C), α x = x := by
    intro 𝒜
    induction 𝒜 using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨Homeomorph.refl S, by simp, fun x _ => rfl⟩
    | @insert C₀ 𝒜 hC₀_not_mem ih =>
      intro h𝒜_cuffs
      have hC₀ : C₀ ∈ cuffs S := h𝒜_cuffs C₀ (Finset.mem_insert_self C₀ 𝒜)
      have h𝒜 : ∀ C ∈ 𝒜, C ∈ cuffs S :=
        fun C hC => h𝒜_cuffs C (Finset.mem_insert_of_mem hC)
      obtain ⟨α₁, hα₁_img, hα₁_fix⟩ := ih h𝒜
      have hC₀_disj_𝒜 : Disjoint C₀ (⋃ C ∈ 𝒜, C) := by
        rw [disjoint_iUnion₂_right]
        intro C hC
        exact disjoint_of_mem_cuffs hC₀ (h𝒜 C hC) (fun h => hC₀_not_mem (h ▸ hC))
      have hα₁_fix_C₀ : ∀ x ∈ C₀, α₁ x = x := by
        intro x hx
        exact hα₁_fix x ⟨hC_sub_bd C₀ hC₀ hx,
          disjoint_left.mp hC₀_disj_𝒜 hx⟩
      let U := (bd S \ C₀)ᶜ
      have hU_open : IsOpen U := (isClosed_bd_diff_cuff hS hC₀).isOpen_compl
      have hC₀_U : C₀ ⊆ U := fun x hx h => h.2 hx
      let φ₀ : Circle ≃ₜ C₀ := (hcuffs_oarc C₀ hC₀).some
      have hZC₀_sub : Z ∩ C₀ ⊆ C₀ := inter_subset_right
      have hZC₀_fin : (Z ∩ C₀).Finite := hZ_fin.subset inter_subset_left
      have hZC₀_card : (Z ∩ C₀).ncard ≤ M :=
        (ncard_le_ncard inter_subset_left hZ_fin).trans hZ_card
      obtain ⟨α₂, F₀, hF₀_sub, _, hα₂_Z, _, hα₂_out⟩ :=
        move_finite_set_on_cuff hS hC₀ hU_open hC₀_U φ₀ M hZC₀_sub hZC₀_fin hZC₀_card
      have hα₂_fix_other : ∀ x ∈ bd S \ C₀, α₂ x = x :=
        fun x hx => hα₂_out x (not_not.mpr hx)
      have hα₂_C₀ : α₂ '' (Z ∩ C₀) ⊆ cuffCanon C₀ := by
        dsimp [cuffCanon]
        rw [dite_eq_left_of_eq_true (eq_true hC₀)]
        exact hα₂_Z.trans (image_mono hF₀_sub)
      refine ⟨α₁.trans α₂, ?_, ?_⟩
      · rintro _ ⟨z, ⟨hzZ, hz_union⟩, rfl⟩
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at hz_union ⊢
        simp only [Homeomorph.trans_apply]
        rcases hz_union with hz_C₀ | hz_𝒜
        · rw [hα₁_fix_C₀ z hz_C₀]
          exact Or.inl (hα₂_C₀ (mem_image_of_mem α₂ ⟨hzZ, hz_C₀⟩))
        · have hα₁z : α₁ z ∈ ⋃ C ∈ 𝒜, cuffCanon C :=
            hα₁_img (mem_image_of_mem α₁ ⟨hzZ, hz_𝒜⟩)
          have hα₁z_other : α₁ z ∈ bd S \ C₀ := by
            have h_in_𝒜 : α₁ z ∈ ⋃ C ∈ 𝒜, C :=
              iUnion₂_mono (fun C hC => hcuffCanon_sub C (h𝒜 C hC)) hα₁z
            refine ⟨iUnion₂_subset (fun C hC => hC_sub_bd C (h𝒜 C hC)) h_in_𝒜, ?_⟩
            exact disjoint_right.mp hC₀_disj_𝒜 h_in_𝒜
          rw [hα₂_fix_other (α₁ z) hα₁z_other]
          exact Or.inr hα₁z
      · intro x hx
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_sdiff, mem_union, not_or] at hx
        have hx₁ : α₁ x = x := hα₁_fix x ⟨hx.1, hx.2.2⟩
        have hx₂ : α₂ x = x := hα₂_fix_other x ⟨hx.1, hx.2.1⟩
        simp [Homeomorph.trans_apply, hx₁, hx₂]
  obtain ⟨β, hβ_img, _⟩ := h_ind hcuffs_fin.toFinset (fun C hC => hcuffs_fin.mem_toFinset.mp hC)
  refine ⟨β, ?_⟩
  have hZ_eq : Z ∩ (⋃ C ∈ hcuffs_fin.toFinset, C) = Z := by
    rw [inter_eq_left]
    intro x hx
    have hx_bd : x ∈ bd S := hZ_bd hx
    refine mem_iUnion₂.mpr ⟨connectedComponentIn (bd S) x, ?_, mem_connectedComponentIn hx_bd⟩
    exact hcuffs_fin.mem_toFinset.mpr ⟨x, hx_bd, rfl⟩
  rw [hZ_eq] at hβ_img
  refine hβ_img.trans (iUnion₂_mono' fun C hC => ⟨C, hcuffs_fin.mem_toFinset.mp hC, Subset.rfl⟩)

theorem vertexValency_mapDrawingHomeo {S' : Type v} [TopologicalSpace S']
    (β : S ≃ₜ S') (G : Drawing S) (v : S) :
    vertexValency (mapDrawingHomeo β G) (β v) = vertexValency G v := by
  unfold vertexValency
  have h_tilde : ∀ e : Set S, tilde (β '' e) = β '' tilde e := by
    intro e
    unfold tilde
    rw [← β.image_closure, ← image_sdiff β.injective]
  have h_inc : ∀ e ∈ G.E,
      (mapDrawingHomeo β G).VertexIncident (β v) (β '' e) ↔ G.VertexIncident v e := by
    intro e he
    unfold Drawing.VertexIncident
    have he' : β '' e ∈ (mapDrawingHomeo β G).E := by
      rw [mapDrawingHomeo_E]
      exact mem_image_of_mem (image β) he
    have hV_iff : β v ∈ (mapDrawingHomeo β G).V ↔ v ∈ G.V :=
      β.injective.mem_set_image
    have hcl_iff : β v ∈ closure (β '' e) ↔ v ∈ closure e := by
      rw [← β.image_closure]
      exact β.injective.mem_set_image
    exact ⟨fun ⟨hV, _, hcl⟩ => ⟨hV_iff.mp hV, Or.inl he, hcl_iff.mp hcl⟩,
      fun ⟨hV, _, hcl⟩ => ⟨hV_iff.mpr hV, Or.inl he', hcl_iff.mpr hcl⟩⟩
  have h_set : ∀ k : ℕ,
      {e' ∈ (mapDrawingHomeo β G).E |
        (mapDrawingHomeo β G).VertexIncident (β v) e' ∧ (tilde e').ncard = k} =
      (image β) '' {e ∈ G.E | G.VertexIncident v e ∧ (tilde e).ncard = k} := by
    intro k
    ext e'
    simp only [mem_sep_iff, mem_image]
    constructor
    · rintro ⟨he'E, hinc', hcard'⟩
      rw [mapDrawingHomeo_E] at he'E
      rcases he'E with ⟨e, heE, rfl⟩
      rw [h_inc e heE] at hinc'
      rw [h_tilde, ncard_image_of_injective _ β.injective] at hcard'
      exact ⟨e, ⟨heE, hinc', hcard'⟩, rfl⟩
    · rintro ⟨e, ⟨heE, hinc, hcard⟩, rfl⟩
      rw [mapDrawingHomeo_E, h_inc e heE, h_tilde, ncard_image_of_injective _ β.injective]
      exact ⟨mem_image_of_mem (image β) heE, hinc, hcard⟩
  rw [h_set 2, h_set 1,
    ncard_image_of_injective _ (image_injective.mpr β.injective),
    ncard_image_of_injective _ (image_injective.mpr β.injective)]

theorem IsMatching.map_homeo {S' : Type v} [TopologicalSpace S'] (β : S ≃ₜ S')
    {G : Drawing S} (hG : IsMatching G) : IsMatching (mapDrawingHomeo β G) := by
  rcases hG with ⟨hprop, hV_bd, hval⟩
  refine ⟨IsProper.map_homeo β hprop, ?_, ?_⟩
  · rw [← image_bd_homeomorph β]
    exact image_mono hV_bd
  · rintro _ ⟨v, hv, rfl⟩
    rw [vertexValency_mapDrawingHomeo]
    exact hval v hv

theorem IsXMatching.map_homeo {S' : Type v} [TopologicalSpace S'] (β : S ≃ₜ S')
    {X : Set S} {G : Drawing S} (hG : IsXMatching X G) :
    IsXMatching (β '' X) (mapDrawingHomeo β G) :=
  ⟨hG.1.map_homeo β, congrArg (image β) hG.2⟩

theorem IsYForest.map_homeo {S' : Type v} [TopologicalSpace S'] (β : S ≃ₜ S')
    {Y : Set S} {H : Drawing S} (hH : IsYForest Y H) :
    IsYForest (β '' Y) (mapDrawingHomeo β H) := by
  refine ⟨IsSurfaceForest.map_homeo β hH.1, ?_⟩
  calc
    (mapDrawingHomeo β H).V ∩ bd S' = β '' H.V ∩ β '' bd S := by
      rw [image_bd_homeomorph β]; rfl
    _ = β '' (H.V ∩ bd S) := (image_inter β.injective).symm
    _ = β '' Y := by rw [hH.2]

theorem ForestsHomoplastic.map_right {H₀ H₁ : Drawing S}
    (h : ForestsHomoplastic H₀ H₁) (α : S ≃ₜ S) (hα : ∀ x ∈ bd S, α x = x) :
    ForestsHomoplastic H₀ (mapDrawingHomeo α H₁) := by
  rcases h with ⟨β, hβ_bd, hhom⟩
  refine ⟨β.trans α, fun x hx => by simp [Homeomorph.trans_apply, hβ_bd x hx, hα x hx], ?_⟩
  rw [← mapDrawingHomeo_trans]
  exact ForestsHomotopic.map_homeo α hhom

theorem ForestsHomoplastic.conj_homeo {S' : Type v} [TopologicalSpace S'] (β : S ≃ₜ S')
    {H : Drawing S} {H' : Drawing S'}
    (h : ForestsHomoplastic (mapDrawingHomeo β H) H') :
    ForestsHomoplastic H (mapDrawingHomeo β.symm H') := by
  rcases h with ⟨α₀, hα₀_bd, hhom⟩
  refine ⟨(β.trans α₀).trans β.symm, fun x hx => ?_, ?_⟩
  · have hβx : β x ∈ bd S' := by
      rw [← image_bd_homeomorph β]
      exact mem_image_of_mem β hx
    have hα₀ : α₀ (β x) = β x := hα₀_bd (β x) hβx
    simp [Homeomorph.trans_apply, hα₀]
  · have hhom' := ForestsHomotopic.map_homeo β.symm hhom
    rwa [mapDrawingHomeo_trans, mapDrawingHomeo_trans] at hhom'

/-- Transport of `IsSurface` along a homeomorphism. -/
theorem isSurface_of_homeo {S' : Type v} [TopologicalSpace S'] (e : S ≃ₜ S') (h : IsSurface S) :
    IsSurface S' := by
  have : CompactSpace S := h.1
  have : T2Space S := h.2.1
  refine ⟨e.surjective.compactSpace e.continuous, e.symm.isEmbedding.t2Space, fun x => ?_⟩
  simpa using isManifoldPoint_of_isOpenEmbedding e.isOpenEmbedding (h.2.2 (e.symm x))

end PaperLib.GraphMinor.GM07
end
