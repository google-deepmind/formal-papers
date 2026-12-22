/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.DiscDrawingPart2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Jordan
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscGrow
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.DrawingOps
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.ArcDrawings

/-!
Part 3 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.DiscDrawing`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.DiscDrawingPart2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Function Topology Metric Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM06 PaperLib.GraphMinor.GM11
universe u v w
variable {α : Type u} {β : Type v}
noncomputable section

theorem radialShrinkHomotopy_mem_closedBall {F₀ : Set ℂ} (hF₀ : F₀ ⊆ Metric.sphere (0 : ℂ) 1)
    (u : ℝ) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    radialShrinkHomotopy F₀ u z ∈ Metric.closedBall (0 : ℂ) 1 := by
  let c : ℝ := max 0 (min u 1)
  have hc0 : 0 ≤ c := le_max_left 0 _
  have hc1 : c ≤ 1 := max_le zero_le_one (min_le_right u 1)
  have hτ_nonneg : 0 ≤ radialShrinkFactor F₀ z := radialShrinkFactor_nonneg F₀ z
  have hτ_le : radialShrinkFactor F₀ z ≤ 1 / 2 := radialShrinkFactor_le_half hF₀ hz
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hprod0 : 0 ≤ c * radialShrinkFactor F₀ z := mul_nonneg hc0 hτ_nonneg
  have hprod_le : c * radialShrinkFactor F₀ z ≤ 1 / 2 := by nlinarith
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖((1 - c * radialShrinkFactor F₀ z : ℝ) : ℂ) * z‖ ≤ 1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  nlinarith

theorem injOn_radialShrinkHomotopy {F₀ : Set ℂ} (hF₀ : F₀ ⊆ Metric.sphere (0 : ℂ) 1) (u : ℝ) :
    InjOn (radialShrinkHomotopy F₀ u) (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz w hw heq
  let c : ℝ := max 0 (min u 1)
  have hc0 : 0 ≤ c := le_max_left 0 _
  have hc1 : c ≤ 1 := max_le zero_le_one (min_le_right u 1)
  have hτz : c * radialShrinkFactor F₀ z ≤ 1 / 2 := by
    nlinarith [radialShrinkFactor_le_half hF₀ hz, radialShrinkFactor_nonneg F₀ z]
  have hτz0 : 0 ≤ c * radialShrinkFactor F₀ z := mul_nonneg hc0 (radialShrinkFactor_nonneg F₀ z)
  have hlip : |c * radialShrinkFactor F₀ z - c * radialShrinkFactor F₀ w| ≤
      (1 / 8 : ℝ) * ‖z - w‖ := by
    have h1 : |radialShrinkFactor F₀ z - radialShrinkFactor F₀ w| ≤ (1 / 8 : ℝ) * ‖z - w‖ := by
      simpa [dist_eq_norm] using abs_radialShrinkFactor_sub_le F₀ z w
    rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
    nlinarith [abs_nonneg (radialShrinkFactor F₀ z - radialShrinkFactor F₀ w)]
  have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hid : z - w = ((c * radialShrinkFactor F₀ z : ℝ) : ℂ) * (z - w) +
      ((c * radialShrinkFactor F₀ z - c * radialShrinkFactor F₀ w : ℝ) : ℂ) * w := by
    have heq' : ((1 - c * radialShrinkFactor F₀ z : ℝ) : ℂ) * z =
        ((1 - c * radialShrinkFactor F₀ w : ℝ) : ℂ) * w := heq
    push_cast at heq' ⊢
    linear_combination heq'
  have hnorm1 : ‖((c * radialShrinkFactor F₀ z : ℝ) : ℂ) * (z - w)‖ =
      |c * radialShrinkFactor F₀ z| * ‖z - w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnorm2 : ‖((c * radialShrinkFactor F₀ z - c * radialShrinkFactor F₀ w : ℝ) : ℂ) * w‖ =
      |c * radialShrinkFactor F₀ z - c * radialShrinkFactor F₀ w| * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnorm : ‖z - w‖ ≤ (5 / 8 : ℝ) * ‖z - w‖ := by
    calc ‖z - w‖
      _ = ‖((c * radialShrinkFactor F₀ z : ℝ) : ℂ) * (z - w) +
            ((c * radialShrinkFactor F₀ z - c * radialShrinkFactor F₀ w : ℝ) : ℂ) * w‖ := by
          rw [← hid]
      _ ≤ ‖((c * radialShrinkFactor F₀ z : ℝ) : ℂ) * (z - w)‖ +
            ‖((c * radialShrinkFactor F₀ z - c * radialShrinkFactor F₀ w : ℝ) : ℂ) * w‖ :=
          norm_add_le _ _
      _ = |c * radialShrinkFactor F₀ z| * ‖z - w‖ +
            |c * radialShrinkFactor F₀ z - c * radialShrinkFactor F₀ w| * ‖w‖ := by
          rw [hnorm1, hnorm2]
      _ ≤ (1 / 2 : ℝ) * ‖z - w‖ + ((1 / 8 : ℝ) * ‖z - w‖) * 1 := by
          rw [abs_of_nonneg hτz0]
          gcongr
      _ = (5 / 8 : ℝ) * ‖z - w‖ := by ring
  have hzero : ‖z - w‖ = 0 := by
    have hnonneg : 0 ≤ ‖z - w‖ := norm_nonneg _
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Given a closed disc `D` in a `T2Space` `S` and a closed subset `F ⊆ discBd D`, there is a
continuous injective self-map `Ψ : S → S` on `D` with a continuous left inverse `Ψ'` on `Ψ '' D`
that fixes `F` pointwise and sends `D \ F` into `D \ discBd D`, together with a homotopy `Ψ_hom`
through injective maps on `D` from `id` to `Ψ`. -/
theorem exists_disc_shrink_map_with_homotopy {S : Type w} [TopologicalSpace S] [T2Space S]
    [Nonempty S]
    {D F : Set S} (hD : IsClosedDisc D) (hF_closed : IsClosed F) (hF_sub : F ⊆ discBd D) :
    ∃ (Ψ Ψ' : S → S) (Ψ_hom : ℝ → S → S),
      ContinuousOn Ψ D ∧
      ContinuousOn Ψ' (Ψ '' D) ∧
      LeftInvOn Ψ' Ψ D ∧
      InjOn Ψ D ∧
      Ψ '' D ⊆ D ∧
      (∀ x ∈ F, Ψ x = x) ∧
      (∀ x ∈ D \ F, Ψ x ∈ D \ discBd D) ∧
      ContinuousOn (fun p : ℝ × S => Ψ_hom p.1 p.2) (univ ×ˢ D) ∧
      (∀ x ∈ D, Ψ_hom 0 x = x) ∧
      (∀ x ∈ D, Ψ_hom 1 x = Ψ x) ∧
      (∀ u : ℝ, InjOn (Ψ_hom u) D) := by
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  have hFD : F ⊆ D := hF_sub.trans (Surface.discBd_subset D)
  let F₀ : Set ℂ := h '' F
  have hF₀_sphere : F₀ ⊆ Metric.sphere (0 : ℂ) 1 := by
    rw [← c.bd]
    exact image_mono hF_sub
  have hF_compact : IsCompact F := hD.isCompact.of_isClosed_subset hF_closed hFD
  have hF₀_closed : IsClosed F₀ :=
    (hF_compact.image_of_continuousOn (c.hc.mono hFD)).isClosed
  let Ψ : S → S := fun x => g (radialShrinkMap F₀ (h x))
  let Ψ_hom : ℝ → S → S := fun u x => g (radialShrinkHomotopy F₀ u (h x))
  have hΦ_maps : MapsTo (radialShrinkMap F₀) (Metric.closedBall (0 : ℂ) 1)
      (Metric.closedBall (0 : ℂ) 1) :=
    fun z hz => radialShrinkMap_mem_closedBall hF₀_sphere hz
  have hΨ_cont : ContinuousOn Ψ D := by
    refine c.gc.comp ((continuous_radialShrinkMap F₀).continuousOn.comp c.hc c.hm) ?_
    exact hΦ_maps.comp c.hm
  have hΨ_inj : InjOn Ψ D := by
    intro x hx y hy heq
    have h₁ : radialShrinkMap F₀ (h x) = radialShrinkMap F₀ (h y) :=
      c.injOn (hΦ_maps (c.hm hx)) (hΦ_maps (c.hm hy)) heq
    have h₂ : h x = h y := injOn_radialShrinkMap hF₀_sphere (c.hm hx) (c.hm hy) h₁
    exact c.gh.injOn hx hy h₂
  obtain ⟨Ψ', hΨ'_cont, hΨ'_left⟩ := exists_inv_of_compactOn hD.isCompact hΨ_cont hΨ_inj
  refine ⟨Ψ, Ψ', Ψ_hom, hΨ_cont, hΨ'_cont, hΨ'_left, hΨ_inj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← c.g_closedBall]
    exact mem_image_of_mem g (hΦ_maps (c.hm hx))
  · intro x hx
    have hx₀ : h x ∈ F₀ := mem_image_of_mem h hx
    change g (radialShrinkMap F₀ (h x)) = x
    rw [radialShrinkMap_eq_self hx₀, c.gh (hFD hx)]
  · rintro x ⟨hxD, hxF⟩
    have hxhF₀ : h x ∉ F₀ := by
      rintro ⟨y, hyF, hyx⟩
      exact hxF (c.gh.injOn hxD (hFD hyF) hyx.symm ▸ hyF)
    have hball : radialShrinkMap F₀ (h x) ∈ Metric.ball (0 : ℂ) 1 :=
      radialShrinkMap_mem_ball hF₀_sphere hF₀_closed (c.hm hxD) hxhF₀
    have hmem : g (radialShrinkMap F₀ (h x)) ∈ g '' Metric.ball (0 : ℂ) 1 :=
      mem_image_of_mem g hball
    obtain ⟨u1, u2⟩ := c.union_ball
    exact ⟨u1 ▸ Or.inl hmem, disjoint_left.mp u2 hmem⟩
  · have h1 : ContinuousOn (fun p : ℝ × S => radialShrinkHomotopy F₀ p.1 (h p.2)) (univ ×ˢ D) :=
      (continuous_radialShrinkHomotopy F₀).comp_continuousOn
        (continuousOn_fst.prodMk (c.hc.comp continuousOn_snd (fun p (hp : p ∈ univ ×ˢ D) => hp.2)))
    refine c.gc.comp h1 ?_
    intro p hp
    exact radialShrinkHomotopy_mem_closedBall hF₀_sphere p.1 (c.hm hp.2)
  · intro x hx
    change g (radialShrinkHomotopy F₀ 0 (h x)) = x
    rw [radialShrinkHomotopy_zero, c.gh hx]
  · intro x _
    change g (radialShrinkHomotopy F₀ 1 (h x)) = g (radialShrinkMap F₀ (h x))
    rw [radialShrinkHomotopy_one]
  · intro u x hx y hy heq
    have h₁ : radialShrinkHomotopy F₀ u (h x) = radialShrinkHomotopy F₀ u (h y) :=
      c.injOn (radialShrinkHomotopy_mem_closedBall hF₀_sphere u (c.hm hx))
        (radialShrinkHomotopy_mem_closedBall hF₀_sphere u (c.hm hy)) heq
    have h₂ : h x = h y := injOn_radialShrinkHomotopy hF₀_sphere u (c.hm hx) (c.hm hy) h₁
    exact c.gh.injOn hx hy h₂

/-- Given a closed disc `D` in a `T2Space` `S` and a closed subset `F ⊆ discBd D`, there is a
continuous injective self-map `Ψ : S → S` on `D` with a continuous left inverse `Ψ'` on `Ψ '' D`
that fixes `F` pointwise and sends `D \ F` into `D \ discBd D`. -/
theorem exists_disc_shrink_map {S : Type w} [TopologicalSpace S] [T2Space S] [Nonempty S]
    {D F : Set S} (hD : IsClosedDisc D) (hF_closed : IsClosed F) (hF_sub : F ⊆ discBd D) :
    ∃ Ψ Ψ' : S → S,
      ContinuousOn Ψ D ∧
      ContinuousOn Ψ' (Ψ '' D) ∧
      LeftInvOn Ψ' Ψ D ∧
      InjOn Ψ D ∧
      Ψ '' D ⊆ D ∧
      (∀ x ∈ F, Ψ x = x) ∧
      (∀ x ∈ D \ F, Ψ x ∈ D \ discBd D) := by
  obtain ⟨Ψ, Ψ', _, h1, h2, h3, h4, h5, h6, h7, _, _, _, _⟩ :=
    exists_disc_shrink_map_with_homotopy hD hF_closed hF_sub
  exact ⟨Ψ, Ψ', h1, h2, h3, h4, h5, h6, h7⟩

theorem isClockwiseDiscHomeo_of_homotopy {D D₀ : Set EuclideanPlane}
    (hD₀ : IsClosedDisc D₀) (hD₀_sub : D₀ ⊆ D)
    {Ψ : EuclideanPlane → EuclideanPlane}
    (hint_eq : interior (Ψ '' D₀) = Ψ '' interior D₀)
    {C₀ C₀' : Set EuclideanPlane} (hC₀ : C₀ = subBd D₀)
    (φ₀ : Circle ≃ₜ C₀) (φ₀' : Circle ≃ₜ C₀')
    (hφ₀' : ∀ w : Circle, (φ₀' w).val = Ψ (φ₀ w).val)
    {Ψ_hom : ℝ → EuclideanPlane → EuclideanPlane}
    (hΨ_hom_cont : ContinuousOn (fun p : ℝ × EuclideanPlane => Ψ_hom p.1 p.2) (univ ×ˢ D))
    (hΨ_hom_zero : ∀ x ∈ D, Ψ_hom 0 x = x)
    (hΨ_hom_one : ∀ x ∈ D, Ψ_hom 1 x = Ψ x)
    (hΨ_hom_inj : ∀ u : ℝ, InjOn (Ψ_hom u) D)
    (hφ₀_cw : IsClockwiseDiscHomeo D₀ φ₀) :
    IsClockwiseDiscHomeo (Ψ '' D₀) φ₀' := by
  intro y hy
  rw [hint_eq] at hy
  obtain ⟨x₀, hx₀, rfl⟩ := hy
  have hx₀_D : x₀ ∈ D := hD₀_sub (interior_subset hx₀)
  have hφ₀_D : ∀ w : Circle, (φ₀ w).val ∈ D := fun w => by
    have hw : (φ₀ w).val ∈ discBd D₀ := by
      rw [← subBd_eq_discBd_plane hD₀, ← hC₀]
      exact (φ₀ w).property
    exact hD₀_sub (Surface.discBd_subset D₀ hw)
  have hφ₀_ne : ∀ w : Circle, (φ₀ w).val ≠ x₀ := fun w heq => by
    have hw : (φ₀ w).val ∈ frontier D₀ := by
      rw [← GM11.subBd_eq_frontier, ← hC₀]
      exact (φ₀ w).property
    rw [heq] at hw
    exact hw.2 hx₀
  let H : ℝ → ℝ → ℂ := fun u t =>
    complexPlane.symm (Ψ_hom u (φ₀ (Circle.exp t)).val) - complexPlane.symm (Ψ_hom u x₀)
  have hH : Continuous fun q : ℝ × ℝ => H q.1 q.2 := by
    have hc1 : Continuous fun q : ℝ × ℝ => Ψ_hom q.1 (φ₀ (Circle.exp q.2)).val :=
      hΨ_hom_cont.comp_continuous
        (continuous_fst.prodMk
          (continuous_subtypeVal.comp (φ₀.continuous.comp
              (Circle.exp.continuous.comp continuous_snd))))
        (fun q => ⟨trivial, hφ₀_D _⟩)
    have hc2 : Continuous fun q : ℝ × ℝ => Ψ_hom q.1 x₀ :=
      hΨ_hom_cont.comp_continuous (continuous_fst.prodMk continuous_const)
        (fun _ => ⟨trivial, hx₀_D⟩)
    exact (complexPlane.symm.continuous.comp hc1).sub (complexPlane.symm.continuous.comp hc2)
  have hne : ∀ u t, H u t ≠ 0 := fun u t h => by
    have h1 := complexPlane.symm.injective (sub_eq_zero.mp h)
    have h2 := hΨ_hom_inj u (hφ₀_D _) hx₀_D h1
    exact hφ₀_ne (Circle.exp t) h2
  have hper : ∀ u, Function.Periodic (H u) (2 * Real.pi) := fun u t => by
    simp only [H, circle_exp_add_two_pi]
  have hv : ∀ t, ∃ t' ∈ Icc 0 (2 * Real.pi), ∀ u, H u t = H u t' := fun t => by
    obtain ⟨t', ht', n, rfl⟩ := Surface.exists_mem_period t
    exact ⟨_, ht', fun u => ((hper u).sub_zsmul_eq n).symm⟩
  have hhom := GM19.turn_eq_of_homotopy hH hne isCompact_Icc hv (s := 0) (t := 2 * Real.pi)
    (fun u => by
      have := hper u 0
      rw [zero_add] at this
      exact this.symm) 0 1
  have hH0 : H 0 = fun t => complexPlane.symm (φ₀ (Circle.exp t)).val - complexPlane.symm x₀ := by
    funext t
    simp only [H, hΨ_hom_zero _ (hφ₀_D _), hΨ_hom_zero x₀ hx₀_D]
  have hH1 : H 1 = fun t => complexPlane.symm (φ₀' (Circle.exp t)).val - complexPlane.symm (Ψ x₀) :=
      by
    funext t
    simp only [H, hΨ_hom_one _ (hφ₀_D _), hΨ_hom_one x₀ hx₀_D, hφ₀']
  have hpos : 0 < Surface.wind (fun w => complexPlane.symm (φ₀ w).val) (complexPlane.symm x₀) :=
    hφ₀_cw x₀ hx₀
  change 0 < GM19.turn (fun t => complexPlane.symm (φ₀' (Circle.exp t)).val - complexPlane.symm
      (Ψ x₀))
    0 (2 * Real.pi)
  rw [← hH1, ← hhom, hH0]
  exact hpos

/-- Transporting `AgreesWithOArcHomeo` along a map `Ψ` with a continuous left inverse on `C`
that fixes `α_pt v` for every `v ∈ Ω.bar`. -/
theorem agreesWithOArcHomeo_of_image {S : Type w} [TopologicalSpace S]
    {α_pt : α → S} {Ω : CyclicPerm α} {C C' : Set S} (φ : Circle ≃ₜ C)
    {Ψ Ψ' : S → S} (hΨ_cont : ContinuousOn Ψ C) (hΨ'_cont : ContinuousOn Ψ' (Ψ '' C))
    (hΨ_left : LeftInvOn Ψ' Ψ C) (hC' : C' = Ψ '' C)
    (hfix : ∀ v ∈ Ω.bar, Ψ (α_pt v) = α_pt v)
    (hagrees : AgreesWithOArcHomeo α_pt Ω C φ) :
    ∃ φ' : Circle ≃ₜ C', AgreesWithOArcHomeo α_pt Ω C' φ' := by
  obtain ⟨e, he⟩ := exists_homeomorph_image hΨ_cont hΨ'_cont hΨ_left
  let φ' : Circle ≃ₜ C' := (φ.trans e).trans (Homeomorph.setCongr hC'.symm)
  have hφ'_val : ∀ z : Circle, (φ' z).val = Ψ (φ z).val := fun z => he (φ z)
  refine ⟨φ', ?_, ?_⟩
  · intro v hv
    rw [hC', ← hfix v hv]
    exact mem_image_of_mem Ψ (hagrees.1 v hv)
  · intro v₁ v₂ v₃ hcw
    have hv₁ : v₁ ∈ Ω.bar := hcw.2.1 v₁ (by simp)
    have hv₂ : v₂ ∈ Ω.bar := hcw.2.1 v₂ (by simp)
    have hv₃ : v₃ ∈ Ω.bar := hcw.2.1 v₃ (by simp)
    obtain ⟨t₁, t₂, t₃, hlt₁₂, hlt₂₃, hlt₃₁, he₁, he₂, he₃⟩ := hagrees.2 v₁ v₂ v₃ hcw
    refine ⟨t₁, t₂, t₃, hlt₁₂, hlt₂₃, hlt₃₁, ?_, ?_, ?_⟩
    · rw [hφ'_val, he₁, hfix v₁ hv₁]
    · rw [hφ'_val, he₂, hfix v₂ hv₂]
    · rw [hφ'_val, he₃, hfix v₃ hv₃]

/-- Transporting `DrawingAgreesWithOArcHomeo` along a map `Ψ` with a continuous left inverse on
`C`. -/
theorem drawingAgreesWithOArcHomeo_of_image {S : Type w} [TopologicalSpace S]
    {G : Graph α β} (Γ Γ' : GraphDrawing G S) {Ω : CyclicPerm α} {C C' : Set S} (φ : Circle ≃ₜ C)
    {Ψ Ψ' : S → S} (hΨ_cont : ContinuousOn Ψ C) (hΨ'_cont : ContinuousOn Ψ' (Ψ '' C))
    (hΨ_left : LeftInvOn Ψ' Ψ C) (hC' : C' = Ψ '' C)
    (hvert : ∀ v ∈ Ω.bar, graphDrawingVertexSet Γ' v = Ψ '' graphDrawingVertexSet Γ v)
    (hagrees : DrawingAgreesWithOArcHomeo Γ Ω C φ) :
    ∃ φ' : Circle ≃ₜ C',
      (∀ z : Circle, (φ' z).val = Ψ (φ z).val) ∧ DrawingAgreesWithOArcHomeo Γ' Ω C' φ' := by
  obtain ⟨e, he⟩ := exists_homeomorph_image hΨ_cont hΨ'_cont hΨ_left
  let φ' : Circle ≃ₜ C' := (φ.trans e).trans (Homeomorph.setCongr hC'.symm)
  have hφ'_val : ∀ z : Circle, (φ' z).val = Ψ (φ z).val := fun z => he (φ z)
  refine ⟨φ', hφ'_val, ?_, ?_⟩
  · intro v hv
    rw [hvert v hv, hC']
    exact image_mono (hagrees.1 v hv)
  · intro v₁ v₂ v₃ hcw
    have hv₁ : v₁ ∈ Ω.bar := hcw.2.1 v₁ (by simp)
    have hv₂ : v₂ ∈ Ω.bar := hcw.2.1 v₂ (by simp)
    have hv₃ : v₃ ∈ Ω.bar := hcw.2.1 v₃ (by simp)
    obtain ⟨t₁, t₂, t₃, hlt₁₂, hlt₂₃, hlt₃₁, he₁, he₂, he₃⟩ := hagrees.2 v₁ v₂ v₃ hcw
    refine ⟨t₁, t₂, t₃, hlt₁₂, hlt₂₃, hlt₃₁, ?_, ?_, ?_⟩
    · rw [hφ'_val, hvert v₁ hv₁]
      exact mem_image_of_mem Ψ he₁
    · rw [hφ'_val, hvert v₂ hv₂]
      exact mem_image_of_mem Ψ he₂
    · rw [hφ'_val, hvert v₃ hv₃]
      exact mem_image_of_mem Ψ he₃

/-- Given a rural presentation `(Γ, Δ, Δ₀)` of `(G, Ω, Ω₀)` and any cyclic permutation `Ω'`
with `Ω'.bar ⊆ Ω.bar` whose clockwise triples are clockwise in `Ω`, radial shrinking produces a
clean rural presentation `(Γ', Δ, Δ₀')` of `(G, Ω', Ω₀)` where `Γ'.drawing.U` and `Δ₀'` meet
`subBd Δ` only inside `⋃ v ∈ Ω'.bar, graphDrawingVertexSet Γ' v`, via a continuous injective map
`Ψ : EuclideanPlane → EuclideanPlane` on `Δ` with continuous left inverse `Ψ'` on `Ψ '' Δ`. -/
theorem exists_clean_presentation_of_restrict_outer
    {G : Graph α β} {Ω Ω' Ω₀ : CyclicPerm α}
    (hbar'G : Ω'.bar ⊆ V(G)) (hbar : Ω'.bar ⊆ Ω.bar)
    (hcw : ∀ v₁ v₂ v₃ : α, Ω'.IsClockwise3 v₁ v₂ v₃ → Ω.IsClockwise3 v₁ v₂ v₃)
    (Γ : GraphDrawing G EuclideanPlane) (Δ Δ₀ : Set EuclideanPlane)
    (hΔ : IsClosedDisc Δ) (hΔ₀_sub : Δ₀ ⊆ Δ) (hU_sub : Γ.drawing.U ⊆ Δ \ interior Δ₀)
    (hbd : ∀ v ∈ V(G), (graphDrawingVertexSet Γ v ⊆ subBd Δ ↔ v ∈ Ω.bar))
    (hbd₀ : ∀ v ∈ V(G), (graphDrawingVertexSet Γ v ⊆ subBd Δ₀ ↔ v ∈ Ω₀.bar))
    (φ : Circle ≃ₜ subBd Δ) (hagrees : DrawingAgreesWithOArcHomeo Γ Ω (subBd Δ) φ)
    (hinner : (Δ₀ = ∅ ∧ Ω₀.bar = ∅) ∨
      (IsClosedDisc Δ₀ ∧
        ∃ φ₀ : Circle ≃ₜ subBd Δ₀,
          IsClockwiseDiscHomeo Δ₀ φ₀ ∧ DrawingAgreesWithOArcHomeo Γ Ω₀ (subBd Δ₀) φ₀)) :
    ∃ (Ψ Ψ' : EuclideanPlane → EuclideanPlane)
      (Γ' : GraphDrawing G EuclideanPlane) (Δ₀' : Set EuclideanPlane),
      ContinuousOn Ψ Δ ∧
      ContinuousOn Ψ' (Ψ '' Δ) ∧
      LeftInvOn Ψ' Ψ Δ ∧
      InjOn Ψ Δ ∧
      Ψ '' Δ ⊆ Δ ∧
      Δ₀' = Ψ '' Δ₀ ∧
      Δ₀' ⊆ Δ ∧
      Γ'.drawing.U = Ψ '' Γ.drawing.U ∧
      Γ'.drawing.U ⊆ Δ \ interior Δ₀' ∧
      (∀ v, graphDrawingVertexSet Γ' v = Ψ '' graphDrawingVertexSet Γ v) ∧
      (∀ v ∈ Ω'.bar, graphDrawingVertexSet Γ' v = graphDrawingVertexSet Γ v) ∧
      (∀ H, graphDrawingSubgraphU Γ' H = Ψ '' graphDrawingSubgraphU Γ H) ∧
      Γ'.drawing.U ∩ subBd Δ = (⋃ v ∈ Ω'.bar, graphDrawingVertexSet Γ' v) ∧
      Δ₀' ∩ subBd Δ ⊆ (⋃ v ∈ Ω'.bar, graphDrawingVertexSet Γ' v) ∧
      (∀ v ∈ V(G), (graphDrawingVertexSet Γ' v ⊆ subBd Δ ↔ v ∈ Ω'.bar)) ∧
      (∀ v ∈ V(G), (graphDrawingVertexSet Γ' v ⊆ subBd Δ₀' ↔ v ∈ Ω₀.bar)) ∧
      DrawingAgreesWithOArcHomeo Γ' Ω' (subBd Δ) φ ∧
      ((Δ₀' = ∅ ∧ Ω₀.bar = ∅) ∨
        (IsClosedDisc Δ₀' ∧
          ∃ φ₀' : Circle ≃ₜ subBd Δ₀',
            IsClockwiseDiscHomeo Δ₀' φ₀' ∧ DrawingAgreesWithOArcHomeo Γ' Ω₀ (subBd Δ₀') φ₀')) := by
  let F : Set EuclideanPlane := ⋃ v ∈ Ω'.bar, graphDrawingVertexSet Γ v
  have hF_closed : IsClosed F := by
    refine Ω'.finite_bar.isClosed_biUnion fun v hv => ?_
    rw [graphDrawingVertexSet_eq_singleton' Γ (hbar'G hv)]
    exact isClosed_singleton
  have hsubBd_Δ : subBd Δ = discBd Δ := subBd_eq_discBd_plane hΔ
  have hF_sub : F ⊆ discBd Δ := by
    rw [← hsubBd_Δ]
    rintro x hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
    exact (hbd v (hbar'G hv)).mpr (hbar hv) hxv
  obtain ⟨Ψ, Ψ', Ψ_hom, hΨ_cont, hΨ'_cont, hΨ_left, hΨ_inj, hΨ_sub, hΨ_fix, hΨ_int,
    hΨ_hom_cont, hΨ_hom_zero, hΨ_hom_one, hΨ_hom_inj⟩ :=
    exists_disc_shrink_map_with_homotopy hΔ hF_closed hF_sub
  have hU_Δ : Γ.drawing.U ⊆ Δ := hU_sub.trans sdiff_subset
  have hUc : IsCompact Γ.drawing.U :=
    hΔ.isCompact.of_isClosed_subset Γ.drawing.isClosed_U hU_Δ
  obtain ⟨Γ', hU'_eq, hV'_eq, hveq', hvert', hedge', hsubU'⟩ :=
    GraphDrawing.transportOn Γ hUc (hΨ_cont.mono hU_Δ) (hΨ_inj.mono hU_Δ)
  have hvert_fix : ∀ v ∈ Ω'.bar, graphDrawingVertexSet Γ' v = graphDrawingVertexSet Γ v := by
    intro v hv
    rw [hvert' v]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyF : y ∈ F := mem_iUnion₂.mpr ⟨v, hv, hy⟩
      rw [hΨ_fix y hyF]
      exact hy
    · intro hx
      have hxF : x ∈ F := mem_iUnion₂.mpr ⟨v, hv, hx⟩
      exact ⟨x, hx, hΨ_fix x hxF⟩
  have hF_eq : (⋃ v ∈ Ω'.bar, graphDrawingVertexSet Γ' v) = F := by
    ext x
    simp only [mem_iUnion, exists_prop, F]
    exact ⟨fun ⟨v, hv, hx⟩ => ⟨v, hv, hvert_fix v hv ▸ hx⟩,
      fun ⟨v, hv, hx⟩ => ⟨v, hv, (hvert_fix v hv).symm ▸ hx⟩⟩
  let Δ₀' : Set EuclideanPlane := Ψ '' Δ₀
  have hΔ₀'_sub : Δ₀' ⊆ Δ := (image_mono hΔ₀_sub).trans hΨ_sub
  have hΔ₀_bd_int :
      interior Δ₀' = Ψ '' interior Δ₀ ∧ subBd Δ₀' = Ψ '' subBd Δ₀ ∧
      ((Δ₀' = ∅ ∧ Ω₀.bar = ∅) ∨
        (IsClosedDisc Δ₀' ∧
          ∃ φ₀' : Circle ≃ₜ subBd Δ₀',
            IsClockwiseDiscHomeo Δ₀' φ₀' ∧ DrawingAgreesWithOArcHomeo Γ' Ω₀ (subBd Δ₀') φ₀')) := by
    rcases hinner with ⟨rfl, hΩ₀_emp⟩ | ⟨hΔ₀_disc, φ₀, hφ₀_cw, hagrees₀⟩
    · refine ⟨by simp [Δ₀'], by simp [Δ₀', subBd], Or.inl ⟨by simp [Δ₀'], hΩ₀_emp⟩⟩
    · have hΔ₀_cont : ContinuousOn Ψ Δ₀ := hΨ_cont.mono hΔ₀_sub
      have hΔ₀'_cont : ContinuousOn Ψ' (Ψ '' Δ₀) := hΨ'_cont.mono (image_mono hΔ₀_sub)
      have hΔ₀_left : LeftInvOn Ψ' Ψ Δ₀ := hΨ_left.mono hΔ₀_sub
      obtain ⟨hΔ₀'_disc, hΔ₀'_bd⟩ := hΔ₀_disc.image hΔ₀_cont hΔ₀'_cont hΔ₀_left
      have hbd₀_eq : subBd Δ₀' = Ψ '' subBd Δ₀ := by
        rw [subBd_eq_discBd_plane hΔ₀'_disc, subBd_eq_discBd_plane hΔ₀_disc, hΔ₀'_bd]
      have hint₀_eq : interior Δ₀' = Ψ '' interior Δ₀ := by
        rw [interior_eq_discInt_plane hΔ₀'_disc, interior_eq_discInt_plane hΔ₀_disc]
        change Δ₀' \ discBd Δ₀' = Ψ '' (Δ₀ \ discBd Δ₀)
        rw [hΔ₀'_bd]
        exact (InjOn.image_sdiff_subset (hΨ_inj.mono hΔ₀_sub) (Surface.discBd_subset Δ₀)).symm
      have hbd₀_sub : subBd Δ₀ ⊆ Δ :=
        (subBd_eq_discBd_plane hΔ₀_disc ▸ Surface.discBd_subset Δ₀).trans hΔ₀_sub
      obtain ⟨φ₀', hφ₀'_val, hagrees₀'⟩ :=
        drawingAgreesWithOArcHomeo_of_image Γ Γ' φ₀ (hΨ_cont.mono hbd₀_sub)
          (hΨ'_cont.mono (image_mono hbd₀_sub)) (hΨ_left.mono hbd₀_sub) hbd₀_eq
          (fun v _ => hvert' v) hagrees₀
      have hφ₀'_cw : IsClockwiseDiscHomeo Δ₀' φ₀' :=
        isClockwiseDiscHomeo_of_homotopy hΔ₀_disc hΔ₀_sub hint₀_eq rfl φ₀ φ₀' hφ₀'_val
          hΨ_hom_cont hΨ_hom_zero hΨ_hom_one hΨ_hom_inj hφ₀_cw
      exact ⟨hint₀_eq, hbd₀_eq, Or.inr ⟨hΔ₀'_disc, φ₀', hφ₀'_cw, hagrees₀'⟩⟩
  obtain ⟨hint₀_eq, hbd₀_eq, hinner'⟩ := hΔ₀_bd_int
  have hU'_sub : Γ'.drawing.U ⊆ Δ \ interior Δ₀' := by
    rw [hU'_eq, hint₀_eq]
    rintro _ ⟨x, hxU, rfl⟩
    have hx := hU_sub hxU
    refine ⟨hΨ_sub (mem_image_of_mem Ψ hx.1), ?_⟩
    rintro ⟨y, hy_int, hyx⟩
    have hyΔ : y ∈ Δ := hΔ₀_sub (interior_subset hy_int)
    have hy_eq : y = x := hΨ_inj hyΔ hx.1 hyx
    exact hx.2 (hy_eq ▸ hy_int)
  have hΨ_mem_subBd_iff : ∀ x ∈ Δ, Ψ x ∈ subBd Δ ↔ x ∈ F := by
    intro x hxΔ
    constructor
    · intro hΨx
      by_contra hxF
      have h := hΨ_int x ⟨hxΔ, hxF⟩
      rw [← hsubBd_Δ] at h
      exact h.2 hΨx
    · intro hxF
      rw [hΨ_fix x hxF, hsubBd_Δ]
      exact hF_sub hxF
  have hU'_inter_bd : Γ'.drawing.U ∩ subBd Δ = ⋃ v ∈ Ω'.bar, graphDrawingVertexSet Γ' v := by
    rw [hF_eq, hU'_eq]
    apply subset_antisymm
    · rintro _ ⟨⟨x, hxU, rfl⟩, hΨx⟩
      have hxF : x ∈ F := (hΨ_mem_subBd_iff x (hU_Δ hxU)).mp hΨx
      rw [hΨ_fix x hxF]
      exact hxF
    · intro x hxF
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxF
      have hxU : x ∈ Γ.drawing.U :=
        graphDrawingSubgraphU_subset_drawing_U Γ G (Or.inl (mem_iUnion₂.mpr ⟨v, hbar'G hv, hxv⟩))
      refine ⟨?_, hsubBd_Δ ▸ hF_sub hxF⟩
      rw [← hΨ_fix x hxF]
      exact mem_image_of_mem Ψ hxU
  have hΔ₀'_inter_bd : Δ₀' ∩ subBd Δ ⊆ ⋃ v ∈ Ω'.bar, graphDrawingVertexSet Γ' v := by
    rw [hF_eq]
    rintro _ ⟨⟨x, hxΔ₀, rfl⟩, hΨx⟩
    have hxF : x ∈ F := (hΨ_mem_subBd_iff x (hΔ₀_sub hxΔ₀)).mp hΨx
    rw [hΨ_fix x hxF]
    exact hxF
  have hbd' : ∀ v ∈ V(G), (graphDrawingVertexSet Γ' v ⊆ subBd Δ ↔ v ∈ Ω'.bar) := by
    intro v hv
    constructor
    · intro hsub
      let x := (Γ.iso.vertexEquiv ⟨v, hv⟩).val
      have hxv : x ∈ graphDrawingVertexSet Γ v := ⟨hv, rfl⟩
      have hxΔ : x ∈ Δ := hU_Δ (Γ.drawing.V_subset_U (Γ.iso.vertexEquiv ⟨v, hv⟩).property)
      have hΨx : Ψ x ∈ subBd Δ := hsub (hvert' v ▸ mem_image_of_mem Ψ hxv)
      have hxF : x ∈ F := (hΨ_mem_subBd_iff x hxΔ).mp hΨx
      obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hxF
      rcases hxu with ⟨huG, hux⟩
      have heq : Γ.iso.vertexEquiv ⟨u, huG⟩ = Γ.iso.vertexEquiv ⟨v, hv⟩ := Subtype.ext hux
      have huv : u = v := Subtype.mk.inj (Γ.iso.vertexEquiv.injective heq)
      exact huv ▸ hu
    · intro hv'
      rw [hvert_fix v hv', hsubBd_Δ]
      exact (subset_biUnion_of_mem (u := fun u => graphDrawingVertexSet Γ u) hv').trans hF_sub
  have hbd₀' : ∀ v ∈ V(G), (graphDrawingVertexSet Γ' v ⊆ subBd Δ₀' ↔ v ∈ Ω₀.bar) := by
    intro v hv
    rw [← hbd₀ v hv, hvert' v, hbd₀_eq]
    constructor
    · intro hsub x hxv
      have hxΔ : x ∈ Δ := hU_Δ (Γ.drawing.V_subset_U (by
        rcases hxv with ⟨_, rfl⟩; exact (Γ.iso.vertexEquiv ⟨v, hv⟩).property))
      obtain ⟨y, hy_bd₀, hyx⟩ := hsub (mem_image_of_mem Ψ hxv)
      have hyΔ : y ∈ Δ := by
        rcases hinner with ⟨rfl, _⟩ | ⟨hΔ₀_disc, _⟩
        · simp [subBd] at hy_bd₀
        · exact hΔ₀_sub (Surface.discBd_subset Δ₀ (subBd_eq_discBd_plane hΔ₀_disc ▸ hy_bd₀))
      exact hΨ_inj hyΔ hxΔ hyx ▸ hy_bd₀
    · exact image_mono
  have hagrees' : DrawingAgreesWithOArcHomeo Γ' Ω' (subBd Δ) φ := by
    refine ⟨fun v hv => ?_, fun v₁ v₂ v₃ h => ?_⟩
    · rw [hvert_fix v hv]
      exact hagrees.1 v (hbar hv)
    · have hv₁ : v₁ ∈ Ω'.bar := h.2.1 v₁ (by simp)
      have hv₂ : v₂ ∈ Ω'.bar := h.2.1 v₂ (by simp)
      have hv₃ : v₃ ∈ Ω'.bar := h.2.1 v₃ (by simp)
      rw [hvert_fix v₁ hv₁, hvert_fix v₂ hv₂, hvert_fix v₃ hv₃]
      exact hagrees.2 v₁ v₂ v₃ (hcw v₁ v₂ v₃ h)
  exact ⟨Ψ, Ψ', Γ', Δ₀', hΨ_cont, hΨ'_cont, hΨ_left, hΨ_inj, hΨ_sub, rfl, hΔ₀'_sub,
    hU'_eq, hU'_sub, hvert', hvert_fix, hsubU', hU'_inter_bd, hΔ₀'_inter_bd,
    hbd', hbd₀', hagrees', hinner'⟩

/-- Restricting the outer cyclic permutation `N.Ω` of a rural neighborhood `N` to any `N'.Ω` with
`N'.Ω.bar ⊆ N.Ω.bar` whose clockwise triples are clockwise in `N.Ω` preserves rurality. -/
theorem Neighborhood.IsRural.restrict_outer {N N' : Neighborhood α β}
    (hrural : N.IsRural) (hG : N'.G = N.G) (hΩ₀ : N'.Ω₀ = N.Ω₀)
    (hbar : N'.Ω.bar ⊆ N.Ω.bar)
    (hcw : ∀ v₁ v₂ v₃ : α, N'.Ω.IsClockwise3 v₁ v₂ v₃ → N.Ω.IsClockwise3 v₁ v₂ v₃) :
    N'.IsRural := by
  obtain ⟨Γ, Δ, Δ₀, hΔ, hΔ₀_sub, hU_sub, hbd, hbd₀, ⟨φ, hφ_cw, hagrees⟩, hinner⟩ := hrural
  have hbar'G : N'.Ω.bar ⊆ V(N.G) := hG ▸ N'.bar_subset
  obtain ⟨_, _, Γ', Δ₀', _, _, _, _, _, _, hΔ₀'_sub, _, hU'_sub, _, _, _, _, _, hbd', hbd₀',
    hagrees', hinner'⟩ :=
    exists_clean_presentation_of_restrict_outer hbar'G hbar hcw Γ Δ Δ₀
      hΔ hΔ₀_sub hU_sub hbd hbd₀ φ hagrees hinner
  cases N; cases N'
  dsimp at hG hΩ₀ ⊢
  subst hG; subst hΩ₀
  exact ⟨Γ', Δ, Δ₀', hΔ, hΔ₀'_sub, hU'_sub, hbd', hbd₀', ⟨φ, hφ_cw, hagrees'⟩, hinner'⟩

/-- If `Γ` is a drawing of `G` and `α_pt v = (Γ.iso.vertexEquiv ⟨v, hv⟩).1` for all `v ∈ V(G)`,
then `DrawingAgreesWithOArcHomeo Γ Ω C φ` implies `AgreesWithOArcHomeo α_pt Ω C φ`. -/
theorem agreesWithOArcHomeo_of_drawingAgreesWithOArcHomeo
    {S : Type w} [TopologicalSpace S] {G : Graph α β}
    (Γ : GraphDrawing G S) {Ω : CyclicPerm α} (hbar : Ω.bar ⊆ V(G))
    {C : Set S} {φ : Circle ≃ₜ C} {α_pt : α → S}
    (hα : ∀ v (hv : v ∈ V(G)), α_pt v = (Γ.iso.vertexEquiv ⟨v, hv⟩).val)
    (h : DrawingAgreesWithOArcHomeo Γ Ω C φ) :
    AgreesWithOArcHomeo α_pt Ω C φ := by
  refine ⟨fun v hv => ?_, fun v₁ v₂ v₃ hcw => ?_⟩
  · have hvG : v ∈ V(G) := hbar hv
    have hsub := h.1 v hv
    rw [graphDrawingVertexSet_eq_singleton' Γ hvG, singleton_subset_iff, ← hα v hvG] at hsub
    exact hsub
  · obtain ⟨t₁, t₂, t₃, ht₁₂, ht₂₃, ht₃₁, h₁, h₂, h₃⟩ := h.2 v₁ v₂ v₃ hcw
    have hv₁ : v₁ ∈ V(G) := hbar (hcw.2.1 v₁ (by simp))
    have hv₂ : v₂ ∈ V(G) := hbar (hcw.2.1 v₂ (by simp))
    have hv₃ : v₃ ∈ V(G) := hbar (hcw.2.1 v₃ (by simp))
    rw [graphDrawingVertexSet_eq_singleton' Γ hv₁, mem_singleton_iff, ← hα v₁ hv₁] at h₁
    rw [graphDrawingVertexSet_eq_singleton' Γ hv₂, mem_singleton_iff, ← hα v₂ hv₂] at h₂
    rw [graphDrawingVertexSet_eq_singleton' Γ hv₃, mem_singleton_iff, ← hα v₃ hv₃] at h₃
    exact ⟨t₁, t₂, t₃, ht₁₂, ht₂₃, ht₃₁, h₁, h₂, h₃⟩

/-- A 3-cycle on three pairwise distinct elements `u₁, u₂, u₃`. -/
private noncomputable def cyclicPermOfThree (u₁ u₂ u₃ : α)
    (h₁₂ : u₁ ≠ u₂) (h₂₃ : u₂ ≠ u₃) (h₁₃ : u₁ ≠ u₃) : CyclicPerm α := by
  classical
  let f : α → α := fun x => if x = u₁ then u₂ else if x = u₂ then u₃ else u₁
  have hf₁ : f u₁ = u₂ := by simp [f]
  have hf₂ : f u₂ = u₃ := by simp [f, h₁₂.symm]
  have hf₃ : f u₃ = u₁ := by simp [f, h₁₃.symm, h₂₃.symm]
  have hfin : ({u₁, u₂, u₃} : Set α).Finite :=
    ((finite_singleton u₃).insert u₂).insert u₁
  refine
    { bar := {u₁, u₂, u₃}
      toFun := f
      finite_bar := hfin
      bijOn := ⟨?_, ?_, ?_⟩
      single_orbit := ?_ }
  · rintro x (rfl | rfl | rfl) <;> simp [hf₁, hf₂, hf₃]
  · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy <;>
      simp only [hf₁, hf₂, hf₃] at hxy
    · rfl
    · exact (h₂₃ hxy).elim
    · exact (h₁₂ hxy.symm).elim
    · exact (h₂₃ hxy.symm).elim
    · rfl
    · exact (h₁₃ hxy.symm).elim
    · exact (h₁₂ hxy).elim
    · exact (h₁₃ hxy).elim
    · rfl
  · rintro x (rfl | rfl | rfl)
    · exact ⟨u₃, by simp, hf₃⟩
    · exact ⟨u₁, by simp, hf₁⟩
    · exact ⟨u₂, by simp, hf₂⟩
  · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, hf₁⟩
    · exact ⟨2, by simp [Function.iterate_succ_apply', hf₁, hf₂]⟩
    · exact ⟨2, by simp [Function.iterate_succ_apply', hf₂, hf₃]⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, hf₂⟩
    · exact ⟨1, hf₃⟩
    · exact ⟨2, by simp [Function.iterate_succ_apply', hf₃, hf₁]⟩
    · exact ⟨0, rfl⟩

private theorem isClockwise3_cyclicPermOfThree_iff {u₁ u₂ u₃ : α}
    (h₁₂ : u₁ ≠ u₂) (h₂₃ : u₂ ≠ u₃) (h₁₃ : u₁ ≠ u₃) {v₁ v₂ v₃ : α} :
    (cyclicPermOfThree u₁ u₂ u₃ h₁₂ h₂₃ h₁₃).IsClockwise3 v₁ v₂ v₃ →
      (v₁ = u₁ ∧ v₂ = u₂ ∧ v₃ = u₃) ∨
      (v₁ = u₂ ∧ v₂ = u₃ ∧ v₃ = u₁) ∨
      (v₁ = u₃ ∧ v₂ = u₁ ∧ v₃ = u₂) := by
  classical
  let Ω := cyclicPermOfThree u₁ u₂ u₃ h₁₂ h₂₃ h₁₃
  have hf₁ : Ω.toFun u₁ = u₂ := by simp [Ω, cyclicPermOfThree]
  have hf₂ : Ω.toFun u₂ = u₃ := by simp [Ω, cyclicPermOfThree, h₁₂.symm]
  have hf₃ : Ω.toFun u₃ = u₁ := by simp [Ω, cyclicPermOfThree, h₁₃.symm, h₂₃.symm]
  intro ⟨hnodup, hmem, hhit⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
  obtain ⟨⟨hv₁₂, hv₁₃⟩, hv₂₃, _⟩ := hnodup
  have h1 : v₁ ∈ ({u₁, u₂, u₃} : Set α) := hmem v₁ (by simp)
  have h2 : v₂ ∈ ({u₁, u₂, u₃} : Set α) := hmem v₂ (by simp)
  have h3 : v₃ ∈ ({u₁, u₂, u₃} : Set α) := hmem v₃ (by simp)
  have hfin : ({u₁, u₂, u₃} : Set α).Finite :=
    ((finite_singleton u₃).insert u₂).insert u₁
  have hbar_sub : ({u₁, u₂, u₃} : Set α) ⊆ {v | v ∈ [v₁, v₂, v₃]} := by
    have hsub : ({v₁, v₂, v₃} : Set α) ⊆ {u₁, u₂, u₃} := by
      rintro x (rfl | rfl | rfl) <;> assumption
    have hcard₁ : ({v₁, v₂, v₃} : Set α).ncard = 3 := by
      rw [ncard_insert_of_notMem (by simp [hv₁₂, hv₁₃]),
        ncard_insert_of_notMem (by simp [hv₂₃]), ncard_singleton]
    have hcard₂ : ({u₁, u₂, u₃} : Set α).ncard ≤ 3 :=
      (ncard_insert_le _ _).trans (Nat.add_le_add_right ((ncard_insert_le _ _).trans (by simp)) 1)
    have heq := eq_of_subset_of_ncard_le hsub (hcard₂.trans hcard₁.symm.le) hfin
    intro x hx
    rw [← heq] at hx
    simpa using hx
  have hlen : 0 < [v₁, v₂, v₃].length := by simp
  have h01 := hhit 0 hlen
  obtain ⟨k, hk1, hkeq, _, hkmin⟩ := h01
  have hk_eq_1 : k = 1 := by
    by_contra hne
    have hlt : 1 < k := lt_of_le_of_ne hk1 (Ne.symm hne)
    refine hkmin 1 le_rfl hlt (hbar_sub ?_)
    exact Ω.bijOn.1 h1
  subst hk_eq_1
  change Ω.toFun v₁ = v₂ at hkeq
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl <;>
    try (exfalso; first | exact hv₁₂ rfl | exact hv₁₃ rfl | exact hv₂₃ rfl)
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · rw [hf₁] at hkeq; exact (h₂₃ hkeq).elim
  · rw [hf₂] at hkeq; exact (h₁₃ hkeq.symm).elim
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · rw [hf₃] at hkeq; exact (h₁₂ hkeq).elim

/-- For any subset `K ⊆ α` of cardinality `≤ 3` whose image under `α_pt` is injective and lies in
an `O`-arc `C` with homeomorphism `φ : Circle ≃ₜ C`, there exists a cyclic permutation `Ω_K` with
`Ω_K.bar = K` agreeing with `φ`. -/
theorem exists_cyclicPerm_agreesWithOArcHomeo_of_ncard_le_three
    {S : Type w} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C)
    (α_pt : α → S) {K : Set α} (hfin : K.Finite) (hle : K.ncard ≤ 3)
    (hinj : InjOn α_pt K) (hK_C : ∀ v ∈ K, α_pt v ∈ C) :
    ∃ Ω_K : CyclicPerm α, Ω_K.bar = K ∧ AgreesWithOArcHomeo α_pt Ω_K C φ := by
  classical
  have hcases : K.ncard = 0 ∨ K.ncard = 1 ∨ K.ncard = 2 ∨ K.ncard = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · have hK : K = ∅ := (ncard_eq_zero hfin).mp h0
    subst hK
    refine ⟨⟨∅, id, finite_empty, bijOn_empty id, fun _ h => h.elim⟩, rfl,
      ⟨fun _ h => h.elim, fun v₁ _ _ hcw => (hcw.2.1 v₁ (by simp)).elim⟩⟩
  · obtain ⟨a, rfl⟩ := ncard_eq_one.mp h1
    refine ⟨⟨{a}, id, finite_singleton a, bijOn_singleton.mpr rfl, fun x hx y hy =>
      ⟨0, by rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy]; rfl⟩⟩, rfl,
      ⟨fun v hv => hK_C v hv, fun v₁ v₂ v₃ ⟨hnodup, hmem, _⟩ => ?_⟩⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    have hv₁ : v₁ = a := hmem v₁ (by simp)
    have hv₂ : v₂ = a := hmem v₂ (by simp)
    exact (hnodup.1.1 (hv₁.trans hv₂.symm)).elim
  · obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.mp h2
    let f : α → α := fun x => if x = a then b else a
    have hfa : f a = b := by simp [f]
    have hfb : f b = a := by simp [f, hab.symm]
    have hfin₂ : ({a, b} : Set α).Finite := (finite_singleton b).insert a
    have hbij : BijOn f {a, b} {a, b} := by
      refine ⟨?_, ?_, ?_⟩
      · rintro x (rfl | rfl) <;> simp [hfa, hfb]
      · rintro x (rfl | rfl) y (rfl | rfl) hxy <;>
          simp only [hfa, hfb] at hxy
        · rfl
        · exact (hab hxy.symm).elim
        · exact (hab hxy).elim
        · rfl
      · rintro x (rfl | rfl)
        · exact ⟨b, by simp, hfb⟩
        · exact ⟨a, by simp, hfa⟩
    have hcyc : ∀ x ∈ ({a, b} : Set α), ∀ y ∈ ({a, b} : Set α), ∃ k : ℕ, (f^[k]) x = y := by
      rintro x (rfl | rfl) y (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, hfa⟩
      · exact ⟨1, hfb⟩
      · exact ⟨0, rfl⟩
    let Ω₂ : CyclicPerm α := ⟨{a, b}, f, hfin₂, hbij, hcyc⟩
    refine ⟨Ω₂, rfl, ⟨fun v hv => hK_C v hv, fun v₁ v₂ v₃ ⟨hnodup, hmem, _⟩ => ?_⟩⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    have hv₁ : v₁ ∈ ({a, b} : Set α) := hmem v₁ (by simp)
    have hv₂ : v₂ ∈ ({a, b} : Set α) := hmem v₂ (by simp)
    have hv₃ : v₃ ∈ ({a, b} : Set α) := hmem v₃ (by simp)
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;> rcases hv₃ with rfl | rfl <;>
      tauto
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ncard_eq_three.mp h3
    let θ : α → ℝ := fun v =>
      if hv : v ∈ ({a, b, c} : Set α) then
        Complex.arg ((φ.symm ⟨α_pt v, hK_C v hv⟩ : Circle) : ℂ)
      else 0
    have hθ_exp : ∀ v (hv : v ∈ ({a, b, c} : Set α)),
        (φ (Circle.exp (θ v))).val = α_pt v := by
      intro v hv
      simp only [θ, hv, dite_true, Circle.exp_arg, Homeomorph.apply_symm_apply]
    have hθ_gt : ∀ v (hv : v ∈ ({a, b, c} : Set α)), -Real.pi < θ v := by
      intro v hv
      simp only [θ, hv, dite_true]
      exact Complex.neg_pi_lt_arg _
    have hθ_le : ∀ v (hv : v ∈ ({a, b, c} : Set α)), θ v ≤ Real.pi := by
      intro v hv
      simp only [θ, hv, dite_true]
      exact Complex.arg_le_pi _
    have hθ_inj : ∀ u ∈ ({a, b, c} : Set α), ∀ v ∈ ({a, b, c} : Set α),
        θ u = θ v → u = v := by
      intro u hu v hv huv
      have hexp : (φ (Circle.exp (θ u))).val = (φ (Circle.exp (θ v))).val := by rw [huv]
      rw [hθ_exp u hu, hθ_exp v hv] at hexp
      exact hinj hu hv hexp
    have hwlog : ∀ u₁ u₂ u₃ : α,
        ({u₁, u₂, u₃} : Set α) = {a, b, c} →
        u₁ ≠ u₂ → u₂ ≠ u₃ → u₁ ≠ u₃ →
        θ u₁ < θ u₂ → θ u₂ < θ u₃ →
        ∃ Ω_K : CyclicPerm α, Ω_K.bar = {a, b, c} ∧ AgreesWithOArcHomeo α_pt Ω_K C φ := by
      intro u₁ u₂ u₃ hset h₁₂ h₂₃ h₁₃ hlt₁₂ hlt₂₃
      have hu₁ : u₁ ∈ ({a, b, c} : Set α) := hset ▸ by simp
      have hu₂ : u₂ ∈ ({a, b, c} : Set α) := hset ▸ by simp
      have hu₃ : u₃ ∈ ({a, b, c} : Set α) := hset ▸ by simp
      refine ⟨cyclicPermOfThree u₁ u₂ u₃ h₁₂ h₂₃ h₁₃, hset,
        ⟨fun v hv => hK_C v (hset ▸ hv), fun v₁ v₂ v₃ hcw => ?_⟩⟩
      have hgt₁ := hθ_gt u₁ hu₁
      have hle₃ := hθ_le u₃ hu₃
      have hexp₂π : ∀ t : ℝ, Circle.exp (t + 2 * Real.pi) = Circle.exp t :=
        fun t => Circle.exp_add_two_pi t
      rcases isClockwise3_cyclicPermOfThree_iff h₁₂ h₂₃ h₁₃ hcw with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3]
      · exact ⟨θ u₁, θ u₂, θ u₃, hlt₁₂, hlt₂₃, by linarith,
          hθ_exp u₁ hu₁, hθ_exp u₂ hu₂, hθ_exp u₃ hu₃⟩
      · refine ⟨θ u₂, θ u₃, θ u₁ + 2 * Real.pi, hlt₂₃, by linarith, by linarith,
          hθ_exp u₂ hu₂, hθ_exp u₃ hu₃, ?_⟩
        rw [hexp₂π, hθ_exp u₁ hu₁]
      · refine ⟨θ u₃, θ u₁ + 2 * Real.pi, θ u₂ + 2 * Real.pi, by linarith, by linarith, by linarith,
          hθ_exp u₃ hu₃, ?_, ?_⟩
        · rw [hexp₂π, hθ_exp u₁ hu₁]
        · rw [hexp₂π, hθ_exp u₂ hu₂]
    have ha : a ∈ ({a, b, c} : Set α) := by simp
    have hb : b ∈ ({a, b, c} : Set α) := by simp
    have hc : c ∈ ({a, b, c} : Set α) := by simp
    have hθ_ab : θ a ≠ θ b := fun h => hab (hθ_inj a ha b hb h)
    have hθ_ac : θ a ≠ θ c := fun h => hac (hθ_inj a ha c hc h)
    have hθ_bc : θ b ≠ θ c := fun h => hbc (hθ_inj b hb c hc h)
    rcases lt_or_gt_of_ne hθ_ab with hab' | hba'
    · rcases lt_or_gt_of_ne hθ_bc with hbc' | hcb'
      · exact hwlog a b c rfl hab hbc hac hab' hbc'
      · rcases lt_or_gt_of_ne hθ_ac with hac' | hca'
        · exact hwlog a c b (by ext; simp; tauto) hac hbc.symm hab hac' hcb'
        · exact hwlog c a b (by ext; simp; tauto) hac.symm hab hbc.symm hca' hab'
    · rcases lt_or_gt_of_ne hθ_ac with hac' | hca'
      · exact hwlog b a c (by ext; simp; tauto) hab.symm hac hbc hba' hac'
      · rcases lt_or_gt_of_ne hθ_bc with hbc' | hcb'
        · exact hwlog b c a (by ext; simp; tauto) hbc hac.symm hab.symm hbc' hca'
        · exact hwlog c b a (by ext; simp; tauto) hbc.symm hab.symm hac.symm hcb' hba'

end

end PaperLib.GraphMinor.GM09
