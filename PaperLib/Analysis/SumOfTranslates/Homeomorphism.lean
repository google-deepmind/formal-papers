/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SumOfTranslates.AntiLipschitz
public import PaperLib.Topology.BorsukUlam.InvarianceDomain

/-!
# Interval Difference Homeomorphism Theorem and Unique Equioscillation

This module completes the Farkas--Nagy--Révész locally bi-Lipschitz homeomorphism theorem
(`thm:sot-homeo-main`) for Fenton's sum of translates difference map
`SumOfTranslates.intervalDiffMap` on the open admissible node set
`SumOfTranslates.intervalAdmissibleSet`:

1. **Openness**: `SumOfTranslates.isOpen_image_intervalDiffMap` via Brouwer's invariance of domain
   (`PaperLib.Topology.BorsukUlam.InvarianceDomain.isOpen_image_of_continuousOn_injOn`).
2. **Closedness**: `SumOfTranslates.isClosed_image_intervalDiffMap` via properness on the compact
   simplex `closedIntervalSimplex n`.
3. **Bijectivity and homeomorphism**: `SumOfTranslates.bijOn_intervalDiffMap` and
   `SumOfTranslates.intervalDiffHomeomorph`.
4. **Local bi-Lipschitzness and unique equioscillation**:
   `SumOfTranslates.locally_lipschitz_intervalDiffHomeomorph`,
   `SumOfTranslates.locally_lipschitz_intervalDiffHomeomorph_symm`, and
   `SumOfTranslates.existsUnique_intervalEquioscillating`.

## Main declarations

* `SumOfTranslates.isOpen_image_intervalDiffMap`,
  `SumOfTranslates.isClosed_image_intervalDiffMap`, `SumOfTranslates.bijOn_intervalDiffMap`,
  `SumOfTranslates.intervalDiffHomeomorph`,
  `SumOfTranslates.locally_lipschitz_intervalDiffHomeomorph`,
  `SumOfTranslates.locally_lipschitz_intervalDiffHomeomorph_symm`,
  `SumOfTranslates.existsUnique_intervalEquioscillating`.

## References

* Béla Nagy, Szilárd Gy. Révész, *On the weighted trigonometric Bojanov-Chebyshev extremal
  problem*, arXiv:2309.06083 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace SumOfTranslates

/-! ### Homeomorphism theorem and unique equioscillation -/

private theorem isOpen_image_intervalDiffMap_of_isOpen {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hKsc : ∀ j, IsStrictConcaveKernel (K j))
    (hPM : ∀ j, HasPeriodizedMonotonicity (K j) 0) (hJ : IsFieldFunOnIcc n J)
    (hJend : (J 0 = ⊥ ∧ Tendsto J (𝓝[>] 0) (𝓝 ⊥)) ∨
      (J 1 = ⊥ ∧ Tendsto J (𝓝[<] 1) (𝓝 ⊥)))
    {V : Set (Fin n → ℝ)} (hV : IsOpen V) (hVY : V ⊆ intervalAdmissibleSet K J) :
    IsOpen (intervalDiffMap K J '' V) := by
  let eE : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  let U : Set (EuclideanSpace ℝ (Fin n)) := eE ⁻¹' V
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ eE.symm (intervalDiffMap K J (eE z))
  have hU : IsOpen U := hV.preimage eE.continuous
  have hf_cont : ContinuousOn f U := eE.symm.continuous.comp_continuousOn
    ((continuousOn_intervalDiffMap hK hKs hJ).comp eE.continuous.continuousOn
      fun z hz ↦ hVY hz)
  have hf_inj : Set.InjOn f U := fun z₁ hz₁ z₂ hz₂ heq ↦
    eE.injective (injOn_intervalDiffMap hK hKs hKsc hPM hJ hJend (hVY hz₁) (hVY hz₂)
      (eE.symm.injective heq))
  have himg : eE '' (f '' U) = intervalDiffMap K J '' V := by
    ext y; simp only [mem_image, U, mem_preimage, f]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨eE z, hz, eE.apply_symm_apply _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨eE.symm (intervalDiffMap K J x),
        ⟨eE.symm x, by simpa [eE.apply_symm_apply] using hx, by simp [eE.apply_symm_apply]⟩,
        eE.apply_symm_apply _⟩
  rw [← himg]
  exact eE.isOpenMap _ (isOpen_image_of_continuousOn_injOn hU hf_cont hf_inj)

/-- The image `intervalDiffMap K J '' intervalAdmissibleSet K J` is open in $\mathbb{R}^n$. -/
theorem isOpen_image_intervalDiffMap {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hKsc : ∀ j, IsStrictConcaveKernel (K j))
    (hPM : ∀ j, HasPeriodizedMonotonicity (K j) 0) (hJ : IsFieldFunOnIcc n J)
    (hJend : (J 0 = ⊥ ∧ Tendsto J (𝓝[>] 0) (𝓝 ⊥)) ∨
      (J 1 = ⊥ ∧ Tendsto J (𝓝[<] 1) (𝓝 ⊥))) :
    IsOpen (intervalDiffMap K J '' intervalAdmissibleSet K J) :=
  isOpen_image_intervalDiffMap_of_isOpen hK hKs hKsc hPM hJ hJend
    (isOpen_intervalAdmissibleSet hK hKs hJ) Subset.rfl

private theorem exists_adj_ne_of_exists_and_not {n : ℕ} (P : Fin (n + 1) → Prop)
    (h1 : ∃ a, P a) (h2 : ∃ b, ¬ P b) :
    ∃ k : Fin n, ¬ (P k.castSucc ↔ P k.succ) := by
  by_contra h
  push Not at h
  have hall : ∀ k : Fin (n + 1), P k ↔ P 0 := fun k ↦ by
    induction k using Fin.induction with
    | zero => exact Iff.rfl
    | succ k ih => exact (h k).symm.trans ih
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact hb ((hall b).mpr ((hall a).mp ha))

/-- The image `intervalDiffMap K J '' intervalAdmissibleSet K J` is closed in $\mathbb{R}^n$
by properness on `closedIntervalSimplex n`. -/
theorem isClosed_image_intervalDiffMap {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hJ : IsFieldFunOnIcc n J) :
    IsClosed (intervalDiffMap K J '' intervalAdmissibleSet K J) := by
  refine IsSeqClosed.isClosed fun u y_lim hu hy_lim ↦ ?_
  choose x hx hux using hu
  have hx_sim : ∀ m, x m ∈ closedIntervalSimplex n :=
    fun m ↦ (mem_intervalAdmissibleSet_iff.mp (hx m)).1
  have hx_nbot : ∀ m k, intervalMax K J (x m) k ≠ ⊥ :=
    fun m k ↦ (mem_intervalAdmissibleSet_iff.mp (hx m)).2 k
  obtain ⟨x_lim, hx_lim_sim, φ, hφ_strict, hxφ⟩ :=
    (isCompact_closedIntervalSimplex n).isSeqCompact hx_sim
  have hx_lim_nbot : ∀ k : Fin (n + 1), intervalMax K J x_lim k ≠ ⊥ := by
    by_contra hbad
    push Not at hbad
    have hsup_nbot : intervalMaxSup K J x_lim ≠ ⊥ :=
      intervalMaxSup_ne_bot hK hJ fun j ↦ mem_Icc_of_mem_closedIntervalSimplex hx_lim_sim j
    have hgood : ∃ k : Fin (n + 1), intervalMax K J x_lim k ≠ ⊥ := by
      by_contra hall; push Not at hall
      rw [intervalMaxSup_eq_iSup_intervalMax K J hx_lim_sim] at hsup_nbot
      simp [hall] at hsup_nbot
    obtain ⟨k, hkne⟩ :=
      exists_adj_ne_of_exists_and_not (fun k ↦ intervalMax K J x_lim k = ⊥) hbad hgood
    have htend_m : ∀ j : Fin (n + 1),
        Tendsto (fun m ↦ intervalMax K J (x (φ m)) j) atTop (𝓝 (intervalMax K J x_lim j)) :=
      fun j ↦ (continuousOn_intervalMax_of_singular hK hKs hJ.1 j).continuousWithinAt
        hx_lim_sim |>.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxφ
          (Eventually.of_forall fun m ↦ hx_sim (φ m)))
    have hdiff_lim : Tendsto (fun m ↦ (intervalMax K J (x (φ m)) k.succ).toReal -
        (intervalMax K J (x (φ m)) k.castSucc).toReal) atTop (𝓝 (y_lim k)) := by
      have heq : (fun m ↦ (intervalMax K J (x (φ m)) k.succ).toReal -
          (intervalMax K J (x (φ m)) k.castSucc).toReal) = (fun p ↦ p k) ∘ u ∘ φ :=
        funext fun m ↦ by rw [← intervalDiffMap_apply, hux (φ m)]; rfl
      rw [heq]
      exact (continuous_apply k).continuousAt.tendsto.comp (hy_lim.comp hφ_strict.tendsto_atTop)
    have hcontr : ∀ i j : Fin (n + 1), intervalMax K J x_lim i ≠ ⊥ → intervalMax K J x_lim j = ⊥ →
        (∃ s : ℝ, Tendsto (fun m ↦ (intervalMax K J (x (φ m)) j).toReal -
          (intervalMax K J (x (φ m)) i).toReal) atTop (𝓝 s)) → False := by
      intro i j hi hj ⟨s, hs⟩
      have hi_toReal : Tendsto (fun m ↦ (intervalMax K J (x (φ m)) i).toReal) atTop
          (𝓝 (intervalMax K J x_lim i).toReal) :=
        (EReal.continuousOn_toReal.continuousWithinAt (fun h ↦ by
            rcases h with h | h <;>
              [exact hi h; exact intervalMax_ne_top hK hJ.1 hx_lim_sim i h])).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htend_m i)
            (Eventually.of_forall fun m h ↦ by
              rcases h with h | h <;>
                [exact hx_nbot (φ m) i h; exact intervalMax_ne_top hK hJ.1 (hx_sim (φ m)) i h]))
      have hj_toReal : Tendsto (fun m ↦ (intervalMax K J (x (φ m)) j).toReal) atTop
          (𝓝 (s + (intervalMax K J x_lim i).toReal)) := by
        simpa using hs.add hi_toReal
      have hj_bot : Tendsto (fun m ↦ intervalMax K J (x (φ m)) j) atTop (𝓝 ⊥) := by
        simpa [hj] using htend_m j
      have hev1 : ∀ᶠ m in atTop, s + (intervalMax K J x_lim i).toReal - 1 <
          (intervalMax K J (x (φ m)) j).toReal :=
        hj_toReal.eventually (Ioi_mem_nhds (by linarith))
      have hev2 : ∀ᶠ m in atTop, intervalMax K J (x (φ m)) j <
          ((s + (intervalMax K J x_lim i).toReal - 1 : ℝ) : EReal) :=
        (EReal.tendsto_nhds_bot_iff_real.mp hj_bot) _
      obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
      have hm_coe :=
        EReal.coe_toReal (intervalMax_ne_top hK hJ.1 (hx_sim (φ m)) j) (hx_nbot (φ m) j)
      rw [← hm_coe, EReal.coe_lt_coe_iff] at hm2
      linarith
    by_cases h1 : intervalMax K J x_lim k.castSucc = ⊥
    · have h2 : intervalMax K J x_lim k.succ ≠ ⊥ := fun h2 ↦ hkne ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      exact hcontr k.succ k.castSucc h2 h1
        ⟨-(y_lim k), by simpa using hdiff_lim.neg⟩
    · have h2 : intervalMax K J x_lim k.succ = ⊥ := by
        by_contra h2; exact hkne ⟨fun a ↦ absurd a h1, fun b ↦ absurd b h2⟩
      exact hcontr k.castSucc k.succ h1 h2 ⟨y_lim k, hdiff_lim⟩
  have hx_lim_adm : x_lim ∈ intervalAdmissibleSet K J :=
    mem_intervalAdmissibleSet_iff.mpr ⟨hx_lim_sim, hx_lim_nbot⟩
  have hdiff_cont : Tendsto (fun m ↦ intervalDiffMap K J (x (φ m))) atTop
      (𝓝 (intervalDiffMap K J x_lim)) :=
    (continuousOn_intervalDiffMap hK hKs hJ).continuousWithinAt hx_lim_adm |>.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxφ
        (Eventually.of_forall fun m ↦ hx (φ m)))
  have hlim_y : Tendsto (fun m ↦ intervalDiffMap K J (x (φ m))) atTop (𝓝 y_lim) := by
    have heq : (fun m ↦ intervalDiffMap K J (x (φ m))) = u ∘ φ := funext fun m ↦ hux (φ m)
    rw [heq]
    exact hy_lim.comp hφ_strict.tendsto_atTop
  exact ⟨x_lim, hx_lim_adm, tendsto_nhds_unique hdiff_cont hlim_y⟩

/-- `intervalDiffMap K J` maps `intervalAdmissibleSet K J` bijectively onto $\mathbb{R}^n$. -/
theorem bijOn_intervalDiffMap {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hKsc : ∀ j, IsStrictConcaveKernel (K j))
    (hPM : ∀ j, HasPeriodizedMonotonicity (K j) 0) (hJ : IsFieldFunOnIcc n J)
    (hJend : (J 0 = ⊥ ∧ Tendsto J (𝓝[>] 0) (𝓝 ⊥)) ∨
      (J 1 = ⊥ ∧ Tendsto J (𝓝[<] 1) (𝓝 ⊥))) :
    Set.BijOn (intervalDiffMap K J) (intervalAdmissibleSet K J) univ := by
  have himg : intervalDiffMap K J '' intervalAdmissibleSet K J = univ :=
    IsClopen.eq_univ
      ⟨isClosed_image_intervalDiffMap hK hKs hJ,
        isOpen_image_intervalDiffMap hK hKs hKsc hPM hJ hJend⟩
      ((nonempty_intervalAdmissibleSet hK hJ).image _)
  refine ⟨mapsTo_univ _ _, injOn_intervalDiffMap hK hKs hKsc hPM hJ hJend, fun y _ ↦ ?_⟩
  have hy : y ∈ intervalDiffMap K J '' intervalAdmissibleSet K J := by rw [himg]; trivial
  exact hy

/-- The interval difference homeomorphism
$\Phi : Y \xrightarrow{\sim} \mathbb{R}^n$ of Farkas--Nagy--Révész (`thm:sot-homeo-main`). -/
def intervalDiffHomeomorph {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hKsc : ∀ j, IsStrictConcaveKernel (K j))
    (hPM : ∀ j, HasPeriodizedMonotonicity (K j) 0) (hJ : IsFieldFunOnIcc n J)
    (hJend : (J 0 = ⊥ ∧ Tendsto J (𝓝[>] 0) (𝓝 ⊥)) ∨
      (J 1 = ⊥ ∧ Tendsto J (𝓝[<] 1) (𝓝 ⊥))) :
    ↥(intervalAdmissibleSet K J) ≃ₜ (Fin n → ℝ) where
  toEquiv :=
    ((bijOn_intervalDiffMap hK hKs hKsc hPM hJ hJend).equiv (intervalDiffMap K J)).trans
      (Equiv.Set.univ (Fin n → ℝ))
  continuous_toFun :=
    (continuousOn_intervalDiffMap hK hKs hJ).domRestrict
  continuous_invFun := by
    let e0 := (bijOn_intervalDiffMap hK hKs hKsc hPM hJ hJend).equiv (intervalDiffMap K J)
    rw [continuous_def]
    intro W hW
    have hV : IsOpen (Subtype.val '' W) :=
      (isOpen_intervalAdmissibleSet hK hKs hJ).isOpenMap_subtypeVal _ hW
    have himg : (e0.trans (Equiv.Set.univ (Fin n → ℝ))).symm ⁻¹' W =
        intervalDiffMap K J '' (Subtype.val '' W) := by
      ext y; constructor
      · intro hy
        refine ⟨(e0.symm ⟨y, trivial⟩).val, ⟨_, hy, rfl⟩, ?_⟩
        exact congrArg Subtype.val (e0.apply_symm_apply ⟨y, trivial⟩)
      · rintro ⟨_, ⟨x, hxW, rfl⟩, rfl⟩
        change e0.symm ⟨intervalDiffMap K J x.val, trivial⟩ ∈ W
        have heq : (⟨intervalDiffMap K J x.val, trivial⟩ : ↥(univ : Set (Fin n → ℝ))) = e0 x := rfl
        rw [heq, e0.symm_apply_apply]
        exact hxW
    change IsOpen ((e0.trans (Equiv.Set.univ (Fin n → ℝ))).symm ⁻¹' W)
    rw [himg]
    exact isOpen_image_intervalDiffMap_of_isOpen hK hKs hKsc hPM hJ hJend hV
      fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property

/-- Forward evaluation of `intervalDiffHomeomorph`. -/
@[simp]
theorem intervalDiffHomeomorph_apply {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hKsc : ∀ j, IsStrictConcaveKernel (K j))
    (hPM : ∀ j, HasPeriodizedMonotonicity (K j) 0) (hJ : IsFieldFunOnIcc n J)
    (hJend : (J 0 = ⊥ ∧ Tendsto J (𝓝[>] 0) (𝓝 ⊥)) ∨
      (J 1 = ⊥ ∧ Tendsto J (𝓝[<] 1) (𝓝 ⊥)))
    (x : ↥(intervalAdmissibleSet K J)) :
    intervalDiffHomeomorph hK hKs hKsc hPM hJ hJend x = intervalDiffMap K J x.val := rfl

/-- Inverse evaluation of `intervalDiffHomeomorph`. -/
@[simp]
theorem intervalDiffHomeomorph_symm_apply {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hKsc : ∀ j, IsStrictConcaveKernel (K j))
    (hPM : ∀ j, HasPeriodizedMonotonicity (K j) 0) (hJ : IsFieldFunOnIcc n J)
    (hJend : (J 0 = ⊥ ∧ Tendsto J (𝓝[>] 0) (𝓝 ⊥)) ∨
      (J 1 = ⊥ ∧ Tendsto J (𝓝[<] 1) (𝓝 ⊥)))
    (y : Fin n → ℝ) :
    intervalDiffMap K J ((intervalDiffHomeomorph hK hKs hKsc hPM hJ hJend).symm y).val = y :=
  (intervalDiffHomeomorph hK hKs hKsc hPM hJ hJend).apply_symm_apply y

/-- `intervalDiffHomeomorph` is locally Lipschitz. -/
theorem locally_lipschitz_intervalDiffHomeomorph {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hKsc : ∀ j, IsStrictConcaveKernel (K j))
    (hPM : ∀ j, HasPeriodizedMonotonicity (K j) 0) (hJ : IsFieldFunOnIcc n J)
    (hJend : (J 0 = ⊥ ∧ Tendsto J (𝓝[>] 0) (𝓝 ⊥)) ∨
      (J 1 = ⊥ ∧ Tendsto J (𝓝[<] 1) (𝓝 ⊥))) :
    LocallyLipschitz (intervalDiffHomeomorph hK hKs hKsc hPM hJ hJend) := by
  intro x₀
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_intervalAdmissibleSet hK hKs hJ) x₀.val x₀.property
  let C : Set (Fin n → ℝ) := Metric.closedBall x₀.val (r / 2)
  have hCY : C ⊆ intervalAdmissibleSet K J :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_intervalDiffMap hK hKs hJ
    (isCompact_closedBall x₀.val (r / 2)) hCY
  let U : Set ↥(intervalAdmissibleSet K J) := Subtype.val ⁻¹' Metric.ball x₀.val (r / 2)
  refine ⟨L, U, (Metric.isOpen_ball.preimage continuous_subtypeVal).mem_nhds
    (Metric.mem_ball_self (half_pos hr_pos)), ?_⟩
  intro x₁ hx₁ x₂ hx₂
  exact hL (Metric.ball_subset_closedBall hx₁) (Metric.ball_subset_closedBall hx₂)

/-- The inverse of `intervalDiffHomeomorph` is locally Lipschitz. -/
theorem locally_lipschitz_intervalDiffHomeomorph_symm {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hKsc : ∀ j, IsStrictConcaveKernel (K j))
    (hPM : ∀ j, HasPeriodizedMonotonicity (K j) 0) (hJ : IsFieldFunOnIcc n J)
    (hJend : (J 0 = ⊥ ∧ Tendsto J (𝓝[>] 0) (𝓝 ⊥)) ∨
      (J 1 = ⊥ ∧ Tendsto J (𝓝[<] 1) (𝓝 ⊥))) :
    LocallyLipschitz (intervalDiffHomeomorph hK hKs hKsc hPM hJ hJend).symm := by
  let e := intervalDiffHomeomorph hK hKs hKsc hPM hJ hJend
  intro y₀
  let x₀ := e.symm y₀
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_intervalAdmissibleSet hK hKs hJ) x₀.val x₀.property
  let C : Set (Fin n → ℝ) := Metric.closedBall x₀.val (r / 2)
  have hCY : C ⊆ intervalAdmissibleSet K J :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  obtain ⟨γ, hγ_pos, hbound⟩ := exists_antiLipschitz_intervalDiffMap hK hKs hKsc hPM hJ hJend
    (isCompact_closedBall x₀.val (r / 2)) hCY
  let U : Set ↥(intervalAdmissibleSet K J) := Subtype.val ⁻¹' Metric.ball x₀.val (r / 2)
  have hU_nhds : U ∈ 𝓝 x₀ :=
    (Metric.isOpen_ball.preimage continuous_subtypeVal).mem_nhds
      (Metric.mem_ball_self (half_pos hr_pos))
  refine ⟨Real.toNNReal ((n : ℝ) / γ), e.symm ⁻¹' U,
    e.symm.continuous.continuousAt.preimage_mem_nhds hU_nhds, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  have hb := hbound (e.symm y₂).val (Metric.ball_subset_closedBall hy₂)
    (e.symm y₁).val (Metric.ball_subset_closedBall hy₁)
  dsimp only [e] at hb
  simp only [intervalDiffHomeomorph_symm_apply] at hb
  have hdom : dist (e.symm y₁) (e.symm y₂) ≤
      ∑ j : Fin n, |(e.symm y₁).val j - (e.symm y₂).val j| := by
    rw [Subtype.dist_eq, dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    intro j
    rw [Real.dist_eq]
    exact Finset.single_le_sum (f := fun j : Fin n ↦ |(e.symm y₁).val j - (e.symm y₂).val j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have hcod : ∑ k : Fin n, |y₁ k - y₂ k| ≤ (n : ℝ) * dist y₁ y₂ := by
    have h1 : ∀ k : Fin n, |y₁ k - y₂ k| ≤ dist y₁ y₂ := fun k ↦ by
      simpa [Real.dist_eq] using dist_le_pi_dist y₁ y₂ k
    refine (Finset.sum_le_sum fun k _ ↦ h1 k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hle_coe : (n : ℝ) / γ ≤ (Real.toNNReal ((n : ℝ) / γ) : ℝ) := Real.le_coe_toNNReal _
  have hdiv : dist (e.symm y₁) (e.symm y₂) ≤ ((n : ℝ) / γ) * dist y₁ y₂ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ_pos]
    linarith [mul_le_mul_of_nonneg_left hdom hγ_pos.le]
  exact hdiv.trans (mul_le_mul_of_nonneg_right hle_coe dist_nonneg)

/-- **Unique equioscillation (`thm:sot-homeo-main`)**: there exists a unique admissible node vector
$x \in Y$ at which all interval maxima $m_0(x), \dots, m_n(x)$ are equal. -/
theorem existsUnique_intervalEquioscillating {n : ℕ} [NeZero n]
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hKsc : ∀ j, IsStrictConcaveKernel (K j))
    (hPM : ∀ j, HasPeriodizedMonotonicity (K j) 0) (hJ : IsFieldFunOnIcc n J)
    (hJend : (J 0 = ⊥ ∧ Tendsto J (𝓝[>] 0) (𝓝 ⊥)) ∨
      (J 1 = ⊥ ∧ Tendsto J (𝓝[<] 1) (𝓝 ⊥))) :
    ∃! x : Fin n → ℝ, x ∈ intervalAdmissibleSet K J ∧
      ∀ j k : Fin (n + 1), intervalMax K J x j = intervalMax K J x k := by
  let e := intervalDiffHomeomorph hK hKs hKsc hPM hJ hJend
  let x₀ := e.symm 0
  refine ⟨x₀.val, ⟨x₀.property, (intervalDiffMap_eq_zero_iff hK hJ x₀.property).mp
    (intervalDiffHomeomorph_symm_apply hK hKs hKsc hPM hJ hJend 0)⟩, ?_⟩
  rintro x ⟨hx, heq⟩
  have hzero := (intervalDiffMap_eq_zero_iff hK hJ hx).mpr heq
  have hinj : e ⟨x, hx⟩ = e x₀ := by
    dsimp only [e, x₀]
    rw [intervalDiffHomeomorph_apply, hzero, e.apply_symm_apply]
  exact congrArg Subtype.val (e.injective hinj)

end SumOfTranslates
