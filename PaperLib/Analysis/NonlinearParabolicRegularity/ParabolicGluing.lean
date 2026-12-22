/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.AncientBarriers
public import TauCeti.Analysis.PDE.Parabolic.Holder.Trace

/-!
# Parabolic Time Gluing, Short-Time Contraction, and Uniform Ball Limits

This module provides time gluing across a shared time slice, constant-in-time embeddings,
short-time trace-zero contraction, uniform traveling-wave initial data bounds, and closedness of
bounded balls in `ParabolicC2HolderSpace` under uniform `C⁰`-Cauchy convergence.

## Main declarations

* `TauCeti.PDE.glueHolder`, `TauCeti.PDE.glueHolder_apply_left`,
  `TauCeti.PDE.glueHolder_apply_right`, `TauCeti.PDE.norm_glueHolder_le`: gluing bounded parabolic
  Hölder fields on `[a, b]` and `[b, c]` matching at `t = b`, with norm bound `≤ ‖f₁‖ + ‖f₂‖`.
* `TauCeti.PDE.glueParabolicC2`, `TauCeti.PDE.glueParabolicC2_apply_left`,
  `TauCeti.PDE.glueParabolicC2_apply_right`, `TauCeti.PDE.norm_glueParabolicC2_le`: gluing
  `ParabolicC2HolderSpace` maps across `t = b` when values and time derivatives match, with norm
  bound `≤ ‖u₁‖ + ‖u₂‖`.
* `TauCeti.PDE.constTimeParabolicC2`, `TauCeti.PDE.constTimeParabolicC2_apply`,
  `TauCeti.PDE.norm_constTimeParabolicC2_le_one`, `TauCeti.PDE.timeDerivL_constTimeParabolicC2`,
  `TauCeti.PDE.spatialTrace_constTimeParabolicC2`: continuous linear embedding of
  `CkHolderSpace 2 α E F` as time-independent parabolic maps of operator norm at most `1`.
* `TauCeti.PDE.norm_valueL_le_of_trace_zero`,
  `TauCeti.PDE.norm_valueHolderL_add_norm_spatialFDerivHolderL_le_of_trace_zero`: mean-value bound
  `‖valueL u‖ ≤ (b - a) * ‖u‖` and short-time `O((b - a)^{1/4})` lower-order contraction for
  trace-zero maps in `ParabolicC2HolderSpace (1 / 2)`.
* `TauCeti.PDE.exists_waveInitialDatum_bound`: uniform `CkHolderSpace 2 (1 / 2)` norm bound on
  shifted traveling waves `x ↦ φ (axialCoord x + s)` with vanishing lateral normal derivative.
* `TauCeti.PDE.exists_parabolicC2_limit_of_uniform_bounded`: closedness of bounded balls in
  `ParabolicC2HolderSpace` under uniform `C⁰`-Cauchy convergence when `0 < α` and `F` is complete.
-/

public section
noncomputable section

open Filter Set Topology Metric InnerProductSpace TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction

namespace TauCeti.PDE

private lemma holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C α : ℝ≥0} {f : X → Y}
    (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ)) :
    HolderWith C α f := fun x y ↦ by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)

/-! ### Gluing parabolic Hölder maps across a shared time slice -/

section TimeGluing

section FunAndContinuous

variable {E G : Type*} [NormedAddCommGroup E]

private def glueFun {a b c : ℝ}
    (f₁ : slab (E := E) a b → G) (f₂ : slab (E := E) b c → G) :
    slab (E := E) a c → G := fun p ↦
  if h : (slabTime p : ℝ) ≤ b then
    f₁ (slabMk (p : ParabolicSpaceTime E).space ⟨slabTime p, (slabTime p).property.1, h⟩)
  else
    f₂ (slabMk (p : ParabolicSpaceTime E).space
      ⟨slabTime p, le_of_not_ge h, (slabTime p).property.2⟩)

variable [NormedAddCommGroup G]

private lemma continuous_glue_time {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {f₁ : slab (E := E) a b → G} {f₂ : slab (E := E) b c → G}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hb : ∀ x : E, f₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      f₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) :
    Continuous (glueFun f₁ f₂) := by
  let S₁ : Set (slab (E := E) a c) := {p | (slabTime p : ℝ) ≤ b}
  let S₂ : Set (slab (E := E) a c) := {p | b ≤ (slabTime p : ℝ)}
  have htime : Continuous fun p : slab (E := E) a c ↦ (slabTime p : ℝ) :=
    continuous_subtypeVal.comp continuous_slabTime
  have hS₁ : IsClosed S₁ := isClosed_le htime continuous_const
  have hS₂ : IsClosed S₂ := isClosed_le continuous_const htime
  have huniv : S₁ ∪ S₂ = univ := by
    ext p; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ b
  have hproj₁ : Continuous fun p : slab (E := E) a c ↦
      f₁ (slabMk (p : ParabolicSpaceTime E).space (projIcc a b hab.le (slabTime p : ℝ))) :=
    hf₁.comp (continuous_slabMk.comp (lipschitzWith_slabSpace.continuous.prodMk
      ((continuous_projIcc (h := hab.le)).comp htime)))
  have hproj₂ : Continuous fun p : slab (E := E) a c ↦
      f₂ (slabMk (p : ParabolicSpaceTime E).space (projIcc b c hbc.le (slabTime p : ℝ))) :=
    hf₂.comp (continuous_slabMk.comp (lipschitzWith_slabSpace.continuous.prodMk
      ((continuous_projIcc (h := hbc.le)).comp htime)))
  rw [← continuousOn_univ, ← huniv]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
  · refine hproj₁.continuousOn.congr fun p hp ↦ ?_
    simp only [S₁, mem_ofPred_eq] at hp
    simp only [glueFun, hp, ↓reduceDIte]
    exact congrArg f₁
      (congrArg (slabMk _) (projIcc_of_mem hab.le ⟨(slabTime p).property.1, hp⟩).symm)
  · refine hproj₂.continuousOn.congr fun p hp ↦ ?_
    simp only [S₂, mem_ofPred_eq] at hp
    by_cases hle : (slabTime p : ℝ) ≤ b
    · have heq : (slabTime p : ℝ) = b := le_antisymm hle hp
      simp only [glueFun, hle, ↓reduceDIte]
      have h1 : (⟨(slabTime p : ℝ), (slabTime p).property.1, hle⟩ : Icc a b) =
          ⟨b, right_mem_Icc.mpr hab.le⟩ := Subtype.ext heq
      have h2 : projIcc b c hbc.le (slabTime p : ℝ) = ⟨b, left_mem_Icc.mpr hbc.le⟩ := by
        rw [heq]; exact projIcc_of_mem hbc.le (left_mem_Icc.mpr hbc.le)
      rw [h1, h2, hb]
    · simp only [glueFun, hle, ↓reduceDIte]
      exact congrArg f₂
        (congrArg (slabMk _) (projIcc_of_mem hbc.le ⟨le_of_not_ge hle,
            (slabTime p).property.2⟩).symm)

end FunAndContinuous

section HolderGluing

variable {α : ℝ≥0} {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma holderWith_glue {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (f₁ : HolderSpace α (slab (E := E) a b) G) (f₂ : HolderSpace α (slab (E := E) b c) G)
    (hb : ∀ x : E, f₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      f₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) :
    HolderWith
      (nnHolderNorm α (f₁ : slab (E := E) a b → G) +
        nnHolderNorm α (f₂ : slab (E := E) b c → G))
      α (glueFun (f₁ : slab (E := E) a b → G) (f₂ : slab (E := E) b c → G)) := by
  let C₁ := nnHolderNorm α (f₁ : slab (E := E) a b → G)
  let C₂ := nnHolderNorm α (f₂ : slab (E := E) b c → G)
  have hH₁ : HolderWith C₁ α (f₁ : slab (E := E) a b → G) := f₁.holderWith
  have hH₂ : HolderWith C₂ α (f₂ : slab (E := E) b c → G) := f₂.holderWith
  have hcross : ∀ (p q : slab (E := E) a c),
      (slabTime p : ℝ) ≤ b → b < (slabTime q : ℝ) →
      edist (glueFun f₁ f₂ p) (glueFun f₁ f₂ q) ≤
        ((C₁ + C₂ : ℝ≥0) : ℝ≥0∞) * edist p q ^ (α : ℝ) := by
    intro p q hp hq
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    obtain ⟨y, s, rfl⟩ : ∃ y s, slabMk y s = q := ⟨_, _, slabMk_space_slabTime q⟩
    simp only [slabTime_slabMk] at hp hq
    let p₁ : slab (E := E) a b := slabMk x ⟨t, t.property.1, hp⟩
    let r₁ : slab (E := E) a b := slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩
    let r₂ : slab (E := E) b c := slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩
    let q₂ : slab (E := E) b c := slabMk y ⟨s, hq.le, s.property.2⟩
    have hpr : edist p₁ r₁ ≤ edist (slabMk x t) (slabMk y s) := by
      rw [edist_slabMk, edist_slabMk, edist_self, zero_add]
      have htb : edist (⟨(t : ℝ), t.property.1, hp⟩ : Icc a b) ⟨b, right_mem_Icc.mpr hab.le⟩ ≤
          edist t s := by
        rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      calc edist (⟨(t : ℝ), t.property.1, hp⟩ : Icc a b)
            ⟨b, right_mem_Icc.mpr hab.le⟩ ^ (1 / 2 : ℝ)
          ≤ edist t s ^ (1 / 2 : ℝ) := by gcongr
        _ ≤ edist x y + edist t s ^ (1 / 2 : ℝ) := le_add_self
    have hrq : edist r₂ q₂ ≤ edist (slabMk x t) (slabMk y s) := by
      rw [edist_slabMk, edist_slabMk]
      have hbs : edist (⟨b, left_mem_Icc.mpr hbc.le⟩ : Icc b c)
          ⟨(s : ℝ), hq.le, s.property.2⟩ ≤ edist t s := by
        rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      gcongr
    have hgp : glueFun f₁ f₂ (slabMk x t) = f₁ p₁ := by
      dsimp only [glueFun, p₁]; simp [slabTime_slabMk, hp]
    have hgq : glueFun f₁ f₂ (slabMk y s) = f₂ q₂ := by
      dsimp only [glueFun, q₂]; simp [slabTime_slabMk, not_le.mpr hq]
    calc edist (glueFun f₁ f₂ (slabMk x t)) (glueFun f₁ f₂ (slabMk y s))
        = edist (f₁ p₁) (f₂ q₂) := by rw [hgp, hgq]
      _ ≤ edist (f₁ p₁) (f₁ r₁) + edist (f₁ r₁) (f₂ q₂) := edist_triangle _ _ _
      _ = edist (f₁ p₁) (f₁ r₁) + edist (f₂ r₂) (f₂ q₂) := by rw [hb x]
      _ ≤ C₁ * edist p₁ r₁ ^ (α : ℝ) + C₂ * edist r₂ q₂ ^ (α : ℝ) :=
          add_le_add (hH₁ _ _) (hH₂ _ _)
      _ ≤ C₁ * edist (slabMk x t) (slabMk y s) ^ (α : ℝ) +
            C₂ * edist (slabMk x t) (slabMk y s) ^ (α : ℝ) := by gcongr
      _ = ((C₁ + C₂ : ℝ≥0) : ℝ≥0∞) *
            edist (slabMk x t) (slabMk y s) ^ (α : ℝ) := by
          rw [← add_mul, ENNReal.coe_add]
  intro p q
  by_cases hp : (slabTime p : ℝ) ≤ b
  · by_cases hq : (slabTime q : ℝ) ≤ b
    · dsimp only [glueFun]; simp only [hp, hq, ↓reduceDIte]
      have hdist : edist
          (slabMk (p : ParabolicSpaceTime E).space ⟨slabTime p, (slabTime p).property.1, hp⟩)
          (slabMk (q : ParabolicSpaceTime E).space ⟨slabTime q, (slabTime q).property.1, hq⟩)
          = edist p q := by
        conv_rhs => rw [← slabMk_space_slabTime p, ← slabMk_space_slabTime q]
        rw [edist_slabMk, edist_slabMk]
        simp only [Subtype.edist_eq]
      calc edist (f₁ _) (f₁ _) ≤ C₁ * edist _ _ ^ (α : ℝ) := hH₁ _ _
        _ = C₁ * edist p q ^ (α : ℝ) := by rw [hdist]
        _ ≤ ((C₁ + C₂ : ℝ≥0) : ℝ≥0∞) * edist p q ^ (α : ℝ) :=
            mul_le_mul_left (by exact_mod_cast le_self_add) _
    · exact hcross p q hp (lt_of_not_ge hq)
  · by_cases hq : (slabTime q : ℝ) ≤ b
    · rw [edist_comm, edist_comm p q]
      exact hcross q p hq (lt_of_not_ge hp)
    · dsimp only [glueFun]; simp only [hp, hq, ↓reduceDIte]
      have hdist : edist
          (slabMk (p : ParabolicSpaceTime E).space
            ⟨slabTime p, le_of_not_ge hp, (slabTime p).property.2⟩)
          (slabMk (q : ParabolicSpaceTime E).space
            ⟨slabTime q, le_of_not_ge hq, (slabTime q).property.2⟩)
          = edist p q := by
        conv_rhs => rw [← slabMk_space_slabTime p, ← slabMk_space_slabTime q]
        rw [edist_slabMk, edist_slabMk]
        simp only [Subtype.edist_eq]
      calc edist (f₂ _) (f₂ _) ≤ C₂ * edist _ _ ^ (α : ℝ) := hH₂ _ _
        _ = C₂ * edist p q ^ (α : ℝ) := by rw [hdist]
        _ ≤ ((C₁ + C₂ : ℝ≥0) : ℝ≥0∞) * edist p q ^ (α : ℝ) :=
            mul_le_mul_left (by exact_mod_cast le_add_self) _

/-- Glue two bounded parabolic Hölder fields on `[a, b]` and `[b, c]` that agree at `t = b`. -/
def glueHolder {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (f₁ : HolderSpace α (slab (E := E) a b) G) (f₂ : HolderSpace α (slab (E := E) b c) G)
    (hb : ∀ x : E, f₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      f₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) :
    HolderSpace α (slab (E := E) a c) G := by
  let g_bcf : slab (E := E) a c →ᵇ G :=
    BoundedContinuousFunction.ofNormedAddCommGroup (glueFun f₁ f₂)
      (continuous_glue_time hab hbc f₁.continuous f₂.continuous hb)
      (max ‖f₁.toBoundedContinuousFunction‖ ‖f₂.toBoundedContinuousFunction‖)
      fun p ↦ by
        dsimp only [glueFun]
        split_ifs
        · rw [← HolderSpace.toBoundedContinuousFunction_apply]
          exact (f₁.toBoundedContinuousFunction.norm_coe_le_norm _).trans (le_max_left _ _)
        · rw [← HolderSpace.toBoundedContinuousFunction_apply]
          exact (f₂.toBoundedContinuousFunction.norm_coe_le_norm _).trans (le_max_right _ _)
  have hmem : MemHolder α (g_bcf : slab (E := E) a c → G) :=
    (holderWith_glue hab hbc f₁ f₂ hb).memHolder
  exact HolderSpace.ofBoundedContinuousFunction g_bcf hmem

/-- Evaluating the glued Hölder map `glueHolder hab hbc f₁ f₂ hb` on the left subslab `[a, b]`
recovers `f₁`. -/
theorem glueHolder_apply_left {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (f₁ : HolderSpace α (slab (E := E) a b) G) (f₂ : HolderSpace α (slab (E := E) b c) G)
    (hb : ∀ x : E, f₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      f₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (x : E) (t : Icc a b) :
    glueHolder hab hbc f₁ f₂ hb (slabMk x ⟨t, t.property.1, t.property.2.trans hbc.le⟩) =
      f₁ (slabMk x t) := by
  dsimp only [glueHolder]
  refine (HolderSpace.ofBoundedContinuousFunction_apply _ _ _).trans ?_
  change glueFun f₁ f₂ (slabMk x ⟨t, t.property.1, t.property.2.trans hbc.le⟩) = f₁ (slabMk x t)
  simp [glueFun, slabTime_slabMk, t.property.2]

/-- Evaluating the glued Hölder map `glueHolder hab hbc f₁ f₂ hb` on the right subslab `[b, c]`
recovers `f₂`. -/
theorem glueHolder_apply_right {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (f₁ : HolderSpace α (slab (E := E) a b) G) (f₂ : HolderSpace α (slab (E := E) b c) G)
    (hb : ∀ x : E, f₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      f₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (x : E) (t : Icc b c) :
    glueHolder hab hbc f₁ f₂ hb (slabMk x ⟨t, hab.le.trans t.property.1, t.property.2⟩) =
      f₂ (slabMk x t) := by
  dsimp only [glueHolder]
  refine (HolderSpace.ofBoundedContinuousFunction_apply _ _ _).trans ?_
  change glueFun f₁ f₂ (slabMk x ⟨t, hab.le.trans t.property.1, t.property.2⟩) = f₂ (slabMk x t)
  dsimp only [glueFun]
  simp only [slabTime_slabMk, space_slabMk]
  by_cases hle : (t : ℝ) ≤ b
  · have ht : (t : ℝ) = b := le_antisymm hle t.property.1
    simp only [hle, ↓reduceDIte]
    have h1 : (⟨(t : ℝ), hab.le.trans t.property.1, hle⟩ : Icc a b) =
        ⟨b, right_mem_Icc.mpr hab.le⟩ := Subtype.ext ht
    have h2 : t = ⟨b, left_mem_Icc.mpr hbc.le⟩ := Subtype.ext ht
    rw [h1, h2, hb x]
  · simp [hle]

/-- The Hölder norm of `glueHolder hab hbc f₁ f₂ hb` on `[a, c]` is at most `‖f₁‖ + ‖f₂‖`. -/
theorem norm_glueHolder_le {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (f₁ : HolderSpace α (slab (E := E) a b) G) (f₂ : HolderSpace α (slab (E := E) b c) G)
    (hb : ∀ x : E, f₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      f₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) :
    ‖glueHolder hab hbc f₁ f₂ hb‖ ≤ ‖f₁‖ + ‖f₂‖ := by
  let g := glueHolder hab hbc f₁ f₂ hb
  have hg_eq : ∀ p : slab (E := E) a c, g p = glueFun f₁ f₂ p := fun p ↦ by
    dsimp only [g, glueHolder]
    exact HolderSpace.ofBoundedContinuousFunction_apply _ _ p
  have hsup : ‖g.toBoundedContinuousFunction‖ ≤
      ‖f₁.toBoundedContinuousFunction‖ + ‖f₂.toBoundedContinuousFunction‖ := by
    refine (BoundedContinuousFunction.norm_le (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      fun p ↦ ?_
    rw [HolderSpace.toBoundedContinuousFunction_apply, hg_eq p]
    dsimp only [glueFun]
    split_ifs
    · rw [← HolderSpace.toBoundedContinuousFunction_apply]
      exact (f₁.toBoundedContinuousFunction.norm_coe_le_norm _).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    · rw [← HolderSpace.toBoundedContinuousFunction_apply]
      exact (f₂.toBoundedContinuousFunction.norm_coe_le_norm _).trans
        (le_add_of_nonneg_left (norm_nonneg _))
  have hhol : (nnHolderNorm α (g.toBoundedContinuousFunction : _ → _) : ℝ) ≤
      (nnHolderNorm α (f₁.toBoundedContinuousFunction : _ → _) : ℝ) +
        (nnHolderNorm α (f₂.toBoundedContinuousFunction : _ → _) : ℝ) := by
    rw [HolderSpace.coe_toBoundedContinuousFunction, HolderSpace.coe_toBoundedContinuousFunction,
      HolderSpace.coe_toBoundedContinuousFunction]
    have hh : HolderWith
        (nnHolderNorm α (f₁ : slab (E := E) a b → G) +
          nnHolderNorm α (f₂ : slab (E := E) b c → G))
        α (g : slab (E := E) a c → G) := by
      intro p q
      rw [hg_eq p, hg_eq q]
      exact holderWith_glue hab hbc f₁ f₂ hb p q
    exact_mod_cast hh.nnholderNorm_le
  rw [HolderSpace.norm_def, HolderSpace.norm_def f₁, HolderSpace.norm_def f₂]
  linarith

end HolderGluing

section ParabolicC2Gluing

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Glue two `ParabolicC2HolderSpace` maps on `[a, b]` and `[b, c]` whose values and time
derivatives agree at `t = b`. -/
def glueParabolicC2 {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : ParabolicC2HolderSpace α E F hab) (u₂ : ParabolicC2HolderSpace α E F hbc)
    (hval : ∀ x : E, u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hdt : ∀ x : E, timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) :
    ParabolicC2HolderSpace α E F (hab.trans hbc) := by
  have hfx : ∀ x : E, spatialFDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      spatialFDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩) := fun x ↦ by
    rw [← u₁.fderiv_eq, ← u₂.fderiv_eq]
    exact congrArg (fun g : E → F ↦ fderiv ℝ g x) (funext hval)
  have hfxx : ∀ x : E, spatialSecondFDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      spatialSecondFDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩) := fun x ↦ by
    rw [← u₁.fderiv_spatialFDeriv_eq, ← u₂.fderiv_spatialFDeriv_eq]
    exact congrArg (fun g : E → (E →L[ℝ] F) ↦ fderiv ℝ g x) (funext hfx)
  let v_fun : slab (E := E) a c → F := glueFun (valueL u₁) (valueL u₂)
  let vx_fun : slab (E := E) a c → (E →L[ℝ] F) :=
    glueFun (spatialFDerivL u₁) (spatialFDerivL u₂)
  let v_bcf : slab (E := E) a c →ᵇ F :=
    BoundedContinuousFunction.ofNormedAddCommGroup v_fun
      (continuous_glue_time hab hbc (valueL u₁).continuous (valueL u₂).continuous hval)
      (max ‖valueL u₁‖ ‖valueL u₂‖) fun p ↦ by
        dsimp only [v_fun, glueFun]; split_ifs
        · exact ((valueL u₁).norm_coe_le_norm _).trans (le_max_left _ _)
        · exact ((valueL u₂).norm_coe_le_norm _).trans (le_max_right _ _)
  let vx_bcf : slab (E := E) a c →ᵇ (E →L[ℝ] F) :=
    BoundedContinuousFunction.ofNormedAddCommGroup vx_fun
      (continuous_glue_time hab hbc
        (spatialFDerivL u₁).continuous (spatialFDerivL u₂).continuous hfx)
      (max ‖spatialFDerivL u₁‖ ‖spatialFDerivL u₂‖) fun p ↦ by
        dsimp only [vx_fun, glueFun]; split_ifs
        · exact ((spatialFDerivL u₁).norm_coe_le_norm _).trans (le_max_left _ _)
        · exact ((spatialFDerivL u₂).norm_coe_le_norm _).trans (le_max_right _ _)
  let vxx_h := glueHolder hab hbc (spatialSecondFDerivL u₁) (spatialSecondFDerivL u₂) hfxx
  let vt_h := glueHolder hab hbc (timeDerivL u₁) (timeDerivL u₂) hdt
  refine ParabolicC2HolderSpace.mk v_bcf vx_bcf vxx_h vt_h ?_ ?_ ?_
  · intro t x
    by_cases ht : (t : ℝ) ≤ b
    · have h1 : (fun y ↦ v_bcf (slabMk y t)) = fun y ↦ u₁ (slabMk y ⟨t, t.property.1, ht⟩) :=
        funext fun y ↦ by
          change glueFun (valueL u₁) (valueL u₂) (slabMk y t) = _
          simp [glueFun, slabTime_slabMk, ht]
      have h2 : vx_bcf (slabMk x t) = spatialFDerivL u₁ (slabMk x ⟨t, t.property.1, ht⟩) := by
        change glueFun (spatialFDerivL u₁) (spatialFDerivL u₂) (slabMk x t) = _
        simp [glueFun, slabTime_slabMk, ht]
      rw [h1, h2]; exact u₁.hasSpatialFDerivAt ⟨t, t.property.1, ht⟩ x
    · have h1 : (fun y ↦ v_bcf (slabMk y t)) =
          fun y ↦ u₂ (slabMk y ⟨t, le_of_not_ge ht, t.property.2⟩) :=
        funext fun y ↦ by
          change glueFun (valueL u₁) (valueL u₂) (slabMk y t) = _
          simp [glueFun, slabTime_slabMk, ht]
      have h2 : vx_bcf (slabMk x t) =
          spatialFDerivL u₂ (slabMk x ⟨t, le_of_not_ge ht, t.property.2⟩) := by
        change glueFun (spatialFDerivL u₁) (spatialFDerivL u₂) (slabMk x t) = _
        simp [glueFun, slabTime_slabMk, ht]
      rw [h1, h2]; exact u₂.hasSpatialFDerivAt ⟨t, le_of_not_ge ht, t.property.2⟩ x
  · intro t x
    by_cases ht : (t : ℝ) ≤ b
    · have h1 : (fun y ↦ vx_bcf (slabMk y t)) =
          fun y ↦ spatialFDerivL u₁ (slabMk y ⟨t, t.property.1, ht⟩) :=
        funext fun y ↦ by
          change glueFun (spatialFDerivL u₁) (spatialFDerivL u₂) (slabMk y t) = _
          simp [glueFun, slabTime_slabMk, ht]
      have h2 : vxx_h (slabMk x t) = spatialSecondFDerivL u₁ (slabMk x ⟨t, t.property.1, ht⟩) :=
        glueHolder_apply_left hab hbc _ _ hfxx x ⟨t, t.property.1, ht⟩
      rw [h1, h2]; exact u₁.hasSpatialSecondFDerivAt ⟨t, t.property.1, ht⟩ x
    · have h1 : (fun y ↦ vx_bcf (slabMk y t)) =
          fun y ↦ spatialFDerivL u₂ (slabMk y ⟨t, le_of_not_ge ht, t.property.2⟩) :=
        funext fun y ↦ by
          change glueFun (spatialFDerivL u₁) (spatialFDerivL u₂) (slabMk y t) = _
          simp [glueFun, slabTime_slabMk, ht]
      have h2 : vxx_h (slabMk x t) =
          spatialSecondFDerivL u₂ (slabMk x ⟨t, le_of_not_ge ht, t.property.2⟩) :=
        glueHolder_apply_right hab hbc _ _ hfxx x ⟨t, le_of_not_ge ht, t.property.2⟩
      rw [h1, h2]; exact u₂.hasSpatialSecondFDerivAt ⟨t, le_of_not_ge ht, t.property.2⟩ x
  · intro x t
    have heq₁ : EqOn (timeExtension (hab.trans hbc).le v_bcf x) (timeExtension hab.le u₁ x)
        (Icc a b) := fun s hs ↦ by
      simp only [timeExtension_def, projIcc_of_mem (hab.trans hbc).le ⟨hs.1, hs.2.trans hbc.le⟩,
        projIcc_of_mem hab.le hs]
      change glueFun (valueL u₁) (valueL u₂) (slabMk x ⟨s, hs.1, hs.2.trans hbc.le⟩) = _
      simp [glueFun, slabTime_slabMk, hs.2]
    have heq₂ : EqOn (timeExtension (hab.trans hbc).le v_bcf x) (timeExtension hbc.le u₂ x)
        (Icc b c) := fun s hs ↦ by
      simp only [timeExtension_def, projIcc_of_mem (hab.trans hbc).le ⟨hab.le.trans hs.1, hs.2⟩,
        projIcc_of_mem hbc.le hs]
      change glueFun (valueL u₁) (valueL u₂) (slabMk x ⟨s, hab.le.trans hs.1, hs.2⟩) = _
      dsimp only [glueFun]
      simp only [slabTime_slabMk, space_slabMk]
      by_cases hsb : s ≤ b
      · have hsb_eq : s = b := le_antisymm hsb hs.1
        subst hsb_eq
        simp only [le_refl, ↓reduceDIte, valueL_apply]
        exact hval x
      · simp [hsb]
    rcases lt_trichotomy (t : ℝ) b with hlt | heq | hgt
    · have h1 := (u₁.hasTimeDerivWithinAt x ⟨t, t.property.1, hlt.le⟩).congr heq₁
        (heq₁ ⟨t.property.1, hlt.le⟩)
      have hmem : Icc a b ∈ 𝓝[Icc a c] (t : ℝ) := by
        refine mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hlt, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
      have h2 := h1.mono_of_mem_nhdsWithin hmem
      have hdt_eq : vt_h (slabMk x t) = timeDerivL u₁ (slabMk x ⟨t, t.property.1, hlt.le⟩) :=
        glueHolder_apply_left hab hbc _ _ hdt x ⟨t, t.property.1, hlt.le⟩
      rwa [hdt_eq]
    · have ht_eq : t = ⟨b, hab.le, hbc.le⟩ := Subtype.ext heq
      rw [ht_eq]
      have h1 := (u₁.hasTimeDerivWithinAt x ⟨b, right_mem_Icc.mpr hab.le⟩).congr heq₁
        (heq₁ (right_mem_Icc.mpr hab.le))
      have h2 := (u₂.hasTimeDerivWithinAt x ⟨b, left_mem_Icc.mpr hbc.le⟩).congr heq₂
        (heq₂ (left_mem_Icc.mpr hbc.le))
      rw [← hdt x] at h2
      have hdt_eq : vt_h (slabMk x ⟨b, hab.le, hbc.le⟩) =
          timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) :=
        glueHolder_apply_left hab hbc _ _ hdt x ⟨b, right_mem_Icc.mpr hab.le⟩
      rw [hdt_eq]
      change HasDerivWithinAt (timeExtension (hab.trans hbc).le v_bcf x) _ (Icc a c) b
      rw [← Icc_union_Icc_eq_Icc hab.le hbc.le]
      exact h1.union h2
    · have h1 := (u₂.hasTimeDerivWithinAt x ⟨t, hgt.le, t.property.2⟩).congr heq₂
        (heq₂ ⟨hgt.le, t.property.2⟩)
      have hmem : Icc b c ∈ 𝓝[Icc a c] (t : ℝ) := by
        refine mem_nhdsWithin.mpr ⟨Ioi b, isOpen_Ioi, hgt, fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩
      have h2 := h1.mono_of_mem_nhdsWithin hmem
      have hdt_eq : vt_h (slabMk x t) = timeDerivL u₂ (slabMk x ⟨t, hgt.le, t.property.2⟩) :=
        glueHolder_apply_right hab hbc _ _ hdt x ⟨t, hgt.le, t.property.2⟩
      rwa [hdt_eq]

/-- Evaluating the glued `ParabolicC2HolderSpace` map `glueParabolicC2 hab hbc u₁ u₂ hval hdt` on
the left subslab `[a, b]` recovers `u₁`. -/
theorem glueParabolicC2_apply_left {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : ParabolicC2HolderSpace α E F hab) (u₂ : ParabolicC2HolderSpace α E F hbc)
    (hval : ∀ x : E, u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hdt : ∀ x : E, timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (x : E) (t : Icc a b) :
    glueParabolicC2 hab hbc u₁ u₂ hval hdt (slabMk x ⟨t, t.property.1, t.property.2.trans hbc.le⟩) =
      u₁ (slabMk x t) := by
  dsimp only [glueParabolicC2]
  rw [← valueL_apply, valueL_mk]
  change glueFun (valueL u₁) (valueL u₂) (slabMk x ⟨t, t.property.1, t.property.2.trans hbc.le⟩) = _
  simp [glueFun, slabTime_slabMk, t.property.2]

/-- Evaluating the glued `ParabolicC2HolderSpace` map `glueParabolicC2 hab hbc u₁ u₂ hval hdt` on
the right subslab `[b, c]` recovers `u₂`. -/
theorem glueParabolicC2_apply_right {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : ParabolicC2HolderSpace α E F hab) (u₂ : ParabolicC2HolderSpace α E F hbc)
    (hval : ∀ x : E, u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hdt : ∀ x : E, timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (x : E) (t : Icc b c) :
    glueParabolicC2 hab hbc u₁ u₂ hval hdt (slabMk x ⟨t, hab.le.trans t.property.1, t.property.2⟩) =
      u₂ (slabMk x t) := by
  dsimp only [glueParabolicC2]
  rw [← valueL_apply, valueL_mk]
  change glueFun (valueL u₁) (valueL u₂) (slabMk x ⟨t, hab.le.trans t.property.1, t.property.2⟩) = _
  dsimp only [glueFun]
  simp only [slabTime_slabMk, space_slabMk]
  by_cases hle : (t : ℝ) ≤ b
  · have ht : (t : ℝ) = b := le_antisymm hle t.property.1
    simp only [hle, ↓reduceDIte, valueL_apply]
    have h1 : (⟨(t : ℝ), hab.le.trans t.property.1, hle⟩ : Icc a b) =
        ⟨b, right_mem_Icc.mpr hab.le⟩ := Subtype.ext ht
    have h2 : t = ⟨b, left_mem_Icc.mpr hbc.le⟩ := Subtype.ext ht
    rw [h1, h2, hval x]
  · simp [hle]

/-- The `ParabolicC2HolderSpace` norm of `glueParabolicC2 hab hbc u₁ u₂ hval hdt` on `[a, c]` is
at most `‖u₁‖ + ‖u₂‖`. -/
theorem norm_glueParabolicC2_le {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (u₁ : ParabolicC2HolderSpace α E F hab) (u₂ : ParabolicC2HolderSpace α E F hbc)
    (hval : ∀ x : E, u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩))
    (hdt : ∀ x : E, timeDerivL u₁ (slabMk x ⟨b, right_mem_Icc.mpr hab.le⟩) =
      timeDerivL u₂ (slabMk x ⟨b, left_mem_Icc.mpr hbc.le⟩)) :
    ‖glueParabolicC2 hab hbc u₁ u₂ hval hdt‖ ≤ ‖u₁‖ + ‖u₂‖ := by
  let w := glueParabolicC2 hab hbc u₁ u₂ hval hdt
  have h0 : ‖valueL w‖ ≤ ‖valueL u₁‖ + ‖valueL u₂‖ := by
    refine (BoundedContinuousFunction.norm_le (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      fun p ↦ ?_
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    by_cases ht : (t : ℝ) ≤ b
    · rw [valueL_apply, show w (slabMk x t) = u₁ (slabMk x ⟨t, t.property.1, ht⟩) from
          glueParabolicC2_apply_left hab hbc u₁ u₂ hval hdt x ⟨t, t.property.1, ht⟩]
      exact ((valueL u₁).norm_coe_le_norm _).trans (le_add_of_nonneg_right (norm_nonneg _))
    · rw [valueL_apply, show w (slabMk x t) = u₂ (slabMk x ⟨t, le_of_not_ge ht, t.property.2⟩) from
          glueParabolicC2_apply_right hab hbc u₁ u₂ hval hdt x ⟨t, le_of_not_ge ht, t.property.2⟩]
      exact ((valueL u₂).norm_coe_le_norm _).trans (le_add_of_nonneg_left (norm_nonneg _))
  have h1 : ‖spatialFDerivL w‖ ≤ ‖spatialFDerivL u₁‖ + ‖spatialFDerivL u₂‖ := by
    dsimp only [w, glueParabolicC2]
    rw [spatialFDerivL_mk]
    refine (BoundedContinuousFunction.norm_le (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      fun p ↦ ?_
    change ‖glueFun (spatialFDerivL u₁) (spatialFDerivL u₂) p‖ ≤ _
    dsimp only [glueFun]
    split_ifs
    · exact ((spatialFDerivL u₁).norm_coe_le_norm _).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    · exact ((spatialFDerivL u₂).norm_coe_le_norm _).trans
        (le_add_of_nonneg_left (norm_nonneg _))
  have h2 :
      ‖spatialSecondFDerivL w‖ ≤ ‖spatialSecondFDerivL u₁‖ + ‖spatialSecondFDerivL u₂‖ := by
    dsimp only [w, glueParabolicC2]
    rw [spatialSecondFDerivL_mk]
    exact norm_glueHolder_le hab hbc (spatialSecondFDerivL u₁) (spatialSecondFDerivL u₂) _
  have h3 : ‖timeDerivL w‖ ≤ ‖timeDerivL u₁‖ + ‖timeDerivL u₂‖ := by
    dsimp only [w, glueParabolicC2]
    rw [timeDerivL_mk]
    exact norm_glueHolder_le hab hbc (timeDerivL u₁) (timeDerivL u₂) hdt
  rw [norm_eq w, norm_eq u₁, norm_eq u₂]
  linarith

end ParabolicC2Gluing

end TimeGluing

/-! ### Time-independent lift and short-time trace-zero contraction -/

section ConstTimeAndTraceZero

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def constTimeAux {a b : ℝ} (hab : a < b) (u₀ : CkHolderSpace 2 α E F) :
    ParabolicC2HolderSpace α E F hab := by
  let v_bcf : slab (E := E) a b →ᵇ F :=
    (BoundedContinuousFunction.ofNormedAddCommGroup (u₀ : E → F) u₀.contDiff.continuous
      ‖u₀.iteratedFDeriv 0‖ u₀.norm_apply_le_iteratedFDeriv_zero).compContinuous
      ⟨fun p : slab (E := E) a b ↦ (p : ParabolicSpaceTime E).space,
        lipschitzWith_slabSpace.continuous⟩
  let vx_bcf : slab (E := E) a b →ᵇ (E →L[ℝ] F) :=
    (BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ u₀)
      (u₀.contDiff.continuous_fderiv (by decide))
      ‖u₀.iteratedFDeriv 1‖ u₀.norm_fderiv_le_iteratedFDeriv_one).compContinuous
      ⟨fun p : slab (E := E) a b ↦ (p : ParabolicSpaceTime E).space,
        lipschitzWith_slabSpace.continuous⟩
  let vxx_bcf : E →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ (fderiv ℝ u₀))
      (u₀.contDiff_fderiv.continuous_fderiv one_ne_zero)
      ‖u₀.iteratedFDeriv 2‖ u₀.norm_fderiv_fderiv_le_iteratedFDeriv_two
  have hvxx_mem : MemHolder α (vxx_bcf : E → (E →L[ℝ] E →L[ℝ] F)) :=
    u₀.holderWith_fderiv_fderiv.memHolder
  let vxx_space : HolderSpace α E (E →L[ℝ] E →L[ℝ] F) :=
    HolderSpace.ofBoundedContinuousFunction vxx_bcf hvxx_mem
  let vxx_h : HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] F) :=
    HolderSpace.compLipschitzL _ lipschitzWith_slabSpace vxx_space
  refine ParabolicC2HolderSpace.mk v_bcf vx_bcf vxx_h 0 ?_ ?_ ?_
  · intro t x
    have hv_eq : (fun y ↦ v_bcf (slabMk y t)) = (u₀ : E → F) := by
      funext y; simp [v_bcf]
    have hvx_eq : vx_bcf (slabMk x t) = fderiv ℝ u₀ x := by simp [vx_bcf]
    rw [hv_eq, hvx_eq]
    exact (u₀.contDiff.differentiable (by decide) x).hasFDerivAt
  · intro t x
    have hvx_eq : (fun y ↦ vx_bcf (slabMk y t)) = fderiv ℝ u₀ := by
      funext y; simp [vx_bcf]
    have hvxx_eq : vxx_h (slabMk x t) = fderiv ℝ (fderiv ℝ u₀) x := by
      dsimp only [vxx_h, vxx_space]
      rw [HolderSpace.compLipschitzL_apply, space_slabMk]
      exact HolderSpace.ofBoundedContinuousFunction_apply _ _ x
    rw [hvx_eq, hvxx_eq]
    exact (u₀.contDiff_fderiv.differentiable one_ne_zero x).hasFDerivAt
  · intro x t
    simpa [timeExtension_def, v_bcf] using
      hasDerivWithinAt_const (x := (t : ℝ)) (s := Icc a b) (c := u₀ x)

private lemma norm_constTimeAux_le {a b : ℝ} (hab : a < b) (u₀ : CkHolderSpace 2 α E F) :
    ‖constTimeAux hab u₀‖ ≤ 1 * ‖u₀‖ := by
  rw [one_mul]
  have h0 : ‖valueL (constTimeAux hab u₀)‖ ≤ ‖u₀.iteratedFDeriv 0‖ := by
    dsimp only [constTimeAux]; rw [valueL_mk]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦
      u₀.norm_apply_le_iteratedFDeriv_zero _
  have h1 : ‖spatialFDerivL (constTimeAux hab u₀)‖ ≤ ‖u₀.iteratedFDeriv 1‖ := by
    dsimp only [constTimeAux]; rw [spatialFDerivL_mk]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦
      u₀.norm_fderiv_le_iteratedFDeriv_one _
  have h2 : ‖spatialSecondFDerivL (constTimeAux hab u₀)‖ ≤
      ‖u₀.iteratedFDeriv 2‖ + nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 u₀) := by
    dsimp only [constTimeAux]; rw [spatialSecondFDerivL_mk]
    let vxx_bcf : E →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ (fderiv ℝ u₀))
        (u₀.contDiff_fderiv.continuous_fderiv one_ne_zero)
        ‖u₀.iteratedFDeriv 2‖ u₀.norm_fderiv_fderiv_le_iteratedFDeriv_two
    have hvxx_mem : MemHolder α (vxx_bcf : E → (E →L[ℝ] E →L[ℝ] F)) :=
      u₀.holderWith_fderiv_fderiv.memHolder
    have hcomp := (HolderSpace.compLipschitzL (α := α) (Y := E →L[ℝ] E →L[ℝ] F)
      _ (lipschitzWith_slabSpace (E := E) (a := a) (b := b))).le_of_opNorm_le
        (HolderSpace.norm_compLipschitzL_le_one lipschitzWith_slabSpace)
      (HolderSpace.ofBoundedContinuousFunction vxx_bcf hvxx_mem)
    refine hcomp.trans ?_
    rw [one_mul]
    have hvxx_eq : ∀ x : E,
        (HolderSpace.ofBoundedContinuousFunction vxx_bcf hvxx_mem :
          HolderSpace α E (E →L[ℝ] E →L[ℝ] F)) x = fderiv ℝ (fderiv ℝ u₀) x := fun x ↦
      HolderSpace.ofBoundedContinuousFunction_apply vxx_bcf hvxx_mem x
    exact HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg _)
      (fun x ↦ by rw [hvxx_eq x]; exact u₀.norm_fderiv_fderiv_le_iteratedFDeriv_two x)
      (fun x y ↦ by rw [hvxx_eq x, hvxx_eq y]; exact u₀.holderWith_fderiv_fderiv x y)
  have h3 : ‖timeDerivL (constTimeAux hab u₀)‖ = 0 := by
    dsimp only [constTimeAux]; rw [timeDerivL_mk, norm_zero]
  rw [norm_eq, h3, add_zero, u₀.norm_eq, Fin.sum_univ_three]
  linarith only [h0, h1, h2]

/-- Embedding a spatial `C^{2,α}` function as a time-independent parabolic map on `[a, b]`, with
operator norm at most `1`. -/
def constTimeParabolicC2 {a b : ℝ} (hab : a < b) :
    CkHolderSpace 2 α E F →L[ℝ] ParabolicC2HolderSpace α E F hab :=
  LinearMap.mkContinuous
    { toFun := constTimeAux hab
      map_add' u v := by ext p; simp [constTimeAux]
      map_smul' c u := by ext p; simp [constTimeAux] }
    1 (norm_constTimeAux_le hab)

private theorem constTimeParabolicC2_eq {a b : ℝ} (hab : a < b) (u₀ : CkHolderSpace 2 α E F) :
    constTimeParabolicC2 hab u₀ = constTimeAux hab u₀ := (rfl)

/-- Evaluating the constant-in-time lift `constTimeParabolicC2 hab u₀` at a slab point `p` yields
`u₀` at the spatial coordinate of `p`. -/
@[simp, grind =]
theorem constTimeParabolicC2_apply {a b : ℝ} (hab : a < b) (u₀ : CkHolderSpace 2 α E F)
    (p : slab (E := E) a b) :
    constTimeParabolicC2 hab u₀ p = u₀ (p : ParabolicSpaceTime E).space := by
  rw [constTimeParabolicC2_eq]; simp [constTimeAux]

/-- The constant-in-time embedding `constTimeParabolicC2 hab` has operator norm at most `1`. -/
theorem norm_constTimeParabolicC2_le_one {a b : ℝ} (hab : a < b) :
    ‖constTimeParabolicC2 (α := α) (E := E) (F := F) hab‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u₀ ↦ by
    rw [constTimeParabolicC2_eq]; exact norm_constTimeAux_le hab u₀

/-- The time derivative of the constant-in-time lift `constTimeParabolicC2 hab u₀` vanishes
identically. -/
@[simp, grind =]
theorem timeDerivL_constTimeParabolicC2 {a b : ℝ} (hab : a < b) (u₀ : CkHolderSpace 2 α E F) :
    timeDerivL (constTimeParabolicC2 hab u₀) = 0 := by
  rw [constTimeParabolicC2_eq]; simp [constTimeAux]

/-- Every spatial time slice of the constant-in-time lift `constTimeParabolicC2 hab u₀` recovers
`u₀`. -/
@[simp, grind =]
theorem spatialTrace_constTimeParabolicC2 {a b : ℝ} (hab : a < b) (u₀ : CkHolderSpace 2 α E F)
    (t : Icc a b) :
    spatialTraceL t (constTimeParabolicC2 hab u₀) = u₀ := by
  ext x; simp

/-- Mean-value bound on `[a, b]` for parabolic maps with zero initial trace. -/
theorem norm_valueL_le_of_trace_zero {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α E F hab)
    (hu0 : ∀ x : E, u (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩) = 0) :
    ‖valueL u‖ ≤ (b - a) * ‖u‖ := by
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (sub_nonneg.mpr hab.le)
    (norm_nonneg u))).mpr fun p ↦ ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  have hdiff : ∀ s ∈ Icc a b, DifferentiableWithinAt ℝ (timeExtension hab.le u x) (Icc a b) s :=
    fun s hs ↦ (u.hasTimeDerivWithinAt x ⟨s, hs⟩).differentiableWithinAt
  have hbd : ∀ s ∈ Icc a b, ‖derivWithin (timeExtension hab.le u x) (Icc a b) s‖ ≤ ‖u‖ :=
    fun s hs ↦ by
      rw [u.derivWithin_eq x ⟨s, hs⟩]
      exact ((timeDerivL u).norm_apply_le _).trans u.norm_timeDerivL_le
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le hdiff hbd
    (left_mem_Icc.mpr hab.le) t.property
  have hte_t : timeExtension hab.le u x (t : ℝ) = u (slabMk x t) :=
    timeExtension_of_mem hab.le u x t
  have hte_a : timeExtension hab.le u x a = u (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩) :=
    timeExtension_of_mem hab.le u x ⟨a, left_mem_Icc.mpr hab.le⟩
  rw [hte_t, hte_a, hu0 x, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr t.property.1)] at hmvt
  calc ‖valueL u (slabMk x t)‖ ≤ ‖u‖ * ((t : ℝ) - a) := hmvt
    _ ≤ ‖u‖ * (b - a) := mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 a) (norm_nonneg u)
    _ = (b - a) * ‖u‖ := mul_comm _ _

/-- Short-time `O((b - a)^{1/4})` lower-order contraction bound for trace-zero maps in
`ParabolicC2HolderSpace (1 / 2)`. -/
theorem norm_valueHolderL_add_norm_spatialFDerivHolderL_le_of_trace_zero {a b : ℝ} {hab : a < b}
    (hb : b - a ≤ 1) (u : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) E F hab)
    (hu0 : ∀ x : E, u (slabMk x ⟨a, left_mem_Icc.mpr hab.le⟩) = 0) :
    ‖valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u‖ +
        ‖spatialFDerivHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u‖ ≤
      24 * (b - a) ^ (1 / 4 : ℝ) * ‖u‖ := by
  let δ : ℝ := b - a
  have hδ_pos : 0 < δ := sub_pos.mpr hab
  have hδ_le : δ ≤ 1 := hb
  let ε : ℝ := δ ^ (1 / 2 : ℝ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hδ_pos _
  have hε_le : ε ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_le (by norm_num)
  have h1 := norm_valueHolderL_add_norm_spatialFDerivHolderL_le
    (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u hε_pos hε_le
  have hv := norm_valueL_le_of_trace_zero u hu0
  have hp1 : ε ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) = δ ^ (1 / 4 : ℝ) := by
    dsimp only [ε]; rw [← Real.rpow_mul hδ_pos.le]; congr 1; norm_num
  have hp2 : ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * δ = δ ^ (1 / 4 : ℝ) := by
    dsimp only [ε]
    rw [← Real.rpow_mul hδ_pos.le, ← Real.rpow_add_one hδ_pos.ne']
    congr 1; norm_num
  have hmul : 17 * ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * ‖valueL u‖ ≤
      17 * δ ^ (1 / 4 : ℝ) * ‖u‖ := by
    calc 17 * ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * ‖valueL u‖
        ≤ 17 * ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * (δ * ‖u‖) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = 17 * (ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * δ) * ‖u‖ := by ring
      _ = 17 * δ ^ (1 / 4 : ℝ) * ‖u‖ := by rw [hp2]
  rw [hp1] at h1
  linarith

end ConstTimeAndTraceZero

/-! ### Uniformly bounded shifted traveling-wave initial data -/

section WaveInitialDatum

/-- Every shifted planar traveling wave `x ↦ φ (axialCoord x + s)` lies in `CkHolderSpace 2 (1/2)`
with norm bounded independently of `s` and vanishing lateral normal derivative everywhere. -/
theorem exists_waveInitialDatum_bound {n : ℕ} (hn : 2 ≤ n) {f φ : ℝ → ℝ} {θ c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c) :
    ∃ M_φ : ℝ, 0 ≤ M_φ ∧ ∀ s : ℝ,
      ∃ u₀ : CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ,
        ‖u₀‖ ≤ M_φ ∧
        (∀ x : EuclideanSpace ℝ (Fin n), u₀ x = φ (axialCoord x + s)) ∧
        (∀ (x : EuclideanSpace ℝ (Fin n)) (ν' : EuclideanSpace ℝ (Fin (n - 1))),
          inner ℝ (gradient u₀ x) (cylLiftNormal ν') = 0) := by
  have hn0 : 0 < n := by omega
  obtain ⟨-, -, -, -, hφ_Ioo, -, -, -⟩ := isPosInvadingBistableWave_iff.mp hφ
  obtain ⟨hφ_c2, ⟨M₁, hM₁_pos, hφ'_bdd⟩, ⟨M₂, hM₂_pos, hφ''_bdd⟩, ⟨L₂, hφ''_lip⟩, -⟩ :=
    wave_regularity_and_tail_bounds hf hφ
  let H₂ : ℝ≥0 := max L₂ ⟨2 * M₂, by positivity⟩
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn0⟩
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]; exact PiLp.norm_apply_le x ⟨0, hn0⟩
  have hφ''_hol : HolderWith H₂ (1 / 2 : ℝ≥0) (deriv (deriv φ)) := by
    refine holderWith_of_dist_le fun a b ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    by_cases h1 : |a - b| ≤ 1
    · have hlip : |deriv (deriv φ) a - deriv (deriv φ) b| ≤ (L₂ : ℝ) * |a - b| := by
        simpa [Real.dist_eq] using hφ''_lip.dist_le_mul a b
      have hpow : |a - b| ≤ |a - b| ^ ((1 / 2 : ℝ≥0) : ℝ) := by
        by_cases h0 : |a - b| = 0
        · simp [h0]
        · have hpos : 0 < |a - b| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
          simpa using Real.rpow_le_rpow_of_exponent_ge hpos h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hL2 : (L₂ : ℝ) ≤ H₂ := by exact_mod_cast le_max_left L₂ _
      calc |deriv (deriv φ) a - deriv (deriv φ) b|
          ≤ (L₂ : ℝ) * |a - b| := hlip
        _ ≤ (H₂ : ℝ) * |a - b| ^ ((1 / 2 : ℝ≥0) : ℝ) :=
            mul_le_mul hL2 hpow (abs_nonneg _) H₂.coe_nonneg
    · push Not at h1
      have hpow : 1 ≤ |a - b| ^ ((1 / 2 : ℝ≥0) : ℝ) :=
        Real.one_le_rpow h1.le (by positivity)
      have hM2 : 2 * M₂ ≤ (H₂ : ℝ) := by
        exact_mod_cast le_max_right L₂ ⟨2 * M₂, by positivity⟩
      have htri : |deriv (deriv φ) a - deriv (deriv φ) b| ≤ 2 * M₂ := by
        calc |deriv (deriv φ) a - deriv (deriv φ) b|
            ≤ |deriv (deriv φ) a| + |deriv (deriv φ) b| := abs_sub _ _
          _ ≤ M₂ + M₂ := add_le_add (hφ''_bdd a) (hφ''_bdd b)
          _ = 2 * M₂ := by ring
      nlinarith [H₂.coe_nonneg]
  refine ⟨1 + M₁ + M₂ + (H₂ : ℝ), by positivity, fun s ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ (L x + s)
  have hg_c2 : ContDiff ℝ 2 g := hφ_c2.comp (L.contDiff.add contDiff_const)
  have hg_fd : ∀ x, HasFDerivAt g (deriv φ (L x + s) • L) x := fun x ↦ by
    have hin : HasFDerivAt (fun y ↦ L y + s) L x := by
      simpa using (L.hasFDerivAt (x := x)).add_const s
    exact ((hφ_c2.differentiable (by decide) (L x + s)).hasDerivAt.comp_hasFDerivAt x hin)
  have hg_fd2 : ∀ x, HasFDerivAt (fderiv ℝ g) ((deriv (deriv φ) (L x + s) • L).smulRight L) x :=
    fun x ↦ by
      have hfd_eq : fderiv ℝ g = fun y ↦ deriv φ (L y + s) • L := funext fun y ↦ (hg_fd y).fderiv
      rw [hfd_eq]
      have hin : HasFDerivAt (fun y ↦ L y + s) L x := by
        simpa using (L.hasFDerivAt (x := x)).add_const s
      have hdφ : Differentiable ℝ (deriv φ) :=
        ((contDiff_succ_iff_deriv.mp
          (hφ_c2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) φ)).2.2).differentiable one_ne_zero
      exact ((hdφ (L x + s)).hasDerivAt.comp_hasFDerivAt x hin).smul_const L
  have hb0 : ∀ x, ‖iteratedFDeriv ℝ 0 g x‖ ≤ 1 := fun x ↦ by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hφ_Ioo _).1]
    exact (hφ_Ioo _).2.le
  have hb1 : ∀ x, ‖iteratedFDeriv ℝ 1 g x‖ ≤ M₁ := fun x ↦ by
    rw [norm_iteratedFDeriv_one, (hg_fd x).fderiv, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hφ'_bdd _).1]
    exact (mul_le_of_le_one_right (hφ'_bdd _).1.le hL_norm).trans (hφ'_bdd _).2
  have hb2 : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ M₂ := fun x ↦ by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, (hg_fd2 x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hM₂_pos.le fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul]
    have hLv : |L v| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using L.le_of_opNorm_le hL_norm v
    have hLw : |L w| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using L.le_of_opNorm_le hL_norm w
    have h1 : |deriv (deriv φ) (L x + s)| * |L v| ≤ M₂ * ‖v‖ :=
      mul_le_mul (hφ''_bdd _) hLv (abs_nonneg _) hM₂_pos.le
    exact mul_le_mul h1 hLw (abs_nonneg _) (by positivity)
  have hh2 : HolderWith H₂ (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 g) := by
    refine holderWith_of_dist_le fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hnorm_eq : ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ =
        ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖ := by
      have h1 : fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y =
          continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
            (iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y) := by
        rw [map_sub, continuousMultilinearCurryFin2_iteratedFDeriv_two,
          continuousMultilinearCurryFin2_iteratedFDeriv_two]
      rw [h1, LinearIsometryEquiv.norm_map]
    rw [hnorm_eq, (hg_fd2 x).fderiv, (hg_fd2 y).fderiv]
    have hsub : ((deriv (deriv φ) (L x + s) • L).smulRight L) -
        ((deriv (deriv φ) (L y + s) • L).smulRight L) =
        (((deriv (deriv φ) (L x + s) - deriv (deriv φ) (L y + s)) • L).smulRight L) := by
      ext v w; simp [sub_mul]
    rw [hsub]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul]
    have hdiff : |deriv (deriv φ) (L x + s) - deriv (deriv φ) (L y + s)| ≤
        (H₂ : ℝ) * ‖x - y‖ ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      have hh := hφ''_hol.dist_le (L x + s) (L y + s)
      rw [Real.dist_eq, Real.dist_eq] at hh
      have hLx : |L x + s - (L y + s)| ≤ ‖x - y‖ := by
        rw [show L x + s - (L y + s) = L (x - y) by rw [map_sub]; ring]
        simpa [Real.norm_eq_abs] using L.le_of_opNorm_le hL_norm (x - y)
      exact hh.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hLx (by positivity)) H₂.coe_nonneg)
    have hLv : |L v| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using L.le_of_opNorm_le hL_norm v
    have hLw : |L w| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using L.le_of_opNorm_le hL_norm w
    have h1 : |deriv (deriv φ) (L x + s) - deriv (deriv φ) (L y + s)| * |L v| ≤
        (H₂ : ℝ) * ‖x - y‖ ^ ((1 / 2 : ℝ≥0) : ℝ) * ‖v‖ :=
      mul_le_mul hdiff hLv (abs_nonneg _) (by positivity)
    exact mul_le_mul h1 hLw (abs_nonneg _) (by positivity)
  have hbdd : ∀ i ≤ 2, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ C := by
    intro i hi
    interval_cases i
    · exact ⟨1, hb0⟩
    · exact ⟨M₁, hb1⟩
    · exact ⟨M₂, hb2⟩
  refine ⟨CkHolderSpace.ofContDiff g hg_c2 hbdd hh2.memHolder, ?_, ?_, ?_⟩
  · have hcoe : (CkHolderSpace.ofContDiff g hg_c2 hbdd hh2.memHolder :
        EuclideanSpace ℝ (Fin n) → ℝ) = g :=
      CkHolderSpace.coe_ofContDiff g hg_c2 hbdd hh2.memHolder
    rw [(CkHolderSpace.ofContDiff g hg_c2 hbdd hh2.memHolder).norm_eq, Fin.sum_univ_three]
    have h0 : ‖(CkHolderSpace.ofContDiff g hg_c2 hbdd hh2.memHolder).iteratedFDeriv 0‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ by
        rw [← (CkHolderSpace.ofContDiff g hg_c2 hbdd hh2.memHolder).iteratedFDeriv_eq, hcoe]
        exact hb0 x
    have h1 : ‖(CkHolderSpace.ofContDiff g hg_c2 hbdd hh2.memHolder).iteratedFDeriv 1‖ ≤ M₁ :=
      (BoundedContinuousFunction.norm_le hM₁_pos.le).mpr fun x ↦ by
        rw [← (CkHolderSpace.ofContDiff g hg_c2 hbdd hh2.memHolder).iteratedFDeriv_eq, hcoe]
        exact hb1 x
    have h2 : ‖(CkHolderSpace.ofContDiff g hg_c2 hbdd hh2.memHolder).iteratedFDeriv 2‖ ≤ M₂ :=
      (BoundedContinuousFunction.norm_le hM₂_pos.le).mpr fun x ↦ by
        rw [← (CkHolderSpace.ofContDiff g hg_c2 hbdd hh2.memHolder).iteratedFDeriv_eq, hcoe]
        exact hb2 x
    have h3 : (nnHolderNorm (1 / 2 : ℝ≥0)
        (_root_.iteratedFDeriv ℝ 2 (CkHolderSpace.ofContDiff g hg_c2 hbdd hh2.memHolder)) : ℝ) ≤
        H₂ := by
      rw [hcoe]; exact_mod_cast hh2.nnholderNorm_le
    linarith only [h0, h1, h2, h3]
  · intro x
    have hcoe : (CkHolderSpace.ofContDiff g hg_c2 hbdd hh2.memHolder :
        EuclideanSpace ℝ (Fin n) → ℝ) = g :=
      CkHolderSpace.coe_ofContDiff g hg_c2 hbdd hh2.memHolder
    rw [hcoe]; dsimp only [g, L]; rw [axialCoord_of_pos hn0]; rfl
  · intro x ν'
    have hcoe : (CkHolderSpace.ofContDiff g hg_c2 hbdd hh2.memHolder :
        EuclideanSpace ℝ (Fin n) → ℝ) = g :=
      CkHolderSpace.coe_ofContDiff g hg_c2 hbdd hh2.memHolder
    rw [hcoe, gradient, InnerProductSpace.toDual_symm_apply, (hg_fd x).fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, L]
    have h0 : EuclideanSpace.proj ⟨0, hn0⟩ (cylLiftNormal ν') = 0 := by
      change (cylLiftNormal ν') ⟨0, hn0⟩ = 0
      rw [← axialCoord_of_pos hn0, axialCoord_cylLiftNormal]
    simp [h0]

end WaveInitialDatum

/-! ### Closedness of bounded balls under uniform `C⁰`-Cauchy convergence -/

section UniformBallCompactness

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma norm_le_of_tendsto_parabolicC2 {a b : ℝ} {hab : a < b}
    {u : ℕ → ParabolicC2HolderSpace α E F hab} {M : ℝ} (hM : ∀ j, ‖u j‖ ≤ M)
    {u_lim : ParabolicC2HolderSpace α E F hab}
    (hv : Tendsto (fun j ↦ valueL (u j)) atTop (𝓝 (valueL u_lim)))
    (hvx : Tendsto (fun j ↦ spatialFDerivL (u j)) atTop (𝓝 (spatialFDerivL u_lim)))
    (hvxx : Tendsto (fun j ↦ (spatialSecondFDerivL (u j)).toBoundedContinuousFunction) atTop
      (𝓝 (spatialSecondFDerivL u_lim).toBoundedContinuousFunction))
    (hvt : Tendsto (fun j ↦ (timeDerivL (u j)).toBoundedContinuousFunction) atTop
      (𝓝 (timeDerivL u_lim).toBoundedContinuousFunction)) :
    ‖u_lim‖ ≤ M := by
  let v := valueL u_lim
  let vx := spatialFDerivL u_lim
  let vxx := (spatialSecondFDerivL u_lim).toBoundedContinuousFunction
  let vt := (timeDerivL u_lim).toBoundedContinuousFunction
  let S0 : ℝ := ‖v‖ + ‖vx‖ + ‖vxx‖ + ‖vt‖
  have hpair : ∀ (p q p' q' : slab (E := E) a b),
      dist (vxx p) (vxx q) / dist p q ^ (α : ℝ) +
        dist (vt p') (vt q') / dist p' q' ^ (α : ℝ) ≤ M - S0 := by
    intro p q p' q'
    have hq1 : Tendsto (fun j ↦
        dist ((spatialSecondFDerivL (u j)).toBoundedContinuousFunction p)
          ((spatialSecondFDerivL (u j)).toBoundedContinuousFunction q) / dist p q ^ (α : ℝ))
        atTop (𝓝 (dist (vxx p) (vxx q) / dist p q ^ (α : ℝ))) :=
      (((((BoundedContinuousFunction.evalCLM ℝ p).continuous.tendsto vxx).comp hvxx).dist
        (((BoundedContinuousFunction.evalCLM ℝ q).continuous.tendsto vxx).comp hvxx)).div_const _)
    have hq2 : Tendsto (fun j ↦
        dist ((timeDerivL (u j)).toBoundedContinuousFunction p')
          ((timeDerivL (u j)).toBoundedContinuousFunction q') / dist p' q' ^ (α : ℝ))
        atTop (𝓝 (dist (vt p') (vt q') / dist p' q' ^ (α : ℝ))) :=
      (((((BoundedContinuousFunction.evalCLM ℝ p').continuous.tendsto vt).comp hvt).dist
        (((BoundedContinuousFunction.evalCLM ℝ q').continuous.tendsto vt).comp hvt)).div_const _)
    have ht_sum := ((((hv.norm.add hvx.norm).add hvxx.norm).add hvt.norm).add hq1).add hq2
    have hle_M : S0 + dist (vxx p) (vxx q) / dist p q ^ (α : ℝ) +
        dist (vt p') (vt q') / dist p' q' ^ (α : ℝ) ≤ M := by
      refine le_of_tendsto ht_sum (Eventually.of_forall fun j ↦ ?_)
      have hd1 : dist ((spatialSecondFDerivL (u j)).toBoundedContinuousFunction p)
          ((spatialSecondFDerivL (u j)).toBoundedContinuousFunction q) / dist p q ^ (α : ℝ) ≤
          nnHolderNorm α ((spatialSecondFDerivL (u j)).toBoundedContinuousFunction : _ → _) := by
        by_cases hpq : p = q
        · subst hpq; rw [dist_self, zero_div]; exact NNReal.coe_nonneg _
        · rw [div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hpq) _)]
          rw [HolderSpace.toBoundedContinuousFunction_apply,
            HolderSpace.toBoundedContinuousFunction_apply,
            HolderSpace.coe_toBoundedContinuousFunction]
          exact (spatialSecondFDerivL (u j)).holderWith.dist_le p q
      have hd2 : dist ((timeDerivL (u j)).toBoundedContinuousFunction p')
          ((timeDerivL (u j)).toBoundedContinuousFunction q') / dist p' q' ^ (α : ℝ) ≤
          nnHolderNorm α ((timeDerivL (u j)).toBoundedContinuousFunction : _ → _) := by
        by_cases hpq : p' = q'
        · subst hpq; rw [dist_self, zero_div]; exact NNReal.coe_nonneg _
        · rw [div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hpq) _)]
          rw [HolderSpace.toBoundedContinuousFunction_apply,
            HolderSpace.toBoundedContinuousFunction_apply,
            HolderSpace.coe_toBoundedContinuousFunction]
          exact (timeDerivL (u j)).holderWith.dist_le p' q'
      have hju : ‖valueL (u j)‖ + ‖spatialFDerivL (u j)‖ +
          (‖(spatialSecondFDerivL (u j)).toBoundedContinuousFunction‖ +
            nnHolderNorm α ((spatialSecondFDerivL (u j)).toBoundedContinuousFunction : _ → _)) +
          (‖(timeDerivL (u j)).toBoundedContinuousFunction‖ +
            nnHolderNorm α ((timeDerivL (u j)).toBoundedContinuousFunction : _ → _)) ≤ M := by
        rw [← ParabolicC2HolderSpace.norm_def (u j)]
        exact hM j
      linarith only [hju, hd1, hd2]
    linarith only [hle_M]
  have h1_le : ∀ p' q' : slab (E := E) a b,
      (nnHolderNorm α (vxx : slab (E := E) a b → _) : ℝ) +
        dist (vt p') (vt q') / dist p' q' ^ (α : ℝ) ≤ M - S0 := by
    intro p' q'
    let r : ℝ := M - S0 - dist (vt p') (vt q') / dist p' q' ^ (α : ℝ)
    have hr_nn : 0 ≤ r := by
      let p₀ : slab (E := E) a b := slabMk 0 ⟨a, left_mem_Icc.mpr hab.le⟩
      have h0 := hpair p₀ p₀ p' q'
      rw [dist_self, zero_div, zero_add] at h0; linarith only [h0]
    have hh : HolderWith ⟨r, hr_nn⟩ α (vxx : slab (E := E) a b → _) := by
      refine holderWith_of_dist_le fun p q ↦ ?_
      by_cases hpq : p = q
      · subst hpq; rw [dist_self]; exact mul_nonneg hr_nn (by positivity)
      · have h0 := hpair p q p' q'
        have hdiv : dist (vxx p) (vxx q) / dist p q ^ (α : ℝ) ≤ r := by linarith only [h0]
        exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hpq) _)).mp hdiv
    have hnn : (nnHolderNorm α (vxx : slab (E := E) a b → _) : ℝ) ≤ r := by
      exact_mod_cast hh.nnholderNorm_le
    linarith only [hnn]
  let r₂ : ℝ := M - S0 - nnHolderNorm α (vxx : slab (E := E) a b → _)
  have hr₂_nn : 0 ≤ r₂ := by
    let p₀ : slab (E := E) a b := slabMk 0 ⟨a, left_mem_Icc.mpr hab.le⟩
    have h0 := h1_le p₀ p₀
    rw [dist_self, zero_div, add_zero] at h0; linarith only [h0]
  have hht : HolderWith ⟨r₂, hr₂_nn⟩ α (vt : slab (E := E) a b → _) := by
    refine holderWith_of_dist_le fun p' q' ↦ ?_
    by_cases hpq : p' = q'
    · subst hpq; rw [dist_self]; exact mul_nonneg hr₂_nn (by positivity)
    · have h0 := h1_le p' q'
      have hdiv : dist (vt p') (vt q') / dist p' q' ^ (α : ℝ) ≤ r₂ := by linarith only [h0]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hpq) _)).mp hdiv
  have hnn₂ : (nnHolderNorm α (vt : slab (E := E) a b → _) : ℝ) ≤ r₂ := by
    exact_mod_cast hht.nnholderNorm_le
  rw [ParabolicC2HolderSpace.norm_def u_lim]
  linarith only [hnn₂]

/-- If a sequence in `ParabolicC2HolderSpace α E F hab` (`0 < α`, `F` complete) is uniformly
bounded in norm by `M` and uniformly `C⁰`-Cauchy, then all four fields converge uniformly to an
element `u_lim : ParabolicC2HolderSpace α E F hab` with `‖u_lim‖ ≤ M`. -/
theorem exists_parabolicC2_limit_of_uniform_bounded [CompleteSpace F] (hα : 0 < α)
    {a b : ℝ} {hab : a < b} {u : ℕ → ParabolicC2HolderSpace α E F hab} {M : ℝ}
    (hM : ∀ j, ‖u j‖ ≤ M) (hcauchy : CauchySeq fun j ↦ valueL (u j)) :
    ∃ u_lim : ParabolicC2HolderSpace α E F hab,
      ‖u_lim‖ ≤ M ∧
      Tendsto (fun j ↦ valueL (u j)) atTop (𝓝 (valueL u_lim)) ∧
      Tendsto (fun j ↦ spatialFDerivL (u j)) atTop (𝓝 (spatialFDerivL u_lim)) ∧
      Tendsto (fun j ↦ (spatialSecondFDerivL (u j)).toBoundedContinuousFunction) atTop
        (𝓝 (spatialSecondFDerivL u_lim).toBoundedContinuousFunction) ∧
      Tendsto (fun j ↦ (timeDerivL (u j)).toBoundedContinuousFunction) atTop
        (𝓝 (timeDerivL u_lim).toBoundedContinuousFunction) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (u 0)).trans (hM 0)
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα
  have hdiff_le : ∀ i j, ‖u i - u j‖ ≤ 2 * M := fun i j ↦ by
    rw [norm_eq (u i - u j), map_sub, map_sub, map_sub, map_sub]
    have hi := hM i; rw [norm_eq (u i)] at hi
    have hj := hM j; rw [norm_eq (u j)] at hj
    have h0 := norm_sub_le (valueL (u i)) (valueL (u j))
    have h1 := norm_sub_le (spatialFDerivL (u i)) (spatialFDerivL (u j))
    have h2 := norm_sub_le (spatialSecondFDerivL (u i)) (spatialSecondFDerivL (u j))
    have h3 := norm_sub_le (timeDerivL (u i)) (timeDerivL (u j))
    linarith only [hi, hj, h0, h1, h2, h3]
  -- 1. Uniform Cauchy for `spatialSecondFDerivL`.
  have hc2 : CauchySeq fun j ↦ (spatialSecondFDerivL (u j)).toBoundedContinuousFunction := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    let ε : ℝ := (δ / (8 * (2 * M + 1))) ^ ((α : ℝ)⁻¹)
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
    have hε_pow : 4 * M * ε ^ (α : ℝ) < δ / 2 := by
      have h1 : ε ^ (α : ℝ) = δ / (8 * (2 * M + 1)) := by
        dsimp only [ε]; exact Real.rpow_inv_rpow (by positivity) hα_pos.ne'
      rw [h1]
      have hden : 0 < 8 * (2 * M + 1) := by positivity
      rw [← mul_div_assoc, div_lt_iff₀ hden]; nlinarith only [hδ, hM_nn]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy (δ * ε ^ 2 / 64) (by positivity)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm, ← HolderSpace.toBoundedContinuousFunction_sub, ← map_sub]
    have hint := norm_toBoundedContinuousFunction_spatialSecondFDerivL_le (u i - u j) hε_pos
    have hsem : (nnHolderNorm α
        ((spatialSecondFDerivL (u i - u j)).toBoundedContinuousFunction : _ → _) : ℝ) ≤ 2 * M :=
      ((spatialSecondFDerivL (u i - u j)).nnHolderNorm_le).trans
        ((u i - u j).norm_spatialSecondFDerivL_le.trans (hdiff_le i j))
    have hval : ‖valueL (u i - u j)‖ < δ * ε ^ 2 / 64 := by
      simpa [dist_eq_norm, map_sub] using hN i hi j hj
    have ht1 : 32 * ‖valueL (u i - u j)‖ / ε ^ 2 < δ / 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hε_pos)]; linarith only [hval]
    have ht2 : 2 * (nnHolderNorm α
        ((spatialSecondFDerivL (u i - u j)).toBoundedContinuousFunction : _ → _) : ℝ) *
        ε ^ (α : ℝ) ≤ 4 * M * ε ^ (α : ℝ) := by
      have hpow_nn : 0 ≤ ε ^ (α : ℝ) := by positivity
      nlinarith only [hsem, hpow_nn]
    linarith only [hint, ht1, ht2, hε_pow]
  -- 2. Uniform Cauchy for `timeDerivL`.
  have hct : CauchySeq fun j ↦ (timeDerivL (u j)).toBoundedContinuousFunction := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    let ε : ℝ := min (Real.sqrt ((b - a) / 2)) ((δ / (4 * (2 * M + 1))) ^ ((α : ℝ)⁻¹))
    have hε_pos : 0 < ε := lt_min (Real.sqrt_pos.mpr (half_pos (sub_pos.mpr hab)))
      (Real.rpow_pos_of_pos (by positivity) _)
    have hεab : 2 * ε ^ 2 ≤ b - a := by
      have h1 : ε ^ 2 ≤ (Real.sqrt ((b - a) / 2)) ^ 2 := by
        gcongr; exact min_le_left _ _
      rw [Real.sq_sqrt (half_pos (sub_pos.mpr hab)).le] at h1; linarith only [h1]
    have hε_pow : 2 * M * ε ^ (α : ℝ) < δ / 2 := by
      have h1 : ε ^ (α : ℝ) ≤ ((δ / (4 * (2 * M + 1))) ^ ((α : ℝ)⁻¹)) ^ (α : ℝ) :=
        Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hα_pos.le
      rw [Real.rpow_inv_rpow (by positivity) hα_pos.ne'] at h1
      have h2 : 2 * M * (δ / (4 * (2 * M + 1))) < δ / 2 := by
        have hden : 0 < 4 * (2 * M + 1) := by positivity
        rw [← mul_div_assoc, div_lt_iff₀ hden]; nlinarith only [hδ, hM_nn]
      nlinarith only [h1, h2, hM_nn]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy (δ * ε ^ 2 / 4) (by positivity)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm, ← HolderSpace.toBoundedContinuousFunction_sub, ← map_sub]
    have hint := norm_toBoundedContinuousFunction_timeDerivL_le (u i - u j) hε_pos hεab
    have hsem : (nnHolderNorm α
        ((timeDerivL (u i - u j)).toBoundedContinuousFunction : _ → _) : ℝ) ≤ 2 * M :=
      ((timeDerivL (u i - u j)).nnHolderNorm_le).trans
        ((u i - u j).norm_timeDerivL_le.trans (hdiff_le i j))
    have hval : ‖valueL (u i - u j)‖ < δ * ε ^ 2 / 4 := by
      simpa [dist_eq_norm, map_sub] using hN i hi j hj
    have ht1 : 2 * ‖valueL (u i - u j)‖ / ε ^ 2 < δ / 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hε_pos)]; linarith only [hval]
    have ht2 : (nnHolderNorm α
        ((timeDerivL (u i - u j)).toBoundedContinuousFunction : _ → _) : ℝ) * ε ^ (α : ℝ) ≤
        2 * M * ε ^ (α : ℝ) := by
      have hpow_nn : 0 ≤ ε ^ (α : ℝ) := by positivity
      nlinarith only [hsem, hpow_nn]
    linarith only [hint, ht1, ht2, hε_pow]
  -- 3. Uniform Cauchy for `spatialFDerivL`.
  have hc1 : CauchySeq fun j ↦ spatialFDerivL (u j) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    let ε : ℝ := δ / (4 * (2 * M + 1))
    have hε_pos : 0 < ε := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy (δ * ε / 4) (by positivity)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have hint := norm_spatialFDerivL_le (u i - u j) hε_pos
    have h2 : ‖(spatialSecondFDerivL (u i - u j)).toBoundedContinuousFunction‖ ≤ 2 * M :=
      ((spatialSecondFDerivL (u i - u j)).norm_toBoundedContinuousFunction_le).trans
        ((u i - u j).norm_spatialSecondFDerivL_le.trans (hdiff_le i j))
    have hval : ‖valueL (u i - u j)‖ < δ * ε / 4 := by
      simpa [dist_eq_norm, map_sub] using hN i hi j hj
    have ht1 : 2 * ‖valueL (u i - u j)‖ / ε < δ / 2 := by
      rw [div_lt_iff₀ hε_pos]; linarith only [hval]
    have ht2 : ‖(spatialSecondFDerivL (u i - u j)).toBoundedContinuousFunction‖ * ε < δ / 2 := by
      have hden : 0 < 4 * (2 * M + 1) := by positivity
      calc ‖(spatialSecondFDerivL (u i - u j)).toBoundedContinuousFunction‖ * ε
          ≤ 2 * M * ε := mul_le_mul_of_nonneg_right h2 hε_pos.le
        _ < δ / 2 := by
            dsimp only [ε]; rw [← mul_div_assoc, div_lt_iff₀ hden]; nlinarith only [hδ, hM_nn]
    linarith only [hint, ht1, ht2]
  -- 4. Extract uniform limits of all four fields.
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨vx, hvx⟩ := cauchySeq_tendsto_of_complete hc1
  obtain ⟨vxx, hvxx⟩ := cauchySeq_tendsto_of_complete hc2
  obtain ⟨vt, hvt⟩ := cauchySeq_tendsto_of_complete hct
  -- 5. Closedness of derivative graphs gives all three derivative identities.
  have hdx : ∀ (t : Icc a b) (x : E), HasFDerivAt (fun y ↦ v (slabMk y t)) (vx (slabMk x t)) x :=
    fun t ↦ (isClosed_setOf_hasFDerivAt_spatialSlice t).mem_of_tendsto (hv.prodMk_nhds hvx)
      (Eventually.of_forall fun j x ↦ (u j).hasSpatialFDerivAt t x)
  have hdxx : ∀ (t : Icc a b) (x : E),
      HasFDerivAt (fun y ↦ vx (slabMk y t)) (vxx (slabMk x t)) x := fun t ↦
    (isClosed_setOf_hasFDerivAt_spatialSlice t).mem_of_tendsto (hvx.prodMk_nhds hvxx)
      (Eventually.of_forall fun j x ↦ by
        simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
          (u j).hasSpatialSecondFDerivAt t x)
  have hdt : ∀ (x : E) (t : Icc a b),
      HasDerivWithinAt (timeExtension hab.le v x) (vt (slabMk x t)) (Icc a b) t := fun x ↦ by
    have htend : Tendsto
        (fun j ↦ ((valueL (u j)).compContinuous (timeSlice x),
          (timeDerivL (u j)).toBoundedContinuousFunction.compContinuous (timeSlice x)))
        atTop (𝓝 (v.compContinuous (timeSlice x), vt.compContinuous (timeSlice x))) :=
      (((BoundedContinuousFunction.continuous_compContinuous (timeSlice x)).tendsto v).comp hv
        ).prodMk_nhds
        (((BoundedContinuousFunction.continuous_compContinuous (timeSlice x)).tendsto vt).comp hvt)
    have hmem := (isClosed_setOf_hasDerivWithinAt_Icc (F := F) hab).mem_of_tendsto htend
      (Eventually.of_forall fun j t ↦ by
        simpa only [BoundedContinuousFunction.compContinuous_apply, timeSlice_apply,
          HolderSpace.toBoundedContinuousFunction_apply, valueL_apply, timeExtension_def] using
          (u j).hasTimeDerivWithinAt x t)
    intro t
    simpa only [BoundedContinuousFunction.compContinuous_apply, timeSlice_apply,
      timeExtension_def] using hmem t
  -- 6. Joint seminorm/norm bound `≤ M` via pointwise limits of difference quotients.
  have hM_nnreal : HolderWith ⟨M, hM_nn⟩ α (vxx : slab (E := E) a b → _) := by
    intro p q
    have hp : Tendsto (fun j ↦ (spatialSecondFDerivL (u j)).toBoundedContinuousFunction p) atTop
        (𝓝 (vxx p)) := ((BoundedContinuousFunction.evalCLM ℝ p).continuous.tendsto vxx).comp hvxx
    have hq : Tendsto (fun j ↦ (spatialSecondFDerivL (u j)).toBoundedContinuousFunction q) atTop
        (𝓝 (vxx q)) := ((BoundedContinuousFunction.evalCLM ℝ q).continuous.tendsto vxx).comp hvxx
    refine le_of_tendsto (hp.edist hq) (Eventually.of_forall fun j ↦ ?_)
    have hsem : nnHolderNorm α (spatialSecondFDerivL (u j) : slab (E := E) a b → _) ≤
        ⟨M, hM_nn⟩ := by
      rw [← HolderSpace.coe_toBoundedContinuousFunction]
      exact_mod_cast ((spatialSecondFDerivL (u j)).nnHolderNorm_le).trans
        ((u j).norm_spatialSecondFDerivL_le.trans (hM j))
    rw [HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_apply]
    exact ((spatialSecondFDerivL (u j)).holderWith p q).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.mpr hsem) _)
  have hMt_nnreal : HolderWith ⟨M, hM_nn⟩ α (vt : slab (E := E) a b → _) := by
    intro p q
    have hp : Tendsto (fun j ↦ (timeDerivL (u j)).toBoundedContinuousFunction p) atTop
        (𝓝 (vt p)) := ((BoundedContinuousFunction.evalCLM ℝ p).continuous.tendsto vt).comp hvt
    have hq : Tendsto (fun j ↦ (timeDerivL (u j)).toBoundedContinuousFunction q) atTop
        (𝓝 (vt q)) := ((BoundedContinuousFunction.evalCLM ℝ q).continuous.tendsto vt).comp hvt
    refine le_of_tendsto (hp.edist hq) (Eventually.of_forall fun j ↦ ?_)
    have hsem : nnHolderNorm α (timeDerivL (u j) : slab (E := E) a b → _) ≤ ⟨M, hM_nn⟩ := by
      rw [← HolderSpace.coe_toBoundedContinuousFunction]
      exact_mod_cast ((timeDerivL (u j)).nnHolderNorm_le).trans
        ((u j).norm_timeDerivL_le.trans (hM j))
    rw [HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_apply]
    exact ((timeDerivL (u j)).holderWith p q).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.mpr hsem) _)
  let u_lim : ParabolicC2HolderSpace α E F hab :=
    ParabolicC2HolderSpace.mk v vx
      (HolderSpace.ofBoundedContinuousFunction vxx hM_nnreal.memHolder)
      (HolderSpace.ofBoundedContinuousFunction vt hMt_nnreal.memHolder)
      hdx
      (fun t x ↦ by simpa only [HolderSpace.ofBoundedContinuousFunction_apply] using hdxx t x)
      (fun x t ↦ by simpa only [HolderSpace.ofBoundedContinuousFunction_apply] using hdt x t)
  have hv_lim : valueL u_lim = v := valueL_mk _ _ _ _ _ _ _
  have hvx_lim : spatialFDerivL u_lim = vx := spatialFDerivL_mk _ _ _ _ _ _ _
  have hvxx_lim : (spatialSecondFDerivL u_lim).toBoundedContinuousFunction = vxx := by
    dsimp only [u_lim]
    rw [spatialSecondFDerivL_mk,
      HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
  have hvt_lim : (timeDerivL u_lim).toBoundedContinuousFunction = vt := by
    dsimp only [u_lim]
    rw [timeDerivL_mk, HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
  have hv' : Tendsto (fun j ↦ valueL (u j)) atTop (𝓝 (valueL u_lim)) := hv_lim ▸ hv
  have hvx' : Tendsto (fun j ↦ spatialFDerivL (u j)) atTop (𝓝 (spatialFDerivL u_lim)) :=
    hvx_lim ▸ hvx
  have hvxx' : Tendsto (fun j ↦ (spatialSecondFDerivL (u j)).toBoundedContinuousFunction) atTop
      (𝓝 (spatialSecondFDerivL u_lim).toBoundedContinuousFunction) := hvxx_lim ▸ hvxx
  have hvt' : Tendsto (fun j ↦ (timeDerivL (u j)).toBoundedContinuousFunction) atTop
      (𝓝 (timeDerivL u_lim).toBoundedContinuousFunction) := hvt_lim ▸ hvt
  exact ⟨u_lim, norm_le_of_tendsto_parabolicC2 hM hv' hvx' hvxx' hvt', hv', hvx', hvxx', hvt'⟩

end UniformBallCompactness

end TauCeti.PDE

end
