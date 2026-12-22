/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Time-Delayed Multiagent Consensus: Configuration Diameters and Directional Trapping

Foundational definitions and directional trapping estimates for time-delayed convex-averaging
multiagent systems over finite agent ensembles `ι` and real inner product spaces `E`:

1. **Configuration diameter and consensus**: pairwise configuration diameter
   `PaperLib.Dynamics.configDiam`,
   attainment and boundedness characterizations, shift compatibility, continuity, and the asymptotic
   consensus predicate `PaperLib.Dynamics.ConvergesToConsensus` with exponential-decay
   sufficient criterion.
2. **Window directional extrema and window diameters**: directional interval extrema
   `PaperLib.Dynamics.windowProjMax` and `PaperLib.Dynamics.windowProjMin` over `[T - τ, T]`,
   and historical
   spatiotemporal window diameters `PaperLib.Dynamics.windowDiam` over `[nτ - τ, nτ]`,
   guarded against
   empty or unbounded interval degeneracies by `0 ≤ τ` and `ContinuousOn`.
3. **Delayed convex-averaging trajectories and directional trapping**: the delayed averaging
   predicate `PaperLib.Dynamics.IsDelayedAveragingOn`, time-monotonicity and time-shift invariance,
   the forward-in-time directional trapping principle
   `PaperLib.Dynamics.IsDelayedAveragingOn.inner_le_windowProjMax`
   and its symmetric lower bound, window-diameter and configuration-diameter dominance,
   antitonicity of `windowDiam`, ball trapping around any center, and ball trapping under
   bounded external leader couplings `PaperLib.Dynamics.norm_sub_center_le_of_external_coupling`.

## Main declarations

* `PaperLib.Dynamics.configDiam`, `PaperLib.Dynamics.configDiam_def`,
  `PaperLib.Dynamics.configDiam_nonneg`,
  `PaperLib.Dynamics.norm_sub_le_configDiam`, `PaperLib.Dynamics.configDiam_le_iff`,
  `PaperLib.Dynamics.exists_pair_norm_sub_eq_configDiam`, `PaperLib.Dynamics.configDiam_const`,
  `PaperLib.Dynamics.configDiam_comp_add_right`, `PaperLib.Dynamics.continuousOn_configDiam`.
* `PaperLib.Dynamics.ConvergesToConsensus`, `PaperLib.Dynamics.convergesToConsensus_def`,
  `PaperLib.Dynamics.convergesToConsensus_iff`,
  `PaperLib.Dynamics.convergesToConsensus_of_le_mul_exp`.
* `PaperLib.Dynamics.windowProjMax`, `PaperLib.Dynamics.windowProjMin`,
  `PaperLib.Dynamics.windowProjMax_def`,
  `PaperLib.Dynamics.windowProjMin_def`, `PaperLib.Dynamics.windowProjMax_neg`,
  `PaperLib.Dynamics.windowProjMin_neg`,
  `PaperLib.Dynamics.inner_le_windowProjMax_of_mem`,
  `PaperLib.Dynamics.windowProjMin_le_inner_of_mem`,
  `PaperLib.Dynamics.windowProjMin_le_windowProjMax`, `PaperLib.Dynamics.windowProjMax_le_iff`,
  `PaperLib.Dynamics.le_windowProjMin_iff`.
* `PaperLib.Dynamics.windowDiam`, `PaperLib.Dynamics.windowDiam_def`,
  `PaperLib.Dynamics.windowDiam_zero`,
  `PaperLib.Dynamics.windowDiam_delay_zero`, `PaperLib.Dynamics.windowDiam_nonneg`,
  `PaperLib.Dynamics.norm_sub_le_windowDiam_of_mem`, `PaperLib.Dynamics.windowDiam_le_iff`,
  `PaperLib.Dynamics.configDiam_le_windowDiam_of_mem`,
  `PaperLib.Dynamics.windowProjMax_sub_windowProjMin_le_windowDiam`.
* `PaperLib.Dynamics.IsDelayedAveragingOn`, `PaperLib.Dynamics.IsDelayedAveragingOn.mono_time`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.shift`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.inner_le_windowProjMax`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.windowProjMin_le_inner`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.norm_sub_le_windowDiam`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.configDiam_le_windowDiam`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.windowDiam_succ_le`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.antitone_windowDiam`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.norm_sub_center_le`,
  `PaperLib.Dynamics.IsDelayedAveragingOn.norm_le`,
  `PaperLib.Dynamics.norm_sub_center_le_of_external_coupling`.

## References

* Chiara Cicolani, Badis Ouahab, Cristina Pignotti, *Opinion dynamics under common influencer
  assumption or leadership control*, arXiv:2407.16901 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped RealInnerProductSpace Topology Pointwise

namespace PaperLib.Dynamics

/-! ### Configuration diameter and consensus -/

section ConfigDiam

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : Type*} [SeminormedAddCommGroup E]

/-- Maximum pairwise distance $\max_{i, j \in \iota} \|z_i(t) - z_j(t)\|$ across a finite
nonempty ensemble at time $t$. -/
@[expose] noncomputable def configDiam (z : ι → ℝ → E) (t : ℝ) : ℝ :=
  (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun p ↦ ‖z p.1 t - z p.2 t‖

/-- Definitional equality for `PaperLib.Dynamics.configDiam`. -/
theorem configDiam_def (z : ι → ℝ → E) (t : ℝ) :
    configDiam z t =
      (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun p ↦ ‖z p.1 t - z p.2 t‖ := rfl

/-- Every pairwise distance is bounded above by the configuration diameter. -/
theorem norm_sub_le_configDiam (z : ι → ℝ → E) (t : ℝ) (i j : ι) :
    ‖z i t - z j t‖ ≤ configDiam z t := by
  rw [configDiam_def]
  have hmem : (i, j) ∈ Finset.univ ×ˢ Finset.univ :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
  exact Finset.le_sup' (fun p : ι × ι ↦ ‖z p.1 t - z p.2 t‖) hmem

/-- The configuration diameter is always nonnegative. -/
@[simp, grind .]
theorem configDiam_nonneg (z : ι → ℝ → E) (t : ℝ) : 0 ≤ configDiam z t := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (norm_nonneg (z i t - z i t)).trans (norm_sub_le_configDiam z t i i)

/-- The configuration diameter is at most `C` iff every pairwise distance is at most `C`. -/
@[grind =]
theorem configDiam_le_iff {z : ι → ℝ → E} {t C : ℝ} :
    configDiam z t ≤ C ↔ ∀ i j : ι, ‖z i t - z j t‖ ≤ C := by
  rw [configDiam_def, Finset.sup'_le_iff]
  simp

/-- The configuration diameter is attained by some pair of agents `(i, j)`. -/
theorem exists_pair_norm_sub_eq_configDiam (z : ι → ℝ → E) (t : ℝ) :
    ∃ i j : ι, ‖z i t - z j t‖ = configDiam z t := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty.product Finset.univ_nonempty) (fun p : ι × ι ↦ ‖z p.1 t - z p.2 t‖)
  exact ⟨p.1, p.2, hp.symm⟩

/-- An agent-independent trajectory has zero configuration diameter. -/
@[simp]
theorem configDiam_const (f : ℝ → E) (t : ℝ) : configDiam (fun _ : ι ↦ f) t = 0 :=
  le_antisymm (configDiam_le_iff.mpr fun _ _ ↦ by simp) (configDiam_nonneg _ t)

/-- Time translation commutes with `PaperLib.Dynamics.configDiam`. -/
theorem configDiam_comp_add_right (z : ι → ℝ → E) (T s : ℝ) :
    configDiam (fun i t ↦ z i (T + t)) s = configDiam z (T + s) := rfl

/-- If every agent trajectory is continuous on `s`, then `configDiam z` is continuous on `s`. -/
theorem continuousOn_configDiam {z : ι → ℝ → E} {s : Set ℝ}
    (hz : ∀ i, ContinuousOn (z i) s) : ContinuousOn (configDiam z) s :=
  ContinuousOn.finset_sup'_apply (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun p _ ↦ ((hz p.1).sub (hz p.2)).norm

/-- Asymptotic consensus: the configuration diameter `configDiam z t` tends to `0` as `t → ∞`. -/
@[expose] def ConvergesToConsensus (z : ι → ℝ → E) : Prop :=
  Filter.Tendsto (configDiam z) Filter.atTop (𝓝 0)

/-- Definitional equality for `PaperLib.Dynamics.ConvergesToConsensus`. -/
theorem convergesToConsensus_def (z : ι → ℝ → E) :
    ConvergesToConsensus z = Filter.Tendsto (configDiam z) Filter.atTop (𝓝 0) := rfl

/-- Characterization of `PaperLib.Dynamics.ConvergesToConsensus`. -/
@[simp, grind =]
theorem convergesToConsensus_iff {z : ι → ℝ → E} :
    ConvergesToConsensus z ↔ Filter.Tendsto (configDiam z) Filter.atTop (𝓝 0) := Iff.rfl

/-- An exponential tail bound `configDiam z t ≤ C * exp (-γ * (t - t₁))` with `0 < γ` implies
asymptotic consensus. -/
theorem convergesToConsensus_of_le_mul_exp {z : ι → ℝ → E} {C γ t₀ t₁ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ t ≥ t₀, configDiam z t ≤ C * Real.exp (-γ * (t - t₁))) :
    ConvergesToConsensus z := by
  have hlin : Tendsto (fun t : ℝ ↦ -γ * (t - t₁)) atTop atBot := by
    have hsub : Tendsto (fun t : ℝ ↦ t - t₁) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-t₁) tendsto_id
    have hpos : Tendsto (fun t : ℝ ↦ γ * (t - t₁)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hγ hsub
    simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hpos
  have hexp : Tendsto (fun t : ℝ ↦ C * Real.exp (-γ * (t - t₁))) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun t ↦ configDiam_nonneg z t)
    ((eventually_ge_atTop t₀).mono fun t ht ↦ hbound t ht)

end ConfigDiam

/-! ### Window directional extrema and window diameters -/

section WindowProj

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximum directional projection
$\max_{j \in \iota} \sup_{s \in [T - \tau, T]} \langle z_j(s), v \rangle$
over the window $[T - \tau, T]$. -/
@[expose] noncomputable def windowProjMax (z : ι → ℝ → E) (τ : ℝ) (v : E) (T : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun j ↦ sSup ((fun s ↦ ⟪z j s, v⟫) '' Set.Icc (T - τ) T)

/-- Minimum directional projection
$\min_{j \in \iota} \inf_{s \in [T - \tau, T]} \langle z_j(s), v \rangle$
over the window $[T - \tau, T]$. -/
@[expose] noncomputable def windowProjMin (z : ι → ℝ → E) (τ : ℝ) (v : E) (T : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    fun j ↦ sInf ((fun s ↦ ⟪z j s, v⟫) '' Set.Icc (T - τ) T)

/-- Definitional equality for `PaperLib.Dynamics.windowProjMax`. -/
theorem windowProjMax_def (z : ι → ℝ → E) (τ : ℝ) (v : E) (T : ℝ) :
    windowProjMax z τ v T =
      Finset.univ.sup' Finset.univ_nonempty
        fun j ↦ sSup ((fun s ↦ ⟪z j s, v⟫) '' Set.Icc (T - τ) T) := rfl

/-- Definitional equality for `PaperLib.Dynamics.windowProjMin`. -/
theorem windowProjMin_def (z : ι → ℝ → E) (τ : ℝ) (v : E) (T : ℝ) :
    windowProjMin z τ v T =
      Finset.univ.inf' Finset.univ_nonempty
        fun j ↦ sInf ((fun s ↦ ⟪z j s, v⟫) '' Set.Icc (T - τ) T) := rfl

/-- Negating the direction swaps `PaperLib.Dynamics.windowProjMax` and `-Dynamics.windowProjMin`. -/
theorem windowProjMax_neg (z : ι → ℝ → E) (τ : ℝ) (v : E) (T : ℝ) :
    windowProjMax z τ (-v) T = -windowProjMin z τ v T := by
  have hitem : ∀ j : ι,
      sSup ((fun s ↦ ⟪z j s, -v⟫) '' Set.Icc (T - τ) T) =
        -sInf ((fun s ↦ ⟪z j s, v⟫) '' Set.Icc (T - τ) T) := by
    intro j
    have himg : ((fun s ↦ ⟪z j s, -v⟫) '' Set.Icc (T - τ) T) =
        -((fun s ↦ ⟪z j s, v⟫) '' Set.Icc (T - τ) T) := by
      ext r
      simp [inner_neg_right, Set.mem_neg, neg_eq_iff_eq_neg]
    rw [himg, Real.sSup_neg]
  rw [windowProjMax_def, windowProjMin_def]
  simp_rw [hitem]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun j _ ↦ neg_le_neg ?_
    exact Finset.inf'_le (fun k ↦ sInf ((fun s ↦ ⟪z k s, v⟫) '' Set.Icc (T - τ) T))
      (Finset.mem_univ j)
  · rw [neg_le]
    refine Finset.le_inf' (Finset.univ_nonempty (α := ι))
        (fun k : ι ↦ sInf ((fun s ↦ ⟪z k s, v⟫) '' Set.Icc (T - τ) T)) fun j _ ↦ ?_
    rw [neg_le]
    exact Finset.le_sup' (fun k ↦ -sInf ((fun s ↦ ⟪z k s, v⟫) '' Set.Icc (T - τ) T))
      (Finset.mem_univ j)

/-- Negating the direction swaps `PaperLib.Dynamics.windowProjMin` and `-Dynamics.windowProjMax`. -/
theorem windowProjMin_neg (z : ι → ℝ → E) (τ : ℝ) (v : E) (T : ℝ) :
    windowProjMin z τ (-v) T = -windowProjMax z τ v T := by
  have h := windowProjMax_neg z τ (-v) T
  rw [neg_neg] at h
  linarith

omit [Fintype ι] [Nonempty ι] in
private lemma bddAbove_inner_image_Icc {z : ι → ℝ → E} {τ T : ℝ}
    (hz : ∀ j, ContinuousOn (z j) (Set.Icc (T - τ) T)) (v : E) (j : ι) :
    BddAbove ((fun s ↦ ⟪z j s, v⟫) '' Set.Icc (T - τ) T) :=
  isCompact_Icc.bddAbove_image ((hz j).inner continuousOn_const)

omit [Fintype ι] [Nonempty ι] in
private lemma bddBelow_inner_image_Icc {z : ι → ℝ → E} {τ T : ℝ}
    (hz : ∀ j, ContinuousOn (z j) (Set.Icc (T - τ) T)) (v : E) (j : ι) :
    BddBelow ((fun s ↦ ⟪z j s, v⟫) '' Set.Icc (T - τ) T) :=
  isCompact_Icc.bddBelow_image ((hz j).inner continuousOn_const)

/-- For any agent `j` and time `s ∈ [T - τ, T]`, `⟪z j s, v⟫ ≤ windowProjMax z τ v T`. -/
theorem inner_le_windowProjMax_of_mem {z : ι → ℝ → E} {τ T : ℝ}
    (hz : ∀ j, ContinuousOn (z j) (Set.Icc (T - τ) T)) (v : E) (j : ι) {s : ℝ}
    (hs : s ∈ Set.Icc (T - τ) T) : ⟪z j s, v⟫ ≤ windowProjMax z τ v T := by
  have hle : ⟪z j s, v⟫ ≤ sSup ((fun s ↦ ⟪z j s, v⟫) '' Set.Icc (T - τ) T) :=
    le_csSup (bddAbove_inner_image_Icc hz v j) ⟨s, hs, rfl⟩
  rw [windowProjMax_def]
  exact hle.trans (Finset.le_sup' (fun k ↦ sSup ((fun s ↦ ⟪z k s, v⟫) '' Set.Icc (T - τ) T))
    (Finset.mem_univ j))

/-- For any agent `j` and time `s ∈ [T - τ, T]`, `windowProjMin z τ v T ≤ ⟪z j s, v⟫`. -/
theorem windowProjMin_le_inner_of_mem {z : ι → ℝ → E} {τ T : ℝ}
    (hz : ∀ j, ContinuousOn (z j) (Set.Icc (T - τ) T)) (v : E) (j : ι) {s : ℝ}
    (hs : s ∈ Set.Icc (T - τ) T) : windowProjMin z τ v T ≤ ⟪z j s, v⟫ := by
  have hle : sInf ((fun s ↦ ⟪z j s, v⟫) '' Set.Icc (T - τ) T) ≤ ⟪z j s, v⟫ :=
    csInf_le (bddBelow_inner_image_Icc hz v j) ⟨s, hs, rfl⟩
  rw [windowProjMin_def]
  exact (Finset.inf'_le (fun k ↦ sInf ((fun s ↦ ⟪z k s, v⟫) '' Set.Icc (T - τ) T))
    (Finset.mem_univ j)).trans hle

/-- Over a nonempty window `0 ≤ τ`, `windowProjMin z τ v T ≤ windowProjMax z τ v T`. -/
theorem windowProjMin_le_windowProjMax {z : ι → ℝ → E} {τ T : ℝ} (hτ : 0 ≤ τ)
    (hz : ∀ j, ContinuousOn (z j) (Set.Icc (T - τ) T)) (v : E) :
    windowProjMin z τ v T ≤ windowProjMax z τ v T := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hT : T ∈ Set.Icc (T - τ) T := ⟨sub_le_self T hτ, le_rfl⟩
  exact (windowProjMin_le_inner_of_mem hz v j hT).trans (inner_le_windowProjMax_of_mem hz v j hT)

/-- Upper-bound characterization for `PaperLib.Dynamics.windowProjMax` when `0 ≤ τ` and
trajectories are
continuous on `[T - τ, T]`. -/
theorem windowProjMax_le_iff {z : ι → ℝ → E} {τ T : ℝ} (hτ : 0 ≤ τ)
    (hz : ∀ j, ContinuousOn (z j) (Set.Icc (T - τ) T)) {v : E} {C : ℝ} :
    windowProjMax z τ v T ≤ C ↔ ∀ j : ι, ∀ s ∈ Set.Icc (T - τ) T, ⟪z j s, v⟫ ≤ C := by
  refine ⟨fun h j s hs ↦ (inner_le_windowProjMax_of_mem hz v j hs).trans h, fun h ↦ ?_⟩
  rw [windowProjMax_def]
  refine Finset.sup'_le _ _ fun j _ ↦ csSup_le ?_ ?_
  · exact ⟨⟪z j T, v⟫, T, ⟨sub_le_self T hτ, le_rfl⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact h j s hs

/-- Lower-bound characterization for `PaperLib.Dynamics.windowProjMin` when `0 ≤ τ` and
trajectories are
continuous on `[T - τ, T]`. -/
theorem le_windowProjMin_iff {z : ι → ℝ → E} {τ T : ℝ} (hτ : 0 ≤ τ)
    (hz : ∀ j, ContinuousOn (z j) (Set.Icc (T - τ) T)) {v : E} {C : ℝ} :
    C ≤ windowProjMin z τ v T ↔ ∀ j : ι, ∀ s ∈ Set.Icc (T - τ) T, C ≤ ⟪z j s, v⟫ := by
  refine ⟨fun h j s hs ↦ h.trans (windowProjMin_le_inner_of_mem hz v j hs), fun h ↦ ?_⟩
  rw [windowProjMin_def]
  refine Finset.le_inf' _ _ fun j _ ↦ le_csInf ?_ ?_
  · exact ⟨⟪z j T, v⟫, T, ⟨sub_le_self T hτ, le_rfl⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact h j s hs

end WindowProj

section WindowDiam

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : Type*} [SeminormedAddCommGroup E]

/-- Spatiotemporal window diameter
$\max_{i, j \in \iota} \sup_{s, t \in [n\tau - \tau, n\tau]} \|z_i(s) - z_j(t)\|$ on the
$n$-th delay window $[n\tau - \tau, n\tau]$. -/
@[expose] noncomputable def windowDiam (z : ι → ℝ → E) (τ : ℝ) (n : ℕ) : ℝ :=
  (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun p ↦ sSup ((fun q : ℝ × ℝ ↦ ‖z p.1 q.1 - z p.2 q.2‖) ''
      (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ) ×ˢ Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)))

/-- Definitional equality for `PaperLib.Dynamics.windowDiam`. -/
theorem windowDiam_def (z : ι → ℝ → E) (τ : ℝ) (n : ℕ) :
    windowDiam z τ n =
      (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun p ↦ sSup ((fun q : ℝ × ℝ ↦ ‖z p.1 q.1 - z p.2 q.2‖) ''
          (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ) ×ˢ
            Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ))) := rfl

/-- At `n = 0`, `PaperLib.Dynamics.windowDiam` measures the spatiotemporal diameter over
`[-τ, 0]`. -/
theorem windowDiam_zero (z : ι → ℝ → E) (τ : ℝ) :
    windowDiam z τ 0 =
      (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun p ↦ sSup ((fun q : ℝ × ℝ ↦ ‖z p.1 q.1 - z p.2 q.2‖) ''
          (Set.Icc (-τ) 0 ×ˢ Set.Icc (-τ) 0)) := by
  simp [windowDiam_def]

/-- When the delay `τ = 0`, `PaperLib.Dynamics.windowDiam z 0 n` reduces to `configDiam z 0`. -/
theorem windowDiam_delay_zero (z : ι → ℝ → E) (n : ℕ) :
    windowDiam z 0 n = configDiam z 0 := by
  simp only [windowDiam_def, configDiam_def, mul_zero, sub_zero, Set.Icc_self,
    Set.singleton_prod, Set.image_singleton, csSup_singleton]

/-- The window diameter is always nonnegative. -/
@[simp, grind .]
theorem windowDiam_nonneg (z : ι → ℝ → E) (τ : ℝ) (n : ℕ) : 0 ≤ windowDiam z τ n := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hs : 0 ≤ sSup ((fun q : ℝ × ℝ ↦ ‖z i q.1 - z i q.2‖) ''
      (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ) ×ˢ
        Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ))) := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨_, _, rfl⟩
    exact norm_nonneg _
  rw [windowDiam_def]
  have hmem : (i, i) ∈ Finset.univ ×ˢ Finset.univ :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ i⟩
  exact hs.trans (Finset.le_sup'
    (fun p : ι × ι ↦ sSup ((fun q : ℝ × ℝ ↦ ‖z p.1 q.1 - z p.2 q.2‖) ''
      (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ) ×ˢ
        Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)))) hmem)

omit [Fintype ι] [Nonempty ι] in
private lemma bddAbove_norm_sub_image_Icc {z : ι → ℝ → E} {τ : ℝ} {n : ℕ}
    (hz : ∀ j, ContinuousOn (z j) (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ))) (p : ι × ι) :
    BddAbove ((fun q : ℝ × ℝ ↦ ‖z p.1 q.1 - z p.2 q.2‖) ''
      (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ) ×ˢ
        Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ))) := by
  let I : Set ℝ := Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)
  have hcomp : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  have hcont1 : ContinuousOn (fun q : ℝ × ℝ ↦ z p.1 q.1) (I ×ˢ I) :=
    (hz p.1).comp continuousOn_fst fun q hq ↦ hq.1
  have hcont2 : ContinuousOn (fun q : ℝ × ℝ ↦ z p.2 q.2) (I ×ˢ I) :=
    (hz p.2).comp continuousOn_snd fun q hq ↦ hq.2
  exact hcomp.bddAbove_image (hcont1.sub hcont2).norm

/-- Any pair of states in the window `[nτ - τ, nτ]` has distance at most `windowDiam z τ n`. -/
theorem norm_sub_le_windowDiam_of_mem {z : ι → ℝ → E} {τ : ℝ} {n : ℕ}
    (hz : ∀ j, ContinuousOn (z j) (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)))
    (i j : ι) {s t : ℝ} (hs : s ∈ Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ))
    (ht : t ∈ Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)) :
    ‖z i s - z j t‖ ≤ windowDiam z τ n := by
  have hle : ‖z i s - z j t‖ ≤ sSup ((fun q : ℝ × ℝ ↦ ‖z i q.1 - z j q.2‖) ''
      (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ) ×ˢ
        Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ))) :=
    le_csSup (bddAbove_norm_sub_image_Icc hz (i, j)) ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  rw [windowDiam_def]
  have hmem : (i, j) ∈ Finset.univ ×ˢ Finset.univ :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
  exact hle.trans (Finset.le_sup'
    (fun p : ι × ι ↦ sSup ((fun q : ℝ × ℝ ↦ ‖z p.1 q.1 - z p.2 q.2‖) ''
      (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ) ×ˢ
        Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)))) hmem)

/-- Upper-bound characterization for `PaperLib.Dynamics.windowDiam` when `0 ≤ τ` and
trajectories are
continuous on `[nτ - τ, nτ]`. -/
theorem windowDiam_le_iff {z : ι → ℝ → E} {τ : ℝ} {n : ℕ} (hτ : 0 ≤ τ)
    (hz : ∀ j, ContinuousOn (z j) (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ))) {C : ℝ} :
    windowDiam z τ n ≤ C ↔
      ∀ i j : ι, ∀ s ∈ Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ),
        ∀ t ∈ Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ), ‖z i s - z j t‖ ≤ C := by
  refine ⟨fun h i j s hs t ht ↦ (norm_sub_le_windowDiam_of_mem hz i j hs ht).trans h, fun h ↦ ?_⟩
  rw [windowDiam_def]
  refine Finset.sup'_le _ _ fun p _ ↦ csSup_le ?_ ?_
  · have hmem : (n : ℝ) * τ ∈ Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ) := ⟨sub_le_self _ hτ, le_rfl⟩
    exact ⟨‖z p.1 ((n : ℝ) * τ) - z p.2 ((n : ℝ) * τ)‖, ((n : ℝ) * τ, (n : ℝ) * τ),
      ⟨hmem, hmem⟩, rfl⟩
  · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact h p.1 p.2 s hs t ht

/-- At any time `t ∈ [nτ - τ, nτ]`, `configDiam z t ≤ windowDiam z τ n`. -/
theorem configDiam_le_windowDiam_of_mem {z : ι → ℝ → E} {τ : ℝ} {n : ℕ}
    (hz : ∀ j, ContinuousOn (z j) (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)))
    {t : ℝ} (ht : t ∈ Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)) :
    configDiam z t ≤ windowDiam z τ n :=
  configDiam_le_iff.mpr fun i j ↦ norm_sub_le_windowDiam_of_mem hz i j ht ht

end WindowDiam

section WindowProjDiam

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For any vector `v` with `‖v‖ ≤ 1`, the window directional spread at `T = nτ` is at most
`windowDiam z τ n`. -/
theorem windowProjMax_sub_windowProjMin_le_windowDiam {z : ι → ℝ → E} {τ : ℝ} {n : ℕ}
    (hτ : 0 ≤ τ)
    (hz : ∀ j, ContinuousOn (z j) (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)))
    {v : E} (hv : ‖v‖ ≤ 1) :
    windowProjMax z τ v ((n : ℝ) * τ) - windowProjMin z τ v ((n : ℝ) * τ) ≤
      windowDiam z τ n := by
  rw [sub_le_iff_le_add, windowProjMax_le_iff hτ hz]
  intro i s hs
  rw [← sub_le_iff_le_add', le_windowProjMin_iff hτ hz]
  intro j t ht
  have hcs : ⟪z i s - z j t, v⟫ ≤ ‖z i s - z j t‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hdiff : ⟪z i s, v⟫ - ⟪z j t, v⟫ ≤ windowDiam z τ n := by
    rw [← inner_sub_left]
    exact hcs.trans (norm_sub_le_windowDiam_of_mem hz i j hs ht)
  linarith

end WindowProjDiam

/-! ### Delayed convex-averaging trajectories and directional trapping -/

section DelayedAveraging

/-- Predicate expressing that `z : ι → ℝ → E` is a delayed convex-averaging trajectory on `[T₀, ∞)`
with interaction weights `w`, bounded communication delays `0 ≤ τMat i j ≤ τ`, continuity on the
initial history `[T₀ - τ, ∞)`, and differential equation
`z_i'(t) = ∑ j, w i j t • (z j (t - τMat i j) - z i t)` for all `t > T₀`. -/
structure IsDelayedAveragingOn {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ι → ℝ → E) (w : ι → ι → ℝ → ℝ) (τMat : ι → ι → ℝ) (τ T₀ : ℝ) : Prop where
  /-- Each agent trajectory is continuous on `[T₀ - τ, ∞)`. -/
  continuousOn : ∀ i : ι, ContinuousOn (z i) (Set.Ici (T₀ - τ))
  /-- All pairwise communication delays are nonnegative. -/
  delay_nonneg : ∀ i j : ι, 0 ≤ τMat i j
  /-- All pairwise communication delays are bounded above by `τ`. -/
  delay_le : ∀ i j : ι, τMat i j ≤ τ
  /-- All interaction weights are nonnegative for `t > T₀`. -/
  weight_nonneg : ∀ i j : ι, ∀ t : ℝ, T₀ < t → 0 ≤ w i j t
  /-- Each agent satisfies the delayed averaging differential equation for `t > T₀`. -/
  hasDerivAt : ∀ i : ι, ∀ t : ℝ, T₀ < t →
    HasDerivAt (z i) (∑ j : ι, w i j t • (z j (t - τMat i j) - z i t)) t

/-- Restricting a delayed averaging trajectory to a later start time `T₁ ≥ T₀`. -/
theorem IsDelayedAveragingOn.mono_time {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ T₀ T₁ : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ T₀) (hT : T₀ ≤ T₁) :
    IsDelayedAveragingOn z w τMat τ T₁ where
  continuousOn i := (h.continuousOn i).mono (Set.Ici_subset_Ici.mpr (sub_le_sub_right hT τ))
  delay_nonneg := h.delay_nonneg
  delay_le := h.delay_le
  weight_nonneg i j t ht := h.weight_nonneg i j t (hT.trans_lt ht)
  hasDerivAt i t ht := h.hasDerivAt i t (hT.trans_lt ht)

/-- Shifting a delayed averaging trajectory by `T₁ ≥ T₀` yields a delayed averaging trajectory
starting at `0`. -/
theorem IsDelayedAveragingOn.shift {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ T₀ : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ T₀) {T₁ : ℝ} (hT : T₀ ≤ T₁) :
    IsDelayedAveragingOn (fun i t ↦ z i (T₁ + t)) (fun i j t ↦ w i j (T₁ + t)) τMat τ 0 where
  continuousOn i := by
    refine (h.continuousOn i).comp (continuous_const.add continuous_id).continuousOn fun t ht ↦ ?_
    simp only [Set.mem_Ici, zero_sub] at ht ⊢
    linarith
  delay_nonneg := h.delay_nonneg
  delay_le := h.delay_le
  weight_nonneg i j t ht := h.weight_nonneg i j (T₁ + t) (by linarith)
  hasDerivAt i t ht := by
    have hd := h.hasDerivAt i (T₁ + t) (by linarith)
    have hid : HasDerivAt (fun s : ℝ ↦ T₁ + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add T₁
    have hcomp := hd.scomp t hid
    simp only [Function.comp_def, one_smul] at hcomp
    convert hcomp using 2 with j
    ring_nf

private lemma forall_le_of_barrier_deriv {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ}
    {T t M : ℝ} (hTt : T ≤ t) (hcont : ∀ j, ContinuousOn (f j) (Set.Icc T t))
    (hinit : ∀ j, f j T ≤ M)
    (hderiv : ∀ ε > 0, ∀ S ∈ Set.Ioc T t, ∀ k : ι,
      (∀ j, ∀ s ∈ Set.Icc T S, f j s ≤ M + ε * (1 + (s - T))) →
      f k S = M + ε * (1 + (S - T)) →
      ∃ d, HasDerivAt (f k) d S ∧ d ≤ 0) :
    ∀ k, f k t ≤ M := by
  have hlt_eps : ∀ ε > 0, ∀ s ∈ Set.Icc T t, ∀ k : ι, f k s < M + ε * (1 + (s - T)) := by
    intro ε hε
    by_contra hfail
    push Not at hfail
    obtain ⟨s₀, hs₀, k₀, hk₀⟩ := hfail
    let g : ι → ℝ → ℝ := fun j s ↦ f j s - (M + ε * (1 + (s - T)))
    let B : Set ℝ := {s ∈ Set.Icc T t | ∃ j, 0 ≤ g j s}
    have hB_ne : B.Nonempty := ⟨s₀, hs₀, k₀, sub_nonneg.mpr hk₀⟩
    have hB_bdd : BddBelow B := ⟨T, fun _ hs ↦ hs.1.1⟩
    have hg_cont : ∀ j, ContinuousOn (g j) (Set.Icc T t) := fun j ↦
      (hcont j).sub (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_const.add (continuousOn_id.sub continuousOn_const))))
    have hB_eq : B = ⋃ j : ι, (Set.Icc T t ∩ (g j) ⁻¹' Set.Ici 0) := by
      ext s
      simp [B]
    have hB_closed : IsClosed B := by
      rw [hB_eq]
      exact isClosed_iUnion_of_finite fun j ↦
        (hg_cont j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let S : ℝ := sInf B
    have hS_mem : S ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    obtain ⟨hS_Icc, k, hkS_nonneg⟩ := hS_mem
    have hgT_neg : ∀ j, g j T < 0 := fun j ↦ by linarith [hinit j]
    have hTS : T < S := lt_of_le_of_ne hS_Icc.1 fun hEq ↦ by
      rw [← hEq] at hkS_nonneg
      exact (hgT_neg k).not_ge hkS_nonneg
    have hIco_neg : ∀ j, ∀ s ∈ Set.Ico T S, g j s < 0 := by
      intro j s hs
      by_contra hge
      push Not at hge
      have hsB : s ∈ B := ⟨⟨hs.1, hs.2.le.trans hS_Icc.2⟩, j, hge⟩
      exact (csInf_le hB_bdd hsB).not_gt hs.2
    have hIco_mem : Set.Ico T S ∈ 𝓝[<] S := Ico_mem_nhdsLT hTS
    have hg_S_le : ∀ j, g j S ≤ 0 := by
      intro j
      have hcwa : ContinuousWithinAt (g j) (Set.Icc T S) S :=
        (hg_cont j).mono (Set.Icc_subset_Icc_right hS_Icc.2) S ⟨hTS.le, le_rfl⟩
      have hsub_mem : Set.Icc T S ∈ 𝓝[<] S :=
        Filter.mem_of_superset hIco_mem fun _ hs ↦ ⟨hs.1, hs.2.le⟩
      have hle_within : 𝓝[<] S ≤ 𝓝[Set.Icc T S] S :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hsub_mem)
      have htend : Tendsto (g j) (𝓝[<] S) (𝓝 (g j S)) := hcwa.tendsto.mono_left hle_within
      exact le_of_tendsto htend (Filter.mem_of_superset hIco_mem fun s hs ↦ (hIco_neg j s hs).le)
    have h_all_le : ∀ j, ∀ s ∈ Set.Icc T S, f j s ≤ M + ε * (1 + (s - T)) := by
      intro j s hs
      rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
      · exact sub_nonpos.mp (hIco_neg j s ⟨hs.1, hs_lt⟩).le
      · exact sub_nonpos.mp (hg_S_le j)
    have hkS_eq : f k S = M + ε * (1 + (S - T)) := by
      have hk0 : g k S = 0 := le_antisymm (hg_S_le k) hkS_nonneg
      exact sub_eq_zero.mp hk0
    obtain ⟨d, hd, hd_le⟩ := hderiv ε hε S ⟨hTS, hS_Icc.2⟩ k h_all_le hkS_eq
    have hlin_deriv : HasDerivAt (fun s : ℝ ↦ M + ε * (1 + (s - T))) ε S := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + (s - T)) 1 S := by
        simpa using ((hasDerivAt_id S).sub_const T).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ ε * (1 + (s - T))) (ε * 1) S := h1.const_mul ε
      simpa using h2.const_add M
    have hgk_deriv : HasDerivAt (g k) (d - ε) S := hd.sub hlin_deriv
    have hslope_tend : Tendsto (slope (g k) S) (𝓝[<] S) (𝓝 (d - ε)) :=
      (hasDerivAt_iff_tendsto_slope.mp hgk_deriv).mono_left (nhdsLT_le_nhdsNE (a := S))
    have hslope_nonneg : ∀ᶠ s in 𝓝[<] S, 0 ≤ slope (g k) S s := by
      refine Filter.mem_of_superset hIco_mem fun s hs ↦ ?_
      change 0 ≤ slope (g k) S s
      rw [slope_def_field]
      have hnum : g k s - g k S ≤ 0 := by
        linarith [(hIco_neg k s hs).le]
      have hden : s - S < 0 := sub_neg.mpr hs.2
      exact div_nonneg_of_nonpos hnum hden.le
    have hd_ge : 0 ≤ d - ε := ge_of_tendsto hslope_tend hslope_nonneg
    linarith
  intro k
  have hpos : 0 < 1 + (t - T) := by linarith
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hε : 0 < δ / (1 + (t - T)) := div_pos hδ hpos
  have hstep := hlt_eps (δ / (1 + (t - T))) hε t ⟨hTt, le_rfl⟩ k
  have hmul : δ / (1 + (t - T)) * (1 + (t - T)) = δ := div_mul_cancel₀ δ hpos.ne'
  linarith

/-- **Directional Trapping Principle**: Along any delayed convex-averaging trajectory on `[T₀, ∞)`,
for `T ≥ T₀`, `0 ≤ τ`, and any direction `v`, the directional projection `⟪z i t, v⟫` stays
bounded above by its initial window maximum `windowProjMax z τ v T` for all `t ≥ T - τ`. -/
theorem IsDelayedAveragingOn.inner_le_windowProjMax {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ T₀ : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ T₀) (hτ : 0 ≤ τ) {T : ℝ} (hT : T₀ ≤ T)
    (v : E) (i : ι) {t : ℝ} (ht : T - τ ≤ t) :
    ⟪z i t, v⟫ ≤ windowProjMax z τ v T := by
  have hcontWin : ∀ j : ι, ContinuousOn (z j) (Set.Icc (T - τ) T) := fun j ↦
    (h.continuousOn j).mono fun _ hr ↦ le_trans (sub_le_sub_right hT τ) hr.1
  by_cases htT : t ≤ T
  · exact inner_le_windowProjMax_of_mem hcontWin v i ⟨ht, htT⟩
  push Not at htT
  have hsub : Set.Icc T t ⊆ Set.Ici (T₀ - τ) :=
    fun _ hr ↦ le_trans (le_trans (sub_le_self T₀ hτ) hT) hr.1
  have hcontIcc : ∀ j : ι, ContinuousOn (fun s ↦ ⟪z j s, v⟫) (Set.Icc T t) :=
    fun j ↦ ((h.continuousOn j).mono hsub).inner continuousOn_const
  have hinit : ∀ j : ι, ⟪z j T, v⟫ ≤ windowProjMax z τ v T := fun j ↦
    inner_le_windowProjMax_of_mem hcontWin v j ⟨sub_le_self T hτ, le_rfl⟩
  refine forall_le_of_barrier_deriv htT.le hcontIcc hinit (fun ε hε S hS k hle hkS ↦ ?_) i
  have hT₀S : T₀ < S := hT.trans_lt hS.1
  have hzd := h.hasDerivAt k S hT₀S
  have hid : HasDerivAt (fun s : ℝ ↦ ⟪z k s, v⟫)
      (⟪∑ j : ι, w k j S • (z j (S - τMat k j) - z k S), v⟫) S := by
    simpa using HasDerivAt.inner ℝ hzd (hasDerivAt_const S v)
  refine ⟨⟪∑ j : ι, w k j S • (z j (S - τMat k j) - z k S), v⟫, hid, ?_⟩
  rw [sum_inner]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  rw [real_inner_smul_left, inner_sub_left]
  refine mul_nonpos_of_nonneg_of_nonpos (h.weight_nonneg k j S hT₀S) ?_
  rw [sub_nonpos, hkS]
  by_cases hdel : S - τMat k j ≤ T
  · have hmem : S - τMat k j ∈ Set.Icc (T - τ) T :=
      ⟨by linarith [hS.1, h.delay_le k j], hdel⟩
    have hwin := inner_le_windowProjMax_of_mem hcontWin v j hmem
    have hpos : 0 < 1 + (S - T) := by linarith [hS.1]
    nlinarith
  · push Not at hdel
    have hmem : S - τMat k j ∈ Set.Icc T S := ⟨hdel.le, sub_le_self S (h.delay_nonneg k j)⟩
    have hbound := hle j (S - τMat k j) hmem
    have hmono : ε * (1 + (S - τMat k j - T)) ≤ ε * (1 + (S - T)) :=
      mul_le_mul_of_nonneg_left (by linarith [h.delay_nonneg k j]) hε.le
    linarith

/-- Symmetric lower directional trapping bound: for `T ≥ T₀`, `0 ≤ τ`, and any direction `v`,
`windowProjMin z τ v T ≤ ⟪z i t, v⟫` for all `t ≥ T - τ`. -/
theorem IsDelayedAveragingOn.windowProjMin_le_inner {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ T₀ : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ T₀) (hτ : 0 ≤ τ) {T : ℝ} (hT : T₀ ≤ T)
    (v : E) (i : ι) {t : ℝ} (ht : T - τ ≤ t) :
    windowProjMin z τ v T ≤ ⟪z i t, v⟫ := by
  have hmax := h.inner_le_windowProjMax hτ hT (-v) i ht
  rw [inner_neg_right, windowProjMax_neg] at hmax
  linarith

private lemma inner_unit_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : u ≠ 0) : ‖u‖ = ⟪u, ‖u‖⁻¹ • u⟫ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ hu_pos.ne', one_mul]

/-- For a delayed averaging trajectory starting at `T₀ = 0`, any two future states at times
`s, t ≥ nτ - τ` have separation at most the `n`-th window diameter `windowDiam z τ n`. -/
theorem IsDelayedAveragingOn.norm_sub_le_windowDiam {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 ≤ τ) (n : ℕ) (i j : ι)
    {s t : ℝ} (hs : (n : ℝ) * τ - τ ≤ s) (ht : (n : ℝ) * τ - τ ≤ t) :
    ‖z i s - z j t‖ ≤ windowDiam z τ n := by
  by_cases hu : z i s - z j t = 0
  · rw [hu, norm_zero]
    exact windowDiam_nonneg z τ n
  let u : E := z i s - z j t
  let v : E := ‖u‖⁻¹ • u
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ
  have hcontWin : ∀ k : ι, ContinuousOn (z k) (Set.Icc ((n : ℝ) * τ - τ) ((n : ℝ) * τ)) :=
    fun k ↦ (h.continuousOn k).mono fun _ hr ↦ le_trans (sub_le_sub_right hn_nonneg τ) hr.1
  have hmax := h.inner_le_windowProjMax hτ hn_nonneg v i hs
  have hmin := h.windowProjMin_le_inner hτ hn_nonneg v j ht
  have hspread := windowProjMax_sub_windowProjMin_le_windowDiam hτ hcontWin hv_norm
  have hnorm_eq : ‖u‖ = ⟪u, v⟫ := inner_unit_self hu
  have hinner : ⟪u, v⟫ = ⟪z i s, v⟫ - ⟪z j t, v⟫ := inner_sub_left _ _ _
  calc
    ‖z i s - z j t‖ = ⟪u, v⟫ := hnorm_eq
    _ = ⟪z i s, v⟫ - ⟪z j t, v⟫ := hinner
    _ ≤ windowProjMax z τ v ((n : ℝ) * τ) - windowProjMin z τ v ((n : ℝ) * τ) := by linarith
    _ ≤ windowDiam z τ n := hspread

/-- For a delayed averaging trajectory starting at `T₀ = 0`, `configDiam z t ≤ windowDiam z τ n`
for all `t ≥ nτ - τ`. -/
theorem IsDelayedAveragingOn.configDiam_le_windowDiam {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 ≤ τ) (n : ℕ)
    {t : ℝ} (ht : (n : ℝ) * τ - τ ≤ t) :
    configDiam z t ≤ windowDiam z τ n :=
  configDiam_le_iff.mpr fun i j ↦ h.norm_sub_le_windowDiam hτ n i j ht ht

/-- Successive window diameters are nonincreasing: `windowDiam z τ (n + 1) ≤ windowDiam z τ n`. -/
theorem IsDelayedAveragingOn.windowDiam_succ_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 ≤ τ) (n : ℕ) :
    windowDiam z τ (n + 1) ≤ windowDiam z τ n := by
  have hn1_nonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * τ :=
    mul_nonneg (Nat.cast_nonneg (n + 1)) hτ
  have hcontWin : ∀ j : ι,
      ContinuousOn (z j) (Set.Icc (((n + 1 : ℕ) : ℝ) * τ - τ) (((n + 1 : ℕ) : ℝ) * τ)) :=
    fun j ↦ (h.continuousOn j).mono fun _ hr ↦ le_trans (sub_le_sub_right hn1_nonneg τ) hr.1
  rw [windowDiam_le_iff hτ hcontWin]
  intro i j s hs t ht
  have hs' : (n : ℝ) * τ - τ ≤ s := by
    have hs1 : ((n + 1 : ℕ) : ℝ) * τ - τ ≤ s := hs.1
    push_cast at hs1
    linarith [hτ]
  have ht' : (n : ℝ) * τ - τ ≤ t := by
    have ht1 : ((n + 1 : ℕ) : ℝ) * τ - τ ≤ t := ht.1
    push_cast at ht1
    linarith [hτ]
  exact h.norm_sub_le_windowDiam hτ n i j hs' ht'

/-- The sequence of window diameters `n ↦ windowDiam z τ n` is antitone along any delayed
averaging trajectory starting at `T₀ = 0`. -/
theorem IsDelayedAveragingOn.antitone_windowDiam {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ 0) (hτ : 0 ≤ τ) :
    Antitone (windowDiam z τ) :=
  antitone_nat_of_succ_le fun n ↦ h.windowDiam_succ_le hτ n

/-- Ball trapping around any center `x₀ : E`: if `‖z j s - x₀‖ ≤ R` on `[T₀ - τ, T₀]` for all
`j`, then `‖z i t - x₀‖ ≤ R` for all `i` and all `t ≥ T₀ - τ`. -/
theorem IsDelayedAveragingOn.norm_sub_center_le {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ T₀ : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ T₀) (hτ : 0 ≤ τ)
    (x₀ : E) {R : ℝ} (hR : 0 ≤ R)
    (hinit : ∀ j : ι, ∀ s ∈ Set.Icc (T₀ - τ) T₀, ‖z j s - x₀‖ ≤ R)
    (i : ι) {t : ℝ} (ht : T₀ - τ ≤ t) :
    ‖z i t - x₀‖ ≤ R := by
  have hne : Nonempty ι := ⟨i⟩
  by_cases hu : z i t - x₀ = 0
  · rw [hu, norm_zero]
    exact hR
  let u : E := z i t - x₀
  let v : E := ‖u‖⁻¹ • u
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  have hcontWin : ∀ j : ι, ContinuousOn (z j) (Set.Icc (T₀ - τ) T₀) := fun j ↦
    (h.continuousOn j).mono fun _ hr ↦ hr.1
  have hmax : windowProjMax z τ v T₀ ≤ R + ⟪x₀, v⟫ := by
    rw [windowProjMax_le_iff hτ hcontWin]
    intro j s hs
    have hcs : ⟪z j s - x₀, v⟫ ≤ R :=
      (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv_norm).trans
        (hinit j s hs))
    rw [inner_sub_left] at hcs
    linarith
  have htrap := h.inner_le_windowProjMax hτ le_rfl v i ht
  have hnorm_eq : ‖u‖ = ⟪u, v⟫ := inner_unit_self hu
  have hinner : ⟪u, v⟫ = ⟪z i t, v⟫ - ⟪x₀, v⟫ := inner_sub_left _ _ _
  calc
    ‖z i t - x₀‖ = ⟪u, v⟫ := hnorm_eq
    _ = ⟪z i t, v⟫ - ⟪x₀, v⟫ := hinner
    _ ≤ R := by linarith

/-- Origin-centered ball trapping (`x₀ = 0`). -/
theorem IsDelayedAveragingOn.norm_le {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ι → ℝ → E} {w : ι → ι → ℝ → ℝ} {τMat : ι → ι → ℝ} {τ T₀ : ℝ}
    (h : IsDelayedAveragingOn z w τMat τ T₀) (hτ : 0 ≤ τ)
    {R : ℝ} (hR : 0 ≤ R)
    (hinit : ∀ j : ι, ∀ s ∈ Set.Icc (T₀ - τ) T₀, ‖z j s‖ ≤ R)
    (i : ι) {t : ℝ} (ht : T₀ - τ ≤ t) :
    ‖z i t‖ ≤ R := by
  simpa using h.norm_sub_center_le hτ 0 hR (by simpa using hinit) i ht

/-- **External-Leader Ball Trapping**: If a coupled system `x : ι → ℝ → E` satisfies a delayed
convex-averaging differential equation with internal weights `w ≥ 0` and external couplings
`c ≥ 0` to bounded external leaders `y : κ → ℝ → E` lying in `B(x₀, R)` for all `s ≥ T₀ - τ`,
and the initial history of `x` on `[T₀ - τ, T₀]` lies in `B(x₀, R)`, then `‖x i t - x₀‖ ≤ R`
for all `i : ι` and all `t ≥ T₀ - τ`. -/
theorem norm_sub_center_le_of_external_coupling {ι κ : Type*} [Fintype ι] [Fintype κ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ι → ℝ → E} {y : κ → ℝ → E} {w : ι → ι → ℝ → ℝ} {c : ι → κ → ℝ → ℝ}
    {τMat : ι → ι → ℝ} {σMat : ι → κ → ℝ} {τ T₀ R : ℝ} {x₀ : E}
    (hτ : 0 ≤ τ) (hR : 0 ≤ R)
    (hxCont : ∀ i : ι, ContinuousOn (x i) (Set.Ici (T₀ - τ)))
    (hτMat : ∀ i j : ι, 0 ≤ τMat i j ∧ τMat i j ≤ τ)
    (hσMat : ∀ i : ι, ∀ l : κ, 0 ≤ σMat i l ∧ σMat i l ≤ τ)
    (hw : ∀ i j : ι, ∀ t : ℝ, T₀ < t → 0 ≤ w i j t)
    (hc : ∀ i : ι, ∀ l : κ, ∀ t : ℝ, T₀ < t → 0 ≤ c i l t)
    (hxInit : ∀ i : ι, ∀ s ∈ Set.Icc (T₀ - τ) T₀, ‖x i s - x₀‖ ≤ R)
    (hy : ∀ l : κ, ∀ s ≥ T₀ - τ, ‖y l s - x₀‖ ≤ R)
    (hxDeriv : ∀ i : ι, ∀ t : ℝ, T₀ < t →
      HasDerivAt (x i)
        (∑ j : ι, w i j t • (x j (t - τMat i j) - x i t) +
          ∑ l : κ, c i l t • (y l (t - σMat i l) - x i t)) t) :
    ∀ i : ι, ∀ t ≥ T₀ - τ, ‖x i t - x₀‖ ≤ R := by
  intro i t ht
  by_cases htT₀ : t ≤ T₀
  · exact hxInit i t ⟨ht, htT₀⟩
  push Not at htT₀
  by_cases hu : x i t - x₀ = 0
  · rw [hu, norm_zero]
    exact hR
  let u : E := x i t - x₀
  let v : E := ‖u‖⁻¹ • u
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  have hsub : Set.Icc T₀ t ⊆ Set.Ici (T₀ - τ) :=
    fun _ hr ↦ le_trans (sub_le_self T₀ hτ) hr.1
  have hcontIcc : ∀ j : ι, ContinuousOn (fun s ↦ ⟪x j s - x₀, v⟫) (Set.Icc T₀ t) :=
    fun j ↦ (((hxCont j).mono hsub).sub continuousOn_const).inner continuousOn_const
  have hinit : ∀ j : ι, ⟪x j T₀ - x₀, v⟫ ≤ R := fun j ↦
    (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv_norm).trans
      (hxInit j T₀ ⟨sub_le_self T₀ hτ, le_rfl⟩))
  have htrap := forall_le_of_barrier_deriv htT₀.le hcontIcc hinit
    (fun ε hε S hS k hle hkS ↦ ?_) i
  · have hnorm_eq : ‖u‖ = ⟪u, v⟫ := inner_unit_self hu
    calc
      ‖x i t - x₀‖ = ⟪u, v⟫ := hnorm_eq
      _ ≤ R := htrap
  · have hT₀S : T₀ < S := hS.1
    have hxd : HasDerivAt (fun s : ℝ ↦ x k s - x₀)
        (∑ j : ι, w k j S • (x j (S - τMat k j) - x k S) +
          ∑ l : κ, c k l S • (y l (S - σMat k l) - x k S)) S :=
      (hxDeriv k S hT₀S).sub_const x₀
    have hid : HasDerivAt (fun s : ℝ ↦ ⟪x k s - x₀, v⟫)
        (⟪∑ j : ι, w k j S • (x j (S - τMat k j) - x k S) +
          ∑ l : κ, c k l S • (y l (S - σMat k l) - x k S), v⟫) S := by
      simpa using HasDerivAt.inner ℝ hxd (hasDerivAt_const S v)
    refine ⟨_, hid, ?_⟩
    rw [inner_add_left, sum_inner, sum_inner]
    refine add_nonpos (Finset.sum_nonpos fun j _ ↦ ?_) (Finset.sum_nonpos fun l _ ↦ ?_)
    · have hsub : x j (S - τMat k j) - x k S = (x j (S - τMat k j) - x₀) - (x k S - x₀) := by
        abel
      rw [real_inner_smul_left, hsub, inner_sub_left]
      refine mul_nonpos_of_nonneg_of_nonpos (hw k j S hT₀S) ?_
      rw [sub_nonpos, hkS]
      by_cases hdel : S - τMat k j ≤ T₀
      · have hmem : S - τMat k j ∈ Set.Icc (T₀ - τ) T₀ :=
          ⟨by linarith [hS.1, (hτMat k j).2], hdel⟩
        have hbx : ⟪x j (S - τMat k j) - x₀, v⟫ ≤ R :=
          (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv_norm).trans
            (hxInit j (S - τMat k j) hmem))
        nlinarith
      · push Not at hdel
        have hmem : S - τMat k j ∈ Set.Icc T₀ S :=
          ⟨hdel.le, sub_le_self S (hτMat k j).1⟩
        have hbound := hle j (S - τMat k j) hmem
        have hmono : ε * (1 + (S - τMat k j - T₀)) ≤ ε * (1 + (S - T₀)) :=
          mul_le_mul_of_nonneg_left (by linarith [(hτMat k j).1]) hε.le
        linarith
    · have hsub : y l (S - σMat k l) - x k S = (y l (S - σMat k l) - x₀) - (x k S - x₀) := by
        abel
      rw [real_inner_smul_left, hsub, inner_sub_left]
      refine mul_nonpos_of_nonneg_of_nonpos (hc k l S hT₀S) ?_
      rw [sub_nonpos, hkS]
      have hge : T₀ - τ ≤ S - σMat k l := by linarith [hS.1, (hσMat k l).2]
      have hby : ⟪y l (S - σMat k l) - x₀, v⟫ ≤ R :=
        (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv_norm).trans
          (hy l (S - σMat k l) hge))
      nlinarith

end DelayedAveraging

end PaperLib.Dynamics
