module

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Direct Discrete Lyapunov Stability and Discrete Barbashin–Krasovskii Theorems

This module establishes direct Lyapunov stability and global asymptotic stability criteria for
autonomous discrete-time dynamical systems $x_{n+1} = T(x_n)$ on topological and proper
pseudometric spaces, following the classical direct-method and Barbashin–Krasovskii invariance
principles of Elaydi (*An Introduction to Difference Equations*, 2005) and Stuart & Humphries
(*Dynamical Systems and Numerical Analysis*, 1998):

1. **Direct discrete Lyapunov stability** (`DiscreteLyapunovStability`):
   - `Dynamics.isDiscreteLyapunovStableIn_of_isCompact_sublevel_within`,
     `Dynamics.isDiscreteLyapunovStableIn_of_isCompact_sublevel`,
     `Dynamics.isDiscreteLyapunovStableIn_of_isCompact_sublevel_of_mem`, and
     `Dynamics.isDiscreteLyapunovStable_of_isCompact_sublevel`: a positive-definite Lyapunov
     function `V` nonincreasing along `T` on an invariant set `s` with a compact positive sublevel
     set `{x ∈ s | V x ≤ c₀}` certifies `Dynamics.IsDiscreteLyapunovStableIn T s xstar` on any
     topological space.
   - `Dynamics.isCompact_sublevel_of_tendsto_norm_cobounded`,
     `Dynamics.isCompact_sublevel_of_tendsto_cobounded`,
     `Dynamics.isDiscreteLyapunovStableIn_of_tendsto_cobounded`,
     `Dynamics.isDiscreteLyapunovStableIn_of_tendsto_atTop`,
     `Dynamics.isDiscreteLyapunovStable_of_tendsto_cobounded`, and
     `Dynamics.isDiscreteLyapunovStable_of_tendsto_atTop`: on a proper pseudometric space, radial
     unboundedness along `Bornology.cobounded X` yields compact sublevels on closed invariant sets
     `s`, hence Lyapunov stability.
2. **Discrete Barbashin–Krasovskii global asymptotic stability — continuous-map form**
   (`DiscreteBarbashinContinuous`):
   - `Dynamics.tendsto_iterate_of_continuous_lyapunov`: on any topological space, if `T` and `V` are
     continuous on `s`, `T xstar = xstar`, `V (T x) < V x` on `s \ {xstar}`, and
     `{x ∈ s | V x ≤ V x₀}` is compact, then `T^[n] x₀ → xstar` as `n → ∞`.
   - `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_continuous_lyapunov_cobounded`,
     `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_continuous_lyapunov`, and
     `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_univ_of_continuous_lyapunov`: global
     asymptotic stability on proper pseudometric spaces under radial unboundedness.
3. **Discrete Barbashin–Krasovskii global asymptotic stability — compact-dissipation form**
   (`DiscreteBarbashinDissipation`):
   - `Dynamics.tendsto_iterate_of_discrete_dissipation`,
     `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_dissipation_cobounded`,
     `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_dissipation`, and
     `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_univ_of_dissipation`: replacing
     continuity of `T` by a continuous positive-definite dissipation lower bound
     `V (T x) - V x ≤ -W x` yields orbit convergence and global asymptotic stability without any
     continuity assumption on `T`.
4. **Non-vacuity and sharpness witnesses** (`DiscreteLyapunovWitnesses`):
   - `Dynamics.isDiscreteGloballyAsymptoticallyStable_cubicContraction`: global asymptotic
     stability at `0` for the non-hyperbolic rational contraction `x ↦ x / (1 + x ^ 2)`.
   - `Dynamics.isDiscreteGloballyAsymptoticallyStable_discontinuousContraction`: global asymptotic
     stability for a discontinuous piecewise contraction via the dissipation theorem.
   - `Dynamics.strictLyapunov_not_convergent_of_discontinuous`: sharpness counterexample with
     strict decrease `V (T x) < V x` for all `x ≠ 0` where discontinuity and vanishing dissipation
     gap allow `T^[n] 2 → 1 ≠ 0`.
   - `Dynamics.strictLyapunov_not_convergent_of_not_cobounded`: sharpness counterexample showing
     that omitting radial unboundedness / compact sublevels allows `T^[n] 1 = n + 1`.

## Main declarations

- `Dynamics.isDiscreteLyapunovStableIn_of_isCompact_sublevel_within`,
  `Dynamics.isDiscreteLyapunovStableIn_of_isCompact_sublevel`,
  `Dynamics.isDiscreteLyapunovStableIn_of_isCompact_sublevel_of_mem`,
  `Dynamics.isDiscreteLyapunovStable_of_isCompact_sublevel`.
- `Dynamics.isCompact_sublevel_of_tendsto_norm_cobounded`,
  `Dynamics.isCompact_sublevel_of_tendsto_cobounded`,
  `Dynamics.isDiscreteLyapunovStableIn_of_tendsto_cobounded`,
  `Dynamics.isDiscreteLyapunovStableIn_of_tendsto_atTop`,
  `Dynamics.isDiscreteLyapunovStable_of_tendsto_cobounded`,
  `Dynamics.isDiscreteLyapunovStable_of_tendsto_atTop`.
- `Dynamics.tendsto_iterate_of_continuous_lyapunov`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_continuous_lyapunov_cobounded`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_continuous_lyapunov`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_univ_of_continuous_lyapunov`.
- `Dynamics.tendsto_iterate_of_discrete_dissipation`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_dissipation_cobounded`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_dissipation`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_univ_of_dissipation`.
- `Dynamics.isDiscreteGloballyAsymptoticallyStable_cubicContraction`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStable_discontinuousContraction`,
  `Dynamics.strictLyapunov_not_convergent_of_discontinuous`,
  `Dynamics.strictLyapunov_not_convergent_of_not_cobounded`.

## References

* Manh Tuan Hoang, *Nonstandard finite difference methods preserving general quadratic Lyapunov
  functions*, arXiv:2312.01471 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace Dynamics

section PrivateHelpers

private lemma iterate_le_of_nonincreasing {X : Type*} {T : X → X} {s : Set X} {V : X → ℝ}
    (hT_maps : Set.MapsTo T s s) (hV_dec : ∀ x ∈ s, V (T x) ≤ V x) {x : X} (hx : x ∈ s) :
    ∀ n : ℕ, V (T^[n] x) ≤ V x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hV_dec (T^[n] x) ((hT_maps.iterate n) hx)).trans ih

private lemma antitone_iterate_of_nonincreasing {X : Type*} {T : X → X} {s : Set X} {V : X → ℝ}
    (hT_maps : Set.MapsTo T s s) (hV_dec : ∀ x ∈ s, V (T x) ≤ V x) {x₀ : X} (hx₀ : x₀ ∈ s) :
    Antitone (fun n : ℕ ↦ V (T^[n] x₀)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [Function.iterate_succ_apply']
  exact hV_dec (T^[n] x₀) ((hT_maps.iterate n) hx₀)

private lemma tendsto_norm_cobounded_of_tendsto_atTop {X : Type*} [Bornology X] {V : X → ℝ}
    (hrad : Tendsto V (Bornology.cobounded X) atTop) :
    Tendsto (fun x ↦ ‖V x‖) (Bornology.cobounded X) atTop :=
  tendsto_atTop_mono (fun x ↦ by rw [Real.norm_eq_abs]; exact le_abs_self (V x)) hrad

private lemma nonneg_on_of_zero_of_pos {X : Type*} {s : Set X} {V : X → ℝ} {xstar : X}
    (hV_zero : V xstar = 0) (hV_pos : ∀ x ∈ s, x ≠ xstar → 0 < V x) :
    ∀ x ∈ s, 0 ≤ V x := by
  intro x hx
  by_cases hxeq : x = xstar
  · rw [hxeq, hV_zero]
  · exact (hV_pos x hx hxeq).le

private lemma exists_clusterPt_diff_of_not_tendsto {X : Type*} [TopologicalSpace X]
    {orb : ℕ → X} {s : Set X} {c : ℝ} {V : X → ℝ} {xstar : X}
    (hK : IsCompact {x ∈ s | V x ≤ c}) (horb_K : ∀ n : ℕ, orb n ∈ {x ∈ s | V x ≤ c})
    (hnot : ¬ Tendsto orb atTop (𝓝 xstar)) :
    ∃ (F : Filter ℕ) (z : X), F.NeBot ∧ F ≤ atTop ∧ z ∈ s ∧ z ≠ xstar ∧
      (𝓝[s] z ⊓ Filter.map orb F).NeBot := by
  obtain ⟨U, hU_nhds, hU_freq⟩ :=
    Filter.not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨U', hU'sub, hU'open, hxU'⟩ := mem_nhds_iff.mp hU_nhds
  have hfreq_diff : ∃ᶠ n in atTop, orb n ∈ {x ∈ s | V x ≤ c} \ U' :=
    hU_freq.mono fun n hnU ↦ ⟨horb_K n, fun hnU' ↦ hnU (hU'sub hnU')⟩
  let A : Set ℕ := {n : ℕ | orb n ∈ {x ∈ s | V x ≤ c} \ U'}
  let F : Filter ℕ := atTop ⊓ 𝓟 A
  have hF_neBot : F.NeBot := Filter.inf_principal_neBot_iff.mpr fun S hS ↦
    (hfreq_diff.and_eventually hS).exists.imp fun n hn ↦ ⟨hn.2, hn.1⟩
  have hF_le : F ≤ atTop := inf_le_left
  have hmap_le : Filter.map orb F ≤ 𝓟 ({x ∈ s | V x ≤ c} \ U') := le_principal_iff.mpr
    (mem_inf_of_right (mem_principal_self A))
  obtain ⟨z, hz_mem, hz_cl⟩ := (hK.diff hU'open).exists_clusterPt hmap_le
  have hmap_le_s : Filter.map orb F ≤ 𝓟 s :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun n ↦ (horb_K n).1)
  have hcl_within : (𝓝[s] z ⊓ Filter.map orb F).NeBot := by
    have hEq : 𝓝[s] z ⊓ Filter.map orb F = 𝓝 z ⊓ Filter.map orb F := by
      rw [nhdsWithin, inf_assoc, inf_eq_right.mpr hmap_le_s]
    rw [hEq]
    exact hz_cl.neBot
  exact ⟨F, z, hF_neBot, hF_le, hz_mem.1.1, fun heq ↦ hz_mem.2 (heq ▸ hxU'), hcl_within⟩

end PrivateHelpers

/-! ### 1. Direct Discrete Lyapunov Stability -/

section DiscreteLyapunovStability

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- **Direct discrete Lyapunov stability** (within-continuity form): if `V` is continuous on `s`,
continuous within `s` at `xstar` with `V xstar = 0` and `0 < V x` for `x ∈ s \ {xstar}`, has a
compact positive sublevel `{x ∈ s | V x ≤ c₀}` (`c₀ > 0`), and satisfies `V (T x) ≤ V x` on a
`T`-invariant set `s`, then `xstar` is discrete-time Lyapunov stable relative to `s`. -/
theorem isDiscreteLyapunovStableIn_of_isCompact_sublevel_within
    {T : X → X} {s : Set X} {V : X → ℝ} {xstar : X} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hK : IsCompact {x ∈ s | V x ≤ c₀})
    (hV_cont : ContinuousOn V s) (hV_within : ContinuousWithinAt V s xstar)
    (hV_zero : V xstar = 0) (hV_pos : ∀ x ∈ s, x ≠ xstar → 0 < V x)
    (hT_maps : Set.MapsTo T s s) (hV_dec : ∀ x ∈ s, V (T x) ≤ V x) :
    IsDiscreteLyapunovStableIn T s xstar := by
  intro U hU
  obtain ⟨U', hU'sub, hU'open, hxU'⟩ := mem_nhds_iff.mp hU
  let K : Set X := {x ∈ s | V x ≤ c₀}
  have hKU' : IsCompact (K \ U') := hK.diff hU'open
  obtain ⟨c, hc_pos, hc_le_c₀, hc_imp⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧ ∀ x ∈ s, V x < c → x ∈ U' := by
    by_cases hne : (K \ U').Nonempty
    · have hcont_diff : ContinuousOn V (K \ U') :=
        hV_cont.mono (fun _ hx ↦ hx.1.1)
      obtain ⟨z, hz_mem, hz_min⟩ := hKU'.exists_isMinOn hne hcont_diff
      have hz_ne : z ≠ xstar := fun heq ↦ hz_mem.2 (heq ▸ hxU')
      have hVz_pos : 0 < V z := hV_pos z hz_mem.1.1 hz_ne
      refine ⟨min c₀ (V z), lt_min hc₀ hVz_pos, min_le_left _ _, fun x hxs hxV ↦ ?_⟩
      by_contra hx_notU'
      have hxK : x ∈ K := ⟨hxs, hxV.le.trans (min_le_left _ _)⟩
      have hzx : V z ≤ V x := hz_min ⟨hxK, hx_notU'⟩
      linarith [min_le_right c₀ (V z)]
    · refine ⟨c₀, hc₀, le_rfl, fun x hxs hxV ↦ ?_⟩
      by_contra hx_notU'
      exact hne ⟨x, ⟨⟨hxs, hxV.le⟩, hx_notU'⟩⟩
  have hpre : V ⁻¹' Iio c ∈ 𝓝[s] xstar :=
    hV_within.preimage_mem_nhdsWithin (by rw [hV_zero]; exact Iio_mem_nhds hc_pos)
  obtain ⟨W, hW_nhds, hW_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
  refine ⟨W, hW_nhds, fun x hxs hxW n ↦ ?_⟩
  have hxV : V x < c := hW_sub ⟨hxW, hxs⟩
  have hfn_s : T^[n] x ∈ s := (hT_maps.iterate n) hxs
  have hfn_V : V (T^[n] x) < c :=
    (iterate_le_of_nonincreasing hT_maps hV_dec hxs n).trans_lt hxV
  exact hU'sub (hc_imp (T^[n] x) hfn_s hfn_V)

/-- **Direct discrete Lyapunov stability** (`ContinuousAt` form): variant of
`Dynamics.isDiscreteLyapunovStableIn_of_isCompact_sublevel_within` assuming `ContinuousAt V xstar`
so `xstar` need not belong to `s`. -/
theorem isDiscreteLyapunovStableIn_of_isCompact_sublevel
    {T : X → X} {s : Set X} {V : X → ℝ} {xstar : X} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hK : IsCompact {x ∈ s | V x ≤ c₀})
    (hV_cont : ContinuousOn V s) (hV_at : ContinuousAt V xstar)
    (hV_zero : V xstar = 0) (hV_pos : ∀ x ∈ s, x ≠ xstar → 0 < V x)
    (hT_maps : Set.MapsTo T s s) (hV_dec : ∀ x ∈ s, V (T x) ≤ V x) :
    IsDiscreteLyapunovStableIn T s xstar :=
  isDiscreteLyapunovStableIn_of_isCompact_sublevel_within hc₀ hK hV_cont
    hV_at.continuousWithinAt hV_zero hV_pos hT_maps hV_dec

/-- **Direct discrete Lyapunov stability** (equilibrium-in-set form): when `xstar ∈ s`, continuity
on `s` already implies continuity within `s` at `xstar`. -/
theorem isDiscreteLyapunovStableIn_of_isCompact_sublevel_of_mem
    {T : X → X} {s : Set X} {V : X → ℝ} {xstar : X} {c₀ : ℝ}
    (hxstar : xstar ∈ s) (hc₀ : 0 < c₀) (hK : IsCompact {x ∈ s | V x ≤ c₀})
    (hV_cont : ContinuousOn V s) (hV_zero : V xstar = 0)
    (hV_pos : ∀ x ∈ s, x ≠ xstar → 0 < V x)
    (hT_maps : Set.MapsTo T s s) (hV_dec : ∀ x ∈ s, V (T x) ≤ V x) :
    IsDiscreteLyapunovStableIn T s xstar :=
  isDiscreteLyapunovStableIn_of_isCompact_sublevel_within hc₀ hK hV_cont
    (hV_cont xstar hxstar) hV_zero hV_pos hT_maps hV_dec

/-- Unconditional **direct discrete Lyapunov stability** on `Set.univ` from a compact positive
sublevel `{x | V x ≤ c₀}` (`c₀ > 0`) of a continuous positive-definite nonincreasing function
`V`. -/
theorem isDiscreteLyapunovStable_of_isCompact_sublevel
    {T : X → X} {V : X → ℝ} {xstar : X} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hK : IsCompact {x : X | V x ≤ c₀})
    (hV_cont : Continuous V) (hV_zero : V xstar = 0)
    (hV_pos : ∀ x : X, x ≠ xstar → 0 < V x) (hV_dec : ∀ x : X, V (T x) ≤ V x) :
    IsDiscreteLyapunovStable T xstar := by
  have hK' : IsCompact {x ∈ (Set.univ : Set X) | V x ≤ c₀} := by simpa using hK
  exact isDiscreteLyapunovStableIn_of_isCompact_sublevel hc₀ hK' hV_cont.continuousOn
    hV_cont.continuousAt hV_zero (fun x _ hx ↦ hV_pos x hx) (Set.mapsTo_univ _ _)
    fun x _ ↦ hV_dec x

end Topological

section ProperPseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X]

/-- In a proper pseudometric space, if `s` is closed, `V` is continuous and bounded below on `s`,
and `‖V x‖ → ∞` along `Bornology.cobounded X`, then every sublevel `{x ∈ s | V x ≤ c}` is
compact. -/
theorem isCompact_sublevel_of_tendsto_norm_cobounded {s : Set X} {V : X → ℝ}
    (hs : IsClosed s) (hV_cont : ContinuousOn V s) (hbdd : ∃ b : ℝ, ∀ x ∈ s, b ≤ V x)
    (hrad : Tendsto (fun x ↦ ‖V x‖) (Bornology.cobounded X) atTop) (c : ℝ) :
    IsCompact {x ∈ s | V x ≤ c} := by
  obtain ⟨b, hb⟩ := hbdd
  let M : ℝ := max |b| |c|
  have hclosed : IsClosed {x ∈ s | V x ≤ c} :=
    hV_cont.preimage_isClosed_of_isClosed hs isClosed_Iic
  have hcob_mem : {x : X | M < ‖V x‖} ∈ Bornology.cobounded X :=
    hrad (Ioi_mem_atTop M)
  have hbdd_M : Bornology.IsBounded {x : X | ‖V x‖ ≤ M} := by
    rw [Bornology.isBounded_def]
    convert hcob_mem using 1
    ext x
    simp
  have hsub : {x ∈ s | V x ≤ c} ⊆ {x : X | ‖V x‖ ≤ M} := fun x hx ↦ by
    have hbx : b ≤ V x := hb x hx.1
    have hxc : V x ≤ c := hx.2
    change ‖V x‖ ≤ M
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -|b| ≤ b := neg_abs_le b
      linarith [le_max_left |b| |c|]
    · have h2 : c ≤ |c| := le_abs_self c
      linarith [le_max_right |b| |c|]
  exact Metric.isCompact_of_isClosed_isBounded hclosed (hbdd_M.subset hsub)

/-- In a proper pseudometric space, if `s` is closed, `V` is continuous on `s`, and
`V x → ∞` along `Bornology.cobounded X`, then every sublevel `{x ∈ s | V x ≤ c}` is compact. -/
theorem isCompact_sublevel_of_tendsto_cobounded {s : Set X} {V : X → ℝ}
    (hs : IsClosed s) (hV_cont : ContinuousOn V s)
    (hrad : Tendsto V (Bornology.cobounded X) atTop) (c : ℝ) :
    IsCompact {x ∈ s | V x ≤ c} := by
  have hclosed : IsClosed {x ∈ s | V x ≤ c} :=
    hV_cont.preimage_isClosed_of_isClosed hs isClosed_Iic
  have hcob_mem : {x : X | c < V x} ∈ Bornology.cobounded X := hrad (Ioi_mem_atTop c)
  have hbdd_c : Bornology.IsBounded {x : X | V x ≤ c} := by
    rw [Bornology.isBounded_def]
    convert hcob_mem using 1
    ext x
    simp
  exact Metric.isCompact_of_isClosed_isBounded hclosed (hbdd_c.subset fun _ hx ↦ hx.2)

/-- **Direct discrete Lyapunov stability via cobounded norm coercivity**: on a proper pseudometric
space, a continuous positive-definite function `V` on closed `T`-invariant `s` with
`‖V x‖ → ∞` along `Bornology.cobounded X` and `V (T x) ≤ V x` on `s` certifies
`Dynamics.IsDiscreteLyapunovStableIn T s xstar`. -/
theorem isDiscreteLyapunovStableIn_of_tendsto_cobounded
    {T : X → X} {s : Set X} {V : X → ℝ} {xstar : X}
    (hs : IsClosed s) (hV_cont : Continuous V)
    (hV_zero : V xstar = 0) (hV_pos : ∀ x ∈ s, x ≠ xstar → 0 < V x)
    (hrad : Tendsto (fun x ↦ ‖V x‖) (Bornology.cobounded X) atTop)
    (hT_maps : Set.MapsTo T s s) (hV_dec : ∀ x ∈ s, V (T x) ≤ V x) :
    IsDiscreteLyapunovStableIn T s xstar := by
  have hK : IsCompact {x ∈ s | V x ≤ 1} :=
    isCompact_sublevel_of_tendsto_norm_cobounded hs hV_cont.continuousOn
      ⟨0, nonneg_on_of_zero_of_pos hV_zero hV_pos⟩ hrad 1
  exact isDiscreteLyapunovStableIn_of_isCompact_sublevel zero_lt_one hK
    hV_cont.continuousOn hV_cont.continuousAt hV_zero hV_pos hT_maps hV_dec

/-- **Direct discrete Lyapunov stability via cobounded coercivity (`V → ∞`)**: variant of
`Dynamics.isDiscreteLyapunovStableIn_of_tendsto_cobounded` assuming
`Tendsto V (Bornology.cobounded X) atTop`. -/
theorem isDiscreteLyapunovStableIn_of_tendsto_atTop
    {T : X → X} {s : Set X} {V : X → ℝ} {xstar : X}
    (hs : IsClosed s) (hV_cont : Continuous V)
    (hV_zero : V xstar = 0) (hV_pos : ∀ x ∈ s, x ≠ xstar → 0 < V x)
    (hrad : Tendsto V (Bornology.cobounded X) atTop)
    (hT_maps : Set.MapsTo T s s) (hV_dec : ∀ x ∈ s, V (T x) ≤ V x) :
    IsDiscreteLyapunovStableIn T s xstar :=
  isDiscreteLyapunovStableIn_of_tendsto_cobounded hs hV_cont hV_zero hV_pos
    (tendsto_norm_cobounded_of_tendsto_atTop hrad) hT_maps hV_dec

/-- Unconditional **direct discrete Lyapunov stability** via cobounded norm coercivity on a
proper pseudometric space. -/
theorem isDiscreteLyapunovStable_of_tendsto_cobounded
    {T : X → X} {V : X → ℝ} {xstar : X}
    (hV_cont : Continuous V) (hV_zero : V xstar = 0)
    (hV_pos : ∀ x : X, x ≠ xstar → 0 < V x)
    (hrad : Tendsto (fun x ↦ ‖V x‖) (Bornology.cobounded X) atTop)
    (hV_dec : ∀ x : X, V (T x) ≤ V x) :
    IsDiscreteLyapunovStable T xstar :=
  isDiscreteLyapunovStableIn_of_tendsto_cobounded isClosed_univ hV_cont hV_zero
    (fun x _ hx ↦ hV_pos x hx) hrad (Set.mapsTo_univ _ _) fun x _ ↦ hV_dec x

/-- Unconditional **direct discrete Lyapunov stability** via `V → ∞` along
`Bornology.cobounded X` on a proper pseudometric space. -/
theorem isDiscreteLyapunovStable_of_tendsto_atTop
    {T : X → X} {V : X → ℝ} {xstar : X}
    (hV_cont : Continuous V) (hV_zero : V xstar = 0)
    (hV_pos : ∀ x : X, x ≠ xstar → 0 < V x)
    (hrad : Tendsto V (Bornology.cobounded X) atTop)
    (hV_dec : ∀ x : X, V (T x) ≤ V x) :
    IsDiscreteLyapunovStable T xstar :=
  isDiscreteLyapunovStable_of_tendsto_cobounded hV_cont hV_zero hV_pos
    (tendsto_norm_cobounded_of_tendsto_atTop hrad) hV_dec

end ProperPseudoMetric

end DiscreteLyapunovStability

/-! ### 2. Discrete Barbashin–Krasovskii Global Asymptotic Stability (Continuous-Map Form) -/

section DiscreteBarbashinContinuous

/-- **Discrete Barbashin–Krasovskii orbit convergence (continuous-map form)**: on any topological
space, if `x₀ ∈ s`, `s` is `T`-invariant, `{x ∈ s | V x ≤ V x₀}` is compact, `T` and `V` are
continuous on `s`, `T xstar = xstar`, and `V (T x) < V x` for every `x ∈ s` with `x ≠ xstar`,
then `T^[n] x₀ → xstar` as `n → ∞`. -/
theorem tendsto_iterate_of_continuous_lyapunov {X : Type*} [TopologicalSpace X]
    {T : X → X} {s : Set X} {V : X → ℝ} {xstar x₀ : X}
    (hx₀ : x₀ ∈ s) (hT_maps : Set.MapsTo T s s)
    (hK : IsCompact {x ∈ s | V x ≤ V x₀})
    (hT_cont : ContinuousOn T s) (hV_cont : ContinuousOn V s)
    (hV_strict : ∀ x ∈ s, x ≠ xstar → V (T x) < V x)
    (hT_fix : T xstar = xstar) :
    Tendsto (fun n : ℕ ↦ T^[n] x₀) atTop (𝓝 xstar) := by
  have hV_dec : ∀ x ∈ s, V (T x) ≤ V x := fun x hxs ↦ by
    by_cases hx : x = xstar
    · rw [hx, hT_fix]
    · exact (hV_strict x hxs hx).le
  let orb : ℕ → X := fun n ↦ T^[n] x₀
  have horb_K : ∀ n : ℕ, orb n ∈ {x ∈ s | V x ≤ V x₀} := fun n ↦
    ⟨(hT_maps.iterate n) hx₀, iterate_le_of_nonincreasing hT_maps hV_dec hx₀ n⟩
  have hanti : Antitone (fun n : ℕ ↦ V (orb n)) :=
    antitone_iterate_of_nonincreasing hT_maps hV_dec hx₀
  have hbdd : BddBelow (Set.range (fun n : ℕ ↦ V (orb n))) := by
    obtain ⟨b, hb⟩ := hK.bddBelow_image (hV_cont.mono fun _ h ↦ h.1)
    refine ⟨b, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hb ⟨orb n, horb_K n, rfl⟩
  let L : ℝ := ⨅ n : ℕ, V (orb n)
  have hV_lim : Tendsto (fun n : ℕ ↦ V (orb n)) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti hbdd
  by_contra hnot
  obtain ⟨F, z, hF_neBot, hF_le, hzs, hz_ne, hcl_within⟩ :=
    exists_clusterPt_diff_of_not_tendsto hK horb_K hnot
  have hVz_eq : V z = L := by
    have h1 : Tendsto V (𝓝[s] z ⊓ Filter.map orb F) (𝓝 (V z)) :=
      (hV_cont z hzs).tendsto.mono_left inf_le_left
    have h2 : Tendsto V (𝓝[s] z ⊓ Filter.map orb F) (𝓝 L) :=
      (Filter.tendsto_map' (hV_lim.mono_left hF_le)).mono_left inf_le_right
    exact tendsto_nhds_unique h1 h2
  have hVTz_eq : V (T z) = L := by
    have hT_within : Tendsto T (𝓝[s] z) (𝓝[s] (T z)) :=
      (hT_cont z hzs).tendsto_nhdsWithin hT_maps
    have h1 : Tendsto (V ∘ T) (𝓝[s] z ⊓ Filter.map orb F) (𝓝 (V (T z))) :=
      ((hV_cont (T z) (hT_maps hzs)).tendsto.comp hT_within).mono_left inf_le_left
    have hV_shift : Tendsto (fun n : ℕ ↦ V (T (orb n))) atTop (𝓝 L) := by
      have hsub : (fun n : ℕ ↦ V (T (orb n))) = (fun n : ℕ ↦ V (orb n)) ∘ (· + 1) := by
        ext n
        simp [orb, Function.iterate_succ_apply']
      rw [hsub]
      exact hV_lim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (V ∘ T) (𝓝[s] z ⊓ Filter.map orb F) (𝓝 L) :=
      (Filter.tendsto_map' (f := V ∘ T) (g := orb) (hV_shift.mono_left hF_le)).mono_left
        inf_le_right
    exact tendsto_nhds_unique h1 h2
  have hlt : V (T z) < V z := hV_strict z hzs hz_ne
  linarith

/-- **Discrete Barbashin–Krasovskii global asymptotic stability** (cobounded norm coercivity,
continuous-map form): on a proper pseudometric space, if `s` is closed and `T`-invariant, `T` is
continuous on `s` with `T xstar = xstar`, and `V` is continuous, positive definite on `s`,
norm-coercive along `Bornology.cobounded X`, and strictly decreases along `T` on `s \ {xstar}`,
then `xstar` is globally asymptotically stable in `s` under `T`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_of_continuous_lyapunov_cobounded
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {T : X → X} {s : Set X} {V : X → ℝ} {xstar : X}
    (hs : IsClosed s) (hT_cont : ContinuousOn T s) (hV_cont : Continuous V)
    (hV_zero : V xstar = 0) (hV_pos : ∀ x ∈ s, x ≠ xstar → 0 < V x)
    (hrad : Tendsto (fun x ↦ ‖V x‖) (Bornology.cobounded X) atTop)
    (hT_maps : Set.MapsTo T s s) (hT_fix : T xstar = xstar)
    (hV_strict : ∀ x ∈ s, x ≠ xstar → V (T x) < V x) :
    IsDiscreteGloballyAsymptoticallyStableIn T s xstar := by
  have hV_dec : ∀ x ∈ s, V (T x) ≤ V x := fun x hxs ↦ by
    by_cases hx : x = xstar
    · rw [hx, hT_fix]
    · exact (hV_strict x hxs hx).le
  refine ⟨isDiscreteLyapunovStableIn_of_tendsto_cobounded hs hV_cont hV_zero hV_pos
    hrad hT_maps hV_dec, fun x₀ hx₀ ↦ ?_⟩
  have hK : IsCompact {x ∈ s | V x ≤ V x₀} :=
    isCompact_sublevel_of_tendsto_norm_cobounded hs hV_cont.continuousOn
      ⟨0, nonneg_on_of_zero_of_pos hV_zero hV_pos⟩ hrad (V x₀)
  exact tendsto_iterate_of_continuous_lyapunov hx₀ hT_maps hK hT_cont
    hV_cont.continuousOn hV_strict hT_fix

/-- **Discrete Barbashin–Krasovskii global asymptotic stability** (continuous-map form,
`V → ∞` along `Bornology.cobounded X`). -/
theorem isDiscreteGloballyAsymptoticallyStableIn_of_continuous_lyapunov
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {T : X → X} {s : Set X} {V : X → ℝ} {xstar : X}
    (hs : IsClosed s) (hT_cont : ContinuousOn T s) (hV_cont : Continuous V)
    (hV_zero : V xstar = 0) (hV_pos : ∀ x ∈ s, x ≠ xstar → 0 < V x)
    (hrad : Tendsto V (Bornology.cobounded X) atTop)
    (hT_maps : Set.MapsTo T s s) (hT_fix : T xstar = xstar)
    (hV_strict : ∀ x ∈ s, x ≠ xstar → V (T x) < V x) :
    IsDiscreteGloballyAsymptoticallyStableIn T s xstar :=
  isDiscreteGloballyAsymptoticallyStableIn_of_continuous_lyapunov_cobounded hs hT_cont
    hV_cont hV_zero hV_pos (tendsto_norm_cobounded_of_tendsto_atTop hrad) hT_maps hT_fix
    hV_strict

/-- Unconditional (`s = Set.univ`) **discrete Barbashin–Krasovskii global asymptotic stability**
in the continuous-map form on a proper pseudometric space. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_univ_of_continuous_lyapunov
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {T : X → X} {V : X → ℝ} {xstar : X}
    (hT_cont : Continuous T) (hV_cont : Continuous V)
    (hV_zero : V xstar = 0) (hV_pos : ∀ x : X, x ≠ xstar → 0 < V x)
    (hrad : Tendsto V (Bornology.cobounded X) atTop)
    (hT_fix : T xstar = xstar)
    (hV_strict : ∀ x : X, x ≠ xstar → V (T x) < V x) :
    IsDiscreteGloballyAsymptoticallyStableIn T Set.univ xstar :=
  isDiscreteGloballyAsymptoticallyStableIn_of_continuous_lyapunov isClosed_univ
    hT_cont.continuousOn hV_cont hV_zero (fun x _ hx ↦ hV_pos x hx) hrad
    (Set.mapsTo_univ _ _) hT_fix fun x _ hx ↦ hV_strict x hx

end DiscreteBarbashinContinuous

/-! ### 3. Discrete Barbashin–Krasovskii GAS — Compact-Dissipation Form -/

section DiscreteBarbashinDissipation

/-- **Discrete Barbashin–Krasovskii orbit convergence (compact-dissipation form)**: on any
topological space, without assuming continuity of `T`, if `x₀ ∈ s`, `s` is `T`-invariant,
`{x ∈ s | V x ≤ V x₀}` is compact, `V` and `W` are continuous on `s`, `W ≥ 0` on `s` with
`W > 0` on `s \ {xstar}`, and `V (T x) - V x ≤ -W x` on `s`, then `T^[n] x₀ → xstar`. -/
theorem tendsto_iterate_of_discrete_dissipation {X : Type*} [TopologicalSpace X]
    {T : X → X} {s : Set X} {V W : X → ℝ} {xstar x₀ : X}
    (hx₀ : x₀ ∈ s) (hT_maps : Set.MapsTo T s s)
    (hK : IsCompact {x ∈ s | V x ≤ V x₀})
    (hV_cont : ContinuousOn V s) (hW_cont : ContinuousOn W s)
    (hW_nonneg : ∀ x ∈ s, 0 ≤ W x) (hW_pos : ∀ x ∈ s, x ≠ xstar → 0 < W x)
    (hdec : ∀ x ∈ s, V (T x) - V x ≤ -W x) :
    Tendsto (fun n : ℕ ↦ T^[n] x₀) atTop (𝓝 xstar) := by
  have hV_dec : ∀ x ∈ s, V (T x) ≤ V x := fun x hxs ↦ by
    linarith [hdec x hxs, hW_nonneg x hxs]
  let orb : ℕ → X := fun n ↦ T^[n] x₀
  have horb_K : ∀ n : ℕ, orb n ∈ {x ∈ s | V x ≤ V x₀} := fun n ↦
    ⟨(hT_maps.iterate n) hx₀, iterate_le_of_nonincreasing hT_maps hV_dec hx₀ n⟩
  have hanti : Antitone (fun n : ℕ ↦ V (orb n)) :=
    antitone_iterate_of_nonincreasing hT_maps hV_dec hx₀
  have hbdd : BddBelow (Set.range (fun n : ℕ ↦ V (orb n))) := by
    obtain ⟨b, hb⟩ := hK.bddBelow_image (hV_cont.mono fun _ h ↦ h.1)
    refine ⟨b, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hb ⟨orb n, horb_K n, rfl⟩
  let L : ℝ := ⨅ n : ℕ, V (orb n)
  have hV_lim : Tendsto (fun n : ℕ ↦ V (orb n)) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti hbdd
  have hV_diff_lim : Tendsto (fun n : ℕ ↦ V (orb n) - V (orb (n + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using
      hV_lim.sub (hV_lim.comp (tendsto_add_atTop_nat 1))
  have hW_lim : Tendsto (fun n : ℕ ↦ W (orb n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ hW_nonneg (orb n) (horb_K n).1) (fun n ↦ ?_) hV_diff_lim
    have hstep := hdec (orb n) (horb_K n).1
    rw [show T (orb n) = orb (n + 1) from (Function.iterate_succ_apply' T n x₀).symm] at hstep
    linarith
  by_contra hnot
  obtain ⟨F, z, hF_neBot, hF_le, hzs, hz_ne, hcl_within⟩ :=
    exists_clusterPt_diff_of_not_tendsto hK horb_K hnot
  have hWz_zero : W z = 0 := by
    have h1 : Tendsto W (𝓝[s] z ⊓ Filter.map orb F) (𝓝 (W z)) :=
      (hW_cont z hzs).tendsto.mono_left inf_le_left
    have h2 : Tendsto W (𝓝[s] z ⊓ Filter.map orb F) (𝓝 0) :=
      (Filter.tendsto_map' (hW_lim.mono_left hF_le)).mono_left inf_le_right
    exact tendsto_nhds_unique h1 h2
  exact (hW_pos z hzs hz_ne).ne' hWz_zero

/-- **Discrete Barbashin–Krasovskii global asymptotic stability (compact-dissipation form,
cobounded norm coercivity)**: on a proper pseudometric space, without assuming continuity of `T`,
a continuous positive-definite radially coercive `V` and continuous positive-definite dissipation
rate `W` with `V (T x) - V x ≤ -W x` on closed `T`-invariant `s` imply global asymptotic
stability in `s`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_of_dissipation_cobounded
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {T : X → X} {s : Set X} {V W : X → ℝ} {xstar : X}
    (hs : IsClosed s) (hV_cont : Continuous V)
    (hV_zero : V xstar = 0) (hV_pos : ∀ x ∈ s, x ≠ xstar → 0 < V x)
    (hrad : Tendsto (fun x ↦ ‖V x‖) (Bornology.cobounded X) atTop)
    (hT_maps : Set.MapsTo T s s) (hW_cont : ContinuousOn W s)
    (hW_nonneg : ∀ x ∈ s, 0 ≤ W x) (hW_pos : ∀ x ∈ s, x ≠ xstar → 0 < W x)
    (hdec : ∀ x ∈ s, V (T x) - V x ≤ -W x) :
    IsDiscreteGloballyAsymptoticallyStableIn T s xstar := by
  have hV_dec : ∀ x ∈ s, V (T x) ≤ V x := fun x hxs ↦ by
    linarith [hdec x hxs, hW_nonneg x hxs]
  refine ⟨isDiscreteLyapunovStableIn_of_tendsto_cobounded hs hV_cont hV_zero hV_pos
    hrad hT_maps hV_dec, fun x₀ hx₀ ↦ ?_⟩
  have hK : IsCompact {x ∈ s | V x ≤ V x₀} :=
    isCompact_sublevel_of_tendsto_norm_cobounded hs hV_cont.continuousOn
      ⟨0, nonneg_on_of_zero_of_pos hV_zero hV_pos⟩ hrad (V x₀)
  exact tendsto_iterate_of_discrete_dissipation hx₀ hT_maps hK hV_cont.continuousOn
    hW_cont hW_nonneg hW_pos hdec

/-- **Discrete Barbashin–Krasovskii global asymptotic stability (compact-dissipation form,
`V → ∞` along `Bornology.cobounded X`)**, requiring no continuity of `T`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_of_dissipation
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {T : X → X} {s : Set X} {V W : X → ℝ} {xstar : X}
    (hs : IsClosed s) (hV_cont : Continuous V)
    (hV_zero : V xstar = 0) (hV_pos : ∀ x ∈ s, x ≠ xstar → 0 < V x)
    (hrad : Tendsto V (Bornology.cobounded X) atTop)
    (hT_maps : Set.MapsTo T s s) (hW_cont : ContinuousOn W s)
    (hW_nonneg : ∀ x ∈ s, 0 ≤ W x) (hW_pos : ∀ x ∈ s, x ≠ xstar → 0 < W x)
    (hdec : ∀ x ∈ s, V (T x) - V x ≤ -W x) :
    IsDiscreteGloballyAsymptoticallyStableIn T s xstar :=
  isDiscreteGloballyAsymptoticallyStableIn_of_dissipation_cobounded hs hV_cont hV_zero hV_pos
    (tendsto_norm_cobounded_of_tendsto_atTop hrad) hT_maps hW_cont hW_nonneg hW_pos hdec

/-- Unconditional (`s = Set.univ`) **discrete Barbashin–Krasovskii global asymptotic stability**
in the compact-dissipation form on a proper pseudometric space, requiring no continuity of `T`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_univ_of_dissipation
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {T : X → X} {V W : X → ℝ} {xstar : X}
    (hV_cont : Continuous V) (hV_zero : V xstar = 0)
    (hV_pos : ∀ x : X, x ≠ xstar → 0 < V x)
    (hrad : Tendsto V (Bornology.cobounded X) atTop)
    (hW_cont : Continuous W) (hW_nonneg : ∀ x : X, 0 ≤ W x)
    (hW_pos : ∀ x : X, x ≠ xstar → 0 < W x)
    (hdec : ∀ x : X, V (T x) - V x ≤ -W x) :
    IsDiscreteGloballyAsymptoticallyStableIn T Set.univ xstar :=
  isDiscreteGloballyAsymptoticallyStableIn_of_dissipation isClosed_univ hV_cont hV_zero
    (fun x _ hx ↦ hV_pos x hx) hrad (Set.mapsTo_univ _ _) hW_cont.continuousOn
    (fun x _ ↦ hW_nonneg x) (fun x _ hx ↦ hW_pos x hx) fun x _ ↦ hdec x

end DiscreteBarbashinDissipation

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section DiscreteLyapunovWitnesses

private lemma tendsto_sq_cobounded_real :
    Tendsto (fun x : ℝ ↦ x ^ 2) (Bornology.cobounded ℝ) atTop := by
  have hdist : Tendsto (fun x : ℝ ↦ dist x (0 : ℝ)) (Bornology.cobounded ℝ) atTop :=
    Metric.tendsto_dist_right_cobounded_atTop 0
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  refine (hsq.comp hdist).congr fun x ↦ ?_
  simp [sq_abs]

/-- **Non-vacuity witness (non-hyperbolic rational contraction)**: the smooth map
`T(x) = x / (1 + x ^ 2)` has `T'(0) = 1` (so linear stability tests are inconclusive), yet `0` is
globally asymptotically stable on `ℝ` via the quadratic Lyapunov function `V(x) = x ^ 2`. -/
theorem isDiscreteGloballyAsymptoticallyStable_cubicContraction :
    IsDiscreteGloballyAsymptoticallyStableIn (fun x : ℝ ↦ x / (1 + x ^ 2)) Set.univ 0 := by
  have hT_cont : Continuous (fun x : ℝ ↦ x / (1 + x ^ 2)) :=
    continuous_id.div (continuous_const.add (continuous_pow 2)) fun x ↦ by positivity
  refine isDiscreteGloballyAsymptoticallyStableIn_univ_of_continuous_lyapunov hT_cont
    (continuous_pow 2) (by norm_num) (fun x hx ↦ sq_pos_of_ne_zero hx)
    tendsto_sq_cobounded_real (by norm_num) fun x hx ↦ ?_
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hden : 1 < (1 + x ^ 2) ^ 2 := by nlinarith
  rw [div_pow]
  exact div_lt_self hx2 hden

/-- **Non-vacuity witness (discontinuous contraction via dissipation)**: the discontinuous
piecewise map `T(x) = x / 2` for `|x| ≤ 1` and `x / 3` for `|x| > 1` satisfies global asymptotic
stability at `0` via `V(x) = x ^ 2` and `W(x) = (3 / 4) * x ^ 2`. -/
theorem isDiscreteGloballyAsymptoticallyStable_discontinuousContraction :
    IsDiscreteGloballyAsymptoticallyStableIn
      (fun x : ℝ ↦ if |x| ≤ 1 then x / 2 else x / 3) Set.univ 0 := by
  let W : ℝ → ℝ := fun x ↦ (3 / 4 : ℝ) * x ^ 2
  have hW_cont : Continuous W := continuous_const.mul (continuous_pow 2)
  refine isDiscreteGloballyAsymptoticallyStableIn_univ_of_dissipation (continuous_pow 2)
    (by norm_num) (fun x hx ↦ sq_pos_of_ne_zero hx) tendsto_sq_cobounded_real hW_cont
    (fun x ↦ by dsimp [W]; positivity) (fun x hx ↦ by
      dsimp [W]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero hx)) fun x ↦ ?_
  by_cases hle : |x| ≤ 1
  · simp only [hle, ↓reduceIte, W]
    linarith [sq_nonneg x]
  · simp only [hle, ↓reduceIte, W]
    linarith [sq_nonneg x]

/-- **Sharpness witness (continuity / dissipation gap cannot be omitted)**: for the map
`T(x) = if 1 < x then (1 + x) / 2 else x / 2` and `V(x) = x ^ 2`, `V` is continuous, positive
definite, radially unbounded, and strictly decreasing (`V (T x) < V x` for all `x ≠ 0`), and `0` is
fixed and Lyapunov stable, yet `T^[n] 2 = 1 + (1 / 2) ^ n → 1 ≠ 0`, so global asymptotic
stability fails. -/
theorem strictLyapunov_not_convergent_of_discontinuous :
    let T : ℝ → ℝ := fun x ↦ if 1 < x then (1 + x) / 2 else x / 2
    let V : ℝ → ℝ := fun x ↦ x ^ 2
    Continuous V ∧ V 0 = 0 ∧ (∀ x : ℝ, x ≠ 0 → 0 < V x) ∧
      Tendsto V (Bornology.cobounded ℝ) atTop ∧
      T 0 = 0 ∧ (∀ x : ℝ, x ≠ 0 → V (T x) < V x) ∧
      IsDiscreteLyapunovStable T 0 ∧
      Tendsto (fun n : ℕ ↦ T^[n] 2) atTop (𝓝 1) ∧
      ¬ IsDiscreteGloballyAsymptoticallyStableIn T Set.univ 0 := by
  intro T V
  have hV_strict : ∀ x : ℝ, x ≠ 0 → V (T x) < V x := fun x hx ↦ by
    by_cases h1 : 1 < x
    · dsimp only [T, V]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1))]
      nlinarith
    · dsimp only [T, V]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
      nlinarith [sq_pos_of_ne_zero hx]
  have hV_dec : ∀ x : ℝ, V (T x) ≤ V x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; norm_num [T, V]
    · exact (hV_strict x hx).le
  have hstab : IsDiscreteLyapunovStable T 0 :=
    isDiscreteLyapunovStable_of_tendsto_atTop (continuous_pow 2) (by norm_num)
      (fun x hx ↦ sq_pos_of_ne_zero hx) tendsto_sq_cobounded_real hV_dec
  have horb : ∀ n : ℕ, T^[n] 2 = 1 + (1 / 2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hgt : 1 < 1 + (1 / 2 : ℝ) ^ n := lt_add_of_pos_right 1 (by positivity)
      dsimp only [T]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgt))]
      ring
  have hlim : Tendsto (fun n : ℕ ↦ T^[n] 2) atTop (𝓝 1) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [horb, add_zero] using tendsto_const_nhds.add hpow
  have hnot : ¬ IsDiscreteGloballyAsymptoticallyStableIn T Set.univ 0 := fun hgas ↦ by
    have h0 : Tendsto (fun n : ℕ ↦ T^[n] 2) atTop (𝓝 0) := hgas.2 2 (Set.mem_univ 2)
    exact one_ne_zero (tendsto_nhds_unique hlim h0)
  exact ⟨continuous_pow 2, by norm_num, fun x hx ↦ sq_pos_of_ne_zero hx,
    tendsto_sq_cobounded_real, by norm_num [T], hV_strict, hstab, hlim, hnot⟩

/-- **Sharpness witness (radial unboundedness / compact sublevels cannot be omitted)**: on the
closed set `s = {0} ∪ Set.Ici 1`, `T(0) = 0`, `T(x) = x + 1` (`x ≠ 0`) is continuous on `s`, and
`V(x) = min (max x 0) (1 / max x 1)` is continuous, positive definite, and strictly decreasing
along `T` on `s \ {0}`, yet `T^[n] 1 = n + 1` diverges. -/
theorem strictLyapunov_not_convergent_of_not_cobounded :
    let s : Set ℝ := {0} ∪ Set.Ici 1
    let T : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x + 1
    let V : ℝ → ℝ := fun x ↦ min (max x 0) (1 / max x 1)
    IsClosed s ∧ Set.MapsTo T s s ∧ ContinuousOn T s ∧ T 0 = 0 ∧
      Continuous V ∧ V 0 = 0 ∧ (∀ x ∈ s, x ≠ 0 → 0 < V x) ∧
      (∀ x ∈ s, x ≠ 0 → V (T x) < V x) ∧
      (∀ n : ℕ, T^[n] 1 = (n : ℝ) + 1) ∧
      ¬ IsDiscreteGloballyAsymptoticallyStableIn T s 0 := by
  intro s T V
  have hs_closed : IsClosed s := isClosed_singleton.union isClosed_Ici
  have hT_maps : Set.MapsTo T s s := fun x hx ↦ by
    rcases hx with rfl | hx1
    · left; simp [T]
    · right
      have hx0 : x ≠ 0 := by linarith [Set.mem_Ici.mp hx1]
      dsimp only [T]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx0 h))]
      exact Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hx1])
  have hT_cont : ContinuousOn T s := fun x hx ↦ by
    rcases hx with rfl | hx1
    · have hconst : ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) s 0 := continuousWithinAt_const
      refine hconst.congr_of_eventuallyEq ?_ (by simp [T])
      have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with y hy_ball hy_s
      rcases hy_s with rfl | hy1
      · simp [T]
      · exfalso
        have : |(y : ℝ)| < 1 / 2 := by simpa [Real.dist_eq] using hy_ball
        linarith [Set.mem_Ici.mp hy1, le_abs_self y]
    · have hadd : ContinuousAt (fun y : ℝ ↦ y + 1) x := continuousAt_id.add continuousAt_const
      have hx1' : 1 ≤ x := Set.mem_Ici.mp hx1
      have hx_ne : x ≠ 0 := by linarith
      refine hadd.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · have hioi : Set.Ioi (0 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith))
        filter_upwards [nhdsWithin_le_nhds hioi] with y hy0
        have hy_ne : y ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hy0)
        dsimp only [T]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hy_ne h))]
      · dsimp only [T]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx_ne h))]
  have hV_cont : Continuous V :=
    (continuous_id.max continuous_const).min
      (continuous_const.div (continuous_id.max continuous_const) fun x ↦ by
        linarith [le_max_right x (1 : ℝ)])
  have hV_ge_one : ∀ x : ℝ, 1 ≤ x → V x = 1 / x := fun x hx ↦ by
    dsimp only [V]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ x), max_eq_left hx]
    have hinv_le : 1 / x ≤ x := by
      have : 1 / x ≤ 1 := div_le_one_of_le₀ hx (by positivity)
      linarith
    exact min_eq_right hinv_le
  have hV_pos : ∀ x ∈ s, x ≠ 0 → 0 < V x := fun x hx hne ↦ by
    rcases hx with rfl | hx1
    · exact absurd rfl hne
    · have hx1' : 1 ≤ x := Set.mem_Ici.mp hx1
      rw [hV_ge_one x hx1']
      positivity
  have hV_strict : ∀ x ∈ s, x ≠ 0 → V (T x) < V x := fun x hx hne ↦ by
    rcases hx with rfl | hx1
    · exact absurd rfl hne
    · have hx1' : 1 ≤ x := Set.mem_Ici.mp hx1
      have hTx : T x = x + 1 := by
        dsimp only [T]
        exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))
      rw [hTx, hV_ge_one x hx1', hV_ge_one (x + 1) (by linarith)]
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have horb : ∀ n : ℕ, T^[n] 1 = (n : ℝ) + 1 := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [T]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
      push_cast
      ring
  have hnot : ¬ IsDiscreteGloballyAsymptoticallyStableIn T s 0 := fun hgas ↦ by
    have h0 : Tendsto (fun n : ℕ ↦ T^[n] 1) atTop (𝓝 0) := hgas.2 1 (Or.inr le_rfl)
    obtain ⟨N, hN⟩ := (h0.eventually (Iio_mem_nhds zero_lt_one)).exists
    have hge : (1 : ℝ) ≤ T^[N] 1 := by rw [horb N]; linarith [Nat.cast_nonneg (α := ℝ) N]
    linarith [Set.mem_Iio.mp hN]
  exact ⟨hs_closed, hT_maps, hT_cont, by norm_num [T], hV_cont, by norm_num [V],
    hV_pos, hV_strict, horb, hnot⟩

end DiscreteLyapunovWitnesses

end Dynamics
