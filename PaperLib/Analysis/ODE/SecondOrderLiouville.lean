/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Second-Order Characteristic Flows, Symplectic Euler Splitting, and $d$-Dimensional Liouville

Textbook-general well-posedness, uniqueness, semigroup cocycle laws, continuous dependence, and
$d$-dimensional Liouville Lebesgue-volume preservation for nonautonomous second-order ODE systems
`X'(t) = V(t)`, `V'(t) = E(t, X(t))` on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`
under joint spacetime continuity and compact-time uniform boundedness / spatial Lipschitz regularity
of `E`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Second-order vector field and canonical flow** (`PaperLib.Analysis.ODE.secondOrderField`,
   `PaperLib.Analysis.ODE.secondOrderFlow`): glued from `ODE.nonautFlow` on `[min τ t, max τ t]`,
   satisfying the within-interval ODE
   (`PaperLib.Analysis.ODE.hasDerivWithinAt_secondOrderFlow`), Grönwall uniqueness
   (`PaperLib.Analysis.ODE.eq_secondOrderFlow_of_hasDerivWithinAt`), semigroup cocycle
   (`PaperLib.Analysis.ODE.secondOrderFlow_comp`), and exponential continuous dependence
   (`PaperLib.Analysis.ODE.continuous_secondOrderFlow_initState`).
2. **Symplectic Euler splitting and $d$-dimensional Liouville theorem**
   (`PaperLib.Analysis.ODE.secondOrderFlowEquiv`,
   `PaperLib.Analysis.ODE.measurePreserving_secondOrderFlowEquiv`): drift-kick splitting
   preserving `volume` by shear invariance, uniform convergence on compact balls via discrete
   Grönwall, uniform preimage box confinement, and passing to the weak limit via compactly
   supported continuous test functions.

## Main declarations

* `PaperLib.Analysis.ODE.secondOrderField`, `PaperLib.Analysis.ODE.secondOrderField_def`
* `PaperLib.Analysis.ODE.secondOrderFlow`, `PaperLib.Analysis.ODE.secondOrderFlow_init`,
  `PaperLib.Analysis.ODE.hasDerivWithinAt_secondOrderFlow`,
  `PaperLib.Analysis.ODE.eq_secondOrderFlow_of_hasDerivWithinAt`,
  `PaperLib.Analysis.ODE.secondOrderFlow_comp`,
  `PaperLib.Analysis.ODE.continuous_secondOrderFlow_initState`
* `PaperLib.Analysis.ODE.secondOrderFlowEquiv`, `PaperLib.Analysis.ODE.secondOrderFlowEquiv_apply`,
  `PaperLib.Analysis.ODE.measurePreserving_secondOrderFlowEquiv`

## References

* J. K. Hale, *Ordinary Differential Equations*, 2nd ed., Krieger, 1980.
* E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer, 2006.
* R. Abraham and J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Benjamin/Cummings, 1978.
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Topology

namespace PaperLib.Analysis.ODE

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Second-order ODE vector field, flow, and cocycle properties -/

section SecondOrderFlow

/-- Second-order phase-space vector field `(x, v) ↦ (v, E t x)` on `Ed(d) × Ed(d)`. -/
@[expose] noncomputable def secondOrderField (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (t : ℝ)
    (p : Ed(d) × Ed(d)) : Ed(d) × Ed(d) := (p.2, E t p.1)

lemma secondOrderField_def (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (t : ℝ) (p : Ed(d) × Ed(d)) :
    secondOrderField d E t p = (p.2, E t p.1) := rfl

private theorem exists_compact_convex_Icc_superset {I K₀ : Set ℝ} {τ : ℝ} (hτ : τ ∈ I)
    (hI : Convex ℝ I) (hK₀I : K₀ ⊆ I) (hK₀ : IsCompact K₀) :
    ∃ a b : ℝ, a ≤ b ∧ Icc a b ⊆ I ∧ τ ∈ Icc a b ∧ K₀ ⊆ Icc a b := by
  rcases K₀.eq_empty_or_nonempty with rfl | hne
  · exact ⟨τ, τ, le_rfl, by simpa using hτ, ⟨le_rfl, le_rfl⟩, empty_subset _⟩
  · obtain ⟨a₀, haK, hmin⟩ := hK₀.exists_isMinOn hne continuousOn_id
    obtain ⟨b₀, hbK, hmax⟩ := hK₀.exists_isMaxOn hne continuousOn_id
    set lo := min τ a₀; set hi := max τ b₀
    have hloI : lo ∈ I := by
      dsimp only [lo]; rcases min_choice τ a₀ with h | h <;> rw [h]
      · exact hτ
      · exact hK₀I haK
    have hhiI : hi ∈ I := by
      dsimp only [hi]; rcases max_choice τ b₀ with h | h <;> rw [h]
      · exact hτ
      · exact hK₀I hbK
    exact ⟨lo, hi, (min_le_left τ a₀).trans (le_max_left τ b₀),
      hI.ordConnected.out hloI hhiI, ⟨min_le_left τ a₀, le_max_left τ b₀⟩,
      fun s hs ↦ ⟨(min_le_right τ a₀).trans (hmin hs), (hmax hs).trans (le_max_right τ b₀)⟩⟩

private theorem exists_compact_convex_nhdsWithin_Icc {I : Set ℝ} (hI : Convex ℝ I) {t : ℝ}
    (ht : t ∈ I) : ∃ K₀ ⊆ I, t ∈ K₀ ∧ IsCompact K₀ ∧ K₀ ∈ 𝓝[I] t := by
  by_cases ha : ∃ a ∈ I, a < t <;> by_cases hb : ∃ b ∈ I, t < b
  · obtain ⟨a, haI, hat⟩ := ha; obtain ⟨b, hbI, htb⟩ := hb
    exact ⟨Icc a b, hI.ordConnected.out haI hbI, ⟨hat.le, htb.le⟩, isCompact_Icc,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hat htb)⟩
  · obtain ⟨a, haI, hat⟩ := ha
    exact ⟨Icc a t, hI.ordConnected.out haI ht, right_mem_Icc.mpr hat.le, isCompact_Icc,
      mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hat,
        fun s hs ↦ ⟨hs.1.le, not_lt.mp fun hlt ↦ hb ⟨s, hs.2, hlt⟩⟩⟩⟩
  · obtain ⟨b, hbI, htb⟩ := hb
    exact ⟨Icc t b, hI.ordConnected.out ht hbI, left_mem_Icc.mpr htb.le, isCompact_Icc,
      mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, htb,
        fun s hs ↦ ⟨not_lt.mp fun hlt ↦ ha ⟨s, hs.2, hlt⟩, hs.1.le⟩⟩⟩
  · exact ⟨{t}, singleton_subset_iff.mpr ht, mem_singleton t, isCompact_singleton,
      mem_nhdsWithin.mpr ⟨univ, isOpen_univ, trivial, fun s hs ↦
        mem_singleton_iff.mpr (le_antisymm (not_lt.mp fun hlt ↦ hb ⟨s, hs.2, hlt⟩)
          (not_lt.mp fun hlt ↦ ha ⟨s, hs.2, hlt⟩))⟩⟩

private lemma continuousOn_secondOrderField {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {a b : ℝ}
    (hE : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (Icc a b ×ˢ univ)) :
    ContinuousOn (uncurry (secondOrderField d E)) (Icc a b ×ˢ univ) :=
  continuousOn_snd.snd.prodMk
    (hE.comp (continuousOn_fst.prodMk continuousOn_snd.fst) fun _ hp ↦ ⟨hp.1, mem_univ _⟩)

private lemma lip_secondOrderField {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {a b L : ℝ} (_hLnn : 0 ≤ L)
    (hL : ∀ s ∈ Icc a b, ∀ x y : Ed(d), ‖E s x - E s y‖ ≤ L * ‖x - y‖) :
    ∀ s ∈ Icc a b, ∀ p q : Ed(d) × Ed(d),
      ‖secondOrderField d E s p - secondOrderField d E s q‖ ≤ max 1 L * ‖p - q‖ := by
  intro s hs p q
  conv_lhs => rw [Prod.norm_def]
  refine max_le ?_ ?_
  · calc ‖(secondOrderField d E s p - secondOrderField d E s q).1‖
        = ‖(p - q).2‖ := rfl
      _ ≤ ‖p - q‖ := norm_snd_le (p - q)
      _ ≤ max 1 L * ‖p - q‖ := le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 L)
  · calc ‖(secondOrderField d E s p - secondOrderField d E s q).2‖
        = ‖E s p.1 - E s q.1‖ := rfl
      _ ≤ L * ‖p.1 - q.1‖ := hL s hs p.1 q.1
      _ ≤ max 1 L * ‖p - q‖ :=
          mul_le_mul (le_max_right 1 L) (norm_fst_le (p - q)) (norm_nonneg _) (by positivity)

/-- Canonical second-order ODE phase-space flow `t ↦ (X(t), V(t))` solving `X' = V`,
`V' = E t X` with `(X(τ), V(τ)) = p₀`, glued from `_root_.ODE.nonautFlow` on `[min τ t, max τ t]`.
-/
noncomputable def secondOrderFlow (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (τ : ℝ)
    (p₀ : Ed(d) × Ed(d)) (t : ℝ) : Ed(d) × Ed(d) :=
  _root_.ODE.nonautFlow (secondOrderField d E) (min τ t) (max τ t) τ p₀ t

@[simp, grind =] lemma secondOrderFlow_init (d : ℕ) (E : ℝ → Ed(d) → Ed(d)) (τ : ℝ)
    (p₀ : Ed(d) × Ed(d)) : secondOrderFlow d E τ p₀ τ = p₀ :=
  _root_.ODE.nonautFlow_init (secondOrderField d E) ⟨min_le_left _ _, le_max_left _ _⟩ p₀

private lemma secondOrderFlow_eq_nonautFlow {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {a b L τ t : ℝ}
    (hτ : τ ∈ Icc a b) (ht : t ∈ Icc a b) (hLnn : 0 ≤ L)
    (hE_cont : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y : Ed(d), ‖E s x - E s y‖ ≤ L * ‖x - y‖)
    (p₀ : Ed(d) × Ed(d)) :
    secondOrderFlow d E τ p₀ t = _root_.ODE.nonautFlow (secondOrderField d E) a b τ p₀ t := by
  have hsub : Icc (min τ t) (max τ t) ⊆ Icc a b := by
    simpa only [uIcc] using uIcc_subset_Icc hτ ht
  have hEc_sub : ContinuousOn (uncurry (secondOrderField d E))
      (Icc (min τ t) (max τ t) ×ˢ univ) :=
    (continuousOn_secondOrderField hE_cont).mono (prod_mono_left hsub)
  have hLip_sub : ∀ s ∈ Icc (min τ t) (max τ t), ∀ p q : Ed(d) × Ed(d),
      ‖secondOrderField d E s p - secondOrderField d E s q‖ ≤ max 1 L * ‖p - q‖ :=
    fun s hs ↦ lip_secondOrderField hLnn hE_lip s (hsub hs)
  have hτ_sub : τ ∈ Icc (min τ t) (max τ t) := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_sub : t ∈ Icc (min τ t) (max τ t) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hc_sub : ContinuousOn (_root_.ODE.nonautFlow (secondOrderField d E) a b τ p₀)
      (Icc (min τ t) (max τ t)) :=
    (_root_.ODE.continuousOn_nonautFlow hτ (continuousOn_secondOrderField hE_cont)
      (lip_secondOrderField hLnn hE_lip) p₀).mono hsub
  exact (_root_.ODE.eq_nonautFlow_of_hasDerivWithinAt hτ_sub hEc_sub hLip_sub hc_sub
    (_root_.ODE.nonautFlow_init _ hτ p₀)
    (fun s hs ↦ (_root_.ODE.hasDerivWithinAt_nonautFlow hτ (continuousOn_secondOrderField hE_cont)
      (lip_secondOrderField hLnn hE_lip) p₀ (hsub hs)).mono hsub) ht_sub).symm

/-- Within-interval derivative of `secondOrderFlow` on any convex `I ⊆ ℝ`. -/
theorem hasDerivWithinAt_secondOrderFlow {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hE_cont : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (I ×ˢ univ))
    (hE_bdd : ∀ K ⊆ I, IsCompact K →
      ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
        (∀ s ∈ K, ∀ x : Ed(d), ‖E s x‖ ≤ B) ∧
        (∀ s ∈ K, ∀ x y : Ed(d), ‖E s x - E s y‖ ≤ L * ‖x - y‖))
    {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) (p₀ : Ed(d) × Ed(d)) :
    HasDerivWithinAt (secondOrderFlow d E τ p₀)
      (secondOrderField d E t (secondOrderFlow d E τ p₀ t)) I t := by
  by_cases hInt : I.Nontrivial
  · obtain ⟨K₀, hK₀I, htK₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_convex_nhdsWithin_Icc hI ht
    obtain ⟨a, b, _, hIccI, hτab, hK₀ab⟩ :=
      exists_compact_convex_Icc_superset hτ hI hK₀I hK₀_comp
    obtain ⟨_, L, _, hLnn, _, hLip⟩ := hE_bdd (Icc a b) hIccI isCompact_Icc
    have hEc : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (Icc a b ×ˢ univ) :=
      hE_cont.mono (prod_mono_left hIccI)
    have hder := _root_.ODE.hasDerivWithinAt_nonautFlow hτab (continuousOn_secondOrderField hEc)
      (lip_secondOrderField hLnn hLip) p₀ (hK₀ab htK₀)
    have hev : _root_.ODE.nonautFlow (secondOrderField d E) a b τ p₀ =ᶠ[𝓝[I] t]
        secondOrderFlow d E τ p₀ := by
      filter_upwards [mem_of_superset hK₀_nhds hK₀ab] with s hs
      exact (secondOrderFlow_eq_nonautFlow hτab hs hLnn hEc hLip p₀).symm
    rw [← secondOrderFlow_eq_nonautFlow hτab (hK₀ab htK₀) hLnn hEc hLip p₀] at hder
    exact (hder.mono_of_mem_nhdsWithin (mem_of_superset hK₀_nhds hK₀ab)).congr_of_eventuallyEq
      hev.symm (secondOrderFlow_eq_nonautFlow hτab (hK₀ab htK₀) hLnn hEc hLip p₀)
  · have hI_eq : I = {t} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨ht, fun y hy ↦ by_contra fun hne ↦ hInt ⟨y, hy, t, ht, hne⟩⟩
    rw [hI_eq, hasDerivWithinAt_iff_tendsto_slope]; simp

/-- Uniqueness of solutions to `γ' = secondOrderField d E t (γ t)` on convex `I`. -/
theorem eq_secondOrderFlow_of_hasDerivWithinAt {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hE_cont : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (I ×ˢ univ))
    (hE_bdd : ∀ K ⊆ I, IsCompact K →
      ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
        (∀ s ∈ K, ∀ x : Ed(d), ‖E s x‖ ≤ B) ∧
        (∀ s ∈ K, ∀ x y : Ed(d), ‖E s x - E s y‖ ≤ L * ‖x - y‖))
    {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) {p₀ : Ed(d) × Ed(d)} {γ : ℝ → Ed(d) × Ed(d)}
    (hγ_init : γ τ = p₀)
    (hγ_deriv : ∀ s ∈ I, HasDerivWithinAt γ (secondOrderField d E s (γ s)) I s) :
    γ t = secondOrderFlow d E τ p₀ t := by
  have hsub : Icc (min τ t) (max τ t) ⊆ I := by
    simpa only [uIcc] using hI.ordConnected.uIcc_subset hτ ht
  obtain ⟨_, L, _, hLnn, _, hLip⟩ := hE_bdd (Icc (min τ t) (max τ t)) hsub isCompact_Icc
  have hEc : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2)
      (Icc (min τ t) (max τ t) ×ˢ univ) := hE_cont.mono (prod_mono_left hsub)
  exact _root_.ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨min_le_left _ _, le_max_left _ _⟩
    (continuousOn_secondOrderField hEc) (lip_secondOrderField hLnn hLip)
    (fun s hs ↦ ((hγ_deriv s (hsub hs)).mono hsub).continuousWithinAt) hγ_init
    (fun s hs ↦ (hγ_deriv s (hsub hs)).mono hsub) ⟨min_le_right _ _, le_max_right _ _⟩

/-- Semigroup cocycle law for `secondOrderFlow` on convex `I`. -/
theorem secondOrderFlow_comp {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ} (hI : Convex ℝ I)
    (hE_cont : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (I ×ˢ univ))
    (hE_bdd : ∀ K ⊆ I, IsCompact K →
      ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
        (∀ s ∈ K, ∀ x : Ed(d), ‖E s x‖ ≤ B) ∧
        (∀ s ∈ K, ∀ x y : Ed(d), ‖E s x - E s y‖ ≤ L * ‖x - y‖))
    {τ t s : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) (hs : s ∈ I) (p₀ : Ed(d) × Ed(d)) :
    secondOrderFlow d E t (secondOrderFlow d E τ p₀ t) s = secondOrderFlow d E τ p₀ s := by
  set a := min τ (min t s); set b := max τ (max t s)
  have hτab : τ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have htab : t ∈ Icc a b :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
  have hsab : s ∈ Icc a b :=
    ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hsub : Icc a b ⊆ I := by
    have haI : a ∈ I := by
      dsimp only [a]; rcases min_choice τ (min t s) with h | h <;> rw [h]
      · exact hτ
      · rcases min_choice t s with h' | h' <;> rw [h'] <;> assumption
    have hbI : b ∈ I := by
      dsimp only [b]; rcases max_choice τ (max t s) with h | h <;> rw [h]
      · exact hτ
      · rcases max_choice t s with h' | h' <;> rw [h'] <;> assumption
    exact hI.ordConnected.out haI hbI
  obtain ⟨_, L, _, hLnn, _, hLip⟩ := hE_bdd (Icc a b) hsub isCompact_Icc
  have hEc : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (Icc a b ×ˢ univ) :=
    hE_cont.mono (prod_mono_left hsub)
  rw [secondOrderFlow_eq_nonautFlow hτab htab hLnn hEc hLip,
    secondOrderFlow_eq_nonautFlow htab hsab hLnn hEc hLip,
    secondOrderFlow_eq_nonautFlow hτab hsab hLnn hEc hLip]
  exact _root_.ODE.nonautFlow_comp hτab htab hsab (continuousOn_secondOrderField hEc)
    (lip_secondOrderField hLnn hLip) p₀

/-- Continuous dependence of `secondOrderFlow` on initial phase-space state `p₀`. -/
theorem continuous_secondOrderFlow_initState {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hE_cont : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (I ×ˢ univ))
    (hE_bdd : ∀ K ⊆ I, IsCompact K →
      ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
        (∀ s ∈ K, ∀ x : Ed(d), ‖E s x‖ ≤ B) ∧
        (∀ s ∈ K, ∀ x y : Ed(d), ‖E s x - E s y‖ ≤ L * ‖x - y‖))
    {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) :
    Continuous (fun p : Ed(d) × Ed(d) ↦ secondOrderFlow d E τ p t) := by
  have hsub : Icc (min τ t) (max τ t) ⊆ I := by
    simpa only [uIcc] using hI.ordConnected.uIcc_subset hτ ht
  obtain ⟨_, L, _, hLnn, _, hLip⟩ := hE_bdd _ hsub isCompact_Icc
  have hEc : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2)
      (Icc (min τ t) (max τ t) ×ˢ univ) := hE_cont.mono (prod_mono_left hsub)
  rw [Metric.continuous_iff]
  intro p ε hε
  set C := Real.exp (max 1 L * |t - τ|)
  have hC_pos : 0 < C := Real.exp_pos _
  refine ⟨ε / C, div_pos hε hC_pos, fun q hq ↦ ?_⟩
  have hdist := _root_.ODE.dist_nonautFlow_self_le (F := secondOrderField d E)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    (continuousOn_secondOrderField hEc) (lip_secondOrderField hLnn hLip) q p
  calc dist (secondOrderFlow d E τ q t) (secondOrderFlow d E τ p t)
      ≤ dist q p * C := hdist
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hq hC_pos
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

/-- Measurable phase-space equivalence induced by `secondOrderFlow` from `τ` to `t`. -/
noncomputable def secondOrderFlowEquiv {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hE_cont : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (I ×ˢ univ))
    (hE_bdd : ∀ K ⊆ I, IsCompact K →
      ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
        (∀ s ∈ K, ∀ x : Ed(d), ‖E s x‖ ≤ B) ∧
        (∀ s ∈ K, ∀ x y : Ed(d), ‖E s x - E s y‖ ≤ L * ‖x - y‖))
    {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) : (Ed(d) × Ed(d)) ≃ᵐ (Ed(d) × Ed(d)) where
  toFun p := secondOrderFlow d E τ p t
  invFun p := secondOrderFlow d E t p τ
  left_inv p := by simp [secondOrderFlow_comp hI hE_cont hE_bdd hτ ht hτ]
  right_inv p := by simp [secondOrderFlow_comp hI hE_cont hE_bdd ht hτ ht]
  measurable_toFun :=
    (continuous_secondOrderFlow_initState hI hE_cont hE_bdd hτ ht).measurable
  measurable_invFun :=
    (continuous_secondOrderFlow_initState hI hE_cont hE_bdd ht hτ).measurable

@[simp] lemma secondOrderFlowEquiv_apply {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hE_cont : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (I ×ˢ univ))
    (hE_bdd : ∀ K ⊆ I, IsCompact K →
      ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
        (∀ s ∈ K, ∀ x : Ed(d), ‖E s x‖ ≤ B) ∧
        (∀ s ∈ K, ∀ x y : Ed(d), ‖E s x - E s y‖ ≤ L * ‖x - y‖))
    {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) (p : Ed(d) × Ed(d)) :
    secondOrderFlowEquiv hI hE_cont hE_bdd hτ ht p = secondOrderFlow d E τ p t := by
  unfold secondOrderFlowEquiv; rfl

end SecondOrderFlow

/-! ### 2. Symplectic Euler splitting and $d$-dimensional Liouville theorem -/

section SymplecticEulerLiouville

private def vpDriftStep {d : ℕ} (h : ℝ) (p : Ed(d) × Ed(d)) : Ed(d) × Ed(d) :=
  (p.1 + h • p.2, p.2)

private def vpKickStep {d : ℕ} (E : ℝ → Ed(d) → Ed(d)) (s h : ℝ)
    (p : Ed(d) × Ed(d)) : Ed(d) × Ed(d) := (p.1, p.2 + h • E s p.1)

private def vpSympStep {d : ℕ} (E : ℝ → Ed(d) → Ed(d)) (s h : ℝ)
    (p : Ed(d) × Ed(d)) : Ed(d) × Ed(d) := vpKickStep E s h (vpDriftStep h p)

private def vpSympStepInv {d : ℕ} (E : ℝ → Ed(d) → Ed(d)) (s h : ℝ)
    (p : Ed(d) × Ed(d)) : Ed(d) × Ed(d) := vpDriftStep (-h) (vpKickStep E s (-h) p)

private def vpSympEulerIter {d : ℕ} (E : ℝ → Ed(d) → Ed(d)) (t₀ h : ℝ) :
    ℕ → Ed(d) × Ed(d) → Ed(d) × Ed(d)
  | 0, p => p
  | k + 1, p => vpSympStep E (t₀ + (k : ℝ) * h) h (vpSympEulerIter E t₀ h k p)

private def vpSympEulerIterInv {d : ℕ} (E : ℝ → Ed(d) → Ed(d)) (t₀ h : ℝ) :
    ℕ → Ed(d) × Ed(d) → Ed(d) × Ed(d)
  | 0, p => p
  | k + 1, p => vpSympEulerIterInv E t₀ h k (vpSympStepInv E (t₀ + (k : ℝ) * h) h p)

private noncomputable def vpSympEuler {d : ℕ} (E : ℝ → Ed(d) → Ed(d)) (t₀ t : ℝ) (N : ℕ)
    (p : Ed(d) × Ed(d)) : Ed(d) × Ed(d) :=
  vpSympEulerIter E t₀ ((t - t₀) / N) N p

private noncomputable def vpSympEulerInv {d : ℕ} (E : ℝ → Ed(d) → Ed(d)) (t₀ t : ℝ) (N : ℕ)
    (p : Ed(d) × Ed(d)) : Ed(d) × Ed(d) :=
  vpSympEulerIterInv E t₀ ((t - t₀) / N) N p

private lemma vpSympEulerIterInv_comp {d : ℕ} (E : ℝ → Ed(d) → Ed(d)) (t₀ h : ℝ) :
    ∀ k : ℕ, ∀ p : Ed(d) × Ed(d),
      vpSympEulerIterInv E t₀ h k (vpSympEulerIter E t₀ h k p) = p
  | 0, _ => rfl
  | k + 1, p => by
    simp only [vpSympEulerIterInv, vpSympEulerIter, vpSympStepInv, vpSympStep,
      vpKickStep, vpDriftStep, neg_smul, add_neg_cancel_right]
    exact vpSympEulerIterInv_comp E t₀ h k p

private lemma vpSympEulerIter_comp_inv {d : ℕ} (E : ℝ → Ed(d) → Ed(d)) (t₀ h : ℝ) :
    ∀ k : ℕ, ∀ p : Ed(d) × Ed(d),
      vpSympEulerIter E t₀ h k (vpSympEulerIterInv E t₀ h k p) = p
  | 0, _ => rfl
  | k + 1, p => by
    simp only [vpSympEulerIter, vpSympEulerIterInv, vpSympStep, vpSympStepInv]
    rw [vpSympEulerIter_comp_inv E t₀ h k]
    simp only [vpDriftStep, vpKickStep, neg_smul]
    have hx : p.1 + -(h • (p.2 + -(h • E (t₀ + (k : ℝ) * h) p.1))) +
        h • (p.2 + -(h • E (t₀ + (k : ℝ) * h) p.1)) = p.1 := by module
    refine Prod.ext (by dsimp only; exact hx) ?_
    dsimp only; rw [hx]; module

private lemma measurePreserving_vpDriftStep {d : ℕ} (h : ℝ) :
    MeasurePreserving (vpDriftStep (d := d) h) volume volume := by
  rw [Measure.volume_eq_prod]
  have hskew : MeasurePreserving (fun p : Ed(d) × Ed(d) ↦ (p.1, p.2 + h • p.1))
      (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.skew_product (MeasurePreserving.id volume) (by fun_prop)
      (Eventually.of_forall fun v ↦ (measurePreserving_add_right volume (h • v)).map_eq)
  rw [show vpDriftStep (d := d) h =
    Prod.swap ∘ (fun p : Ed(d) × Ed(d) ↦ (p.1, p.2 + h • p.1)) ∘ Prod.swap from rfl]
  exact Measure.measurePreserving_swap.comp (hskew.comp Measure.measurePreserving_swap)

private lemma measurePreserving_vpKickStep {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {s : ℝ}
    (hE_meas : Measurable (E s)) (h : ℝ) :
    MeasurePreserving (vpKickStep E s h) volume volume := by
  rw [Measure.volume_eq_prod]
  exact MeasurePreserving.skew_product (MeasurePreserving.id volume) (by fun_prop)
    (Eventually.of_forall fun x ↦ (measurePreserving_add_right volume (h • E s x)).map_eq)

private lemma sympGrid_mem_Icc {a b t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    t₀ + (j : ℝ) * ((t - t₀) / (N : ℝ)) ∈ Icc a b := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set θ : ℝ := (j : ℝ) / (N : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hj)
  rw [show t₀ + (j : ℝ) * ((t - t₀) / (N : ℝ)) = (1 - θ) * t₀ + θ * t by dsimp only [θ]; ring]
  exact (convex_Icc a b) ht₀ ht (sub_nonneg.mpr hθ1) hθ0 (by ring)

private lemma continuous_vpSympEuler {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {a b t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (Icc a b ×ˢ univ)) (N : ℕ) :
    Continuous (vpSympEuler E t₀ t N) ∧ Continuous (vpSympEulerInv E t₀ t N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨(show vpSympEuler E t₀ t 0 = id from rfl) ▸ continuous_id,
      (show vpSympEulerInv E t₀ t 0 = id from rfl) ▸ continuous_id⟩
  · have hE_slice : ∀ s ∈ Icc a b, Continuous (E s) := fun s hs ↦
      hE_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨hs, mem_univ x⟩
    have hfwd : ∀ m ≤ N, Continuous (vpSympEulerIter E t₀ ((t - t₀) / N) m) := by
      intro m hm; induction m with
      | zero => exact continuous_id
      | succ m ih =>
        have hEc := hE_slice _ (sympGrid_mem_Icc ht₀ ht hN (Nat.lt_of_succ_le hm).le)
        exact (by unfold vpSympStep vpKickStep vpDriftStep; fun_prop : Continuous
          (vpSympStep E (t₀ + (m : ℝ) * ((t - t₀) / N)) ((t - t₀) / N))).comp
          (ih (Nat.le_of_succ_le hm))
    have hinv : ∀ m ≤ N, Continuous (vpSympEulerIterInv E t₀ ((t - t₀) / N) m) := by
      intro m hm; induction m with
      | zero => exact continuous_id
      | succ m ih =>
        have hEc := hE_slice _ (sympGrid_mem_Icc ht₀ ht hN (Nat.lt_of_succ_le hm).le)
        exact (ih (Nat.le_of_succ_le hm)).comp
          (by unfold vpSympStepInv vpKickStep vpDriftStep; fun_prop : Continuous
            (vpSympStepInv E (t₀ + (m : ℝ) * ((t - t₀) / N)) ((t - t₀) / N)))
    exact ⟨hfwd N le_rfl, hinv N le_rfl⟩

private lemma measurePreserving_vpSympEuler {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {a b t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hE_cont : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (Icc a b ×ˢ univ)) (N : ℕ) :
    MeasurePreserving (vpSympEuler E t₀ t N) volume volume := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact (show vpSympEuler E t₀ t 0 = id from rfl) ▸ MeasurePreserving.id volume
  · have hE_slice : ∀ s ∈ Icc a b, Continuous (E s) := fun s hs ↦
      hE_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨hs, mem_univ x⟩
    have hiter : ∀ m ≤ N,
        MeasurePreserving (vpSympEulerIter E t₀ ((t - t₀) / N) m) volume volume := by
      intro m hm; induction m with
      | zero => exact MeasurePreserving.id volume
      | succ m ih =>
        have hEm := (hE_slice _ (sympGrid_mem_Icc ht₀ ht hN (Nat.lt_of_succ_le hm).le)).measurable
        exact ((measurePreserving_vpKickStep hEm _).comp (measurePreserving_vpDriftStep _)).comp
          (ih (Nat.le_of_succ_le hm))
    exact hiter N le_rfl

private lemma discrete_gronwall {e : ℕ → ℝ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h0 : e 0 = 0) (hstep : ∀ k, e (k + 1) ≤ (1 + α) * e k + β) :
    ∀ k, e k ≤ (k : ℝ) * β * Real.exp ((k : ℝ) * α) := by
  have h1α : 0 ≤ 1 + α := by linarith
  have hexp_ge : 1 + α ≤ Real.exp α := (add_comm 1 α).trans_le (Real.add_one_le_exp α)
  have hle : ∀ k, e k ≤ (k : ℝ) * β * (1 + α) ^ k := by
    intro k; induction k with
    | zero => simp [h0]
    | succ k ih =>
      have hk1 : (1 : ℝ) ≤ (1 + α) ^ (k + 1) := one_le_pow₀ (by linarith)
      calc e (k + 1) ≤ (1 + α) * e k + β := hstep k
        _ ≤ (1 + α) * ((k : ℝ) * β * (1 + α) ^ k) + β :=
            add_le_add (mul_le_mul_of_nonneg_left ih h1α) le_rfl
        _ = (k : ℝ) * β * (1 + α) ^ (k + 1) + β * 1 := by rw [pow_succ]; ring
        _ ≤ (k : ℝ) * β * (1 + α) ^ (k + 1) + β * (1 + α) ^ (k + 1) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hk1 hβ)
        _ = ((k + 1 : ℕ) : ℝ) * β * (1 + α) ^ (k + 1) := by push_cast; ring
  intro k
  have hpow : (1 + α) ^ k ≤ Real.exp ((k : ℝ) * α) := by
    calc (1 + α) ^ k ≤ Real.exp α ^ k := pow_le_pow_left₀ h1α hexp_ge k
      _ = Real.exp ((k : ℝ) * α) := by rw [← Real.exp_natCast_mul]
  exact (hle k).trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg k) hβ))

private lemma vpSympStep_lip {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {s h L : ℝ} (hL : 0 ≤ L)
    (hh : |h| ≤ 1) (hEs_lip : ∀ x y : Ed(d), ‖E s x - E s y‖ ≤ L * ‖x - y‖)
    (y z : Ed(d) × Ed(d)) :
    ‖vpSympStep E s h y - vpSympStep E s h z‖ ≤
      (1 + |h| * max 1 L * (1 + max 1 L)) * ‖y - z‖ := by
  set K := max 1 L; set dn := ‖y - z‖
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 L)
  have hdn : 0 ≤ dn := norm_nonneg _
  rw [Prod.norm_def]
  have hdrift : ‖(y.1 + h • y.2) - (z.1 + h • z.2)‖ ≤ (1 + |h|) * dn := by
    rw [show (y.1 + h • y.2) - (z.1 + h • z.2) = (y.1 - z.1) + h • (y.2 - z.2) by module]
    calc ‖(y.1 - z.1) + h • (y.2 - z.2)‖
        ≤ ‖y.1 - z.1‖ + |h| * ‖y.2 - z.2‖ := by
          have htri := norm_add_le (y.1 - z.1) (h • (y.2 - z.2))
          rwa [norm_smul, Real.norm_eq_abs] at htri
      _ ≤ dn + |h| * dn := add_le_add (le_max_left _ _)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      _ = (1 + |h|) * dn := by ring
  have h1K : 1 ≤ K * (1 + K) := by nlinarith [le_max_left 1 L]
  have h1_le : (1 + |h|) * dn ≤ (1 + |h| * K * (1 + K)) * dn :=
    mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg h, le_max_left 1 L]) hdn
  have hkick : ‖(y.2 + h • E s (y.1 + h • y.2)) - (z.2 + h • E s (z.1 + h • z.2))‖ ≤
      (1 + |h| * K * (1 + K)) * dn := by
    rw [show (y.2 + h • E s (y.1 + h • y.2)) - (z.2 + h • E s (z.1 + h • z.2)) =
      (y.2 - z.2) + h • (E s (y.1 + h • y.2) - E s (z.1 + h • z.2)) by module]
    have hE := (hEs_lip _ _).trans (mul_le_mul_of_nonneg_left hdrift hL)
    have hMK : L * (1 + |h|) ≤ K * (1 + K) :=
      mul_le_mul (le_max_right 1 L) (by linarith [le_max_left 1 L]) (by positivity) hKpos.le
    have hE' : L * ((1 + |h|) * dn) ≤ K * ((1 + K) * dn) := by
      have := mul_le_mul_of_nonneg_right hMK hdn; linarith
    calc ‖(y.2 - z.2) + h • (E s (y.1 + h • y.2) - E s (z.1 + h • z.2))‖
        ≤ ‖y.2 - z.2‖ + |h| * ‖E s (y.1 + h • y.2) - E s (z.1 + h • z.2)‖ := by
          have htri := norm_add_le (y.2 - z.2) (h • (E s (y.1 + h • y.2) - E s (z.1 + h • z.2)))
          rwa [norm_smul, Real.norm_eq_abs] at htri
      _ ≤ dn + |h| * (K * ((1 + K) * dn)) :=
          add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left (hE.trans hE') (abs_nonneg _))
      _ = (1 + |h| * K * (1 + K)) * dn := by ring
  exact max_le (hdrift.trans h1_le) hkick

private lemma abs_sub_le_of_mem_uIcc {s₁ s₂ r : ℝ} (hr : r ∈ uIcc s₁ s₂) :
    |r - s₁| ≤ |s₂ - s₁| := by
  rcases le_total s₁ s₂ with hle | hle
  · rw [uIcc_of_le hle] at hr
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [hr.2]
  · rw [uIcc_of_ge hle] at hr
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [hr.1]

private lemma nonautFlow_fst_snd_integral {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {a b L s₁ : ℝ}
    (hs₁ : s₁ ∈ Icc a b) (hLnn : 0 ≤ L)
    (hE_cont : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y : Ed(d), ‖E s x - E s y‖ ≤ L * ‖x - y‖) (z : Ed(d) × Ed(d)) :
    let γ := _root_.ODE.nonautFlow (secondOrderField d E) a b s₁ z
    ContinuousOn γ (Icc a b) ∧
      (∀ s ∈ Icc a b, (γ s).1 = z.1 + ∫ r in s₁..s, (γ r).2) ∧
      (∀ s ∈ Icc a b, (γ s).2 = z.2 + ∫ r in s₁..s, E r (γ r).1) := by
  intro γ
  have hcF := continuousOn_secondOrderField hE_cont
  have hcont : ContinuousOn γ (Icc a b) :=
    _root_.ODE.continuousOn_nonautFlow hs₁ hcF (lip_secondOrderField hLnn hE_lip) z
  have hcG : ContinuousOn (fun r ↦ secondOrderField d E r (γ r)) (Icc a b) :=
    hcF.comp (continuousOn_id.prodMk hcont) fun r hr ↦ ⟨hr, mem_univ _⟩
  refine ⟨hcont, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hI := (hcG.mono (uIcc_subset_Icc hs₁ hs)).intervalIntegrable (μ := volume)
    have h1 := congrArg (ContinuousLinearMap.fst ℝ Ed(d) Ed(d))
      (_root_.ODE.nonautFlow_eq_integral hs₁ hcF (lip_secondOrderField hLnn hE_lip) z hs)
    rw [map_add, ← (ContinuousLinearMap.fst ℝ Ed(d) Ed(d)).intervalIntegral_comp_comm hI] at h1
    exact h1
  · have hI := (hcG.mono (uIcc_subset_Icc hs₁ hs)).intervalIntegrable (μ := volume)
    have h2 := congrArg (ContinuousLinearMap.snd ℝ Ed(d) Ed(d))
      (_root_.ODE.nonautFlow_eq_integral hs₁ hcF (lip_secondOrderField hLnn hE_lip) z hs)
    rw [map_add, ← (ContinuousLinearMap.snd ℝ Ed(d) Ed(d)).intervalIntegral_comp_comm hI] at h2
    exact h2

private lemma vpSympStep_trunc {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {a b L B s₁ s₂ Vmax Xmax δ η : ℝ}
    (hs₁ : s₁ ∈ Icc a b) (hs₂ : s₂ ∈ Icc a b) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hVmax : 0 ≤ Vmax) (_hη : 0 < η)
    (hE_cont : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y : Ed(d), ‖E s x - E s y‖ ≤ L * ‖x - y‖)
    (hE_bdd : ∀ s ∈ Icc a b, ∀ x : Ed(d), ‖E s x‖ ≤ B)
    (hδ : ∀ p ∈ Icc a b ×ˢ closedBall (0 : Ed(d)) Xmax,
      ∀ q ∈ Icc a b ×ˢ closedBall (0 : Ed(d)) Xmax,
      dist p q < δ → ‖E p.1 p.2 - E q.1 q.2‖ ≤ η / 2)
    {z : Ed(d) × Ed(d)}
    (hγV : ∀ s ∈ uIcc s₁ s₂,
      ‖(_root_.ODE.nonautFlow (secondOrderField d E) a b s₁ z s).2‖ ≤ Vmax)
    (hγX : ∀ s ∈ uIcc s₁ s₂,
      (_root_.ODE.nonautFlow (secondOrderField d E) a b s₁ z s).1 ∈ closedBall (0 : Ed(d)) Xmax)
    (hh_δ : |s₂ - s₁| < δ) (hhV_δ : |s₂ - s₁| * Vmax < δ)
    (hhB : |s₂ - s₁| * B ≤ η) (hhLV : |s₂ - s₁| * L * Vmax ≤ η / 2) :
    ‖vpSympStep E s₁ (s₂ - s₁) z - _root_.ODE.nonautFlow (secondOrderField d E) a b s₁ z s₂‖ ≤
      |s₂ - s₁| * η := by
  set h := s₂ - s₁
  set γ := _root_.ODE.nonautFlow (secondOrderField d E) a b s₁ z
  have hsub : uIcc s₁ s₂ ⊆ Icc a b := uIcc_subset_Icc hs₁ hs₂
  obtain ⟨hcont_γ, hint1, hint2⟩ := nonautFlow_fst_snd_integral hs₁ hL hE_cont hE_lip z
  rw [Prod.norm_def]
  simp only [vpSympStep, vpKickStep, vpDriftStep, Prod.fst_sub, Prod.snd_sub]
  refine max_le ?_ ?_
  · have h1 : (z.1 + h • z.2) - (γ s₂).1 = -(∫ r in s₁..s₂, ((γ r).2 - z.2)) := by
      rw [intervalIntegral.integral_sub (hcont_γ.snd.mono hsub).intervalIntegrable
        continuousOn_const.intervalIntegrable, intervalIntegral.integral_const]
      dsimp only [γ, h]
      rw [hint1 s₂ hs₂]
      module
    rw [h1, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |h| * B) fun r hr ↦ ?_).trans
      (by rw [mul_comm (|h| * B) |h|]; exact mul_le_mul_of_nonneg_left hhB (abs_nonneg _))
    have hr_u : r ∈ uIcc s₁ s₂ := Ioc_subset_Icc_self hr
    dsimp only [γ]
    rw [hint2 r (hsub hr_u), add_sub_cancel_left]
    calc ‖∫ τ in s₁..r, E τ (γ τ).1‖ ≤ B * |r - s₁| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦
            hE_bdd τ (hsub (uIcc_subset_uIcc_left hr_u (Ioc_subset_Icc_self hτ))) _
      _ ≤ B * |h| := mul_le_mul_of_nonneg_left (abs_sub_le_of_mem_uIcc hr_u) hB
      _ = |h| * B := mul_comm _ _
  · have hcont_E : ContinuousOn (fun s ↦ E s (γ s).1) (uIcc s₁ s₂) :=
      (hE_cont.comp (continuousOn_id.prodMk hcont_γ.fst) fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub
    have hrew : (z.2 + h • E s₁ (z.1 + h • z.2)) - (γ s₂).2 =
        ∫ r in s₁..s₂, (E s₁ (z.1 + h • z.2) - E r (γ r).1) := by
      rw [intervalIntegral.integral_sub continuousOn_const.intervalIntegrable
        hcont_E.intervalIntegrable, intervalIntegral.integral_const]
      dsimp only [γ, h]
      rw [hint2 s₂ hs₂]
      module
    rw [hrew, mul_comm |h| η]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
    have hr_u : r ∈ uIcc s₁ s₂ := Ioc_subset_Icc_self hr
    have hrt : |r - s₁| ≤ |h| := abs_sub_le_of_mem_uIcc hr_u
    have hXr : ‖(γ r).1 - z.1‖ ≤ |h| * Vmax := by
      dsimp only [γ]
      rw [hint1 r (hsub hr_u), add_sub_cancel_left]
      calc ‖∫ τ in s₁..r, (γ τ).2‖ ≤ Vmax * |r - s₁| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦
              hγV τ (uIcc_subset_uIcc_left hr_u (Ioc_subset_Icc_self hτ))
        _ ≤ Vmax * |h| := mul_le_mul_of_nonneg_left hrt hVmax
        _ = |h| * Vmax := mul_comm _ _
    have hXz : z.1 ∈ closedBall (0 : Ed(d)) Xmax := by
      simpa only [γ, _root_.ODE.nonautFlow_init _ hs₁] using hγX s₁ left_mem_uIcc
    have hVz : ‖z.2‖ ≤ Vmax := by
      simpa only [γ, _root_.ODE.nonautFlow_init _ hs₁] using hγV s₁ left_mem_uIcc
    have huc1 : ‖E r (γ r).1 - E s₁ z.1‖ ≤ η / 2 :=
      hδ (r, (γ r).1) ⟨hsub hr_u, hγX r hr_u⟩ (s₁, z.1) ⟨hs₁, hXz⟩
        (by rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
            exact max_lt (hrt.trans_lt hh_δ) (hXr.trans_lt hhV_δ))
    have hlip2 : ‖E s₁ (z.1 + h • z.2) - E s₁ z.1‖ ≤ η / 2 :=
      (hE_lip s₁ hs₁ _ _).trans (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        calc L * (|h| * ‖z.2‖) ≤ L * (|h| * Vmax) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVz (abs_nonneg _)) hL
          _ = |h| * L * Vmax := by ring
          _ ≤ η / 2 := hhLV)
    calc ‖E s₁ (z.1 + h • z.2) - E r (γ r).1‖
        ≤ ‖E s₁ (z.1 + h • z.2) - E s₁ z.1‖ + ‖E s₁ z.1 - E r (γ r).1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η / 2 + η / 2 := add_le_add hlip2 (by rw [norm_sub_rev]; exact huc1)
      _ = η := add_halves η

private lemma vpSympEuler_tendsto_nonautFlow {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {a b L B t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hE_cont : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (Icc a b ×ˢ univ))
    (hE_lip : ∀ s ∈ Icc a b, ∀ x y : Ed(d), ‖E s x - E s y‖ ≤ L * ‖x - y‖)
    (hE_bdd : ∀ s ∈ Icc a b, ∀ x : Ed(d), ‖E s x‖ ≤ B) (R : ℝ) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p ∈ closedBall (0 : Ed(d) × Ed(d)) R,
      ‖vpSympEuler E t₀ t N p - _root_.ODE.nonautFlow (secondOrderField d E) a b t₀ p t‖ < ε := by
  intro ε hε
  set T : ℝ := |t - t₀|; set R' : ℝ := max R 0; set K : ℝ := max 1 L
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set Vmax : ℝ := R' + B * (b - a)
  set Xmax : ℝ := R' + (b - a) * Vmax + B * (b - a) ^ 2 + 1
  have hVmax : 0 ≤ Vmax := by positivity
  have huc : UniformContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2)
      (Icc a b ×ˢ closedBall (0 : Ed(d)) Xmax) :=
    (isCompact_Icc.prod (isCompact_closedBall 0 Xmax)).uniformContinuousOn_of_continuous
      (hE_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  set Cexp : ℝ := Real.exp (K * (1 + K) * T)
  set η : ℝ := ε / (2 * (T + 1) * Cexp)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) (half_pos hη)
  have hδ : ∀ p ∈ Icc a b ×ˢ closedBall (0 : Ed(d)) Xmax,
      ∀ q ∈ Icc a b ×ˢ closedBall (0 : Ed(d)) Xmax,
      dist p q < δ → ‖E p.1 p.2 - E q.1 q.2‖ ≤ η / 2 := fun p hp q hq hd ↦ by
    simpa only [dist_eq_norm] using (hδ_uc p hp q hq hd).le
  set B_N : ℝ := max (max (T * (B + 1) / η) (T / δ))
    (max (T * (Vmax + 1) / δ) (max (T * L * (Vmax + 1) / (η / 2)) (max T 1)))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt B_N
  refine ⟨N₀ + 1, fun N hN p hp ↦ ?_⟩
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_gt : B_N < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast (show N₀ ≤ N by omega))
  set h : ℝ := (t - t₀) / (N : ℝ)
  have habs_h : |h| = T / (N : ℝ) := by rw [abs_div, Nat.abs_cast]
  have hh_le_1 : |h| ≤ 1 := by
    rw [habs_h, div_le_one hN_real]
    have hT : T ≤ B_N := (le_max_left T 1).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    linarith
  have hh_lt_δ : |h| < δ := by
    rw [habs_h, div_lt_iff₀ hN_real]
    have h1 : T / δ ≤ B_N := (le_max_right _ _).trans (le_max_left _ _)
    linarith [(div_lt_iff₀ hδ_pos).mp (lt_of_le_of_lt h1 hN_gt)]
  have hhV_lt_δ : |h| * Vmax < δ := by
    rw [habs_h, show T / (N : ℝ) * Vmax = T * Vmax / (N : ℝ) by ring, div_lt_iff₀ hN_real]
    have h1 : T * (Vmax + 1) / δ ≤ B_N := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : T * (Vmax + 1) < (N : ℝ) * δ :=
      (div_lt_iff₀ hδ_pos).mp (lt_of_le_of_lt h1 hN_gt) |>.trans_eq (by ring)
    nlinarith [abs_nonneg (t - t₀)]
  have hhB_le : |h| * B ≤ η := by
    rw [habs_h, show T / (N : ℝ) * B = T * B / (N : ℝ) by ring, div_le_iff₀ hN_real]
    have h1 : T * (B + 1) / η ≤ B_N := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : T * (B + 1) < (N : ℝ) * η :=
      (div_lt_iff₀ hη).mp (lt_of_le_of_lt h1 hN_gt) |>.trans_eq (by ring)
    nlinarith [abs_nonneg (t - t₀)]
  have hhLV_le : |h| * L * Vmax ≤ η / 2 := by
    rw [habs_h, show T / (N : ℝ) * L * Vmax = T * L * Vmax / (N : ℝ) by ring, div_le_iff₀ hN_real]
    have h1 : T * L * (Vmax + 1) / (η / 2) ≤ B_N :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : T * L * (Vmax + 1) < (N : ℝ) * (η / 2) :=
      (div_lt_iff₀ (half_pos hη)).mp (lt_of_le_of_lt h1 hN_gt) |>.trans_eq (by ring)
    nlinarith [abs_nonneg (t - t₀)]
  let γ := _root_.ODE.nonautFlow (secondOrderField d E) a b t₀ p
  let tk : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * h
  let e : ℕ → ℝ := fun k ↦ if k ≤ N then ‖vpSympEulerIter E t₀ h k p - γ (tk k)‖ else 0
  have he0 : e 0 = 0 := by simp [e, vpSympEulerIter, tk, γ, _root_.ODE.nonautFlow_init _ ht₀]
  have hp_norm : ‖p‖ ≤ R' := (mem_closedBall_zero_iff.mp hp).trans (le_max_left R 0)
  have hp1 : ‖p.1‖ ≤ R' := (le_max_left _ _).trans (by rwa [← Prod.norm_def])
  have hp2 : ‖p.2‖ ≤ R' := (le_max_right _ _).trans (by rwa [← Prod.norm_def])
  obtain ⟨_, hint1_γ, hint2_γ⟩ := nonautFlow_fst_snd_integral ht₀ hL hE_cont hE_lip p
  have hγV : ∀ s ∈ Icc a b, ‖(γ s).2‖ ≤ Vmax := fun s hs ↦ by
    have hsub : ‖(γ s).2 - p.2‖ ≤ B * (b - a) := by
      rw [hint2_γ s hs, add_sub_cancel_left]
      calc ‖∫ r in t₀..s, E r (γ r).1‖ ≤ B * |s - t₀| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
              hE_bdd r (uIcc_subset_Icc ht₀ hs (Ioc_subset_Icc_self hr)) _
        _ ≤ B * (b - a) := mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨by linarith [hs.1, ht₀.2], by linarith [hs.2, ht₀.1]⟩) hB
    calc ‖(γ s).2‖ ≤ ‖p.2‖ + ‖(γ s).2 - p.2‖ := by
          simpa only [add_sub_cancel] using norm_add_le p.2 ((γ s).2 - p.2)
      _ ≤ R' + B * (b - a) := add_le_add hp2 hsub
  have hγX : ∀ s ∈ Icc a b, (γ s).1 ∈ closedBall (0 : Ed(d)) Xmax := fun s hs ↦ by
    rw [mem_closedBall_zero_iff]
    have hts : |s - t₀| ≤ b - a :=
      abs_le.mpr ⟨by linarith [hs.1, ht₀.2], by linarith [hs.2, ht₀.1]⟩
    have hdisp : ‖(γ s).1 - p.1‖ ≤ Vmax * (b - a) := by
      rw [hint1_γ s hs, add_sub_cancel_left]
      calc ‖∫ r in t₀..s, (γ r).2‖ ≤ Vmax * |s - t₀| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
              hγV r (uIcc_subset_Icc ht₀ hs (Ioc_subset_Icc_self hr))
        _ ≤ Vmax * (b - a) := mul_le_mul_of_nonneg_left hts hVmax
    have hBsq : 0 ≤ B * (b - a) ^ 2 := mul_nonneg hB (sq_nonneg _)
    calc ‖(γ s).1‖ ≤ ‖p.1‖ + ‖(γ s).1 - p.1‖ := by
          simpa only [add_sub_cancel] using norm_add_le p.1 ((γ s).1 - p.1)
      _ ≤ R' + Vmax * (b - a) := add_le_add hp1 hdisp
      _ ≤ Xmax := by dsimp only [Xmax]; linarith
  have hstep : ∀ k, e (k + 1) ≤ (1 + |h| * K * (1 + K)) * e k + |h| * η := by
    intro k; by_cases hk1 : k + 1 ≤ N
    · have hk : k ≤ N := Nat.le_of_succ_le hk1
      simp only [e, hk1, hk, ↓reduceIte]
      have htk := sympGrid_mem_Icc ht₀ ht hN_pos hk
      have htk1 := sympGrid_mem_Icc ht₀ ht hN_pos hk1
      have hdiff : tk (k + 1) - tk k = h := by simp only [tk]; push_cast; ring
      have hcomp : ∀ s ∈ Icc a b,
          _root_.ODE.nonautFlow (secondOrderField d E) a b (tk k) (γ (tk k)) s = γ s :=
        fun s hs ↦ _root_.ODE.nonautFlow_comp ht₀ htk hs (continuousOn_secondOrderField hE_cont)
          (lip_secondOrderField hL hE_lip) p
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (vpSympStep E (tk k) h (vpSympEulerIter E t₀ h k p))
        (vpSympStep E (tk k) h (γ (tk k))) (γ (tk (k + 1)))
      have hstab := vpSympStep_lip hL hh_le_1 (hE_lip (tk k) htk)
        (vpSympEulerIter E t₀ h k p) (γ (tk k))
      have htrunc : ‖vpSympStep E (tk k) h (γ (tk k)) - γ (tk (k + 1))‖ ≤ |h| * η := by
        rw [← hcomp (tk (k + 1)) htk1, ← hdiff]
        exact vpSympStep_trunc htk htk1 hL hB hVmax hη hE_cont hE_lip hE_bdd hδ
          (fun s hs ↦ by
            have hsI := uIcc_subset_Icc htk htk1 hs; rw [hcomp s hsI]; exact hγV s hsI)
          (fun s hs ↦ by
            have hsI := uIcc_subset_Icc htk htk1 hs; rw [hcomp s hsI]; exact hγX s hsI)
          (by rwa [hdiff]) (by rwa [hdiff]) (by rwa [hdiff]) (by rwa [hdiff])
      exact htri.trans (add_le_add hstab htrunc)
    · simp only [e, hk1, ↓reduceIte]
      have h1 : 0 ≤ e k := by by_cases hk : k ≤ N <;> simp [e, hk]
      have hK_nn : 0 ≤ K := zero_le_one.trans (le_max_left 1 L)
      positivity
  have hgr := discrete_gronwall (α := |h| * K * (1 + K)) (β := |h| * η)
    (by positivity) (by positivity) he0 hstep N
  have htkN : tk N = t := by simp only [tk, h]; field_simp [hN_real.ne']; ring
  have heN : e N = ‖vpSympEuler E t₀ t N p - γ t‖ := by
    rw [vpSympEuler]; simp only [e, le_refl, ↓reduceIte, htkN]; rfl
  have hNh : (N : ℝ) * |h| = T := by rw [habs_h]; field_simp [hN_real.ne']
  have hgr_eq :
      (N : ℝ) * (|h| * η) * Real.exp ((N : ℝ) * (|h| * K * (1 + K))) = T * η * Cexp := by
    rw [← mul_assoc, hNh,
      show (N : ℝ) * (|h| * K * (1 + K)) = K * (1 + K) * ((N : ℝ) * |h|) by ring, hNh]
  rw [heN, hgr_eq] at hgr
  have hCexp_pos : 0 < Cexp := Real.exp_pos _
  have hT_nn : 0 ≤ T := abs_nonneg _
  have h1 : T * η * Cexp = ε / 2 * (T / (T + 1)) := by
    simp only [η]; field_simp [hCexp_pos.ne', (show T + 1 ≠ 0 by positivity)]
  have h2 : T / (T + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith [show ε / 2 * (T / (T + 1)) < ε / 2 by nlinarith]

private lemma norm_iter_sub_terminal_le {E : Type*} [NormedAddCommGroup E] (u : ℕ → E) {N : ℕ}
    {c : ℝ} (hstep : ∀ k < N, ‖u k - u (k + 1)‖ ≤ c) :
    ∀ k ≤ N, ‖u k - u N‖ ≤ ((N - k : ℕ) : ℝ) * c := by
  intro k hk
  induction hk' : N - k generalizing k with
  | zero =>
    have hkN : k = N := by omega
    subst hkN; simp
  | succ m ih =>
    have hlt : k < N := by omega
    have htri := norm_sub_le_norm_sub_add_norm_sub (u k) (u (k + 1)) (u N)
    have h1 := hstep k hlt
    have h2 := ih (k + 1) (by omega) (by omega)
    push_cast; linarith

private lemma vpSympEuler_preimage_box {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {a b B t₀ t R₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (hB : 0 ≤ B) (hR₀ : 0 ≤ R₀)
    (hE_bdd : ∀ s ∈ Icc a b, ∀ x : Ed(d), ‖E s x‖ ≤ B) {N : ℕ} (hN : 0 < N)
    {p : Ed(d) × Ed(d)} (hp : ‖vpSympEuler E t₀ t N p‖ ≤ R₀) :
    p ∈ closedBall (0 : Ed(d) × Ed(d))
      (R₀ + |t - t₀| * (R₀ + B * |t - t₀|) + B * |t - t₀|) := by
  set T := |t - t₀|; set h := (t - t₀) / (N : ℝ)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have habs_h : |h| = T / (N : ℝ) := by rw [abs_div, Nat.abs_cast]
  have hNh : (N : ℝ) * |h| = T := by rw [habs_h]; field_simp [hN_real.ne']
  let it := fun k ↦ vpSympEulerIter E t₀ h k p
  have hstep_v := norm_iter_sub_terminal_le (fun k ↦ (it k).2) (N := N) (c := |h| * B)
      fun k hk ↦ by
    have htk := sympGrid_mem_Icc ht₀ ht hN hk.le
    simp only [it, vpSympEulerIter, vpSympStep, vpKickStep, vpDriftStep, sub_add_cancel_left,
      norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hE_bdd _ htk _) (abs_nonneg _)
  have hv_bd : ∀ k ≤ N, ‖(it k).2‖ ≤ R₀ + B * T := fun k hk ↦ by
    have hNk : ((N - k : ℕ) : ℝ) * |h| ≤ T := by
      rw [habs_h]
      calc ((N - k : ℕ) : ℝ) * (T / (N : ℝ)) ≤ (N : ℝ) * (T / (N : ℝ)) := by
            gcongr; exact_mod_cast Nat.sub_le N k
        _ = T := by field_simp [hN_real.ne']
    have hvN : ‖(it N).2‖ ≤ R₀ :=
      (le_max_right _ _).trans (by simpa only [it, vpSympEuler, Prod.norm_def] using hp)
    have htri : ‖(it k).2‖ ≤ ‖(it N).2‖ + ‖(it k).2 - (it N).2‖ := by
      simpa only [add_sub_cancel] using norm_add_le (it N).2 ((it k).2 - (it N).2)
    have h1 := hstep_v k hk
    have h2 : ((N - k : ℕ) : ℝ) * |h| * B ≤ T * B := mul_le_mul_of_nonneg_right hNk hB
    linarith
  have hstep_x := norm_iter_sub_terminal_le (fun k ↦ (it k).1) (N := N)
      (c := |h| * (R₀ + B * T)) fun k hk ↦ by
    simp only [it, vpSympEulerIter, vpSympStep, vpKickStep, vpDriftStep, sub_add_cancel_left,
      norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv_bd k hk.le) (abs_nonneg _)
  have hv0 : ‖p.2‖ ≤ R₀ + B * T := by simpa only [it, vpSympEulerIter] using hv_bd 0 (Nat.zero_le N)
  have hx0 : ‖p.1‖ ≤ R₀ + T * (R₀ + B * T) := by
    have h1 := hstep_x 0 (Nat.zero_le N)
    simp only [it, vpSympEulerIter, Nat.sub_zero] at h1
    have hxN : ‖(it N).1‖ ≤ R₀ :=
      (le_max_left _ _).trans (by simpa only [it, vpSympEuler, Prod.norm_def] using hp)
    have htri : ‖p.1‖ ≤ ‖(it N).1‖ + ‖p.1 - (it N).1‖ := by
      simpa only [add_sub_cancel] using norm_add_le (it N).1 (p.1 - (it N).1)
    have h2 : (N : ℝ) * (|h| * (R₀ + B * T)) = T * (R₀ + B * T) := by rw [← mul_assoc, hNh]
    linarith
  have hT_nn : 0 ≤ T := abs_nonneg _
  have hBT_nn : 0 ≤ B * T := mul_nonneg hB hT_nn
  have hT_prod_nn : 0 ≤ T * (R₀ + B * T) := mul_nonneg hT_nn (by linarith)
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (by linarith) (by linarith)

/-- **$d$-dimensional Liouville theorem**: for any vector field `E : ℝ → Ed(d) → Ed(d)` jointly
continuous on `I ×ˢ univ` and uniformly bounded / spatially Lipschitz on compacts of convex
`I ⊆ ℝ`, `secondOrderFlowEquiv` preserves Lebesgue volume on `Ed(d) × Ed(d)`. -/
theorem measurePreserving_secondOrderFlowEquiv {d : ℕ} {E : ℝ → Ed(d) → Ed(d)} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hE_cont : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (I ×ˢ univ))
    (hE_bdd : ∀ K ⊆ I, IsCompact K →
      ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
        (∀ s ∈ K, ∀ x : Ed(d), ‖E s x‖ ≤ B) ∧
        (∀ s ∈ K, ∀ x y : Ed(d), ‖E s x - E s y‖ ≤ L * ‖x - y‖))
    {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ I) :
    MeasurePreserving (secondOrderFlowEquiv hI hE_cont hE_bdd hτ ht) volume volume := by
  set a := min τ t; set b := max τ t
  have hτab : τ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have htab : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hsub : Icc a b ⊆ I := by simpa only [uIcc] using hI.ordConnected.uIcc_subset hτ ht
  obtain ⟨B, L, hB, hL, hE_bd, hE_lip⟩ := hE_bdd (Icc a b) hsub isCompact_Icc
  have hEc : ContinuousOn (fun q : ℝ × Ed(d) ↦ E q.1 q.2) (Icc a b ×ˢ univ) :=
    hE_cont.mono (prod_mono_left hsub)
  let μ : Measure (Ed(d) × Ed(d)) := volume
  let eΦ := secondOrderFlowEquiv hI hE_cont hE_bdd hτ ht
  have hΦ_meas : Measurable (eΦ : _ → _) :=
    (continuous_secondOrderFlow_initState hI hE_cont hE_bdd hτ ht).measurable
  refine ⟨hΦ_meas, ?_⟩
  have : IsFiniteMeasureOnCompacts (μ.map eΦ) := ⟨fun K hK ↦ by
    rw [Measure.map_apply hΦ_meas hK.measurableSet, show (eΦ : _ → _) ⁻¹' K = eΦ.symm '' K by
      ext p; constructor
      · intro hp; exact ⟨eΦ p, hp, eΦ.left_inv p⟩
      · rintro ⟨q, hq, rfl⟩; rw [mem_preimage, MeasurableEquiv.apply_symm_apply]; exact hq]
    exact (hK.image (continuous_secondOrderFlow_initState hI hE_cont hE_bdd ht hτ)).measure_lt_top⟩
  have : IsLocallyFiniteMeasure (μ.map eΦ) := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  have : (μ.map eΦ).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (μ.map eΦ)
  change μ.map eΦ = μ
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  rw [integral_map (μ := μ) (φ := (eΦ : _ → _)) hΦ_meas.aemeasurable
    (f := (f : Ed(d) × Ed(d) → ℝ)) f.continuous.aestronglyMeasurable]
  obtain ⟨R₀, hR₀_sub⟩ :=
    f.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Ed(d) × Ed(d))
  set R₀' : ℝ := max R₀ 0; set T : ℝ := |t - τ|
  set Rbox : ℝ := R₀' + T * (R₀' + B * T) + B * T
  let bound : Ed(d) × Ed(d) → ℝ :=
    (closedBall (0 : Ed(d) × Ed(d)) Rbox).indicator fun _ ↦ ‖f.toBoundedContinuousFunction‖
  have hbound_int : Integrable bound μ :=
    IntegrableOn.integrable_indicator (integrableOn_const (C := ‖f.toBoundedContinuousFunction‖)
      (isCompact_closedBall 0 Rbox).measure_lt_top.ne) measurableSet_closedBall
  have hsymp_eq : ∀ N : ℕ, ∫ p, f (vpSympEuler E τ t (N + 1) p) ∂μ = ∫ p, f p ∂μ := fun N ↦ by
    have hcont := continuous_vpSympEuler hτab htab hEc (N + 1)
    let e : (Ed(d) × Ed(d)) ≃ₜ (Ed(d) × Ed(d)) :=
      { toFun := vpSympEuler E τ t (N + 1), invFun := vpSympEulerInv E τ t (N + 1),
        left_inv := vpSympEulerIterInv_comp E τ ((t - τ) / (N + 1 : ℕ)) (N + 1),
        right_inv := vpSympEulerIter_comp_inv E τ ((t - τ) / (N + 1 : ℕ)) (N + 1),
        continuous_toFun := hcont.1, continuous_invFun := hcont.2 }
    exact (measurePreserving_vpSympEuler hτab htab hEc (N + 1)).integral_comp
      e.toMeasurableEquiv.measurableEmbedding f
  have htendsto : Tendsto (fun N : ℕ ↦ ∫ p, f (vpSympEuler E τ t (N + 1) p) ∂μ)
      atTop (𝓝 (∫ p, f (eΦ p) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence bound
      (fun N ↦ (f.continuous.comp
        (continuous_vpSympEuler hτab htab hEc (N + 1)).1).aestronglyMeasurable)
      hbound_int (fun N ↦ Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun p ↦ ?_)
    · by_cases hzero : f (vpSympEuler E τ t (N + 1) p) = 0
      · rw [hzero, norm_zero]; exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) p
      · have hp_box : p ∈ closedBall (0 : Ed(d) × Ed(d)) Rbox :=
          vpSympEuler_preimage_box hτab htab hB (le_max_right R₀ 0) hE_bd (Nat.succ_pos N)
            ((mem_closedBall_zero_iff.mp (hR₀_sub (subset_tsupport f hzero))).trans
              (le_max_left _ _))
        dsimp only [bound]
        rw [indicator_of_mem hp_box]
        simp only [← CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply]
        exact f.toBoundedContinuousFunction.norm_coe_le_norm _
    · refine f.continuous.tendsto (eΦ p) |>.comp (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
      obtain ⟨N₀, hN₀⟩ := vpSympEuler_tendsto_nonautFlow hτab htab hL hB hEc hE_lip hE_bd ‖p‖ ε hε
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [dist_eq_norm, show eΦ p = _root_.ODE.nonautFlow (secondOrderField d E) a b τ p t from
        secondOrderFlow_eq_nonautFlow hτab htab hL hEc hE_lip p]
      exact hN₀ (N + 1) (by omega) p (mem_closedBall_zero_iff.mpr le_rfl)
  exact tendsto_nhds_unique htendsto (by simpa only [hsymp_eq] using tendsto_const_nhds)

end SymplecticEulerLiouville

end PaperLib.Analysis.ODE
