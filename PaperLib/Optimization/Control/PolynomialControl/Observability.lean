/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.FeedbackLinearization.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hermann--Krener Nonlinear Local Weak Observability Theory

This module develops under standard Lean axioms the Hermann--Krener differential-geometric
theory of local weak observability for smooth autonomous nonlinear systems
$\dot{x} = f(x)$, $y = C x$ on open subsets $M \subseteq \mathbb{R}^n$, together with the
linear specialization to Kalman observability (`Matrix.IsObservable`) and concrete global
nonlinear `Fin 2` witnesses:

1. **Trajectories, completeness, $U$-distinguishability, and local weak observability**:
   autonomous forward/backward completeness (`PaperLib.Dynamics.IsCompleteAutonomousOn`), local
   trajectory distinguishability and indistinguishability (`PaperLib.Dynamics.IsUDistinguishable`,
   `PaperLib.Dynamics.IsUIndistinguishable`), irreflexivity under $C^1$ regularity via local
   Lipschitz ODE uniqueness (`PaperLib.Dynamics.not_isUDistinguishable_self`), and Hermann--Krener
   local weak observability (`PaperLib.Dynamics.IsLocallyWeaklyObservableAt`).
2. **Iterated Lie-derivative map and nonlinear observability matrix**:
   `PaperLib.Dynamics.nonlinearObsMapUpTo`, `PaperLib.Dynamics.nonlinearObsMatrixUpTo`, and
   `PaperLib.Dynamics.nonlinearObsMatrix`, smoothness propagation, Fréchet-derivative identification
   with matrix-vector multiplication, and iterated output derivative chain rules along trajectories.
3. **Hermann--Krener nonlinear observability rank theorem**:
   pointwise sufficiency of full observability rank
   (`PaperLib.Dynamics.isLocallyWeaklyObservableAt_of_rank_eq`), openness of the full-rank locus
   (`PaperLib.Dynamics.isOpen_rank_nonlinearObsMatrix_eq`), and the exact open-dense generic
   equivalence (`PaperLib.Dynamics.isLocallyWeaklyObservable_open_dense_iff_rank`).
4. **Linear specialization and concrete `Fin 2` rotational witnesses**:
   exact identification of `PaperLib.Dynamics.nonlinearObsMatrix` for `f x = A *ᵥ x` with
   `Matrix.observabilityMatrix A C` and `Matrix.IsObservable A C`, plus the globally complete
   cubic rotational oscillator on `Fin 2 → ℝ` and an unobservable zero-output witness.

## Main declarations

* `PaperLib.Dynamics.IsCompleteAutonomousOn`, `PaperLib.Dynamics.isCompleteAutonomousOn_def`,
  `PaperLib.Dynamics.isCompleteAutonomousOn_iff`.
* `PaperLib.Dynamics.IsUDistinguishable`, `PaperLib.Dynamics.isUDistinguishable_def`,
  `PaperLib.Dynamics.isUDistinguishable_iff`, `PaperLib.Dynamics.IsUDistinguishable.symm`,
  `PaperLib.Dynamics.IsUDistinguishable.mono`, `PaperLib.Dynamics.not_isUDistinguishable_self`.
* `PaperLib.Dynamics.IsUIndistinguishable`, `PaperLib.Dynamics.isUIndistinguishable_def`,
  `PaperLib.Dynamics.isUIndistinguishable_iff`, `PaperLib.Dynamics.isUIndistinguishable_self`.
* `PaperLib.Dynamics.IsLocallyWeaklyObservableAt`,
  `PaperLib.Dynamics.isLocallyWeaklyObservableAt_def`,
  `PaperLib.Dynamics.isLocallyWeaklyObservableAt_iff`.
* `PaperLib.Dynamics.nonlinearObsMapUpTo`, `PaperLib.Dynamics.nonlinearObsMatrixUpTo`,
  `PaperLib.Dynamics.nonlinearObsMatrix`, `PaperLib.Dynamics.contDiff_nonlinearObsMapUpTo`,
  `PaperLib.Dynamics.fderiv_nonlinearObsMapUpTo_apply`,
  `PaperLib.Dynamics.hasDerivAt_iteratedLieDeriv_mulVec`,
  `PaperLib.Dynamics.iteratedLieDeriv_mulVec_eq_of_eqOn_Icc`.
* `PaperLib.Dynamics.isLocallyWeaklyObservableAt_of_rank_eq`,
  `PaperLib.Dynamics.isOpen_rank_nonlinearObsMatrix_eq`, `PaperLib.Dynamics.IsOpenDenseIn`,
  `PaperLib.Dynamics.isLocallyWeaklyObservable_open_dense_iff_rank`.
* `PaperLib.Dynamics.nonlinearObsMatrix_mulVec`,
  `PaperLib.Dynamics.rank_nonlinearObsMatrix_mulVec_eq_iff_isObservable`,
  `PaperLib.Dynamics.cubicRotationalOscillator`, `PaperLib.Dynamics.cubicRotationalReadout`,
  `PaperLib.Dynamics.isCompleteAutonomousOn_cubicRotationalOscillator`,
  `PaperLib.Dynamics.isOpenDenseIn_rank_cubicRotationalOscillator`,
  `PaperLib.Dynamics.isLocallyWeaklyObservableAt_cubicRotationalOscillator`,
  `PaperLib.Dynamics.not_isLocallyWeaklyObservableAt_zero_readout`.

## References

* R. Hermann and A. J. Krener, *Nonlinear controllability and observability*,
  IEEE Trans. Automat. Control 22 (1977), 728–740, `doi:10.1109/tac.1977.1101601`.
* D. Henrion and M. Korda, *Convex computation of the region of attraction of polynomial control
  systems*, IEEE Trans. Automat. Control 59 (2014), 297–312, `doi:10.1109/tac.2013.2283095`.
* M. Korda, D. Henrion, and C. N. Jones, *Convex computation of the maximum controlled invariant
  set for polynomial control systems*, SIAM J. Control Optim. 52 (2014), 2944–2969,
  `doi:10.1137/130914565`.
* G. Conte, C. H. Moog, and A. M. Perdon, *Nonlinear Control Systems*, Springer, 1999,
  `doi:10.1007/bfb0109765`.
* M. Vidyasagar, *Nonlinear Systems Analysis*, SIAM, 2002, `doi:10.1137/1.9780898719185`.
-/

public section

open scoped Matrix Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### 1. Completeness, Distinguishability, and Local Weak Observability -/

/-- An autonomous vector field `f : (Fin n → ℝ) → (Fin n → ℝ)` is **complete** on a state set
`M ⊆ (Fin n → ℝ)` if every initial state `x₀ ∈ M` admits a global differentiable trajectory
`γ : ℝ → Fin n → ℝ` remaining in `M` for all time `t : ℝ`. -/
@[expose]
def IsCompleteAutonomousOn {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (M : Set (Fin n → ℝ)) : Prop :=
  ∀ x₀ ∈ M, ∃ γ : ℝ → Fin n → ℝ,
    γ 0 = x₀ ∧ (∀ t : ℝ, γ t ∈ M) ∧ ∀ t : ℝ, HasDerivAt γ (f (γ t)) t

/-- Definitional unfolding of `PaperLib.Dynamics.IsCompleteAutonomousOn`. -/
theorem isCompleteAutonomousOn_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (M : Set (Fin n → ℝ)) :
    IsCompleteAutonomousOn f M =
      (∀ x₀ ∈ M, ∃ γ : ℝ → Fin n → ℝ,
        γ 0 = x₀ ∧ (∀ t : ℝ, γ t ∈ M) ∧ ∀ t : ℝ, HasDerivAt γ (f (γ t)) t) := rfl

/-- Characterization of `PaperLib.Dynamics.IsCompleteAutonomousOn`. -/
@[grind =]
theorem isCompleteAutonomousOn_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {M : Set (Fin n → ℝ)} :
    IsCompleteAutonomousOn f M ↔
      ∀ x₀ ∈ M, ∃ γ : ℝ → Fin n → ℝ,
        γ 0 = x₀ ∧ (∀ t : ℝ, γ t ∈ M) ∧ ∀ t : ℝ, HasDerivAt γ (f (γ t)) t := Iff.rfl

/-- Two states `x₀, x₁ : Fin n → ℝ` are **$U$-distinguishable** for the autonomous system
`ẋ = f(x)` with linear readout `y = C *ᵥ x` if there exist a horizon `T > 0` and trajectories
`γ₀, γ₁` on `[0, T]` starting at `x₀, x₁`, remaining in `U`, and producing distinct outputs at
some time `t ∈ [0, T]`. -/
@[expose]
def IsUDistinguishable {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (U : Set (Fin n → ℝ)) (x₀ x₁ : Fin n → ℝ) : Prop :=
  ∃ (T : ℝ) (γ₀ γ₁ : ℝ → Fin n → ℝ),
    0 < T ∧ γ₀ 0 = x₀ ∧ γ₁ 0 = x₁ ∧
    (∀ s ∈ Set.Icc 0 T, γ₀ s ∈ U ∧ γ₁ s ∈ U ∧
      HasDerivWithinAt γ₀ (f (γ₀ s)) (Set.Icc 0 T) s ∧
      HasDerivWithinAt γ₁ (f (γ₁ s)) (Set.Icc 0 T) s) ∧
    ∃ t ∈ Set.Icc 0 T, C *ᵥ γ₀ t ≠ C *ᵥ γ₁ t

/-- Definitional unfolding of `PaperLib.Dynamics.IsUDistinguishable`. -/
theorem isUDistinguishable_def {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (U : Set (Fin n → ℝ)) (x₀ x₁ : Fin n → ℝ) :
    IsUDistinguishable f C U x₀ x₁ =
      (∃ (T : ℝ) (γ₀ γ₁ : ℝ → Fin n → ℝ),
        0 < T ∧ γ₀ 0 = x₀ ∧ γ₁ 0 = x₁ ∧
        (∀ s ∈ Set.Icc 0 T, γ₀ s ∈ U ∧ γ₁ s ∈ U ∧
          HasDerivWithinAt γ₀ (f (γ₀ s)) (Set.Icc 0 T) s ∧
          HasDerivWithinAt γ₁ (f (γ₁ s)) (Set.Icc 0 T) s) ∧
        ∃ t ∈ Set.Icc 0 T, C *ᵥ γ₀ t ≠ C *ᵥ γ₁ t) := rfl

/-- Characterization of `PaperLib.Dynamics.IsUDistinguishable`. -/
theorem isUDistinguishable_iff {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {C : Matrix (Fin l) (Fin n) ℝ} {U : Set (Fin n → ℝ)} {x₀ x₁ : Fin n → ℝ} :
    IsUDistinguishable f C U x₀ x₁ ↔
      ∃ (T : ℝ) (γ₀ γ₁ : ℝ → Fin n → ℝ),
        0 < T ∧ γ₀ 0 = x₀ ∧ γ₁ 0 = x₁ ∧
        (∀ s ∈ Set.Icc 0 T, γ₀ s ∈ U ∧ γ₁ s ∈ U ∧
          HasDerivWithinAt γ₀ (f (γ₀ s)) (Set.Icc 0 T) s ∧
          HasDerivWithinAt γ₁ (f (γ₁ s)) (Set.Icc 0 T) s) ∧
        ∃ t ∈ Set.Icc 0 T, C *ᵥ γ₀ t ≠ C *ᵥ γ₁ t := Iff.rfl

/-- Symmetry of $U$-distinguishability. -/
theorem IsUDistinguishable.symm {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {C : Matrix (Fin l) (Fin n) ℝ} {U : Set (Fin n → ℝ)} {x₀ x₁ : Fin n → ℝ}
    (h : IsUDistinguishable f C U x₀ x₁) : IsUDistinguishable f C U x₁ x₀ := by
  rcases h with ⟨T, γ₀, γ₁, hT, h0, h1, htraj, t, ht, hne⟩
  refine ⟨T, γ₁, γ₀, hT, h1, h0, fun s hs ↦ ?_, t, ht, hne.symm⟩
  rcases htraj s hs with ⟨hu0, hu1, hd0, hd1⟩
  exact ⟨hu1, hu0, hd1, hd0⟩

/-- Monotonicity of $U$-distinguishability with respect to enlarging the neighborhood `U ⊆ U'`. -/
theorem IsUDistinguishable.mono {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {C : Matrix (Fin l) (Fin n) ℝ} {U U' : Set (Fin n → ℝ)} {x₀ x₁ : Fin n → ℝ}
    (h : IsUDistinguishable f C U x₀ x₁) (hUU' : U ⊆ U') :
    IsUDistinguishable f C U' x₀ x₁ := by
  rcases h with ⟨T, γ₀, γ₁, hT, h0, h1, htraj, hout⟩
  refine ⟨T, γ₀, γ₁, hT, h0, h1, fun s hs ↦ ?_, hout⟩
  rcases htraj s hs with ⟨hu0, hu1, hd0, hd1⟩
  exact ⟨hUU' hu0, hUU' hu1, hd0, hd1⟩

/-- Right-hand derivative on `Set.Ico a b` extracted from `HasDerivWithinAt` on `Set.Icc a b`. -/
private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {v : E} {a b s : ℝ} (hs : s ∈ Set.Ico a b)
    (h : HasDerivWithinAt γ v (Set.Icc a b) s) :
    HasDerivWithinAt γ v (Set.Ici s) s :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)

/-- Irreflexivity of $U$-distinguishability for $C^1$ drift vector fields: by local Lipschitz ODE
uniqueness on `[0, T]`, any two trajectories starting at the same state `x₀` coincide on `[0, T]`.
-/
theorem not_isUDistinguishable_self {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ 1 f) (C : Matrix (Fin l) (Fin n) ℝ)
    (U : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    ¬ IsUDistinguishable f C U x₀ x₀ := by
  rintro ⟨T, γ₀, γ₁, _, h0, h1, htraj, t, ht, hne⟩
  have hc0 : ContinuousOn γ₀ (Set.Icc 0 T) :=
    fun s hs ↦ (htraj s hs).2.2.1.continuousWithinAt
  have hc1 : ContinuousOn γ₁ (Set.Icc 0 T) :=
    fun s hs ↦ (htraj s hs).2.2.2.continuousWithinAt
  let S : Set (Fin n → ℝ) := γ₀ '' Set.Icc 0 T ∪ γ₁ '' Set.Icc 0 T
  have hS_comp : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hc0).union (isCompact_Icc.image_of_continuousOn hc1)
  obtain ⟨K, hLip⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hS_comp
  have heq : Set.EqOn γ₀ γ₁ (Set.Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ f) (s := fun _ ↦ S)
      (fun _ _ ↦ hLip) hc0
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs (htraj s ⟨hs.1, hs.2.le⟩).2.2.1)
      (fun s hs ↦ Set.mem_union_left _ (Set.mem_image_of_mem γ₀ ⟨hs.1, hs.2.le⟩))
      hc1
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs (htraj s ⟨hs.1, hs.2.le⟩).2.2.2)
      (fun s hs ↦ Set.mem_union_right _ (Set.mem_image_of_mem γ₁ ⟨hs.1, hs.2.le⟩))
      (h0.trans h1.symm)
  exact hne (congrArg (C *ᵥ ·) (heq ht))

/-- Two states `x₀, x₁ : Fin n → ℝ` are **$U$-indistinguishable** if they are not
$U$-distinguishable. -/
@[expose]
def IsUIndistinguishable {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (U : Set (Fin n → ℝ)) (x₀ x₁ : Fin n → ℝ) : Prop :=
  ¬ IsUDistinguishable f C U x₀ x₁

/-- Definitional unfolding of `PaperLib.Dynamics.IsUIndistinguishable`. -/
theorem isUIndistinguishable_def {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (U : Set (Fin n → ℝ)) (x₀ x₁ : Fin n → ℝ) :
    IsUIndistinguishable f C U x₀ x₁ = ¬ IsUDistinguishable f C U x₀ x₁ := rfl

/-- Characterization of `PaperLib.Dynamics.IsUIndistinguishable`. -/
@[simp, grind =]
theorem isUIndistinguishable_iff {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {C : Matrix (Fin l) (Fin n) ℝ} {U : Set (Fin n → ℝ)} {x₀ x₁ : Fin n → ℝ} :
    IsUIndistinguishable f C U x₀ x₁ ↔ ¬ IsUDistinguishable f C U x₀ x₁ := Iff.rfl

/-- Under $C^1$ regularity of `f`, every state is $U$-indistinguishable from itself. -/
theorem isUIndistinguishable_self {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ 1 f) (C : Matrix (Fin l) (Fin n) ℝ)
    (U : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    IsUIndistinguishable f C U x₀ x₀ :=
  not_isUDistinguishable_self hf C U x₀

/-- The autonomous system `ẋ = f(x)`, `y = C *ᵥ x` is **locally weakly observable** at `x₀` on
`M` (in the sense of Hermann--Krener) if there exists an open neighborhood `U ⊆ M` of `x₀` such
that within every open neighborhood `V ⊆ U` of `x₀`, the only state in `V` that is
$V$-indistinguishable from `x₀` is `x₀` itself. -/
@[expose]
def IsLocallyWeaklyObservableAt {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (M : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) : Prop :=
  ∃ U ⊆ M, IsOpen U ∧ x₀ ∈ U ∧
    ∀ V ⊆ U, IsOpen V → x₀ ∈ V → {x₁ ∈ V | IsUIndistinguishable f C V x₀ x₁} = {x₀}

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyWeaklyObservableAt`. -/
theorem isLocallyWeaklyObservableAt_def {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (M : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    IsLocallyWeaklyObservableAt f C M x₀ =
      (∃ U ⊆ M, IsOpen U ∧ x₀ ∈ U ∧
        ∀ V ⊆ U, IsOpen V → x₀ ∈ V → {x₁ ∈ V | IsUIndistinguishable f C V x₀ x₁} = {x₀}) := rfl

/-- Pointwise distinguishability reformulation of `PaperLib.Dynamics.IsLocallyWeaklyObservableAt`
for $C^1$ drift vector fields. -/
theorem isLocallyWeaklyObservableAt_iff {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ 1 f) {C : Matrix (Fin l) (Fin n) ℝ}
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} :
    IsLocallyWeaklyObservableAt f C M x₀ ↔
      ∃ U ⊆ M, IsOpen U ∧ x₀ ∈ U ∧
        ∀ V ⊆ U, IsOpen V → x₀ ∈ V → ∀ x₁ ∈ V, x₁ ≠ x₀ → IsUDistinguishable f C V x₀ x₁ := by
  rw [isLocallyWeaklyObservableAt_def]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun V ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun hx₀V ↦ ?_
  constructor
  · intro hset x₁ hx₁V hx₁ne
    by_contra hnot
    have hmem : x₁ ∈ {z ∈ V | IsUIndistinguishable f C V x₀ z} := ⟨hx₁V, hnot⟩
    rw [hset, Set.mem_singleton_iff] at hmem
    exact hx₁ne hmem
  · intro hdist
    ext x₁
    simp only [Set.mem_sep_iff, isUIndistinguishable_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx₁V, hnot⟩ ↦ ?_, ?_⟩
    · by_contra hne
      exact hnot (hdist x₁ hx₁V hne)
    · rintro rfl
      exact ⟨hx₀V, not_isUDistinguishable_self hf C V x₁⟩

/-! ### 2. Iterated Lie-Derivative Map and Nonlinear Observability Matrix -/

/-- Stacked iterated Lie-derivative map up to order `m - 1` of the linear readout `y = C *ᵥ x`
along the vector field `f`, sending `x : Fin n → ℝ` to the vector indexed by `Fin m × Fin l`
whose `(r, i)`-component is $L_f^r (C x)_i (x)$. -/
@[expose]
noncomputable def nonlinearObsMapUpTo {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (m : ℕ) (x : Fin n → ℝ) : Fin m × Fin l → ℝ :=
  fun p ↦ iteratedLieDeriv f p.1.val (fun y ↦ (C *ᵥ y) p.2) x

/-- Definitional unfolding of `PaperLib.Dynamics.nonlinearObsMapUpTo`. -/
theorem nonlinearObsMapUpTo_def {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (m : ℕ) (x : Fin n → ℝ) :
    nonlinearObsMapUpTo f C m x =
      fun p ↦ iteratedLieDeriv f p.1.val (fun y ↦ (C *ᵥ y) p.2) x := rfl

/-- Componentwise evaluation of `PaperLib.Dynamics.nonlinearObsMapUpTo`. -/
@[simp, grind =]
theorem nonlinearObsMapUpTo_apply {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (m : ℕ) (x : Fin n → ℝ) (p : Fin m × Fin l) :
    nonlinearObsMapUpTo f C m x p =
      iteratedLieDeriv f p.1.val (fun y ↦ (C *ᵥ y) p.2) x := rfl

/-- The nonlinear observability matrix up to order `m - 1`, whose `(p, j)`-entry is the directional
derivative of $y \mapsto L_f^{p_1} (C y)_{p_2}(y)$ at `x` along the `j`-th standard basis vector
`Pi.single j 1`. -/
@[expose]
noncomputable def nonlinearObsMatrixUpTo {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (m : ℕ) (x : Fin n → ℝ) :
    Matrix (Fin m × Fin l) (Fin n) ℝ :=
  Matrix.of fun p j ↦
    fderiv ℝ (fun y ↦ iteratedLieDeriv f p.1.val (fun z ↦ (C *ᵥ z) p.2) y) x (Pi.single j 1)

/-- Definitional unfolding of `PaperLib.Dynamics.nonlinearObsMatrixUpTo`. -/
theorem nonlinearObsMatrixUpTo_def {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (m : ℕ) (x : Fin n → ℝ) :
    nonlinearObsMatrixUpTo f C m x =
      Matrix.of fun p j ↦
        fderiv ℝ (fun y ↦ iteratedLieDeriv f p.1.val (fun z ↦ (C *ᵥ z) p.2) y) x
          (Pi.single j 1) := rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.nonlinearObsMatrixUpTo`. -/
@[simp, grind =]
theorem nonlinearObsMatrixUpTo_apply {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (m : ℕ) (x : Fin n → ℝ)
    (p : Fin m × Fin l) (j : Fin n) :
    nonlinearObsMatrixUpTo f C m x p j =
      fderiv ℝ (fun y ↦ iteratedLieDeriv f p.1.val (fun z ↦ (C *ᵥ z) p.2) y) x
        (Pi.single j 1) := rfl

/-- The Hermann--Krener **nonlinear observability matrix** stacking orders `0, 1, …, n - 1` at
state `x : Fin n → ℝ`. -/
@[expose]
noncomputable def nonlinearObsMatrix {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) : Matrix (Fin n × Fin l) (Fin n) ℝ :=
  nonlinearObsMatrixUpTo f C n x

/-- Definitional unfolding of `PaperLib.Dynamics.nonlinearObsMatrix`. -/
theorem nonlinearObsMatrix_def {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) :
    nonlinearObsMatrix f C x = nonlinearObsMatrixUpTo f C n x := rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.nonlinearObsMatrix`. -/
@[simp, grind =]
theorem nonlinearObsMatrix_apply {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) (p : Fin n × Fin l) (j : Fin n) :
    nonlinearObsMatrix f C x p j =
      fderiv ℝ (fun y ↦ iteratedLieDeriv f p.1.val (fun z ↦ (C *ᵥ z) p.2) y) x
        (Pi.single j 1) := rfl

/-- Smoothness of each linear readout coordinate `y ↦ (C *ᵥ y) i`. -/
private lemma contDiff_mulVec_coord {n l : ℕ} (C : Matrix (Fin l) (Fin n) ℝ) (i : Fin l) :
    ContDiff ℝ ⊤ (fun y : Fin n → ℝ ↦ (C *ᵥ y) i) := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) i).comp
      (LinearMap.toContinuousLinearMap C.mulVecLin)
  exact L.contDiff

/-- Smoothness of `iteratedLieDeriv f r (fun z ↦ (C *ᵥ z) i)` when `ContDiff ℝ ⊤ f`. -/
theorem contDiff_iteratedLieDeriv_mulVec {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ ⊤ f) (C : Matrix (Fin l) (Fin n) ℝ) (r : ℕ) (i : Fin l) :
    ContDiff ℝ ⊤ (iteratedLieDeriv f r (fun z ↦ (C *ᵥ z) i)) := by
  rw [← contDiffOn_univ]
  refine contDiffOn_iteratedLieDeriv isOpen_univ hf.contDiffOn
    (contDiff_mulVec_coord C i).contDiffOn r ?_ ?_
  · intro _
    exact le_top
  · exact le_top

/-- Smoothness of `PaperLib.Dynamics.nonlinearObsMapUpTo f C m` when `ContDiff ℝ ⊤ f`. -/
theorem contDiff_nonlinearObsMapUpTo {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ ⊤ f) (C : Matrix (Fin l) (Fin n) ℝ) (m : ℕ) :
    ContDiff ℝ ⊤ (nonlinearObsMapUpTo f C m) :=
  contDiff_pi.2 fun p ↦ contDiff_iteratedLieDeriv_mulVec hf C p.1.val p.2

/-- Smoothness of every entry `x ↦ nonlinearObsMatrixUpTo f C m x p j` when `ContDiff ℝ ⊤ f`. -/
theorem contDiff_nonlinearObsMatrixUpTo_apply {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ ⊤ f) (C : Matrix (Fin l) (Fin n) ℝ) (m : ℕ)
    (p : Fin m × Fin l) (j : Fin n) :
    ContDiff ℝ ⊤ (fun x ↦ nonlinearObsMatrixUpTo f C m x p j) :=
  ((contDiff_iteratedLieDeriv_mulVec hf C p.1.val p.2).fderiv_right (m := ⊤) le_top).clm_apply
    contDiff_const

/-- Continuity of the matrix-valued map `x ↦ nonlinearObsMatrixUpTo f C m x` when
`ContDiff ℝ ⊤ f`. -/
theorem continuous_nonlinearObsMatrixUpTo {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ ⊤ f) (C : Matrix (Fin l) (Fin n) ℝ) (m : ℕ) :
    Continuous (nonlinearObsMatrixUpTo f C m) :=
  continuous_matrix fun p j ↦ (contDiff_nonlinearObsMatrixUpTo_apply hf C m p j).continuous

/-- Continuity of `x ↦ nonlinearObsMatrix f C x` when `ContDiff ℝ ⊤ f`. -/
theorem continuous_nonlinearObsMatrix {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ ⊤ f) (C : Matrix (Fin l) (Fin n) ℝ) :
    Continuous (nonlinearObsMatrix f C) :=
  continuous_nonlinearObsMatrixUpTo hf C n

/-- Decomposition of any vector `v : Fin n → ℝ` into standard basis vectors `Pi.single j 1`. -/
private lemma eq_sum_smul_pi_single {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- Identification of the Fréchet derivative of `PaperLib.Dynamics.nonlinearObsMapUpTo f C m` at `x`
with matrix-vector multiplication by `PaperLib.Dynamics.nonlinearObsMatrixUpTo f C m x` (for smooth
`f`). -/
theorem fderiv_nonlinearObsMapUpTo_apply {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ ⊤ f) (C : Matrix (Fin l) (Fin n) ℝ) (m : ℕ) (x v : Fin n → ℝ) :
    fderiv ℝ (nonlinearObsMapUpTo f C m) x v = nonlinearObsMatrixUpTo f C m x *ᵥ v := by
  have hdiff : ∀ p : Fin m × Fin l,
      DifferentiableAt ℝ (fun y ↦ iteratedLieDeriv f p.1.val (fun z ↦ (C *ᵥ z) p.2) y) x :=
    fun p ↦ (contDiff_iteratedLieDeriv_mulVec hf C p.1.val p.2).contDiffAt.differentiableAt
      (by simp)
  have hfderiv : fderiv ℝ (nonlinearObsMapUpTo f C m) x =
      ContinuousLinearMap.pi fun q : Fin m × Fin l ↦
        fderiv ℝ (fun y ↦ iteratedLieDeriv f q.1.val (fun z ↦ (C *ᵥ z) q.2) y) x :=
    fderiv_pi hdiff
  ext p
  rw [hfderiv, ContinuousLinearMap.pi_apply]
  conv_lhs => rw [eq_sum_smul_pi_single v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, nonlinearObsMatrixUpTo_apply,
    mul_comm]

/-- Linear-map equality `(fderiv ℝ (nonlinearObsMapUpTo f C m) x).toLinearMap =
(nonlinearObsMatrixUpTo f C m x).mulVecLin`. -/
theorem toLinearMap_fderiv_nonlinearObsMapUpTo {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ ⊤ f) (C : Matrix (Fin l) (Fin n) ℝ) (m : ℕ) (x : Fin n → ℝ) :
    (fderiv ℝ (nonlinearObsMapUpTo f C m) x).toLinearMap =
      (nonlinearObsMatrixUpTo f C m x).mulVecLin :=
  LinearMap.ext fun v ↦ fderiv_nonlinearObsMapUpTo_apply hf C m x v

/-- Trajectory chain rule for iterated Lie derivatives of the linear readout: along any global
trajectory `γ` of `f`, the time derivative of $s \mapsto L_f^r (C z)_i (\gamma(s))$ at `t` is
$L_f^{r+1} (C z)_i (\gamma(t))$. -/
theorem hasDerivAt_iteratedLieDeriv_mulVec {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ ⊤ f) (C : Matrix (Fin l) (Fin n) ℝ) {γ : ℝ → Fin n → ℝ}
    (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t) (r : ℕ) (i : Fin l) (t : ℝ) :
    HasDerivAt (fun s ↦ iteratedLieDeriv f r (fun z ↦ (C *ᵥ z) i) (γ s))
      (iteratedLieDeriv f (r + 1) (fun z ↦ (C *ᵥ z) i) (γ t)) t := by
  have hdiff : DifferentiableAt ℝ (iteratedLieDeriv f r (fun z ↦ (C *ᵥ z) i)) (γ t) :=
    (contDiff_iteratedLieDeriv_mulVec hf C r i).contDiffAt.differentiableAt (by simp)
  simpa only [iteratedLieDeriv_succ] using hasDerivAt_comp_of_hasDerivAt (hγ t) hdiff

/-- If two global trajectories `γ₀, γ₁` of a smooth vector field `f` produce identical linear
outputs `C *ᵥ γ₀ s = C *ᵥ γ₁ s` on a nontrivial interval `[0, T]` (`0 < T`), then all iterated
Lie derivatives $L_f^r (C z)_i$ agree along `[0, T]`, and in particular at `s = 0`. -/
theorem iteratedLieDeriv_mulVec_eq_of_eqOn_Icc {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ ⊤ f) (C : Matrix (Fin l) (Fin n) ℝ)
    {γ₀ γ₁ : ℝ → Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ₀ : ∀ t : ℝ, HasDerivAt γ₀ (f (γ₀ t)) t)
    (hγ₁ : ∀ t : ℝ, HasDerivAt γ₁ (f (γ₁ t)) t)
    (hout : ∀ s ∈ Set.Icc 0 T, C *ᵥ γ₀ s = C *ᵥ γ₁ s) (r : ℕ) (i : Fin l) :
    iteratedLieDeriv f r (fun z ↦ (C *ᵥ z) i) (γ₀ 0) =
      iteratedLieDeriv f r (fun z ↦ (C *ᵥ z) i) (γ₁ 0) := by
  have hall : ∀ k : ℕ, ∀ s ∈ Set.Icc 0 T,
      iteratedLieDeriv f k (fun z ↦ (C *ᵥ z) i) (γ₀ s) =
        iteratedLieDeriv f k (fun z ↦ (C *ᵥ z) i) (γ₁ s) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      simpa only [iteratedLieDeriv_zero] using congrFun (hout s hs) i
    | succ k ih =>
      have hIco : ∀ s ∈ Set.Ico 0 T,
          iteratedLieDeriv f (k + 1) (fun z ↦ (C *ᵥ z) i) (γ₀ s) =
            iteratedLieDeriv f (k + 1) (fun z ↦ (C *ᵥ z) i) (γ₁ s) := by
        intro s hs
        have hd0 : HasDerivWithinAt
            (fun τ ↦ iteratedLieDeriv f k (fun z ↦ (C *ᵥ z) i) (γ₀ τ))
            (iteratedLieDeriv f (k + 1) (fun z ↦ (C *ᵥ z) i) (γ₀ s)) (Set.Ici s) s :=
          (hasDerivAt_iteratedLieDeriv_mulVec hf C hγ₀ k i s).hasDerivWithinAt
        have hd1 : HasDerivWithinAt
            (fun τ ↦ iteratedLieDeriv f k (fun z ↦ (C *ᵥ z) i) (γ₁ τ))
            (iteratedLieDeriv f (k + 1) (fun z ↦ (C *ᵥ z) i) (γ₁ s)) (Set.Ici s) s :=
          (hasDerivAt_iteratedLieDeriv_mulVec hf C hγ₁ k i s).hasDerivWithinAt
        have hev : (fun τ ↦ iteratedLieDeriv f k (fun z ↦ (C *ᵥ z) i) (γ₁ τ)) =ᶠ[𝓝[≥] s]
            (fun τ ↦ iteratedLieDeriv f k (fun z ↦ (C *ᵥ z) i) (γ₀ τ)) :=
          Filter.eventuallyEq_of_mem (Icc_mem_nhdsGE_of_mem hs) fun τ hτ ↦ (ih τ hτ).symm
        have hd0' : HasDerivWithinAt
            (fun τ ↦ iteratedLieDeriv f k (fun z ↦ (C *ᵥ z) i) (γ₁ τ))
            (iteratedLieDeriv f (k + 1) (fun z ↦ (C *ᵥ z) i) (γ₀ s)) (Set.Ici s) s :=
          hd0.congr_of_eventuallyEq hev (ih s ⟨hs.1, hs.2.le⟩).symm
        have hdw0 := hd0'.derivWithin (uniqueDiffWithinAt_Ici s)
        have hdw1 := hd1.derivWithin (uniqueDiffWithinAt_Ici s)
        exact hdw0.symm.trans hdw1
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hc0 : Continuous fun τ ↦ iteratedLieDeriv f (k + 1) (fun z ↦ (C *ᵥ z) i) (γ₀ τ) :=
          (contDiff_iteratedLieDeriv_mulVec hf C (k + 1) i).continuous.comp
            (continuous_iff_continuousAt.2 fun τ ↦ (hγ₀ τ).continuousAt)
        have hc1 : Continuous fun τ ↦ iteratedLieDeriv f (k + 1) (fun z ↦ (C *ᵥ z) i) (γ₁ τ) :=
          (contDiff_iteratedLieDeriv_mulVec hf C (k + 1) i).continuous.comp
            (continuous_iff_continuousAt.2 fun τ ↦ (hγ₁ τ).continuousAt)
        have hcl : s ∈ closure (Set.Ico 0 s) := by
          rw [closure_Ico hT.ne]
          exact ⟨hT.le, le_rfl⟩
        exact Set.EqOn.closure hIco hc0 hc1 hcl
      · exact hIco s ⟨hs.1, hlt⟩
  exact hall r 0 ⟨le_rfl, hT.le⟩

/-! ### 3. Hermann--Krener Nonlinear Observability Rank Theorem -/

/-- **Hermann--Krener Pointwise Sufficiency.** If `M ⊆ (Fin n → ℝ)` is open, `f` is smooth and
complete on `M`, `x₀ ∈ M`, and `(nonlinearObsMatrix f C x₀).rank = n`, then the system is locally
weakly observable at `x₀` on `M`. -/
theorem isLocallyWeaklyObservableAt_of_rank_eq {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {C : Matrix (Fin l) (Fin n) ℝ} {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hM : IsOpen M) (hf : ContDiff ℝ ⊤ f) (hcomp : IsCompleteAutonomousOn f M)
    (hx₀ : x₀ ∈ M) (hrank : (nonlinearObsMatrix f C x₀).rank = n) :
    IsLocallyWeaklyObservableAt f C M x₀ := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le le_top
  rw [isLocallyWeaklyObservableAt_iff hf1]
  have hinj_mul : Function.Injective (nonlinearObsMatrix f C x₀).mulVec := by
    rw [← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
    exact hrank
  let D : (Fin n → ℝ) →L[ℝ] (Fin n × Fin l → ℝ) := fderiv ℝ (nonlinearObsMapUpTo f C n) x₀
  have hker : LinearMap.ker D.toLinearMap = ⊥ := by
    rw [toLinearMap_fderiv_nonlinearObsMapUpTo hf C n x₀, ← nonlinearObsMatrix_def,
      LinearMap.ker_eq_bot, Matrix.coe_mulVecLin]
    exact hinj_mul
  obtain ⟨L_lin, hL_left⟩ := D.toLinearMap.exists_leftInverse_of_injective hker
  let L : (Fin n × Fin l → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap L_lin
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ L (nonlinearObsMapUpTo f C n x)
  have hΦ_smooth : ContDiff ℝ ⊤ Φ :=
    L.contDiff.comp (contDiff_nonlinearObsMapUpTo hf C n)
  have hL_comp : L.comp D = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    ext v i
    have hv := LinearMap.congr_fun hL_left v
    simpa [L] using congrFun hv i
  have hΦ_fderiv : HasFDerivAt Φ
      (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x₀ := by
    have hd : HasFDerivAt (nonlinearObsMapUpTo f C n) D x₀ :=
      ((contDiff_nonlinearObsMapUpTo hf C n).contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hcomp_d := L.hasFDerivAt.comp x₀ hd
    simpa [Φ, Function.comp_def, hL_comp] using hcomp_d
  have hΦ_strict : HasStrictFDerivAt Φ
      (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x₀ :=
    hΦ_smooth.contDiffAt.hasStrictFDerivAt hΦ_fderiv (by simp)
  let e := hΦ_strict.toOpenPartialHomeomorph Φ
  have hx₀_src : x₀ ∈ e.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
  refine ⟨e.source ∩ M, Set.inter_subset_right, e.open_source.inter hM, ⟨hx₀_src, hx₀⟩, ?_⟩
  intro V hVU hVopen hx₀V x₁ hx₁V hx₁ne
  obtain ⟨γ₀, hγ₀0, _, hγ₀_deriv⟩ := hcomp x₀ (hVU hx₀V).2
  obtain ⟨γ₁, hγ₁0, _, hγ₁_deriv⟩ := hcomp x₁ (hVU hx₁V).2
  have hc0 : Continuous γ₀ := continuous_iff_continuousAt.2 fun t ↦ (hγ₀_deriv t).continuousAt
  have hc1 : Continuous γ₁ := continuous_iff_continuousAt.2 fun t ↦ (hγ₁_deriv t).continuousAt
  have hnhds0 : γ₀ ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    hc0.continuousAt.preimage_mem_nhds (hVopen.mem_nhds (by rwa [hγ₀0]))
  have hnhds1 : γ₁ ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    hc1.continuousAt.preimage_mem_nhds (hVopen.mem_nhds (by rwa [hγ₁0]))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hnhds0 hnhds1)
  have hT : 0 < ε / 2 := half_pos hε
  have hsub_ball : Set.Icc 0 (ε / 2) ⊆ Metric.ball (0 : ℝ) ε := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2]
  refine ⟨ε / 2, γ₀, γ₁, hT, hγ₀0, hγ₁0, fun s hs ↦ ?_, ?_⟩
  · have hs_mem := hball (hsub_ball hs)
    exact ⟨hs_mem.1, hs_mem.2, (hγ₀_deriv s).hasDerivWithinAt, (hγ₁_deriv s).hasDerivWithinAt⟩
  · by_contra! hout_eq
    have hobs_eq : nonlinearObsMapUpTo f C n x₀ = nonlinearObsMapUpTo f C n x₁ := by
      ext p
      rw [← hγ₀0, ← hγ₁0]
      exact iteratedLieDeriv_mulVec_eq_of_eqOn_Icc hf C hT hγ₀_deriv hγ₁_deriv hout_eq p.1.val p.2
    have hΦ_eq : e x₀ = e x₁ := by
      change Φ x₀ = Φ x₁
      simp only [Φ, hobs_eq]
    have hx_eq : x₀ = x₁ := e.injOn (hVU hx₀V).1 (hVU hx₁V).1 hΦ_eq
    exact hx₁ne hx_eq.symm

/-- For any finite-row real matrix `A : Matrix m (Fin n) ℝ`, `A.rank = n` if and only if
`(Aᵀ * A).det ≠ 0`. -/
private lemma rank_eq_fin_iff_det_transpose_mul_self_ne_zero {m : Type*} [Fintype m] {n : ℕ}
    (A : Matrix m (Fin n) ℝ) :
    A.rank = n ↔ (Aᵀ * A).det ≠ 0 := by
  have h1 : A.rank = n ↔ A.rank = Fintype.card (Fin n) := by rw [Fintype.card_fin]
  have hker : LinearMap.ker (Aᵀ * A).mulVecLin = LinearMap.ker A.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]⟩
    have hdot : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0 := by
      calc
        (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
        _ = v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv, dotProduct_zero]
    ext i
    have hsum : ∑ p : m, (A *ᵥ v) p * (A *ᵥ v) p = 0 := hdot
    have hp := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ mul_self_nonneg _).1 hsum i
      (Finset.mem_univ i)
    exact mul_self_eq_zero.1 hp
  rw [h1, Matrix.rank_eq_card_iff_mulVec_injective, ← Matrix.coe_mulVecLin,
    ← LinearMap.ker_eq_bot, ← hker, LinearMap.ker_eq_bot, Matrix.coe_mulVecLin,
    Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- **Openness of the full-rank observability locus.** When `M` is open and `f` is smooth, the set
`{x ∈ M | (nonlinearObsMatrix f C x).rank = n}` is open. -/
theorem isOpen_rank_nonlinearObsMatrix_eq {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {C : Matrix (Fin l) (Fin n) ℝ} {M : Set (Fin n → ℝ)}
    (hM : IsOpen M) (hf : ContDiff ℝ ⊤ f) :
    IsOpen {x ∈ M | (nonlinearObsMatrix f C x).rank = n} := by
  have heq : {x ∈ M | (nonlinearObsMatrix f C x).rank = n} =
      M ∩ {x : Fin n → ℝ | ((nonlinearObsMatrix f C x)ᵀ * nonlinearObsMatrix f C x).det ≠ 0} := by
    ext x
    simp [rank_eq_fin_iff_det_transpose_mul_self_ne_zero]
  rw [heq]
  have hcont_A : Continuous (nonlinearObsMatrix f C) := continuous_nonlinearObsMatrix hf C
  exact hM.inter (isOpen_ne.preimage (hcont_A.matrix_transpose.matrix_mul hcont_A).matrix_det)

/-- A subset `S` is **open and dense** in `M` if `S` is open, `S ⊆ M`, and `M ⊆ closure S`. -/
@[expose]
def IsOpenDenseIn {n : ℕ} (S M : Set (Fin n → ℝ)) : Prop :=
  IsOpen S ∧ S ⊆ M ∧ M ⊆ closure S

/-- Definitional unfolding of `PaperLib.Dynamics.IsOpenDenseIn`. -/
theorem isOpenDenseIn_def {n : ℕ} (S M : Set (Fin n → ℝ)) :
    IsOpenDenseIn S M = (IsOpen S ∧ S ⊆ M ∧ M ⊆ closure S) := rfl

/-- Characterization of `PaperLib.Dynamics.IsOpenDenseIn`. -/
@[grind =]
theorem isOpenDenseIn_iff {n : ℕ} {S M : Set (Fin n → ℝ)} :
    IsOpenDenseIn S M ↔ IsOpen S ∧ S ⊆ M ∧ M ⊆ closure S := Iff.rfl

/-- Lower semicontinuity of matrix rank: if `A : E → Matrix α β ℝ` is continuous at `x₀`, then
`A x₀`'s rank is a local lower bound on an open neighborhood of `x₀`. -/
private lemma exists_isOpen_rank_ge_of_continuous {E α β : Type*} [TopologicalSpace E]
    [Finite α] [Finite β] {A : E → Matrix α β ℝ} (hA : Continuous A) (x₀ : E) :
    ∃ W : Set E, IsOpen W ∧ x₀ ∈ W ∧ ∀ x ∈ W, (A x₀).rank ≤ (A x).rank := by
  have := Fintype.ofFinite β
  obtain ⟨r_emb, c_emb, hdet⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.1 (le_rfl : (A x₀).rank ≤ (A x₀).rank)
  let hsub : E → Matrix (Fin (A x₀).rank) (Fin (A x₀).rank) ℝ :=
    fun x ↦ (A x).submatrix r_emb c_emb
  have hcont_sub : Continuous hsub :=
    continuous_matrix fun i j ↦
      (continuous_apply (c_emb j)).comp ((continuous_apply (r_emb i)).comp hA)
  refine ⟨{x | (hsub x).det ≠ 0}, isOpen_ne.preimage hcont_sub.matrix_det, hdet, fun x hx ↦ ?_⟩
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2 ⟨r_emb, c_emb, hx⟩

/-- Every nonempty open set `W` contains a nonempty open subset `U ⊆ W` on which the integer-valued
lower-semicontinuous rank `x ↦ (A x).rank` (bounded above by `Fintype.card β`) is constant. -/
private lemma exists_nonempty_isOpen_const_rank {E α β : Type*} [TopologicalSpace E]
    [Finite α] [Finite β] {A : E → Matrix α β ℝ} (hA : Continuous A)
    {W : Set E} (hWopen : IsOpen W) (hWne : W.Nonempty) :
    ∃ (U : Set E) (r : ℕ), U ⊆ W ∧ IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, (A x).rank = r := by
  classical
  have := Fintype.ofFinite β
  let S : Finset ℕ := Finset.filter (fun k ↦ ∃ x ∈ W, (A x).rank = k)
    (Finset.range (Fintype.card β + 1))
  have hSne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hWne
    refine ⟨(A x₀).rank, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, x₀, hx₀, rfl⟩⟩
    exact Nat.lt_succ_of_le (A x₀).rank_le_card_width
  let r := S.max' hSne
  have hr_mem : r ∈ S := S.max'_mem hSne
  obtain ⟨_, x₀, hx₀W, hr_eq⟩ := Finset.mem_filter.1 hr_mem
  obtain ⟨W₁, hW₁open, hx₀W₁, hge⟩ := exists_isOpen_rank_ge_of_continuous hA x₀
  refine ⟨W ∩ W₁, r, Set.inter_subset_left, hWopen.inter hW₁open, ⟨x₀, hx₀W, hx₀W₁⟩, ?_⟩
  intro x ⟨hxW, hxW₁⟩
  have hle_r : (A x).rank ≤ r := by
    refine S.le_max' (A x).rank (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, x, hxW, rfl⟩)
    exact Nat.lt_succ_of_le (A x).rank_le_card_width
  have hge_r : r ≤ (A x).rank := hr_eq ▸ hge x hxW₁
  exact le_antisymm hle_r hge_r

/-- Simultaneously stabilizing the ranks of `nonlinearObsMatrixUpTo f C m` for all `1 ≤ m ≤ k` on a
nonempty open subset `U ⊆ W`. -/
private lemma exists_nonempty_isOpen_const_obs_ranks {n l : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ ⊤ f) (C : Matrix (Fin l) (Fin n) ℝ)
    {W : Set (Fin n → ℝ)} (hWopen : IsOpen W) (hWne : W.Nonempty) (k : ℕ) :
    ∃ (U : Set (Fin n → ℝ)) (rk : ℕ → ℕ),
      U ⊆ W ∧ IsOpen U ∧ U.Nonempty ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ x ∈ U, (nonlinearObsMatrixUpTo f C m x).rank = rk m := by
  induction k with
  | zero =>
    exact ⟨W, fun _ ↦ 0, Set.Subset.rfl, hWopen, hWne, fun m hm1 hm0 ↦ by omega⟩
  | succ k ih =>
    obtain ⟨U₀, rk₀, hU₀W, hU₀open, hU₀ne, hU₀rk⟩ := ih
    obtain ⟨U₁, r₁, hU₁U₀, hU₁open, hU₁ne, hU₁rk⟩ :=
      exists_nonempty_isOpen_const_rank (continuous_nonlinearObsMatrixUpTo hf C (k + 1))
        hU₀open hU₀ne
    refine ⟨U₁, fun m ↦ if m = k + 1 then r₁ else rk₀ m, hU₁U₀.trans hU₀W, hU₁open, hU₁ne, ?_⟩
    intro m hm1 hmk x hx
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · simp [hU₁rk x hx]
    · have hne : m ≠ k + 1 := by omega
      simp [hne, hU₀rk m hm1 (by omega) x (hU₁U₀ hx)]

/-- Monotonicity of `(nonlinearObsMatrixUpTo f C m x).rank` in the truncation order `m ≤ m'`. -/
private lemma rank_nonlinearObsMatrixUpTo_mono {n l : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) {m m' : ℕ} (hmm' : m ≤ m') :
    (nonlinearObsMatrixUpTo f C m x).rank ≤ (nonlinearObsMatrixUpTo f C m' x).rank := by
  let emb : Fin m × Fin l → Fin m' × Fin l := fun p ↦ (Fin.castLE hmm' p.1, p.2)
  have hsub : nonlinearObsMatrixUpTo f C m x =
      (nonlinearObsMatrixUpTo f C m' x).submatrix emb id := by
    ext p j
    rfl
  rw [hsub]
  exact Matrix.rank_submatrix_le _ emb (Equiv.refl (Fin n)).toEmbedding

/-- Zeroth-order row `(⟨0, hm⟩, i)` of `nonlinearObsMatrixUpTo f C m x` equals row `i` of `C`. -/
private lemma nonlinearObsMatrixUpTo_zero_row_apply {n l m : ℕ} (hm : 0 < m)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (C : Matrix (Fin l) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin l) (j : Fin n) :
    nonlinearObsMatrixUpTo f C m x (⟨0, hm⟩, i) j = C i j := by
  simp only [nonlinearObsMatrixUpTo_apply, iteratedLieDeriv_zero]
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) i).comp
      (LinearMap.toContinuousLinearMap C.mulVecLin)
  have hfderiv : fderiv ℝ (fun z : Fin n → ℝ ↦ (C *ᵥ z) i) x = L := L.hasFDerivAt.fderiv
  rw [hfderiv]
  simp [L]

/-- If `(nonlinearObsMatrixUpTo f C 1 x).rank = 0`, then `C = 0`. -/
private lemma eq_zero_of_rank_nonlinearObsMatrixUpTo_one_eq_zero {n l : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ)
    (hr0 : (nonlinearObsMatrixUpTo f C 1 x).rank = 0) : C = 0 := by
  have hbot : LinearMap.range (nonlinearObsMatrixUpTo f C 1 x).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.1
      ((nonlinearObsMatrixUpTo f C 1 x).finrank_range_mulVecLin.trans hr0)
  ext i j
  have hmem : nonlinearObsMatrixUpTo f C 1 x *ᵥ Pi.single j (1 : ℝ) ∈
      LinearMap.range (nonlinearObsMatrixUpTo f C 1 x).mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hj : (nonlinearObsMatrixUpTo f C 1 x *ᵥ Pi.single j (1 : ℝ)) (0, i) = 0 :=
    congrFun hmem (0, i)
  have hrow : ∀ k : Fin n, nonlinearObsMatrixUpTo f C 1 x (0, i) k = C i k :=
    nonlinearObsMatrixUpTo_zero_row_apply Nat.one_pos f C x i
  have hentry : (nonlinearObsMatrixUpTo f C 1 x *ᵥ Pi.single j (1 : ℝ)) (0, i) = C i j := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply, hrow]
  exact hentry.symm.trans hj

/-- In `Fin k → ℝ` with `1 ≤ k`, every open ball around `w₀` of radius `δ > 0` contains a point
`w₁ ≠ w₀`. -/
private lemma exists_ne_mem_ball_fin {k : ℕ} (hk : 1 ≤ k) (w₀ : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w₁ ∈ Metric.ball w₀ δ, w₁ ≠ w₀ := by
  let i₀ : Fin k := ⟨0, hk⟩
  let e₀ : Fin k → ℝ := Pi.single i₀ (1 : ℝ)
  refine ⟨w₀ + (δ / 2) • e₀, ?_, fun heq ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]
    have hnorm_le : ‖e₀‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      by_cases hj : j = i₀ <;> simp [e₀, hj]
    linarith [mul_le_of_le_one_right (half_pos hδ).le hnorm_le]
  · have h0 := congrFun heq i₀
    simp only [e₀, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      add_eq_left] at h0
    linarith

/-- Constant-rank Frobenius-type output reduction step: if `nonlinearObsMatrixUpTo f C m` and
`nonlinearObsMatrixUpTo f C (m + 1)` both have constant rank `r` (`1 ≤ r < n`) on an open set `U`
containing `x₀`, then `x₀` is **not** locally weakly observable on any superset `M ⊇ U`. -/
private lemma not_isLocallyWeaklyObservableAt_of_const_rank_step {n l m r : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {C : Matrix (Fin l) (Fin n) ℝ}
    {M U : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (hf : ContDiff ℝ ⊤ f) (_hUM : U ⊆ M) (hUopen : IsOpen U) (hx₀U : x₀ ∈ U)
    (_hm1 : 1 ≤ m) (hrn : r < n)
    (hr_m : ∀ x ∈ U, (nonlinearObsMatrixUpTo f C m x).rank = r)
    (hr_succ : ∀ x ∈ U, (nonlinearObsMatrixUpTo f C (m + 1) x).rank = r) :
    ¬ IsLocallyWeaklyObservableAt f C M x₀ := by
  rw [isLocallyWeaklyObservableAt_iff (hf.of_le le_top)]
  rintro ⟨U_obs, _, hU_obs_open, hx₀_obs, hdist_all⟩
  obtain ⟨row_emb, col_emb, hdet_x₀⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.1 (hr_m x₀ hx₀U).ge
  let φ : (Fin n → ℝ) → (Fin r → ℝ) := fun x k ↦ nonlinearObsMapUpTo f C m x (row_emb k)
  have hφ_smooth : ContDiff ℝ ⊤ φ :=
    contDiff_pi.2 fun k ↦ contDiff_iteratedLieDeriv_mulVec hf C (row_emb k).1.val (row_emb k).2
  let A_φ : (Fin n → ℝ) → Matrix (Fin r) (Fin n) ℝ :=
    fun x ↦ (nonlinearObsMatrixUpTo f C m x).submatrix row_emb id
  have hcont_Aφ : Continuous A_φ :=
    continuous_matrix fun k j ↦
      (contDiff_nonlinearObsMatrixUpTo_apply hf C m (row_emb k) j).continuous
  have hfderiv_φ : ∀ x, (fderiv ℝ φ x).toLinearMap = (A_φ x).mulVecLin := by
    intro x
    refine LinearMap.ext fun v ↦ ?_
    ext k
    have hdiff : ∀ q : Fin r, DifferentiableAt ℝ (fun y ↦ φ y q) x :=
      fun q ↦ ((contDiff_iteratedLieDeriv_mulVec hf C (row_emb q).1.val
        (row_emb q).2).contDiffAt).differentiableAt (by simp)
    change (fderiv ℝ φ x v) k = (A_φ x *ᵥ v) k
    rw [fderiv_pi hdiff, ContinuousLinearMap.pi_apply]
    conv_lhs => rw [eq_sum_smul_pi_single v]
    rw [map_sum]
    simp only [φ, A_φ, nonlinearObsMapUpTo_apply, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, id_eq, nonlinearObsMatrixUpTo_apply, mul_comm]
  let U_det : Set (Fin n → ℝ) := {x | ((A_φ x).submatrix id col_emb).det ≠ 0}
  have hU_det_open : IsOpen U_det := by
    have hcont_sub : Continuous fun x ↦ (A_φ x).submatrix id col_emb :=
      continuous_matrix fun k j ↦
        (continuous_apply (col_emb j)).comp ((continuous_apply k).comp hcont_Aφ)
    exact isOpen_ne.preimage hcont_sub.matrix_det
  have hx₀_det : x₀ ∈ U_det := by simpa [U_det, A_φ, Matrix.submatrix_submatrix] using hdet_x₀
  have hrank_Aφ : ∀ x ∈ U_det, (A_φ x).rank = r := fun x hx ↦
    le_antisymm (by simpa using (A_φ x).rank_le_card_height)
      (Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2
        ⟨(Equiv.refl (Fin r)).toEmbedding, col_emb, hx⟩)
  have hker_eq : ∀ x ∈ U ∩ U_det,
      LinearMap.ker (A_φ x).mulVecLin =
        LinearMap.ker (nonlinearObsMatrixUpTo f C (m + 1) x).mulVecLin := by
    intro x ⟨hxU, hx_det⟩
    have hker_le : LinearMap.ker (nonlinearObsMatrixUpTo f C (m + 1) x).mulVecLin ≤
        LinearMap.ker (A_φ x).mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      ext k
      have hp := congrFun hv (Fin.castLE (Nat.le_succ m) (row_emb k).1, (row_emb k).2)
      simpa [A_φ, Matrix.mulVec, dotProduct] using hp
    refine (Submodule.eq_of_le_of_finrank_eq hker_le ?_).symm
    have hdim1 := (nonlinearObsMatrixUpTo f C (m + 1) x).mulVecLin.finrank_range_add_finrank_ker
    have hdim2 := (A_φ x).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin, hr_succ x hxU] at hdim1
    rw [Matrix.finrank_range_mulVecLin, hrank_Aφ x hx_det] at hdim2
    omega
  let Dφ₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) := (fderiv ℝ φ x₀).toLinearMap
  have hsurj_Dφ₀ : Function.Surjective Dφ₀ := by
    have heq_Dφ₀ : Dφ₀ = (A_φ x₀).mulVecLin := hfderiv_φ x₀
    rw [heq_Dφ₀, Matrix.coe_mulVecLin, Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    exact hrank_Aφ x₀ hx₀_det
  have hfinrank_ker₀ : Module.finrank ℝ (LinearMap.ker Dφ₀) = n - r := by
    have h := Dφ₀.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj_Dφ₀, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at h
    omega
  obtain ⟨Q, hQ_compl⟩ := (LinearMap.ker Dφ₀).exists_isCompl
  let proj_ker : (Fin n → ℝ) →ₗ[ℝ] LinearMap.ker Dφ₀ := Submodule.projectionOnto _ _ hQ_compl
  let ker_equiv : LinearMap.ker Dφ₀ ≃ₗ[ℝ] (Fin (n - r) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _
      (hfinrank_ker₀.trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))
  let π_lin : (Fin n → ℝ) →ₗ[ℝ] (Fin (n - r) → ℝ) := ker_equiv.toLinearMap.comp proj_ker
  let π : (Fin n → ℝ) →L[ℝ] (Fin (n - r) → ℝ) := LinearMap.toContinuousLinearMap π_lin
  let Ψ : (Fin n → ℝ) → (Fin r → ℝ) × (Fin (n - r) → ℝ) := fun x ↦ (φ x, π x)
  have hΨ_smooth : ContDiff ℝ ⊤ Ψ := hφ_smooth.prodMk π.contDiff
  let Ψ'_clm : (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin (n - r) → ℝ) := (fderiv ℝ φ x₀).prod π
  have hker_Ψ' : LinearMap.ker Ψ'_clm.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv_mem : v ∈ LinearMap.ker Dφ₀ := congrArg Prod.fst hv
    have hv2 : π_lin v = 0 := congrArg Prod.snd hv
    have hproj : proj_ker v = ⟨v, hv_mem⟩ :=
      Submodule.projectionOnto_apply_left hQ_compl ⟨v, hv_mem⟩
    have hzero_sub : (⟨v, hv_mem⟩ : LinearMap.ker Dφ₀) = 0 := by
      apply ker_equiv.injective
      simpa [π_lin, hproj] using hv2
    exact congrArg Subtype.val hzero_sub
  have hfinrank_eq : Module.finrank ℝ (Fin n → ℝ) =
      Module.finrank ℝ ((Fin r → ℝ) × (Fin (n - r) → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  let Ψ'_equiv : (Fin n → ℝ) ≃L[ℝ] (Fin r → ℝ) × (Fin (n - r) → ℝ) :=
    (Ψ'_clm.toLinearMap.linearEquivOfInjective (LinearMap.ker_eq_bot.1 hker_Ψ')
      hfinrank_eq).toContinuousLinearEquivOfContinuous Ψ'_clm.continuous
  have hΨ_fderiv_x₀ : HasFDerivAt Ψ (Ψ'_equiv : (Fin n → ℝ) →L[ℝ] _) x₀ :=
    ((hφ_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt).prodMk π.hasFDerivAt
  have hΨ_strict : HasStrictFDerivAt Ψ (Ψ'_equiv : (Fin n → ℝ) →L[ℝ] _) x₀ :=
    hΨ_smooth.contDiffAt.hasStrictFDerivAt hΨ_fderiv_x₀ (by simp)
  let e := hΨ_strict.toOpenPartialHomeomorph Ψ
  have hx₀_src : x₀ ∈ e.source := hΨ_strict.mem_toOpenPartialHomeomorph_source
  let z₀ : Fin r → ℝ := φ x₀
  let w₀ : Fin (n - r) → ℝ := π x₀
  have hΨ_x₀ : Ψ x₀ = (z₀, w₀) := rfl
  let DΨ : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin (n - r) → ℝ) := fderiv ℝ Ψ
  have hDΨ_x₀ : DΨ x₀ = (Ψ'_equiv : (Fin n → ℝ) →L[ℝ] _) := hΨ_fderiv_x₀.fderiv
  have hinv_nhds : {x : Fin n → ℝ | (DΨ x).IsInvertible} ∈ 𝓝 x₀ := by
    change DΨ ⁻¹' {L | L.IsInvertible} ∈ 𝓝 x₀
    refine (hΨ_smooth.continuous_fderiv (by simp)).continuousAt.preimage_mem_nhds ?_
    change {L | L.IsInvertible} ∈ 𝓝 (DΨ x₀)
    rw [hDΨ_x₀]
    exact ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds ⟨Ψ'_equiv, rfl⟩
  let S_good : Set (Fin n → ℝ) :=
    e.source ∩ U ∩ U_det ∩ U_obs ∩ {x | (DΨ x).IsInvertible}
  have hS_nhds : S_good ∈ 𝓝 x₀ :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (Filter.inter_mem (e.open_source.mem_nhds hx₀_src) (hUopen.mem_nhds hx₀U))
      (hU_det_open.mem_nhds hx₀_det)) (hU_obs_open.mem_nhds hx₀_obs)) hinv_nhds
  have hpre_nhds : e.target ∩ e.symm ⁻¹' S_good ∈ 𝓝 (z₀, w₀) := by
    have h1 : e.target ∈ 𝓝 (z₀, w₀) :=
      e.open_target.mem_nhds (hΨ_x₀ ▸ hΨ_strict.image_mem_toOpenPartialHomeomorph_target)
    have he_x₀ : e x₀ = (z₀, w₀) := hΨ_x₀
    have hsymm_x₀ : e.symm (z₀, w₀) = x₀ := he_x₀ ▸ e.left_inv hx₀_src
    have h2 : e.symm ⁻¹' S_good ∈ 𝓝 (z₀, w₀) :=
      (e.continuousAt_symm
        (hΨ_x₀ ▸ hΨ_strict.image_mem_toOpenPartialHomeomorph_target)).preimage_mem_nhds
        (hsymm_x₀.symm ▸ hS_nhds)
    exact Filter.inter_mem h1 h2
  obtain ⟨Uz, hUz_nhds, Uw, hUw_nhds, hprod_sub⟩ := mem_nhds_prod_iff.1 hpre_nhds
  obtain ⟨δz, hδz, hBz_sub⟩ := Metric.mem_nhds_iff.1 hUz_nhds
  obtain ⟨δw, hδw, hBw_sub⟩ := Metric.mem_nhds_iff.1 hUw_nhds
  let Bz : Set (Fin r → ℝ) := Metric.ball z₀ δz
  let Bw : Set (Fin (n - r) → ℝ) := Metric.ball w₀ δw
  have hBzBw_sub : Bz ×ˢ Bw ⊆ e.target ∩ e.symm ⁻¹' S_good :=
    (Set.prod_mono hBz_sub hBw_sub).trans hprod_sub
  have hsymm_cd_fderiv : ∀ p ∈ Bz ×ˢ Bw,
      ContDiffAt ℝ ⊤ e.symm p ∧
      ∃ eqv : (Fin n → ℝ) ≃L[ℝ] (Fin r → ℝ) × (Fin (n - r) → ℝ),
        HasFDerivAt Ψ (eqv : (Fin n → ℝ) →L[ℝ] _) (e.symm p) ∧
        HasFDerivAt e.symm (eqv.symm : _ →L[ℝ] (Fin n → ℝ)) p := by
    intro p hp
    obtain ⟨hp_tgt, hx_good⟩ := hBzBw_sub hp
    obtain ⟨eqv, heqv⟩ := hx_good.2
    have hΨ_fd : HasFDerivAt Ψ (eqv : (Fin n → ℝ) →L[ℝ] _) (e.symm p) :=
      heqv ▸ (hΨ_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    exact ⟨e.contDiffAt_symm hp_tgt hΨ_fd hΨ_smooth.contDiffAt, eqv, hΨ_fd,
      e.hasFDerivAt_symm hp_tgt hΨ_fd⟩
  have hconst_w : ∀ p : Fin (m + 1) × Fin l, ∀ z ∈ Bz, ∀ w₁ ∈ Bw, ∀ w₂ ∈ Bw,
      nonlinearObsMapUpTo f C (m + 1) (e.symm (z, w₁)) p =
        nonlinearObsMapUpTo f C (m + 1) (e.symm (z, w₂)) p := by
    intro p z hz w₁ hw₁ w₂ hw₂
    let g : (Fin n → ℝ) → ℝ := fun x ↦ nonlinearObsMapUpTo f C (m + 1) x p
    have hg_smooth : ContDiff ℝ ⊤ g := contDiff_iteratedLieDeriv_mulVec hf C p.1.val p.2
    let h_w : (Fin (n - r) → ℝ) → ℝ := fun w ↦ g (e.symm (z, w))
    have hh_diff : DifferentiableOn ℝ h_w Bw := fun w hw ↦ by
      obtain ⟨_, _, _, hsymm_fd⟩ := hsymm_cd_fderiv (z, w) ⟨hz, hw⟩
      have hin_fd : HasFDerivAt (fun w' : Fin (n - r) → ℝ ↦ (z, w'))
          (ContinuousLinearMap.inr ℝ (Fin r → ℝ) (Fin (n - r) → ℝ)) w :=
        (hasFDerivAt_const z w).prodMk (hasFDerivAt_id w)
      have hg_fd := (hg_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        (x := e.symm (z, w))
      exact (hg_fd.comp w (hsymm_fd.comp w hin_fd)).differentiableAt.differentiableWithinAt
    have hh_fderiv_zero : ∀ w ∈ Bw, fderivWithin ℝ h_w Bw w = 0 := by
      intro w hw
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
      obtain ⟨_, eqv, hΨ_fd, hsymm_fd⟩ := hsymm_cd_fderiv (z, w) ⟨hz, hw⟩
      have hin_fd : HasFDerivAt (fun w' : Fin (n - r) → ℝ ↦ (z, w'))
          (ContinuousLinearMap.inr ℝ (Fin r → ℝ) (Fin (n - r) → ℝ)) w :=
        (hasFDerivAt_const z w).prodMk (hasFDerivAt_id w)
      have hg_fd := (hg_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        (x := e.symm (z, w))
      have hcomp_fd : HasFDerivAt h_w
          ((fderiv ℝ g (e.symm (z, w))).comp
            ((eqv.symm : _ →L[ℝ] (Fin n → ℝ)).comp
              (ContinuousLinearMap.inr ℝ (Fin r → ℝ) (Fin (n - r) → ℝ)))) w :=
        hg_fd.comp w (hsymm_fd.comp w hin_fd)
      rw [hcomp_fd.fderiv]
      ext u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, zero_apply]
      set x := e.symm (z, w)
      set v : Fin n → ℝ := eqv.symm (0, u)
      have heqv_eq : (eqv : (Fin n → ℝ) →L[ℝ] _) = (fderiv ℝ φ x).prod π :=
        hΨ_fd.unique (((hφ_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt).prodMk
          π.hasFDerivAt)
      have hφv : fderiv ℝ φ x v = 0 := by
        have h1 := congrArg Prod.fst (eqv.apply_symm_apply (0, u))
        have h2 : (eqv v).1 = fderiv ℝ φ x v := by
          rw [← ContinuousLinearEquiv.coe_coe, heqv_eq]
          rfl
        exact h2.symm.trans h1
      have hx_good : x ∈ S_good := (hBzBw_sub ⟨hz, hw⟩).2
      have hv_kerA : v ∈ LinearMap.ker (A_φ x).mulVecLin := by rw [← hfderiv_φ x]; exact hφv
      have hv_kerO : v ∈ LinearMap.ker (nonlinearObsMatrixUpTo f C (m + 1) x).mulVecLin := by
        rwa [← hker_eq x ⟨hx_good.1.1.1.2, hx_good.1.1.2⟩]
      have hOv : (nonlinearObsMatrixUpTo f C (m + 1) x *ᵥ v) p = 0 := congrFun hv_kerO p
      have hfderiv_all := congrFun (fderiv_nonlinearObsMapUpTo_apply hf C (m + 1) x v) p
      have hfderiv_p : fderiv ℝ g x v =
          (fderiv ℝ (nonlinearObsMapUpTo f C (m + 1)) x v) p := by
        have hdiff_all : ∀ q : Fin (m + 1) × Fin l,
            DifferentiableAt ℝ (fun y ↦ iteratedLieDeriv f q.1.val (fun z' ↦ (C *ᵥ z') q.2) y) x :=
          fun q ↦ (contDiff_iteratedLieDeriv_mulVec hf C q.1.val q.2).contDiffAt.differentiableAt
            (by simp)
        have hfp : fderiv ℝ (nonlinearObsMapUpTo f C (m + 1)) x =
            ContinuousLinearMap.pi fun q ↦
              fderiv ℝ (fun y ↦ iteratedLieDeriv f q.1.val (fun z' ↦ (C *ᵥ z') q.2) y) x :=
          fderiv_pi hdiff_all
        rw [hfp, ContinuousLinearMap.pi_apply]
        rfl
      change fderiv ℝ g x v = 0
      rw [hfderiv_p, hfderiv_all, hOv]
    exact (convex_ball w₀ δw).is_const_of_fderivWithin_eq_zero hh_diff hh_fderiv_zero hw₁ hw₂
  let F : (Fin r → ℝ) → (Fin r → ℝ) :=
    fun z k ↦ lieDeriv f (fun y ↦ φ y k) (e.symm (z, w₀))
  have hw₀_Bw : w₀ ∈ Bw := Metric.mem_ball_self hδw
  have hF_eq : ∀ z ∈ Bz, ∀ w ∈ Bw, ∀ k : Fin r,
      lieDeriv f (fun y ↦ φ y k) (e.symm (z, w)) = F z k := by
    intro z hz w hw k
    let p_succ : Fin (m + 1) × Fin l :=
      (⟨(row_emb k).1.val + 1, Nat.add_lt_add_right (row_emb k).1.isLt 1⟩, (row_emb k).2)
    simpa [F, φ, p_succ, nonlinearObsMapUpTo_apply, iteratedLieDeriv_succ] using
      hconst_w p_succ z hz w hw w₀ hw₀_Bw
  have hC_eq : ∀ z ∈ Bz, ∀ w ∈ Bw, C *ᵥ e.symm (z, w) = C *ᵥ e.symm (z, w₀) := by
    intro z hz w hw
    ext i
    let p_zero : Fin (m + 1) × Fin l := (⟨0, Nat.succ_pos m⟩, i)
    simpa [p_zero, nonlinearObsMapUpTo_apply, iteratedLieDeriv_zero] using
      hconst_w p_zero z hz w hw w₀ hw₀_Bw
  have hz₀_Bz : z₀ ∈ Bz := Metric.mem_ball_self hδz
  have hF_cdAt : ContDiffAt ℝ ⊤ F z₀ := by
    rw [contDiffAt_pi]
    intro k
    have hgk_cd : ContDiff ℝ ⊤ (fun y ↦ lieDeriv f (fun y' ↦ φ y' k) y) := by
      simpa [φ, nonlinearObsMapUpTo_apply, iteratedLieDeriv_succ] using
        contDiff_iteratedLieDeriv_mulVec hf C ((row_emb k).1.val + 1) (row_emb k).2
    exact hgk_cd.contDiffAt.comp z₀
      (((hsymm_cd_fderiv (z₀, w₀) ⟨hz₀_Bz, hw₀_Bw⟩).1).comp z₀
        (contDiffAt_id.prodMk contDiffAt_const))
  obtain ⟨K_F, U_lip, hU_lip_nhds, hF_lip_U⟩ :=
    (hF_cdAt.of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).exists_lipschitzOnWith
  obtain ⟨δz', hδz'_pos, hBz'_lip⟩ := Metric.mem_nhds_iff.1 hU_lip_nhds
  let δz₁ : ℝ := min (δz / 2) δz'
  have hδz₁_pos : 0 < δz₁ := lt_min (half_pos hδz) hδz'_pos
  let Bz₁ : Set (Fin r → ℝ) := Metric.ball z₀ δz₁
  have hBz₁_sub_Bz : Bz₁ ⊆ Bz :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hδz.le))
  have hF_lip : LipschitzOnWith K_F F Bz₁ :=
    hF_lip_U.mono ((Metric.ball_subset_ball (min_le_right _ _)).trans hBz'_lip)
  have hBz₁Bw_open : IsOpen (Bz₁ ×ˢ Bw) := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hBz₁Bw_tgt : Bz₁ ×ˢ Bw ⊆ e.target := fun p hp ↦ (hBzBw_sub ⟨hBz₁_sub_Bz hp.1, hp.2⟩).1
  let V : Set (Fin n → ℝ) := e.source ∩ Ψ ⁻¹' (Bz₁ ×ˢ Bw)
  have hV_open : IsOpen V := e.open_source.inter (hBz₁Bw_open.preimage hΨ_smooth.continuous)
  have hV_sub_obs : V ⊆ U_obs := fun x ⟨hx_src, hx_pre⟩ ↦ by
    have hx_eq : e.symm (Ψ x) = x := e.left_inv hx_src
    have hmem_good : e.symm (Ψ x) ∈ S_good :=
      (hBzBw_sub ⟨hBz₁_sub_Bz hx_pre.1, hx_pre.2⟩).2
    rw [hx_eq] at hmem_good
    exact hmem_good.1.2
  have hx₀V : x₀ ∈ V := ⟨hx₀_src, Metric.mem_ball_self hδz₁_pos, hw₀_Bw⟩
  obtain ⟨w₁, hw₁_Bw, hw₁_ne⟩ := exists_ne_mem_ball_fin (by omega : 1 ≤ n - r) w₀ hδw
  have hzw₁_tgt : (z₀, w₁) ∈ e.target := hBz₁Bw_tgt ⟨Metric.mem_ball_self hδz₁_pos, hw₁_Bw⟩
  let x₁ : Fin n → ℝ := e.symm (z₀, w₁)
  have hΨ_x₁ : Ψ x₁ = (z₀, w₁) := e.right_inv hzw₁_tgt
  have hx₁V : x₁ ∈ V := ⟨e.map_target hzw₁_tgt, by
    rw [Set.mem_preimage, hΨ_x₁]; exact ⟨Metric.mem_ball_self hδz₁_pos, hw₁_Bw⟩⟩
  have hx₁_ne : x₁ ≠ x₀ := fun heq ↦ hw₁_ne <| by
    have h := congrArg (Prod.snd ∘ Ψ) heq; simpa [Function.comp_apply, hΨ_x₁, hΨ_x₀] using h
  obtain ⟨T, γ₀, γ₁, _, hγ₀0, hγ₁0, htraj, t_dist, ht_dist, hne_out⟩ :=
    hdist_all V hV_sub_obs hV_open hx₀V x₁ hx₁V hx₁_ne
  let ζ₀ : ℝ → Fin r → ℝ := fun s ↦ φ (γ₀ s)
  let ζ₁ : ℝ → Fin r → ℝ := fun s ↦ φ (γ₁ s)
  have hζ₀_cont : ContinuousOn ζ₀ (Set.Icc 0 T) :=
    hφ_smooth.continuous.comp_continuousOn fun s hs ↦ (htraj s hs).2.2.1.continuousWithinAt
  have hζ₁_cont : ContinuousOn ζ₁ (Set.Icc 0 T) :=
    hφ_smooth.continuous.comp_continuousOn fun s hs ↦ (htraj s hs).2.2.2.continuousWithinAt
  have hζ_deriv : ∀ (γ : ℝ → Fin n → ℝ),
      (∀ s ∈ Set.Icc 0 T, γ s ∈ V ∧ HasDerivWithinAt γ (f (γ s)) (Set.Icc 0 T) s) →
      ∀ s ∈ Set.Ico 0 T,
        HasDerivWithinAt (fun τ ↦ φ (γ τ)) (F (φ (γ s))) (Set.Ici s) s := by
    intro γ hγ s hs
    have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le⟩
    have hγ_V : γ s ∈ V := (hγ s hs_Icc).1
    have hcomp_d :=
      ((hφ_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivWithinAt
        s (hasDerivWithinAt_Ici_of_Icc hs (hγ s hs_Icc).2)
    refine hcomp_d.congr_deriv ?_
    have hdiff_k : ∀ k : Fin r, DifferentiableAt ℝ (fun y ↦ φ y k) (γ s) :=
      fun k ↦ (contDiff_iteratedLieDeriv_mulVec hf C (row_emb k).1.val
        (row_emb k).2).contDiffAt.differentiableAt (by simp)
    ext k
    rw [fderiv_pi hdiff_k, ContinuousLinearMap.pi_apply]
    change lieDeriv f (fun y ↦ φ y k) (γ s) = F (φ (γ s)) k
    have hsymm_γ : e.symm (φ (γ s), π (γ s)) = γ s := e.left_inv hγ_V.1
    conv_lhs => rw [← hsymm_γ]
    exact hF_eq (φ (γ s)) (hBz₁_sub_Bz hγ_V.2.1) (π (γ s)) hγ_V.2.2 k
  have hζ_eq : Set.EqOn ζ₀ ζ₁ (Set.Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ Bz₁)
      (fun _ _ ↦ hF_lip) hζ₀_cont
      (hζ_deriv γ₀ fun s hs ↦ ⟨(htraj s hs).1, (htraj s hs).2.2.1⟩)
      (fun s hs ↦ ((htraj s ⟨hs.1, hs.2.le⟩).1).2.1)
      hζ₁_cont
      (hζ_deriv γ₁ fun s hs ↦ ⟨(htraj s hs).2.1, (htraj s hs).2.2.2⟩)
      (fun s hs ↦ ((htraj s ⟨hs.1, hs.2.le⟩).2.1).2.1)
      (by
        have h := congrArg Prod.fst hΨ_x₁
        simp only [ζ₀, ζ₁, hγ₀0, hγ₁0]; simpa [Ψ, z₀] using h.symm)
  have hγ₀_V := (htraj t_dist ht_dist).1
  have hγ₁_V := (htraj t_dist ht_dist).2.1
  have hC₀ : C *ᵥ γ₀ t_dist = C *ᵥ e.symm (ζ₀ t_dist, w₀) := by
    conv_lhs => rw [← e.left_inv hγ₀_V.1]
    exact hC_eq (ζ₀ t_dist) (hBz₁_sub_Bz hγ₀_V.2.1) (π (γ₀ t_dist)) hγ₀_V.2.2
  have hC₁ : C *ᵥ γ₁ t_dist = C *ᵥ e.symm (ζ₁ t_dist, w₀) := by
    conv_lhs => rw [← e.left_inv hγ₁_V.1]
    exact hC_eq (ζ₁ t_dist) (hBz₁_sub_Bz hγ₁_V.2.1) (π (γ₁ t_dist)) hγ₁_V.2.2
  exact hne_out (by rw [hC₀, hC₁, hζ_eq ht_dist])

/-- Integer pigeonhole step: if `rk : ℕ → ℕ` is nondecreasing on `1 ≤ m ≤ n` with `1 ≤ rk 1`,
`rk 1 ≤ rk n`, and `rk n < n`, then there exists `m` with `1 ≤ m`, `m + 1 ≤ n`, and
`rk m = rk (m + 1)`. -/
private lemma exists_const_step_of_mono_lt {n : ℕ} {rk : ℕ → ℕ}
    (h1 : 1 ≤ rk 1) (h1n : rk 1 ≤ rk n) (hn_lt : rk n < n)
    (hmono : ∀ m, 1 ≤ m → m + 1 ≤ n → rk m ≤ rk (m + 1)) :
    ∃ m, 1 ≤ m ∧ m + 1 ≤ n ∧ rk m = rk (m + 1) := by
  have hn2 : 2 ≤ n := by omega
  by_contra! hstrict
  have hge : ∀ k, 1 ≤ k → k ≤ n → k ≤ rk k := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk1 with h0 | hk_pos
      · have hk0 : k = 0 := by omega
        subst hk0; exact h1
      · have hk_ge : 1 ≤ k := by omega
        have hk_le : k ≤ rk k := ih hk_ge (by omega)
        have hlt_step : rk k < rk (k + 1) :=
          lt_of_le_of_ne (hmono k hk_ge hkn) (hstrict k hk_ge hkn)
        omega
  have hcontr := hge n (by omega) le_rfl
  omega

/-- **Hermann--Krener Generic Observability Rank Equivalence.** For a smooth complete autonomous
system `ẋ = f(x)`, `y = C *ᵥ x` on an open set `M ⊆ (Fin n → ℝ)`, local weak observability holds
on an open dense subset of `M` if and only if the full-rank locus
`{x ∈ M | (nonlinearObsMatrix f C x).rank = n}` is open and dense in `M`. -/
theorem isLocallyWeaklyObservable_open_dense_iff_rank {n l : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {C : Matrix (Fin l) (Fin n) ℝ} {M : Set (Fin n → ℝ)}
    (hM : IsOpen M) (hf : ContDiff ℝ ⊤ f) (hcomp : IsCompleteAutonomousOn f M) :
    (∃ D, IsOpenDenseIn D M ∧ ∀ x ∈ D, IsLocallyWeaklyObservableAt f C M x) ↔
      IsOpenDenseIn {x ∈ M | (nonlinearObsMatrix f C x).rank = n} M := by
  let R : Set (Fin n → ℝ) := {x ∈ M | (nonlinearObsMatrix f C x).rank = n}
  have hR_open : IsOpen R := isOpen_rank_nonlinearObsMatrix_eq hM hf
  constructor
  · rintro ⟨D, ⟨_, _, hM_clD⟩, hD_obs⟩
    refine ⟨hR_open, fun x hx ↦ hx.1, ?_⟩
    by_contra hnot_dense
    obtain ⟨w₀, hw₀M, hw₀_not_cl⟩ := Set.not_subset.1 hnot_dense
    have hW₀_open : IsOpen (M \ closure R) := hM.sdiff isClosed_closure
    have hw₀_not_R : w₀ ∉ R := fun hwR ↦ hw₀_not_cl (subset_closure hwR)
    have hr_lt_w₀ : (nonlinearObsMatrix f C w₀).rank < n :=
      lt_of_le_of_ne (by simpa using (nonlinearObsMatrix f C w₀).rank_le_card_width)
        fun heq ↦ hw₀_not_R ⟨hw₀M, heq⟩
    have hn1 : 1 ≤ n := by omega
    obtain ⟨U, rk, hUW₀, hUopen, ⟨u₀, hu₀U⟩, hUrk⟩ :=
      exists_nonempty_isOpen_const_obs_ranks hf C hW₀_open ⟨w₀, hw₀M, hw₀_not_cl⟩ n
    have hUM : U ⊆ M := fun x hx ↦ (hUW₀ hx).1
    obtain ⟨x₀, hx₀U, hx₀D⟩ := mem_closure_iff.1 (hM_clD (hUM hu₀U)) U hUopen hu₀U
    have hx₀_obs : IsLocallyWeaklyObservableAt f C M x₀ := hD_obs x₀ hx₀D
    have hrk_n_lt : rk n < n := by
      have hlt : (nonlinearObsMatrix f C x₀).rank < n :=
        lt_of_le_of_ne (by simpa using (nonlinearObsMatrix f C x₀).rank_le_card_width)
          fun heq ↦ (hUW₀ hx₀U).2 (subset_closure ⟨hUM hx₀U, heq⟩)
      rwa [nonlinearObsMatrix_def, hUrk n hn1 le_rfl x₀ hx₀U] at hlt
    by_cases hrk1 : rk 1 = 0
    · have hr1_x₀ : (nonlinearObsMatrixUpTo f C 1 x₀).rank = 0 := by
        rw [hUrk 1 le_rfl hn1 x₀ hx₀U, hrk1]
      have hC0 : C = 0 := eq_zero_of_rank_nonlinearObsMatrixUpTo_one_eq_zero f C x₀ hr1_x₀
      obtain ⟨U_obs, _, hU_obs_open, hx₀_Uobs, hdist⟩ :=
        (isLocallyWeaklyObservableAt_iff (hf.of_le le_top)).1 hx₀_obs
      obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.1 hU_obs_open x₀ hx₀_Uobs
      obtain ⟨x₁, hx₁_ball, hx₁_ne⟩ := exists_ne_mem_ball_fin hn1 x₀ hδ
      obtain ⟨T, γ₀, γ₁, _, _, _, _, t, _, hne_out⟩ :=
        hdist U_obs Set.Subset.rfl hU_obs_open hx₀_Uobs x₁ (hball_sub hx₁_ball) hx₁_ne
      simp [hC0] at hne_out
    · have hrk1_pos : 1 ≤ rk 1 := by omega
      have hrk1n : rk 1 ≤ rk n := by
        rw [← hUrk 1 le_rfl hn1 x₀ hx₀U, ← hUrk n hn1 le_rfl x₀ hx₀U]
        exact rank_nonlinearObsMatrixUpTo_mono f C x₀ hn1
      have hrk_mono : ∀ m, 1 ≤ m → m + 1 ≤ n → rk m ≤ rk (m + 1) := fun m hm1 hmn ↦ by
        rw [← hUrk m hm1 (by omega) x₀ hx₀U, ← hUrk (m + 1) (by omega) hmn x₀ hx₀U]
        exact rank_nonlinearObsMatrixUpTo_mono f C x₀ (Nat.le_succ m)
      obtain ⟨m, hm1, hmn, hrk_eq⟩ :=
        exists_const_step_of_mono_lt hrk1_pos hrk1n hrk_n_lt hrk_mono
      have hrk_m_lt : rk m < n := by
        have hle_n : rk m ≤ rk n := by
          rw [← hUrk m hm1 (by omega) x₀ hx₀U, ← hUrk n hn1 le_rfl x₀ hx₀U]
          exact rank_nonlinearObsMatrixUpTo_mono f C x₀ (by omega)
        omega
      exact not_isLocallyWeaklyObservableAt_of_const_rank_step hf hUM hUopen hx₀U hm1 hrk_m_lt
        (fun x hx ↦ hUrk m hm1 (by omega) x hx)
        (fun x hx ↦ (hUrk (m + 1) (by omega) hmn x hx).trans hrk_eq.symm) hx₀_obs
  · intro hR_dense
    exact ⟨R, hR_dense, fun x hx ↦ isLocallyWeaklyObservableAt_of_rank_eq hM hf hcomp hx.1 hx.2⟩

/-! ### 4. Linear Specialization and Concrete `Fin 2` Rotational Witnesses -/

/-- Smoothness of any linear drift `f x = A *ᵥ x`. -/
theorem contDiff_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ A *ᵥ x) :=
  (LinearMap.toContinuousLinearMap A.mulVecLin).contDiff

/-- Global completeness of any linear autonomous system `ẋ = A *ᵥ x` on `Set.univ`. -/
theorem isCompleteAutonomousOn_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsCompleteAutonomousOn (fun x ↦ A *ᵥ x) Set.univ := by
  intro x₀ _
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap A.mulVecLin
  refine ⟨fun t ↦ NormedSpace.exp (t • L) x₀, by simp, fun _ ↦ trivial, fun t ↦ ?_⟩
  simpa [L] using (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t x₀)

/-- Iterated Lie derivative of `(C *ᵥ ·) i` along a linear drift `x ↦ A *ᵥ x` equals
`((C * A ^ r) *ᵥ x) i`. -/
theorem iteratedLieDeriv_mulVec_linear {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin l) (Fin n) ℝ) (r : ℕ) (i : Fin l) (x : Fin n → ℝ) :
    iteratedLieDeriv (fun y ↦ A *ᵥ y) r (fun z ↦ (C *ᵥ z) i) x =
      ((C * A ^ r) *ᵥ x) i := by
  induction r generalizing x with
  | zero => simp [Matrix.mul_one]
  | succ r ih =>
    have hfun : iteratedLieDeriv (fun y ↦ A *ᵥ y) r (fun z ↦ (C *ᵥ z) i) =
        fun y ↦ ((C * A ^ r) *ᵥ y) i := funext ih
    rw [iteratedLieDeriv_succ, hfun]
    let L : (Fin n → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) i).comp
        (LinearMap.toContinuousLinearMap (C * A ^ r).mulVecLin)
    have hL : (fun y : Fin n → ℝ ↦ ((C * A ^ r) *ᵥ y) i) = L := rfl
    rw [hL, lieDeriv_clm]
    change ((C * A ^ r) *ᵥ (A *ᵥ x)) i = ((C * A ^ (r + 1)) *ᵥ x) i
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]

/-- For a linear system `f x = A *ᵥ x`, the Hermann--Krener nonlinear observability matrix
`nonlinearObsMatrix (fun y ↦ A *ᵥ y) C x` is constant in `x` and coincides identically with the
Kalman observability matrix `Matrix.observabilityMatrix A C` (up to `Fintype.card (Fin n) = n`). -/
theorem nonlinearObsMatrix_mulVec {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) :
    nonlinearObsMatrix (fun y ↦ A *ᵥ y) C x =
      (Matrix.observabilityMatrix A C).submatrix
        (fun p : Fin n × Fin l ↦ (Fin.cast (Fintype.card_fin n).symm p.1, p.2)) id := by
  ext p j
  have hfun : (fun y ↦ iteratedLieDeriv (fun z ↦ A *ᵥ z) p.1.val (fun z ↦ (C *ᵥ z) p.2) y) =
      fun y ↦ ((C * A ^ p.1.val) *ᵥ y) p.2 :=
    funext (iteratedLieDeriv_mulVec_linear A C p.1.val p.2)
  rw [nonlinearObsMatrix_apply, hfun]
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) p.2).comp
      (LinearMap.toContinuousLinearMap (C * A ^ p.1.val).mulVecLin)
  have hfderiv : fderiv ℝ (fun y : Fin n → ℝ ↦ ((C * A ^ p.1.val) *ᵥ y) p.2) x = L :=
    L.hasFDerivAt.fderiv
  rw [hfderiv]
  change ((C * A ^ p.1.val) *ᵥ Pi.single j 1) p.2 = _
  simp [Matrix.observabilityMatrix_apply]

/-- Rank equivalence between `nonlinearObsMatrix (fun y ↦ A *ᵥ y) C x` and Kalman observability
`Matrix.IsObservable A C` at every state `x : Fin n → ℝ`. -/
theorem rank_nonlinearObsMatrix_mulVec_eq_iff_isObservable {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) :
    (nonlinearObsMatrix (fun y ↦ A *ᵥ y) C x).rank = n ↔ Matrix.IsObservable A C := by
  let rowEquiv : Fin n × Fin l ≃ Fin (Fintype.card (Fin n)) × Fin l :=
    Equiv.prodCongr (finCongr (Fintype.card_fin n).symm) (Equiv.refl (Fin l))
  have hsub : nonlinearObsMatrix (fun y ↦ A *ᵥ y) C x =
      (Matrix.observabilityMatrix A C).submatrix rowEquiv (Equiv.refl (Fin n)) :=
    nonlinearObsMatrix_mulVec A C x
  have hrank : (nonlinearObsMatrix (fun y ↦ A *ᵥ y) C x).rank =
      (Matrix.observabilityMatrix A C).rank := by
    rw [hsub]
    exact Matrix.rank_submatrix _ rowEquiv (Equiv.refl (Fin n))
  have hcard : A.observabilityRank C = n ↔ A.observabilityRank C = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
  rw [hrank, ← Matrix.observabilityRank_eq_rank, hcard,
    Matrix.observabilityRank_eq_card_iff_isObservable]

/-- **Linear specialization of Hermann--Krener observability.** On `Set.univ`, local weak
observability of `ẋ = A *ᵥ x`, `y = C *ᵥ x` on an open dense subset is equivalent to Kalman
observability `Matrix.IsObservable A C`. -/
theorem isLocallyWeaklyObservable_mulVec_iff_isObservable {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin l) (Fin n) ℝ) :
    (∃ D, IsOpenDenseIn D Set.univ ∧
        ∀ x ∈ D, IsLocallyWeaklyObservableAt (fun y ↦ A *ᵥ y) C Set.univ x) ↔
      Matrix.IsObservable A C := by
  rw [isLocallyWeaklyObservable_open_dense_iff_rank isOpen_univ (contDiff_mulVec A)
    (isCompleteAutonomousOn_mulVec A)]
  constructor
  · intro hdense
    have hcl : (0 : Fin n → ℝ) ∈
        closure {x ∈ (Set.univ : Set (Fin n → ℝ)) |
          (nonlinearObsMatrix (fun y ↦ A *ᵥ y) C x).rank = n} :=
      hdense.2.2 trivial
    obtain ⟨x₀, _, hx₀⟩ := mem_closure_iff.1 hcl Set.univ isOpen_univ trivial
    exact (rank_nonlinearObsMatrix_mulVec_eq_iff_isObservable A C x₀).1 hx₀.2
  · intro hobs
    have heq : {x ∈ (Set.univ : Set (Fin n → ℝ)) |
        (nonlinearObsMatrix (fun y ↦ A *ᵥ y) C x).rank = n} = Set.univ := by
      ext x
      simp [(rank_nonlinearObsMatrix_mulVec_eq_iff_isObservable A C x).2 hobs]
    rw [heq]
    exact ⟨isOpen_univ, Set.Subset.rfl, subset_closure⟩

/-- Drift vector field of the planar **cubic rotational oscillator** on `Fin 2 → ℝ`:
$f(x_0, x_1) = (-(x_0^2 + x_1^2) x_1,\; (x_0^2 + x_1^2) x_0)$. -/
@[expose] def cubicRotationalOscillator (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(x 0 ^ 2 + x 1 ^ 2) * x 1, (x 0 ^ 2 + x 1 ^ 2) * x 0]

/-- First-coordinate linear readout matrix `C = [1, 0]` on `Fin 2 → ℝ`. -/
@[expose] def cubicRotationalReadout : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Smoothness (`ContDiff ℝ ⊤`) of `PaperLib.Dynamics.cubicRotationalOscillator`. -/
theorem contDiff_cubicRotationalOscillator : ContDiff ℝ ⊤ cubicRotationalOscillator := by
  rw [contDiff_pi]
  intro i
  have h0 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 0) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 1) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  have hr2 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) := (h0.pow 2).add (h1.pow 2)
  fin_cases i
  · simpa [cubicRotationalOscillator] using hr2.neg.mul h1
  · simpa [cubicRotationalOscillator] using hr2.mul h0

/-- Global completeness of `PaperLib.Dynamics.cubicRotationalOscillator` on `Set.univ`, proved via
explicit constant-radius trigonometric trajectories
$\gamma(t) = (x_0 \cos(\omega t) - x_1 \sin(\omega t),\; x_0 \sin(\omega t) + x_1 \cos(\omega t))$
with angular speed $\omega = x_0^2 + x_1^2$. -/
theorem isCompleteAutonomousOn_cubicRotationalOscillator :
    IsCompleteAutonomousOn cubicRotationalOscillator Set.univ := by
  intro x₀ _
  let ω : ℝ := x₀ 0 ^ 2 + x₀ 1 ^ 2
  let γ : ℝ → Fin 2 → ℝ := fun t ↦
    ![x₀ 0 * Real.cos (ω * t) - x₀ 1 * Real.sin (ω * t),
      x₀ 0 * Real.sin (ω * t) + x₀ 1 * Real.cos (ω * t)]
  refine ⟨γ, ?_, fun _ ↦ trivial, fun t ↦ ?_⟩
  · ext i
    fin_cases i <;> simp [γ]
  · rw [hasDerivAt_pi]
    have hωt : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul ω
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t hωt
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t hωt
    have hrad : (γ t 0) ^ 2 + (γ t 1) ^ 2 = ω := by
      have hsc : Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (ω * t)
      calc
        (γ t 0) ^ 2 + (γ t 1) ^ 2 =
            (x₀ 0 * Real.cos (ω * t) - x₀ 1 * Real.sin (ω * t)) ^ 2 +
            (x₀ 0 * Real.sin (ω * t) + x₀ 1 * Real.cos (ω * t)) ^ 2 := rfl
        _ = (x₀ 0 ^ 2 + x₀ 1 ^ 2) * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) := by ring
        _ = ω := by rw [hsc, mul_one]
    intro i
    fin_cases i
    · refine ((hcos.const_mul (x₀ 0)).sub (hsin.const_mul (x₀ 1))).congr_deriv ?_
      simp only [cubicRotationalOscillator, hrad]
      change x₀ 0 * (-Real.sin (ω * t) * ω) - x₀ 1 * (Real.cos (ω * t) * ω) =
        -ω * (x₀ 0 * Real.sin (ω * t) + x₀ 1 * Real.cos (ω * t))
      ring
    · refine ((hsin.const_mul (x₀ 0)).add (hcos.const_mul (x₀ 1))).congr_deriv ?_
      simp only [cubicRotationalOscillator, hrad]
      change x₀ 0 * (Real.cos (ω * t) * ω) + x₀ 1 * (-Real.sin (ω * t) * ω) =
        ω * (x₀ 0 * Real.cos (ω * t) - x₀ 1 * Real.sin (ω * t))
      ring

/-- Explicit determinant `-(x₀² + 3 x₁²)` of the Hermann--Krener nonlinear observability matrix of
`cubicRotationalOscillator` with `cubicRotationalReadout`. -/
private lemma det_nonlinearObsMatrix_cubicRotationalOscillator (x : Fin 2 → ℝ) :
    ((nonlinearObsMatrix cubicRotationalOscillator cubicRotationalReadout x).submatrix
      (fun r : Fin 2 ↦ (r, (0 : Fin 1))) id).det = -(x 0 ^ 2 + 3 * x 1 ^ 2) := by
  have hread : (fun z : Fin 2 → ℝ ↦ (cubicRotationalReadout *ᵥ z) 0) = fun z ↦ z 0 := by
    ext z
    simp [cubicRotationalReadout, Matrix.mulVec, dotProduct]
  have hL1 : iteratedLieDeriv cubicRotationalOscillator 1
      (fun z ↦ (cubicRotationalReadout *ᵥ z) 0) =
      fun y : Fin 2 → ℝ ↦ -(y 0 ^ 2 + y 1 ^ 2) * y 1 := by
    ext y
    rw [iteratedLieDeriv_one, hread, lieDeriv_apply]
    rfl
  let M2 : Matrix (Fin 2) (Fin 2) ℝ :=
    (nonlinearObsMatrix cubicRotationalOscillator cubicRotationalReadout x).submatrix
      (fun r : Fin 2 ↦ (r, (0 : Fin 1))) id
  have h00 : M2 0 0 = 1 := by
    have h := nonlinearObsMatrixUpTo_zero_row_apply (by decide : 0 < 2)
      cubicRotationalOscillator cubicRotationalReadout x 0 0
    simpa [M2, nonlinearObsMatrix_def, cubicRotationalReadout] using h
  have h01 : M2 0 1 = 0 := by
    have h := nonlinearObsMatrixUpTo_zero_row_apply (by decide : 0 < 2)
      cubicRotationalOscillator cubicRotationalReadout x 0 1
    simpa [M2, nonlinearObsMatrix_def, cubicRotationalReadout] using h
  have h11 : M2 1 1 = -(x 0 ^ 2 + 3 * x 1 ^ 2) := by
    let g : (Fin 2 → ℝ) → ℝ := fun y ↦ -(y 0 ^ 2 + y 1 ^ 2) * y 1
    change fderiv ℝ (iteratedLieDeriv cubicRotationalOscillator 1
      (fun z ↦ (cubicRotationalReadout *ᵥ z) 0)) x (Pi.single 1 (1 : ℝ)) = _
    rw [hL1]
    change fderiv ℝ g x (Pi.single 1 (1 : ℝ)) = -(x 0 ^ 2 + 3 * x 1 ^ 2)
    let e1 : Fin 2 → ℝ := Pi.single 1 (1 : ℝ)
    have hcurve : HasDerivAt (fun s : ℝ ↦ x + s • e1) e1 0 := by
      simpa [zero_add, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add x
    have hg_diff : DifferentiableAt ℝ g x := by
      have h0 : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ ↦ y 0) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
      have h1 : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ ↦ y 1) := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
      exact (((h0.pow 2).add (h1.pow 2)).neg.mul h1).contDiffAt.differentiableAt (by simp)
    have hgf : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • e1) := by
      simpa using hg_diff.hasFDerivAt
    have hd_fderiv : HasDerivAt (fun s : ℝ ↦ g (x + s • e1)) (fderiv ℝ g x e1) 0 := by
      change HasDerivAt (g ∘ fun s : ℝ ↦ x + s • e1) (fderiv ℝ g x e1) 0
      exact hgf.comp_hasDerivAt 0 hcurve
    have hfun_eq : (fun s : ℝ ↦ g (x + s • e1)) =
        fun s : ℝ ↦ -(x 0 ^ 2 + (x 1 + s) ^ 2) * (x 1 + s) := by
      ext s
      simp [g, e1]
    have hd_explicit : HasDerivAt (fun s : ℝ ↦ -(x 0 ^ 2 + (x 1 + s) ^ 2) * (x 1 + s))
        (-(x 0 ^ 2 + 3 * x 1 ^ 2)) 0 := by
      have hs : HasDerivAt (fun s : ℝ ↦ x 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x 1)
      have hsq : HasDerivAt (fun s : ℝ ↦ (x 1 + s) ^ 2) (2 * (x 1 + 0) ^ 1 * 1) 0 := hs.pow 2
      have hsum : HasDerivAt (fun s : ℝ ↦ -(x 0 ^ 2 + (x 1 + s) ^ 2))
          (-(2 * (x 1 + 0) ^ 1 * 1)) 0 := (hsq.const_add (x 0 ^ 2)).neg
      refine (hsum.mul hs).congr_deriv ?_
      ring
    rw [hfun_eq] at hd_fderiv
    exact hd_fderiv.unique hd_explicit
  change M2.det = -(x 0 ^ 2 + 3 * x 1 ^ 2)
  rw [Matrix.det_fin_two, h00, h01, h11]
  ring

/-- Characterization of full observability rank `(nonlinearObsMatrix ... x).rank = 2` for the
planar cubic rotational oscillator: rank equals `2` if and only if `x ≠ 0`. -/
theorem rank_nonlinearObsMatrix_cubicRotationalOscillator_eq_two_iff (x : Fin 2 → ℝ) :
    (nonlinearObsMatrix cubicRotationalOscillator cubicRotationalReadout x).rank = 2 ↔ x ≠ 0 := by
  let rowEq : Fin 2 ≃ Fin 2 × Fin 1 :=
    { toFun := fun r ↦ (r, 0)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim _ _) }
  have hrank_eq :
      (nonlinearObsMatrix cubicRotationalOscillator cubicRotationalReadout x).rank =
        ((nonlinearObsMatrix cubicRotationalOscillator cubicRotationalReadout x).submatrix
          rowEq id).rank :=
    (Matrix.rank_submatrix _ rowEq (Equiv.refl (Fin 2))).symm
  let M2 := (nonlinearObsMatrix cubicRotationalOscillator cubicRotationalReadout x).submatrix
    rowEq id
  have hdet : M2.det = -(x 0 ^ 2 + 3 * x 1 ^ 2) :=
    det_nonlinearObsMatrix_cubicRotationalOscillator x
  have hM2_rank : M2.rank = 2 ↔ M2.det ≠ 0 := by
    have h1 : M2.rank = 2 ↔ M2.rank = Fintype.card (Fin 2) := by simp
    rw [h1, Matrix.rank_eq_card_iff_mulVec_injective, Matrix.mulVec_injective_iff_isUnit,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [hrank_eq, hM2_rank, hdet]
  constructor
  · intro hne hx0
    apply hne
    simp [hx0]
  · intro hx_ne hzero
    apply hx_ne
    have _hsum : x 0 ^ 2 + 3 * x 1 ^ 2 = 0 := neg_eq_zero.1 hzero
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i
    fin_cases i <;> simp [hx0, hx1]

/-- The full-rank observability locus of `PaperLib.Dynamics.cubicRotationalOscillator` with
`PaperLib.Dynamics.cubicRotationalReadout` equals `Set.univ \ {0}` and is open and dense in
`Set.univ`. -/
theorem isOpenDenseIn_rank_cubicRotationalOscillator :
    IsOpenDenseIn
      {x ∈ (Set.univ : Set (Fin 2 → ℝ)) |
        (nonlinearObsMatrix cubicRotationalOscillator cubicRotationalReadout x).rank = 2}
      Set.univ := by
  have heq : {x ∈ (Set.univ : Set (Fin 2 → ℝ)) |
      (nonlinearObsMatrix cubicRotationalOscillator cubicRotationalReadout x).rank = 2} =
      ({0}ᶜ : Set (Fin 2 → ℝ)) := by
    ext x
    simp [rank_nonlinearObsMatrix_cubicRotationalOscillator_eq_two_iff]
  refine ⟨isOpen_rank_nonlinearObsMatrix_eq isOpen_univ contDiff_cubicRotationalOscillator,
    fun _ _ ↦ trivial, ?_⟩
  rw [heq, (dense_compl_singleton (0 : Fin 2 → ℝ)).closure_eq]

/-- At every nonzero state `x₀ ≠ 0`, the planar cubic rotational oscillator is locally weakly
observable on `Set.univ` (even though its linearization at `0` vanishes identically). -/
theorem isLocallyWeaklyObservableAt_cubicRotationalOscillator {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ≠ 0) :
    IsLocallyWeaklyObservableAt cubicRotationalOscillator cubicRotationalReadout Set.univ x₀ :=
  isLocallyWeaklyObservableAt_of_rank_eq isOpen_univ contDiff_cubicRotationalOscillator
    isCompleteAutonomousOn_cubicRotationalOscillator trivial
    ((rank_nonlinearObsMatrix_cubicRotationalOscillator_eq_two_iff x₀).2 hx₀)

/-- Negative sharpness witness: with the zero readout `C = 0`, no state `x₀ ∈ M` on an open set
`M ⊆ (Fin n → ℝ)` (`1 ≤ n`) is locally weakly observable for any $C^1$ drift `f`. -/
theorem not_isLocallyWeaklyObservableAt_zero_readout {n l : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ContDiff ℝ 1 f)
    {M : Set (Fin n → ℝ)} {x₀ : Fin n → ℝ} :
    ¬ IsLocallyWeaklyObservableAt f (0 : Matrix (Fin l) (Fin n) ℝ) M x₀ := by
  rw [isLocallyWeaklyObservableAt_iff hf]
  rintro ⟨U, _, hUopen, hx₀U, hdist⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUopen x₀ hx₀U
  obtain ⟨x₁, hx₁_ball, hx₁_ne⟩ := exists_ne_mem_ball_fin hn x₀ hδ
  obtain ⟨T, γ₀, γ₁, _, _, _, _, t, _, hne⟩ :=
    hdist U Set.Subset.rfl hUopen hx₀U x₁ (hball hx₁_ball) hx₁_ne
  simp at hne

end PaperLib.Dynamics
