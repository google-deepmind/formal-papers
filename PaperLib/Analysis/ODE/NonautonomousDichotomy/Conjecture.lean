/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.NonautonomousDichotomy.Basic

/-!
# Autonomous Topological Conjugacies

This module formalizes autonomous specializations of nonautonomous topological conjugacies on real
normed and Banach spaces:

## Main definitions

* `PaperLib.ODE.IsAutonomousTopologicalConjugacy`,
  `PaperLib.ODE.IsLocalAutonomousTopologicalConjugacy`: autonomous specializations of
  `ODE.IsNonautonomousTopologicalConjugacy` and `ODE.IsLocalNonautonomousTopologicalConjugacy` for
  time-independent maps `(H, G)`.
* `PaperLib.ODE.IsAutonomousTopologicalConjugacy.homeomorph`,
  `PaperLib.ODE.IsLocalAutonomousTopologicalConjugacy.homeomorph`: extracted homeomorphisms
  `E ≃ₜ E` from global and local autonomous topological conjugacies.

## Main results

* `PaperLib.ODE.isAutonomousTopologicalConjugacy_refl`,
  `PaperLib.ODE.IsAutonomousTopologicalConjugacy.symm`,
  `PaperLib.ODE.IsAutonomousTopologicalConjugacy.trans`: equivalence-relation properties of global
  autonomous topological conjugacy.
* `PaperLib.ODE.IsAutonomousTopologicalConjugacy.toLocal`,
  `PaperLib.ODE.isLocalAutonomousTopologicalConjugacy_refl`: restriction of global autonomous
  conjugacies to local conjugacies on any subset `S ⊆ E` and local reflexivity.
* `PaperLib.ODE.IsAutonomousTopologicalConjugacy.eq_zero_at_zero`: fixed-point preservation
  (`H 0 = 0`, `G 0 = 0`) on Banach spaces under a uniform exponential dichotomy.

## References

* K. J. Palmer, *A generalization of Hartman's linearization theorem*, J. Math. Anal. Appl. **41**
  (1973), no. 3, 753–758, doi:10.1016/0022-247x(73)90245-x.
* L. Barreira and C. Valls, *A Grobman–Hartman theorem for nonuniformly hyperbolic dynamics*,
  J. Differential Equations **228** (2006), no. 1, 285–310, doi:10.1016/j.jde.2006.04.001.
* L. Barreira and C. Valls, *Stability of Nonautonomous Differential Equations*, Springer, 2007,
  doi:10.1007/978-3-540-74775-8.
* Weijie Lu, Manuel Pinto, Y-H Xia, *Higher regularity of homeomorphisms in the Hartman-Grobman
  theorem and a conjecture on its sharpness*, arXiv:2201.12945 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.ODE

open _root_.ODE

section AutonomousConjugacy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An autonomous pair `(H, G)` of maps `E → E` is a **global autonomous topological conjugacy**
from `x' = F(x)` to `y' = L(y)` if `(fun _ ↦ H, fun _ ↦ G)` is a global nonautonomous
topological conjugacy from `fun _ ↦ F` to `fun _ ↦ L`. -/
@[expose] def IsAutonomousTopologicalConjugacy (F L H G : E → E) : Prop :=
  IsNonautonomousTopologicalConjugacy (fun _ ↦ F) (fun _ ↦ L) (fun _ ↦ H) (fun _ ↦ G)

/-- Characterization of `PaperLib.ODE.IsAutonomousTopologicalConjugacy`. -/
theorem isAutonomousTopologicalConjugacy_iff {F L H G : E → E} :
    IsAutonomousTopologicalConjugacy F L H G ↔
      IsNonautonomousTopologicalConjugacy (fun _ ↦ F) (fun _ ↦ L) (fun _ ↦ H) (fun _ ↦ G) :=
  Iff.rfl

/-- An autonomous pair `(H, G)` is a **local autonomous topological conjugacy on `S ⊆ E`** from
`x' = F(x)` to `y' = L(y)` if `(fun _ ↦ H, fun _ ↦ G)` is a local nonautonomous topological
conjugacy on `S`. -/
@[expose] def IsLocalAutonomousTopologicalConjugacy (S : Set E) (F L H G : E → E) : Prop :=
  IsLocalNonautonomousTopologicalConjugacy S (fun _ ↦ F) (fun _ ↦ L) (fun _ ↦ H) (fun _ ↦ G)

/-- Characterization of `PaperLib.ODE.IsLocalAutonomousTopologicalConjugacy`. -/
theorem isLocalAutonomousTopologicalConjugacy_iff {S : Set E} {F L H G : E → E} :
    IsLocalAutonomousTopologicalConjugacy S F L H G ↔
      IsLocalNonautonomousTopologicalConjugacy S (fun _ ↦ F) (fun _ ↦ L)
        (fun _ ↦ H) (fun _ ↦ G) := Iff.rfl

/-- Homeomorphism `E ≃ₜ E` extracted from a global autonomous topological conjugacy. -/
@[expose] def IsAutonomousTopologicalConjugacy.homeomorph {F L H G : E → E}
    (h : IsAutonomousTopologicalConjugacy F L H G) : E ≃ₜ E :=
  h.homeomorphAt 0

/-- Forward evaluation of `PaperLib.ODE.IsAutonomousTopologicalConjugacy.homeomorph`. -/
@[simp]
theorem IsAutonomousTopologicalConjugacy.homeomorph_apply {F L H G : E → E}
    (h : IsAutonomousTopologicalConjugacy F L H G) (x : E) :
    h.homeomorph x = H x := rfl

/-- Inverse evaluation of `PaperLib.ODE.IsAutonomousTopologicalConjugacy.homeomorph`. -/
@[simp]
theorem IsAutonomousTopologicalConjugacy.homeomorph_symm_apply {F L H G : E → E}
    (h : IsAutonomousTopologicalConjugacy F L H G) (y : E) :
    h.homeomorph.symm y = G y := rfl

/-- Homeomorphism `E ≃ₜ E` extracted from a local autonomous topological conjugacy. -/
@[expose] def IsLocalAutonomousTopologicalConjugacy.homeomorph {S : Set E} {F L H G : E → E}
    (h : IsLocalAutonomousTopologicalConjugacy S F L H G) : E ≃ₜ E :=
  h.homeomorphAt 0

/-- Forward evaluation of `PaperLib.ODE.IsLocalAutonomousTopologicalConjugacy.homeomorph`. -/
@[simp]
theorem IsLocalAutonomousTopologicalConjugacy.homeomorph_apply {S : Set E} {F L H G : E → E}
    (h : IsLocalAutonomousTopologicalConjugacy S F L H G) (x : E) :
    h.homeomorph x = H x := rfl

/-- Inverse evaluation of `PaperLib.ODE.IsLocalAutonomousTopologicalConjugacy.homeomorph`. -/
@[simp]
theorem IsLocalAutonomousTopologicalConjugacy.homeomorph_symm_apply {S : Set E} {F L H G : E → E}
    (h : IsLocalAutonomousTopologicalConjugacy S F L H G) (y : E) :
    h.homeomorph.symm y = G y := rfl

/-- Reflexivity of global autonomous topological conjugacy via the identity map. -/
@[simp]
theorem isAutonomousTopologicalConjugacy_refl (F : E → E) :
    IsAutonomousTopologicalConjugacy F F id id :=
  isNonautonomousTopologicalConjugacy_refl (fun _ ↦ F)

/-- Symmetry of global autonomous topological conjugacy by swapping `(H, G)`. -/
theorem IsAutonomousTopologicalConjugacy.symm {F L H G : E → E}
    (h : IsAutonomousTopologicalConjugacy F L H G) :
    IsAutonomousTopologicalConjugacy L F G H :=
  IsNonautonomousTopologicalConjugacy.symm h

/-- Transitivity of global autonomous topological conjugacy by composition. -/
theorem IsAutonomousTopologicalConjugacy.trans {F L K H₁ G₁ H₂ G₂ : E → E}
    (h₁ : IsAutonomousTopologicalConjugacy F L H₁ G₁)
    (h₂ : IsAutonomousTopologicalConjugacy L K H₂ G₂) :
    IsAutonomousTopologicalConjugacy F K (H₂ ∘ H₁) (G₁ ∘ G₂) :=
  IsNonautonomousTopologicalConjugacy.trans
    (H₁ := fun _ ↦ H₁) (G₁ := fun _ ↦ G₁)
    (H₂ := fun _ ↦ H₂) (G₂ := fun _ ↦ G₂) h₁ h₂

/-- Every global autonomous topological conjugacy restricts to a local autonomous topological
conjugacy on any subset `S ⊆ E`. -/
theorem IsAutonomousTopologicalConjugacy.toLocal {F L H G : E → E}
    (h : IsAutonomousTopologicalConjugacy F L H G) (S : Set E) :
    IsLocalAutonomousTopologicalConjugacy S F L H G :=
  IsNonautonomousTopologicalConjugacy.toLocal h S

/-- Reflexivity of local autonomous topological conjugacy on any subset `S ⊆ E`. -/
@[simp]
theorem isLocalAutonomousTopologicalConjugacy_refl (S : Set E) (F : E → E) :
    IsLocalAutonomousTopologicalConjugacy S F F id id :=
  (isAutonomousTopologicalConjugacy_refl F).toLocal S

/-- Under a uniform exponential dichotomy for the autonomous linear part `A` and `f(0) = 0` on a
real Banach space `E`, every global autonomous topological conjugacy `(H, G)` from `x' = A x + f(x)`
to `y' = A y` fixes the origin: `H 0 = 0` and `G 0 = 0`. -/
theorem IsAutonomousTopologicalConjugacy.eq_zero_at_zero [CompleteSpace E]
    {A P : E →L[ℝ] E} {K α : ℝ} {f H G : E → E}
    (hD : HasUniformExpDichotomy (fun _ : ℝ ↦ A) (fun _ : ℝ ↦ P) K α)
    (hf0 : f 0 = 0)
    (hConj : IsAutonomousTopologicalConjugacy (fun x ↦ A x + f x) (fun y ↦ A y) H G) :
    H 0 = 0 ∧ G 0 = 0 := by
  have hConj' := isNonautonomousTopologicalConjugacy_iff.mp
    (isAutonomousTopologicalConjugacy_iff.mp hConj)
  have hsol0 : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : E)) (A 0 + f 0) t := fun t ↦ by
    simpa only [map_zero, hf0, add_zero] using hasDerivAt_const t (0 : E)
  have hHsol : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ H 0) (A (H 0)) t :=
    hConj.map_global_sol_forward hsol0
  have hHbdd : ∃ M : ℝ, ∀ s : ℝ, ‖H 0‖ ≤ M := ⟨‖H 0‖, fun _ ↦ le_rfl⟩
  have hH0 : H 0 = 0 :=
    eq_zero_of_hasNonuniformExpDichotomy_of_bdd continuous_const hD.toNonuniform hHsol hHbdd 0
  refine ⟨hH0, ?_⟩
  have hGH : G (H 0) = 0 := (hConj'.1 0).2.2.1 0
  rwa [hH0] at hGH

end AutonomousConjugacy

end PaperLib.ODE
