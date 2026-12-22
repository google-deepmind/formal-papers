/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachIdeal.Basic
public import PaperLib.Analysis.BanachIdeal.Rosenthal

/-!
# Rosenthal Operator Ideal

This module packages the class of Rosenthal operators between complex Banach spaces into a closed,
injective, and surjective Banach operator ideal `ContinuousLinearMap.rosenthalBanachIdeal`
satisfying $\mathcal{W} \subseteq \mathcal{R}$, together with positive ($\mathrm{id}_{\mathbb{C}}$)
and negative ($\mathrm{id}_{\ell_1}$) membership witnesses.

## Main declarations

* `ContinuousLinearMap.rosenthalIdeal`: the operator ideal $\mathcal{R}$ of Rosenthal operators.
* `ContinuousLinearMap.mem_rosenthalIdeal_iff`: membership characterization via
  `IsRosenthalOperator`.
* `ContinuousLinearMap.isClosed_rosenthalIdeal`,
  `ContinuousLinearMap.isInjective_rosenthalIdeal`,
  `ContinuousLinearMap.isSurjective_rosenthalIdeal`: closedness, injectivity, and surjectivity of
  $\mathcal{R}$.
* `ContinuousLinearMap.weaklyCompactIdeal_le_rosenthalIdeal`: inclusion
  $\mathcal{W} \subseteq \mathcal{R}$.
* `ContinuousLinearMap.rosenthalBanachIdeal`,
  `ContinuousLinearMap.rosenthalBanachIdeal_toOperatorIdeal`: the Banach operator ideal
  $(\mathcal{R}, \|\cdot\|)$.
* `ContinuousLinearMap.rosenthalIdeal_id_complex_mem`,
  `ContinuousLinearMap.rosenthalIdeal_id_lp_one_notMem`: positive and negative witnesses.

## References

* M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado, *On composition ideals and dual
  ideals of bounded holomorphic mappings*, arXiv:2209.02956 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

universe u

namespace ContinuousLinearMap

/-- The operator ideal $\mathcal{R}$ of Rosenthal operators between complex Banach spaces. -/
def rosenthalIdeal : OperatorIdeal.{u} where
  component E F :=
    { carrier := {T : E →L[ℂ] F | T.IsRosenthalOperator}
      zero_mem' := isRosenthalOperator_zero
      add_mem' := fun hS hT ↦ hS.add hT
      smul_mem' := fun c _ hT ↦ hT.smul c }
  smulRight_mem := fun {_ _} _ _ _ _ _ _ f y ↦
    (mem_weaklyCompactIdeal_iff.1 (weaklyCompactIdeal.smulRight_mem f y)).isRosenthalOperator
  comp_mem := fun S _ R hT ↦ (hT.comp_clm R).clm_comp S

/-- Membership in `rosenthalIdeal` is equivalent to `IsRosenthalOperator`. -/
@[simp, grind =]
theorem mem_rosenthalIdeal_iff {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {T : E →L[ℂ] F} :
    T ∈ rosenthalIdeal.component E F ↔ T.IsRosenthalOperator :=
  Iff.rfl

/-- The operator ideal $\mathcal{R}$ of Rosenthal operators is closed in the operator norm. -/
theorem isClosed_rosenthalIdeal : rosenthalIdeal.{u}.IsClosed :=
  fun _ _ ↦ isClosed_setOfPred_isRosenthalOperator

/-- The operator ideal $\mathcal{R}$ of Rosenthal operators is injective. -/
theorem isInjective_rosenthalIdeal : rosenthalIdeal.{u}.IsInjective :=
  fun _ _ ⟨_, hc, hι⟩ h ↦ h.of_lower_bound_comp _ hc hι

/-- The operator ideal $\mathcal{R}$ of Rosenthal operators is surjective. -/
theorem isSurjective_rosenthalIdeal : rosenthalIdeal.{u}.IsSurjective :=
  fun _ π hπ h ↦ h.of_comp_surjective π hπ

/-- Every weakly compact operator between complex Banach spaces is Rosenthal:
$\mathcal{W} \subseteq \mathcal{R}$. -/
theorem weaklyCompactIdeal_le_rosenthalIdeal : weaklyCompactIdeal.{u} ≤ rosenthalIdeal.{u} :=
  fun {_ _} _ _ _ _ _ _ _ hT ↦ hT.isRosenthalOperator

/-- The Banach operator ideal $(\mathcal{R}, \|\cdot\|)$ of Rosenthal operators. -/
def rosenthalBanachIdeal : BanachOperatorIdeal.{u} :=
  rosenthalIdeal.toBanachOperatorIdeal isClosed_rosenthalIdeal

/-- The underlying operator ideal of `rosenthalBanachIdeal` is `rosenthalIdeal`. -/
@[simp]
theorem rosenthalBanachIdeal_toOperatorIdeal :
    rosenthalBanachIdeal.{u}.toOperatorIdeal = rosenthalIdeal.{u} := by
  rfl

/-- The underlying normed operator ideal of `rosenthalBanachIdeal` carries the operator norm on
`rosenthalIdeal`. -/
theorem rosenthalBanachIdeal_toNormedOperatorIdeal :
    rosenthalBanachIdeal.{u}.toNormedOperatorIdeal = rosenthalIdeal.{u}.toNormedOperatorIdeal := by
  rfl

/-- Positive witness: the identity operator on `ℂ` belongs to `rosenthalIdeal`. -/
theorem rosenthalIdeal_id_complex_mem :
    ContinuousLinearMap.id ℂ ℂ ∈ rosenthalIdeal.{0}.component ℂ ℂ :=
  isRosenthalOperator_id_complex

/-- Negative witness: the identity operator on `ℓ¹(ℕ, ℂ)` does not belong to `rosenthalIdeal`. -/
theorem rosenthalIdeal_id_lp_one_notMem :
    ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 1) ∉ rosenthalIdeal.{0}.component _ _ :=
  not_isRosenthalOperator_id_lp_one

end ContinuousLinearMap

end
