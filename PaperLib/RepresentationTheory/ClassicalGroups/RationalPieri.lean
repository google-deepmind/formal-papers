/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.Contragredient
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryWeylIntegration
public import TauCeti.Combinatorics.Young.RimHook
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality

import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight
import TauCeti.RepresentationTheory.Compact.Intertwiner.Dimension
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MurnaghanNakayama

/-!
# Character Orthogonality, Branching, and Rational Pieri Rules for `U(N)`

This module establishes $L^2$ character orthogonality and contragredient conjugation for the
rational Weyl characters `TauCeti.unitaryWeylChar` on the compact unitary group $U(N)$, the
branching covering and adjacency relations on dominant weights `TauCeti.DominantWeight N`, and
the rational Murnaghan–Nakayama and Pieri rules for multiplying $\chi_\lambda(U)$ by
$\mathrm{tr}(U^r)$, $\mathrm{tr}(U)$, and $\mathrm{tr}(U^{-1})$.

## Main declarations

* **Unitary character orthogonality and contragredient conjugation**:
  `TauCeti.rationalToUnitaryContRep`, `TauCeti.isIrreducible_rationalToUnitaryContRep`,
  `TauCeti.isEmpty_equiv_rationalToUnitaryContRep_of_ne`, `TauCeti.unitaryWeylChar_inv`,
  `TauCeti.unitaryWeylChar_dual`, `TauCeti.integral_haarProb_unitaryWeylChar_mul_inv`,
  `TauCeti.integral_haarProb_unitaryWeylChar_mul_conj`,
  `TauCeti.integral_haarProb_unitaryWeylChar_conj_mul`.
* **Branching covering and adjacency on `TauCeti.DominantWeight N`**:
  `TauCeti.DominantWeight.Covers`, `TauCeti.DominantWeight.upperCovers`,
  `TauCeti.DominantWeight.lowerCovers`, `TauCeti.DominantWeight.Adjacent`,
  `TauCeti.DominantWeight.adjacents`, `TauCeti.DominantWeight.adjacent_symm`,
  `TauCeti.DominantWeight.adjacent_refl`.
* **Border strips and rational Murnaghan–Nakayama / Pieri rules**:
  `TauCeti.DominantWeight.IsBorderStrip`, `TauCeti.DominantWeight.borderStripHeight`,
  `TauCeti.DominantWeight.borderStrips`, `TauCeti.trace_pow_mul_unitaryWeylChar`,
  `TauCeti.trace_mul_unitaryWeylChar`, `TauCeti.trace_inv_mul_unitaryWeylChar`,
  `TauCeti.mul_weylDimension_eq_sum_upperCovers`,
  `TauCeti.mul_weylDimension_eq_sum_lowerCovers`.
* **Non-vacuity and sharpness witnesses**: `TauCeti.domWeightTwo`,
  `TauCeti.dominantWeight_covers_witness_pos_neg`,
  `TauCeti.dominantWeight_adjacent_witness_pos_neg`,
  `TauCeti.dominantWeight_not_adjacent_zero`,
  `TauCeti.dominantWeight_isBorderStrip_witness_pos_neg`,
  `TauCeti.unitaryWeylChar_two_orthogonality_witness`,
  `TauCeti.weylDimension_two_pieri_witness`.

## References

* Thibaut Lemoine, *Almost flat highest weights and application to Wilson loops on compact
  surfaces*, arXiv:2303.11286 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal InnerProductSpace

namespace TauCeti

/-! ### Unitary character orthogonality and contragredient conjugation -/

section CharacterOrthogonality

private noncomputable def rationalToEuclideanEquiv {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ) :
    W ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
  have : Module.Finite ℂ W := hρ.finite
  (Module.finBasis ℂ W).equivFun.trans (EuclideanSpace.equiv _ ℂ).symm.toLinearEquiv

/-- Transport of the restriction of a complex rational representation of `GL(N, ℂ)` to `U(N)` onto
a finite-dimensional `EuclideanSpace ℂ` carrier. -/
noncomputable def rationalToUnitaryContRep {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ) :
    ContRepresentation ℂ (Matrix.unitaryGroup (Fin N) ℂ)
      (EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) :=
  let T := rationalToEuclideanEquiv hρ
  .ofMonoidHom
    { toFun U := LinearMap.toContinuousLinearMap (T.conj (ρ (Unitary.toUnits U)))
      map_one' := by ext x; simp [LinearEquiv.conj_apply]
      map_mul' U V := by ext x; simp [LinearEquiv.conj_apply, map_mul] }

private theorem rationalToUnitaryContRep_apply {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (w : W) :
    rationalToUnitaryContRep hρ U (rationalToEuclideanEquiv hρ w) =
      rationalToEuclideanEquiv hρ (ρ (Unitary.toUnits U) w) :=
  congrArg (fun v ↦ rationalToEuclideanEquiv hρ (ρ (Unitary.toUnits U) v))
    ((rationalToEuclideanEquiv hρ).symm_apply_apply w)

/-- The transported unitary representation `TauCeti.rationalToUnitaryContRep hρ` is continuous on
`U(N)`. -/
theorem continuous_rationalToUnitaryContRep {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ) :
    Continuous (rationalToUnitaryContRep hρ) := by
  have : Module.Finite ℂ W := hρ.finite
  refine continuous_clm_apply.mpr fun y ↦
    (EuclideanSpace.equiv _ ℂ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  exact hρ.continuous_dual_apply_toUnits ((Module.finBasis ℂ W).coord i)
    ((rationalToEuclideanEquiv hρ).symm y)

private noncomputable def rationalToUnitaryRepEquiv {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ) :
    Representation.Equiv
      (ρ.comp (Unitary.toUnits : Matrix.unitaryGroup (Fin N) ℂ →* GL (Fin N) ℂ))
      (rationalToUnitaryContRep hρ).toRepresentation :=
  Representation.Equiv.mk (rationalToEuclideanEquiv hρ) fun U ↦ LinearMap.ext fun w ↦ by
    simpa [ContRepresentation.toMonoidHom_apply] using
      (rationalToUnitaryContRep_apply hρ U w).symm

/-- The character of `TauCeti.rationalToUnitaryContRep hρ` agrees with the restricted character of
`ρ`. -/
theorem character_rationalToUnitaryContRep {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ContRepresentation.character (rationalToUnitaryContRep hρ)
        (continuous_rationalToUnitaryContRep hρ) U =
      ρ.character (Unitary.toUnits U) := by
  have : Module.Finite ℂ W := hρ.finite
  rw [ContRepresentation.coe_character]
  exact (congrFun (Representation.char_iso (rationalToUnitaryRepEquiv hρ)) U).symm

/-- Transporting an irreducible rational representation of `GL(N, ℂ)` to `U(N)` preserves
irreducibility. -/
theorem isIrreducible_rationalToUnitaryContRep {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ)
    [h : ρ.IsIrreducible] :
    (rationalToUnitaryContRep hρ).toRepresentation.IsIrreducible :=
  Representation.isIrreducible_of_linearEquiv
    (rationalToUnitaryRepEquiv hρ).toLinearEquiv
    (fun U x ↦ LinearMap.congr_fun ((rationalToUnitaryRepEquiv hρ).isIntertwining' U) x)
    (hρ.isIrreducible_comp_toUnits_iff.mpr h)

/-- Distinct dominant weights yield continuously inequivalent unitary models
`TauCeti.rationalToUnitaryContRep`. -/
theorem isEmpty_equiv_rationalToUnitaryContRep_of_ne {N : ℕ} {l m : DominantWeight N}
    (hlm : l ≠ m) :
    IsEmpty (ContRepresentation.Equiv
      (rationalToUnitaryContRep (isRationalRep_rationalWeylRep N l))
      (rationalToUnitaryContRep (isRationalRep_rationalWeylRep N m))) := by
  let _ : AddCommGroup ↥(weylModuleOfShape ℂ N l.detShiftShape).toSubmodule := inferInstance
  let _ : AddCommGroup ↥(weylModuleOfShape ℂ N m.detShiftShape).toSubmodule := inferInstance
  let hl := isRationalRep_rationalWeylRep N l
  let hm := isRationalRep_rationalWeylRep N m
  have : Module.Finite ℂ _ := hl.finite
  refine ⟨fun e ↦ hlm ?_⟩
  obtain ⟨e'⟩ := ContRepresentation.nonempty_equiv_iff.mp ⟨e⟩
  let eU : Representation.Equiv
      ((rationalWeylRep ℂ N l).comp
        (Unitary.toUnits : Matrix.unitaryGroup (Fin N) ℂ →* GL (Fin N) ℂ))
      ((rationalWeylRep ℂ N m).comp
        (Unitary.toUnits : Matrix.unitaryGroup (Fin N) ℂ →* GL (Fin N) ℂ)) :=
    ((rationalToUnitaryRepEquiv hl).trans e').trans (rationalToUnitaryRepEquiv hm).symm
  have eGL : (rationalWeylRep ℂ N l).Equiv (rationalWeylRep ℂ N m) :=
    Representation.Equiv.mk eU.toLinearEquiv fun g ↦ by
      have hint := (hl.intertwiningMapEquiv hm eU.toIntertwiningMap).isIntertwining' g
      have hlin : (eU.toLinearEquiv : _ →ₗ[ℂ] _) =
          (hl.intertwiningMapEquiv hm eU.toIntertwiningMap).toLinearMap :=
        LinearMap.ext fun v ↦
          (congrFun (hl.coe_intertwiningMapEquiv_apply hm eU.toIntertwiningMap) v).symm
      rwa [hlin]
  exact (nonempty_equiv_rationalWeylRep_iff ℂ).mp ⟨eGL⟩

/-- Evaluating a rational Weyl character at the inverse unitary matrix conjugates its value:
$\chi_\lambda(U^{-1}) = \overline{\chi_\lambda(U)}$. -/
theorem unitaryWeylChar_inv (N : ℕ) (l : DominantWeight N) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    unitaryWeylChar N l U⁻¹ = starRingEnd ℂ (unitaryWeylChar N l U) := by
  let _ : AddCommGroup ↥(weylModuleOfShape ℂ N l.detShiftShape).toSubmodule := inferInstance
  let hl := isRationalRep_rationalWeylRep N l
  have : Module.Finite ℂ _ := hl.finite
  let π₀ := rationalToUnitaryContRep hl
  have hπ₀ := continuous_rationalToUnitaryContRep hl
  obtain ⟨e, he⟩ := π₀.exists_isUnitary_congr hπ₀
  let π := ContinuousLinearEquiv.congr e π₀
  have hπ : Continuous π := ContinuousLinearEquiv.continuous_congr e hπ₀
  have hchar : ∀ V : Matrix.unitaryGroup (Fin N) ℂ,
      ContRepresentation.character π hπ V = unitaryWeylChar N l V := fun V ↦ by
    rw [ContRepresentation.character_apply, unitaryWeylChar_apply,
      ← character_rationalToUnitaryContRep hl V, ContRepresentation.character_apply]
    have hV : (π V : _ →ₗ[ℂ] _) = e.toLinearEquiv.conj (π₀ V : _ →ₗ[ℂ] _) :=
      LinearMap.ext fun x ↦ by simp [π, LinearEquiv.conj_apply]
    rw [hV]
    exact LinearMap.trace_conj' (π₀ V : _ →ₗ[ℂ] _) e.toLinearEquiv
  rw [← hchar U⁻¹, ← hchar U]
  exact ContRepresentation.character_apply_inv π hπ he U

/-- Contragredient duality on dominant weights corresponds to unitary inversion on characters:
$\chi_{\lambda^\vee}(U) = \chi_\lambda(U^{-1})$. -/
theorem unitaryWeylChar_dual (N : ℕ) (l : DominantWeight N) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    unitaryWeylChar N l.dual U = unitaryWeylChar N l U⁻¹ := by
  let _ : AddCommGroup ↥(weylModuleOfShape ℂ N l.detShiftShape).toSubmodule := inferInstance
  let _ : AddCommGroup ↥(weylModuleOfShape ℂ N l.dual.detShiftShape).toSubmodule := inferInstance
  let hl := isRationalRep_rationalWeylRep N l
  let hld := isRationalRep_rationalWeylRep N l.dual
  have : Module.Finite ℂ _ := hl.finite
  have : Module.Finite ℂ _ := hld.finite
  obtain ⟨e⟩ := nonempty_equiv_dual_rationalWeylRep l
  rw [unitaryWeylChar_apply, unitaryWeylChar_apply,
    ← congrFun (Representation.char_iso e) (Unitary.toUnits U),
    Representation.char_dual, map_inv]

/-- **Character orthogonality on $U(N)$ (inverse form)**:
$\int_{U(N)} \chi_\lambda(U^{-1}) \chi_\mu(U)\,dU = \delta_{\lambda, \mu}$. -/
theorem integral_haarProb_unitaryWeylChar_mul_inv (N : ℕ) (l m : DominantWeight N) :
    ∫ U, unitaryWeylChar N l U⁻¹ * unitaryWeylChar N m U
        ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      if l = m then 1 else 0 := by
  let _ : AddCommGroup ↥(weylModuleOfShape ℂ N l.detShiftShape).toSubmodule := inferInstance
  let _ : AddCommGroup ↥(weylModuleOfShape ℂ N m.detShiftShape).toSubmodule := inferInstance
  let hl := isRationalRep_rationalWeylRep N l
  let hm := isRationalRep_rationalWeylRep N m
  have : Module.Finite ℂ _ := hl.finite
  have : Module.Finite ℂ _ := hm.finite
  let π := rationalToUnitaryContRep hl
  let ρ := rationalToUnitaryContRep hm
  have hπ := continuous_rationalToUnitaryContRep hl
  have hρ := continuous_rationalToUnitaryContRep hm
  have hcharl : ∀ U, unitaryWeylChar N l U = ContRepresentation.character π hπ U := fun U ↦ by
    rw [unitaryWeylChar_apply, character_rationalToUnitaryContRep]
  have hcharm : ∀ U, unitaryWeylChar N m U = ContRepresentation.character ρ hρ U := fun U ↦ by
    rw [unitaryWeylChar_apply, character_rationalToUnitaryContRep]
  simp_rw [hcharl, hcharm,
    ContRepresentation.integral_character_mul_eq_finrank_contIntertwiningMap π ρ hπ hρ]
  have hirrπ : π.toRepresentation.IsIrreducible := isIrreducible_rationalToUnitaryContRep hl
  have hirrρ : ρ.toRepresentation.IsIrreducible := isIrreducible_rationalToUnitaryContRep hm
  by_cases hlm : l = m
  · subst hlm
    rw [ite_eq_left rfl, (ContRepresentation.intertwiningMapEquiv (π := π) (ρ := π)).finrank_eq,
      Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one]
  · rw [ite_eq_right hlm]
    have hne := isEmpty_equiv_rationalToUnitaryContRep_of_ne hlm
    have : Subsingleton (ContIntertwiningMap π ρ) :=
      ⟨fun f g ↦ by
        rw [ContRepresentation.eq_zero_of_isEmpty_equiv hirrπ hirrρ hne f,
          ContRepresentation.eq_zero_of_isEmpty_equiv hirrπ hirrρ hne g]⟩
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

/-- **Character orthogonality on $U(N)$ (right-conjugate form)**:
$\int_{U(N)} \chi_\lambda(U) \overline{\chi_\mu(U)}\,dU = \delta_{\lambda, \mu}$. -/
theorem integral_haarProb_unitaryWeylChar_mul_conj (N : ℕ) (l m : DominantWeight N) :
    ∫ U, unitaryWeylChar N l U * starRingEnd ℂ (unitaryWeylChar N m U)
        ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      if l = m then 1 else 0 := by
  simp_rw [← unitaryWeylChar_inv, mul_comm (unitaryWeylChar N l _)]
  rw [integral_haarProb_unitaryWeylChar_mul_inv]
  by_cases hlm : l = m <;> simp [hlm, eq_comm]

/-- **Character orthogonality on $U(N)$ (left-conjugate form)**:
$\int_{U(N)} \overline{\chi_\lambda(U)} \chi_\mu(U)\,dU = \delta_{\lambda, \mu}$. -/
theorem integral_haarProb_unitaryWeylChar_conj_mul (N : ℕ) (l m : DominantWeight N) :
    ∫ U, starRingEnd ℂ (unitaryWeylChar N l U) * unitaryWeylChar N m U
        ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      if l = m then 1 else 0 := by
  simp_rw [← unitaryWeylChar_inv]
  exact integral_haarProb_unitaryWeylChar_mul_inv N l m

end CharacterOrthogonality

/-! ### Branching covering and adjacency on `DominantWeight N` -/

namespace DominantWeight

section BranchingAdjacency

variable {N : ℕ}

/-- A dominant weight `μ` **covers** `l` in the Pieri / Young-lattice sense when `μ` is obtained
from `l` by incrementing a single coordinate by `1`. -/
def Covers (μ l : DominantWeight N) : Prop :=
  ∃ i : Fin N, μ.val i = l.val i + 1 ∧ ∀ j ≠ i, μ.val j = l.val j

/-- Definitional unfolding of `TauCeti.DominantWeight.Covers`. -/
theorem covers_def (μ l : DominantWeight N) :
    μ.Covers l ↔ ∃ i : Fin N, μ.val i = l.val i + 1 ∧ ∀ j ≠ i, μ.val j = l.val j :=
  Iff.rfl

/-- Characterization of `TauCeti.DominantWeight.Covers`. -/
@[simp, grind =]
theorem covers_iff (μ l : DominantWeight N) :
    μ.Covers l ↔ ∃ i : Fin N, μ.val i = l.val i + 1 ∧ ∀ j ≠ i, μ.val j = l.val j :=
  Iff.rfl

private noncomputable def addOneOption (l : DominantWeight N) (i : Fin N) :
    Option (DominantWeight N) :=
  @dite _ (Antitone (Function.update l.val i (l.val i + 1))) (Classical.propDecidable _)
    (fun h ↦ some ⟨Function.update l.val i (l.val i + 1), h⟩)
    (fun _ ↦ none)

private theorem addOneOption_inj (l : DominantWeight N) {i₁ i₂ : Fin N} {μ : DominantWeight N}
    (h₁ : μ ∈ addOneOption l i₁) (h₂ : μ ∈ addOneOption l i₂) : i₁ = i₂ := by
  simp only [addOneOption] at h₁ h₂
  split_ifs at h₁ h₂ with ha₁ ha₂
  · simp only [Option.mem_def, Option.some.injEq] at h₁ h₂
    have heq := congrArg Subtype.val (h₁.trans h₂.symm)
    by_contra hne
    have hv := congrFun heq i₁
    simp only [Function.update_self, Function.update_of_ne hne] at hv
    omega
  · simp at h₂
  · simp at h₁
  · simp at h₁

/-- The finite set of all dominant weights `μ` covering `l` (`μ.Covers l`). -/
noncomputable def upperCovers (l : DominantWeight N) : Finset (DominantWeight N) :=
  (Finset.univ : Finset (Fin N)).filterMap (addOneOption l) fun _ _ _ h₁ h₂ ↦
    addOneOption_inj l h₁ h₂

/-- Membership in `TauCeti.DominantWeight.upperCovers` characterizes
`TauCeti.DominantWeight.Covers`. -/
@[simp]
theorem mem_upperCovers {μ l : DominantWeight N} : μ ∈ l.upperCovers ↔ μ.Covers l := by
  simp only [upperCovers, Finset.mem_filterMap, Finset.mem_univ, true_and, addOneOption]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi
    simp only [Option.some.injEq] at hi
    subst hi
    exact ⟨i, by simp, fun j hj ↦ by simp [Function.update_of_ne hj]⟩
  · rintro ⟨i, hi, hne⟩
    have hfun : Function.update l.val i (l.val i + 1) = μ.val := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using hi.symm
      · simp [Function.update_of_ne hj, hne j hj]
    have hanti : Antitone (Function.update l.val i (l.val i + 1)) := hfun ▸ μ.antitone
    refine ⟨i, ?_⟩
    split_ifs
    exact congrArg some (Subtype.ext hfun)

/-- When `N > 0`, adding `1` to the first coordinate of `l` always produces an upper cover, so
`l.upperCovers` is nonempty. -/
theorem upperCovers_nonempty [NeZero N] (l : DominantWeight N) : l.upperCovers.Nonempty := by
  let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  have hanti : Antitone (Function.update l.val i₀ (l.val i₀ + 1)) := fun a b hab ↦ by
    by_cases ha : a = i₀
    · subst ha
      by_cases hb : b = i₀
      · subst hb; rfl
      · rw [Function.update_self, Function.update_of_ne hb]
        exact (l.antitone hab).trans (by omega)
    · have hb : b ≠ i₀ := fun h ↦ ha (Fin.ext (by
        have := Fin.le_def.mp hab
        have h0 : (b : ℕ) = 0 := congrArg Fin.val h
        omega))
      rw [Function.update_of_ne ha, Function.update_of_ne hb]
      exact l.antitone hab
  exact ⟨⟨Function.update l.val i₀ (l.val i₀ + 1), hanti⟩, mem_upperCovers.mpr
    ⟨i₀, by simp, fun j hj ↦ Function.update_of_ne hj _ _⟩⟩

/-- The finite set of all dominant weights `l` covered by `μ` (`μ.Covers l`). -/
@[expose]
noncomputable def lowerCovers (μ : DominantWeight N) : Finset (DominantWeight N) :=
  μ.dual.upperCovers.image DominantWeight.dual

/-- Definitional unfolding of `TauCeti.DominantWeight.lowerCovers`. -/
theorem lowerCovers_def (μ : DominantWeight N) :
    μ.lowerCovers = μ.dual.upperCovers.image DominantWeight.dual :=
  rfl

private theorem dual_covers_dual_iff (μ l : DominantWeight N) :
    l.dual.Covers μ.dual ↔ μ.Covers l := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨i, hi, hne⟩
  · refine ⟨i.rev, ?_, fun j hj ↦ ?_⟩
    · have h := hi
      simp only [DominantWeight.dual_apply] at h
      omega
    · have h := hne j.rev (fun hrev ↦ hj (by rw [← hrev, Fin.rev_rev]))
      simp only [DominantWeight.dual_apply, Fin.rev_rev] at h
      omega
  · refine ⟨i.rev, ?_, fun j hj ↦ ?_⟩
    · simp only [DominantWeight.dual_apply, Fin.rev_rev, hi]; ring
    · simp only [DominantWeight.dual_apply]
      rw [hne j.rev (fun hrev ↦ hj (by rw [← hrev, Fin.rev_rev]))]

/-- Membership in `TauCeti.DominantWeight.lowerCovers` characterizes `μ.Covers l`. -/
@[simp]
theorem mem_lowerCovers {μ l : DominantWeight N} : l ∈ μ.lowerCovers ↔ μ.Covers l := by
  rw [lowerCovers_def, Finset.mem_image]
  constructor
  · rintro ⟨ν, hν, rfl⟩
    rw [mem_upperCovers, ← DominantWeight.dual_dual ν, dual_covers_dual_iff] at hν
    exact hν
  · intro h
    refine ⟨l.dual, mem_upperCovers.mpr ((dual_covers_dual_iff μ l).mpr h),
      DominantWeight.dual_dual l⟩

/-- Two dominant weights `μ` and `l` are **adjacent** in the branching graph when they share a
common upper cover `ν`. -/
def Adjacent (μ l : DominantWeight N) : Prop :=
  ∃ ν : DominantWeight N, ν.Covers μ ∧ ν.Covers l

/-- Definitional unfolding of `TauCeti.DominantWeight.Adjacent`. -/
theorem adjacent_def (μ l : DominantWeight N) :
    μ.Adjacent l ↔ ∃ ν : DominantWeight N, ν.Covers μ ∧ ν.Covers l :=
  Iff.rfl

/-- Characterization of `TauCeti.DominantWeight.Adjacent`. -/
@[simp, grind =]
theorem adjacent_iff (μ l : DominantWeight N) :
    μ.Adjacent l ↔ ∃ ν : DominantWeight N, ν.Covers μ ∧ ν.Covers l :=
  Iff.rfl

/-- Branching adjacency is symmetric. -/
theorem adjacent_symm {μ l : DominantWeight N} (h : μ.Adjacent l) : l.Adjacent μ :=
  let ⟨ν, hνμ, hνl⟩ := h
  ⟨ν, hνl, hνμ⟩

/-- Branching adjacency is reflexive whenever `N > 0`. -/
theorem adjacent_refl [NeZero N] (μ : DominantWeight N) : μ.Adjacent μ := by
  obtain ⟨ν, hν⟩ := upperCovers_nonempty μ
  exact ⟨ν, mem_upperCovers.mp hν, mem_upperCovers.mp hν⟩

/-- The finite set of all dominant weights adjacent to `μ`. -/
@[expose]
noncomputable def adjacents (μ : DominantWeight N) : Finset (DominantWeight N) :=
  μ.upperCovers.biUnion DominantWeight.lowerCovers

/-- Definitional unfolding of `TauCeti.DominantWeight.adjacents`. -/
theorem adjacents_def (μ : DominantWeight N) :
    μ.adjacents = μ.upperCovers.biUnion DominantWeight.lowerCovers :=
  rfl

/-- Membership in `TauCeti.DominantWeight.adjacents` characterizes
`TauCeti.DominantWeight.Adjacent`. -/
@[simp]
theorem mem_adjacents {μ l : DominantWeight N} : l ∈ μ.adjacents ↔ μ.Adjacent l := by
  simp [adjacents_def, adjacent_iff]

end BranchingAdjacency

/-! ### Border strips on `DominantWeight N` -/

section BorderStrip

variable {N : ℕ}

/-- A dominant weight `μ` differs from `l` by an **$r$-border strip** (rim hook of size $r$) when
`μ` shifted by `-l.detShift` is polynomial and its Young diagram is an $r$-cell rim hook over
`l.detShiftShape`. -/
def IsBorderStrip (μ l : DominantWeight N) (r : ℕ) : Prop :=
  (μ.shift (-l.detShift)).IsPolynomial ∧
    (μ.shift (-l.detShift)).shape.IsRimHook l.detShiftShape ∧
    (μ.shift (-l.detShift)).shape.card = l.detShiftShape.card + r

/-- Definitional unfolding of `TauCeti.DominantWeight.IsBorderStrip`. -/
theorem isBorderStrip_def (μ l : DominantWeight N) (r : ℕ) :
    μ.IsBorderStrip l r ↔
      (μ.shift (-l.detShift)).IsPolynomial ∧
        (μ.shift (-l.detShift)).shape.IsRimHook l.detShiftShape ∧
        (μ.shift (-l.detShift)).shape.card = l.detShiftShape.card + r :=
  Iff.rfl

/-- Characterization of `TauCeti.DominantWeight.IsBorderStrip`. -/
@[simp, grind =]
theorem isBorderStrip_iff (μ l : DominantWeight N) (r : ℕ) :
    μ.IsBorderStrip l r ↔
      (μ.shift (-l.detShift)).IsPolynomial ∧
        (μ.shift (-l.detShift)).shape.IsRimHook l.detShiftShape ∧
        (μ.shift (-l.detShift)).shape.card = l.detShiftShape.card + r :=
  Iff.rfl

/-- A dominant weight `μ` is an $r$-border strip over `l` if and only if it is the
`l.detShift`-twist of a Young diagram `ν` with at most `N` rows that is an $r$-cell rim hook over
`l.detShiftShape`. -/
theorem isBorderStrip_iff_exists_isRimHook (μ l : DominantWeight N) (r : ℕ) :
    μ.IsBorderStrip l r ↔
      ∃ ν : YoungDiagram, ν.colLen 0 ≤ N ∧ ν.IsRimHook l.detShiftShape ∧
        ν.card = l.detShiftShape.card + r ∧
        μ = (weightOfShape N ν).shift l.detShift := by
  constructor
  · rintro ⟨hpoly, hrim, hcard⟩
    refine ⟨(μ.shift (-l.detShift)).shape, colLen_zero_shape_le _, hrim, hcard, ?_⟩
    rw [weightOfShape_shape hpoly, shift_shift, neg_add_cancel, shift_zero]
  · rintro ⟨ν, hνN, hrim, hcard, rfl⟩
    have hshift : ((weightOfShape N ν).shift l.detShift).shift (-l.detShift) =
        weightOfShape N ν := by
      rw [shift_shift, add_neg_cancel, shift_zero]
    rw [isBorderStrip_iff, hshift, shape_weightOfShape hνN]
    exact ⟨isPolynomial_weightOfShape N ν, hrim, hcard⟩

/-- The **height** of the border strip `μ / l`, equal to one less than the number of rows met by
`(μ.shift (-l.detShift)).shape / l.detShiftShape`. -/
@[expose]
def borderStripHeight (μ l : DominantWeight N) : ℕ :=
  (μ.shift (-l.detShift)).shape.rimHookHeight l.detShiftShape

/-- Definitional unfolding of `TauCeti.DominantWeight.borderStripHeight`. -/
theorem borderStripHeight_def (μ l : DominantWeight N) :
    μ.borderStripHeight l = (μ.shift (-l.detShift)).shape.rimHookHeight l.detShiftShape :=
  rfl

/-- Height of the border strip `μ / l` when `μ` is realized from a bounded Young diagram `ν`. -/
theorem borderStripHeight_shift_weightOfShape (l : DominantWeight N) {ν : YoungDiagram}
    (hν : ν.colLen 0 ≤ N) :
    ((weightOfShape N ν).shift l.detShift).borderStripHeight l =
      ν.rimHookHeight l.detShiftShape := by
  rw [borderStripHeight_def, shift_shift, add_neg_cancel, shift_zero, shape_weightOfShape hν]

/-- Size-`1` border strips coincide with covering weights `μ.Covers l`. -/
theorem isBorderStrip_one_iff_covers (μ l : DominantWeight N) :
    μ.IsBorderStrip l 1 ↔ μ.Covers l := by
  constructor
  · rintro ⟨hpoly, hrim, hcard⟩
    obtain ⟨c, hc, herase⟩ := hrim.exists_isCorner_of_card_succ hcard.symm
    have hcol : c.1 < N :=
      (hc.fst_lt_colLen_zero).trans_le (colLen_zero_shape_le _)
    refine ⟨⟨c.1, hcol⟩, ?_, fun j hj ↦ ?_⟩
    · have hμ := natCast_rowLen_shape hpoly ⟨c.1, hcol⟩
      have hl := natCast_rowLen_detShiftShape_add_detShift l ⟨c.1, hcol⟩
      have her := congrArg (fun d : YoungDiagram ↦ d.rowLen c.1) herase
      rw [hc.rowLen_erase, ite_eq_left rfl] at her
      have hpos : 0 < (μ.shift (-l.detShift)).shape.rowLen c.1 := by
        rw [hc.rowLen_eq_snd_add_one]; omega
      simp only [shift_apply] at hμ her hl ⊢
      omega
    · have hμ := natCast_rowLen_shape hpoly j
      have hl := natCast_rowLen_detShiftShape_add_detShift l j
      have her := congrArg (fun d : YoungDiagram ↦ d.rowLen j) herase
      rw [hc.rowLen_erase, ite_eq_right (fun h ↦ hj (Fin.ext h.symm))] at her
      simp only [shift_apply] at hμ
      omega
  · rintro ⟨i, hi, hne⟩
    have hpoly : (μ.shift (-l.detShift)).IsPolynomial :=
      (isPolynomial_def _).mpr fun j ↦ by
        rw [shift_apply]
        have hle := l.detShift_le j
        by_cases hj : j = i
        · subst hj; omega
        · rw [hne j hj]; omega
    let c : ℕ × ℕ := ((i : ℕ), l.detShiftShape.rowLen i)
    have hrow : ∀ k : ℕ, (μ.shift (-l.detShift)).shape.rowLen k =
        if k = i then l.detShiftShape.rowLen k + 1 else l.detShiftShape.rowLen k := fun k ↦ by
      by_cases hk : k < N
      · have hμ := natCast_rowLen_shape hpoly ⟨k, hk⟩
        have hl := natCast_rowLen_detShiftShape_add_detShift l ⟨k, hk⟩
        simp only [shift_apply] at hμ hl
        by_cases hki : k = i
        · have hkf : (⟨k, hk⟩ : Fin N) = i := Fin.ext hki
          rw [ite_eq_left hki]
          rw [hkf, hi] at hμ
          rw [hkf] at hl
          omega
        · have hkf : (⟨k, hk⟩ : Fin N) ≠ i := fun h ↦ hki (congrArg Fin.val h)
          rw [ite_eq_right hki]
          rw [hne ⟨k, hk⟩ hkf] at hμ
          omega
      · rw [rowLen_shape_eq_zero_of_le _ (Nat.not_lt.mp hk),
          rowLen_detShiftShape_eq_zero_of_le _ (Nat.not_lt.mp hk), ite_eq_right]
        intro heq; exfalso; exact hk (heq ▸ i.isLt)
    have hc : (μ.shift (-l.detShift)).shape.IsCorner c := by
      refine (YoungDiagram.isCorner_def _ _).mpr ⟨?_, ?_, ?_⟩
      · dsimp only [c]; rw [YoungDiagram.mem_iff_lt_rowLen, hrow i, ite_eq_left rfl]
        exact Nat.lt_succ_self _
      · dsimp only [c]; rw [YoungDiagram.mem_iff_lt_rowLen, hrow i, ite_eq_left rfl]
        exact lt_irrefl _
      · dsimp only [c]; rw [YoungDiagram.mem_iff_lt_rowLen, hrow (i + 1), ite_eq_right (by omega)]
        have hanti := l.detShiftShape.rowLen_anti i (i + 1) (Nat.le_succ _)
        omega
    have herase : l.detShiftShape = (μ.shift (-l.detShift)).shape.erase c := by
      apply YoungDiagram.rowLen_injective; funext k
      rw [hc.rowLen_erase, hrow k]
      dsimp only [c]; split_ifs with h1 h2 <;> omega
    refine ⟨hpoly, herase ▸ hc.isRimHook_erase, ?_⟩
    rw [herase, hc.card_erase]

/-- For a size-`1` border strip `μ.Covers l`, the border-strip height is `0`. -/
theorem borderStripHeight_eq_zero_of_covers {μ l : DominantWeight N} (h : μ.Covers l) :
    μ.borderStripHeight l = 0 := by
  obtain ⟨i, hi, hne⟩ := h
  have hpoly := ((isBorderStrip_one_iff_covers μ l).mpr ⟨i, hi, hne⟩).1
  have hrow : ∀ k : ℕ, (μ.shift (-l.detShift)).shape.rowLen k =
      if k = i then l.detShiftShape.rowLen k + 1 else l.detShiftShape.rowLen k := fun k ↦ by
    by_cases hk : k < N
    · have hμ := natCast_rowLen_shape hpoly ⟨k, hk⟩
      have hl := natCast_rowLen_detShiftShape_add_detShift l ⟨k, hk⟩
      simp only [shift_apply] at hμ hl
      by_cases hki : k = i
      · have hkf : (⟨k, hk⟩ : Fin N) = i := Fin.ext hki
        rw [ite_eq_left hki]
        rw [hkf, hi] at hμ
        rw [hkf] at hl
        omega
      · have hkf : (⟨k, hk⟩ : Fin N) ≠ i := fun h' ↦ hki (congrArg Fin.val h')
        rw [ite_eq_right hki]
        rw [hne ⟨k, hk⟩ hkf] at hμ
        omega
    · rw [rowLen_shape_eq_zero_of_le _ (Nat.not_lt.mp hk),
        rowLen_detShiftShape_eq_zero_of_le _ (Nat.not_lt.mp hk), ite_eq_right]
      intro heq; exact absurd (heq ▸ i.isLt) hk
  have hrows : (μ.shift (-l.detShift)).shape.rimHookRows l.detShiftShape =
      Finset.Icc (i : ℕ) (i : ℕ) := by
    ext k
    rw [YoungDiagram.mem_rimHookRows, hrow k, Finset.mem_Icc]
    split_ifs with hki <;> omega
  rw [borderStripHeight_def, YoungDiagram.rimHookHeight_eq_sub hrows, Nat.sub_self]

/-- The finite set of all dominant weights `μ` forming an $r$-border strip over `l`. -/
noncomputable def borderStrips (l : DominantWeight N) (r : ℕ) : Finset (DominantWeight N) :=
  let _ := Classical.propDecidable
  ((Finset.univ : Finset (l.detShiftShape.card + r).Partition).filter fun ν ↦
    (YoungDiagram.ofPartition ν).IsRimHook l.detShiftShape ∧
      (YoungDiagram.ofPartition ν).colLen 0 ≤ N).image
    fun ν ↦ (weightOfShape N (YoungDiagram.ofPartition ν)).shift l.detShift

/-- Membership in `TauCeti.DominantWeight.borderStrips` characterizes
`TauCeti.DominantWeight.IsBorderStrip`. -/
@[simp]
theorem mem_borderStrips {μ l : DominantWeight N} {r : ℕ} :
    μ ∈ l.borderStrips r ↔ μ.IsBorderStrip l r := by
  classical
  simp only [borderStrips, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [isBorderStrip_iff_exists_isRimHook]
  constructor
  · rintro ⟨ν, ⟨hrim, hcol⟩, rfl⟩
    exact ⟨YoungDiagram.ofPartition ν, hcol, hrim, YoungDiagram.card_ofPartition ν, rfl⟩
  · rintro ⟨ν, hcol, hrim, hcard, rfl⟩
    refine ⟨ν.toPartition hcard, ?_, ?_⟩
    · rw [YoungDiagram.ofPartition_toPartition]; exact ⟨hrim, hcol⟩
    · rw [YoungDiagram.ofPartition_toPartition]

/-- Size-`1` border strips coincide with `upperCovers`: `l.borderStrips 1 = l.upperCovers`. -/
@[simp]
theorem borderStrips_one (l : DominantWeight N) : l.borderStrips 1 = l.upperCovers := by
  ext μ
  rw [mem_borderStrips, mem_upperCovers, isBorderStrip_one_iff_covers]

end BorderStrip

end DominantWeight

/-! ### Rational Murnaghan–Nakayama and Pieri rules for `U(N)` -/

section PieriRules

private theorem isClassFunction_trace_pow (N r : ℕ) :
    IsClassFunction (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      ((U : _root_.Matrix (Fin N) (Fin N) ℂ) ^ r).trace) :=
  isClassFunction_iff.mpr fun U V ↦ by
    have hconj : ((V * U * V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
        _root_.Matrix (Fin N) (Fin N) ℂ) =
        (V : _root_.Matrix (Fin N) (Fin N) ℂ) *
          (U : _root_.Matrix (Fin N) (Fin N) ℂ) *
          ((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : _root_.Matrix (Fin N) (Fin N) ℂ) := by
      simp [Submonoid.coe_mul]
    have hinv : ((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : _root_.Matrix (Fin N) (Fin N) ℂ) *
        (V : _root_.Matrix (Fin N) (Fin N) ℂ) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
    have hpow : ((V * U * V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
        _root_.Matrix (Fin N) (Fin N) ℂ) ^ r =
        (V : _root_.Matrix (Fin N) (Fin N) ℂ) *
          ((U : _root_.Matrix (Fin N) (Fin N) ℂ) ^ r) *
          ((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : _root_.Matrix (Fin N) (Fin N) ℂ) := by
      rw [hconj]
      induction r with
      | zero =>
        rw [pow_zero, pow_zero, _root_.Matrix.mul_one, ← Submonoid.coe_mul, mul_inv_cancel,
          Submonoid.coe_one]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        calc (V : _root_.Matrix (Fin N) (Fin N) ℂ) *
              (U : _root_.Matrix (Fin N) (Fin N) ℂ) ^ k *
              ((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : _root_.Matrix (Fin N) (Fin N) ℂ) *
              ((V : _root_.Matrix (Fin N) (Fin N) ℂ) * (U : _root_.Matrix (Fin N) (Fin N) ℂ) *
                ((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : _root_.Matrix (Fin N) (Fin N) ℂ))
            = (V : _root_.Matrix (Fin N) (Fin N) ℂ) *
                (U : _root_.Matrix (Fin N) (Fin N) ℂ) ^ k *
                (((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : _root_.Matrix (Fin N) (Fin N) ℂ) *
                  (V : _root_.Matrix (Fin N) (Fin N) ℂ)) *
                (U : _root_.Matrix (Fin N) (Fin N) ℂ) *
                ((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : _root_.Matrix (Fin N) (Fin N) ℂ) := by
              simp only [_root_.Matrix.mul_assoc]
          _ = (V : _root_.Matrix (Fin N) (Fin N) ℂ) *
                ((U : _root_.Matrix (Fin N) (Fin N) ℂ) ^ k *
                  (U : _root_.Matrix (Fin N) (Fin N) ℂ)) *
                ((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : _root_.Matrix (Fin N) (Fin N) ℂ) := by
              rw [hinv, _root_.Matrix.mul_one]
              simp only [_root_.Matrix.mul_assoc]
    rw [hpow, _root_.Matrix.trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel,
      Submonoid.coe_one, _root_.Matrix.one_mul]

private theorem trace_pow_unitaryTorusHom (N r : ℕ) (z : Fin N → Circle) :
    ((unitaryTorusHom (Fin N) z : _root_.Matrix (Fin N) (Fin N) ℂ) ^ r).trace =
      MvPolynomial.eval (fun j ↦ (Circle.toUnits (z j) : ℂ)) (MvPolynomial.psum (Fin N) ℂ r) := by
  rw [coe_unitaryTorusHom, _root_.Matrix.diagonal_pow, _root_.Matrix.trace_diagonal,
    MvPolynomial.psum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Circle.toUnits_apply]

/-- **Rational Murnaghan–Nakayama rule for $U(N)$**: for $r > 0$, multiplying a rational Weyl
character $\chi_\lambda$ by the power-sum trace $\mathrm{tr}(U^r)$ expands as the signed sum
of rational Weyl characters over $r$-border strips $\mu / \lambda$ of height
$\mathrm{ht}(\mu / \lambda)$:
$$\mathrm{tr}(U^r)\,\chi_\lambda(U) =
  \sum_{\mu \in \mathrm{BS}_r(\lambda)} (-1)^{\mathrm{ht}(\mu/\lambda)}\,\chi_\mu(U).$$ -/
theorem trace_pow_mul_unitaryWeylChar {N r : ℕ} (hr : 0 < r) (l : DominantWeight N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ((U : _root_.Matrix (Fin N) (Fin N) ℂ) ^ r).trace * unitaryWeylChar N l U =
      ∑ μ ∈ l.borderStrips r,
        ((-1 : ℂ) ^ μ.borderStripHeight l) * unitaryWeylChar N μ U := by
  classical
  obtain ⟨z, hz⟩ := exists_isConj_unitaryTorusHom U
  have htr : ((U : _root_.Matrix (Fin N) (Fin N) ℂ) ^ r).trace =
      ((unitaryTorusHom (Fin N) z : _root_.Matrix (Fin N) (Fin N) ℂ) ^ r).trace :=
    (isClassFunction_trace_pow N r).apply_eq_of_isConj hz
  have hl : unitaryWeylChar N l U = unitaryWeylChar N l (unitaryTorusHom (Fin N) z) :=
    (isClassFunction_unitaryWeylChar N l).apply_eq_of_isConj hz
  have hrhs : ∑ μ ∈ l.borderStrips r, ((-1 : ℂ) ^ μ.borderStripHeight l) * unitaryWeylChar N μ U =
      ∑ μ ∈ l.borderStrips r, ((-1 : ℂ) ^ μ.borderStripHeight l) *
        unitaryWeylChar N μ (unitaryTorusHom (Fin N) z) :=
    Finset.sum_congr rfl fun μ _ ↦
      congrArg (_ * ·) ((isClassFunction_unitaryWeylChar N μ).apply_eq_of_isConj hz)
  rw [htr, hl, hrhs]
  let t : Fin N → ℂˣ := fun j ↦ Circle.toUnits (z j)
  have hdiag : ∀ κ : DominantWeight N,
      unitaryWeylChar N κ (unitaryTorusHom (Fin N) z) =
        (rationalWeylRep ℂ N κ).character (Matrix.GeneralLinearGroup.diagonal t) := fun κ ↦ by
    rw [unitaryWeylChar_apply, toUnits_unitaryTorusHom]
  rw [trace_pow_unitaryTorusHom, hdiag l,
    char_rationalWeylRep_diagonal_eq_eval_diagramSchurPoly]
  have hmn := congrArg (MvPolynomial.eval fun j ↦ (t j : ℂ))
    (psum_mul_diagramSchurPoly (R := ℂ) (N := N) l.detShiftShape hr)
  rw [map_mul, map_sum] at hmn
  let S₀ : Finset (l.detShiftShape.card + r).Partition :=
    Finset.univ.filter fun ν ↦ (YoungDiagram.ofPartition ν).IsRimHook l.detShiftShape
  let S₁ : Finset (l.detShiftShape.card + r).Partition :=
    S₀.filter fun ν ↦ (YoungDiagram.ofPartition ν).colLen 0 ≤ N
  have hS₁_sub : S₁ ⊆ S₀ := Finset.filter_subset _ _
  have hsum_drop :
      ∑ ν ∈ S₀, ((-1 : ℂ) ^ (YoungDiagram.ofPartition ν).rimHookHeight l.detShiftShape) *
          ((((∏ i, t i) ^ l.detShift : ℂˣ) : ℂ) *
            MvPolynomial.eval (fun j ↦ (t j : ℂ))
              (diagramSchurPoly N ℂ (YoungDiagram.ofPartition ν))) =
        ∑ ν ∈ S₁, ((-1 : ℂ) ^ (YoungDiagram.ofPartition ν).rimHookHeight l.detShiftShape) *
          ((((∏ i, t i) ^ l.detShift : ℂˣ) : ℂ) *
            MvPolynomial.eval (fun j ↦ (t j : ℂ))
              (diagramSchurPoly N ℂ (YoungDiagram.ofPartition ν))) := by
    refine (Finset.sum_subset hS₁_sub fun ν hν₀ hν₁ ↦ ?_).symm
    have hnot : ¬ (YoungDiagram.ofPartition ν).colLen 0 ≤ N := fun hle ↦
      hν₁ (Finset.mem_filter.mpr ⟨hν₀, hle⟩)
    rw [diagramSchurPoly_eq_zero_of_lt_colLen (Nat.lt_of_not_le hnot), map_zero, mul_zero,
      mul_zero]
  have hS₁_eq : S₁.image (fun ν ↦ (weightOfShape N (YoungDiagram.ofPartition ν)).shift l.detShift) =
      l.borderStrips r := by
    ext μ
    simp only [Finset.mem_image, S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and,
      DominantWeight.mem_borderStrips, DominantWeight.isBorderStrip_iff_exists_isRimHook]
    constructor
    · rintro ⟨ν, ⟨hrim, hcol⟩, rfl⟩
      exact ⟨YoungDiagram.ofPartition ν, hcol, hrim, YoungDiagram.card_ofPartition ν, rfl⟩
    · rintro ⟨ν, hcol, hrim, hcard, rfl⟩
      refine ⟨ν.toPartition hcard, ?_, ?_⟩
      · rw [YoungDiagram.ofPartition_toPartition]; exact ⟨hrim, hcol⟩
      · rw [YoungDiagram.ofPartition_toPartition]
  have hinj : Set.InjOn
      (fun ν : (l.detShiftShape.card + r).Partition ↦
        (weightOfShape N (YoungDiagram.ofPartition ν)).shift l.detShift) S₁ := by
    intro ν₁ hν₁ ν₂ hν₂ heq
    have hcol₁ : (YoungDiagram.ofPartition ν₁).colLen 0 ≤ N := (Finset.mem_filter.mp hν₁).2
    have hcol₂ : (YoungDiagram.ofPartition ν₂).colLen 0 ≤ N := (Finset.mem_filter.mp hν₂).2
    have hw : weightOfShape N (YoungDiagram.ofPartition ν₁) =
        weightOfShape N (YoungDiagram.ofPartition ν₂) := by
      have := congrArg (fun κ : DominantWeight N ↦ κ.shift (-l.detShift)) heq
      simpa [DominantWeight.shift_shift] using this
    have hs := congrArg DominantWeight.shape hw
    rw [shape_weightOfShape hcol₁, shape_weightOfShape hcol₂] at hs
    exact YoungDiagram.ofPartition_injective hs
  calc MvPolynomial.eval (fun j ↦ (t j : ℂ)) (MvPolynomial.psum (Fin N) ℂ r) *
        ((((∏ i, t i) ^ l.detShift : ℂˣ) : ℂ) *
          MvPolynomial.eval (fun j ↦ (t j : ℂ)) (diagramSchurPoly N ℂ l.detShiftShape))
      = (((∏ i, t i) ^ l.detShift : ℂˣ) : ℂ) *
          (MvPolynomial.eval (fun j ↦ (t j : ℂ)) (MvPolynomial.psum (Fin N) ℂ r) *
            MvPolynomial.eval (fun j ↦ (t j : ℂ)) (diagramSchurPoly N ℂ l.detShiftShape)) := by
        ring
    _ = (((∏ i, t i) ^ l.detShift : ℂˣ) : ℂ) *
          ∑ ν ∈ S₀, MvPolynomial.eval (fun j ↦ (t j : ℂ))
            ((-1) ^ (YoungDiagram.ofPartition ν).rimHookHeight l.detShiftShape *
              diagramSchurPoly N ℂ (YoungDiagram.ofPartition ν)) := by
        rw [hmn]
    _ = ∑ ν ∈ S₀, ((-1 : ℂ) ^ (YoungDiagram.ofPartition ν).rimHookHeight l.detShiftShape) *
          ((((∏ i, t i) ^ l.detShift : ℂˣ) : ℂ) *
            MvPolynomial.eval (fun j ↦ (t j : ℂ))
              (diagramSchurPoly N ℂ (YoungDiagram.ofPartition ν))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        simp only [map_mul, map_pow, map_neg, map_one]; ring
    _ = ∑ ν ∈ S₁, ((-1 : ℂ) ^ (YoungDiagram.ofPartition ν).rimHookHeight l.detShiftShape) *
          ((((∏ i, t i) ^ l.detShift : ℂˣ) : ℂ) *
            MvPolynomial.eval (fun j ↦ (t j : ℂ))
              (diagramSchurPoly N ℂ (YoungDiagram.ofPartition ν))) := hsum_drop
    _ = ∑ ν ∈ S₁,
          ((-1 : ℂ) ^ ((weightOfShape N (YoungDiagram.ofPartition ν)).shift
              l.detShift).borderStripHeight l) *
            unitaryWeylChar N ((weightOfShape N (YoungDiagram.ofPartition ν)).shift l.detShift)
              (unitaryTorusHom (Fin N) z) := by
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        have hcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ N := (Finset.mem_filter.mp hν).2
        rw [DominantWeight.borderStripHeight_shift_weightOfShape l hcol,
          hdiag ((weightOfShape N (YoungDiagram.ofPartition ν)).shift l.detShift),
          char_rationalWeylRep_shift_weightOfShape_diagonal ℂ N hcol]
    _ = ∑ μ ∈ l.borderStrips r,
          ((-1 : ℂ) ^ μ.borderStripHeight l) *
            unitaryWeylChar N μ (unitaryTorusHom (Fin N) z) := by
        rw [← hS₁_eq, Finset.sum_image hinj]

/-- **Rational Pieri rule for $U(N)$ ($r = 1$)**:
$$\mathrm{tr}(U)\,\chi_\lambda(U) = \sum_{\mu \gtrdot \lambda} \chi_\mu(U).$$ -/
theorem trace_mul_unitaryWeylChar (N : ℕ) (l : DominantWeight N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (U : _root_.Matrix (Fin N) (Fin N) ℂ).trace * unitaryWeylChar N l U =
      ∑ μ ∈ l.upperCovers, unitaryWeylChar N μ U := by
  have h := trace_pow_mul_unitaryWeylChar (r := 1) Nat.zero_lt_one l U
  rw [pow_one, DominantWeight.borderStrips_one] at h
  refine h.trans (Finset.sum_congr rfl fun μ hμ ↦ ?_)
  rw [DominantWeight.borderStripHeight_eq_zero_of_covers
    (DominantWeight.mem_upperCovers.mp hμ), pow_zero, one_mul]

/-- **Dual rational Pieri rule for $U(N)$**:
$$\mathrm{tr}(U^{-1})\,\chi_\lambda(U) = \sum_{\mu \lessdot \lambda} \chi_\mu(U).$$ -/
theorem trace_inv_mul_unitaryWeylChar (N : ℕ) (l : DominantWeight N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : _root_.Matrix (Fin N) (Fin N) ℂ).trace *
        unitaryWeylChar N l U =
      ∑ μ ∈ l.lowerCovers, unitaryWeylChar N μ U := by
  have h := trace_mul_unitaryWeylChar N l.dual U⁻¹
  rw [unitaryWeylChar_dual, inv_inv] at h
  rw [h, DominantWeight.lowerCovers_def, Finset.sum_image]
  · refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [unitaryWeylChar_dual]
  · intro ν₁ _ ν₂ _ hdual
    have := congrArg DominantWeight.dual hdual
    simpa only [DominantWeight.dual_dual] using this

/-- **Branching dimension identity for upper covers**: $N \cdot d(\lambda) =
\sum_{\mu \gtrdot \lambda} d(\mu)$. -/
theorem mul_weylDimension_eq_sum_upperCovers (N : ℕ) (l : DominantWeight N) :
    N * weylDimension l = ∑ μ ∈ l.upperCovers, weylDimension μ := by
  have hchar : ∀ κ : DominantWeight N, unitaryWeylChar N κ 1 = (weylDimension κ : ℂ) := fun κ ↦ by
    rw [unitaryWeylChar_apply, map_one, Representation.char_one, finrank_rationalWeylFDRep]
  have h := trace_mul_unitaryWeylChar N l 1
  simp only [Submonoid.coe_one, _root_.Matrix.trace_one, Fintype.card_fin, hchar] at h
  exact_mod_cast h

/-- **Branching dimension identity for lower covers**: $N \cdot d(\lambda) =
\sum_{\mu \lessdot \lambda} d(\mu)$. -/
theorem mul_weylDimension_eq_sum_lowerCovers (N : ℕ) (l : DominantWeight N) :
    N * weylDimension l = ∑ μ ∈ l.lowerCovers, weylDimension μ := by
  rw [← weylDimension_dual l, mul_weylDimension_eq_sum_upperCovers N l.dual,
    DominantWeight.lowerCovers_def, Finset.sum_image]
  · exact Finset.sum_congr rfl fun ν _ ↦ (weylDimension_dual ν).symm
  · intro ν₁ _ ν₂ _ hdual
    have := congrArg DominantWeight.dual hdual
    simpa only [DominantWeight.dual_dual] using this

end PieriRules

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Rank-$2$ dominant weight constructor `(a, b)` for `b ≤ a`. -/
@[expose]
def domWeightTwo (a b : ℤ) (hab : b ≤ a) : DominantWeight 2 :=
  ⟨![a, b], Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i; exact hab⟩

/-- Definitional unfolding of `TauCeti.domWeightTwo`. -/
theorem domWeightTwo_def (a b : ℤ) (hab : b ≤ a) :
    domWeightTwo a b hab =
      ⟨![a, b], Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i; exact hab⟩ :=
  rfl

/-- First coordinate of `TauCeti.domWeightTwo`. -/
@[simp]
theorem domWeightTwo_zero (a b : ℤ) (hab : b ≤ a) : (domWeightTwo a b hab).val 0 = a := rfl

/-- Second coordinate of `TauCeti.domWeightTwo`. -/
@[simp]
theorem domWeightTwo_one (a b : ℤ) (hab : b ≤ a) : (domWeightTwo a b hab).val 1 = b := rfl

/-- Positive and negative witnesses for `TauCeti.DominantWeight.Covers` on `DominantWeight 2`:
`(1, 0)` covers `(0, 0)`, whereas `(0, 0)` does not cover `(0, 0)`. -/
theorem dominantWeight_covers_witness_pos_neg :
    (domWeightTwo 1 0 (by omega)).Covers (domWeightTwo 0 0 (by omega)) ∧
      ¬ (domWeightTwo 0 0 (by omega)).Covers (domWeightTwo 0 0 (by omega)) := by
  constructor
  · refine ⟨0, by decide, fun j hj ↦ ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · simp
  · rintro ⟨i, hi, -⟩
    fin_cases i <;> simp at hi

/-- Positive and negative witnesses for `TauCeti.DominantWeight.Adjacent` on `DominantWeight 2`:
the distinct weights `(1, 0)` and `(2, -1)` are adjacent via the common upper cover `(2, 0)`,
whereas `(0, 0)` and `(2, 0)` are not adjacent. -/
theorem dominantWeight_adjacent_witness_pos_neg :
    (domWeightTwo 1 0 (by omega)).Adjacent (domWeightTwo 2 (-1) (by omega)) ∧
      ¬ (domWeightTwo 0 0 (by omega)).Adjacent (domWeightTwo 2 0 (by omega)) := by
  constructor
  · refine ⟨domWeightTwo 2 0 (by omega), ⟨0, by decide, fun j hj ↦ ?_⟩,
      ⟨1, by decide, fun j hj ↦ ?_⟩⟩
    · fin_cases j
      · exact absurd rfl hj
      · simp
    · fin_cases j
      · simp
      · exact absurd rfl hj
  · rintro ⟨ν, ⟨i, hi, hne⟩, ⟨j, hj, hjne⟩⟩
    have hsum1 : ν.val 0 + ν.val 1 = 1 := by
      fin_cases i
      · have h1 := hne 1 (by decide)
        change ν.val 0 = 0 + 1 at hi
        change ν.val 1 = 0 at h1
        omega
      · have h0 := hne 0 (by decide)
        change ν.val 1 = 0 + 1 at hi
        change ν.val 0 = 0 at h0
        omega
    have hsum2 : ν.val 0 + ν.val 1 = 3 := by
      fin_cases j
      · have h1 := hjne 1 (by decide)
        change ν.val 0 = 2 + 1 at hj
        change ν.val 1 = 0 at h1
        omega
      · have h0 := hjne 0 (by decide)
        change ν.val 1 = 0 + 1 at hj
        change ν.val 0 = 2 at h0
        omega
    omega

/-- Sharpness witness for `TauCeti.DominantWeight.adjacent_refl`: at $N = 0$, no pair of dominant
weights is adjacent. -/
theorem dominantWeight_not_adjacent_zero (μ l : DominantWeight 0) : ¬ μ.Adjacent l := by
  rintro ⟨_, ⟨i, -⟩, -⟩
  exact i.elim0

/-- Positive and negative witnesses for `TauCeti.DominantWeight.IsBorderStrip` on
`DominantWeight 2`: `(1, 1)` is a size-`2` border strip of height `1` over `(0, 0)`, whereas
`(2, 2)` is not a border strip over `(0, 0)` (having a $2 \times 2$ block). -/
theorem dominantWeight_isBorderStrip_witness_pos_neg :
    ((domWeightTwo 1 1 (by omega)).IsBorderStrip (domWeightTwo 0 0 (by omega)) 2 ∧
        (domWeightTwo 1 1 (by omega)).borderStripHeight (domWeightTwo 0 0 (by omega)) = 1) ∧
      ¬ (domWeightTwo 2 2 (by omega)).IsBorderStrip (domWeightTwo 0 0 (by omega)) 4 := by
  let l0 := domWeightTwo 0 0 (by omega)
  let μ11 := domWeightTwo 1 1 (by omega)
  let μ22 := domWeightTwo 2 2 (by omega)
  have hdet0 : l0.detShift = 0 := by rw [DominantWeight.detShift_succ]; rfl
  have hbot : ∀ k : ℕ, (⊥ : YoungDiagram).rowLen k = 0 := fun k ↦
    Nat.eq_zero_of_not_pos fun hp ↦
      YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr hp)
  have hshape0 : l0.detShiftShape = ⊥ := by
    apply YoungDiagram.rowLen_injective; funext i
    rw [hbot]
    by_cases hi : i < 2
    · have h := DominantWeight.rowLen_detShiftShape l0 ⟨i, hi⟩
      rw [hdet0] at h
      have h0 : l0.val ⟨i, hi⟩ = 0 := by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      rw [h, h0]; simp
    · exact DominantWeight.rowLen_detShiftShape_eq_zero_of_le l0 (by omega)
  have hpoly11 : (μ11.shift (-l0.detShift)).IsPolynomial :=
    (DominantWeight.isPolynomial_def _).mpr fun i ↦ by
      rw [DominantWeight.shift_apply, hdet0]; fin_cases i <;> decide
  have hrow11 : ∀ i : ℕ, (μ11.shift (-l0.detShift)).shape.rowLen i = if i < 2 then 1 else 0 := by
    intro i; by_cases hi : i < 2
    · rw [ite_eq_left hi, hdet0, neg_zero, DominantWeight.shift_zero]
      have h := DominantWeight.rowLen_shape μ11 ⟨i, hi⟩
      have h1 : μ11.val ⟨i, hi⟩ = 1 := by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      rw [h1] at h
      norm_num at h
      exact h
    · rw [ite_eq_right hi, DominantWeight.rowLen_shape_eq_zero_of_le _ (Nat.not_lt.mp hi)]
  have hrim11 : (μ11.shift (-l0.detShift)).shape.IsRimHook l0.detShiftShape := by
    rw [hshape0]
    refine ⟨bot_le, fun hbot' ↦ ?_, ⟨fun x hx y hy z hz ↦ ?_⟩, fun i _ hi₁ ↦ ?_⟩
    · have := congrArg (fun d : YoungDiagram ↦ d.rowLen 0) hbot'
      rw [hrow11 0] at this; simp at this
    · simp only [Set.mem_ofPred_eq, hrow11, hbot] at hx hy hz ⊢
      have hxz : x ≤ z := hz.1
      have hzy : z ≤ y := hz.2
      split_ifs at hx hy ⊢ <;> omega
    · rw [hrow11 (i + 1), hbot] at hi₁ ⊢
      split_ifs at hi₁ ⊢ <;> omega
  refine ⟨⟨⟨hpoly11, hrim11, ?_⟩, ?_⟩, ?_⟩
  · have hc0 : l0.detShiftShape.card = 0 := by rw [hshape0]; simp
    have hc11 : (μ11.shift (-l0.detShift)).shape.card = 2 := by
      rw [YoungDiagram.card_eq_sum_range_rowLen _ (DominantWeight.colLen_zero_shape_le _),
        Finset.sum_range_succ, Finset.sum_range_one, hrow11 0, hrow11 1]
      decide
    rw [hc0, hc11]
  · have hrows : (μ11.shift (-l0.detShift)).shape.rimHookRows l0.detShiftShape =
        Finset.Icc 0 1 := by
      ext i
      rw [YoungDiagram.mem_rimHookRows, hshape0, hrow11 i, hbot, Finset.mem_Icc]
      split_ifs with hi <;> omega
    rw [DominantWeight.borderStripHeight_def, YoungDiagram.rimHookHeight_eq_sub hrows]
  · rintro ⟨-, hrim, -⟩
    have hrow22 : ∀ i : ℕ, (μ22.shift (-l0.detShift)).shape.rowLen i =
        if i < 2 then 2 else 0 := fun i ↦ by
      by_cases hi : i < 2
      · rw [ite_eq_left hi, hdet0, neg_zero, DominantWeight.shift_zero]
        have h := DominantWeight.rowLen_shape μ22 ⟨i, hi⟩
        have h2 : μ22.val ⟨i, hi⟩ = 2 := by
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> rfl
        rw [h2] at h
        norm_num at h
        exact h
      · rw [ite_eq_right hi, DominantWeight.rowLen_shape_eq_zero_of_le _ (Nat.not_lt.mp hi)]
    rw [hshape0] at hrim
    have h0 : (⊥ : YoungDiagram).rowLen 0 < (μ22.shift (-l0.detShift)).shape.rowLen 0 := by
      rw [hbot, hrow22 0]; simp
    have h1 : (⊥ : YoungDiagram).rowLen 1 < (μ22.shift (-l0.detShift)).shape.rowLen 1 := by
      rw [hbot, hrow22 1]; simp
    have hs := hrim.rowLen_succ 0 h0 h1
    rw [hrow22 1, hbot] at hs; simp at hs

/-- Non-vacuity witness for $U(2)$ character orthogonality: `stdWeightTwo` has $L^2$ norm `1` and is
orthogonal to the trivial weight `0`. -/
theorem unitaryWeylChar_two_orthogonality_witness :
    (∫ U, unitaryWeylChar 2 stdWeightTwo U⁻¹ * unitaryWeylChar 2 stdWeightTwo U
        ∂haarProb (Matrix.unitaryGroup (Fin 2) ℂ) = 1) ∧
      (∫ U, unitaryWeylChar 2 (domWeightTwo 0 0 (by omega)) U⁻¹ *
          unitaryWeylChar 2 stdWeightTwo U
          ∂haarProb (Matrix.unitaryGroup (Fin 2) ℂ) = 0) := by
  refine ⟨by rw [integral_haarProb_unitaryWeylChar_mul_inv, ite_eq_left rfl], ?_⟩
  rw [integral_haarProb_unitaryWeylChar_mul_inv, ite_eq_right]
  intro h
  have h0 := congrArg (fun l : DominantWeight 2 ↦ l.val 0) h
  revert h0; decide

/-- Non-vacuity witness for the $U(2)$ Pieri dimension identity at `stdWeightTwo`:
$2 \cdot d(1, 0) = 4 = d(2, 0) + d(1, 1)$. -/
theorem weylDimension_two_pieri_witness :
    2 * weylDimension stdWeightTwo = 4 ∧
      (∑ μ ∈ stdWeightTwo.upperCovers, weylDimension μ) = 4 := by
  have hd : weylDimension stdWeightTwo = 2 := by
    have hz := weylDimension_fin_two stdWeightTwo
    simp only [stdWeightTwo_zero, stdWeightTwo_one] at hz
    omega
  refine ⟨by rw [hd], ?_⟩
  rw [← mul_weylDimension_eq_sum_upperCovers 2 stdWeightTwo, hd]

end Witnesses

end TauCeti
