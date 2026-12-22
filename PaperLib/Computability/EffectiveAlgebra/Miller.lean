/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.EffectiveAlgebra.ResiduallyFinite
public import PaperLib.GroupTheory.Presentation.FinitelyPresented.Extension

import PaperLib.GroupTheory.Presentation.BooneNovikov
import TauCeti.GroupTheory.FreeGroup.ResiduallyP

/-!
# Miller's Finitely Presented Residually Finite Group with Unsolvable Conjugacy Problem

This module constructs **Miller's group** `Group.MillerGroup m k R₀` attached to any finite
presentation `⟨Fin m | Set.range R₀⟩` (`R₀ : Fin k → FreeGroup (Fin m)`), establishes its
effective residual finiteness and conjugacy reduction, and deduces Miller's theorem unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

$$
  H(R_0) = F(\mathrm{Fin}\, m \sqcup \mathbf{1}) \rtimes
    F(\mathrm{Fin}\, m \sqcup \mathrm{Fin}\, k),
$$

in which each generator $a_i$ conjugates $q_r \mapsto q_i q_r q_i^{-1}$ while fixing $d$, and each
relator generator $b_j$ fixes $q_r$ while sending $d \mapsto d \cdot q(R_0(j))$.

Because both semidirect factors are finitely generated free groups (hence finitely presented and
residually finite), `Group.MillerGroup m k R₀` is automatically finitely presented and residually
finite (via `Group.ResiduallyFinite.semidirectProduct`), hence `Group.IsEFRFPlus`, recursively
presented, and of solvable word problem. Yet conjugacy between $d$ and $d \cdot q(w)$ reduces
exactly to triviality of $w$ in `PresentedGroup (Set.range R₀)`. Specializing to a finite
presentation with unsolvable word problem yields a finitely presented residually finite group with
solvable word problem and unsolvable conjugacy problem, while the empty presentation yields
`Multiplicative ℤ` as a sharpness benchmark.

## Main definitions

* `Group.millerD`: distinguished generator `d = FreeGroup.of (Sum.inr ())` in the normal factor.
* `Group.millerGenAut`, `Group.millerRelAut`, `Group.millerAct`: generator conjugation
  automorphisms, relator automorphisms, and the resulting semidirect action.
* `Group.MillerGroup`: Miller's split-extension group
  `FreeGroup (Fin m ⊕ Unit) ⋊[millerAct m k R₀] FreeGroup (Fin m ⊕ Fin k)`.
* `Group.instNontrivialMillerGroup`, `Group.instResiduallyFiniteMillerGroup`: nontriviality and
  residual finiteness instances for `Group.MillerGroup m k R₀`.
* `Group.millerGroupEmptyMulEquiv`: canonical isomorphism `Group.MillerGroup 0 0 Fin.elim0 ≃*
  Multiplicative ℤ` on the empty presentation.

## Main results

* `Group.isEFRFPlus_millerGroup`, `Group.isRecursivelyPresented_millerGroup`,
  `Group.hasSolvableWordProblem_millerGroup`: effective residual finiteness, recursive
  presentability, and solvable word problem for every Miller group.
* `Group.isConj_millerD_iff`: Miller's conjugacy reduction lemma equating conjugacy of
  `inl (millerD m)` and `inl (millerD m * FreeGroup.map Sum.inl w)` with
  `PresentedGroup.mk R w = 1`.
* `Group.not_hasSolvableConjugacyProblem_millerGroup`: unsolvability of the conjugacy problem when
  `PresentedGroup R` has unsolvable word problem.
* `Group.exists_isFinitelyPresented_isEFRFPlus_solvableWP_unsolvableCP`,
  `Group.exists_isFinitelyPresented_residuallyFinite_solvableWP_unsolvableCP`: Miller's theorem in
  `Group.IsEFRFPlus` and residually finite forms.
* `Group.hasSolvableConjugacyProblem_millerGroup_empty`: solvability of the conjugacy problem on
  the empty presentation `⟨∅ | ∅⟩`.

## References

* C. F. Miller III, *On Group-Theoretic Decision Problems and Their Classification*, Annals of
  Mathematics Studies 68, Princeton University Press (1971), Theorem 9, p. 31.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer-Verlag (1977), Ch. IV,
  ISBN 3-540-07642-5.
* Alex Bishop, Eduard Schesler, *A branch group with unsolvable conjugacy problem*,
  arXiv:2509.12161 (2025) (source licensed under CC BY 4.0).

## Tags

group theory, Miller group, residual finiteness, conjugacy problem, word problem, semidirect product
-/

public section

namespace Group

/-! ### 1. Definition and Basic API of Miller's Semidirect Product -/

/-- Distinguished free generator `d = FreeGroup.of (Sum.inr ())` in the normal factor
`FreeGroup (Fin m ⊕ Unit)` of Miller's group. -/
@[expose] def millerD (m : ℕ) : FreeGroup (Fin m ⊕ Unit) :=
  FreeGroup.of (Sum.inr ())

/-- Definitional unfolding of `Group.millerD`. -/
theorem millerD_def (m : ℕ) :
    millerD m = FreeGroup.of (Sum.inr () : Fin m ⊕ Unit) := rfl

/-- Automorphism of `FreeGroup (Fin m ⊕ Unit)` conjugating each `FreeGroup.of (Sum.inl r)` by
`FreeGroup.of (Sum.inl i)` while fixing `millerD m`. -/
@[expose] def millerGenAut (m : ℕ) (i : Fin m) : MulAut (FreeGroup (Fin m ⊕ Unit)) where
  toFun := FreeGroup.lift (Sum.elim
    (fun r ↦ FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inl r) * (FreeGroup.of (Sum.inl i))⁻¹)
    (fun u ↦ FreeGroup.of (Sum.inr u)))
  invFun := FreeGroup.lift (Sum.elim
    (fun r ↦ (FreeGroup.of (Sum.inl i))⁻¹ * FreeGroup.of (Sum.inl r) * FreeGroup.of (Sum.inl i))
    (fun u ↦ FreeGroup.of (Sum.inr u)))
  left_inv x := by
    change (FreeGroup.lift _).comp (FreeGroup.lift _) x = MonoidHom.id _ x
    congr 1
    ext (r | u)
    · simp; group
    · simp
  right_inv x := by
    change (FreeGroup.lift _).comp (FreeGroup.lift _) x = MonoidHom.id _ x
    congr 1
    ext (r | u)
    · simp; group
    · simp
  map_mul' := map_mul _

/-- Action of `millerGenAut m i` on `FreeGroup.of (Sum.inl r)`. -/
@[simp, grind =] theorem millerGenAut_of_inl (m : ℕ) (i r : Fin m) :
    millerGenAut m i (FreeGroup.of (Sum.inl r)) =
      FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inl r) * (FreeGroup.of (Sum.inl i))⁻¹ := by
  simp [millerGenAut]

/-- Action of `millerGenAut m i` on `millerD m`. -/
@[simp, grind =] theorem millerGenAut_millerD (m : ℕ) (i : Fin m) :
    millerGenAut m i (millerD m) = millerD m := by
  simp [millerGenAut, millerD]

/-- Action of `(millerGenAut m i).symm` on `FreeGroup.of (Sum.inl r)`. -/
@[simp, grind =] theorem millerGenAut_symm_of_inl (m : ℕ) (i r : Fin m) :
    (millerGenAut m i).symm (FreeGroup.of (Sum.inl r)) =
      (FreeGroup.of (Sum.inl i))⁻¹ * FreeGroup.of (Sum.inl r) * FreeGroup.of (Sum.inl i) := by
  change (millerGenAut m i)⁻¹ (FreeGroup.of (Sum.inl r)) = _
  simp [millerGenAut]

/-- Action of `(millerGenAut m i).symm` on `millerD m`. -/
@[simp, grind =] theorem millerGenAut_symm_millerD (m : ℕ) (i : Fin m) :
    (millerGenAut m i).symm (millerD m) = millerD m := by
  change (millerGenAut m i)⁻¹ (millerD m) = _
  simp [millerGenAut, millerD]

private lemma freeGroup_lift_sumElim_of_inl_map_inl {m : ℕ}
    (z : FreeGroup (Fin m ⊕ Unit)) (w : FreeGroup (Fin m)) :
    FreeGroup.lift (Sum.elim (fun r ↦ FreeGroup.of (Sum.inl r)) (fun _ : Unit ↦ z))
        (FreeGroup.map Sum.inl w) = FreeGroup.map Sum.inl w := by
  have hc : (FreeGroup.lift (Sum.elim (fun r ↦ FreeGroup.of (Sum.inl r))
      (fun _ : Unit ↦ z))).comp (FreeGroup.map Sum.inl) = FreeGroup.map Sum.inl := by
    ext r; simp
  exact DFunLike.congr_fun hc w

/-- Automorphism of `FreeGroup (Fin m ⊕ Unit)` fixing each `FreeGroup.of (Sum.inl r)` while
sending `millerD m ↦ millerD m * FreeGroup.map Sum.inl (R₀ j)`. -/
@[expose] def millerRelAut (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m)) (j : Fin k) :
    MulAut (FreeGroup (Fin m ⊕ Unit)) :=
  let toH : FreeGroup (Fin m ⊕ Unit) →* FreeGroup (Fin m ⊕ Unit) :=
    FreeGroup.lift (Sum.elim (fun r ↦ FreeGroup.of (Sum.inl r))
      (fun _ ↦ millerD m * FreeGroup.map Sum.inl (R₀ j)))
  let invH : FreeGroup (Fin m ⊕ Unit) →* FreeGroup (Fin m ⊕ Unit) :=
    FreeGroup.lift (Sum.elim (fun r ↦ FreeGroup.of (Sum.inl r))
      (fun _ ↦ millerD m * (FreeGroup.map Sum.inl (R₀ j))⁻¹))
  { toFun := toH
    invFun := invH
    left_inv := fun x ↦ by
      change invH.comp toH x = MonoidHom.id _ x
      congr 1
      ext (r | u)
      · simp [toH, invH]
      · simp only [MonoidHom.comp_apply, toH, FreeGroup.lift_apply_of, Sum.elim_inr,
          map_mul, MonoidHom.id_apply]
        dsimp only [invH]
        rw [freeGroup_lift_sumElim_of_inl_map_inl]
        simp [millerD]
    right_inv := fun x ↦ by
      change toH.comp invH x = MonoidHom.id _ x
      congr 1
      ext (r | u)
      · simp [toH, invH]
      · simp only [MonoidHom.comp_apply, invH, FreeGroup.lift_apply_of, Sum.elim_inr,
          map_mul, map_inv, MonoidHom.id_apply]
        dsimp only [toH]
        rw [freeGroup_lift_sumElim_of_inl_map_inl]
        simp [millerD]
    map_mul' := map_mul toH }

/-- Action of `millerRelAut m k R₀ j` on `FreeGroup.of (Sum.inl r)`. -/
@[simp, grind =] theorem millerRelAut_of_inl (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m))
    (j : Fin k) (r : Fin m) :
    millerRelAut m k R₀ j (FreeGroup.of (Sum.inl r)) = FreeGroup.of (Sum.inl r) := by
  simp [millerRelAut]

/-- Action of `millerRelAut m k R₀ j` on `millerD m`. -/
@[simp, grind =] theorem millerRelAut_millerD (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m))
    (j : Fin k) :
    millerRelAut m k R₀ j (millerD m) = millerD m * FreeGroup.map Sum.inl (R₀ j) := by
  simp [millerRelAut, millerD]

/-- Action of `(millerRelAut m k R₀ j).symm` on `FreeGroup.of (Sum.inl r)`. -/
@[simp, grind =] theorem millerRelAut_symm_of_inl (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m))
    (j : Fin k) (r : Fin m) :
    (millerRelAut m k R₀ j).symm (FreeGroup.of (Sum.inl r)) = FreeGroup.of (Sum.inl r) := by
  change (millerRelAut m k R₀ j)⁻¹ (FreeGroup.of (Sum.inl r)) = _
  simp [millerRelAut]

/-- Action of `(millerRelAut m k R₀ j).symm` on `millerD m`. -/
@[simp, grind =] theorem millerRelAut_symm_millerD (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m))
    (j : Fin k) :
    (millerRelAut m k R₀ j).symm (millerD m) = millerD m * (FreeGroup.map Sum.inl (R₀ j))⁻¹ := by
  change (millerRelAut m k R₀ j)⁻¹ (millerD m) = _
  simp [millerRelAut, millerD]

/-- Action homomorphism `FreeGroup (Fin m ⊕ Fin k) →* MulAut (FreeGroup (Fin m ⊕ Unit))`
defining Miller's semidirect product. -/
@[expose] def millerAct (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m)) :
    FreeGroup (Fin m ⊕ Fin k) →* MulAut (FreeGroup (Fin m ⊕ Unit)) :=
  FreeGroup.lift (Sum.elim (millerGenAut m) (millerRelAut m k R₀))

/-- Definitional unfolding of `Group.millerAct`. -/
theorem millerAct_def (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m)) :
    millerAct m k R₀ = FreeGroup.lift (Sum.elim (millerGenAut m) (millerRelAut m k R₀)) := rfl

/-- `millerAct` on `FreeGroup.of (Sum.inl i)` equals `millerGenAut m i`. -/
@[simp, grind =] theorem millerAct_of_inl (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m)) (i : Fin m) :
    millerAct m k R₀ (FreeGroup.of (Sum.inl i)) = millerGenAut m i := by
  simp [millerAct_def]

/-- `millerAct` on `FreeGroup.of (Sum.inr j)` equals `millerRelAut m k R₀ j`. -/
@[simp, grind =] theorem millerAct_of_inr (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m)) (j : Fin k) :
    millerAct m k R₀ (FreeGroup.of (Sum.inr j)) = millerRelAut m k R₀ j := by
  simp [millerAct_def]

private def millerEraseB (m k : ℕ) : FreeGroup (Fin m ⊕ Fin k) →* FreeGroup (Fin m) :=
  FreeGroup.lift (Sum.elim FreeGroup.of (fun _ ↦ 1))

private lemma millerGenAut_map_inl (m : ℕ) (i : Fin m) (w : FreeGroup (Fin m)) :
    millerGenAut m i (FreeGroup.map Sum.inl w) =
      FreeGroup.map Sum.inl (FreeGroup.of i * w * (FreeGroup.of i)⁻¹) := by
  have hc : (millerGenAut m i).toMonoidHom.comp (FreeGroup.map Sum.inl) =
      (FreeGroup.map Sum.inl).comp (MulAut.conj (FreeGroup.of i)).toMonoidHom := by
    apply FreeGroup.ext_hom
    intro r
    simp [MulAut.conj_apply]
  exact DFunLike.congr_fun hc w

private lemma millerGenAut_symm_map_inl (m : ℕ) (i : Fin m) (w : FreeGroup (Fin m)) :
    (millerGenAut m i).symm (FreeGroup.map Sum.inl w) =
      FreeGroup.map Sum.inl ((FreeGroup.of i)⁻¹ * w * FreeGroup.of i) := by
  apply (millerGenAut m i).injective
  rw [MulEquiv.apply_symm_apply, millerGenAut_map_inl]
  congr 1
  group

private lemma millerRelAut_map_inl (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m))
    (j : Fin k) (w : FreeGroup (Fin m)) :
    millerRelAut m k R₀ j (FreeGroup.map Sum.inl w) = FreeGroup.map Sum.inl w := by
  have hc : (millerRelAut m k R₀ j).toMonoidHom.comp (FreeGroup.map Sum.inl) =
      FreeGroup.map Sum.inl := by
    ext r; simp
  exact DFunLike.congr_fun hc w

private lemma millerRelAut_symm_map_inl (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m))
    (j : Fin k) (w : FreeGroup (Fin m)) :
    (millerRelAut m k R₀ j).symm (FreeGroup.map Sum.inl w) = FreeGroup.map Sum.inl w := by
  apply (millerRelAut m k R₀ j).injective
  rw [MulEquiv.apply_symm_apply, millerRelAut_map_inl]

private lemma millerAct_map_inl_eq (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m))
    (y : FreeGroup (Fin m ⊕ Fin k)) (u : FreeGroup (Fin m)) :
    millerAct m k R₀ y (FreeGroup.map Sum.inl u) =
      FreeGroup.map Sum.inl (millerEraseB m k y * u * (millerEraseB m k y)⁻¹) := by
  induction y using FreeGroup.induction_on generalizing u with
  | one => simp
  | of a =>
    rcases a with i | j
    · simp [millerEraseB, millerGenAut_map_inl]
    · simp [millerEraseB, millerRelAut_map_inl]
  | inv_of a _ =>
    rcases a with i | j
    · simp [millerEraseB, millerGenAut_symm_map_inl]
    · simp [millerEraseB, millerRelAut_symm_map_inl]
  | mul y₁ y₂ ih₁ ih₂ =>
    rw [map_mul, MulAut.mul_apply, ih₂ u, ih₁ (millerEraseB m k y₂ * u * (millerEraseB m k y₂)⁻¹),
      map_mul (millerEraseB m k)]
    congr 1
    group

private lemma millerAct_map_inl_millerD (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m))
    (v : FreeGroup (Fin m)) :
    millerAct m k R₀ (FreeGroup.map Sum.inl v) (millerD m) = millerD m := by
  refine FreeGroup.induction_on v (by simp) (fun i ↦ by simp) (fun i _ ↦ ?_)
    (fun v₁ v₂ ih₁ ih₂ ↦ ?_)
  · rw [map_inv, map_inv, FreeGroup.map.of, MulAut.inv_apply, millerAct_of_inl]
    change (millerGenAut m i)⁻¹ (millerD m) = millerD m
    exact millerGenAut_symm_millerD m i
  · simp only [map_mul, MulAut.mul_apply, ih₂, ih₁]

/-- **Miller's Group** (`Miller 1971, Theorem 9 on p. 31`) attached to the finite presentation
`⟨Fin m | Set.range R₀⟩`: the split extension
`FreeGroup (Fin m ⊕ Unit) ⋊[millerAct m k R₀] FreeGroup (Fin m ⊕ Fin k)`. -/
abbrev MillerGroup (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m)) : Type :=
  FreeGroup (Fin m ⊕ Unit) ⋊[millerAct m k R₀] FreeGroup (Fin m ⊕ Fin k)

/-- Every Miller group `Group.MillerGroup m k R₀` is nontrivial (witnessed by `millerD m`). -/
instance instNontrivialMillerGroup (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m)) :
    Nontrivial (MillerGroup m k R₀) :=
  ⟨⟨SemidirectProduct.inl (millerD m), 1, fun h ↦
    FreeGroup.of_ne_one (a := (Sum.inr () : Fin m ⊕ Unit))
      (by simpa [millerD] using congrArg SemidirectProduct.left h)⟩⟩

/-- Every Miller group `Group.MillerGroup m k R₀` is residually finite (by
`Group.ResiduallyFinite.semidirectProduct` and residual finiteness of free groups). -/
instance instResiduallyFiniteMillerGroup (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m)) :
    Group.ResiduallyFinite (MillerGroup m k R₀) :=
  Group.ResiduallyFinite.semidirectProduct (millerAct m k R₀)

/-! ### 2. Effective Residual Finiteness, Word Problem, and Conjugacy Reduction -/

/-- Every Miller group `Group.MillerGroup m k R₀` is `Group.IsEFRFPlus`. -/
theorem isEFRFPlus_millerGroup (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m)) :
    IsEFRFPlus (MillerGroup m k R₀) :=
  isEFRFPlus_of_isFinitelyPresented_of_residuallyFinite (MillerGroup m k R₀)

/-- Every Miller group `Group.MillerGroup m k R₀` is recursively presented. -/
theorem isRecursivelyPresented_millerGroup (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m)) :
    IsRecursivelyPresented (MillerGroup m k R₀) :=
  IsFinitelyPresented.isRecursivelyPresented

/-- Every Miller group `Group.MillerGroup m k R₀` has solvable word problem. -/
theorem hasSolvableWordProblem_millerGroup (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m)) :
    HasSolvableWordProblem (MillerGroup m k R₀) :=
  (isEFRFPlus_millerGroup m k R₀).hasSolvableWordProblem_of_isRecursivelyPresented
    (isRecursivelyPresented_millerGroup m k R₀)

private lemma millerAct_conj_compat {m k : ℕ} {R₀ : Fin k → FreeGroup (Fin m)}
    {R : Set (FreeGroup (Fin m))} (hR : Set.range R₀ = R)
    (g : FreeGroup (Fin m ⊕ Fin k)) :
    (FreeGroup.lift (Sum.elim PresentedGroup.of (fun _ : Unit ↦ 1)) :
        FreeGroup (Fin m ⊕ Unit) →* PresentedGroup R).comp (millerAct m k R₀ g).toMonoidHom =
      (MulAut.conj (FreeGroup.lift (Sum.elim PresentedGroup.of (fun _ : Fin k ↦ 1)) g :
        PresentedGroup R)).toMonoidHom.comp
        (FreeGroup.lift (Sum.elim PresentedGroup.of (fun _ : Unit ↦ 1))) := by
  let fn : FreeGroup (Fin m ⊕ Unit) →* PresentedGroup R :=
    FreeGroup.lift (Sum.elim PresentedGroup.of (fun _ ↦ 1))
  let fg : FreeGroup (Fin m ⊕ Fin k) →* PresentedGroup R :=
    FreeGroup.lift (Sum.elim PresentedGroup.of (fun _ ↦ 1))
  change fn.comp (millerAct m k R₀ g).toMonoidHom = (MulAut.conj (fg g)).toMonoidHom.comp fn
  refine FreeGroup.induction_on g (by ext x; simp) (fun a ↦ ?_) (fun a ih ↦ ?_)
    (fun g₁ g₂ ih₁ ih₂ ↦ ?_)
  · rcases a with i | j
    · apply FreeGroup.ext_hom
      intro x
      rcases x with r | u
      · simp [fn, fg]
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, millerAct_of_inl,
          MulAut.conj_apply]
        change fn (millerGenAut m i (FreeGroup.of (Sum.inr u))) =
          fg (FreeGroup.of (Sum.inl i)) * fn (FreeGroup.of (Sum.inr u)) *
            (fg (FreeGroup.of (Sum.inl i)))⁻¹
        have hu : FreeGroup.of (Sum.inr u : Fin m ⊕ Unit) = millerD m := by cases u; rfl
        rw [hu, millerGenAut_millerD]
        simp [fn, millerD]
    · apply FreeGroup.ext_hom
      intro x
      rcases x with r | u
      · simp [fn, fg]
      · have hRmem : R₀ j ∈ R := hR ▸ Set.mem_range_self j
        have hfn_map : fn (FreeGroup.map Sum.inl (R₀ j)) = PresentedGroup.mk R (R₀ j) := by
          have hcomp : fn.comp (FreeGroup.map Sum.inl) = PresentedGroup.mk R := by
            ext r; simp [fn, PresentedGroup.of]
          exact DFunLike.congr_fun hcomp (R₀ j)
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, millerAct_of_inr,
          MulAut.conj_apply, fg, FreeGroup.lift_apply_of, Sum.elim_inr, one_mul]
        change fn (millerRelAut m k R₀ j (millerD m)) = fn (millerD m)
        rw [millerRelAut_millerD, map_mul, hfn_map, PresentedGroup.one_of_mem hRmem, mul_one]
  · apply MonoidHom.ext
    intro x
    have hstep : fn ((millerAct m k R₀ (FreeGroup.of a))
        ((millerAct m k R₀ (FreeGroup.of a)⁻¹) x)) =
        (MulAut.conj (fg (FreeGroup.of a)))
          (fn ((millerAct m k R₀ (FreeGroup.of a)⁻¹) x)) :=
      DFunLike.congr_fun ih ((millerAct m k R₀ (FreeGroup.of a)⁻¹) x)
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply,
      MulAut.conj_apply] at hstep
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_inv]
    calc
      fn ((millerAct m k R₀ (FreeGroup.of a)⁻¹) x) =
          (fg (FreeGroup.of a))⁻¹ *
            (fg (FreeGroup.of a) * fn ((millerAct m k R₀ (FreeGroup.of a)⁻¹) x) *
              (fg (FreeGroup.of a))⁻¹) * fg (FreeGroup.of a) := by group
      _ = (fg (FreeGroup.of a))⁻¹ * fn x * fg (FreeGroup.of a) := by rw [← hstep]
  · apply MonoidHom.ext
    intro x
    have h2 := DFunLike.congr_fun ih₂ x
    have h1 := DFunLike.congr_fun ih₁ ((millerAct m k R₀ g₂) x)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, MulAut.mul_apply,
      MulAut.conj_apply] at h1 h2 ⊢
    rw [h1, h2]
    group

private def millerRelatorImageSubgroup (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m)) :
    Subgroup (FreeGroup (Fin m)) where
  carrier := { u | ∃ y ∈ (millerEraseB m k).ker,
    millerAct m k R₀ y (millerD m) = millerD m * FreeGroup.map Sum.inl u }
  one_mem' := ⟨1, (millerEraseB m k).ker.one_mem, by simp⟩
  mul_mem' := by
    rintro u₁ u₂ ⟨y₁, hy₁, hact₁⟩ ⟨y₂, hy₂, hact₂⟩
    refine ⟨y₁ * y₂, (millerEraseB m k).ker.mul_mem hy₁ hy₂, ?_⟩
    have hy₁_eq : millerEraseB m k y₁ = 1 := MonoidHom.mem_ker.mp hy₁
    have hfix : millerAct m k R₀ y₁ (FreeGroup.map Sum.inl u₂) =
        FreeGroup.map Sum.inl u₂ := by
      rw [millerAct_map_inl_eq, hy₁_eq]; simp
    rw [map_mul, MulAut.mul_apply, hact₂, map_mul, hact₁, hfix, map_mul, mul_assoc]
  inv_mem' := by
    rintro u ⟨y, hy, hact⟩
    refine ⟨y⁻¹, (millerEraseB m k).ker.inv_mem hy, ?_⟩
    have hyinv : millerEraseB m k y⁻¹ = 1 :=
      MonoidHom.mem_ker.mp ((millerEraseB m k).ker.inv_mem hy)
    have hfix : millerAct m k R₀ y⁻¹ (FreeGroup.map Sum.inl u) = FreeGroup.map Sum.inl u := by
      rw [millerAct_map_inl_eq, hyinv]; simp
    have hstep := congrArg (fun z ↦ millerAct m k R₀ y⁻¹ z) hact
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply, map_mul,
      hfix] at hstep
    calc
      millerAct m k R₀ y⁻¹ (millerD m) =
          (millerAct m k R₀ y⁻¹ (millerD m) * FreeGroup.map Sum.inl u) *
            (FreeGroup.map Sum.inl u)⁻¹ := by group
      _ = millerD m * FreeGroup.map Sum.inl u⁻¹ := by rw [← hstep, map_inv]

private lemma millerRelatorImageSubgroup_normal (m k : ℕ) (R₀ : Fin k → FreeGroup (Fin m)) :
    (millerRelatorImageSubgroup m k R₀).Normal := ⟨by
  rintro u ⟨y, hy, hact⟩ c
  let cQ : FreeGroup (Fin m ⊕ Fin k) := FreeGroup.map Sum.inl c
  have hcQ : millerEraseB m k cQ = c := by
    have hc : (millerEraseB m k).comp (FreeGroup.map Sum.inl) = MonoidHom.id _ := by
      ext i; simp [millerEraseB]
    exact DFunLike.congr_fun hc c
  refine ⟨cQ * y * cQ⁻¹, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hy, mul_one,
      mul_inv_cancel]
  · have hcQ_inv_d : millerAct m k R₀ cQ⁻¹ (millerD m) = millerD m := by
      simpa [cQ, map_inv] using millerAct_map_inl_millerD m k R₀ c⁻¹
    have hcQ_u : millerAct m k R₀ cQ (FreeGroup.map Sum.inl u) =
        FreeGroup.map Sum.inl (c * u * c⁻¹) := by
      rw [millerAct_map_inl_eq, hcQ]
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, hcQ_inv_d, hact, map_mul,
      millerAct_map_inl_millerD, hcQ_u, map_mul, map_mul, map_inv, mul_assoc]⟩

private lemma normalClosure_le_millerRelatorImageSubgroup {m k : ℕ}
    {R₀ : Fin k → FreeGroup (Fin m)} {R : Set (FreeGroup (Fin m))} (hR : Set.range R₀ = R) :
    Subgroup.normalClosure R ≤ millerRelatorImageSubgroup m k R₀ := by
  have := millerRelatorImageSubgroup_normal m k R₀
  refine Subgroup.normalClosure_le_normal fun r hr ↦ ?_
  obtain ⟨j, rfl⟩ := hR ▸ hr
  exact ⟨FreeGroup.of (Sum.inr j), by simp [millerEraseB], by simp⟩

/-- **Miller Conjugacy Reduction Lemma**: if `Set.range R₀ = R`, then
`SemidirectProduct.inl (millerD m)` is conjugate to
`SemidirectProduct.inl (millerD m * FreeGroup.map Sum.inl w)` in `Group.MillerGroup m k R₀` iff
`PresentedGroup.mk R w = 1`. -/
theorem isConj_millerD_iff {m k : ℕ} {R₀ : Fin k → FreeGroup (Fin m)}
    {R : Set (FreeGroup (Fin m))} (hR : Set.range R₀ = R) (w : FreeGroup (Fin m)) :
    IsConj (SemidirectProduct.inl (millerD m) : MillerGroup m k R₀)
      (SemidirectProduct.inl (millerD m * FreeGroup.map Sum.inl w)) ↔
      PresentedGroup.mk R w = 1 := by
  constructor
  · -- Step 1: Quotient `MillerGroup m k R₀ →* PresentedGroup R` collapses conjugacy to triviality.
    intro hconj
    let fn : FreeGroup (Fin m ⊕ Unit) →* PresentedGroup R :=
      FreeGroup.lift (Sum.elim PresentedGroup.of (fun _ ↦ 1))
    let fg : FreeGroup (Fin m ⊕ Fin k) →* PresentedGroup R :=
      FreeGroup.lift (Sum.elim PresentedGroup.of (fun _ ↦ 1))
    let π : MillerGroup m k R₀ →* PresentedGroup R :=
      SemidirectProduct.lift fn fg (millerAct_conj_compat hR)
    have h1 : π (SemidirectProduct.inl (millerD m)) = 1 := by
      simp [π, fn, millerD]
    have h2 : π (SemidirectProduct.inl (millerD m * FreeGroup.map Sum.inl w)) =
        PresentedGroup.mk R w := by
      have hfn_map : fn (FreeGroup.map Sum.inl w) = PresentedGroup.mk R w := by
        have hc : fn.comp (FreeGroup.map Sum.inl) = PresentedGroup.mk R := by
          ext r; simp [fn, PresentedGroup.of]
        exact DFunLike.congr_fun hc w
      simp [π, fn, millerD, hfn_map]
    have hconj' : IsConj (1 : PresentedGroup R) (PresentedGroup.mk R w) := by
      rw [← h1, ← h2]
      exact π.map_isConj hconj
    exact isConj_one_left.mp hconj'.symm
  · -- Step 2: Elements in `Subgroup.normalClosure R` lie in `millerRelatorImageSubgroup`.
    intro hw
    rw [PresentedGroup.mk_eq_one_iff] at hw
    obtain ⟨y, _, hy⟩ := normalClosure_le_millerRelatorImageSubgroup hR hw
    refine isConj_iff.mpr ⟨SemidirectProduct.inr y, ?_⟩
    calc
      SemidirectProduct.inr y * SemidirectProduct.inl (millerD m) *
          (SemidirectProduct.inr y)⁻¹ =
          SemidirectProduct.inr y * SemidirectProduct.inl (millerD m) *
            SemidirectProduct.inr y⁻¹ := by rw [map_inv]
      _ = SemidirectProduct.inl (millerAct m k R₀ y (millerD m)) :=
          (SemidirectProduct.inl_aut y (millerD m)).symm
      _ = SemidirectProduct.inl (millerD m * FreeGroup.map Sum.inl w) := by rw [hy]

/-- If `PresentedGroup R` (`R = Set.range R₀`) has unsolvable word problem, then
`Group.MillerGroup m k R₀` has unsolvable conjugacy problem. -/
theorem not_hasSolvableConjugacyProblem_millerGroup {m k : ℕ} {R₀ : Fin k → FreeGroup (Fin m)}
    {R : Set (FreeGroup (Fin m))} (hR : Set.range R₀ = R)
    (hWP : ¬ PresentedGroup.HasSolvableWordProblem R) :
    ¬ HasSolvableConjugacyProblem (MillerGroup m k R₀) := by
  intro hCP
  -- Step 1: Build the canonical surjection `Φ : FreeGroup α →* MillerGroup m k R₀`.
  let α : Type := (Fin m ⊕ Unit) ⊕ (Fin m ⊕ Fin k)
  let Φ : FreeGroup α →* MillerGroup m k R₀ :=
    FreeGroup.lift (Sum.elim (fun x ↦ SemidirectProduct.inl (FreeGroup.of x))
      (fun y ↦ SemidirectProduct.inr (FreeGroup.of y)))
  have hΦ_inl : Φ.comp (FreeGroup.map Sum.inl) = SemidirectProduct.inl := by
    apply FreeGroup.ext_hom
    intro x
    simp [Φ]
  have hΦ_inr : Φ.comp (FreeGroup.map Sum.inr) = SemidirectProduct.inr := by
    apply FreeGroup.ext_hom
    intro y
    simp [Φ]
  have hΦ_surj : Function.Surjective Φ := fun z ↦
    ⟨FreeGroup.map Sum.inl z.left * FreeGroup.map Sum.inr z.right, by
      rw [map_mul, ← MonoidHom.comp_apply, hΦ_inl, ← MonoidHom.comp_apply, hΦ_inr,
        SemidirectProduct.inl_left_mul_inr_right]⟩
  have hcomp := (hasSolvableConjugacyProblem_iff_of_surjective hΦ_surj).mp hCP
  -- Step 2: Many-one reduce the word problem of `PresentedGroup R` to conjugacy along `Φ`.
  let enc : FreeGroup (Fin m) → FreeGroup α × FreeGroup α := fun w ↦
    (FreeGroup.map Sum.inl (millerD m),
      FreeGroup.map Sum.inl (millerD m * FreeGroup.map Sum.inl w))
  have henc_comp : Computable enc :=
    (Computable.const (FreeGroup.map Sum.inl (millerD m))).pair
      ((FreeGroup.computable_map Primrec.sumInl.to_comp).comp
        ((Computable.const (millerD m)).mul
          (FreeGroup.computable_map Primrec.sumInl.to_comp)))
  have hred : ManyOneReducible (fun w : FreeGroup (Fin m) ↦ PresentedGroup.mk R w = 1)
      (fun p : FreeGroup α × FreeGroup α ↦ IsConj (Φ p.1) (Φ p.2)) := by
    refine ⟨enc, henc_comp, fun w ↦ ?_⟩
    dsimp only [enc]
    have hΦ1 : Φ (FreeGroup.map Sum.inl (millerD m)) = SemidirectProduct.inl (millerD m) :=
      DFunLike.congr_fun hΦ_inl (millerD m)
    have hΦ2 : Φ (FreeGroup.map Sum.inl (millerD m * FreeGroup.map Sum.inl w)) =
        SemidirectProduct.inl (millerD m * FreeGroup.map Sum.inl w) :=
      DFunLike.congr_fun hΦ_inl (millerD m * FreeGroup.map Sum.inl w)
    rw [hΦ1, hΦ2]
    exact (isConj_millerD_iff hR w).symm
  exact hWP (PresentedGroup.hasSolvableWordProblem_iff.mpr
    (ComputablePred.computable_of_manyOneReducible hred hcomp))

/-- **Strong Miller's Theorem (`Miller 1971, Theorem 9 on p. 31`)**: there exists a nontrivial
finitely presented residually finite group `H` which is `Group.IsEFRFPlus` and recursively presented
(hence has solvable word problem) yet has unsolvable conjugacy problem. -/
theorem exists_isFinitelyPresented_isEFRFPlus_solvableWP_unsolvableCP :
    ∃ (H : Type) (_ : Group H) (_ : Nontrivial H) (_ : Group.IsFinitelyPresented H)
      (_ : Group.ResiduallyFinite H),
      Group.IsEFRFPlus H ∧ Group.IsRecursivelyPresented H ∧
        Group.HasSolvableWordProblem H ∧ ¬ Group.HasSolvableConjugacyProblem H := by
  obtain ⟨m, R, hRfin, -, hWP, -⟩ :=
    PresentedGroup.exists_finite_presentation_isManyOneComplete_wordProblem
  have : Finite R := hRfin.to_subtype
  let eR : Fin (Nat.card R) ≃ R := (Finite.equivFin R).symm
  let R₀ : Fin (Nat.card R) → FreeGroup (Fin m) := fun j ↦ (eR j).val
  have hR_range : Set.range R₀ = R := by
    ext x
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eR j).property,
      fun hx ↦ ⟨eR.symm ⟨x, hx⟩, congrArg Subtype.val (eR.apply_symm_apply ⟨x, hx⟩)⟩⟩
  exact ⟨MillerGroup m (Nat.card R) R₀, inferInstance, inferInstance, inferInstance, inferInstance,
    isEFRFPlus_millerGroup m (Nat.card R) R₀, isRecursivelyPresented_millerGroup m (Nat.card R) R₀,
    hasSolvableWordProblem_millerGroup m (Nat.card R) R₀,
    not_hasSolvableConjugacyProblem_millerGroup hR_range hWP⟩

/-- **Miller's Theorem (`Miller 1971, Theorem 9 on p. 31`)**: there exists a nontrivial finitely
presented residually finite group with solvable word problem and unsolvable conjugacy problem. -/
theorem exists_isFinitelyPresented_residuallyFinite_solvableWP_unsolvableCP :
    ∃ (H : Type) (_ : Group H) (_ : Nontrivial H) (_ : Group.IsFinitelyPresented H)
      (_ : Group.ResiduallyFinite H),
      Group.HasSolvableWordProblem H ∧ ¬ Group.HasSolvableConjugacyProblem H := by
  obtain ⟨H, _, _, _, _, _, _, hWP, hCP⟩ :=
    exists_isFinitelyPresented_isEFRFPlus_solvableWP_unsolvableCP
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hWP, hCP⟩

/-! ### 3. Sharpness Benchmark on the Empty Presentation -/

private lemma millerAct_zero_zero : millerAct 0 0 Fin.elim0 = 1 := by
  ext (i | j)
  · exact i.elim0
  · exact j.elim0

/-- For `m = 0`, `k = 0`, `R₀ = Fin.elim0`, `Group.MillerGroup 0 0 Fin.elim0` is isomorphic to
`Multiplicative ℤ`. -/
@[expose] def millerGroupEmptyMulEquiv :
    MillerGroup 0 0 Fin.elim0 ≃* Multiplicative ℤ :=
  let e1 : MillerGroup 0 0 Fin.elim0 ≃*
      FreeGroup (Fin 0 ⊕ Unit) × FreeGroup (Fin 0 ⊕ Fin 0) :=
    { SemidirectProduct.equivProd with
      map_mul' := fun x y ↦ Prod.ext (by simp [SemidirectProduct.mul_left, millerAct_zero_zero])
        rfl }
  let eUnit : FreeGroup (Fin 0 ⊕ Unit) ≃* FreeGroup Unit :=
    FreeGroup.freeGroupCongr (Equiv.emptySum (Fin 0) Unit)
  e1.trans ((MulEquiv.prodUnique).trans (eUnit.trans FreeGroup.mulEquivIntOfUnique))

/-- Sharpness benchmark: on the empty presentation `⟨∅ | ∅⟩`, `Group.MillerGroup 0 0 Fin.elim0`
is isomorphic to `Multiplicative ℤ` and therefore has solvable conjugacy problem. -/
theorem hasSolvableConjugacyProblem_millerGroup_empty :
    HasSolvableConjugacyProblem (MillerGroup 0 0 Fin.elim0) :=
  millerGroupEmptyMulEquiv.hasSolvableConjugacyProblem_iff.mpr
    hasSolvableConjugacyProblem_multiplicative_int

end Group

end
