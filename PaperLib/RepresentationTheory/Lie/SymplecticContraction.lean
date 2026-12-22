module

public import PaperLib.Algebra.Lie.SymplecticCartan
public import TauCeti.Algebra.Lie.ExteriorPower
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

import Mathlib.Algebra.Lie.Matrix
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.NumberOperator

/-!
# Exterior Power Actions and Symplectic Contraction for `sp (Fin n) R`

This module constructs the induced `LieAlgebra.Symplectic.sp (Fin n) R`-module structure on the
exterior powers `⋀[R]^j (stdSpace n R)` of the standard `2n`-dimensional symplectic representation
`stdSpace n R := Fin n ⊕ Fin n → R`, defines the symplectic contraction operators on the full
exterior algebra and on each exterior power, proves their `sp (Fin n) R`-equivariance and
commutation relation with powers of the Lefschetz operator, and establishes surjectivity and the
exact kernel dimension formula over any field of characteristic zero under standard Lean axioms.

## Main declarations

* `LieAlgebra.Symplectic.stdSpace`, `LieAlgebra.Symplectic.spExtLieHom`,
  `LieAlgebra.Symplectic.instLieRingModuleSpExtPower`,
  `LieAlgebra.Symplectic.instLieModuleSpExtPower`, `LieAlgebra.Symplectic.spOneEquiv`: standard
  representation and exterior power `sp (Fin n) R`-module structure on `⋀[R]^j (stdSpace n R)`.
* `LieAlgebra.Symplectic.removePair`, `LieAlgebra.Symplectic.extAlgContract`,
  `LieAlgebra.Symplectic.symplecticContract`, `LieAlgebra.Symplectic.symplecticContract_ιMulti`,
  `LieAlgebra.Symplectic.symplecticContractHom`: symplectic contraction `θ_j`, its explicit
  alternating wedge formula, and its `sp (Fin n) R`-equivariance.
* `LieAlgebra.Symplectic.symplecticBivector`, `LieAlgebra.Symplectic.lefschetzMap`,
  `LieAlgebra.Symplectic.extAlgContract_symplecticBivector_mul`,
  `LieAlgebra.Symplectic.extAlgContract_lefschetzMap_pow`: the canonical symplectic bivector,
  the Lefschetz wedge-multiplication operator, and its commutation relation with contraction.
* `LieAlgebra.Symplectic.symplecticContract_surjective`,
  `LieAlgebra.Symplectic.symplecticContractHom_surjective`,
  `LieAlgebra.Symplectic.finrank_ker_symplecticContract`: surjectivity of `θ_j` (`2 ≤ j ≤ n + 1`)
  over a field of characteristic zero and exact kernel dimension
  `(2 * n).choose j - (2 * n).choose (j - 2)`.

## References

* Vyacheslav Futorny, Santanu Tantubay, *Representations of Hamiltonian Lie algebras*,
  arXiv:2503.00749 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix LieAlgebra LieModule Module

namespace LieAlgebra.Symplectic

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## 1. Standard representation and exterior power `sp`-module actions -/

section ExteriorAction

variable (n : ℕ) (R : Type*) [CommRing R]

/-- The standard `2n`-dimensional vector representation `Fin n ⊕ Fin n → R` of `sp (Fin n) R`. -/
abbrev stdSpace := Fin n ⊕ Fin n → R

/-- The matrix action of `sp (Fin n) R` on `stdSpace n R` is matrix-vector multiplication. -/
@[scoped simp]
theorem sp_lie_stdSpace (X : sp (Fin n) R) (v : stdSpace n R) :
    ⁅X, v⁆ = (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) *ᵥ v :=
  rfl

/-- The Lie algebra homomorphism `sp (Fin n) R →ₗ⁅R⁆ Module.End R (⋀[R]^j (stdSpace n R))`
induced by the standard matrix action and `exteriorPower.lieMap j`. -/
noncomputable def spExtLieHom (j : ℕ) :
    sp (Fin n) R →ₗ⁅R⁆ Module.End R (⋀[R]^j (stdSpace n R)) :=
  (exteriorPower.lieMap j).comp
    ((lieEquivMatrix' (R := R) (n := Fin n ⊕ Fin n)).symm.toLieHom.comp (sp (Fin n) R).incl)

/-- Scoped exterior power `LieRingModule` action of `sp (Fin n) R` on
`⋀[R]^j (stdSpace n R)`. -/
noncomputable scoped instance instLieRingModuleSpExtPower (j : ℕ) :
    LieRingModule (sp (Fin n) R) (⋀[R]^j (stdSpace n R)) :=
  LieRingModule.compLieHom _ (spExtLieHom n R j)

/-- Scoped exterior power `LieModule` action of `sp (Fin n) R` on `⋀[R]^j (stdSpace n R)`. -/
noncomputable scoped instance instLieModuleSpExtPower (j : ℕ) :
    LieModule R (sp (Fin n) R) (⋀[R]^j (stdSpace n R)) :=
  LieModule.compLieHom _ (spExtLieHom n R j)

/-- Evaluation of `spExtLieHom` via `exteriorPower.lieMap` and `Matrix.toLin'`. -/
theorem spExtLieHom_apply (j : ℕ) (X : sp (Fin n) R) :
    spExtLieHom n R j X =
      exteriorPower.lieMap j (Matrix.toLin' (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)) := by
  rfl

/-- Unfolding lemma for the `sp (Fin n) R` Lie bracket on `⋀[R]^j (stdSpace n R)`. -/
theorem sp_lie_extPower_def (j : ℕ) (X : sp (Fin n) R) (x : ⋀[R]^j (stdSpace n R)) :
    ⁅X, x⁆ = spExtLieHom n R j X x := by
  rfl

/-- Leibniz formula for the action of `sp (Fin n) R` on decomposable wedges. -/
@[scoped simp]
theorem sp_lie_ιMulti (j : ℕ) (X : sp (Fin n) R) (v : Fin j → stdSpace n R) :
    ⁅X, exteriorPower.ιMulti R j v⁆ =
      ∑ i : Fin j, exteriorPower.ιMulti R j
        (Function.update v i ((X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) *ᵥ v i)) := by
  rw [sp_lie_extPower_def, spExtLieHom_apply, exteriorPower.lieMap_apply_ιMulti]
  rfl

/-- Leibniz rule for the `sp (Fin n) R`-action on wedge products of exterior powers. -/
theorem sp_lie_wedge {a b : ℕ} (X : sp (Fin n) R)
    (x : ⋀[R]^a (stdSpace n R)) (y : ⋀[R]^b (stdSpace n R)) :
    ⁅X, exteriorPower.wedge R (stdSpace n R) a b x y⁆ =
      exteriorPower.wedge R (stdSpace n R) a b ⁅X, x⁆ y +
        exteriorPower.wedge R (stdSpace n R) a b x ⁅X, y⁆ := by
  rw [sp_lie_extPower_def, sp_lie_extPower_def, sp_lie_extPower_def,
    spExtLieHom_apply, spExtLieHom_apply, spExtLieHom_apply]
  exact exteriorPower.lieMap_wedge _ x y

/-- Every element of `sp (Fin n) R` annihilates the zeroth exterior power. -/
@[scoped simp]
theorem sp_lie_extPower_zero (X : sp (Fin n) R) (x : ⋀[R]^0 (stdSpace n R)) :
    ⁅X, x⁆ = 0 := by
  have hmem :
      x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R 0 (M := stdSpace n R))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hmem using Submodule.span_induction with
  | mem _ hx => obtain ⟨v, rfl⟩ := hx; simp
  | zero => simp
  | add _ _ _ _ hx hy => rw [lie_add, hx, hy, add_zero]
  | smul _ _ _ hx => rw [lie_smul, hx, smul_zero]

/-- Scoped `LieModule.IsTrivial` instance for `sp (Fin n) R` on `⋀[R]^0 (stdSpace n R)`. -/
scoped instance instIsTrivialSpExtPowerZero :
    LieModule.IsTrivial (sp (Fin n) R) (⋀[R]^0 (stdSpace n R)) where
  trivial X x := sp_lie_extPower_zero n R X x

private lemma oneEquiv_map_lie (X : sp (Fin n) R) (x : ⋀[R]^1 (stdSpace n R)) :
    exteriorPower.oneEquiv R (stdSpace n R) ⁅X, x⁆ =
      ⁅X, exteriorPower.oneEquiv R (stdSpace n R) x⁆ := by
  have hmem :
      x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R 1 (M := stdSpace n R))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hmem using Submodule.span_induction with
  | mem _ hx => obtain ⟨v, rfl⟩ := hx; simp
  | zero => simp
  | add y z _ _ hy hz => rw [lie_add, map_add, hy, hz, map_add, lie_add]
  | smul c y _ hy => rw [lie_smul, map_smul, hy, map_smul, lie_smul]

/-- `exteriorPower.oneEquiv` bundled as a `sp (Fin n) R`-module equivalence
`⋀[R]^1 (stdSpace n R) ≃ stdSpace n R`. -/
noncomputable def spOneEquiv :
    ⋀[R]^1 (stdSpace n R) ≃ₗ⁅R, sp (Fin n) R⁆ stdSpace n R :=
  { exteriorPower.oneEquiv R (stdSpace n R) with
    map_lie' := fun {X x} ↦ oneEquiv_map_lie n R X x }

@[simp]
theorem spOneEquiv_apply (x : ⋀[R]^1 (stdSpace n R)) :
    spOneEquiv n R x = exteriorPower.oneEquiv R (stdSpace n R) x := by
  simp [spOneEquiv]

@[simp]
theorem spOneEquiv_symm_apply (v : stdSpace n R) :
    (spOneEquiv n R).symm v = (exteriorPower.oneEquiv R (stdSpace n R)).symm v := by
  apply (spOneEquiv n R).injective
  simp

end ExteriorAction

/-! ## 2. Symplectic contraction `θ_j`, Lefschetz commutator, and surjectivity -/

section Contraction

variable (n : ℕ) (R : Type*) [CommRing R]

private noncomputable def stdCoord (p : Fin n ⊕ Fin n) : Module.Dual R (stdSpace n R) :=
  (Pi.basisFun R (Fin n ⊕ Fin n)).coord p

private lemma stdCoord_apply (p : Fin n ⊕ Fin n) (v : stdSpace n R) :
    stdCoord n R p v = v p := by
  simp [stdCoord]

private lemma stdCoord_single (p q : Fin n ⊕ Fin n) :
    stdCoord n R p (Pi.single q (1 : R)) = if p = q then 1 else 0 := by
  rw [stdCoord_apply, Pi.single_apply]

/-- Strictly monotone index map `Fin j → Fin (j + 2)` deleting `p` and `q` (when `p ≠ q`). -/
def removePair {j : ℕ} (p q : Fin (j + 2)) : Fin j → Fin (j + 2) :=
  if hpq : p < q then p.succAbove ∘ (q.pred (Fin.ne_zero_of_lt hpq)).succAbove
  else if hqp : q < p then q.succAbove ∘ (p.pred (Fin.ne_zero_of_lt hqp)).succAbove
  else p.succAbove ∘ (0 : Fin (j + 1)).succAbove

/-- Formula for `removePair p q` when `p < q` via `p.succAbove` and `(q.pred _).succAbove`. -/
theorem removePair_of_lt {j : ℕ} {p q : Fin (j + 2)} (hpq : p < q) :
    removePair p q = p.succAbove ∘ (q.pred (Fin.ne_zero_of_lt hpq)).succAbove :=
  dite_eq_left hpq

/-- `removePair` is symmetric in its two deleted indices. -/
theorem removePair_comm {j : ℕ} (p q : Fin (j + 2)) : removePair p q = removePair q p := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · simp [removePair, hpq, hpq.not_gt]
  · rfl
  · simp [removePair, hqp, hqp.not_gt]

/-- Formula for `removePair p q` when `p < q` via `q.succAbove` and `(p.castPred _).succAbove`. -/
theorem removePair_of_lt_eq_castPred {j : ℕ} {p q : Fin (j + 2)} (hpq : p < q) :
    removePair p q = q.succAbove ∘ (p.castPred (Fin.ne_last_of_lt hpq)).succAbove := by
  rw [removePair_of_lt hpq]
  funext k; apply Fin.ext
  have hpq' : p.val < q.val := hpq
  dsimp only [Function.comp_apply]
  by_cases h1 : k.val + 1 < q.val
  · have hq : k.castSucc < q.pred (Fin.ne_zero_of_lt hpq) := by
      simp [Fin.lt_def, Fin.val_pred]; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hq]
    by_cases h2 : k.val < p.val
    · have hp1 : k.castSucc.castSucc < p := by simp [Fin.lt_def]; omega
      have hp2 : k.castSucc < p.castPred (Fin.ne_last_of_lt hpq) := by
        simp [Fin.lt_def, Fin.coe_castPred]; omega
      have hq2 : k.castSucc.castSucc < q := by simp [Fin.lt_def]; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hp1, Fin.succAbove_of_castSucc_lt _ _ hp2,
        Fin.succAbove_of_castSucc_lt _ _ hq2]
    · have hp1 : p ≤ k.castSucc.castSucc := by simp [Fin.le_def]; omega
      have hp2 : p.castPred (Fin.ne_last_of_lt hpq) ≤ k.castSucc := by
        simp [Fin.le_def, Fin.coe_castPred]; omega
      have hq2 : k.succ.castSucc < q := by simp [Fin.lt_def]; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hp1, Fin.succAbove_of_le_castSucc _ _ hp2,
        Fin.succAbove_of_castSucc_lt _ _ hq2]; rfl
  · have hq : q.pred (Fin.ne_zero_of_lt hpq) ≤ k.castSucc := by
      simp [Fin.le_def, Fin.val_pred]; omega
    have hp1 : p ≤ k.succ.castSucc := by simp [Fin.le_def]; omega
    have hp2 : p.castPred (Fin.ne_last_of_lt hpq) ≤ k.castSucc := by
      simp [Fin.le_def, Fin.coe_castPred]; omega
    have hq2 : q ≤ k.succ.castSucc := by simp [Fin.le_def]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hq, Fin.succAbove_of_le_castSucc _ _ hp1,
      Fin.succAbove_of_le_castSucc _ _ hp2, Fin.succAbove_of_le_castSucc _ _ hq2]

/-- `removePair p q` is injective for every pair of indices `p, q`. -/
theorem removePair_injective {j : ℕ} (p q : Fin (j + 2)) : Function.Injective (removePair p q) := by
  unfold removePair; split_ifs <;>
    exact Fin.succAbove_right_injective.comp Fin.succAbove_right_injective

@[simp]
theorem removePair_ne_left {j : ℕ} {p q : Fin (j + 2)} (hpq : p ≠ q) (k : Fin j) :
    removePair p q k ≠ p := by
  rcases lt_or_gt_of_ne hpq with h | h
  · rw [removePair_of_lt h]; exact Fin.succAbove_ne _ _
  · rw [removePair_comm, removePair_of_lt_eq_castPred h]; exact Fin.succAbove_ne _ _

@[simp]
theorem removePair_ne_right {j : ℕ} {p q : Fin (j + 2)} (hpq : p ≠ q) (k : Fin j) :
    removePair p q k ≠ q := by
  rw [removePair_comm]; exact removePair_ne_left hpq.symm k

/-- For `p < q`, the range of `removePair p q` is the complement of `{p, q}`. -/
theorem mem_range_removePair_iff {j : ℕ} {p q : Fin (j + 2)} (hpq : p < q) (t : Fin (j + 2)) :
    t ∈ Set.range (removePair p q) ↔ t ≠ p ∧ t ≠ q := by
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨removePair_ne_left hpq.ne k, removePair_ne_right hpq.ne k⟩
  · rintro ⟨htp, htq⟩
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq htp
    have hu : u ≠ q.pred (Fin.ne_zero_of_lt hpq) := fun heq ↦
      htq (by rw [heq, Fin.succAbove_pred_of_lt p q hpq])
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hu
    exact ⟨k, by simp [removePair_of_lt hpq]⟩

/-- The symplectic interior contraction operator `Θ` on the full exterior algebra
`ExteriorAlgebra R (stdSpace n R)`, lowering exterior degree by `2`. -/
noncomputable def extAlgContract :
    ExteriorAlgebra R (stdSpace n R) →ₗ[R] ExteriorAlgebra R (stdSpace n R) :=
  - ∑ i : Fin n,
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
      (stdCoord n R (.inl i))).comp
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
      (stdCoord n R (.inr i)))

/-- Explicit coordinate-contraction formula for `extAlgContract`. -/
theorem extAlgContract_apply (x : ExteriorAlgebra R (stdSpace n R)) :
    extAlgContract n R x =
      - ∑ i : Fin n,
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
          ((Pi.basisFun R (Fin n ⊕ Fin n)).coord (.inl i))
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
            ((Pi.basisFun R (Fin n ⊕ Fin n)).coord (.inr i)) x) := by
  simp [extAlgContract, stdCoord]

/-- `extAlgContract` maps `⋀[R]^j (stdSpace n R)` into `⋀[R]^(j - 2) (stdSpace n R)`. -/
theorem extAlgContract_mem_exteriorPower (j : ℕ) {x : ExteriorAlgebra R (stdSpace n R)}
    (hx : x ∈ ⋀[R]^j (stdSpace n R)) :
    extAlgContract n R x ∈ ⋀[R]^(j - 2) (stdSpace n R) := by
  rw [extAlgContract_apply]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_)
  rcases j with _ | _ | m
  · rw [TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero _ hx, map_zero]
    exact zero_mem _
  · have h1 := TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower
      ((Pi.basisFun R (Fin n ⊕ Fin n)).coord (.inr i)) hx
    rw [TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero _ h1]
    exact zero_mem _
  · exact TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower
      ((Pi.basisFun R (Fin n ⊕ Fin n)).coord (.inl i))
      (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower
        ((Pi.basisFun R (Fin n ⊕ Fin n)).coord (.inr i)) hx)

/-- The symplectic contraction linear map
`θ_j : ⋀[R]^j (stdSpace n R) →ₗ[R] ⋀[R]^(j - 2) (stdSpace n R)`. -/
noncomputable def symplecticContract (j : ℕ) :
    ⋀[R]^j (stdSpace n R) →ₗ[R] ⋀[R]^(j - 2) (stdSpace n R) :=
  (extAlgContract n R).restrict fun _ hx ↦ extAlgContract_mem_exteriorPower n R j hx

@[simp]
theorem coe_symplecticContract_apply (j : ℕ) (x : ⋀[R]^j (stdSpace n R)) :
    (symplecticContract n R j x : ExteriorAlgebra R (stdSpace n R)) =
      extAlgContract n R x := by
  rfl

@[simp]
theorem symplecticContract_zero (x : ⋀[R]^0 (stdSpace n R)) :
    symplecticContract n R 0 x = 0 := by
  apply Subtype.ext; rw [coe_symplecticContract_apply, Submodule.coe_zero, extAlgContract_apply]
  refine neg_eq_zero.mpr (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero _ x.property, map_zero]

@[simp]
theorem symplecticContract_one (x : ⋀[R]^1 (stdSpace n R)) :
    symplecticContract n R 1 x = 0 := by
  apply Subtype.ext; rw [coe_symplecticContract_apply, Submodule.coe_zero, extAlgContract_apply]
  refine neg_eq_zero.mpr (Finset.sum_eq_zero fun i _ ↦ ?_)
  exact TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero _
    (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ x.property)

private lemma contractLeft_contractLeft_ιMulti {j : ℕ} (d₁ d₂ : Module.Dual R (stdSpace n R))
    (v : Fin (j + 2) → stdSpace n R) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R))) d₁
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R))) d₂
        (ExteriorAlgebra.ιMulti R (j + 2) v)) =
      ∑ p : Fin (j + 2), ∑ q ∈ Finset.Ioi p,
        ((-1 : R) ^ (p.val + q.val) * (d₁ (v p) * d₂ (v q) - d₂ (v p) * d₁ (v q))) •
          ExteriorAlgebra.ιMulti R j (v ∘ removePair p q) := by
  rw [TauCeti.ExteriorAlgebra.contractLeft_ιMulti, map_sum]
  simp_rw [map_smul, TauCeti.ExteriorAlgebra.contractLeft_ιMulti, Finset.smul_sum, smul_smul]
  have hterm (b : Fin (j + 2)) (t : Fin (j + 1)) :
      ((-1 : R) ^ b.val * d₂ (v b)) * ((-1 : R) ^ t.val * d₁ (b.removeNth v t)) =
        (-1 : R) ^ (b.val + t.val) * (d₁ (v (b.succAbove t)) * d₂ (v b)) := by
    rw [Fin.removeNth_apply, pow_add]; ring
  simp_rw [hterm]
  have hsplit (b : Fin (j + 2)) :
      (∑ t : Fin (j + 1),
        ((-1 : R) ^ (b.val + t.val) * (d₁ (v (b.succAbove t)) * d₂ (v b))) •
          ExteriorAlgebra.ιMulti R j (t.removeNth (b.removeNth v))) =
      (∑ t ∈ Finset.univ.filter (fun t : Fin (j + 1) ↦ t.castSucc < b),
        ((-1 : R) ^ (b.val + t.val) * (d₁ (v (b.succAbove t)) * d₂ (v b))) •
          ExteriorAlgebra.ιMulti R j (t.removeNth (b.removeNth v))) +
      (∑ t ∈ Finset.univ.filter (fun t : Fin (j + 1) ↦ ¬t.castSucc < b),
        ((-1 : R) ^ (b.val + t.val) * (d₁ (v (b.succAbove t)) * d₂ (v b))) •
          ExteriorAlgebra.ιMulti R j (t.removeNth (b.removeNth v))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [hsplit, Finset.sum_add_distrib]
  let P := (Finset.univ : Finset (Fin (j + 2) × Fin (j + 2))).filter (fun pq ↦ pq.1 < pq.2)
  let F : (Σ _ : Fin (j + 2), Fin (j + 1)) → ExteriorAlgebra R (stdSpace n R) := fun x ↦
    ((-1 : R) ^ (x.1.val + x.2.val) * (d₁ (v (x.1.succAbove x.2)) * d₂ (v x.1))) •
      ExteriorAlgebra.ιMulti R j (x.2.removeNth (x.1.removeNth v))
  have h1 :
      (∑ b : Fin (j + 2), ∑ t ∈ Finset.univ.filter (fun t : Fin (j + 1) ↦ t.castSucc < b),
        ((-1 : R) ^ (b.val + t.val) * (d₁ (v (b.succAbove t)) * d₂ (v b))) •
          ExteriorAlgebra.ιMulti R j (t.removeNth (b.removeNth v))) =
      ∑ pq ∈ P,
        ((-1 : R) ^ (pq.1.val + pq.2.val) * (d₁ (v pq.1) * d₂ (v pq.2))) •
          ExteriorAlgebra.ιMulti R j (v ∘ removePair pq.1 pq.2) := by
    let S₁ : Finset (Σ _ : Fin (j + 2), Fin (j + 1)) :=
      Finset.univ.sigma fun b ↦ Finset.univ.filter (fun t : Fin (j + 1) ↦ t.castSucc < b)
    have hsig1 :
        ∑ x ∈ S₁, F x =
          ∑ b : Fin (j + 2), ∑ t ∈ Finset.univ.filter (fun t : Fin (j + 1) ↦ t.castSucc < b),
            F ⟨b, t⟩ :=
      Finset.sum_sigma _ _ _
    change ∑ b : Fin (j + 2), ∑ t ∈ Finset.univ.filter (fun t : Fin (j + 1) ↦ t.castSucc < b),
      F ⟨b, t⟩ = _
    rw [← hsig1]
    refine Finset.sum_bij (fun x _ ↦ (x.1.succAbove x.2, x.1)) ?_ ?_ ?_ ?_
    · rintro ⟨b, t⟩ hx
      simp only [S₁, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
      simp [P, Fin.succAbove_of_castSucc_lt _ _ hx, hx]
    · rintro ⟨b₁, t₁⟩ hx₁ ⟨b₂, t₂⟩ hx₂ heq
      simp only [S₁, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx₁ hx₂
      rcases Prod.mk.inj heq with ⟨ht, rfl⟩
      rw [Fin.succAbove_of_castSucc_lt _ _ hx₁, Fin.succAbove_of_castSucc_lt _ _ hx₂,
        Fin.castSucc_inj] at ht
      subst ht; rfl
    · rintro ⟨p, q⟩ hpq
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      refine ⟨⟨q, p.castPred (Fin.ne_last_of_lt hpq)⟩, by simp [S₁, Fin.lt_def, hpq],
        by simp [Fin.succAbove_castPred_of_lt q p hpq]⟩
    · rintro ⟨b, t⟩ hx
      simp only [S₁, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
      have hpq : b.succAbove t < b := by rw [Fin.succAbove_of_castSucc_lt _ _ hx]; exact hx
      have htv : (b.succAbove t).val = t.val := by rw [Fin.succAbove_of_castSucc_lt _ _ hx]; rfl
      have hrem : t.removeNth (b.removeNth v) = v ∘ removePair (b.succAbove t) b := by
        rw [removePair_of_lt_eq_castPred hpq]
        have htp : t = (b.succAbove t).castPred (Fin.ne_last_of_lt hpq) :=
          Fin.ext (by simp [htv])
        rw [← htp]; rfl
      dsimp only [F]
      rw [htv, add_comm b.val t.val, hrem]
  have h2 :
      (∑ b : Fin (j + 2), ∑ t ∈ Finset.univ.filter (fun t : Fin (j + 1) ↦ ¬t.castSucc < b),
        ((-1 : R) ^ (b.val + t.val) * (d₁ (v (b.succAbove t)) * d₂ (v b))) •
          ExteriorAlgebra.ιMulti R j (t.removeNth (b.removeNth v))) =
      ∑ pq ∈ P,
        (-((-1 : R) ^ (pq.1.val + pq.2.val) * (d₂ (v pq.1) * d₁ (v pq.2)))) •
          ExteriorAlgebra.ιMulti R j (v ∘ removePair pq.1 pq.2) := by
    let S₂ : Finset (Σ _ : Fin (j + 2), Fin (j + 1)) :=
      Finset.univ.sigma fun b ↦ Finset.univ.filter (fun t : Fin (j + 1) ↦ ¬t.castSucc < b)
    have hsig2 :
        ∑ x ∈ S₂, F x =
          ∑ b : Fin (j + 2), ∑ t ∈ Finset.univ.filter (fun t : Fin (j + 1) ↦ ¬t.castSucc < b),
            F ⟨b, t⟩ :=
      Finset.sum_sigma _ _ _
    change ∑ b : Fin (j + 2), ∑ t ∈ Finset.univ.filter (fun t : Fin (j + 1) ↦ ¬t.castSucc < b),
      F ⟨b, t⟩ = _
    rw [← hsig2]
    refine Finset.sum_bij (fun x _ ↦ (x.1, x.1.succAbove x.2)) ?_ ?_ ?_ ?_
    · rintro ⟨b, t⟩ hx
      simp only [S₂, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, Fin.not_lt]
        at hx
      simp [P, Fin.succAbove_of_le_castSucc _ _ hx,
        Fin.lt_of_le_of_lt hx Fin.castSucc_lt_succ]
    · rintro ⟨b₁, t₁⟩ _ ⟨b₂, t₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨rfl, ht⟩
      rw [Fin.succAbove_right_inj] at ht; subst ht; rfl
    · rintro ⟨p, q⟩ hpq
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      refine ⟨⟨p, q.pred (Fin.ne_zero_of_lt hpq)⟩, by simp [S₂, Fin.lt_def]; omega,
        by simp [Fin.succAbove_pred_of_lt p q hpq]⟩
    · rintro ⟨b, t⟩ hx
      simp only [S₂, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, Fin.not_lt]
        at hx
      have hpq : b < b.succAbove t := by
        rw [Fin.succAbove_of_le_castSucc _ _ hx]
        exact Fin.lt_of_le_of_lt hx Fin.castSucc_lt_succ
      have hqv : (b.succAbove t).val = t.val + 1 := by rw [Fin.succAbove_of_le_castSucc _ _ hx]; rfl
      have hrem : t.removeNth (b.removeNth v) = v ∘ removePair b (b.succAbove t) := by
        rw [removePair_of_lt hpq]
        have hqt : t = (b.succAbove t).pred (Fin.ne_zero_of_lt hpq) := Fin.ext (by simp [hqv])
        rw [← hqt]; rfl
      have hpow : (-1 : R) ^ (b.val + t.val) = -(-1 : R) ^ (b.val + (b.succAbove t).val) := by
        rw [hqv, ← add_assoc, pow_succ, mul_neg_one, neg_neg]
      dsimp only [F]
      rw [hpow, hrem]; congr 1; ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hsumP :
      ∀ f : Fin (j + 2) × Fin (j + 2) → ExteriorAlgebra R (stdSpace n R),
        ∑ pq ∈ P, f pq = ∑ p : Fin (j + 2), ∑ q ∈ Finset.Ioi p, f (p, q) := by
    intro f; dsimp only [P]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext q; simp [Finset.mem_Ioi]) fun _ _ ↦ rfl
  rw [hsumP]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← add_smul]; congr 1; ring

/-- **Explicit contraction formula**:
`θ_{j+2}(v₀ ∧ ⋯ ∧ v_{j+1}) = ∑_{p < q} (-1)^{p + q + 1} (v_p ⬝ᵥ symplecticBar v_q)`
`(v ∘ removePair p q)`. -/
theorem symplecticContract_ιMulti {j : ℕ} (v : Fin (j + 2) → stdSpace n R) :
    symplecticContract n R (j + 2) (exteriorPower.ιMulti R (j + 2) v) =
      ∑ p : Fin (j + 2), ∑ q ∈ Finset.Ioi p,
        ((-1 : R) ^ (p.val + q.val + 1) * (v p ⬝ᵥ symplecticBar n R (v q))) •
          exteriorPower.ιMulti R j (v ∘ removePair p q) := by
  apply Subtype.ext
  change extAlgContract n R (ExteriorAlgebra.ιMulti R (j + 2) v) = _
  rw [extAlgContract_apply]
  have hcoord (p : Fin n ⊕ Fin n) (u : stdSpace n R) :
      (Pi.basisFun R (Fin n ⊕ Fin n)).coord p u = u p := by simp
  simp_rw [contractLeft_contractLeft_ιMulti, hcoord]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Ioi _)]
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_smul, ← neg_smul]; congr 1
  have hdot :
      v p ⬝ᵥ symplecticBar n R (v q) =
        ∑ i : Fin n, (v p (.inl i) * v q (.inr i) - v p (.inr i) * v q (.inl i)) := by
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [symplecticBar_inl, symplecticBar_inr, mul_neg, sub_eq_add_neg,
      Finset.sum_add_distrib]
  rw [hdot, Finset.mul_sum, pow_succ, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_symplecticBar_lie_add {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hX : X ∈ sp (Fin n) R) (u w : stdSpace n R) :
    (X *ᵥ u) ⬝ᵥ symplecticBar n R w + u ⬝ᵥ symplecticBar n R (X *ᵥ w) = 0 := by
  have hbar (z : stdSpace n R) : symplecticBar n R z = -(Matrix.J (Fin n) R *ᵥ z) := by
    rw [symplecticBar_eq_vecMul_J, Matrix.J_mulVec, neg_neg]
  rw [hbar, hbar, dotProduct_neg, dotProduct_neg]
  have hsp := (mem_sp (l := Fin n) (R := R) X).mp hX
  have h1 : (X *ᵥ u) ⬝ᵥ (Matrix.J (Fin n) R *ᵥ w) =
      u ⬝ᵥ ((Xᵀ * Matrix.J (Fin n) R) *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec]
  rw [h1, Matrix.mulVec_mulVec]
  calc
    -(u ⬝ᵥ ((Xᵀ * Matrix.J (Fin n) R) *ᵥ w)) + -(u ⬝ᵥ ((Matrix.J (Fin n) R * X) *ᵥ w))
      = -(u ⬝ᵥ (((Xᵀ * Matrix.J (Fin n) R) + (Matrix.J (Fin n) R * X)) *ᵥ w)) := by
        rw [Matrix.add_mulVec, dotProduct_add]; ring
    _ = 0 := by rw [hsp, neg_add_cancel, zero_mulVec, dotProduct_zero, neg_zero]

/-- The symplectic contraction `θ_j` is `sp (Fin n) R`-equivariant. -/
@[simp]
theorem symplecticContract_lie (j : ℕ) (X : sp (Fin n) R) (x : ⋀[R]^j (stdSpace n R)) :
    symplecticContract n R j ⁅X, x⁆ = ⁅X, symplecticContract n R j x⁆ := by
  rcases j with _ | _ | m
  · simp
  · have hx1 : symplecticContract n R (0 + 1) x = 0 := symplecticContract_one n R x
    have hx2 : symplecticContract n R (0 + 1) ⁅X, x⁆ = 0 := symplecticContract_one n R ⁅X, x⁆
    rw [hx1, hx2, lie_zero]
  · have hmem :
        x ∈ Submodule.span R
          (Set.range (exteriorPower.ιMulti R (m + 2) (M := stdSpace n R))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hmem using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨v, rfl⟩ := hx
      rw [sp_lie_ιMulti, map_sum, symplecticContract_ιMulti]
      simp_rw [symplecticContract_ιMulti, lie_sum, lie_smul, sp_lie_ιMulti]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hpq : p < q := Finset.mem_Ioi.mp hq
      have hne : p ≠ q := hpq.ne
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase (Finset.univ.erase p) _
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ q⟩)]
      have hterm_p1 :
          ((-1 : R) ^ (p.val + q.val + 1) *
              (Function.update v p (X.val *ᵥ v p) p ⬝ᵥ
                symplecticBar n R (Function.update v p (X.val *ᵥ v p) q))) •
            exteriorPower.ιMulti R m (Function.update v p (X.val *ᵥ v p) ∘ removePair p q) =
          ((-1 : R) ^ (p.val + q.val + 1) * ((X.val *ᵥ v p) ⬝ᵥ symplecticBar n R (v q))) •
            exteriorPower.ιMulti R m (v ∘ removePair p q) := by
        rw [Function.update_self, Function.update_of_ne hne.symm]
        congr 2; funext i; exact Function.update_of_ne (removePair_ne_left hne i) _ _
      have hterm_q1 :
          ((-1 : R) ^ (p.val + q.val + 1) *
              (Function.update v q (X.val *ᵥ v q) p ⬝ᵥ
                symplecticBar n R (Function.update v q (X.val *ᵥ v q) q))) •
            exteriorPower.ιMulti R m (Function.update v q (X.val *ᵥ v q) ∘ removePair p q) =
          ((-1 : R) ^ (p.val + q.val + 1) * (v p ⬝ᵥ symplecticBar n R (X.val *ᵥ v q))) •
            exteriorPower.ιMulti R m (v ∘ removePair p q) := by
        rw [Function.update_self, Function.update_of_ne hne]
        congr 2; funext i; exact Function.update_of_ne (removePair_ne_right hne i) _ _
      have hpq_sum :
          ((-1 : R) ^ (p.val + q.val + 1) * ((X.val *ᵥ v p) ⬝ᵥ symplecticBar n R (v q))) •
              exteriorPower.ιMulti R m (v ∘ removePair p q) +
            ((-1 : R) ^ (p.val + q.val + 1) * (v p ⬝ᵥ symplecticBar n R (X.val *ᵥ v q))) •
              exteriorPower.ιMulti R m (v ∘ removePair p q) = 0 := by
        rw [← add_smul, ← mul_add, dotProduct_symplecticBar_lie_add n R X.property, mul_zero,
            zero_smul]
      have hrest :
          (∑ t ∈ (Finset.univ.erase p).erase q,
            ((-1 : R) ^ (p.val + q.val + 1) *
                (Function.update v t (X.val *ᵥ v t) p ⬝ᵥ
                  symplecticBar n R (Function.update v t (X.val *ᵥ v t) q))) •
              exteriorPower.ιMulti R m (Function.update v t (X.val *ᵥ v t) ∘ removePair p q)) =
          ((-1 : R) ^ (p.val + q.val + 1) * (v p ⬝ᵥ symplecticBar n R (v q))) •
            ∑ k : Fin m, exteriorPower.ιMulti R m
              (Function.update (v ∘ removePair p q) k (X.val *ᵥ (v ∘ removePair p q) k)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_bij (fun t ht ↦
          ((mem_range_removePair_iff hpq t).mpr
            ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1,
             (Finset.mem_erase.mp ht).1⟩).choose) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t₁ ht₁ t₂ ht₂ h
          have hspec₁ := ((mem_range_removePair_iff hpq t₁).mpr
            ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp ht₁).2).1,
             (Finset.mem_erase.mp ht₁).1⟩).choose_spec
          have hspec₂ := ((mem_range_removePair_iff hpq t₂).mpr
            ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp ht₂).2).1,
             (Finset.mem_erase.mp ht₂).1⟩).choose_spec
          rw [← hspec₁, ← hspec₂, h]
        · intro k _
          refine ⟨removePair p q k, Finset.mem_erase.mpr ⟨removePair_ne_right hne k,
            Finset.mem_erase.mpr ⟨removePair_ne_left hne k, Finset.mem_univ _⟩⟩,
            removePair_injective p q ((mem_range_removePair_iff hpq (removePair p q k)).mpr
              ⟨removePair_ne_left hne k, removePair_ne_right hne k⟩).choose_spec⟩
        · intro t ht
          have htp : t ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have htq : t ≠ q := (Finset.mem_erase.mp ht).1
          set k := ((mem_range_removePair_iff hpq t).mpr ⟨htp, htq⟩).choose
          have hk : removePair p q k = t :=
            ((mem_range_removePair_iff hpq t).mpr ⟨htp, htq⟩).choose_spec
          rw [Function.update_of_ne htp.symm, Function.update_of_ne htq.symm]
          congr 2; funext i
          by_cases hik : i = k
          · subst hik; simp [hk]
          · have : removePair p q i ≠ t := by rw [← hk]; exact (removePair_injective p q).ne hik
            simp [Function.update_of_ne hik, Function.update_of_ne this]
      rw [hterm_p1, hterm_q1, ← add_assoc, hpq_sum, zero_add, hrest]
    | zero => simp
    | add y z _ _ hy hz => rw [lie_add, map_add, hy, hz, map_add, lie_add]
    | smul c y _ hy => rw [lie_smul, map_smul, hy, map_smul, lie_smul]

/-- The symplectic contraction `θ_j` bundled as a `sp (Fin n) R`-module homomorphism. -/
noncomputable def symplecticContractHom (j : ℕ) :
    ⋀[R]^j (stdSpace n R) →ₗ⁅R, sp (Fin n) R⁆ ⋀[R]^(j - 2) (stdSpace n R) where
  __ := symplecticContract n R j
  map_lie' {X x} := symplecticContract_lie n R j X x

@[simp]
theorem symplecticContractHom_apply (j : ℕ) (x : ⋀[R]^j (stdSpace n R)) :
    symplecticContractHom n R j x = symplecticContract n R j x := by
  rfl

@[simp]
theorem symplecticContractHom_toLinearMap (j : ℕ) :
    (symplecticContractHom n R j : ⋀[R]^j (stdSpace n R) →ₗ[R] ⋀[R]^(j - 2) (stdSpace n R)) =
      symplecticContract n R j := by
  rfl

@[simp]
theorem symplecticContractHom_zero : symplecticContractHom n R 0 = 0 := by
  ext x; exact congrArg Subtype.val (symplecticContract_zero n R x)

@[simp]
theorem symplecticContractHom_one : symplecticContractHom n R 1 = 0 := by
  ext x; exact congrArg Subtype.val (symplecticContract_one n R x)

/-! ### Lefschetz insertion and commutation relation with contraction -/

/-- The canonical symplectic bivector `∑_{i=0}^{n-1} e_{inl i} ∧ e_{inr i}` in
`ExteriorAlgebra R (stdSpace n R)`. -/
noncomputable def symplecticBivector : ExteriorAlgebra R (stdSpace n R) :=
  ∑ i : Fin n,
    ExteriorAlgebra.ι R (Pi.single (.inl i) 1) *
      ExteriorAlgebra.ι R (Pi.single (.inr i) 1)

/-- Explicit sum expansion of `symplecticBivector`. -/
theorem symplecticBivector_def :
    symplecticBivector n R =
      ∑ i : Fin n,
        ExteriorAlgebra.ι R (Pi.single (.inl i) 1) *
          ExteriorAlgebra.ι R (Pi.single (.inr i) 1) := by
  rfl

/-- `symplecticBivector n R` has exterior degree `2`. -/
theorem symplecticBivector_mem :
    symplecticBivector n R ∈ ⋀[R]^2 (stdSpace n R) := by
  rw [symplecticBivector, ExteriorAlgebra.exteriorPower, pow_two]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

/-- Left multiplication by `symplecticBivector` raises exterior degree by `2`. -/
theorem symplecticBivector_mul_mem {d : ℕ} {x : ExteriorAlgebra R (stdSpace n R)}
    (hx : x ∈ ⋀[R]^d (stdSpace n R)) :
    symplecticBivector n R * x ∈ ⋀[R]^(d + 2) (stdSpace n R) := by
  rw [add_comm]
  exact SetLike.mul_mem_graded (symplecticBivector_mem n R) hx

/-- The Lefschetz operator `L(x) = Ω ∧ x` on `ExteriorAlgebra R (stdSpace n R)`. -/
noncomputable def lefschetzMap :
    ExteriorAlgebra R (stdSpace n R) →ₗ[R] ExteriorAlgebra R (stdSpace n R) :=
  LinearMap.mulLeft R (symplecticBivector n R)

/-- Unapplied definition of `lefschetzMap`. -/
theorem lefschetzMap_def :
    lefschetzMap n R = LinearMap.mulLeft R (symplecticBivector n R) := by
  rfl

@[simp]
theorem lefschetzMap_apply (x : ExteriorAlgebra R (stdSpace n R)) :
    lefschetzMap n R x = symplecticBivector n R * x := by
  rfl

/-- `lefschetzMap n R ^ s` maps `⋀[R]^d (stdSpace n R)` into `⋀[R]^(d + 2 * s) (stdSpace n R)`. -/
theorem lefschetzMap_pow_mem (s d : ℕ) {x : ExteriorAlgebra R (stdSpace n R)}
    (hx : x ∈ ⋀[R]^d (stdSpace n R)) :
    (lefschetzMap n R ^ s) x ∈ ⋀[R]^(d + 2 * s) (stdSpace n R) := by
  induction s with
  | zero => simpa using hx
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_add, ← add_assoc, lefschetzMap_apply]
    exact symplecticBivector_mul_mem n R ih

private lemma sum_ι_mul_contractLeft_coord {d : ℕ} {x : ExteriorAlgebra R (stdSpace n R)}
    (hx : x ∈ ⋀[R]^d (stdSpace n R)) :
    ∑ p : Fin n ⊕ Fin n,
      ExteriorAlgebra.ι R (Pi.single p (1 : R)) *
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
          (stdCoord n R p) x =
      (d : R) • x := by
  simpa [stdCoord, Pi.basisFun_apply, Nat.cast_smul_eq_nsmul] using
    (Pi.basisFun R (Fin n ⊕ Fin n)).sum_ι_mul_contractLeft_coord hx

/-- Commutation relation `Θ(Ω ∧ x) = (n - d) x + Ω ∧ Θ(x)` on `x ∈ ⋀[R]^d (stdSpace n R)`. -/
theorem extAlgContract_symplecticBivector_mul {d : ℕ} {x : ExteriorAlgebra R (stdSpace n R)}
    (hx : x ∈ ⋀[R]^d (stdSpace n R)) :
    extAlgContract n R (symplecticBivector n R * x) =
      ((n : R) - (d : R)) • x + symplecticBivector n R * extAlgContract n R x := by
  have hcontract (y : ExteriorAlgebra R (stdSpace n R)) :
      extAlgContract n R y =
        - ∑ i : Fin n,
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
            (stdCoord n R (.inl i))
            (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
              (stdCoord n R (.inr i)) y) := by
    simp [extAlgContract]
  rw [hcontract, symplecticBivector, Finset.sum_mul]
  simp_rw [map_sum]
  have hterm (m i : Fin n) :
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
        (stdCoord n R (.inl m))
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
          (stdCoord n R (.inr m))
          ((ExteriorAlgebra.ι R (Pi.single (.inl i) 1) *
            ExteriorAlgebra.ι R (Pi.single (.inr i) 1)) * x)) =
      (if m = i then -x + ExteriorAlgebra.ι R (Pi.single (.inl i) 1) *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
            (stdCoord n R (.inl i)) x +
          ExteriorAlgebra.ι R (Pi.single (.inr i) 1) *
            CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
              (stdCoord n R (.inr i)) x else 0) +
        (ExteriorAlgebra.ι R (Pi.single (.inl i) 1) *
          ExteriorAlgebra.ι R (Pi.single (.inr i) 1)) *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
            (stdCoord n R (.inl m))
            (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
              (stdCoord n R (.inr m)) x) := by
    have hι : ∀ v : stdSpace n R, ExteriorAlgebra.ι R v =
        CliffordAlgebra.ι (0 : QuadraticForm R (stdSpace n R)) v := fun _ ↦ rfl
    simp_rw [hι]
    rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, stdCoord_single,
      CliffordAlgebra.contractLeft_ι_mul, stdCoord_single]
    simp only [reduceCtorEq, ↓reduceIte, zero_smul, zero_sub, Sum.inr.injEq, map_neg]
    rw [CliffordAlgebra.contractLeft_ι_mul, stdCoord_single, map_sub, map_smul,
      CliffordAlgebra.contractLeft_ι_mul, stdCoord_single]
    simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, zero_smul, zero_sub, sub_neg_eq_add]
    by_cases hmi : m = i
    · subst hmi
      simp only [↓reduceIte, one_smul, mul_add, mul_assoc, neg_sub]
      abel
    · simp [hmi, mul_assoc]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hnum := sum_ι_mul_contractLeft_coord n R hx
  rw [Fintype.sum_sum_type] at hnum
  have hsum1 :
      (∑ x_1 : Fin n, -x +
          ∑ x_1 : Fin n, ExteriorAlgebra.ι R (Pi.single (.inl x_1) 1) *
            CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
              (stdCoord n R (.inl x_1)) x +
        ∑ x_1 : Fin n, ExteriorAlgebra.ι R (Pi.single (.inr x_1) 1) *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
            (stdCoord n R (.inr x_1)) x) =
      -((n : R) • x) + (d : R) • x := by
    rw [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul R, add_assoc, hnum]
  have hsum2 :
      (∑ x_1 : Fin n, ∑ i : Fin n,
        ExteriorAlgebra.ι R (Pi.single (.inl i) 1) * ExteriorAlgebra.ι R (Pi.single (.inr i) 1) *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
            (stdCoord n R (.inl x_1))
            (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (stdSpace n R)))
              (stdCoord n R (.inr x_1)) x)) =
      -(symplecticBivector n R * extAlgContract n R x) := by
    rw [hcontract, mul_neg, neg_neg, symplecticBivector, Finset.sum_mul, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum1, hsum2, sub_smul]
  abel

/-- **Lefschetz–contraction commutation formula**: for `1 ≤ s` and `x ∈ ⋀[R]^d (stdSpace n R)`,
`Θ(L^s x) = s (n - d - s + 1) L^{s - 1} x + L^s (Θ x)`. -/
theorem extAlgContract_lefschetzMap_pow (s : ℕ) (hs : 1 ≤ s) (d : ℕ)
    {x : ExteriorAlgebra R (stdSpace n R)} (hx : x ∈ ⋀[R]^d (stdSpace n R)) :
    extAlgContract n R ((lefschetzMap n R ^ s) x) =
      ((s : R) * ((n : R) - (d : R) - (s : R) + 1)) • (lefschetzMap n R ^ (s - 1)) x +
        (lefschetzMap n R ^ s) (extAlgContract n R x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  clear hs
  induction m with
  | zero =>
    simpa using extAlgContract_symplecticBivector_mul n R hx
  | succ m ih =>
    have hpow : (lefschetzMap n R ^ (m + 2)) x =
        symplecticBivector n R * (lefschetzMap n R ^ (m + 1)) x := by
      rw [pow_succ', mul_apply_eq_comp, lefschetzMap_apply]
    have him := ih
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at him ⊢
    have hL : ∀ z, symplecticBivector n R * z = lefschetzMap n R z := fun _ ↦ rfl
    have hpow1 : lefschetzMap n R ((lefschetzMap n R ^ m) x) = (lefschetzMap n R ^ (m + 1)) x := by
      rw [← mul_apply_eq_comp, ← pow_succ']
    have hpow2 : lefschetzMap n R ((lefschetzMap n R ^ (m + 1)) (extAlgContract n R x)) =
        (lefschetzMap n R ^ (m + 2)) (extAlgContract n R x) := by
      rw [← mul_apply_eq_comp, ← pow_succ']
    rw [hpow, extAlgContract_symplecticBivector_mul n R (lefschetzMap_pow_mem n R (m + 1) d hx),
      him, hL, map_add, map_smul, hpow1, hpow2, ← add_assoc, ← add_smul]
    congr 2; push_cast; ring

end Contraction

section Surjectivity

variable (n : ℕ) (K : Type*) [Field K] [CharZero K]

omit [CharZero K] in
private lemma extAlgContract_pow_eq_zero (d : ℕ) :
    ∀ {x : ExteriorAlgebra K (stdSpace n K)}, x ∈ ⋀[K]^d (stdSpace n K) →
      (extAlgContract n K ^ (d + 1)) x = 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x hx
    rcases d with _ | _ | m
    · rw [pow_one]
      have h0 : extAlgContract n K x =
          ((symplecticContract n K 0 ⟨x, hx⟩ : ⋀[K]^0 (stdSpace n K)) :
            ExteriorAlgebra K (stdSpace n K)) := rfl
      rw [h0, symplecticContract_zero]; rfl
    · rw [pow_succ, mul_apply_eq_comp]
      have h1 : extAlgContract n K x =
          ((symplecticContract n K 1 ⟨x, hx⟩ : ⋀[K]^0 (stdSpace n K)) :
            ExteriorAlgebra K (stdSpace n K)) := rfl
      rw [h1, symplecticContract_one]; simp
    · have hx' : extAlgContract n K x ∈ ⋀[K]^m (stdSpace n K) :=
        extAlgContract_mem_exteriorPower n K (m + 2) hx
      have ihm := ih m (by omega) hx'
      have hpow : (extAlgContract n K ^ (m + 1 + 1 + 1)) x =
          extAlgContract n K ((extAlgContract n K ^ (m + 1)) (extAlgContract n K x)) := by
        rw [pow_succ', mul_apply_eq_comp, pow_succ, mul_apply_eq_comp]
      rw [hpow, ihm, map_zero]

private lemma exists_extAlgContract_eq_lefschetzMap_pow (r : ℕ) :
    ∀ (s d : ℕ) (_ : 1 ≤ s) (_ : d + s ≤ n) {x : ExteriorAlgebra K (stdSpace n K)},
      x ∈ ⋀[K]^d (stdSpace n K) → (extAlgContract n K ^ r) x = 0 →
      ∃ y ∈ ⋀[K]^(d + 2 * s) (stdSpace n K),
        extAlgContract n K y = (lefschetzMap n K ^ (s - 1)) x := by
  induction r with
  | zero =>
    intro s d _ _ x _ hrx
    rw [pow_zero, one_apply_eq_self] at hrx
    exact ⟨0, zero_mem _, by rw [map_zero, hrx, map_zero]⟩
  | succ r ih =>
    intro s d hs hbound x hx hrx
    have hcoeff_ne : (s : K) * ((n : K) - (d : K) - (s : K) + 1) ≠ 0 := by
      have hs0 : (s : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpos : (0 : ℤ) < (n : ℤ) - (d : ℤ) - (s : ℤ) + 1 := by omega
      have h2 : ((n : K) - (d : K) - (s : K) + 1) =
          (((n : ℤ) - (d : ℤ) - (s : ℤ) + 1 : ℤ) : K) := by push_cast; ring
      rw [h2]; exact mul_ne_zero hs0 (Int.cast_ne_zero.mpr hpos.ne')
    have hz : ∃ z ∈ ⋀[K]^(d + 2 * s) (stdSpace n K),
        extAlgContract n K z = (lefschetzMap n K ^ s) (extAlgContract n K x) := by
      rcases d with _ | _ | d'
      · have h0 : extAlgContract n K x = 0 := by
          have : extAlgContract n K x =
              ((symplecticContract n K 0 ⟨x, hx⟩ : ⋀[K]^0 (stdSpace n K)) :
                ExteriorAlgebra K (stdSpace n K)) := rfl
          rw [this, symplecticContract_zero]; rfl
        exact ⟨0, zero_mem _, by rw [h0, map_zero, map_zero]⟩
      · have h1 : extAlgContract n K x = 0 := by
          have : extAlgContract n K x =
              ((symplecticContract n K 1 ⟨x, hx⟩ : ⋀[K]^0 (stdSpace n K)) :
                ExteriorAlgebra K (stdSpace n K)) := rfl
          rw [this, symplecticContract_one]; rfl
        exact ⟨0, zero_mem _, by rw [h1, map_zero, map_zero]⟩
      · have hx' : extAlgContract n K x ∈ ⋀[K]^d' (stdSpace n K) :=
          extAlgContract_mem_exteriorPower n K (d' + 2) hx
        have hrx' : (extAlgContract n K ^ r) (extAlgContract n K x) = 0 := by
          rwa [← mul_apply_eq_comp, ← pow_succ]
        obtain ⟨z, hzmem, hzeq⟩ := ih (s + 1) d' (by omega) (by omega) hx' hrx'
        have hdeg : d' + 2 * (s + 1) = d' + 2 + 2 * s := by omega
        rw [hdeg] at hzmem
        exact ⟨z, hzmem, by simpa [Nat.add_sub_cancel] using hzeq⟩
    obtain ⟨z, hzmem, hzeq⟩ := hz
    set c : K := (s : K) * ((n : K) - (d : K) - (s : K) + 1)
    refine ⟨c⁻¹ • ((lefschetzMap n K ^ s) x - z),
      Submodule.smul_mem _ _ (sub_mem (lefschetzMap_pow_mem n K s d hx) hzmem), ?_⟩
    rw [map_smul, map_sub, extAlgContract_lefschetzMap_pow n K s hs d hx, hzeq,
      add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul]

/-- **Surjectivity of `symplecticContract n K j`** for `2 ≤ j ≤ n + 1`. -/
theorem symplecticContract_surjective {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n + 1) :
    Function.Surjective (symplecticContract n K j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj2
  intro y
  have hy_pow : (y : ExteriorAlgebra K (stdSpace n K)) ∈ ⋀[K]^d (stdSpace n K) := by
    simpa only [Nat.add_sub_cancel] using y.property
  obtain ⟨x, hxmem, hxeq⟩ := exists_extAlgContract_eq_lefschetzMap_pow n K (d + 1) 1 d
    (le_refl 1) (by omega) hy_pow (extAlgContract_pow_eq_zero n K d hy_pow)
  rw [mul_one] at hxmem
  refine ⟨⟨x, hxmem⟩, Subtype.ext ?_⟩
  change extAlgContract n K x = (y : ExteriorAlgebra K (stdSpace n K))
  simpa using hxeq

/-- **Surjectivity of `symplecticContractHom n K j`** for `2 ≤ j ≤ n + 1`. -/
theorem symplecticContractHom_surjective {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n + 1) :
    Function.Surjective (symplecticContractHom n K j) :=
  symplecticContract_surjective n K hj2 hjn

/-- **Dimension formula for `ker(θ_j)`**:
`dim_K ker(θ_j) = (2n choose j) - (2n choose (j - 2))` for `2 ≤ j ≤ n + 1`. -/
theorem finrank_ker_symplecticContract {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n + 1) :
    Module.finrank K (symplecticContractHom n K j).ker =
      (2 * n).choose j - (2 * n).choose (j - 2) := by
  have hsurj : Function.Surjective (symplecticContract n K j) :=
    symplecticContract_surjective n K hj2 hjn
  have hrk := LinearMap.finrank_range_add_finrank_ker (symplecticContract n K j)
  have hstd : Module.finrank K (stdSpace n K) = 2 * n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hrange : Module.finrank K (LinearMap.range (symplecticContract n K j)) =
      (2 * n).choose (j - 2) := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, exteriorPower.finrank_eq, hstd]
  have hdom : Module.finrank K (⋀[K]^j (stdSpace n K)) = (2 * n).choose j := by
    rw [exteriorPower.finrank_eq, hstd]
  have hker : Module.finrank K (symplecticContractHom n K j).ker =
      Module.finrank K (LinearMap.ker (symplecticContract n K j)) :=
    rfl
  rw [hrange, hdom] at hrk; rw [hker]; omega

end Surjectivity

end LieAlgebra.Symplectic
