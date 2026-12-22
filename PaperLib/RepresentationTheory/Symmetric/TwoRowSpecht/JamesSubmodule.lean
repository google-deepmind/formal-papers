/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.Basic
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.SimpleHead
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.SpechtSeries
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.StandardBasis
public import TauCeti.RepresentationTheory.Symmetric.Factorization
public import TauCeti.RingTheory.CompositionSeries.Multiplicity

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.RepresentationTheory.Symmetric.Dominance
import TauCeti.RingTheory.CompositionSeries.Additivity

/-!
# James's Submodule Theorem, Simple Heads, and Two-Row Composition Multiplicities

This module develops the characteristic-free form of James's submodule theorem, constructs the
unique simple heads `D^{(m - i, i)}` of two-row Specht modules for `2 * i < m` over an arbitrary
field `F`, and establishes their pairwise non-isomorphism and fundamental Jordan–Hölder
multiplicities:

1. **Characteristic-free James's submodule theorem**:
   Over any commutative ring `R`, the column antisymmetrizer `b_t` is self-adjoint for the tabloid
   form and satisfies `b_t · v = ⟨v, e_t⟩ • e_t` for every `v ∈ M^μ`. Over any field `F`, every
   `F[S_n]`-subrepresentation `U ≤ M^μ` satisfies `S^μ ≤ U` or `U ≤ (S^μ)^⊥`, and similarly for
   the transported two-row Specht subrepresentation `S^{(m - i, i)} ≤ M^{(m - i, i)}`.
2. **Non-vanishing of the tabloid form for `2 * i < m`**:
   For every commutative ring `R` and `2 * i < m`, there exist `(m - i, i)`-tableaux `t, t'` with
   `⟨e_t, e_{t'}⟩ = 1`.
3. **Radical `R^{(m - i, i)}` and simple head `D^{(m - i, i)}`**:
   For any field `F` and `2 * i < m`,
   `twoRowSpechtRadical F hi := S^{(m - i, i)} ∩ (S^{(m - i, i)})^⊥`
   is the unique maximal proper subrepresentation of `S^{(m - i, i)}`, so its quotient
   `twoRowSimpleHead F hi := S^{(m - i, i)} / R^{(m - i, i)}` is irreducible (`IsSimpleModule`).
   At `i = 0`, `R^{(m)} = ⊥` and `D^{(m)} ≃ S^{(m)} ≃ ⟨𝟏⟩`.
4. **Pairwise non-isomorphism and Jordan–Hölder multiplicities**:
   For `i < j` with `2 * j ≤ m`, the column antisymmetrizer of any `(m - j, j)`-tableau
   annihilates `M^{(m - i, i)}`, yielding `D^{(m - i, i)} ≇ D^{(m - j, j)}`,
   `[R^{(m - i, i)} : D^{(m - i, i)}] = 0`, `[S^{(m - i, i)} : D^{(m - i, i)}] = 1`,
   `[S^{(m - i, i)} : D^{(m - j, j)}] = 0`, and James's multiplicity formula
   `[S^{(m - 1, 1)} : D^{(m)}] = if (m : F) = 0 then 1 else 0` for `m > 2`.

## References

* Joshua E. Ducey, Colby J. Sherwood, *A representation-theoretic computation of the rank of
  $1$-intersection incidence matrices: $2$-subsets vs. $n$-subsets*, arXiv:2205.04660 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Nat

namespace SymmetricGroup

open TauCeti
open scoped SymmetricGroup

/-! ## Section 1: Characteristic-Free James's Submodule Theorem -/

section JamesSubmoduleTheorem

attribute [local instance] YoungTableau.decidablePredMemColSubgroup

/-- Characteristic-free vanishing of a column antisymmetrizer on any vector fixed by an odd
element of the column group: right multiplication by the odd element pairs even and odd column
permutations so their contributions cancel term by term over any `CommRing R`. -/
private theorem asAlgebraHom_columnAntisymmetrizer_apply_eq_zero_of_fix
    (R : Type*) [CommRing R] {μ : YoungDiagram} {V : Type*} [AddCommGroup V] [Module R V]
    (ρ : Representation R (Equiv.Perm (Fin μ.card)) V)
    (t : YoungTableau μ) {p : Equiv.Perm (Fin μ.card)}
    (hp : p ∈ YoungTableau.colSubgroup t) (hsign : Equiv.Perm.sign p = -1)
    {v : V} (hfix : ρ p v = v) :
    ρ.asAlgebraHom (YoungTableau.columnAntisymmetrizer (R := R) t) v = 0 := by
  classical
  rw [YoungTableau.asAlgebraHom_columnAntisymmetrizer_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : YoungTableau.colSubgroup t ↦ Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) = 1)]
  have hneg :
      ∑ q ∈ Finset.univ.filter
          (fun q : YoungTableau.colSubgroup t ↦
            Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) ≠ 1),
        ((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : R) •
          ρ (q : Equiv.Perm (Fin μ.card)) v =
      -(∑ q ∈ Finset.univ.filter
          (fun q : YoungTableau.colSubgroup t ↦
            Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) = 1),
        ((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : R) •
          ρ (q : Equiv.Perm (Fin μ.card)) v) := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun q _ ↦ q * ⟨p, hp⟩) ?_ ?_ ?_ ?_).symm
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [Subgroup.coe_mul, map_mul, hq, hsign, one_mul]; decide
    · intro _ _ _ _ hmul; exact mul_right_cancel hmul
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hqneg : Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) = -1 :=
        (Int.units_eq_one_or (Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)))).resolve_left hq
      refine ⟨q * ⟨p⁻¹, inv_mem hp⟩, ?_, by
        rw [mul_assoc, show (⟨p⁻¹, inv_mem hp⟩ : YoungTableau.colSubgroup t) * ⟨p, hp⟩ = 1 by
          ext; simp, mul_one]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Subgroup.coe_mul, map_mul, hqneg, Equiv.Perm.sign_inv, hsign]; simp
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [Subgroup.coe_mul, map_mul, hq, hsign, one_mul, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_one_smul, one_smul, map_mul, mul_apply_eq_comp, hfix]
  rw [hneg, add_neg_cancel]

/-- **Characteristic-free James's Lemma 4.6 on a tabloid**: over any commutative ring `R`, the
column antisymmetrizer `b_t` sends a single tabloid to `0` or `± e_t`. -/
theorem exists_asAlgebraHom_columnAntisymmetrizer_single_eq_smul_polytabloid
    (R : Type*) [CommRing R] {μ : YoungDiagram} (t : YoungTableau μ)
    (T : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)) :
    ∃ κ : R, (κ = 0 ∨ κ = 1 ∨ κ = -1) ∧
      (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (YoungTableau.columnAntisymmetrizer (R := R) t) (MonoidAlgebra.single T 1) =
        κ • YoungTableau.polytabloid (R := R) t := by
  obtain ⟨s, rfl⟩ := YoungTableau.tabloid_surjective T
  by_cases h : YoungTableau.RowMeetsColumnTwice s t
  · obtain ⟨x, y, hxy, hrow, hcol⟩ := (YoungTableau.rowMeetsColumnTwice_def _ _).mp h
    refine ⟨0, Or.inl rfl, by
      rw [zero_smul]
      refine asAlgebraHom_columnAntisymmetrizer_apply_eq_zero_of_fix R
        (permutationModule (R := R) (shapePartition μ)).ρ t
        (YoungTableau.swap_mem_colSubgroup hcol) (Equiv.Perm.sign_swap hxy) ?_
      rw [Representation.ofMulAction_single,
        YoungTableau.smul_tabloid_eq_self_iff.mpr (YoungTableau.swap_mem_rowSubgroup hrow)]⟩
  · obtain ⟨σ, rfl⟩ := YoungTableau.exists_relabel_eq t s
    rw [YoungTableau.rowMeetsColumnTwice_relabel_left_iff] at h
    obtain ⟨p, hp, q, hq, hpq⟩ :=
      Set.mem_mul.mp (YoungTableau.mem_mul_of_not_rowMeetsColumnTwice h)
    have hσ : σ = q⁻¹ * p⁻¹ := by rw [← mul_inv_rev, hpq, inv_inv]
    refine ⟨((Equiv.Perm.sign q : ℤ) : R),
      Or.inr (by rcases Int.units_eq_one_or (Equiv.Perm.sign q) with hq1 | hq1 <;> simp [hq1]), ?_⟩
    have htab : MonoidAlgebra.single (YoungTableau.tabloid (YoungTableau.relabel σ t)) (1 : R) =
        (permutationModule (R := R) (shapePartition μ)).ρ q⁻¹
          (MonoidAlgebra.single (YoungTableau.tabloid t) 1) := by
      rw [Representation.ofMulAction_single, YoungTableau.tabloid_relabel, hσ, mul_smul,
        YoungTableau.smul_tabloid_eq_self_iff.mpr (inv_mem (SetLike.mem_coe.mp hp))]
    rw [htab, ← Representation.asAlgebraHom_single_one
        (permutationModule (R := R) (shapePartition μ)).ρ,
      ← mul_apply_eq_comp, ← map_mul,
      YoungTableau.mul_columnAntisymmetrizer_right t ⟨q⁻¹, inv_mem (SetLike.mem_coe.mp hq)⟩,
      Equiv.Perm.sign_inv, map_smul, LinearMap.smul_apply, ← YoungTableau.polytabloid_def]

/-- **Characteristic-free James's Lemma on `M^μ`**: over any commutative ring `R`, the column
antisymmetrizer `b_t` maps every vector `v ∈ M^μ` into the line `R · e_t`. -/
theorem exists_asAlgebraHom_columnAntisymmetrizer_eq_smul_polytabloid
    (R : Type*) [CommRing R] {μ : YoungDiagram} (t : YoungTableau μ)
    (v : (permutationModule (R := R) (shapePartition μ)).V) :
    ∃ κ : R,
      (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (YoungTableau.columnAntisymmetrizer (R := R) t) v =
        κ • YoungTableau.polytabloid (R := R) t := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨κ₁, h₁⟩ := hx; obtain ⟨κ₂, h₂⟩ := hy
    exact ⟨κ₁ + κ₂, by rw [map_add, h₁, h₂, add_smul]⟩
  | single T r =>
    obtain ⟨κ, _, hκ⟩ :=
      exists_asAlgebraHom_columnAntisymmetrizer_single_eq_smul_polytabloid R t T
    refine ⟨r * κ, ?_⟩
    have hs : MonoidAlgebra.single T r = r • MonoidAlgebra.single T (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, hκ, smul_smul]

/-- **Self-adjointness of `b_t`**: over any commutative ring `R`, the column antisymmetrizer
`columnAntisymmetrizer t` is self-adjoint for the tabloid bilinear form `tabloidForm`. -/
theorem tabloidForm_asAlgebraHom_columnAntisymmetrizer
    (R : Type*) [CommRing R] {μ : YoungDiagram} (t : YoungTableau μ)
    (v w : (permutationModule (R := R) (shapePartition μ)).V) :
    tabloidForm (R := R) (shapePartition μ)
        ((permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
          (YoungTableau.columnAntisymmetrizer (R := R) t) v) w =
      tabloidForm (R := R) (shapePartition μ) v
        ((permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
          (YoungTableau.columnAntisymmetrizer (R := R) t) w) := by
  rw [YoungTableau.asAlgebraHom_columnAntisymmetrizer_apply,
    YoungTableau.asAlgebraHom_columnAntisymmetrizer_apply, map_sum, LinearMap.sum_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.inv (YoungTableau.colSubgroup t)) _ _ fun q ↦ ?_
  rw [map_smul, LinearMap.smul_apply, map_smul]
  simp only [Equiv.inv_apply, InvMemClass.coe_inv, Equiv.Perm.sign_inv, smul_eq_mul]
  rw [permutationForm_ofMulAction_left]

/-- **Exact formula for the column antisymmetrizer**: over any commutative ring `R`,
`b_t · v = ⟨v, e_t⟩ • e_t` for every `v ∈ M^μ`. -/
theorem asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul_polytabloid
    (R : Type*) [CommRing R] {μ : YoungDiagram} (t : YoungTableau μ)
    (v : (permutationModule (R := R) (shapePartition μ)).V) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (YoungTableau.columnAntisymmetrizer (R := R) t) v =
      tabloidForm (R := R) (shapePartition μ) v (YoungTableau.polytabloid (R := R) t) •
        YoungTableau.polytabloid (R := R) t := by
  obtain ⟨κ, hκ⟩ := exists_asAlgebraHom_columnAntisymmetrizer_eq_smul_polytabloid R t v
  have hval : tabloidForm (R := R) (shapePartition μ) v (YoungTableau.polytabloid (R := R) t) =
      κ := by
    rw [YoungTableau.polytabloid_def, ← tabloidForm_asAlgebraHom_columnAntisymmetrizer, hκ,
      map_smul, LinearMap.smul_apply, permutationForm_single_right,
      YoungTableau.polytabloid_coeff_tabloid, mul_one, smul_eq_mul, mul_one]
  rw [hval, hκ]

/-- **James's Submodule Theorem over an arbitrary field `F`**: every subrepresentation `U` of
the Young permutation module `M^μ` either contains the Specht module `S^μ` or is orthogonal to
`S^μ` for the tabloid bilinear form. -/
theorem spechtSubrepresentation_le_or_le_orthogonal
    (F : Type*) [Field F] (μ : YoungDiagram)
    (U : Subrepresentation (permutationModule (R := F) (shapePartition μ)).ρ) :
    spechtSubrepresentation (R := F) μ ≤ U ∨
      U ≤ TauCeti.orthogonalSubrepresentation (spechtSubrepresentation (R := F) μ) := by
  by_cases hex : ∃ (t : YoungTableau μ) (v : (permutationModule (R := F) (shapePartition μ)).V),
      v ∈ U.toSubmodule ∧
      tabloidForm (R := F) (shapePartition μ) v (YoungTableau.polytabloid (R := F) t) ≠ 0
  · obtain ⟨t, v, hvU, hne⟩ := hex
    refine Or.inl ?_
    have hsmul : tabloidForm (R := F) (shapePartition μ) v (YoungTableau.polytabloid (R := F) t) •
        YoungTableau.polytabloid (R := F) t ∈ U.toSubmodule := by
      rw [← asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul_polytabloid]
      exact Representation.asAlgebraHom_mem_of_forall_mem _ U.toSubmodule
        (fun g _ hv ↦ U.apply_mem_toSubmodule g hv) v hvU
        (YoungTableau.columnAntisymmetrizer (R := F) t)
    have hmem : YoungTableau.polytabloid (R := F) t ∈ U.toSubmodule := by
      have h1 := U.toSubmodule.smul_mem
        (tabloidForm (R := F) (shapePartition μ) v (YoungTableau.polytabloid (R := F) t))⁻¹ hsmul
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h1
    rw [← Subrepresentation.toSubmodule_le_toSubmodule, spechtSubrepresentation_eq_span_orbit t]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, rfl⟩
    exact U.apply_mem_toSubmodule σ hmem
  · push Not at hex
    refine Or.inr ?_
    rw [← Subrepresentation.toSubmodule_le_toSubmodule, toSubmodule_orthogonalSubrepresentation]
    intro v hv
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    rw [spechtSubrepresentation_toSubmodule] at hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨t, rfl⟩ := hx; rw [permutationForm_comm]; exact hex t v hv
    | zero => simp
    | add _ _ _ _ hx hy => simp [hx, hy]
    | smul _ _ _ hx => simp [hx]

/-- The canonical shape-partition identification `permutationModuleShapePartitionEquiv R ν`
is an isometry for `tabloidForm` over any commutative ring `R`. -/
theorem tabloidForm_permutationModuleShapePartitionEquiv
    (R : Type*) [CommRing R] {m : ℕ} (ν : m.Partition)
    (v w : (permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition ν))).V) :
    tabloidForm (R := R) ν
        (permutationModuleShapePartitionEquiv R ν v)
        (permutationModuleShapePartitionEquiv R ν w) =
      tabloidForm (R := R) (shapePartition (YoungDiagram.ofPartition ν)) v w := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  let e := permutationModuleShapePartitionEquiv R ν
  have hsingle_eq : ∀ {α : Type} {x y : α},
      MonoidAlgebra.single x (1 : R) = MonoidAlgebra.single y (1 : R) → x = y := fun {α x y} h ↦ by
    have hc := congrArg (fun z : MonoidAlgebra R α ↦ z.coeff x) h
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_true] at hc
    by_contra hne
    exact one_ne_zero (by rwa [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)] at hc)
  have hsingle : ∀ T₁ T₂,
      tabloidForm (R := R) ν
          (e (MonoidAlgebra.single T₁ (1 : R))) (e (MonoidAlgebra.single T₂ (1 : R))) =
        tabloidForm (R := R) (shapePartition (YoungDiagram.ofPartition ν))
          (MonoidAlgebra.single T₁ (1 : R)) (MonoidAlgebra.single T₂ (1 : R)) := fun T₁ T₂ ↦ by
    obtain ⟨t₁, rfl⟩ := YoungTableau.tabloid_surjective T₁
    obtain ⟨t₂, rfl⟩ := YoungTableau.tabloid_surjective T₂
    have he₁ := permutationModuleShapePartitionEquiv_single_tabloid R ν t₁
    have he₂ := permutationModuleShapePartitionEquiv_single_tabloid R ν t₂
    change tabloidForm (R := R) ν (permutationModuleShapePartitionEquiv R ν _)
      (permutationModuleShapePartitionEquiv R ν _) = _
    rw [he₁, he₂, permutationForm_single_single, permutationForm_single_single]
    have hiff : (QuotientGroup.mk ((finCongr (YoungDiagram.card_ofPartition ν)).permCongr
          (YoungTableau.rowYoungConjugator t₁)) : Equiv.Perm (Fin m) ⧸ youngSubgroup ν) =
        QuotientGroup.mk ((finCongr (YoungDiagram.card_ofPartition ν)).permCongr
          (YoungTableau.rowYoungConjugator t₂)) ↔
        YoungTableau.tabloid t₁ = YoungTableau.tabloid t₂ :=
      ⟨fun hq ↦ hsingle_eq (e.toLinearEquiv.injective
          ((he₁.trans (congrArg (fun x ↦ MonoidAlgebra.single x (1 : R)) hq)).trans he₂.symm)),
       fun hT ↦ hsingle_eq
          ((he₁.symm.trans (congrArg (fun x ↦ e (MonoidAlgebra.single x (1 : R))) hT)).trans he₂)⟩
    simp [hiff]
  induction v using MonoidAlgebra.induction_linear with
  | zero =>
    change tabloidForm (R := R) ν (e 0) _ = _
    rw [map_zero e, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  | add v₁ v₂ hv₁ hv₂ =>
    change tabloidForm (R := R) ν (e (v₁ + v₂)) _ = _
    simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) hv₁ hv₂
  | single T₁ r₁ =>
    induction w using MonoidAlgebra.induction_linear with
    | zero => change tabloidForm (R := R) ν _ (e 0) = _; rw [map_zero e, map_zero, map_zero]
    | add w₁ w₂ hw₁ hw₂ =>
      change tabloidForm (R := R) ν _ (e (w₁ + w₂)) = _
      simp only [map_add]; exact congrArg₂ (· + ·) hw₁ hw₂
    | single T₂ r₂ =>
      have hs₁ : MonoidAlgebra.single T₁ r₁ = r₁ • MonoidAlgebra.single T₁ (1 : R) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have hs₂ : MonoidAlgebra.single T₂ r₂ = r₂ • MonoidAlgebra.single T₂ (1 : R) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      change tabloidForm (R := R) ν (e _) (e _) = _
      simp only [hs₁, hs₂, map_smul, LinearMap.smul_apply, hsingle T₁ T₂]

/-- Over any field `F`, the transported two-row Specht subrepresentation `twoRowSpechtSubrep F hi`
is the image of `spechtSubrepresentation (R := F) (ofPartition (twoRow m i hi))` under
`permutationModuleShapePartitionEquiv F (twoRow m i hi)`. -/
theorem twoRowSpechtSubrep_toSubmodule_eq_map (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i ≤ m) :
    (twoRowSpechtSubrep F hi).toSubmodule =
      (spechtSubrepresentation (R := F)
        (YoungDiagram.ofPartition (Nat.Partition.twoRow m i hi))).toSubmodule.map
        (permutationModuleShapePartitionEquiv F (Nat.Partition.twoRow m i hi)).toLinearMap := by
  let ν := Nat.Partition.twoRow m i hi
  let μ := YoungDiagram.ofPartition ν
  let e := permutationModuleShapePartitionEquiv F ν
  have hle_filt : ∀ r ≤ i,
      (spechtSubrepresentation (R := F) μ).toSubmodule.map e.toLinearMap ≤
        (twoRowSpechtFiltration F hi r).toSubmodule := by
    intro r hr
    induction r with
    | zero => rw [twoRowSpechtFiltration_zero, Subrepresentation.toSubmodule_top]; exact le_top
    | succ r ih =>
      rw [← ker_twoRowInclusionHom_inf_spechtFiltration F hi hr, Subrepresentation.toSubmodule_inf]
      refine le_inf ?_ (ih (Nat.le_of_succ_le hr))
      rw [spechtSubrepresentation_toSubmodule, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      have hpoly : YoungTableau.polytabloid (R := F) t = YoungTableau.prefixPolytabloid F t i :=
        (YoungTableau.prefixPolytabloid_eq_polytabloid_of_rowLen_one_le F t
          (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one])).symm
      have hspan := YoungTableau.prefixPolytabloid_mem_span_of_le F t hr
      rw [← hpoly] at hspan
      have hker : (Submodule.span F (Set.range fun u : YoungTableau μ ↦
            YoungTableau.prefixPolytabloid F u (r + 1))).map e.toLinearMap ≤
          ((twoRowInclusionHom F hi (by omega : 2 * r ≤ m)).ker).toSubmodule := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        exact twoRowInclusionHom_prefixPolytabloid_succ_eq_zero F hi hr u
      exact hker (Submodule.mem_map_of_mem hspan)
  have hle : (spechtSubrepresentation (R := F) μ).toSubmodule.map e.toLinearMap ≤
      (twoRowSpechtSubrep F hi).toSubmodule := by
    rw [twoRowSpechtSubrep_def]; exact hle_filt i le_rfl
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [LinearEquiv.finrank_map_eq e.toLinearEquiv, finrank_spechtSubrepresentation_twoRow F hi,
    finrank_twoRowSpechtSubrep F hi]

/-- **James's Submodule Theorem for two-row partitions**: over any field `F`, every
subrepresentation `U ≤ M^{(m - i, i)}` satisfies `S^{(m - i, i)} ≤ U` or
`U ≤ (S^{(m - i, i)})^⊥`. -/
theorem twoRowSpechtSubrep_le_or_le_orthogonal
    (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i ≤ m)
    (U : Subrepresentation (permutationModule (R := F) (Nat.Partition.twoRow m i hi)).ρ) :
    twoRowSpechtSubrep F hi ≤ U ∨
      U ≤ TauCeti.orthogonalSubrepresentation (twoRowSpechtSubrep F hi) := by
  let ν := Nat.Partition.twoRow m i hi
  let μ := YoungDiagram.ofPartition ν
  let e := permutationModuleShapePartitionEquiv F ν
  let ePerm := finCongr (YoungDiagram.card_ofPartition ν)
  let U' : Subrepresentation (permutationModule (R := F) (shapePartition μ)).ρ :=
    { toSubmodule := U.toSubmodule.comap e.toLinearMap
      apply_mem_toSubmodule := fun σ v hv ↦ by
        change e ((permutationModule (R := F) (shapePartition μ)).ρ σ v) ∈ U.toSubmodule
        have hσ : σ = ePerm.symm.permCongrHom (ePerm.permCongrHom σ) := by
          ext x; simp [ePerm, Equiv.permCongr_apply]
        have hcomm := LinearMap.congr_fun (e.isIntertwining' (ePerm.permCongrHom σ)) v
        simp only [LinearMap.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          Representation.IntertwiningMap.coe_toLinearMap] at hcomm
        have hcomm' : e ((permutationModule (R := F) (shapePartition μ)).ρ σ v) =
            (permutationModule (R := F) ν).ρ (ePerm.permCongrHom σ) (e v) := by
          conv_lhs => rw [hσ]
          exact hcomm
        rw [hcomm']
        exact U.apply_mem_toSubmodule _ hv }
  rcases spechtSubrepresentation_le_or_le_orthogonal F μ U' with hle | horth
  · left
    rw [← Subrepresentation.toSubmodule_le_toSubmodule, twoRowSpechtSubrep_toSubmodule_eq_map F hi,
      Submodule.map_le_iff_le_comap]
    exact hle
  · right
    rw [← Subrepresentation.toSubmodule_le_toSubmodule, toSubmodule_orthogonalSubrepresentation]
    intro v hv
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    rw [twoRowSpechtSubrep_toSubmodule_eq_map F hi] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := Submodule.mem_map.mp hw
    have hv₀ : e.symm v ∈ U'.toSubmodule := by
      change e (e.symm v) ∈ U.toSubmodule
      rw [show e (e.symm v) = v from e.toLinearEquiv.apply_symm_apply v]; exact hv
    have horth' := horth hv₀
    rw [← Subrepresentation.mem_toSubmodule, toSubmodule_orthogonalSubrepresentation,
      LinearMap.BilinForm.mem_orthogonal_iff] at horth'
    have hv_eq : v = e (e.symm v) := (e.toLinearEquiv.apply_symm_apply v).symm
    rw [hv_eq]
    change tabloidForm (R := F) ν (e w₀) (e (e.symm v)) = 0
    rw [tabloidForm_permutationModuleShapePartitionEquiv F ν w₀ (e.symm v)]
    exact horth' w₀ hw₀

end JamesSubmoduleTheorem

/-! ## Section 2: Non-Vanishing of the Tabloid Form for `2 * i < m` -/

section TabloidFormNonvanishing

private lemma mem_colSubgroup_fix_of_col_ge {m i : ℕ} (hi : 2 * i ≤ m)
    (u : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m i hi)))
    {g : Equiv.Perm (Fin (YoungDiagram.ofPartition (Nat.Partition.twoRow m i hi)).card)}
    (hg : g ∈ YoungTableau.colSubgroup u) {z : Fin _} (hz : i ≤ YoungTableau.colIndex u z) :
    g z = z := by
  have hcol : YoungTableau.colIndex u (g z) = YoungTableau.colIndex u z :=
    YoungTableau.mem_colSubgroup.mp hg z
  have hrow0 : ∀ w, i ≤ YoungTableau.colIndex u w → YoungTableau.rowIndex u w = 0 := fun w hw ↦ by
    have hlt := YoungDiagram.mem_iff_lt_colLen.mp (YoungTableau.rowIndex_colIndex_mem u w)
    rw [YoungDiagram.colLen_ofPartition_twoRow] at hlt; split_ifs at hlt <;> omega
  exact YoungTableau.rowIndex_colIndex_injective u
    (Prod.ext ((hrow0 (g z) (hcol ▸ hz)).trans (hrow0 z hz).symm) hcol)

private lemma mem_colSubgroup_fix_two_row_col {m i : ℕ} (hi : 2 * i ≤ m)
    (u : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m i hi)))
    {g : Equiv.Perm (Fin (YoungDiagram.ofPartition (Nat.Partition.twoRow m i hi)).card)}
    (hg : g ∈ YoungTableau.colSubgroup u) {k : ℕ} (hk : k < i)
    (c0 c1 : ↥(YoungDiagram.ofPartition (Nat.Partition.twoRow m i hi)).cells)
    (hc0 : c0.val = (0, k)) (hc1 : c1.val = (1, k))
    (hfix : YoungTableau.rowIndex u (g (u c0)) = 0 ∨ YoungTableau.rowIndex u (g (u c1)) = 1) :
    g (u c0) = u c0 ∧ g (u c1) = u c1 := by
  let μ := YoungDiagram.ofPartition (Nat.Partition.twoRow m i hi)
  have hcol : ∀ c : ↥μ.cells, c.val.2 = k → YoungTableau.colIndex u (g (u c)) = k := fun c hc ↦ by
    rw [YoungTableau.mem_colSubgroup.mp hg (u c), YoungTableau.colIndex_apply, hc]
  have hrow_lt : ∀ c : ↥μ.cells, c.val.2 = k → YoungTableau.rowIndex u (g (u c)) < 2 :=
      fun c hc ↦ by
    have hlt := YoungDiagram.mem_iff_lt_colLen.mp (YoungTableau.rowIndex_colIndex_mem u (g (u c)))
    rw [hcol c hc, YoungDiagram.colLen_ofPartition_twoRow, ite_eq_left hk] at hlt; exact hlt
  have hmem01 : ∀ c : ↥μ.cells, c.val.2 = k → g (u c) = u c0 ∨ g (u c) = u c1 := fun c hc ↦ by
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hrow_lt c hc) with hr0 | hr1
    · left; refine YoungTableau.rowIndex_colIndex_injective u (Prod.ext ?_ ?_)
      · dsimp only; rw [YoungTableau.rowIndex_apply, hc0]; exact Nat.lt_one_iff.mp hr0
      · dsimp only; rw [hcol c hc, YoungTableau.colIndex_apply, hc0]
    · right; refine YoungTableau.rowIndex_colIndex_injective u (Prod.ext ?_ ?_)
      · dsimp only; rw [YoungTableau.rowIndex_apply, hc1]; exact hr1
      · dsimp only; rw [hcol c hc, YoungTableau.colIndex_apply, hc1]
  have hne : u c0 ≠ u c1 := fun h ↦ by
    have h1 := congrArg (fun x : ↥μ.cells ↦ x.val.1) (u.injective h)
    rw [hc0, hc1] at h1; simp at h1
  rcases hfix with hr0 | hr1
  · have hf0 : g (u c0) = u c0 := YoungTableau.rowIndex_colIndex_injective u (Prod.ext
      (by dsimp only; rw [YoungTableau.rowIndex_apply, hc0]; exact hr0)
      (by dsimp only; rw [hcol c0 (by rw [hc0]), YoungTableau.colIndex_apply, hc0]))
    exact ⟨hf0, (hmem01 c1 (by rw [hc1])).resolve_left fun h ↦
      hne (g.injective (hf0.trans h.symm))⟩
  · have hf1 : g (u c1) = u c1 := YoungTableau.rowIndex_colIndex_injective u (Prod.ext
      (by dsimp only; rw [YoungTableau.rowIndex_apply, hc1]; exact hr1)
      (by dsimp only; rw [hcol c1 (by rw [hc1]), YoungTableau.colIndex_apply, hc1]))
    exact ⟨(hmem01 c0 (by rw [hc0])).resolve_right fun h ↦
      hne (g.injective (h.trans hf1.symm)), hf1⟩

/-- **Non-vanishing of the tabloid form on `S^{(m - i, i)}` for `2 * i < m`**: over any
commutative ring `R`, there exist `(m - i, i)`-tableaux `t, t'` whose polytabloids pair to `1`. -/
theorem exists_tabloidForm_polytabloid_eq_one
    (R : Type*) [CommRing R] {m i : ℕ} (hi : 2 * i < m) :
    ∃ t t' : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m i (by omega))),
      tabloidForm (R := R)
          (shapePartition (YoungDiagram.ofPartition (Nat.Partition.twoRow m i (by omega))))
          (YoungTableau.polytabloid (R := R) t)
          (YoungTableau.polytabloid (R := R) t') = 1 := by
  classical
  let hi' : 2 * i ≤ m := by omega
  let μ := YoungDiagram.ofPartition (Nat.Partition.twoRow m i hi')
  let t : YoungTableau μ := (StandardYoungTableau.rowSuperstandard μ).toTableau
  have hcell0 : ∀ c ≤ i, (0, c) ∈ μ.cells := fun c hc ↦
    (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr
      (by rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; omega))
  have hcell1 : ∀ c < i, (1, c) ∈ μ.cells := fun c hc ↦
    (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr
      (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact hc))
  let shiftFun : ↥μ.cells → ↥μ.cells := fun c ↦
    if _ : c.val.1 = 0 ∧ c.val.2 = 0 then ⟨(0, i), hcell0 i le_rfl⟩
    else if h1 : c.val.1 = 0 ∧ c.val.2 ≤ i then ⟨(0, c.val.2 - 1), hcell0 (c.val.2 - 1) (by omega)⟩
    else c
  let shiftInv : ↥μ.cells → ↥μ.cells := fun c ↦
    if h0 : c.val.1 = 0 ∧ c.val.2 < i then ⟨(0, c.val.2 + 1), hcell0 (c.val.2 + 1) (by omega)⟩
    else if _ : c.val.1 = 0 ∧ c.val.2 = i then ⟨(0, 0), hcell0 0 (Nat.zero_le _)⟩
    else c
  let shift : Equiv.Perm ↥μ.cells :=
    { toFun := shiftFun
      invFun := shiftInv
      left_inv := fun ⟨⟨r, c⟩, hc⟩ ↦ Subtype.ext <| by
        simp only [shiftFun]
        split_ifs <;> (simp only [shiftInv]; split_ifs <;> simp at * <;> omega)
      right_inv := fun ⟨⟨r, c⟩, hc⟩ ↦ Subtype.ext <| by
        simp only [shiftInv]
        split_ifs <;> (simp only [shiftFun]; split_ifs <;> simp at * <;> omega) }
  let t' : YoungTableau μ := shift.trans t
  refine ⟨t, t', ?_⟩
  have hshift_row : ∀ c : ↥μ.cells, (shift c).val.1 = c.val.1 := fun ⟨⟨r, c⟩, hc⟩ ↦ by
    change (shiftFun ⟨(r, c), hc⟩).val.1 = r
    simp only [shiftFun]; split_ifs with h0 h1
    · exact h0.1.symm
    · exact h1.1.symm
    · rfl
  have htab_eq : YoungTableau.tabloid t = YoungTableau.tabloid t' := by
    rw [YoungTableau.tabloid_eq_iff_rowIndex_eq]; funext z
    rw [YoungTableau.rowIndex_def, YoungTableau.rowIndex_def]
    have h := hshift_row (shift.symm (t.symm z))
    rw [Equiv.apply_symm_apply] at h; exact h
  have ht'_row0_zero : t' ⟨(0, 0), hcell0 0 (Nat.zero_le _)⟩ = t ⟨(0, i), hcell0 i le_rfl⟩ := by
    change t (shiftFun ⟨(0, 0), hcell0 0 (Nat.zero_le _)⟩) = _; simp [shiftFun]
  have ht'_row0_succ : ∀ r (hr : r + 1 ≤ i),
      t' ⟨(0, r + 1), hcell0 (r + 1) hr⟩ = t ⟨(0, r), hcell0 r (by omega)⟩ := fun r hr ↦ by
    change t (shiftFun ⟨(0, r + 1), hcell0 (r + 1) hr⟩) = _
    congr 1; apply Subtype.ext; simp [shiftFun, hr]
  have ht'_row1 : ∀ k (hk : k < i),
      t' ⟨(1, k), hcell1 k hk⟩ = t ⟨(1, k), hcell1 k hk⟩ := fun k hk ↦ by
    change t (shiftFun ⟨(1, k), hcell1 k hk⟩) = _; simp [shiftFun]
  have hfix_all : ∀ (u : YoungTableau μ) (g : YoungTableau.colSubgroup u),
      (∀ k (hk : k < i),
        (g : Equiv.Perm (Fin μ.card))⁻¹ (u ⟨(0, k), hcell0 k (by omega)⟩) =
          u ⟨(0, k), hcell0 k (by omega)⟩ ∧
        (g : Equiv.Perm (Fin μ.card))⁻¹ (u ⟨(1, k), hcell1 k hk⟩) =
          u ⟨(1, k), hcell1 k hk⟩) → g = 1 := by
    intro u g hfix
    rw [← inv_eq_one]; apply Subtype.ext; ext z
    change ((g : Equiv.Perm (Fin μ.card))⁻¹ z : ℕ) = (z : ℕ); congr 1
    by_cases hlt : YoungTableau.colIndex u z < i
    · have hrow_lt : YoungTableau.rowIndex u z < 2 := by
        have h := YoungDiagram.mem_iff_lt_colLen.mp (YoungTableau.rowIndex_colIndex_mem u z)
        rw [YoungDiagram.colLen_ofPartition_twoRow, ite_eq_left hlt] at h; exact h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hrow_lt with hr0 | hr1
      · have hz : z = u ⟨(0, YoungTableau.colIndex u z), hcell0 _ (by omega)⟩ :=
          YoungTableau.rowIndex_colIndex_injective u (Prod.ext
            (by dsimp only; rw [YoungTableau.rowIndex_apply]; exact Nat.lt_one_iff.mp hr0)
            (by dsimp only; rw [YoungTableau.colIndex_apply]))
        rw [hz]; exact (hfix _ hlt).1
      · have hz : z = u ⟨(1, YoungTableau.colIndex u z), hcell1 _ hlt⟩ :=
          YoungTableau.rowIndex_colIndex_injective u (Prod.ext
            (by dsimp only; rw [YoungTableau.rowIndex_apply]; exact hr1)
            (by dsimp only; rw [YoungTableau.colIndex_apply]))
        rw [hz]; exact (hfix _ hlt).2
    · exact mem_colSubgroup_fix_of_col_ge hi' u (inv_mem g.property) (Nat.le_of_not_lt hlt)
  have hunique : ∀ (q : YoungTableau.colSubgroup t) (q' : YoungTableau.colSubgroup t'),
      (q : Equiv.Perm (Fin μ.card)) • YoungTableau.tabloid t =
        (q' : Equiv.Perm (Fin μ.card)) • YoungTableau.tabloid t' →
      q = 1 ∧ q' = 1 := by
    intro q q' hqq
    rw [← YoungTableau.tabloid_relabel, ← YoungTableau.tabloid_relabel,
      YoungTableau.tabloid_eq_iff_rowIndex_eq] at hqq
    have hrow : ∀ z : Fin μ.card,
        YoungTableau.rowIndex t ((q : Equiv.Perm (Fin μ.card))⁻¹ z) =
          YoungTableau.rowIndex t' ((q' : Equiv.Perm (Fin μ.card))⁻¹ z) := fun z ↦ by
      have hz := congrFun hqq z
      rwa [YoungTableau.rowIndex_relabel, YoungTableau.rowIndex_relabel] at hz
    have hind : ∀ k (hk : k < i),
        ((q : Equiv.Perm (Fin μ.card))⁻¹ (t ⟨(0, k), hcell0 k (by omega)⟩) =
          t ⟨(0, k), hcell0 k (by omega)⟩ ∧
        (q : Equiv.Perm (Fin μ.card))⁻¹ (t ⟨(1, k), hcell1 k hk⟩) =
          t ⟨(1, k), hcell1 k hk⟩) ∧
        ((q' : Equiv.Perm (Fin μ.card))⁻¹ (t' ⟨(0, k), hcell0 k (by omega)⟩) =
          t' ⟨(0, k), hcell0 k (by omega)⟩ ∧
        (q' : Equiv.Perm (Fin μ.card))⁻¹ (t' ⟨(1, k), hcell1 k hk⟩) =
          t' ⟨(1, k), hcell1 k hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hq_xi : (q : Equiv.Perm (Fin μ.card))⁻¹ (t ⟨(0, i), hcell0 i le_rfl⟩) =
            t ⟨(0, i), hcell0 i le_rfl⟩ :=
          mem_colSubgroup_fix_of_col_ge hi' t (inv_mem q.property)
              (by rw [YoungTableau.colIndex_apply])
        have hq' := mem_colSubgroup_fix_two_row_col hi' t' (inv_mem q'.property) hk
          ⟨(0, 0), hcell0 0 (Nat.zero_le _)⟩ ⟨(1, 0), hcell1 0 hk⟩ rfl rfl (Or.inl <| by
          rw [← hrow, ht'_row0_zero, hq_xi, YoungTableau.rowIndex_apply])
        have hq := mem_colSubgroup_fix_two_row_col hi' t (inv_mem q.property) hk
          ⟨(0, 0), hcell0 0 (Nat.zero_le _)⟩ ⟨(1, 0), hcell1 0 hk⟩ rfl rfl (Or.inr <| by
          rw [hrow, ← ht'_row1 0 hk, hq'.2, YoungTableau.rowIndex_apply])
        exact ⟨hq, hq'⟩
      | succ r ih =>
        intro hk
        have hq' := mem_colSubgroup_fix_two_row_col hi' t' (inv_mem q'.property) hk
          ⟨(0, r + 1), hcell0 (r + 1) (by omega)⟩ ⟨(1, r + 1), hcell1 (r + 1) hk⟩ rfl rfl
          (Or.inl <| by
            rw [← hrow, ht'_row0_succ r (by omega), (ih (by omega)).1.1,
              YoungTableau.rowIndex_apply])
        have hq := mem_colSubgroup_fix_two_row_col hi' t (inv_mem q.property) hk
          ⟨(0, r + 1), hcell0 (r + 1) (by omega)⟩ ⟨(1, r + 1), hcell1 (r + 1) hk⟩ rfl rfl
          (Or.inr <| by
            rw [hrow, ← ht'_row1 (r + 1) hk, hq'.2, YoungTableau.rowIndex_apply])
        exact ⟨hq, hq'⟩
    exact ⟨hfix_all t q (fun k hk ↦ (hind k hk).1), hfix_all t' q' (fun k hk ↦ (hind k hk).2)⟩
  rw [YoungTableau.polytabloid_eq_sum (R := R) t, YoungTableau.polytabloid_eq_sum (R := R) t',
    map_sum, Finset.sum_eq_single (1 : YoungTableau.colSubgroup t')]
  · rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single (1 : YoungTableau.colSubgroup t)]
    · simp [htab_eq]
    · intro q _ hqne
      have hne : (q : Equiv.Perm (Fin μ.card)) • YoungTableau.tabloid t ≠
          YoungTableau.tabloid t' :=
        fun h ↦ hqne (hunique q 1 (by simpa using h)).1
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q' _ hq'ne
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hne : (q : Equiv.Perm (Fin μ.card)) • YoungTableau.tabloid t ≠
        (q' : Equiv.Perm (Fin μ.card)) • YoungTableau.tabloid t' :=
      fun h ↦ hq'ne (hunique q q' h).2
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end TabloidFormNonvanishing

/-! ## Section 3: Radical `twoRowSpechtRadical` and Simple Head `twoRowSimpleHead` -/

section RadicalAndSimpleHead

/-- The **radical** `R^{(m - i, i)} := S^{(m - i, i)} ∩ (S^{(m - i, i)})^⊥` of a two-row Specht
module `S^{(m - i, i)}` for `2 * i < m` over a field `F`. -/
noncomputable def twoRowSpechtRadical (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i < m) :
    Subrepresentation (twoRowSpechtSubrep F (by omega : 2 * i ≤ m)).toRepresentation where
  toSubmodule :=
    (TauCeti.orthogonalSubrepresentation
      (twoRowSpechtSubrep F (by omega : 2 * i ≤ m))).toSubmodule.comap
      (twoRowSpechtSubrep F (by omega : 2 * i ≤ m)).toSubmodule.subtype
  apply_mem_toSubmodule σ _ hv :=
    (TauCeti.orthogonalSubrepresentation
      (twoRowSpechtSubrep F (by omega : 2 * i ≤ m))).apply_mem_toSubmodule σ hv

@[simp]
theorem twoRowSpechtRadical_toSubmodule (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i < m) :
    (twoRowSpechtRadical F hi).toSubmodule =
      (TauCeti.orthogonalSubrepresentation
        (twoRowSpechtSubrep F (by omega : 2 * i ≤ m))).toSubmodule.comap
        (twoRowSpechtSubrep F (by omega : 2 * i ≤ m)).toSubmodule.subtype := by
  rfl

@[simp]
theorem mem_twoRowSpechtRadical_iff (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i < m)
    (v : (twoRowSpechtSubrep F (by omega : 2 * i ≤ m)).toSubmodule) :
    v ∈ twoRowSpechtRadical F hi ↔
      ∀ w : (permutationModule (R := F) (Nat.Partition.twoRow m i (by omega))).V,
        w ∈ twoRowSpechtSubrep F (by omega : 2 * i ≤ m) →
        tabloidForm (R := F) (Nat.Partition.twoRow m i (by omega)) w v.val = 0 := by
  change v.val ∈ (TauCeti.orthogonalSubrepresentation _).toSubmodule ↔ _
  rw [toSubmodule_orthogonalSubrepresentation, LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

/-- For `2 * i < m`, the radical `R^{(m - i, i)}` is a proper subrepresentation of
`S^{(m - i, i)}`. -/
theorem twoRowSpechtRadical_ne_top (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i < m) :
    twoRowSpechtRadical F hi ≠ ⊤ := by
  intro htop
  let hi' : 2 * i ≤ m := by omega
  let ν := Nat.Partition.twoRow m i hi'
  let e := permutationModuleShapePartitionEquiv F ν
  obtain ⟨t, t', htt'⟩ := exists_tabloidForm_polytabloid_eq_one F hi
  have ht_mem : e (YoungTableau.polytabloid (R := F) t) ∈ twoRowSpechtSubrep F hi' := by
    rw [← Subrepresentation.mem_toSubmodule, twoRowSpechtSubrep_toSubmodule_eq_map F hi']
    exact Submodule.mem_map_of_mem (polytabloid_mem_spechtSubrepresentation t)
  have ht'_mem : e (YoungTableau.polytabloid (R := F) t') ∈ twoRowSpechtSubrep F hi' := by
    rw [← Subrepresentation.mem_toSubmodule, twoRowSpechtSubrep_toSubmodule_eq_map F hi']
    exact Submodule.mem_map_of_mem (polytabloid_mem_spechtSubrepresentation t')
  have hmem : (⟨e (YoungTableau.polytabloid (R := F) t'), ht'_mem⟩ :
      (twoRowSpechtSubrep F hi').toSubmodule) ∈ twoRowSpechtRadical F hi := by
    rw [htop]; exact Submodule.mem_top
  have h0 := (mem_twoRowSpechtRadical_iff F hi _).mp hmem
    (e (YoungTableau.polytabloid (R := F) t)) ht_mem
  rw [tabloidForm_permutationModuleShapePartitionEquiv F ν, htt'] at h0
  exact one_ne_zero h0

/-- Every proper subrepresentation `W < ⊤` of `S^{(m - i, i)}` is contained in the radical
`twoRowSpechtRadical F hi`. -/
theorem le_twoRowSpechtRadical_of_lt_top (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i < m)
    {W : Subrepresentation (twoRowSpechtSubrep F (by omega : 2 * i ≤ m)).toRepresentation}
    (hW : W < ⊤) :
    W ≤ twoRowSpechtRadical F hi := by
  let hi' : 2 * i ≤ m := by omega
  let U : Subrepresentation (permutationModule (R := F) (Nat.Partition.twoRow m i hi')).ρ :=
    { toSubmodule := W.toSubmodule.map (twoRowSpechtSubrep F hi').toSubmodule.subtype
      apply_mem_toSubmodule := fun σ _ hv ↦ by
        obtain ⟨⟨x, hx⟩, hxW, rfl⟩ := Submodule.mem_map.mp hv
        exact ⟨⟨_, (twoRowSpechtSubrep F hi').apply_mem_toSubmodule σ hx⟩,
          W.apply_mem_toSubmodule σ hxW, rfl⟩ }
  rcases twoRowSpechtSubrep_le_or_le_orthogonal F hi' U with hle | horth
  · exfalso; apply hW.ne; apply Subrepresentation.toSubmodule_injective
    ext ⟨x, hx⟩
    simp only [Subrepresentation.toSubmodule_top, Submodule.mem_top, iff_true]
    obtain ⟨⟨y, hy⟩, hyW, hyx⟩ := Submodule.mem_map.mp (hle hx)
    have : y = x := hyx; subst this; exact hyW
  · intro ⟨x, hx⟩ hxW
    exact horth (Submodule.mem_map.mpr ⟨⟨x, hx⟩, hxW, rfl⟩)

/-- The radical `twoRowSpechtRadical F hi` is a coatom in the lattice of subrepresentations of
`twoRowSpechtSubrep F _`. -/
theorem isCoatom_twoRowSpechtRadical (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i < m) :
    IsCoatom (twoRowSpechtRadical F hi) := by
  refine ⟨twoRowSpechtRadical_ne_top F hi, fun W hW ↦ ?_⟩
  by_contra hne
  exact not_le_of_gt hW (le_twoRowSpechtRadical_of_lt_top F hi (lt_top_iff_ne_top.mpr hne))

/-- The **unique simple head** `D^{(m - i, i)} := S^{(m - i, i)} / R^{(m - i, i)}` of the two-row
Specht module `S^{(m - i, i)}` for `2 * i < m` over an arbitrary field `F`. -/
noncomputable def twoRowSimpleHead (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i < m) :
    Representation F (Equiv.Perm (Fin m))
      ((twoRowSpechtSubrep F (by omega : 2 * i ≤ m)).toSubmodule ⧸
        (twoRowSpechtRadical F hi).toSubmodule) :=
  (twoRowSpechtRadical F hi).quotient

/-- Unfolding identity for `twoRowSimpleHead`. -/
theorem twoRowSimpleHead_def (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i < m) :
    twoRowSimpleHead F hi = (twoRowSpechtRadical F hi).quotient := by
  rfl

@[simp]
theorem twoRowSimpleHead_apply_mk (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i < m)
    (σ : Equiv.Perm (Fin m)) (v : (twoRowSpechtSubrep F (by omega : 2 * i ≤ m)).toSubmodule) :
    twoRowSimpleHead F hi σ (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((twoRowSpechtSubrep F (by omega : 2 * i ≤ m)).toRepresentation σ v) :=
  Subrepresentation.quotient_apply_mk (twoRowSpechtRadical F hi) σ v

/-- For any field `F` and `2 * i < m`, the simple head `D^{(m - i, i)}` is irreducible. -/
theorem twoRowSimpleHead_isIrreducible (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i < m) :
    (twoRowSimpleHead F hi).IsIrreducible := by
  rw [twoRowSimpleHead_def]
  exact (Subrepresentation.isIrreducible_quotient_iff_isCoatom _).mpr
    (isCoatom_twoRowSpechtRadical F hi)

/-- For any field `F` and `2 * i < m`, `(twoRowSimpleHead F hi).asModule` is a simple
`F[S_m]`-module. -/
instance isSimpleModule_twoRowSimpleHead (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i < m) :
    IsSimpleModule (MonoidAlgebra F (Equiv.Perm (Fin m))) (twoRowSimpleHead F hi).asModule :=
  (Representation.irreducible_iff_isSimpleModule_asModule (ρ := twoRowSimpleHead F hi)).mp
    (twoRowSimpleHead_isIrreducible F hi)

/-- For `m > 0`, the radical of `S^{(m)}` is trivial (`⊥`). -/
theorem twoRowSpechtRadical_zero_eq_bot (F : Type*) [Field F] {m : ℕ} (hm : 0 < m) :
    twoRowSpechtRadical F (by omega : 2 * 0 < m) = ⊥ := by
  let hm0 : 2 * 0 ≤ m := by omega
  have hdim1 : Module.finrank F (twoRowSpechtSubrep F hm0).toSubmodule = 1 := by
    rw [finrank_twoRowSpechtSubrep F hm0]; simp
  have hle : Module.finrank F (twoRowSpechtRadical F (by omega : 2 * 0 < m)).toSubmodule ≤ 1 :=
    (Submodule.finrank_le _).trans_eq hdim1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_bot]; exact Submodule.finrank_eq_zero.mp h0
  · exfalso; apply twoRowSpechtRadical_ne_top F (by omega : 2 * 0 < m)
    apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_top]
    exact Submodule.eq_top_of_finrank_eq (h1.trans hdim1.symm)

/-- For `m > 0`, the simple head `D^{(m)}` is isomorphic to the Specht module `S^{(m)}`. -/
noncomputable def twoRowSimpleHeadZeroEquivSpecht (F : Type*) [Field F] {m : ℕ} (hm : 0 < m) :
    Representation.Equiv
      (twoRowSimpleHead F (by omega : 2 * 0 < m))
      (twoRowSpechtSubrep F (by omega : 2 * 0 ≤ m)).toRepresentation :=
  have hbot : (twoRowSpechtRadical F (by omega : 2 * 0 < m)).toSubmodule = ⊥ := by
    rw [twoRowSpechtRadical_zero_eq_bot F hm, Subrepresentation.toSubmodule_bot]
  { toLinearEquiv := Submodule.quotEquivOfEqBot _ hbot
    isIntertwining' := fun σ ↦ LinearMap.ext fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.quotEquivOfEqBot _ hbot
        (twoRowSimpleHead F (by omega : 2 * 0 < m) σ (Submodule.Quotient.mk v)) =
        (twoRowSpechtSubrep F (by omega : 2 * 0 ≤ m)).toRepresentation σ
          (Submodule.quotEquivOfEqBot _ hbot (Submodule.Quotient.mk v))
      rw [twoRowSimpleHead_apply_mk]
      simp }

/-- For `m > 0` and any `2 * k ≤ m`, the simple head `D^{(m)}` is isomorphic to the
`1`-dimensional trivial subrepresentation `allOnesSubrep F hk` inside `M^{(m - k, k)}`. -/
noncomputable def twoRowSimpleHeadZeroEquivAllOnesSubrep
    (F : Type*) [Field F] {m k : ℕ} (hm : 0 < m) (hk : 2 * k ≤ m) :
    Representation.Equiv
      (twoRowSimpleHead F (by omega : 2 * 0 < m))
      (allOnesSubrep F hk).toRepresentation := by
  let hm0 : 2 * 0 ≤ m := by omega
  have hsp_eq : (twoRowSpechtSubrep F hm0).toSubmodule = (allOnesSubrep F hm0).toSubmodule := by
    have h1 : twoRowSpechtSubrep F hm0 = ⊤ := by
      rw [twoRowSpechtSubrep_def, twoRowSpechtFiltration_zero]
    have h2 : allOnesSubrep F hm0 = ⊤ := Subrepresentation.toSubmodule_injective <| by
      rw [Subrepresentation.toSubmodule_top]; refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_allOnesSubrep F hm0, finrank_permutationModule_twoRow F m 0 hm0,
        Nat.choose_zero_right]
    rw [h1, h2]
  let e1 : (twoRowSpechtSubrep F hm0).toSubmodule ≃ₗ[F] F :=
    (LinearEquiv.ofEq _ _ hsp_eq).trans
      ((LinearEquiv.ofEq _ _ (allOnesSubrep_toSubmodule F hm0)).trans
        (LinearEquiv.toSpanNonzeroSingleton F _ (allOnesPermVec F hm0)
          (allOnesPermVec_ne_zero F hm0)).symm)
  let e2 : F ≃ₗ[F] (allOnesSubrep F hk).toSubmodule :=
    (LinearEquiv.toSpanNonzeroSingleton F _ (allOnesPermVec F hk)
      (allOnesPermVec_ne_zero F hk)).trans
      (LinearEquiv.ofEq _ _ (allOnesSubrep_toSubmodule F hk).symm)
  have htriv_all : ∀ {r : ℕ} (hr : 2 * r ≤ m) (σ : Equiv.Perm (Fin m))
      (w : (allOnesSubrep F hr).toSubmodule), (allOnesSubrep F hr).toRepresentation σ w = w :=
    fun hr σ w ↦ Subtype.ext <| by
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp
        (by rw [← allOnesSubrep_toSubmodule F hr]; exact w.property)
      change (permutationModule (R := F) (Nat.Partition.twoRow m _ hr)).ρ σ w.val = w.val
      rw [← hd, map_smul, perm_smul_allOnesPermVec]
  let eSp : Representation.Equiv (twoRowSpechtSubrep F hm0).toRepresentation
      (allOnesSubrep F hk).toRepresentation :=
    { toLinearEquiv := e1.trans e2
      isIntertwining' := fun σ ↦ LinearMap.ext fun v ↦ by
        have hv : (twoRowSpechtSubrep F hm0).toRepresentation σ v = v := Subtype.ext <|
          show (permutationModule (R := F) (Nat.Partition.twoRow m 0 hm0)).ρ σ v.val = v.val from
            congrArg Subtype.val (htriv_all hm0 σ ⟨v.val, hsp_eq ▸ v.property⟩)
        change (e1.trans e2) ((twoRowSpechtSubrep F hm0).toRepresentation σ v) =
          (allOnesSubrep F hk).toRepresentation σ ((e1.trans e2) v)
        rw [hv, htriv_all hk σ] }
  exact (twoRowSimpleHeadZeroEquivSpecht F hm).trans eSp

end RadicalAndSimpleHead

/-! ## Section 4: Pairwise Non-Isomorphism and Jordan–Hölder Multiplicities -/

section Multiplicities

/-- The column antisymmetrizer of a two-row `(m - j, j)`-tableau `t`, transported into the group
algebra `R[S_m]` along `finCongr (YoungDiagram.card_ofPartition _)`. -/
noncomputable def twoRowColumnAntisymmetrizer (R : Type*) [CommRing R] {m j : ℕ}
    (hj : 2 * j ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj))) :
    MonoidAlgebra R (Equiv.Perm (Fin m)) :=
  MonoidAlgebra.domCongr R R
    (finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m j hj))).permCongrHom
    (YoungTableau.columnAntisymmetrizer (R := R) t)

/-- Unfolding identity for `twoRowColumnAntisymmetrizer`. -/
theorem twoRowColumnAntisymmetrizer_def (R : Type*) [CommRing R] {m j : ℕ}
    (hj : 2 * j ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj))) :
    twoRowColumnAntisymmetrizer R hj t =
      MonoidAlgebra.domCongr R R
        (finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m j hj))).permCongrHom
        (YoungTableau.columnAntisymmetrizer (R := R) t) := by
  rfl

private lemma asAlgebraHom_domCongr_apply {R G H V : Type*} [CommRing R] [Group G] [Group H]
    [AddCommGroup V] [Module R V] (e : G ≃* H) (ρ : Representation R H V)
    (a : MonoidAlgebra R G) (v : V) :
    ρ.asAlgebraHom (MonoidAlgebra.domCongr R R e a) v =
      Representation.asAlgebraHom (ρ.comp e.toMonoidHom) a v := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy]
  | single g r =>
    have hs : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      MonoidAlgebra.domCongr_single, Representation.asAlgebraHom_single_one,
      Representation.asAlgebraHom_single_one]; rfl

private lemma intertwining_asAlgebraHom {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {ρ : Representation R G V} {σ : Representation R G W}
    (f : Representation.IntertwiningMap ρ σ) (a : MonoidAlgebra R G) (v : V) :
    f (ρ.asAlgebraHom a v) = σ.asAlgebraHom a (f v) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g r =>
    have hs : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    congr 1; rw [Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one]
    exact LinearMap.congr_fun (f.isIntertwining' g) v

private lemma quotient_asAlgebraHom_mk {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] {ρ : Representation F G V} (S : Subrepresentation ρ)
    (a : MonoidAlgebra F G) (u : V) :
    S.quotient.asAlgebraHom a (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (ρ.asAlgebraHom a u) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g r =>
    have hs : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : F) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one]
    have hq : S.quotient g (Submodule.Quotient.mk u) = Submodule.Quotient.mk (ρ g u) :=
      Subrepresentation.quotient_apply_mk S g u
    rw [hq, Submodule.Quotient.mk_smul]

/-- **Dominance annihilation for two-row permutation modules**: over any commutative ring `R`,
for `i < j` with `2 * j ≤ m`, the column antisymmetrizer of every `(m - j, j)`-tableau `t`
annihilates all of `M^{(m - i, i)}`. -/
theorem asAlgebraHom_columnAntisymmetrizer_eq_zero_of_lt
    (R : Type*) [CommRing R] {m i j : ℕ} (hij : i < j) (hj : 2 * j ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj)))
    (v : (permutationModule (R := R) (Nat.Partition.twoRow m i (by omega))).V) :
    (permutationModule (R := R) (Nat.Partition.twoRow m i (by omega))).ρ.asAlgebraHom
      (twoRowColumnAntisymmetrizer R hj t) v = 0 := by
  classical
  let hi : 2 * i ≤ m := by omega
  let μj := YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj)
  let eSub := twoRowPermutationModuleEquiv R m i hi
  let ej := finCongr (YoungDiagram.card_ofPartition (Nat.Partition.twoRow m j hj))
  apply eSub.toLinearEquiv.injective; rw [map_zero]
  change eSub.toIntertwiningMap
    ((permutationModule (R := R) (Nat.Partition.twoRow m i hi)).ρ.asAlgebraHom
      (twoRowColumnAntisymmetrizer R hj t) v) = 0
  rw [intertwining_asAlgebraHom eSub.toIntertwiningMap, twoRowColumnAntisymmetrizer_def,
    asAlgebraHom_domCongr_apply]
  set w := eSub.toIntertwiningMap v
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | single S r =>
    have hs : MonoidAlgebra.single S r = r • MonoidAlgebra.single S (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul]
    suffices h1 :
        Representation.asAlgebraHom ((Representation.ofMulAction R (Equiv.Perm (Fin m))
          {S : Finset (Fin m) // S.card = i}).comp ej.permCongrHom.toMonoidHom)
          (YoungTableau.columnAntisymmetrizer (R := R) t) (MonoidAlgebra.single S (1 : R)) = 0 by
      rw [h1, smul_zero]
    let c0 : Fin j → ↥μj.cells := fun c ↦
      ⟨(0, c.val), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr
        (by rw [YoungDiagram.rowLen_ofPartition_twoRow_zero]; omega))⟩
    let c1 : Fin j → ↥μj.cells := fun c ↦
      ⟨(1, c.val), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr
        (by rw [YoungDiagram.rowLen_ofPartition_twoRow_one]; exact c.isLt))⟩
    have hex : ∃ c : Fin j, ej (t (c0 c)) ∉ S.val ∧ ej (t (c1 c)) ∉ S.val := by
      by_contra hall; push Not at hall
      let f : Fin j → {x : Fin m // x ∈ S.val} := fun c ↦
        if h : ej (t (c0 c)) ∈ S.val then ⟨ej (t (c0 c)), h⟩ else ⟨ej (t (c1 c)), hall c h⟩
      have hfinj : Function.Injective f := fun a b hab ↦ by
        have hcol_f : ∀ c : Fin j, YoungTableau.colIndex t (ej.symm (f c).val) = c.val := fun c ↦ by
          simp only [f]; split_ifs <;> simp [YoungTableau.colIndex_apply, c0, c1]
        exact Fin.ext (by rw [← hcol_f a, ← hcol_f b, hab])
      have hcard := Fintype.card_le_of_injective f hfinj
      simp only [Fintype.card_fin, Fintype.card_coe, S.property] at hcard; omega
    obtain ⟨c, hnot0, hnot1⟩ := hex
    let p := Equiv.swap (t (c0 c)) (t (c1 c))
    have hne : t (c0 c) ≠ t (c1 c) := fun h ↦ by
      have h1 := congrArg (fun x : ↥μj.cells ↦ x.val.1) (t.injective h); simp [c0, c1] at h1
    have hp_mem : p ∈ YoungTableau.colSubgroup t :=
      YoungTableau.swap_mem_colSubgroup (by
        rw [YoungTableau.colIndex_apply, YoungTableau.colIndex_apply])
    have hfix : ((Representation.ofMulAction R (Equiv.Perm (Fin m))
          {S : Finset (Fin m) // S.card = i}).comp ej.permCongrHom.toMonoidHom) p
          (MonoidAlgebra.single S (1 : R)) = MonoidAlgebra.single S (1 : R) := by
      change (Representation.ofMulAction R (Equiv.Perm (Fin m)) _) (ej.permCongr p) _ = _
      rw [Representation.ofMulAction_single]; congr 1; apply Subtype.ext; ext x
      simp only [smul_cardFinset_val, Finset.mem_map, Equiv.coe_toEmbedding]
      have hswap : ej.permCongr p = Equiv.swap (ej (t (c0 c))) (ej (t (c1 c))) := by
        ext y; simp only [p, Equiv.permCongr_apply]
        rcases eq_or_ne y (ej (t (c0 c))) with rfl | hy0
        · simp [Equiv.swap_apply_left]
        · rcases eq_or_ne y (ej (t (c1 c))) with rfl | hy1
          · simp [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hy0 (by rw [← h, Equiv.apply_symm_apply]))
              (fun h ↦ hy1 (by rw [← h, Equiv.apply_symm_apply])), Equiv.apply_symm_apply,
              Equiv.swap_apply_of_ne_of_ne hy0 hy1]
      rw [hswap]
      have hfixS : ∀ y ∈ S.val, Equiv.swap (ej (t (c0 c))) (ej (t (c1 c))) y = y := fun y hy ↦
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hnot0 (h ▸ hy)) (fun h ↦ hnot1 (h ▸ hy))
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ (hfixS y hy).symm ▸ hy, fun hx ↦ ⟨x, hx, hfixS x hx⟩⟩
    exact asAlgebraHom_columnAntisymmetrizer_apply_eq_zero_of_fix R _ t hp_mem
      (Equiv.Perm.sign_swap hne) hfix

private lemma isNoetherian_asModule_of_finiteDimensional
    {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) :
    IsNoetherian (MonoidAlgebra F G) ρ.asModule := by
  have : Module.Finite F ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv.symm
  exact isNoetherian_of_tower F (isNoetherian_of_isNoetherianRing_of_finite F ρ.asModule)

private lemma isArtinian_asModule_of_finiteDimensional
    {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) :
    IsArtinian (MonoidAlgebra F G) ρ.asModule := by
  have : Module.Finite F ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv.symm
  exact isArtinian_of_tower F (inferInstance : IsArtinian F ρ.asModule)

instance instIsNoetherianTwoRowSpechtSubrep (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i ≤ m) :
    IsNoetherian (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F hi).toRepresentation.asModule :=
  isNoetherian_asModule_of_finiteDimensional (twoRowSpechtSubrep F hi).toRepresentation

instance instIsArtinianTwoRowSpechtSubrep (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i ≤ m) :
    IsArtinian (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F hi).toRepresentation.asModule :=
  isArtinian_asModule_of_finiteDimensional (twoRowSpechtSubrep F hi).toRepresentation

instance instIsNoetherianTwoRowSpechtRadical (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i < m) :
    IsNoetherian (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtRadical F hi).toRepresentation.asModule :=
  isNoetherian_asModule_of_finiteDimensional (twoRowSpechtRadical F hi).toRepresentation

instance instIsArtinianTwoRowSpechtRadical (F : Type*) [Field F] {m i : ℕ} (hi : 2 * i < m) :
    IsArtinian (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtRadical F hi).toRepresentation.asModule :=
  isArtinian_asModule_of_finiteDimensional (twoRowSpechtRadical F hi).toRepresentation

private lemma isEmpty_linearEquiv_of_annihilates {A M S : Type*} [Ring A]
    [AddCommGroup M] [Module A M] [AddCommGroup S] [Module A S]
    (a : A) (hM : ∀ x : M, a • x = 0) (hS : ∃ y : S, a • y ≠ 0) :
    IsEmpty (M ≃ₗ[A] S) := ⟨fun e ↦ by
  obtain ⟨y, hy⟩ := hS
  exact hy (by rw [← e.apply_symm_apply y, ← map_smul, hM, map_zero])⟩

private lemma jordanHolderMultiplicity_eq_zero_of_annihilates {A M S : Type*} [Ring A]
    [AddCommGroup M] [Module A M] [IsNoetherian A M] [IsArtinian A M]
    [AddCommGroup S] [Module A S]
    (a : A) (hM : ∀ x : M, a • x = 0) (hS : ∃ y : S, a • y ≠ 0) :
    TauCeti.jordanHolderMultiplicity A M S = 0 := by
  by_contra hne
  obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A M
  obtain ⟨k, hk⟩ := (TauCeti.jordanHolderMultiplicity_ne_zero_iff s hbot htop S).mp hne
  obtain ⟨e⟩ := (TauCeti.isCompositionFactorAt_iff).mp hk
  obtain ⟨y, hy⟩ := hS
  obtain ⟨⟨m, hm⟩, hm_eq⟩ := Submodule.Quotient.mk_surjective _ (e.symm y)
  have ha_quot : a • e.symm y = 0 := by
    rw [← hm_eq, ← Submodule.Quotient.mk_smul, show a • (⟨m, hm⟩ : s k.succ) = 0 from
      Subtype.ext (hM m), Submodule.Quotient.mk_zero]
  exact hy (by rw [← e.apply_symm_apply y, ← map_smul, ha_quot, map_zero])

private noncomputable def quotientAsModuleEquiv {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] {ρ : Representation F G V} (S : Subrepresentation ρ) :
    S.quotient.asModule ≃ₗ[MonoidAlgebra F G] (ρ.asModule ⧸ S.asSubmodule) := by
  let qMap : ρ.asModule →ₗ[MonoidAlgebra F G] S.quotient.asModule :=
    { toFun := fun x ↦ S.quotient.asModuleEquiv.symm (Submodule.Quotient.mk (ρ.asModuleEquiv x))
      map_add' := fun x y ↦ by rw [map_add, Submodule.Quotient.mk_add, map_add]
      map_smul' := fun a x ↦ by
        simp only [RingHom.id_apply]; apply S.quotient.asModuleEquiv.injective
        rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
          Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
          quotient_asAlgebraHom_mk] }
  have hker : LinearMap.ker qMap = S.asSubmodule := by
    ext x
    change S.quotient.asModuleEquiv.symm (Submodule.Quotient.mk (ρ.asModuleEquiv x)) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    exact (Subrepresentation.mem_asSubmodule_iff (σ := S) (v := ρ.asModuleEquiv x)).symm
  have hsurj : Function.Surjective qMap := fun y ↦ by
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (S.quotient.asModuleEquiv y)
    refine ⟨ρ.asModuleEquiv.symm v, ?_⟩
    change S.quotient.asModuleEquiv.symm
      (Submodule.Quotient.mk (ρ.asModuleEquiv (ρ.asModuleEquiv.symm v))) = y
    rw [LinearEquiv.apply_symm_apply, hv, LinearEquiv.symm_apply_apply]
  exact ((Submodule.quotEquivOfEq _ _ hker).symm.trans
    (LinearMap.quotKerEquivOfSurjective qMap hsurj)).symm

private noncomputable def repEquivAsModuleEquiv {F G V W : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} {σ : Representation F G W}
    (e : Representation.Equiv ρ σ) :
    ρ.asModule ≃ₗ[MonoidAlgebra F G] σ.asModule :=
  { toFun := fun x ↦ σ.asModuleEquiv.symm (e (ρ.asModuleEquiv x))
    invFun := fun y ↦ ρ.asModuleEquiv.symm (e.symm (σ.asModuleEquiv y))
    left_inv := fun x ↦ by
      change ρ.asModuleEquiv.symm (e.symm (σ.asModuleEquiv (σ.asModuleEquiv.symm _))) = x
      rw [LinearEquiv.apply_symm_apply, show e.symm (e (ρ.asModuleEquiv x)) = ρ.asModuleEquiv x
        from e.toLinearEquiv.symm_apply_apply _, LinearEquiv.symm_apply_apply]
    right_inv := fun y ↦ by
      change σ.asModuleEquiv.symm (e (ρ.asModuleEquiv (ρ.asModuleEquiv.symm _))) = y
      rw [LinearEquiv.apply_symm_apply, show e (e.symm (σ.asModuleEquiv y)) = σ.asModuleEquiv y
        from e.toLinearEquiv.apply_symm_apply _, LinearEquiv.symm_apply_apply]
    map_add' := fun x y ↦ by rw [map_add, map_add, map_add]
    map_smul' := fun a x ↦ by
      simp only [RingHom.id_apply]; apply σ.asModuleEquiv.injective
      rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
        Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
      exact intertwining_asAlgebraHom e.toIntertwiningMap a (ρ.asModuleEquiv x) }

private lemma twoRowColumnAntisymmetrizer_apply_shapeEquiv (F : Type*) [Field F] {m j : ℕ}
    (hj : 2 * j ≤ m)
    (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj)))
    (v : (permutationModule (R := F)
      (shapePartition (YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj)))).V) :
    (permutationModule (R := F) (Nat.Partition.twoRow m j hj)).ρ.asAlgebraHom
        (twoRowColumnAntisymmetrizer F hj t)
        (permutationModuleShapePartitionEquiv F (Nat.Partition.twoRow m j hj) v) =
      permutationModuleShapePartitionEquiv F (Nat.Partition.twoRow m j hj)
        ((permutationModule (R := F)
          (shapePartition (YoungDiagram.ofPartition (Nat.Partition.twoRow m j hj)))).ρ.asAlgebraHom
          (YoungTableau.columnAntisymmetrizer (R := F) t) v) := by
  let ν := Nat.Partition.twoRow m j hj
  let e := permutationModuleShapePartitionEquiv F ν
  let ej := finCongr (YoungDiagram.card_ofPartition ν)
  rw [twoRowColumnAntisymmetrizer_def, asAlgebraHom_domCongr_apply]
  have hcomp : ∀ g : Equiv.Perm (Fin (YoungDiagram.ofPartition ν).card),
      (permutationModule (R := F) ν).ρ (ej.permCongr g) (e v) =
        e ((permutationModule (R := F) (shapePartition (YoungDiagram.ofPartition ν))).ρ g v) := by
    intro g
    have hcomm := LinearMap.congr_fun (e.isIntertwining' (ej.permCongr g)) v
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      Representation.IntertwiningMap.coe_toLinearMap] at hcomm
    have hback : ej.symm.permCongrHom (ej.permCongr g) = g := by
      ext x; simp [ej, Equiv.permCongr_apply]
    exact hcomm.symm.trans (congrArg (fun σ ↦ e ((permutationModule (R := F) _).ρ σ v)) hback)
  set a := YoungTableau.columnAntisymmetrizer (R := F) t
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy, map_add]
  | single g r =>
    have hs : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : F) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    congr 1
    rw [Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one]
    exact hcomp g

private lemma exists_twoRowColumnAntisymmetrizer_smul_simpleHead_ne_zero
    (F : Type*) [Field F] {m j : ℕ} (hj : 2 * j < m) :
    ∃ (t : YoungTableau (YoungDiagram.ofPartition (Nat.Partition.twoRow m j (by omega))))
      (y : (twoRowSimpleHead F hj).asModule),
      twoRowColumnAntisymmetrizer F (by omega : 2 * j ≤ m) t • y ≠ 0 := by
  let hj' : 2 * j ≤ m := by omega
  let ν := Nat.Partition.twoRow m j hj'
  let e := permutationModuleShapePartitionEquiv F ν
  obtain ⟨t, t', htt'⟩ := exists_tabloidForm_polytabloid_eq_one F hj
  have ht_mem : e (YoungTableau.polytabloid (R := F) t) ∈ twoRowSpechtSubrep F hj' := by
    rw [← Subrepresentation.mem_toSubmodule, twoRowSpechtSubrep_toSubmodule_eq_map F hj']
    exact Submodule.mem_map_of_mem (polytabloid_mem_spechtSubrepresentation t)
  have ht'_mem : e (YoungTableau.polytabloid (R := F) t') ∈ twoRowSpechtSubrep F hj' := by
    rw [← Subrepresentation.mem_toSubmodule, twoRowSpechtSubrep_toSubmodule_eq_map F hj']
    exact Submodule.mem_map_of_mem (polytabloid_mem_spechtSubrepresentation t')
  let v : (twoRowSpechtSubrep F hj').toSubmodule :=
    ⟨e (YoungTableau.polytabloid (R := F) t), ht_mem⟩
  let v' : (twoRowSpechtSubrep F hj').toSubmodule :=
    ⟨e (YoungTableau.polytabloid (R := F) t'), ht'_mem⟩
  let a := twoRowColumnAntisymmetrizer F hj' t
  refine ⟨t, (twoRowSimpleHead F hj).asModuleEquiv.symm (Submodule.Quotient.mk v'), ?_⟩
  have hact_sp : (twoRowSpechtSubrep F hj').toRepresentation.asAlgebraHom a v' = v := by
    apply Subtype.ext
    rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply]
    change (permutationModule (R := F) ν).ρ.asAlgebraHom a
      (e (YoungTableau.polytabloid (R := F) t')) = e (YoungTableau.polytabloid (R := F) t)
    rw [twoRowColumnAntisymmetrizer_apply_shapeEquiv F hj' t,
      asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul_polytabloid,
      permutationForm_comm, htt', one_smul]
  intro h0
  have h0' := congrArg (twoRowSimpleHead F hj).asModuleEquiv h0
  rw [map_zero, Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
    twoRowSimpleHead_def, quotient_asAlgebraHom_mk, hact_sp,
    Submodule.Quotient.mk_eq_zero] at h0'
  have hrad := (mem_twoRowSpechtRadical_iff F hj v).mp h0' v'.val ht'_mem
  change tabloidForm (R := F) ν
    (e (YoungTableau.polytabloid (R := F) t')) (e (YoungTableau.polytabloid (R := F) t)) = 0
    at hrad
  rw [tabloidForm_permutationModuleShapePartitionEquiv F ν, permutationForm_comm, htt'] at hrad
  exact one_ne_zero hrad

/-- **Pairwise non-isomorphism of simple heads**: for `i < j` with `2 * j < m`, the simple
`F[S_m]`-modules `D^{(m - i, i)}` and `D^{(m - j, j)}` are not isomorphic. -/
theorem twoRowSimpleHead_not_equiv_of_lt (F : Type*) [Field F] {m i j : ℕ}
    (hij : i < j) (hj : 2 * j < m) :
    IsEmpty ((twoRowSimpleHead F (by omega : 2 * i < m)).asModule ≃ₗ[
      MonoidAlgebra F (Equiv.Perm (Fin m))] (twoRowSimpleHead F hj).asModule) := by
  let hi : 2 * i < m := by omega
  let hi' : 2 * i ≤ m := by omega
  let hj' : 2 * j ≤ m := by omega
  obtain ⟨t, y, hy⟩ := exists_twoRowColumnAntisymmetrizer_smul_simpleHead_ne_zero F hj
  refine isEmpty_linearEquiv_of_annihilates (twoRowColumnAntisymmetrizer F hj' t) ?_ ⟨y, hy⟩
  intro x
  apply (twoRowSimpleHead F hi).asModuleEquiv.injective
  rw [map_zero, Representation.asModuleEquiv_map_smul]
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ ((twoRowSimpleHead F hi).asModuleEquiv x)
  rw [← hv, twoRowSimpleHead_def, quotient_asAlgebraHom_mk]
  have hv0 : (twoRowSpechtSubrep F hi').toRepresentation.asAlgebraHom
      (twoRowColumnAntisymmetrizer F hj' t) v = 0 := by
    apply Subtype.ext
    rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply]
    exact asAlgebraHom_columnAntisymmetrizer_eq_zero_of_lt F hij hj' t v.val
  rw [hv0, Submodule.Quotient.mk_zero]

/-- **Multiplicity of `D^{(m - i, i)}` in its own radical `R^{(m - i, i)}` is zero**:
`[R^{(m - i, i)} : D^{(m - i, i)}] = 0` for `2 * i < m`. -/
theorem jordanHolderMultiplicity_twoRowSpechtRadical_self (F : Type*) [Field F] {m i : ℕ}
    (hi : 2 * i < m) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtRadical F hi).toRepresentation.asModule
      (twoRowSimpleHead F hi).asModule = 0 := by
  let hi' : 2 * i ≤ m := by omega
  let ν := Nat.Partition.twoRow m i hi'
  let e := permutationModuleShapePartitionEquiv F ν
  obtain ⟨t, y, hy⟩ := exists_twoRowColumnAntisymmetrizer_smul_simpleHead_ne_zero F hi
  refine jordanHolderMultiplicity_eq_zero_of_annihilates
    (twoRowColumnAntisymmetrizer F hi' t) ?_ ⟨y, hy⟩
  intro x
  apply (twoRowSpechtRadical F hi).toRepresentation.asModuleEquiv.injective
  rw [map_zero, Representation.asModuleEquiv_map_smul]
  set r := (twoRowSpechtRadical F hi).toRepresentation.asModuleEquiv x
  apply Subtype.ext; apply Subtype.ext
  rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply,
    Subrepresentation.coe_toRepresentation_asAlgebraHom_apply]
  change (permutationModule (R := F) ν).ρ.asAlgebraHom
    (twoRowColumnAntisymmetrizer F hi' t) r.val.val = 0
  have hr_eq : r.val.val = e (e.symm r.val.val) := (e.toLinearEquiv.apply_symm_apply _).symm
  rw [hr_eq, twoRowColumnAntisymmetrizer_apply_shapeEquiv F hi' t,
    asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul_polytabloid]
  have ht_mem : e (YoungTableau.polytabloid (R := F) t) ∈ twoRowSpechtSubrep F hi' := by
    rw [← Subrepresentation.mem_toSubmodule, twoRowSpechtSubrep_toSubmodule_eq_map F hi']
    exact Submodule.mem_map_of_mem (polytabloid_mem_spechtSubrepresentation t)
  have h0 := (mem_twoRowSpechtRadical_iff F hi r.val).mp r.property
    (e (YoungTableau.polytabloid (R := F) t)) ht_mem
  rw [hr_eq, tabloidForm_permutationModuleShapePartitionEquiv F ν, permutationForm_comm] at h0
  rw [h0, zero_smul, map_zero]

/-- **Self-multiplicity of the simple head in a two-row Specht module**:
`[S^{(m - i, i)} : D^{(m - i, i)}] = 1` for `2 * i < m`. -/
theorem jordanHolderMultiplicity_twoRowSpecht_self (F : Type*) [Field F] {m i : ℕ}
    (hi : 2 * i < m) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F (by omega : 2 * i ≤ m)).toRepresentation.asModule
      (twoRowSimpleHead F hi).asModule = 1 := by
  let hi' : 2 * i ≤ m := by omega
  let A := MonoidAlgebra F (Equiv.Perm (Fin m))
  let M := (twoRowSpechtSubrep F hi').toRepresentation.asModule
  let p : Submodule A M := (twoRowSpechtRadical F hi).asSubmodule
  rw [TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient p]
  have hrad : TauCeti.jordanHolderMultiplicity A p (twoRowSimpleHead F hi).asModule = 0 := by
    rw [← TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
      (Subrepresentation.asModuleEquivAsSubmodule (twoRowSpechtRadical F hi))]
    exact jordanHolderMultiplicity_twoRowSpechtRadical_self F hi
  have hquot : TauCeti.jordanHolderMultiplicity A (M ⧸ p) (twoRowSimpleHead F hi).asModule = 1 := by
    have hsim : IsSimpleModule A (M ⧸ p) :=
      (quotientAsModuleEquiv (twoRowSpechtRadical F hi)).isSimpleModule_iff.mp
        (isSimpleModule_twoRowSimpleHead F hi)
    exact TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv
      (twoRowSimpleHead F hi).asModule (quotientAsModuleEquiv (twoRowSpechtRadical F hi)).symm
  rw [hrad, hquot, zero_add]

/-- **Upper-triangularity of two-row decomposition numbers**: for `i < j` with `2 * j < m`,
`[S^{(m - i, i)} : D^{(m - j, j)}] = 0`. -/
theorem jordanHolderMultiplicity_twoRowSpecht_eq_zero_of_lt (F : Type*) [Field F] {m i j : ℕ}
    (hij : i < j) (hj : 2 * j < m) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F (by omega : 2 * i ≤ m)).toRepresentation.asModule
      (twoRowSimpleHead F hj).asModule = 0 := by
  let hi' : 2 * i ≤ m := by omega
  let hj' : 2 * j ≤ m := by omega
  obtain ⟨t, y, hy⟩ := exists_twoRowColumnAntisymmetrizer_smul_simpleHead_ne_zero F hj
  refine jordanHolderMultiplicity_eq_zero_of_annihilates
    (twoRowColumnAntisymmetrizer F hj' t) ?_ ⟨y, hy⟩
  intro x
  apply (twoRowSpechtSubrep F hi').toRepresentation.asModuleEquiv.injective
  rw [map_zero, Representation.asModuleEquiv_map_smul]
  apply Subtype.ext
  rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply]
  exact asAlgebraHom_columnAntisymmetrizer_eq_zero_of_lt F hij hj' t _

/-- When `2 < m` and `(m : F) ≠ 0`, the radical of `S^{(m - 1, 1)}` is trivial (`⊥`). -/
theorem twoRowSpechtRadical_one_eq_bot (F : Type*) [Field F] {m : ℕ}
    (hm : 2 < m) (hcast : (m : F) ≠ 0) :
    twoRowSpechtRadical F (by omega : 2 * 1 < m) = ⊥ := by
  have hirr := spechtSubrep_one_isIrreducible_of_cast_ne_zero F (by omega) hcast
  exact (eq_bot_or_eq_top (twoRowSpechtRadical F (by omega : 2 * 1 < m))).resolve_right
    (twoRowSpechtRadical_ne_top F (by omega : 2 * 1 < m))

/-- When `2 < m` and `(m : F) = 0`, the radical of `S^{(m - 1, 1)}` is the pullback of the
`1`-dimensional all-ones subrepresentation `⟨𝟏⟩ ≤ M^{(m - 1, 1)}`. -/
theorem twoRowSpechtRadical_one_eq_allOnes (F : Type*) [Field F] {m : ℕ}
    (hm : 2 < m) (hcast : (m : F) = 0) :
    (twoRowSpechtRadical F (by omega : 2 * 1 < m)).toSubmodule =
      (allOnesSubrep F (by omega : 2 * 1 ≤ m)).toSubmodule.comap
        (twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m)).toSubmodule.subtype := by
  let hm1 : 2 * 1 ≤ m := by omega
  let hm1_lt : 2 * 1 < m := by omega
  let onesInSpecht : Subrepresentation (twoRowSpechtSubrep F hm1).toRepresentation :=
    { toSubmodule := (allOnesSubrep F hm1).toSubmodule.comap
        (twoRowSpechtSubrep F hm1).toSubmodule.subtype
      apply_mem_toSubmodule := fun σ _ hv ↦ (allOnesSubrep F hm1).apply_mem_toSubmodule σ hv }
  have hcoatom : IsCoatom onesInSpecht :=
    (Subrepresentation.isIrreducible_quotient_iff_isCoatom onesInSpecht).mp
      (finrank_and_isIrreducible_simpleHead_one_of_cast_eq_zero F (by omega) hcast).2
  have hle : onesInSpecht ≤ twoRowSpechtRadical F hm1_lt :=
    le_twoRowSpechtRadical_of_lt_top F hm1_lt (lt_top_iff_ne_top.mpr hcoatom.1)
  have heq : twoRowSpechtRadical F hm1_lt = onesInSpecht :=
    (eq_or_lt_of_le hle).elim Eq.symm fun hlt ↦
      absurd (hcoatom.2 _ hlt) (twoRowSpechtRadical_ne_top F hm1_lt)
  exact congrArg Subrepresentation.toSubmodule heq

/-- **James's multiplicity formula for `[S^{(m - 1, 1)} : D^{(m)}]`** (for `2 < m`):
`[S^{(m - 1, 1)} : D^{(m)}] = 1` if `(m : F) = 0`, and `0` otherwise. -/
theorem jordanHolderMultiplicity_specht_one_zero (F : Type*) [Field F] [DecidableEq F]
    {m : ℕ} (hm : 2 < m) :
    TauCeti.jordanHolderMultiplicity (MonoidAlgebra F (Equiv.Perm (Fin m)))
      (twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m)).toRepresentation.asModule
      (twoRowSimpleHead F (by omega : 2 * 0 < m)).asModule =
      if (m : F) = 0 then 1 else 0 := by
  let hm1 : 2 * 1 ≤ m := by omega
  let hm1_lt : 2 * 1 < m := by omega
  let hm0_lt : 2 * 0 < m := by omega
  let A := MonoidAlgebra F (Equiv.Perm (Fin m))
  let M := (twoRowSpechtSubrep F hm1).toRepresentation.asModule
  let p : Submodule A M := (twoRowSpechtRadical F hm1_lt).asSubmodule
  have hD1_not_D0 : IsEmpty ((twoRowSimpleHead F hm1_lt).asModule ≃ₗ[A]
      (twoRowSimpleHead F hm0_lt).asModule) :=
    ⟨fun e ↦ (twoRowSimpleHead_not_equiv_of_lt F (by omega : 0 < 1) hm1_lt).elim' e.symm⟩
  have hquot0 : TauCeti.jordanHolderMultiplicity A (M ⧸ p)
      (twoRowSimpleHead F hm0_lt).asModule = 0 := by
    have := isNoetherian_asModule_of_finiteDimensional (twoRowSpechtRadical F hm1_lt).quotient
    have := isArtinian_asModule_of_finiteDimensional (twoRowSpechtRadical F hm1_lt).quotient
    have : IsSimpleModule A (twoRowSpechtRadical F hm1_lt).quotient.asModule :=
      isSimpleModule_twoRowSimpleHead F hm1_lt
    rw [← TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
      (quotientAsModuleEquiv (twoRowSpechtRadical F hm1_lt))]
    exact TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule
      (twoRowSimpleHead F hm0_lt).asModule hD1_not_D0
  rw [TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient p, hquot0, add_zero,
    ← TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
      (Subrepresentation.asModuleEquivAsSubmodule (twoRowSpechtRadical F hm1_lt))]
  by_cases hcast : (m : F) = 0
  · rw [ite_eq_left hcast]
    have hsub : (allOnesSubrep F hm1).toSubmodule ≤ (twoRowSpechtSubrep F hm1).toSubmodule := by
      rw [allOnesSubrep_toSubmodule, Submodule.span_singleton_le_iff_mem]
      exact (allOnesPermVec_mem_spechtSubrep_one_iff F (by omega)).mpr hcast
    have hrad_eq := twoRowSpechtRadical_one_eq_allOnes F hm hcast
    let eRad : Representation.Equiv (twoRowSpechtRadical F hm1_lt).toRepresentation
        (allOnesSubrep F hm1).toRepresentation :=
      { toLinearEquiv :=
          { toFun := fun v ↦ ⟨v.val.val,
              Submodule.mem_comap.mp ((SetLike.ext_iff.mp hrad_eq v.val).mp v.property)⟩
            invFun := fun w ↦ ⟨⟨w.val, hsub w.property⟩,
              (SetLike.ext_iff.mp hrad_eq ⟨w.val, hsub w.property⟩).mpr
                  (Submodule.mem_comap.mpr w.property)⟩
            left_inv := fun _ ↦ by ext; rfl
            right_inv := fun _ ↦ by ext; rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
    let eAll := repEquivAsModuleEquiv
      (eRad.trans (twoRowSimpleHeadZeroEquivAllOnesSubrep F (by omega) hm1).symm)
    have : IsSimpleModule A (twoRowSpechtRadical F hm1_lt).toRepresentation.asModule :=
      eAll.isSimpleModule_iff.mpr (isSimpleModule_twoRowSimpleHead F hm0_lt)
    exact TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv
      (twoRowSimpleHead F hm0_lt).asModule eAll
  · rw [ite_eq_right hcast]
    have hbot : (twoRowSpechtRadical F hm1_lt).toSubmodule = ⊥ := by
      rw [twoRowSpechtRadical_one_eq_bot F hm hcast, Subrepresentation.toSubmodule_bot]
    have : Subsingleton (twoRowSpechtRadical F hm1_lt).toRepresentation.asModule :=
      ⟨fun x y ↦ (twoRowSpechtRadical F hm1_lt).toRepresentation.asModuleEquiv.injective <|
        Subtype.ext <| ((Submodule.mem_bot F).mp ((SetLike.ext_iff.mp hbot _).mp
          ((twoRowSpechtRadical F hm1_lt).toRepresentation.asModuleEquiv x).property)).trans
        ((Submodule.mem_bot F).mp ((SetLike.ext_iff.mp hbot _).mp
          ((twoRowSpechtRadical F hm1_lt).toRepresentation.asModuleEquiv y).property)).symm⟩
    exact TauCeti.jordanHolderMultiplicity_eq_zero_of_subsingleton _

end Multiplicities

end SymmetricGroup
