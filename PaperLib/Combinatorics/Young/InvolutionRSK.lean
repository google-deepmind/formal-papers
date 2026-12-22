/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import TauCeti.Combinatorics.Young.Schensted.Symmetry

/-!
# The Robinson--Schensted Correspondence for Involutions

This module establishes the classical restriction of the Robinson--Schensted correspondence to
involutions in the symmetric group `Equiv.Perm (Fin n)`, building directly on `TauCeti.rsk` and
Schützenberger's symmetry theorem `Equiv.Perm.rsk_inv`.

Because `Equiv.Perm.rsk_inv` shows that inverting a permutation `σ` exchanges its insertion and
recording tableaux, `σ` is an involution (`σ * σ = 1`, equivalently `σ⁻¹ = σ` or
`Function.Involutive σ`) if and only if its insertion and recording tableaux coincide. Consequently,
`TauCeti.rsk` restricts to a canonical bijection between involutions of `Fin n` and single standard
Young tableaux of size `n` (ranging over all partitions `μ : n.Partition`), as well as a fixed-shape
bijection for each `μ : n.Partition`. Taking cardinalities identifies the number of involutions in
`Equiv.Perm (Fin n)` with `∑ μ : n.Partition, standardCount (YoungDiagram.ofPartition μ)`.

## Main declarations

- `TauCeti.rsk_fst_eq_snd_iff_mul_self_eq_one`, `TauCeti.rsk_snd_eq_fst_of_mul_self_eq_one`,
  `TauCeti.rsk_symm_diag_mul_self_eq_one`: tableau-equality characterizations of involutions under
  `TauCeti.rsk`.
- `TauCeti.involutionPermEquiv`: canonical equivalence between
  `{σ : Equiv.Perm (Fin n) // σ * σ = 1}` and `{σ : Equiv.Perm (Fin n) // Function.Involutive σ}`.
- `TauCeti.rskInvolutionEquiv`, `TauCeti.rsk_rskInvolutionEquiv_symm`,
  `TauCeti.rskInvolutiveEquiv`: canonical bijections between involutions of `Fin n` and
  `Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)`.
- `TauCeti.rskInvolutionShapeEquiv`, `TauCeti.card_involution_shape_eq_standardCount`: fixed-shape
  restriction of the involution bijection to a partition `μ : n.Partition` and its cardinality.
- `TauCeti.card_involution_eq_sum_standardCount`, `TauCeti.card_filter_mul_self_eq_one`,
  `TauCeti.card_involutive_eq_sum_standardCount`: cardinality identities equating the number of
  involutions of `Fin n` with the sum of `standardCount (YoungDiagram.ofPartition μ)` over all
  `μ : n.Partition`.
- `TauCeti.card_involution_zero`, `TauCeti.card_involution_one`, `TauCeti.card_involution_two`,
  `TauCeti.card_involution_three`, `TauCeti.card_involution_four`,
  `TauCeti.sum_standardCount_zero`, `TauCeti.sum_standardCount_one`,
  `TauCeti.sum_standardCount_two`, `TauCeti.sum_standardCount_three`,
  `TauCeti.sum_standardCount_four`, `TauCeti.exists_rsk_fst_eq_snd_ne_one_three`,
  `TauCeti.exists_rsk_fst_ne_snd_three`: concrete numerical witnesses for `n = 0, 1, 2, 3, 4`
  (`1, 1, 2, 4, 10`) and nontrivial involution / non-involution witnesses on `Fin 3`.

## References

* M. Aigner, *A Course in Enumeration*, Springer GTM 238 (2007), Chapter 8.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.13.
-/

@[expose] public section

namespace TauCeti

/-! ### Tableau characterization of involutions -/

/-- A permutation `σ` of `Fin n` is an involution (`σ * σ = 1`) if and only if its insertion and
recording tableaux under the Robinson--Schensted correspondence coincide. -/
theorem rsk_fst_eq_snd_iff_mul_self_eq_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (rsk n σ).2.1 = (rsk n σ).2.2 ↔ σ * σ = 1 := by
  rw [← inv_eq_iff_mul_eq_one]
  constructor
  · intro h
    apply (rsk n).injective
    rw [Equiv.Perm.rsk_inv]
    rcases hx : rsk n σ with ⟨μ, P, Q⟩
    rw [hx] at h
    dsimp only at h ⊢
    rw [h]
  · intro h
    have hinv : rsk n σ⁻¹ = rsk n σ := congrArg (rsk n) h
    rw [Equiv.Perm.rsk_inv] at hinv
    rcases hx : rsk n σ with ⟨μ, P, Q⟩
    rw [hx] at hinv
    dsimp only at hinv ⊢
    have hpq : Q = P ∧ P = Q := by
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] using hinv
    exact hpq.2

/-- For an involution `σ * σ = 1`, the recording tableau of `σ` equals its insertion tableau. -/
theorem rsk_snd_eq_fst_of_mul_self_eq_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ * σ = 1) :
    (rsk n σ).2.2 = (rsk n σ).2.1 :=
  ((rsk_fst_eq_snd_iff_mul_self_eq_one σ).mpr hσ).symm

/-- The inverse Robinson--Schensted image of a diagonal pair `(T, T)` of shape `μ` is an
involution. -/
theorem rsk_symm_diag_mul_self_eq_one {n : ℕ} (μ : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (rsk n).symm ⟨μ, T, T⟩ * (rsk n).symm ⟨μ, T, T⟩ = 1 := by
  rw [← rsk_fst_eq_snd_iff_mul_self_eq_one, Equiv.apply_symm_apply]

/-! ### Canonical bijections for involutions -/

/-- Algebraic involutions (`σ * σ = 1`) in `Equiv.Perm (Fin n)` are canonically equivalent to
functionally involutive permutations (`Function.Involutive σ`). -/
def involutionPermEquiv (n : ℕ) :
    {σ : Equiv.Perm (Fin n) // σ * σ = 1} ≃ {σ : Equiv.Perm (Fin n) // Function.Involutive σ} where
  toFun σ := ⟨σ.val, fun x ↦ by
    have h := Equiv.congr_fun σ.property x
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h⟩
  invFun σ := ⟨σ.val, Equiv.ext fun x ↦ by
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using σ.property x⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- `involutionPermEquiv` preserves the underlying permutation. -/
@[simp]
theorem involutionPermEquiv_apply_val {n : ℕ} (σ : {σ : Equiv.Perm (Fin n) // σ * σ = 1}) :
    (involutionPermEquiv n σ).val = σ.val :=
  rfl

/-- The inverse of `involutionPermEquiv` preserves the underlying permutation. -/
@[simp]
theorem involutionPermEquiv_symm_apply_val {n : ℕ}
    (σ : {σ : Equiv.Perm (Fin n) // Function.Involutive σ}) :
    ((involutionPermEquiv n).symm σ).val = σ.val :=
  rfl

/-- **The Robinson--Schensted correspondence for involutions**: involutions in `Equiv.Perm (Fin n)`
correspond bijectively to standard Young tableaux whose shape ranges over all partitions of `n`. -/
noncomputable def rskInvolutionEquiv (n : ℕ) :
    {σ : Equiv.Perm (Fin n) // σ * σ = 1} ≃
      Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ) where
  toFun σ := ⟨(rsk n σ.val).1, (rsk n σ.val).2.1⟩
  invFun x := ⟨(rsk n).symm ⟨x.1, x.2, x.2⟩, rsk_symm_diag_mul_self_eq_one x.1 x.2⟩
  left_inv σ := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.symm_apply_eq]
    have h := rsk_snd_eq_fst_of_mul_self_eq_one σ.property
    rcases hr : rsk n σ.val with ⟨μ, P, Q⟩
    rw [hr] at h
    dsimp only at h ⊢
    rw [h]
  right_inv x := by
    rcases x with ⟨μ, T⟩
    dsimp only
    rw [Equiv.apply_symm_apply]

/-- `rskInvolutionEquiv` extracts the shape and insertion tableau of an involution. -/
@[simp]
theorem rskInvolutionEquiv_apply {n : ℕ} (σ : {σ : Equiv.Perm (Fin n) // σ * σ = 1}) :
    rskInvolutionEquiv n σ = ⟨(rsk n σ.val).1, (rsk n σ.val).2.1⟩ :=
  rfl

/-- The inverse of `rskInvolutionEquiv` applies `(rsk n).symm` to the diagonal tableau pair. -/
@[simp]
theorem rskInvolutionEquiv_symm_apply_val {n : ℕ}
    (x : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ((rskInvolutionEquiv n).symm x).val = (rsk n).symm ⟨x.1, x.2, x.2⟩ :=
  rfl

/-- Applying `rsk n` to the involution associated with a tableau `⟨μ, T⟩` recovers the diagonal pair
`⟨μ, T, T⟩`. -/
theorem rsk_rskInvolutionEquiv_symm {n : ℕ}
    (x : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    rsk n ((rskInvolutionEquiv n).symm x).val = ⟨x.1, x.2, x.2⟩ := by
  simp only [rskInvolutionEquiv_symm_apply_val, Equiv.apply_symm_apply]

/-- Functionally involutive permutations of `Fin n` correspond bijectively via Robinson--Schensted
insertion to standard Young tableaux of size `n`. -/
noncomputable def rskInvolutiveEquiv (n : ℕ) :
    {σ : Equiv.Perm (Fin n) // Function.Involutive σ} ≃
      Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ) :=
  (involutionPermEquiv n).symm.trans (rskInvolutionEquiv n)

/-- `rskInvolutiveEquiv` extracts the shape and insertion tableau of an involutive permutation. -/
@[simp]
theorem rskInvolutiveEquiv_apply {n : ℕ}
    (σ : {σ : Equiv.Perm (Fin n) // Function.Involutive σ}) :
    rskInvolutiveEquiv n σ = ⟨(rsk n σ.val).1, (rsk n σ.val).2.1⟩ :=
  rfl

/-- The inverse of `rskInvolutiveEquiv` applies `(rsk n).symm` to the diagonal tableau pair. -/
@[simp]
theorem rskInvolutiveEquiv_symm_apply_val {n : ℕ}
    (x : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ((rskInvolutiveEquiv n).symm x).val = (rsk n).symm ⟨x.1, x.2, x.2⟩ :=
  rfl

private theorem sigma_diag_eqRec_eq {n : ℕ} {μ : n.Partition}
    {x : Σ ν : n.Partition,
      StandardYoungTableau (YoungDiagram.ofPartition ν) ×
        StandardYoungTableau (YoungDiagram.ofPartition ν)}
    (hshape : x.1 = μ) (heq : x.2.2 = x.2.1) :
    (⟨μ, hshape ▸ x.2.1, hshape ▸ x.2.1⟩ :
      Σ ν : n.Partition,
        StandardYoungTableau (YoungDiagram.ofPartition ν) ×
          StandardYoungTableau (YoungDiagram.ofPartition ν)) = x := by
  rcases x with ⟨ν, P, Q⟩
  dsimp only at hshape heq ⊢
  subst hshape
  rw [heq]

private theorem eqRec_fst_of_sigma_eq {n : ℕ} {μ : n.Partition}
    {T : StandardYoungTableau (YoungDiagram.ofPartition μ)}
    {x : Σ ν : n.Partition,
      StandardYoungTableau (YoungDiagram.ofPartition ν) ×
        StandardYoungTableau (YoungDiagram.ofPartition ν)}
    (hx : x = ⟨μ, T, T⟩) (hshape : x.1 = μ) :
    hshape ▸ x.2.1 = T := by
  subst hx
  rfl

/-- **Fixed-shape Robinson--Schensted correspondence for involutions**: involutions in
`Equiv.Perm (Fin n)` with Robinson--Schensted shape `μ` correspond bijectively to standard Young
tableaux of shape `YoungDiagram.ofPartition μ`. -/
noncomputable def rskInvolutionShapeEquiv {n : ℕ} (μ : n.Partition) :
    {σ : Equiv.Perm (Fin n) // σ * σ = 1 ∧ (rsk n σ).1 = μ} ≃
      StandardYoungTableau (YoungDiagram.ofPartition μ) where
  toFun σ := σ.property.2 ▸ (rsk n σ.val).2.1
  invFun T :=
    ⟨(rsk n).symm ⟨μ, T, T⟩, rsk_symm_diag_mul_self_eq_one μ T, by
      rw [Equiv.apply_symm_apply]⟩
  left_inv σ := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.symm_apply_eq]
    exact sigma_diag_eqRec_eq σ.property.2 (rsk_snd_eq_fst_of_mul_self_eq_one σ.property.1)
  right_inv T := by
    exact eqRec_fst_of_sigma_eq ((rsk n).apply_symm_apply ⟨μ, T, T⟩) _

/-- `rskInvolutionShapeEquiv` transports the insertion tableau along the shape equality. -/
@[simp]
theorem rskInvolutionShapeEquiv_apply {n : ℕ} {μ : n.Partition}
    (σ : {σ : Equiv.Perm (Fin n) // σ * σ = 1 ∧ (rsk n σ).1 = μ}) :
    rskInvolutionShapeEquiv μ σ = σ.property.2 ▸ (rsk n σ.val).2.1 :=
  rfl

/-- The inverse of `rskInvolutionShapeEquiv` sends `T` to `(rsk n).symm ⟨μ, T, T⟩`. -/
@[simp]
theorem rskInvolutionShapeEquiv_symm_apply_val {n : ℕ} (μ : n.Partition)
    (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ((rskInvolutionShapeEquiv μ).symm T).val = (rsk n).symm ⟨μ, T, T⟩ :=
  rfl

/-! ### Cardinality identities -/

/-- The number of involutions in `Equiv.Perm (Fin n)` equals the sum of the numbers of standard
Young tableaux over all partitions of `n`. -/
theorem card_involution_eq_sum_standardCount (n : ℕ) :
    Fintype.card {σ : Equiv.Perm (Fin n) // σ * σ = 1} =
      ∑ μ : n.Partition, standardCount (YoungDiagram.ofPartition μ) := by
  rw [Fintype.card_congr (rskInvolutionEquiv n), Fintype.card_sigma]
  simp only [standardCount_def]

/-- The cardinality of the finset of involutions in `Equiv.Perm (Fin n)` equals the sum of
`standardCount (YoungDiagram.ofPartition μ)` over all partitions `μ` of `n`. -/
theorem card_filter_mul_self_eq_one (n : ℕ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ * σ = 1)).card =
      ∑ μ : n.Partition, standardCount (YoungDiagram.ofPartition μ) := by
  rw [← Fintype.card_subtype, card_involution_eq_sum_standardCount]

/-- The number of functionally involutive permutations of `Fin n` equals the sum of
`standardCount (YoungDiagram.ofPartition μ)` over all partitions `μ` of `n`. -/
theorem card_involutive_eq_sum_standardCount (n : ℕ)
    [Fintype {σ : Equiv.Perm (Fin n) // Function.Involutive σ}] :
    Fintype.card {σ : Equiv.Perm (Fin n) // Function.Involutive σ} =
      ∑ μ : n.Partition, standardCount (YoungDiagram.ofPartition μ) := by
  rw [Fintype.card_congr (rskInvolutiveEquiv n), Fintype.card_sigma]
  simp only [standardCount_def]

/-- The number of involutions in `Equiv.Perm (Fin n)` with Robinson--Schensted shape `μ` equals
`standardCount (YoungDiagram.ofPartition μ)`. -/
theorem card_involution_shape_eq_standardCount {n : ℕ} (μ : n.Partition)
    [Fintype {σ : Equiv.Perm (Fin n) // σ * σ = 1 ∧ (rsk n σ).1 = μ}] :
    Fintype.card {σ : Equiv.Perm (Fin n) // σ * σ = 1 ∧ (rsk n σ).1 = μ} =
      standardCount (YoungDiagram.ofPartition μ) := by
  rw [Fintype.card_congr (rskInvolutionShapeEquiv μ), standardCount_def]

/-! ### Concrete witnesses -/

/-- There is `1` involution in `Equiv.Perm (Fin 0)`. -/
theorem card_involution_zero :
    Fintype.card {σ : Equiv.Perm (Fin 0) // σ * σ = 1} = 1 := by
  decide

/-- There is `1` involution in `Equiv.Perm (Fin 1)`. -/
theorem card_involution_one :
    Fintype.card {σ : Equiv.Perm (Fin 1) // σ * σ = 1} = 1 := by
  decide

/-- There are `2` involutions in `Equiv.Perm (Fin 2)`. -/
theorem card_involution_two :
    Fintype.card {σ : Equiv.Perm (Fin 2) // σ * σ = 1} = 2 := by
  decide

/-- There are `4` involutions in `Equiv.Perm (Fin 3)`. -/
theorem card_involution_three :
    Fintype.card {σ : Equiv.Perm (Fin 3) // σ * σ = 1} = 4 := by
  decide

/-- There are `10` involutions in `Equiv.Perm (Fin 4)`. -/
theorem card_involution_four :
    Fintype.card {σ : Equiv.Perm (Fin 4) // σ * σ = 1} = 10 := by
  decide

/-- The sum of `standardCount` over all partitions of `0` is `1`. -/
theorem sum_standardCount_zero :
    ∑ μ : (0 : ℕ).Partition, standardCount (YoungDiagram.ofPartition μ) = 1 := by
  rw [← card_involution_eq_sum_standardCount, card_involution_zero]

/-- The sum of `standardCount` over all partitions of `1` is `1`. -/
theorem sum_standardCount_one :
    ∑ μ : (1 : ℕ).Partition, standardCount (YoungDiagram.ofPartition μ) = 1 := by
  rw [← card_involution_eq_sum_standardCount, card_involution_one]

/-- The sum of `standardCount` over all partitions of `2` is `2`. -/
theorem sum_standardCount_two :
    ∑ μ : (2 : ℕ).Partition, standardCount (YoungDiagram.ofPartition μ) = 2 := by
  rw [← card_involution_eq_sum_standardCount, card_involution_two]

/-- The sum of `standardCount` over all partitions of `3` is `4`. -/
theorem sum_standardCount_three :
    ∑ μ : (3 : ℕ).Partition, standardCount (YoungDiagram.ofPartition μ) = 4 := by
  rw [← card_involution_eq_sum_standardCount, card_involution_three]

/-- The sum of `standardCount` over all partitions of `4` is `10`. -/
theorem sum_standardCount_four :
    ∑ μ : (4 : ℕ).Partition, standardCount (YoungDiagram.ofPartition μ) = 10 := by
  rw [← card_involution_eq_sum_standardCount, card_involution_four]

/-- Non-vacuity witness on `Fin 3`: the transposition `Equiv.swap 0 1` is a non-identity
involution, so its insertion and recording tableaux under `rsk 3` coincide. -/
theorem exists_rsk_fst_eq_snd_ne_one_three :
    ∃ σ : Equiv.Perm (Fin 3), σ ≠ 1 ∧ σ * σ = 1 ∧ (rsk 3 σ).2.1 = (rsk 3 σ).2.2 := by
  refine ⟨Equiv.swap 0 1, by decide, by decide, ?_⟩
  exact (rsk_fst_eq_snd_iff_mul_self_eq_one _).mpr (by decide)

/-- Non-tautology witness on `Fin 3`: the 3-cycle `Equiv.swap 0 1 * Equiv.swap 1 2` is not an
involution, so its insertion and recording tableaux under `rsk 3` are distinct. -/
theorem exists_rsk_fst_ne_snd_three :
    ∃ σ : Equiv.Perm (Fin 3), σ * σ ≠ 1 ∧ (rsk 3 σ).2.1 ≠ (rsk 3 σ).2.2 := by
  refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, ?_⟩
  intro h
  have hmul := (rsk_fst_eq_snd_iff_mul_self_eq_one _).mp h
  exact (by decide : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) *
    (Equiv.swap 0 1 * Equiv.swap 1 2) ≠ 1) hmul

end TauCeti
