module

public import PaperLib.GroupTheory.Coxeter.DescentCharacterMap

import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import PaperLib.GroupTheory.Coxeter.ParabolicSymmetry
import TauCeti.GroupTheory.Coxeter.Poincare
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Symmetry of Solomon's Descent Algebra

This module proves the Blessenohl--Hohlweg--Schocker symmetry theorem for the descent algebra of
any finite Coxeter system `(W, B)` directly under standard Lean axioms (via the parabolic
fixed-chamber symmetry theorem in `PaperLib.GroupTheory.Coxeter.ParabolicSymmetry`), derives its
immediate consequences for minimal coset sums and sign-character evaluation, and establishes
unconditional special cases and sharpness counterexamples.

## Main declarations

* `CoxeterSystem.bhs_solomonHom_symmetry`: the Blessenohl--Hohlweg--Schocker symmetry identity
  `Φ(x)(y) = Φ(y)(x)` for all `x, y ∈ cs.descentAlgebra ℚ`.
* `CoxeterSystem.bhs_minimalCosetSum_symmetry`: symmetry on the minimal coset sum basis
  `∑_{w ∈ X_J} Ind_{W_I}^W 1(w) = ∑_{w ∈ X_I} Ind_{W_J}^W 1(w)`.
* `CoxeterSystem.bhs_eval_signCharacter`,
  `CoxeterSystem.bhs_eval_signCharacter_minimalCosetSum`: evaluating the sign character `ε` on
  `x ∈ cs.descentAlgebra ℚ` yields `Φ(x)(w_0)`, and in particular
  `∑_{w ∈ X_J} (-1)^{ℓ(w)} = Ind_{W_J}^W 1(w_0)`.
* `CoxeterSystem.bhs_symmetry_univ_left`, `CoxeterSystem.bhs_symmetry_univ_right`,
  `CoxeterSystem.bhs_symmetry_empty_left`, `CoxeterSystem.bhs_symmetry_empty_right`,
  `CoxeterSystem.bhs_eval_signCharacter_empty`, `CoxeterSystem.bhs_eval_signCharacter_univ`,
  `CoxeterSystem.permThree_bhs_eval_signCharacter_witness`: direct boundary special cases.
* `CoxeterSystem.permThree_no_solomonHom_extension`,
  `CoxeterSystem.permThree_subMinimalCosetSum_not_mem_descentAlgebra`,
  `CoxeterSystem.permThree_eval_signCharacter_neg_outside_descentAlgebra`: hypothesis-sharpness
  counterexamples on `Equiv.Perm (Fin 3)`.

## References

* Hasan Arslan, *A New Approach to a Theorem of Eng*, arXiv:2001.04022 (2020) (source licensed
  under CC BY 4.0).
-/

public section

namespace CoxeterSystem

/-! ### Blessenohl-Hohlweg-Schocker symmetry theorem and corollaries -/

section SymmetryPillar

private lemma sum_parabolicFixedSum_conj
    {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [Fintype W] (I J : Set B) :
    ∑ u : W, PaperLib.Coxeter.parabolicFixedSum cs
        (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J)) (cs.parabolic I) =
      Nat.card (cs.parabolic J) * Nat.card (cs.parabolic I) *
        ∑ w ∈ cs.minimalCosetRepFinset J,
          Nat.card {c : W ⧸ cs.parabolic I // w • c = c} := by
  classical
  let _ := Fintype.ofFinite (cs.parabolic I)
  let _ := Fintype.ofFinite (cs.parabolic J)
  let _ := Fintype.ofFinite (W ⧸ cs.parabolic I)
  have hstep1 : ∑ u : W, PaperLib.Coxeter.parabolicFixedSum cs
      (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J)) (cs.parabolic I) =
      ∑ u : W, ∑ q : cs.parabolic I, ∑ a : cs.parabolic J,
        if cs.IsMinimalCosetRep J ((u * a.val)⁻¹ * q.val⁻¹ * (u * a.val)) then 1 else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [PaperLib.Coxeter.parabolicFixedSum_eq_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [PaperLib.Coxeter.parabolicFixedCount_conj_parabolic]
    let _ := Fintype.ofFinite
      {a : cs.parabolic J // cs.IsMinimalCosetRep J ((u * a.val)⁻¹ * q.val⁻¹ * (u * a.val))}
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hstep2 : ∑ u : W, ∑ q : cs.parabolic I, ∑ a : cs.parabolic J,
      (if cs.IsMinimalCosetRep J ((u * a.val)⁻¹ * q.val⁻¹ * (u * a.val)) then 1 else 0) =
      Nat.card (cs.parabolic J) *
        ∑ u : W, ∑ q : cs.parabolic I,
          if cs.IsMinimalCosetRep J (u * q.val * u⁻¹) then 1 else 0 := by
    calc ∑ u : W, ∑ q : cs.parabolic I, ∑ a : cs.parabolic J,
            (if cs.IsMinimalCosetRep J ((u * a.val)⁻¹ * q.val⁻¹ * (u * a.val)) then 1 else 0)
        = ∑ u : W, ∑ a : cs.parabolic J, ∑ q : cs.parabolic I,
            (if cs.IsMinimalCosetRep J ((u * a.val)⁻¹ * q.val⁻¹ * (u * a.val)) then 1 else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : cs.parabolic J, ∑ u : W, ∑ q : cs.parabolic I,
            (if cs.IsMinimalCosetRep J ((u * a.val)⁻¹ * q.val⁻¹ * (u * a.val)) then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ _a : cs.parabolic J, ∑ u : W, ∑ q : cs.parabolic I,
            (if cs.IsMinimalCosetRep J (u * q.val * u⁻¹) then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hshift : ∑ u : W, ∑ q : cs.parabolic I,
                (if cs.IsMinimalCosetRep J ((u * a.val)⁻¹ * q.val⁻¹ * (u * a.val))
                  then 1 else 0) =
                ∑ u : W, ∑ q : cs.parabolic I,
                  (if cs.IsMinimalCosetRep J (u⁻¹ * q.val⁻¹ * u) then 1 else 0) :=
              Fintype.sum_equiv (Equiv.mulRight a.val) _ _ fun _ ↦ rfl
            rw [hshift]
            refine Fintype.sum_equiv (Equiv.inv W) _ _ fun u ↦ ?_
            refine Fintype.sum_equiv (Equiv.inv (cs.parabolic I)) _ _ fun q ↦ ?_
            simp [Equiv.inv_apply]
      _ = Nat.card (cs.parabolic J) *
            ∑ u : W, ∑ q : cs.parabolic I,
              (if cs.IsMinimalCosetRep J (u * q.val * u⁻¹) then 1 else 0) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hstep3 : ∑ u : W, ∑ q : cs.parabolic I,
      (if cs.IsMinimalCosetRep J (u * q.val * u⁻¹) then 1 else 0) =
      Nat.card (cs.parabolic I) *
        ∑ w ∈ cs.minimalCosetRepFinset J,
          Nat.card {c : W ⧸ cs.parabolic I // w • c = c} := by
    have hsplit : ∀ (u : W) (q : cs.parabolic I),
        (if cs.IsMinimalCosetRep J (u * q.val * u⁻¹) then 1 else 0) =
          ∑ w ∈ cs.minimalCosetRepFinset J, if u * q.val * u⁻¹ = w then 1 else 0 := by
      intro u q
      split_ifs with hmin
      · have hmem : u * q.val * u⁻¹ ∈ cs.minimalCosetRepFinset J :=
          cs.mem_minimalCosetRepFinset.mpr hmin
        rw [Finset.sum_eq_single (u * q.val * u⁻¹)]
        · simp
        · intro w _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hmem hnot
      · refine (Finset.sum_eq_zero fun w hw ↦ ?_).symm
        have hne : u * q.val * u⁻¹ ≠ w := fun heq ↦
          hmin (heq ▸ cs.mem_minimalCosetRepFinset.mp hw)
        simp [hne]
    simp_rw [hsplit]
    have hswap : ∑ u : W, ∑ q : cs.parabolic I,
        ∑ w ∈ cs.minimalCosetRepFinset J, (if u * q.val * u⁻¹ = w then 1 else 0) =
        ∑ w ∈ cs.minimalCosetRepFinset J, ∑ u : W, ∑ q : cs.parabolic I,
          (if u * q.val * u⁻¹ = w then 1 else 0) := by
      calc ∑ u : W, ∑ q : cs.parabolic I, ∑ w ∈ cs.minimalCosetRepFinset J,
              (if u * q.val * u⁻¹ = w then 1 else 0)
          = ∑ u : W, ∑ w ∈ cs.minimalCosetRepFinset J, ∑ q : cs.parabolic I,
              (if u * q.val * u⁻¹ = w then 1 else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ w ∈ cs.minimalCosetRepFinset J, ∑ u : W, ∑ q : cs.parabolic I,
              (if u * q.val * u⁻¹ = w then 1 else 0) := Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hinner_q : ∀ u : W,
        (∑ q : cs.parabolic I, if u * q.val * u⁻¹ = w then 1 else 0) =
          if w • (QuotientGroup.mk u : W ⧸ cs.parabolic I) = QuotientGroup.mk u then
            1
          else 0 := by
      intro u
      have hfix_iff : u⁻¹ * w * u ∈ cs.parabolic I ↔
          w • (QuotientGroup.mk u : W ⧸ cs.parabolic I) = QuotientGroup.mk u := by
        change u⁻¹ * w * u ∈ cs.parabolic I ↔
          (QuotientGroup.mk (w * u) : W ⧸ cs.parabolic I) = QuotientGroup.mk u
        rw [QuotientGroup.eq]
        have heq : (w * u)⁻¹ * u = (u⁻¹ * w * u)⁻¹ := by group
        rw [heq, inv_mem_iff]
      simp only [← hfix_iff]
      split_ifs with hmem
      · rw [Finset.sum_eq_single (⟨u⁻¹ * w * u, hmem⟩ : cs.parabolic I)]
        · have heq : u * (u⁻¹ * w * u) * u⁻¹ = w := by group
          simp [heq]
        · intro q _ hne
          have hneq : u * q.val * u⁻¹ ≠ w := fun heq ↦ hne (Subtype.ext (by
            calc q.val = u⁻¹ * (u * q.val * u⁻¹) * u := by group
              _ = u⁻¹ * w * u := by rw [heq]))
          simp [hneq]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hneq : u * q.val * u⁻¹ ≠ w := fun heq ↦ hmem (by
          have : u⁻¹ * w * u = q.val := by rw [← heq]; group
          rw [this]; exact q.property)
        simp [hneq]
    simp_rw [hinner_q]
    let e : (W ⧸ cs.parabolic I) × cs.parabolic I ≃ W :=
      { toFun := fun p ↦ Quotient.out p.1 * p.2.val
        invFun := fun u ↦ (QuotientGroup.mk u,
          ⟨(Quotient.out (QuotientGroup.mk (s := cs.parabolic I) u))⁻¹ * u,
            QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩)
        left_inv := fun ⟨c, h⟩ ↦ by
          have hmk : (QuotientGroup.mk (Quotient.out c * h.val) : W ⧸ cs.parabolic I) = c := by
            have h1 : (QuotientGroup.mk (Quotient.out c * h.val) : W ⧸ cs.parabolic I) =
                QuotientGroup.mk (Quotient.out c) :=
              QuotientGroup.eq.mpr (by
                have heq : (Quotient.out c * h.val)⁻¹ * Quotient.out c = h.val⁻¹ := by group
                rw [heq]
                exact inv_mem h.property)
            rw [h1, QuotientGroup.out_eq']
          refine Prod.ext hmk ?_
          ext
          dsimp only
          rw [hmk]
          group
        right_inv := fun u ↦ by dsimp only; group }
    rw [← Fintype.sum_equiv e
      (fun p ↦ if w • (QuotientGroup.mk (e p) : W ⧸ cs.parabolic I) =
        QuotientGroup.mk (e p) then 1 else 0)
      (fun u ↦ if w • (QuotientGroup.mk u : W ⧸ cs.parabolic I) =
        QuotientGroup.mk u then 1 else 0) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    have hcos : ∀ (c : W ⧸ cs.parabolic I) (h : cs.parabolic I),
        (QuotientGroup.mk (e (c, h)) : W ⧸ cs.parabolic I) = c := fun c h ↦ by
      have h1 : (QuotientGroup.mk (Quotient.out c * h.val) : W ⧸ cs.parabolic I) =
          QuotientGroup.mk (Quotient.out c) :=
        QuotientGroup.eq.mpr (by
          have heq : (Quotient.out c * h.val)⁻¹ * Quotient.out c = h.val⁻¹ := by group
          rw [heq]
          exact inv_mem h.property)
      exact h1.trans (QuotientGroup.out_eq' c)
    simp_rw [hcos, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [← Finset.mul_sum]
    congr 1
    let _ := Fintype.ofFinite {c : W ⧸ cs.parabolic I // w • c = c}
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hstep1, hstep2, hstep3, mul_assoc]

private theorem bhs_minimalCosetSum_symmetry_aux
    {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [Finite W] (k : Type*) [Field k] (I J : Set B) :
    ∑ w ∈ cs.minimalCosetRepFinset J, cs.indTrivialCharacter k I w =
      ∑ w ∈ cs.minimalCosetRepFinset I, cs.indTrivialCharacter k J w := by
  let _ := Fintype.ofFinite W
  have hsym_sum : ∑ u : W, PaperLib.Coxeter.parabolicFixedSum cs
        (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J)) (cs.parabolic I) =
      ∑ u : W, PaperLib.Coxeter.parabolicFixedSum cs
        (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic I)) (cs.parabolic J) := by
    calc ∑ u : W, PaperLib.Coxeter.parabolicFixedSum cs
            (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J)) (cs.parabolic I)
        = ∑ u : W, PaperLib.Coxeter.parabolicFixedSum cs
            (cs.parabolic I) (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J)) := by
            refine Finset.sum_congr rfl fun u _ ↦ PaperLib.Coxeter.parabolicFixedSum_symm cs
              (PaperLib.Coxeter.isParabolic_map_conj cs
                (PaperLib.Coxeter.isParabolic_parabolic cs J) u)
              (PaperLib.Coxeter.isParabolic_parabolic cs I)
      _ = ∑ u : W, PaperLib.Coxeter.parabolicFixedSum cs
            (Subgroup.map (MulAut.conj u⁻¹).toMonoidHom (cs.parabolic I)) (cs.parabolic J) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            have h := (PaperLib.Coxeter.parabolicFixedSum_conj cs u⁻¹
              (cs.parabolic I)
              (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J))).symm
            have hmap : Subgroup.map (MulAut.conj u⁻¹).toMonoidHom
                (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J)) = cs.parabolic J := by
              rw [Subgroup.map_map]
              ext x
              simp only [Subgroup.mem_map, MonoidHom.coe_comp, Function.comp_apply,
                MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
              refine ⟨?_, fun hx ↦ ⟨x, hx, by group⟩⟩
              rintro ⟨y, hy, rfl⟩
              have heq : u⁻¹ * (u * y * u⁻¹) * u⁻¹⁻¹ = y := by group
              rwa [heq]
            rwa [hmap] at h
      _ = ∑ u : W, PaperLib.Coxeter.parabolicFixedSum cs
            (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic I)) (cs.parabolic J) :=
            Fintype.sum_equiv (Equiv.inv W) _ _ fun _ ↦ rfl
  rw [sum_parabolicFixedSum_conj cs I J, sum_parabolicFixedSum_conj cs J I,
    mul_comm (Nat.card (cs.parabolic I)) (Nat.card (cs.parabolic J))] at hsym_sum
  have hpos : 0 < Nat.card (cs.parabolic J) * Nat.card (cs.parabolic I) :=
    mul_pos Nat.card_pos Nat.card_pos
  have hnat := Nat.mul_left_cancel hpos hsym_sum
  simp_rw [cs.indTrivialCharacter_apply, ← Nat.cast_sum]
  exact congrArg (Nat.cast (R := k)) hnat

/-- **Blessenohl--Hohlweg--Schocker symmetry theorem** (Adv. Math. 193(2), 2005, Main Theorem):
for any finite Coxeter system `(W, B)`, any field `k` of characteristic zero, and all
`x, y ∈ cs.descentAlgebra ℚ`, Solomon's character homomorphism `Φ` satisfies `Φ(x)(y) = Φ(y)(x)`
under the group-algebra evaluation pairing `Group.evalGroupAlgebra`. -/
theorem bhs_solomonHom_symmetry
    {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [Finite W] (k : Type*) [Field k] [CharZero k]
    (x y : cs.descentAlgebra ℚ) :
    Group.evalGroupAlgebra k W (cs.solomonHom k x : W → k) (y : MonoidAlgebra ℚ W) =
      Group.evalGroupAlgebra k W (cs.solomonHom k y : W → k) (x : MonoidAlgebra ℚ W) := by
  have hbasis : ∀ I J : Set B,
      Group.evalGroupAlgebra k W
          (cs.solomonHom k (cs.basisMinimalCosetSum ℚ I) : W → k)
          ((cs.basisMinimalCosetSum ℚ J : cs.descentAlgebra ℚ) : MonoidAlgebra ℚ W) =
        Group.evalGroupAlgebra k W
          (cs.solomonHom k (cs.basisMinimalCosetSum ℚ J) : W → k)
          ((cs.basisMinimalCosetSum ℚ I : cs.descentAlgebra ℚ) : MonoidAlgebra ℚ W) := by
    intro I J
    have hmem : ∀ K : Set B,
        cs.basisMinimalCosetSum ℚ K =
          ⟨cs.minimalCosetSum ℚ K, cs.minimalCosetSum_mem_descentAlgebra ℚ K⟩ := fun K ↦
      Subtype.ext (cs.coe_basisMinimalCosetSum_apply ℚ K)
    rw [hmem I, hmem J, cs.solomonHom_minimalCosetSum, cs.solomonHom_minimalCosetSum,
      cs.evalGroupAlgebra_minimalCosetSum, cs.evalGroupAlgebra_minimalCosetSum]
    exact bhs_minimalCosetSum_symmetry_aux cs k I J
  have hx : x ∈ Submodule.span ℚ (Set.range (cs.basisMinimalCosetSum ℚ)) := by
    rw [(cs.basisMinimalCosetSum ℚ).span_eq]
    trivial
  have hy : y ∈ Submodule.span ℚ (Set.range (cs.basisMinimalCosetSum ℚ)) := by
    rw [(cs.basisMinimalCosetSum ℚ).span_eq]
    trivial
  induction hx using Submodule.span_induction with
  | mem x' hx' =>
    obtain ⟨I, rfl⟩ := hx'
    induction hy using Submodule.span_induction with
    | mem y' hy' =>
      obtain ⟨J, rfl⟩ := hy'
      exact hbasis I J
    | zero =>
      simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      simp only [AddMemClass.coe_add, map_add, LinearMap.add_apply, ih₁, ih₂]
    | smul r y' _ ih =>
      simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, ih]
  | zero =>
    simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    simp only [AddMemClass.coe_add, map_add, LinearMap.add_apply, ih₁, ih₂]
  | smul r x' _ ih =>
    simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, ih]

/-- Symmetry of Solomon's homomorphism on minimal coset sums:
`∑_{w ∈ X_J} Ind_{W_I}^W 1(w) = ∑_{w ∈ X_I} Ind_{W_J}^W 1(w)`. -/
theorem bhs_minimalCosetSum_symmetry
    {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [Finite W] (k : Type*) [Field k] [CharZero k] (I J : Set B) :
    ∑ w ∈ cs.minimalCosetRepFinset J, cs.indTrivialCharacter k I w =
      ∑ w ∈ cs.minimalCosetRepFinset I, cs.indTrivialCharacter k J w := by
  have h := cs.bhs_solomonHom_symmetry k
    ⟨cs.minimalCosetSum ℚ I, cs.minimalCosetSum_mem_descentAlgebra ℚ I⟩
    ⟨cs.minimalCosetSum ℚ J, cs.minimalCosetSum_mem_descentAlgebra ℚ J⟩
  simpa only [cs.solomonHom_minimalCosetSum, cs.evalGroupAlgebra_minimalCosetSum] using h

/-- Evaluating the sign character `ε` on any `x ∈ cs.descentAlgebra ℚ` coincides with evaluating
the character `Φ(x)` at the longest element `w_0`. -/
theorem bhs_eval_signCharacter
    {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [Finite W] (k : Type*) [Field k] [CharZero k] (x : cs.descentAlgebra ℚ) :
    Group.evalGroupAlgebra k W (cs.signCharacter k) (x : MonoidAlgebra ℚ W) =
      (cs.solomonHom k x : W → k) cs.longestElement := by
  have hsym := cs.bhs_solomonHom_symmetry k
    ⟨MonoidAlgebra.single cs.longestElement 1, cs.longestElement_mem_descentAlgebra ℚ⟩ x
  rw [cs.solomonHom_longestElement k] at hsym
  simpa only [Group.evalGroupAlgebra_single_one] using hsym

/-- Evaluating the sign character on a minimal coset sum `x_J` expresses the signed length sum
over `X_J` as the permutation character value at the longest element:
`∑_{w ∈ X_J} (-1)^{ℓ(w)} = Ind_{W_J}^W 1(w_0)`. -/
theorem bhs_eval_signCharacter_minimalCosetSum
    {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [Finite W] (k : Type*) [Field k] [CharZero k] (J : Set B) :
    ∑ w ∈ cs.minimalCosetRepFinset J, cs.signCharacter k w =
      cs.indTrivialCharacter k J cs.longestElement := by
  have h := cs.bhs_eval_signCharacter k
    ⟨cs.minimalCosetSum ℚ J, cs.minimalCosetSum_mem_descentAlgebra ℚ J⟩
  simpa only [cs.evalGroupAlgebra_minimalCosetSum, cs.solomonHom_minimalCosetSum] using h

end SymmetryPillar

/-! ### Unconditional base cases under standard Lean axioms -/

section BaseCases

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma card_minimalCosetRepFinset_eq_card_quotient [Finite W] (J : Set B) :
    (cs.minimalCosetRepFinset J).card = Nat.card (W ⧸ cs.parabolic J) := by
  have h1 : (cs.minimalCosetRepFinset J).card * Nat.card (cs.parabolic J) = Nat.card W :=
    cs.card_minimalCosetRepFinset_mul_card_parabolic J
  have h2 : Nat.card (W ⧸ cs.parabolic J) * Nat.card (cs.parabolic J) = Nat.card W := by
    rw [mul_comm, ← (cs.parabolic J).index_eq_card]
    exact (cs.parabolic J).card_mul_index
  have hpos : 0 < Nat.card (cs.parabolic J) := Nat.card_pos
  exact Nat.mul_right_cancel hpos (h1.trans h2.symm)

private lemma indTrivialCharacter_one [Finite W] (k : Type*) [Field k] (J : Set B) :
    cs.indTrivialCharacter k J 1 = (Nat.card (W ⧸ cs.parabolic J) : k) := by
  rw [cs.indTrivialCharacter_apply]
  congr 1
  refine Nat.card_congr ?_
  exact
    { toFun := fun q ↦ q.val
      invFun := fun q ↦ ⟨q, one_smul W q⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma bhs_symmetry_univ_basis [Finite W] (k : Type*) [Field k] [CharZero k] (J : Set B) :
    Group.evalGroupAlgebra k W
        (cs.solomonHom k (1 : cs.descentAlgebra ℚ) : W → k)
        ((cs.basisMinimalCosetSum ℚ J : cs.descentAlgebra ℚ) : MonoidAlgebra ℚ W) =
      Group.evalGroupAlgebra k W
        (cs.solomonHom k (cs.basisMinimalCosetSum ℚ J) : W → k)
        ((1 : cs.descentAlgebra ℚ) : MonoidAlgebra ℚ W) := by
  rw [cs.coe_basisMinimalCosetSum_apply, map_one, OneMemClass.coe_one,
    OneMemClass.coe_one]
  have h1 : (1 : MonoidAlgebra ℚ W) = MonoidAlgebra.single 1 1 := rfl
  rw [h1, Group.evalGroupAlgebra_single_one, cs.evalGroupAlgebra_minimalCosetSum]
  have hsol :
      ((cs.solomonHom k (cs.basisMinimalCosetSum ℚ J) : Group.rationalCharacterAlgebra k W) :
          W → k) =
        cs.indTrivialCharacter k J := by
    have hmem :
        cs.basisMinimalCosetSum ℚ J =
          ⟨cs.minimalCosetSum ℚ J, cs.minimalCosetSum_mem_descentAlgebra ℚ J⟩ := by
      ext1
      exact cs.coe_basisMinimalCosetSum_apply ℚ J
    rw [hmem, cs.solomonHom_minimalCosetSum]
  rw [hsol, indTrivialCharacter_one]
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_minimalCosetRepFinset_eq_card_quotient]

/-- Unconditional special case of Blessenohl--Hohlweg--Schocker symmetry at `x = 1` (i.e.
`x_B = 1`) for all `y ∈ cs.descentAlgebra ℚ`, proved under standard Lean axioms. -/
theorem bhs_symmetry_univ_left [Finite W] (k : Type*) [Field k] [CharZero k]
    (y : cs.descentAlgebra ℚ) :
    Group.evalGroupAlgebra k W (cs.solomonHom k 1 : W → k) (y : MonoidAlgebra ℚ W) =
      Group.evalGroupAlgebra k W (cs.solomonHom k y : W → k) (1 : MonoidAlgebra ℚ W) := by
  have hy : y ∈ Submodule.span ℚ (Set.range (cs.basisMinimalCosetSum ℚ)) := by
    rw [(cs.basisMinimalCosetSum ℚ).span_eq]
    trivial
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨J, rfl⟩ := hx
    exact bhs_symmetry_univ_basis cs k J
  | zero =>
    simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    simp only [AddMemClass.coe_add, map_add, LinearMap.add_apply, ih₁, ih₂]
  | smul r y' _ ih =>
    simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, ih]

/-- Unconditional special case of Blessenohl--Hohlweg--Schocker symmetry at `y = 1` for all
`x ∈ cs.descentAlgebra ℚ`, proved under standard Lean axioms. -/
theorem bhs_symmetry_univ_right [Finite W] (k : Type*) [Field k] [CharZero k]
    (x : cs.descentAlgebra ℚ) :
    Group.evalGroupAlgebra k W (cs.solomonHom k x : W → k) (1 : MonoidAlgebra ℚ W) =
      Group.evalGroupAlgebra k W (cs.solomonHom k 1 : W → k) (x : MonoidAlgebra ℚ W) :=
  (cs.bhs_symmetry_univ_left k x).symm

private lemma indTrivialCharacter_empty_one [Finite W] (k : Type*) [Field k] :
    cs.indTrivialCharacter k ∅ 1 = (Nat.card W : k) := by
  rw [cs.indTrivialCharacter_apply]
  congr 1
  refine Nat.card_congr ?_
  exact
    { toFun := fun q ↦ Quotient.liftOn q.val id fun a b hab ↦ by
        have hmem : a⁻¹ * b ∈ cs.parabolic ∅ := by
          simpa only [QuotientGroup.leftRel_apply] using hab
        rw [cs.parabolic_empty, Subgroup.mem_bot] at hmem
        exact eq_of_inv_mul_eq_one hmem
      invFun := fun g ↦ ⟨QuotientGroup.mk g, one_smul W _⟩
      left_inv := fun ⟨q, hq⟩ ↦ Subtype.ext <| by
        refine Quotient.inductionOn q (fun a _ ↦ rfl) hq
      right_inv := fun _ ↦ rfl }

private lemma indTrivialCharacter_empty_ne_one [Finite W] (k : Type*) [Field k] {w : W}
    (hw : w ≠ 1) :
    cs.indTrivialCharacter k ∅ w = 0 := by
  rw [cs.indTrivialCharacter_apply]
  have hnone : IsEmpty {q : W ⧸ cs.parabolic ∅ // w • q = q} := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_⟩
    refine Quotient.inductionOn q (fun a hqa ↦ ?_) hq
    have hmem : (w * a)⁻¹ * a ∈ cs.parabolic ∅ := QuotientGroup.eq.mp hqa
    rw [cs.parabolic_empty, Subgroup.mem_bot] at hmem
    have hconj : a⁻¹ * w⁻¹ * a = 1 := by simpa only [mul_inv_rev, mul_assoc] using hmem
    have hw1 : w⁻¹ = 1 := by
      calc w⁻¹ = a * (a⁻¹ * w⁻¹ * a) * a⁻¹ := by group
        _ = a * 1 * a⁻¹ := by rw [hconj]
        _ = 1 := by group
    exact hw (inv_eq_one.mp hw1)
  rw [Nat.card_eq_zero.mpr (Or.inl hnone), Nat.cast_zero]

private lemma sum_indTrivialCharacter_univ [Finite W] (k : Type*) [Field k] (J : Set B) :
    ∑ g ∈ cs.minimalCosetRepFinset ∅, cs.indTrivialCharacter k J g = (Nat.card W : k) := by
  classical
  let _ := Fintype.ofFinite W
  let _ : Fintype (W ⧸ cs.parabolic J) := Fintype.ofFinite _
  let _ : Fintype (cs.parabolic J) := Fintype.ofFinite _
  have huniv : cs.minimalCosetRepFinset ∅ = Finset.univ := by
    ext w
    simp [cs.mem_minimalCosetRepFinset_empty]
  rw [huniv]
  simp_rw [cs.indTrivialCharacter_apply]
  have hcard : ∀ g : W,
      (Nat.card {q : W ⧸ cs.parabolic J // g • q = q} : k) =
        ∑ q : W ⧸ cs.parabolic J, if g • q = q then (1 : k) else 0 := by
    intro g
    let _ : Fintype {q : W ⧸ cs.parabolic J // g • q = q} := Fintype.ofFinite _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  have hinner : ∀ q : W ⧸ cs.parabolic J,
      (∑ g : W, if g • q = q then (1 : k) else 0) = (Nat.card (cs.parabolic J) : k) := by
    intro q
    let x := Quotient.out q
    have hq_mk : (QuotientGroup.mk x : W ⧸ cs.parabolic J) = q := Quotient.out_eq q
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hbij :
        (Finset.univ.filter fun g : W ↦ g • q = q).card = Fintype.card (cs.parabolic J) := by
      refine Finset.card_bij
        (fun g hg ↦ ⟨x⁻¹ * g * x, by
          have hg0 : g • q = q := (Finset.mem_filter.mp hg).2
          rw [← hq_mk] at hg0
          have hmem : (g * x)⁻¹ * x ∈ cs.parabolic J := QuotientGroup.eq.mp hg0
          have heq : x⁻¹ * g * x = ((g * x)⁻¹ * x)⁻¹ := by group
          rw [heq]
          exact (cs.parabolic J).inv_mem hmem⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro g₁ _ g₂ _ heq
        exact mul_left_cancel (mul_right_cancel (congrArg Subtype.val heq))
      · intro h _
        refine ⟨x * h.val * x⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [← hq_mk]
          change QuotientGroup.mk (x * h.val * x⁻¹ * x) = QuotientGroup.mk x
          refine QuotientGroup.eq.mpr ?_
          have heq : (x * h.val * x⁻¹ * x)⁻¹ * x = h.val⁻¹ := by group
          rw [heq]
          exact (cs.parabolic J).inv_mem h.property
        · ext1; group
    rw [hbij, Nat.card_eq_fintype_card]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← Nat.cast_mul]
  congr 1
  rw [mul_comm, ← (cs.parabolic J).index_eq_card]
  exact (cs.parabolic J).card_mul_index

private lemma bhs_symmetry_empty_basis [Finite W] (k : Type*) [Field k] [CharZero k] (J : Set B) :
    Group.evalGroupAlgebra k W
        (cs.solomonHom k
          ⟨cs.minimalCosetSum ℚ ∅, cs.minimalCosetSum_mem_descentAlgebra ℚ ∅⟩ : W → k)
        ((cs.basisMinimalCosetSum ℚ J : cs.descentAlgebra ℚ) : MonoidAlgebra ℚ W) =
      Group.evalGroupAlgebra k W
        (cs.solomonHom k (cs.basisMinimalCosetSum ℚ J) : W → k)
        (cs.minimalCosetSum ℚ ∅) := by
  classical
  rw [cs.coe_basisMinimalCosetSum_apply, cs.solomonHom_minimalCosetSum,
    cs.evalGroupAlgebra_minimalCosetSum, cs.evalGroupAlgebra_minimalCosetSum]
  have hsol :
      ((cs.solomonHom k (cs.basisMinimalCosetSum ℚ J) : Group.rationalCharacterAlgebra k W) :
          W → k) =
        cs.indTrivialCharacter k J := by
    have hmem :
        cs.basisMinimalCosetSum ℚ J =
          ⟨cs.minimalCosetSum ℚ J, cs.minimalCosetSum_mem_descentAlgebra ℚ J⟩ := by
      ext1
      exact cs.coe_basisMinimalCosetSum_apply ℚ J
    rw [hmem, cs.solomonHom_minimalCosetSum]
  rw [hsol, sum_indTrivialCharacter_univ]
  rw [Finset.sum_eq_single (1 : W)]
  · exact indTrivialCharacter_empty_one cs k
  · intro w _ hw
    exact indTrivialCharacter_empty_ne_one cs k hw
  · intro h1
    exact absurd (cs.one_mem_minimalCosetRepFinset J) h1

/-- Unconditional special case of Blessenohl--Hohlweg--Schocker symmetry at `x = x_∅` for all
`y ∈ cs.descentAlgebra ℚ`, proved under standard Lean axioms. -/
theorem bhs_symmetry_empty_left [Finite W] (k : Type*) [Field k] [CharZero k]
    (y : cs.descentAlgebra ℚ) :
    Group.evalGroupAlgebra k W
        (cs.solomonHom k
          ⟨cs.minimalCosetSum ℚ ∅, cs.minimalCosetSum_mem_descentAlgebra ℚ ∅⟩ : W → k)
        (y : MonoidAlgebra ℚ W) =
      Group.evalGroupAlgebra k W (cs.solomonHom k y : W → k) (cs.minimalCosetSum ℚ ∅) := by
  have hy : y ∈ Submodule.span ℚ (Set.range (cs.basisMinimalCosetSum ℚ)) := by
    rw [(cs.basisMinimalCosetSum ℚ).span_eq]
    trivial
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨J, rfl⟩ := hx
    exact bhs_symmetry_empty_basis cs k J
  | zero =>
    simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    simp only [AddMemClass.coe_add, map_add, LinearMap.add_apply, ih₁, ih₂]
  | smul r y' _ ih =>
    simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, ih]

/-- Unconditional special case of Blessenohl--Hohlweg--Schocker symmetry at `y = x_∅` for all
`x ∈ cs.descentAlgebra ℚ`, proved under standard Lean axioms. -/
theorem bhs_symmetry_empty_right [Finite W] (k : Type*) [Field k] [CharZero k]
    (x : cs.descentAlgebra ℚ) :
    Group.evalGroupAlgebra k W (cs.solomonHom k x : W → k) (cs.minimalCosetSum ℚ ∅) =
      Group.evalGroupAlgebra k W
        (cs.solomonHom k
          ⟨cs.minimalCosetSum ℚ ∅, cs.minimalCosetSum_mem_descentAlgebra ℚ ∅⟩ : W → k)
        (x : MonoidAlgebra ℚ W) :=
  (cs.bhs_symmetry_empty_left k x).symm

/-- Unconditional verification of `bhs_eval_signCharacter_minimalCosetSum` at `J = Set.univ`
under standard Lean axioms. -/
theorem bhs_eval_signCharacter_univ [Finite W] (k : Type*) [Field k] :
    ∑ w ∈ cs.minimalCosetRepFinset Set.univ, cs.signCharacter k w =
      cs.indTrivialCharacter k Set.univ cs.longestElement := by
  rw [cs.minimalCosetRepFinset_univ, Finset.sum_singleton, cs.signCharacter_one,
    cs.indTrivialCharacter_univ, Pi.one_apply]

/-- Unconditional verification of `bhs_eval_signCharacter_minimalCosetSum` at `J = ∅` when
`B` is nonempty, proved under standard Lean axioms (both sides equal `0`). -/
theorem bhs_eval_signCharacter_empty [Finite W] [Nonempty B] (k : Type*) [Field k] :
    ∑ w ∈ cs.minimalCosetRepFinset ∅, cs.signCharacter k w =
      cs.indTrivialCharacter k ∅ cs.longestElement := by
  classical
  let _ := Fintype.ofFinite W
  have huniv : cs.minimalCosetRepFinset ∅ = Finset.univ := by
    ext w
    simp [cs.mem_minimalCosetRepFinset_empty]
  have hsum_zero : ∑ w ∈ cs.minimalCosetRepFinset ∅, cs.signCharacter k w = 0 := by
    rw [huniv]
    have hp : (TauCeti.poincarePolynomial cs).eval (-1 : ℤ) = 0 :=
      TauCeti.eval_neg_one_poincarePolynomial cs
    rw [TauCeti.eval_poincarePolynomial] at hp
    have hcast := congrArg (algebraMap ℤ k) hp
    simpa only [map_sum, map_pow, map_neg, map_one, map_zero, cs.signCharacter_apply] using hcast
  have hne : cs.longestElement ≠ 1 := by
    intro h1
    obtain ⟨i⟩ := ‹Nonempty B›
    have hmem : i ∈ cs.rightAscentSet cs.longestElement := by
      rw [h1, cs.rightAscentSet_one]
      trivial
    rw [cs.rightAscentSet_longestElement] at hmem
    exact hmem
  rw [hsum_zero, indTrivialCharacter_empty_ne_one cs k hne]

private lemma permThree_eq_cases (w : Equiv.Perm (Fin 3)) :
    w = 1 ∨ w = Equiv.swap 0 1 ∨ w = Equiv.swap 1 2 ∨
      w = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ w = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      w = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
  have h012 : ∀ a b : Equiv.Perm (Fin 3), a = b ↔ a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 := by
    intro a b
    rw [Equiv.Perm.ext_iff]
    exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  obtain ⟨x0, h0⟩ : ∃ x, w 0 = x := ⟨_, rfl⟩
  obtain ⟨x1, h1⟩ : ∃ x, w 1 = x := ⟨_, rfl⟩
  obtain ⟨x2, h2⟩ : ∃ x, w 2 = x := ⟨_, rfl⟩
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;>
    (try exact absurd (w.injective (h0.trans h1.symm)) (by decide)) <;>
    (try exact absurd (w.injective (h0.trans h2.symm)) (by decide)) <;>
    (try exact absurd (w.injective (h1.trans h2.symm)) (by decide)) <;>
    first
    | (left; rw [h012, h0, h1, h2]; decide)
    | (right; left; rw [h012, h0, h1, h2]; decide)
    | (right; right; left; rw [h012, h0, h1, h2]; decide)
    | (right; right; right; left; rw [h012, h0, h1, h2]; decide)
    | (right; right; right; right; left; rw [h012, h0, h1, h2]; decide)
    | (right; right; right; right; right; rw [h012, h0, h1, h2]; decide)

private lemma permThree_simple_zero :
    (TauCeti.permCoxeterSystem 3).simple 0 = Equiv.swap (0 : Fin 3) 1 := by
  rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
  rfl

private lemma permThree_simple_one :
    (TauCeti.permCoxeterSystem 3).simple 1 = Equiv.swap (1 : Fin 3) 2 := by
  rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
  rfl

private lemma permThree_minimalCosetRepFinset_zero :
    let cs := TauCeti.permCoxeterSystem 3
    cs.minimalCosetRepFinset {0} = {1, cs.simple 1, cs.simple 0 * cs.simple 1} := by
  let cs := TauCeti.permCoxeterSystem 3
  have hs0 : TauCeti.BraidGroup.strand (n := 3) 0 = 0 :=
    Fin.ext (TauCeti.BraidGroup.val_strand 0)
  have hss0 : TauCeti.BraidGroup.strandSucc (n := 3) 0 = 1 :=
    Fin.ext (TauCeti.BraidGroup.val_strandSucc 0)
  ext w
  simp only [cs.mem_minimalCosetRepFinset, cs.isMinimalCosetRep_iff, Set.mem_singleton_iff,
    forall_eq, Finset.mem_insert, Finset.mem_singleton, cs,
    TauCeti.isRightDescent_permCoxeterSystem_iff, permThree_simple_zero, permThree_simple_one,
    hs0, hss0]
  rcases permThree_eq_cases w with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma permThree_minimalCosetRepFinset_one :
    let cs := TauCeti.permCoxeterSystem 3
    cs.minimalCosetRepFinset {1} = {1, cs.simple 0, cs.simple 1 * cs.simple 0} := by
  let cs := TauCeti.permCoxeterSystem 3
  have hs1 : TauCeti.BraidGroup.strand (n := 3) 1 = 1 :=
    Fin.ext (TauCeti.BraidGroup.val_strand 1)
  have hss1 : TauCeti.BraidGroup.strandSucc (n := 3) 1 = 2 :=
    Fin.ext (TauCeti.BraidGroup.val_strandSucc 1)
  ext w
  simp only [cs.mem_minimalCosetRepFinset, cs.isMinimalCosetRep_iff, Set.mem_singleton_iff,
    forall_eq, Finset.mem_insert, Finset.mem_singleton, cs,
    TauCeti.isRightDescent_permCoxeterSystem_iff, permThree_simple_zero, permThree_simple_one,
    hs1, hss1]
  rcases permThree_eq_cases w with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma permThree_longestElement :
    (TauCeti.permCoxeterSystem 3).longestElement =
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
  let cs := TauCeti.permCoxeterSystem 3
  have hmem : cs.longestElement ∈ cs.rightAscentClass ∅ := by
    rw [cs.rightAscentClass_empty]
    rfl
  rw [cs.mem_rightAscentClass, cs.rightAscentSet_eq_compl_rightDescentSet] at hmem
  have hd : ∀ i : Fin 2, cs.IsRightDescent cs.longestElement i := by
    intro i
    have hi : i ∉ cs.rightAscentSet cs.longestElement := by
      rw [cs.rightAscentSet_longestElement]
      exact Set.notMem_empty i
    exact not_not.mp (mt cs.mem_rightAscentSet.mpr hi)
  have h0 := hd 0
  have h1 := hd 1
  have hs0 : TauCeti.BraidGroup.strand (n := 3) 0 = 0 :=
    Fin.ext (TauCeti.BraidGroup.val_strand 0)
  have hss0 : TauCeti.BraidGroup.strandSucc (n := 3) 0 = 1 :=
    Fin.ext (TauCeti.BraidGroup.val_strandSucc 0)
  have hs1 : TauCeti.BraidGroup.strand (n := 3) 1 = 1 :=
    Fin.ext (TauCeti.BraidGroup.val_strand 1)
  have hss1 : TauCeti.BraidGroup.strandSucc (n := 3) 1 = 2 :=
    Fin.ext (TauCeti.BraidGroup.val_strandSucc 1)
  rw [TauCeti.isRightDescent_permCoxeterSystem_iff, hs0, hss0] at h0
  rw [TauCeti.isRightDescent_permCoxeterSystem_iff, hs1, hss1] at h1
  rcases permThree_eq_cases cs.longestElement with h | h | h | h | h | h
  · rw [h] at h0; exact absurd h0 (by decide)
  · rw [h] at h1; exact absurd h1 (by decide)
  · rw [h] at h0; exact absurd h0 (by decide)
  · rw [h] at h0; exact absurd h0 (by decide)
  · rw [h] at h1; exact absurd h1 (by decide)
  · exact h

private lemma permThree_mem_parabolic_singleton_zero (h : Equiv.Perm (Fin 3)) :
    h ∈ (TauCeti.permCoxeterSystem 3).parabolic ({0} : Set (Fin 2)) ↔
      h = 1 ∨ h = Equiv.swap 0 1 := by
  let cs := TauCeti.permCoxeterSystem 3
  constructor
  · intro hh
    have hle : cs.parabolic ({0} : Set (Fin 2)) ≤ Subgroup.closure {cs.simple 0} := by
      rw [cs.parabolic_le_iff]
      intro i hi
      rw [Set.mem_singleton_iff.mp hi]
      exact Subgroup.subset_closure rfl
    have hcl : h ∈ Subgroup.closure {cs.simple 0} := hle hh
    rw [Subgroup.mem_closure_singleton] at hcl
    obtain ⟨n, rfl⟩ := hcl
    dsimp only [cs]
    rw [permThree_simple_zero]
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      rw [hk, ← two_mul, zpow_mul]
      have hsq : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
      rw [hsq, one_zpow]
    · right
      rw [hk, zpow_add, zpow_mul]
      have hsq : (Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
      rw [hsq, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [← permThree_simple_zero]
      exact cs.simple_mem_parabolic (Set.mem_singleton 0)

private lemma permThree_mem_parabolic_singleton_one (h : Equiv.Perm (Fin 3)) :
    h ∈ (TauCeti.permCoxeterSystem 3).parabolic ({1} : Set (Fin 2)) ↔
      h = 1 ∨ h = Equiv.swap 1 2 := by
  let cs := TauCeti.permCoxeterSystem 3
  constructor
  · intro hh
    have hle : cs.parabolic ({1} : Set (Fin 2)) ≤ Subgroup.closure {cs.simple 1} := by
      rw [cs.parabolic_le_iff]
      intro i hi
      rw [Set.mem_singleton_iff.mp hi]
      exact Subgroup.subset_closure rfl
    have hcl : h ∈ Subgroup.closure {cs.simple 1} := hle hh
    rw [Subgroup.mem_closure_singleton] at hcl
    obtain ⟨n, rfl⟩ := hcl
    dsimp only [cs]
    rw [permThree_simple_one]
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      rw [hk, ← two_mul, zpow_mul]
      have hsq : (Equiv.swap (1 : Fin 3) 2) ^ (2 : ℤ) = 1 := by decide
      rw [hsq, one_zpow]
    · right
      rw [hk, zpow_add, zpow_mul]
      have hsq : (Equiv.swap (1 : Fin 3) 2) ^ (2 : ℤ) = 1 := by decide
      rw [hsq, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [← permThree_simple_one]
      exact cs.simple_mem_parabolic (Set.mem_singleton 1)

/-- Unconditional verification of `bhs_eval_signCharacter_minimalCosetSum` on all four parabolic
subsets `J ⊆ {0, 1}` of `Equiv.Perm (Fin 3)` under standard Lean axioms. -/
theorem permThree_bhs_eval_signCharacter_witness (J : Set (Fin 2)) :
    let cs := TauCeti.permCoxeterSystem 3
    ∑ w ∈ cs.minimalCosetRepFinset J, cs.signCharacter ℚ w =
      cs.indTrivialCharacter ℚ J cs.longestElement := by
  classical
  dsimp only
  let cs := TauCeti.permCoxeterSystem 3
  by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
  · have hJ : J = Set.univ := by
      ext i
      fin_cases i <;> simp [h0, h1]
    subst hJ
    exact cs.bhs_eval_signCharacter_univ ℚ
  · have hJ : J = {0} := by
      ext i
      fin_cases i <;> simp [h0, h1]
    subst hJ
    have hlhs : ∑ w ∈ cs.minimalCosetRepFinset {0}, cs.signCharacter ℚ w = 1 := by
      dsimp only [cs]
      rw [permThree_minimalCosetRepFinset_zero]
      rw [Finset.sum_insert (by
        rw [permThree_simple_zero, permThree_simple_one]; decide)]
      rw [Finset.sum_pair (by
        rw [permThree_simple_zero, permThree_simple_one]; decide)]
      simp only [CoxeterSystem.signCharacter_one, CoxeterSystem.signCharacter_mul,
        CoxeterSystem.signCharacter_simple]
      ring
    have hrhs : cs.indTrivialCharacter ℚ {0} cs.longestElement = 1 := by
      rw [cs.indTrivialCharacter_apply, permThree_longestElement]
      set g := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * Equiv.swap 0 1
      have hfix : ∀ a : Equiv.Perm (Fin 3),
          g • (QuotientGroup.mk a : Equiv.Perm (Fin 3) ⧸ cs.parabolic {0}) =
            QuotientGroup.mk a ↔ a = Equiv.swap 1 2 ∨
              a = Equiv.swap 1 2 * Equiv.swap 0 1 := by
        intro a
        change (QuotientGroup.mk (g * a) : Equiv.Perm (Fin 3) ⧸ cs.parabolic {0}) =
          QuotientGroup.mk a ↔ _
        rw [QuotientGroup.eq, permThree_mem_parabolic_singleton_zero]
        rcases permThree_eq_cases a with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by decide⟩
        · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by decide⟩
        · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      have huniq : Unique {q : Equiv.Perm (Fin 3) ⧸ cs.parabolic {0} // g • q = q} := by
        refine ⟨⟨⟨QuotientGroup.mk (Equiv.swap 1 2), (hfix _).mpr (Or.inl rfl)⟩⟩, ?_⟩
        rintro ⟨q, hq⟩
        refine Subtype.ext ?_
        refine Quotient.inductionOn q (fun a ha ↦ ?_) hq
        change QuotientGroup.mk a = QuotientGroup.mk (Equiv.swap 1 2)
        rw [QuotientGroup.eq, permThree_mem_parabolic_singleton_zero]
        rcases (hfix a).mp ha with rfl | rfl <;> decide
      rw [Nat.card_unique, Nat.cast_one]
    exact hlhs.trans hrhs.symm
  · have hJ : J = {1} := by
      ext i
      fin_cases i <;> simp [h0, h1]
    subst hJ
    have hlhs : ∑ w ∈ cs.minimalCosetRepFinset {1}, cs.signCharacter ℚ w = 1 := by
      dsimp only [cs]
      rw [permThree_minimalCosetRepFinset_one]
      rw [Finset.sum_insert (by
        rw [permThree_simple_zero, permThree_simple_one]; decide)]
      rw [Finset.sum_pair (by
        rw [permThree_simple_zero, permThree_simple_one]; decide)]
      simp only [CoxeterSystem.signCharacter_one, CoxeterSystem.signCharacter_mul,
        CoxeterSystem.signCharacter_simple]
      ring
    have hrhs : cs.indTrivialCharacter ℚ {1} cs.longestElement = 1 := by
      rw [cs.indTrivialCharacter_apply, permThree_longestElement]
      set g := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * Equiv.swap 0 1
      have hfix : ∀ a : Equiv.Perm (Fin 3),
          g • (QuotientGroup.mk a : Equiv.Perm (Fin 3) ⧸ cs.parabolic {1}) =
            QuotientGroup.mk a ↔ a = Equiv.swap 0 1 ∨
              a = Equiv.swap 0 1 * Equiv.swap 1 2 := by
        intro a
        change (QuotientGroup.mk (g * a) : Equiv.Perm (Fin 3) ⧸ cs.parabolic {1}) =
          QuotientGroup.mk a ↔ _
        rw [QuotientGroup.eq, permThree_mem_parabolic_singleton_one]
        rcases permThree_eq_cases a with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by decide⟩
        · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by decide⟩
        · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      have huniq : Unique {q : Equiv.Perm (Fin 3) ⧸ cs.parabolic {1} // g • q = q} := by
        refine ⟨⟨⟨QuotientGroup.mk (Equiv.swap 0 1), (hfix _).mpr (Or.inl rfl)⟩⟩, ?_⟩
        rintro ⟨q, hq⟩
        refine Subtype.ext ?_
        refine Quotient.inductionOn q (fun a ha ↦ ?_) hq
        change QuotientGroup.mk a = QuotientGroup.mk (Equiv.swap 0 1)
        rw [QuotientGroup.eq, permThree_mem_parabolic_singleton_one]
        rcases (hfix a).mp ha with rfl | rfl <;> decide
      rw [Nat.card_unique, Nat.cast_one]
    exact hlhs.trans hrhs.symm
  · have hJ : J = ∅ := by
      ext i
      fin_cases i <;> simp [h0, h1]
    subst hJ
    exact cs.bhs_eval_signCharacter_empty ℚ

end BaseCases

/-! ### Hypothesis-sharpness counterexamples under standard Lean axioms -/

section Sharpness

/-- **Sharpness counterexample (non-extendability beyond `Σ(W)`)**: on `Equiv.Perm (Fin 3)`
equipped with `TauCeti.permCoxeterSystem 3`, Solomon's algebra homomorphism `cs.solomonHom ℚ`
cannot be extended to any `ℚ`-algebra homomorphism on the full group algebra
`MonoidAlgebra ℚ (Equiv.Perm (Fin 3))`. -/
theorem permThree_no_solomonHom_extension :
    let cs := TauCeti.permCoxeterSystem 3
    ¬ ∃ Ψ : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₐ[ℚ]
        Group.rationalCharacterAlgebra ℚ (Equiv.Perm (Fin 3)),
      ∀ x : cs.descentAlgebra ℚ,
        Ψ (x : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) = cs.solomonHom ℚ x := by
  dsimp only
  let cs := TauCeti.permCoxeterSystem 3
  rintro ⟨Ψ, hΨ⟩
  let a : Equiv.Perm (Fin 3) → ℚ :=
    (Ψ (MonoidAlgebra.single (cs.simple 0) 1) : Equiv.Perm (Fin 3) → ℚ)
  let b : Equiv.Perm (Fin 3) → ℚ :=
    (Ψ (MonoidAlgebra.single (cs.simple 1) 1) : Equiv.Perm (Fin 3) → ℚ)
  have ha2 : a * a = 1 := by
    have hmul : MonoidAlgebra.single (cs.simple 0) (1 : ℚ) *
        MonoidAlgebra.single (cs.simple 0) 1 = 1 := by
      rw [MonoidAlgebra.single_mul_single, cs.simple_mul_simple_self, mul_one]
      rfl
    have h := congrArg (fun z ↦ ((Ψ z : Group.rationalCharacterAlgebra ℚ _) :
      Equiv.Perm (Fin 3) → ℚ)) hmul
    simpa only [map_mul, Subalgebra.coe_mul, map_one, OneMemClass.coe_one] using h
  have hb2 : b * b = 1 := by
    have hmul : MonoidAlgebra.single (cs.simple 1) (1 : ℚ) *
        MonoidAlgebra.single (cs.simple 1) 1 = 1 := by
      rw [MonoidAlgebra.single_mul_single, cs.simple_mul_simple_self, mul_one]
      rfl
    have h := congrArg (fun z ↦ ((Ψ z : Group.rationalCharacterAlgebra ℚ _) :
      Equiv.Perm (Fin 3) → ℚ)) hmul
    simpa only [map_mul, Subalgebra.coe_mul, map_one, OneMemClass.coe_one] using h
  have hbraid : cs.simple 0 * cs.simple 1 * cs.simple 0 =
      cs.simple 1 * cs.simple 0 * cs.simple 1 := by
    dsimp only [cs]
    rw [permThree_simple_zero, permThree_simple_one]
    decide
  have hab : a = b := by
    have hmul :
        MonoidAlgebra.single (cs.simple 0) (1 : ℚ) * MonoidAlgebra.single (cs.simple 1) 1 *
            MonoidAlgebra.single (cs.simple 0) 1 =
          MonoidAlgebra.single (cs.simple 1) 1 * MonoidAlgebra.single (cs.simple 0) 1 *
            MonoidAlgebra.single (cs.simple 1) 1 := by
      simp only [MonoidAlgebra.single_mul_single, mul_one, hbraid]
    have h := congrArg (fun z ↦ ((Ψ z : Group.rationalCharacterAlgebra ℚ _) :
      Equiv.Perm (Fin 3) → ℚ)) hmul
    simp only [map_mul, Subalgebra.coe_mul] at h
    change a * b * a = b * a * b at h
    have h1 : a * b * a = b := by
      calc a * b * a = (a * a) * b := by ring
        _ = 1 * b := by rw [ha2]
        _ = b := one_mul b
    have h2 : b * a * b = a := by
      calc b * a * b = (b * b) * a := by ring
        _ = 1 * a := by rw [hb2]
        _ = a := one_mul a
    rw [h1, h2] at h
    exact h.symm
  have hx0 : cs.minimalCosetSum ℚ {0} =
      1 + MonoidAlgebra.single (cs.simple 1) 1 +
        MonoidAlgebra.single (cs.simple 0) 1 * MonoidAlgebra.single (cs.simple 1) 1 := by
    dsimp only [cs]
    rw [CoxeterSystem.minimalCosetSum_def, permThree_minimalCosetRepFinset_zero]
    rw [Finset.sum_insert (by
      rw [permThree_simple_zero, permThree_simple_one]; decide)]
    rw [Finset.sum_pair (by
      rw [permThree_simple_zero, permThree_simple_one]; decide)]
    rw [MonoidAlgebra.single_mul_single, mul_one, add_assoc]
    rfl
  have hval :
      (Ψ (cs.minimalCosetSum ℚ {0}) : Equiv.Perm (Fin 3) → ℚ) =
        cs.indTrivialCharacter ℚ {0} := by
    have h := hΨ ⟨cs.minimalCosetSum ℚ {0}, cs.minimalCosetSum_mem_descentAlgebra ℚ {0}⟩
    have h' := congrArg (fun z : Group.rationalCharacterAlgebra ℚ (Equiv.Perm (Fin 3)) ↦
      (z : Equiv.Perm (Fin 3) → ℚ)) h
    simpa only [cs, CoxeterSystem.solomonHom_minimalCosetSum] using h'
  have hpoly : (Ψ (cs.minimalCosetSum ℚ {0}) : Equiv.Perm (Fin 3) → ℚ) = 2 + a := by
    rw [hx0]
    simp only [map_add, map_one, map_mul, Subalgebra.coe_add, OneMemClass.coe_one,
      Subalgebra.coe_mul]
    change 1 + b + a * b = 2 + a
    rw [← hab, ha2]
    ring
  let g := cs.simple 0 * cs.simple 1
  have hind0 : cs.indTrivialCharacter ℚ {0} g = 0 := by
    rw [cs.indTrivialCharacter_apply]
    have hempty : IsEmpty {q : Equiv.Perm (Fin 3) ⧸ cs.parabolic {0} // g • q = q} := by
      refine ⟨fun ⟨q, hq⟩ ↦ ?_⟩
      refine Quotient.inductionOn q (fun x hqx ↦ ?_) hq
      have hmem : (g * x)⁻¹ * x ∈ cs.parabolic {0} := QuotientGroup.eq.mp hqx
      rw [permThree_mem_parabolic_singleton_zero] at hmem
      have hsign : Equiv.Perm.sign ((g * x)⁻¹ * x) = 1 := by
        simp only [g, cs, permThree_simple_zero, permThree_simple_one, map_mul, map_inv,
          Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
          Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2),
          neg_mul_neg, one_mul, inv_mul_cancel]
      rcases hmem with h1 | hs
      · have hg1 : g = 1 := by
          have hg_inv : g⁻¹ = 1 := by
            calc g⁻¹ = x * ((g * x)⁻¹ * x) * x⁻¹ := by group
              _ = x * 1 * x⁻¹ := by rw [h1]
              _ = 1 := by group
          exact inv_eq_one.mp hg_inv
        have hne : g ≠ 1 := by
          dsimp only [g, cs]
          rw [permThree_simple_zero, permThree_simple_one]
          decide
        exact hne hg1
      · rw [hs] at hsign
        have hne : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) ≠ 1 := by decide
        exact hne hsign
    rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero]
  have hcon := congrFun (hpoly.symm.trans hval) g
  rw [hind0] at hcon
  have ha_sq : a g * a g = 1 := congrFun ha2 g
  have ha_cases : a g = 1 ∨ a g = -1 := by
    have hfac : (a g - 1) * (a g + 1) = 0 := by
      calc (a g - 1) * (a g + 1) = a g * a g - 1 := by ring
        _ = 1 - 1 := by rw [ha_sq]
        _ = 0 := sub_self 1
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  change 2 + a g = 0 at hcon
  rcases ha_cases with ha1 | ha1 <;> rw [ha1] at hcon <;> norm_num at hcon

/-- **Sharpness witness for relative minimal coset sums**: on `Equiv.Perm (Fin 3)`, the
relative minimal coset sum `x_∅^{{0}} = 1 + s_0` does not belong to `cs.descentAlgebra ℚ`. -/
theorem permThree_subMinimalCosetSum_not_mem_descentAlgebra :
    let cs := TauCeti.permCoxeterSystem 3
    MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : ℚ) +
        MonoidAlgebra.single (cs.simple 0) 1 ∉ cs.descentAlgebra ℚ := by
  dsimp only
  let cs := TauCeti.permCoxeterSystem 3
  intro hmem
  have hspan :
      MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : ℚ) +
          MonoidAlgebra.single (cs.simple 0) 1 ∈
        Submodule.span ℚ (Set.range (cs.rightAscentSum ℚ)) := by
    rw [cs.span_rightAscentSum_eq_descentAlgebra]
    exact hmem
  have hcoeff_eq : ∀ z ∈ Submodule.span ℚ (Set.range (cs.rightAscentSum ℚ)),
      z.coeff (cs.simple 0) = z.coeff (cs.simple 1 * cs.simple 0) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨I, rfl⟩ := hy
      have hr0 : cs.rightAscentSet (cs.simple 0) = {1} := by
        ext i
        rw [cs.mem_rightAscentSet]
        fin_cases i
        · have hd : cs.IsRightDescent (cs.simple 0) 0 := by
            rw [cs.isRightDescent_iff, cs.simple_mul_simple_self, cs.length_one, cs.length_simple]
          simp [hd]
        · have hs1 : TauCeti.BraidGroup.strand (n := 3) 1 = 1 :=
            Fin.ext (TauCeti.BraidGroup.val_strand 1)
          have hss1 : TauCeti.BraidGroup.strandSucc (n := 3) 1 = 2 :=
            Fin.ext (TauCeti.BraidGroup.val_strandSucc 1)
          have hnd : ¬ cs.IsRightDescent (cs.simple 0) 1 := by
            dsimp only [cs]
            rw [TauCeti.isRightDescent_permCoxeterSystem_iff, permThree_simple_zero, hs1, hss1]
            decide
          simp [hnd]
      have hr10 : cs.rightAscentSet (cs.simple 1 * cs.simple 0) = {1} := by
        ext i
        rw [cs.mem_rightAscentSet]
        fin_cases i
        · have hs0 : TauCeti.BraidGroup.strand (n := 3) 0 = 0 :=
            Fin.ext (TauCeti.BraidGroup.val_strand 0)
          have hss0 : TauCeti.BraidGroup.strandSucc (n := 3) 0 = 1 :=
            Fin.ext (TauCeti.BraidGroup.val_strandSucc 0)
          have hd : cs.IsRightDescent (cs.simple 1 * cs.simple 0) 0 := by
            dsimp only [cs]
            rw [TauCeti.isRightDescent_permCoxeterSystem_iff, permThree_simple_zero,
              permThree_simple_one, hs0, hss0]
            decide
          simp [hd]
        · have hs1 : TauCeti.BraidGroup.strand (n := 3) 1 = 1 :=
            Fin.ext (TauCeti.BraidGroup.val_strand 1)
          have hss1 : TauCeti.BraidGroup.strandSucc (n := 3) 1 = 2 :=
            Fin.ext (TauCeti.BraidGroup.val_strandSucc 1)
          have hnd : ¬ cs.IsRightDescent (cs.simple 1 * cs.simple 0) 1 := by
            dsimp only [cs]
            rw [TauCeti.isRightDescent_permCoxeterSystem_iff, permThree_simple_zero,
              permThree_simple_one, hs1, hss1]
            decide
          simp [hnd]
      rw [cs.rightAscentSum_coeff, cs.rightAscentSum_coeff, hr0, hr10]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => simp [MonoidAlgebra.coeff_add, ih₁, ih₂]
    | smul _ _ _ ih => simp [MonoidAlgebra.coeff_smul, ih]
  have heq := hcoeff_eq _ hspan
  dsimp only [cs] at heq
  simp only [MonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, permThree_simple_zero, permThree_simple_one] at heq
  norm_num [show (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 by decide,
    show Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ≠ 1 by decide,
    show Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 by decide] at heq

/-- **Sharpness counterexample for sign-character evaluation outside `Σ(W)`**: on
`Equiv.Perm (Fin 3)`, `a := single (cs.simple 0) 1 ∉ cs.descentAlgebra ℚ` evaluates under
`cs.signCharacter ℚ` to `-1`, whereas every permutation character `cs.indTrivialCharacter ℚ J w`
is nonnegative. -/
theorem permThree_eval_signCharacter_neg_outside_descentAlgebra :
    let cs := TauCeti.permCoxeterSystem 3
    let a : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) := MonoidAlgebra.single (cs.simple 0) 1
    a ∉ cs.descentAlgebra ℚ ∧
      Group.evalGroupAlgebra ℚ (Equiv.Perm (Fin 3)) (cs.signCharacter ℚ) a = -1 ∧
      ∀ (J : Set (Fin 2)) (w : Equiv.Perm (Fin 3)), 0 ≤ cs.indTrivialCharacter ℚ J w := by
  dsimp only
  let cs := TauCeti.permCoxeterSystem 3
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    have hadd : MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : ℚ) +
        MonoidAlgebra.single (cs.simple 0) 1 ∈ cs.descentAlgebra ℚ := by
      have h1 : (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) = MonoidAlgebra.single 1 1 := rfl
      rw [← h1]
      exact (cs.descentAlgebra ℚ).add_mem (cs.descentAlgebra ℚ).one_mem hmem
    exact permThree_subMinimalCosetSum_not_mem_descentAlgebra hadd
  · rw [Group.evalGroupAlgebra_single_one, cs.signCharacter_simple]
  · intro J w
    rw [cs.indTrivialCharacter_apply]
    exact Nat.cast_nonneg _

end Sharpness

end CoxeterSystem
