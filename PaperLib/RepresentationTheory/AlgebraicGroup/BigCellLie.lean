module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Bialgebra.Quotient
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent

/-!
# Dynamic Big-Cell Lie Algebra Decomposition and Dimension Additivity

For a finite-type commutative Hopf algebra `H` over an algebraically closed field `C` and a
cocharacter `l : H →ₐc[C] C[T, T⁻¹]`, this module identifies the Lie subalgebras of the three
dynamic big-cell factors `U⁻`, `Z₀`, and `U⁺` with the negative, zero, and positive adjoint
weight spaces of `l`, proving direct-sum disjointness and Lie dimension additivity.

## Main results

* `PaperLib.AlgebraicGroup.finrank_bigCell_eq_finrank_lie`: sum of the Lie dimensions of `U⁻`,
  `Z₀`, and `U⁺` equals `dim_C Lie(H)`.
* `PaperLib.AlgebraicGroup.eq_zero_of_add_mem_bigCell_lieSubalgebras`: direct-sum disjointness of
  the Lie subalgebras of `U⁻`, `Z₀`, and `U⁺` inside `Lie(H)`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer, 1991,
  §14.14.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Progress in Mathematics 9, Birkhäuser, 1998,
  §13.4.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge Studies in Advanced Mathematics 170, Cambridge University Press, 2017, Chapter 21.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.AlgebraicGroup

open TauCeti
open TauCeti.Bialgebra (CounitAlgebra CotangentSpace)
open Derivation (adjointWeightSpace adjointWeightSpace_domCongr isInternal_adjointWeightSpace)
open Multiplicative (ofAdd)

universe u

private abbrev FTG (C : Type u) [Field C] := FiniteTypeCommHopfAlgCat.{u, u} C

private abbrev Der (C X : Type u) [Field C] [CommRing X] [Bialgebra C X] :=
  Derivation C X (CounitAlgebra C X C)

private noncomputable abbrev toMult (C : Type u) [Field C] :=
  (AddMonoidAlgebra.toMultiplicativeBialgEquiv C C ℤ).toBialgHom

private noncomputable abbrev cotEqv (C H : Type u) [Field C] [CommRing H] [Bialgebra C H] :=
  Derivation.cotangentLinearEquiv (R := C) (A := H) (B := C)

private noncomputable abbrev negIdeal {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := l.oppositeCocharacter.unipotentDefiningHopfIdeal

private noncomputable abbrev leviIdeal {C : Type u} [Field C] [IsAlgClosed C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :=
  (Cocharacter.leviDefiningHopfIdeal l).identityComponent

private noncomputable abbrev posIdeal {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) := l.unipotentDefiningHopfIdeal

private noncomputable def invMulEquivℤ : Multiplicative ℤ ≃* Multiplicative ℤ where
  toFun := (·⁻¹); invFun := (·⁻¹); left_inv := inv_inv; right_inv := inv_inv; map_mul' := mul_inv

private lemma toMultiplicative_comp_oppositeCocharacter {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) : (toMult C).comp l.oppositeCocharacter =
      (MonoidAlgebra.domCongrBialgEquiv C C invMulEquivℤ).toBialgHom.comp ((toMult C).comp l) := by
  apply BialgHom.ext; intro h; simp only [BialgHom.comp_apply, BialgEquiv.toBialgHom_eq_ofClass,
    BialgHom.coe_ofClass, BialgHom.oppositeCocharacter_apply]
  generalize l h = p; induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
  | single n c =>
    have hinv : LaurentPolynomial.invert (AddMonoidAlgebra.single n c : LaurentPolynomial C) =
        AddMonoidAlgebra.single (-n) c := by ext m; simp
    rw [hinv, AddMonoidAlgebra.toMultiplicativeBialgEquiv_single,
      AddMonoidAlgebra.toMultiplicativeBialgEquiv_single]
    change _ = MonoidAlgebra.domCongr C C invMulEquivℤ _; rw [MonoidAlgebra.domCongr_single]; rfl

private lemma adjointWeightSpace_opposite {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) (n : ℤ) :
    adjointWeightSpace ((toMult C).comp l.oppositeCocharacter) (ofAdd n) =
      adjointWeightSpace ((toMult C).comp l) (ofAdd (-n)) := by
  have h := adjointWeightSpace_domCongr invMulEquivℤ ((toMult C).comp l) (ofAdd (-n))
  rw [← toMultiplicative_comp_oppositeCocharacter H l] at h; simp

private lemma iSup_adjointWeightSpace_opposite {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) (p q : ℤ → Prop) (hpq : ∀ n, p n ↔ q (-n)) :
    (⨆ n : ℤ, ⨆ (_ : p n), adjointWeightSpace ((toMult C).comp l.oppositeCocharacter) (ofAdd n)) =
      ⨆ n : ℤ, ⨆ (_ : q n), adjointWeightSpace ((toMult C).comp l) (ofAdd n) :=
  le_antisymm (iSup₂_le fun n hn ↦ by
      rw [adjointWeightSpace_opposite H l n]; exact le_iSup₂_of_le (-n) ((hpq n).mp hn) le_rfl)
    (iSup₂_le fun m hm ↦ le_trans (by rw [adjointWeightSpace_opposite H l (-m), neg_neg])
      (le_iSup₂_of_le (-m) ((hpq (-m)).mpr (by simpa using hm)) le_rfl))

private lemma lieSubalgebra_oppositeUnipotent_toSubmodule {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) : ((negIdeal H l).lieSubalgebra (B := C)).toSubmodule =
      (⨆ n : ℤ, ⨆ (_ : n < 0), adjointWeightSpace ((toMult C).comp l) (ofAdd n)).map
        (cotEqv C H).toLinearMap := by
  rw [BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule l.oppositeCocharacter]
  exact congrArg (Submodule.map _)
    (iSup_adjointWeightSpace_opposite H l (0 < ·) (· < 0) fun _ ↦ by omega)

private lemma adjointWeightSpace_three_split {C : Type u} [Field C] (H : FTG C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :
    let π := (toMult C).comp l; let W := adjointWeightSpace π
    let S_neg := ⨆ n : ℤ, ⨆ (_ : n < 0), W (ofAdd n); let S_zero := W 1
    let S_pos := ⨆ n : ℤ, ⨆ (_ : 0 < n), W (ofAdd n)
    S_neg ⊔ (S_zero ⊔ S_pos) = ⊤ ∧ Disjoint S_neg (S_zero ⊔ S_pos) ∧ Disjoint S_zero S_pos := by
  intro π W S_neg S_zero S_pos; let : DecidableEq (Multiplicative ℤ) := Classical.decEq _
  have hInt := isInternal_adjointWeightSpace π
  have hbi : ∀ p : ℤ → Prop, (⨆ n : ℤ, ⨆ (_ : p n), W (ofAdd n)) =
      ⨆ α ∈ {α : Multiplicative ℤ | p α.toAdd}, W α := fun p ↦ le_antisymm
    (iSup₂_le fun n hn ↦ le_iSup₂_of_le (ofAdd n) (by simpa using hn) le_rfl) (iSup₂_le fun α
      (hα : p α.toAdd) ↦ ofAdd_toAdd α ▸ (le_iSup₂_of_le α.toAdd hα le_rfl : W (ofAdd α.toAdd) ≤ _))
  have hneg_eq : S_neg = ⨆ α ∈ {α : Multiplicative ℤ | α.toAdd < 0}, W α := hbi (· < 0)
  have hpos_eq : S_pos = ⨆ α ∈ {α : Multiplicative ℤ | 0 < α.toAdd}, W α := hbi (0 < ·)
  have hnonneg_eq : S_zero ⊔ S_pos = ⨆ α ∈ {α : Multiplicative ℤ | 0 ≤ α.toAdd}, W α :=
    le_antisymm (sup_le (le_iSup₂_of_le 1 (by simp) le_rfl) (iSup₂_le fun n hn ↦
      le_iSup₂_of_le (ofAdd n) (by simpa using le_of_lt hn) le_rfl)) (iSup₂_le fun α (hα : 0 ≤
        α.toAdd) ↦
      (eq_or_lt_of_le hα).elim (fun h0 ↦ (Multiplicative.toAdd.injective h0.symm) ▸ le_sup_left)
        (fun hpos ↦ le_sup_of_le_right (hpos_eq ▸ le_iSup₂_of_le α hpos le_rfl)))
  refine ⟨le_antisymm le_top (hInt.submodule_iSup_eq_top ▸ iSup_le fun α ↦ ?_), ?_, ?_⟩
  · rcases lt_trichotomy α.toAdd 0 with hlt | h0 | hgt
    · exact le_sup_of_le_left (hneg_eq ▸ le_iSup₂_of_le α hlt le_rfl)
    · exact (Multiplicative.toAdd.injective h0) ▸ le_sup_of_le_right le_sup_left
    · exact le_sup_of_le_right (le_sup_of_le_right (hpos_eq ▸ le_iSup₂_of_le α hgt le_rfl))
  · rw [hneg_eq, hnonneg_eq]; exact hInt.submodule_iSupIndep.disjoint_biSup_biSup
      (Set.disjoint_left.mpr fun α (h1 : α.toAdd < 0) (h2 : 0 ≤ α.toAdd) ↦ not_le_of_gt h1 h2)
  · rw [hpos_eq]; exact hInt.submodule_iSupIndep.disjoint_biSup (fun h ↦ by simp at h)

private lemma lieSubalgebra_leviIdentity_toSubmodule {C : Type u} [Field C] [IsAlgClosed C]
    (H : FTG C) (l : H.obj →ₐc[C] LaurentPolynomial C) :
    ((leviIdeal H l).lieSubalgebra (B := C)).toSubmodule =
      (adjointWeightSpace ((toMult C).comp l) 1).map (cotEqv C H).toLinearMap := by
  let W := adjointWeightSpace ((toMult C).comp l)
  have h1 := BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_toSubmodule l
  have h2 : ((Cocharacter.parabolicDefiningHopfIdeal l.oppositeCocharacter).lieSubalgebra
      (B := C)).toSubmodule =
        (⨆ n : ℤ, ⨆ (_ : n ≤ 0), W (ofAdd n)).map (cotEqv C H).toLinearMap := by
    rw [BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_toSubmodule l.oppositeCocharacter]
    exact congrArg (Submodule.map _) (iSup_adjointWeightSpace_opposite H l (0 ≤ ·) (· ≤
      0) fun _ ↦ by omega)
  obtain ⟨_, hdisj1, _⟩ := adjointWeightSpace_three_split H l; ext d
  obtain ⟨x, rfl⟩ := (cotEqv C H).surjective d
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LieSubalgebra.mem_toSubmodule,
    HopfIdeal.lieSubalgebra_identityComponent, Cocharacter.leviDefiningHopfIdeal_def,
    HopfIdeal.mem_lieSubalgebra_sup_iff, ← LieSubalgebra.mem_toSubmodule,
    ← LieSubalgebra.mem_toSubmodule, h1, h2, Submodule.mem_map_equiv, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply]
  have hge : (⨆ n : ℤ, ⨆ (_ : 0 ≤ n), W (ofAdd n)) = W 1 ⊔ ⨆ n : ℤ, ⨆ (_ : 0 < n), W (ofAdd n) :=
    le_antisymm (iSup₂_le fun n hn ↦ (eq_or_lt_of_le hn).elim (· ▸ le_sup_left)
      (fun hgt ↦ le_sup_of_le_right (le_iSup₂_of_le n hgt le_rfl))) (sup_le
      (le_iSup₂_of_le 0 le_rfl le_rfl) (iSup₂_le fun n hn ↦ le_iSup₂_of_le n (le_of_lt hn) le_rfl))
  have hle : (⨆ n : ℤ, ⨆ (_ : n ≤ 0), W (ofAdd n)) = (⨆ n : ℤ, ⨆ (_ : n < 0), W (ofAdd n)) ⊔ W 1 :=
    le_antisymm (iSup₂_le fun n hn ↦ (eq_or_lt_of_le hn).elim (· ▸ le_sup_right)
      (fun hlt ↦ le_sup_of_le_left (le_iSup₂_of_le n hlt le_rfl))) (sup_le
      (iSup₂_le fun n hn ↦ le_iSup₂_of_le n (le_of_lt hn) le_rfl) (le_iSup₂_of_le 0 le_rfl le_rfl))
  rw [hge, hle]
  refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun hx ↦ ⟨Submodule.mem_sup_left hx, Submodule.mem_sup_right hx⟩⟩
  obtain ⟨y0, hy0, yPos, hyPos, hy_eq⟩ := Submodule.mem_sup.mp hx1
  obtain ⟨yNeg, hyNeg, y0', hy0', hy_eq'⟩ := Submodule.mem_sup.mp hx2
  have heq : yNeg = (y0 - y0') + yPos := by
    rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]; exact hy_eq'.trans hy_eq.symm
  have hyNeg0 : yNeg = 0 := disjoint_iff_inf_le.mp hdisj1
    ⟨hyNeg, heq ▸ Submodule.add_mem_sup (Submodule.sub_mem _ hy0 hy0') hyPos⟩
  rw [hyNeg0, zero_add] at hy_eq'; exact hy_eq' ▸ hy0'

private lemma finrank_quotient_eq_map {C : Type u} [Field C] (H : FTG C) (I : HopfIdeal C H)
    (S : Submodule C (Module.Dual C (CotangentSpace C H)))
    (hS : (I.lieSubalgebra (B := C)).toSubmodule = S.map (cotEqv C H).toLinearMap) :
    Module.finrank C (Der C (H ⧸ I.toIdeal)) = Module.finrank C S := by
  rw [(HopfIdeal.quotientLieEquiv (B := C) I).toLinearEquiv.finrank_eq]
  change Module.finrank C (I.lieSubalgebra (B := C)).toSubmodule = Module.finrank C S
  rw [hS]
  exact (Submodule.equivMapOfInjective (cotEqv C H).toLinearMap
    (cotEqv C H).injective S).symm.finrank_eq

/-- **Dynamic big-cell Lie dimension additivity.**
For any finite-type commutative Hopf algebra `H` over an algebraically closed field `C` and any
cocharacter `l : H →ₐc[C] LaurentPolynomial C`, the Lie algebra dimensions of the three dynamic
factors `U⁻`, `Z₀`, and `U⁺` sum to `dim_C Lie(H)`. -/
theorem finrank_bigCell_eq_finrank_lie {C : Type u} [Field C] [IsAlgClosed C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (l : H.obj →ₐc[C] LaurentPolynomial C) :
    Module.finrank C (Derivation C
      (H ⧸ (l.oppositeCocharacter).unipotentDefiningHopfIdeal.toIdeal)
      (TauCeti.Bialgebra.CounitAlgebra C
        (H ⧸ (l.oppositeCocharacter).unipotentDefiningHopfIdeal.toIdeal) C)) +
    (Module.finrank C (Derivation C
      (H ⧸ (TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent.toIdeal)
      (TauCeti.Bialgebra.CounitAlgebra C
        (H ⧸ (TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent.toIdeal) C)) +
    Module.finrank C (Derivation C (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)
      (TauCeti.Bialgebra.CounitAlgebra C (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) C))) =
      Module.finrank C (Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)) := by
  let W := adjointWeightSpace ((toMult C).comp l)
  let S_neg := ⨆ n : ℤ, ⨆ (_ : n < 0), W (ofAdd n); let S_zero := W 1
  let S_pos := ⨆ n : ℤ, ⨆ (_ : 0 < n), W (ofAdd n)
  obtain ⟨htop, hdisj1, hdisj2⟩ := adjointWeightSpace_three_split H l
  rw [finrank_quotient_eq_map H (negIdeal H l) S_neg
      (lieSubalgebra_oppositeUnipotent_toSubmodule H l),
    finrank_quotient_eq_map H (leviIdeal H l) S_zero (lieSubalgebra_leviIdentity_toSubmodule H l),
    finrank_quotient_eq_map H (posIdeal H l) S_pos
      (BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule l)]
  have hsup2 : Module.finrank C ↥(S_zero ⊔ S_pos) =
    Module.finrank C S_zero + Module.finrank C S_pos := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S_zero S_pos
    rwa [disjoint_iff.mp hdisj2, finrank_bot, add_zero] at hsum
  have hsup1 : Module.finrank C ↥(S_neg ⊔ (S_zero ⊔ S_pos)) =
      Module.finrank C S_neg + Module.finrank C ↥(S_zero ⊔ S_pos) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S_neg (S_zero ⊔ S_pos)
    rwa [disjoint_iff.mp hdisj1, finrank_bot, add_zero] at hsum
  rw [← hsup2, ← hsup1, htop, finrank_top, (cotEqv C H).finrank_eq]

/-- **Direct-sum disjointness of dynamic big-cell Lie subalgebras.**
If `d₁`, `d₂`, `d₃` lie respectively in the Lie subalgebras of `U⁻`, `Z₀`, and `U⁺` inside
`Lie(H)` and satisfy `d₁ + d₂ + d₃ = 0`, then `d₁ = 0`, `d₂ = 0`, and `d₃ = 0`. -/
theorem eq_zero_of_add_mem_bigCell_lieSubalgebras {C : Type u} [Field C] [IsAlgClosed C]
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} C)
    (l : H.obj →ₐc[C] LaurentPolynomial C)
    {d₁ d₂ d₃ : Derivation C H (TauCeti.Bialgebra.CounitAlgebra C H C)}
    (hd₁ : d₁ ∈ ((l.oppositeCocharacter).unipotentDefiningHopfIdeal.lieSubalgebra
      (B := C)).toSubmodule)
    (hd₂ : d₂ ∈ ((TauCeti.Cocharacter.leviDefiningHopfIdeal l).identityComponent.lieSubalgebra
      (B := C)).toSubmodule)
    (hd₃ : d₃ ∈ (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := C)).toSubmodule)
    (hsum : d₁ + d₂ + d₃ = 0) :
    d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 := by
  let x₁ := (cotEqv C H).symm d₁; let x₂ := (cotEqv C H).symm d₂; let x₃ := (cotEqv C H).symm d₃
  have hxsum : x₁ + (x₂ + x₃) = 0 :=
    (cotEqv C H).injective (by simp [x₁, x₂, x₃, ← add_assoc, hsum])
  rw [lieSubalgebra_oppositeUnipotent_toSubmodule H l, Submodule.mem_map_equiv] at hd₁
  rw [lieSubalgebra_leviIdentity_toSubmodule H l, Submodule.mem_map_equiv] at hd₂
  rw [BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule l,
    Submodule.mem_map_equiv] at hd₃
  obtain ⟨_, hdisj1, hdisj2⟩ := adjointWeightSpace_three_split H l
  have hx₁ : x₁ = 0 := disjoint_iff_inf_le.mp hdisj1 ⟨hd₁,
    eq_neg_of_add_eq_zero_left hxsum ▸ Submodule.neg_mem _ (Submodule.add_mem_sup hd₂ hd₃)⟩
  have hx₂₃ : x₂ + x₃ = 0 := by simpa [hx₁] using hxsum
  have hx₂ : x₂ = 0 :=
    disjoint_iff_inf_le.mp hdisj2 ⟨hd₂, eq_neg_of_add_eq_zero_left hx₂₃ ▸ Submodule.neg_mem _ hd₃⟩
  have hx₃ : x₃ = 0 := by simpa [hx₂] using hx₂₃
  exact ⟨(cotEqv C H).symm.injective (hx₁.trans (map_zero _).symm),
    (cotEqv C H).symm.injective (hx₂.trans (map_zero _).symm),
    (cotEqv C H).symm.injective (hx₃.trans (map_zero _).symm)⟩

end PaperLib.AlgebraicGroup
