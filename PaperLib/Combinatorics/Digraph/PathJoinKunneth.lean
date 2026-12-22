module

public import PaperLib.Combinatorics.Digraph.PathJoinComplex
public import Mathlib.LinearAlgebra.TensorProduct.Map

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Künneth Theorem and Reduced Euler Characteristic for Joins of GLMY Path Complexes

This module establishes the chain-level Künneth theorem and reduced Euler characteristic product
formula for the join `PX.join PY` of GLMY path complexes over any field `R` under standard Lean
axioms:

1. **Invariant Künneth isomorphism (`Field R`)**: `joinCrossSum`, `joinCrossSum_bijective`,
   `joinKunnethEquiv`, `joinKunnethNegOneEquiv` (over `CommRing R`), and join-sum representations
   `exists_sum_augInvariantJoin` and `exists_sum_augInvariantJoin_int`.
2. **Rank, boundedness, and reduced Euler characteristic (`Field R`)**:
   `finrank_augInvariantSubmodule_join`, `finsum_finrank_augmentedChainComplex_join`,
   `PathComplex.HasBoundedInvariant.join`, and `PathComplex.reducedEulerChar_join`.

## Literature references

- A. Grigor'yan, Y. Muranov, S.-T. Yau, *Homologies of digraphs and Künneth formulas*, Comm. Anal.
  Geom. 25 (2017), 969–1018.
- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Path complexes and their homologies*, J. Math.
  Sci. 248 (2020), no. 5, 564–599.

## Main declarations

- `PathHomology.joinCrossSum`, `PathHomology.joinCrossSum_bijective`,
  `PathHomology.joinKunnethEquiv`, `PathHomology.joinKunnethNegOneEquiv`,
  `PathHomology.joinKunnethEquiv_symm_apply`, `PathHomology.joinKunnethEquiv_augInvariantJoin`,
  `PathHomology.joinKunnethNegOneEquiv_symm_tmul`,
  `PathHomology.joinKunnethNegOneEquiv_augInvariantJoin`,
  `PathHomology.exists_sum_augInvariantJoin`, `PathHomology.exists_sum_augInvariantJoin_int`
- `PathHomology.finrank_augInvariantSubmodule_join`,
  `PathHomology.finsum_finrank_augmentedChainComplex_join`,
  `PathHomology.PathComplex.HasBoundedInvariant.join`,
  `PathHomology.PathComplex.reducedEulerChar_join`

## References

* Alexander Grigor'yan, Yong Lin, Shing-Tung Yau, *Torsion of digraphs and path complexes*,
  arXiv:2012.07302 (2020) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace PathHomology

section FieldKunneth
variable {X : Type u} {Y : Type v}

private theorem int_cases_aug (i : ℤ) : (∃ p : ℕ, i = (p : ℤ)) ∨ i = -1 ∨ i < -1 := by
  cases i with
  | ofNat p => exact Or.inl ⟨p, rfl⟩
  | negSucc k =>
    cases k with
    | zero => exact Or.inr (Or.inl rfl)
    | succ k' => exact Or.inr (Or.inr (by rw [Int.negSucc_eq]; omega))

private theorem mem_range_rTensor_subtype_of_rTensor_eq_zero {R : Type*} [Field R]
    {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : A →ₗ[R] C) (z : A ⊗[R] B) (hz : f.rTensor B z = 0) :
    z ∈ LinearMap.range ((LinearMap.ker f).subtype.rTensor B) := by
  let K := LinearMap.ker f
  obtain ⟨Q, hKQ⟩ := Submodule.exists_isCompl K
  have hQinj : LinearMap.ker (f.domRestrict Q) = ⊥ := by
    rw [eq_bot_iff]; rintro q hq
    have hqK : q.val ∈ K := by simpa [K] using hq
    have hbot : q.val ∈ K ⊓ Q := ⟨hqK, q.property⟩
    rw [hKQ.inf_eq_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (f.domRestrict Q) hQinj
  let hKr : IsCompl (LinearMap.range K.subtype) Q := by simpa using hKQ
  let hiK : Function.Injective K.subtype := Subtype.coe_injective
  let π : A →ₗ[R] K := LinearMap.linearProjOfIsCompl Q K.subtype hiK hKr
  have hdecomp : K.subtype.comp π + (Q.subtype.comp g).comp f = LinearMap.id := by
    ext a
    have haQ : a - K.subtype (π a) ∈ Q := by
      rw [← LinearMap.ker_linearProjOfIsCompl (q := Q) (i := K.subtype)
        (hi := hiK) (h := hKr), LinearMap.mem_ker, map_sub,
        LinearMap.linearProjOfIsCompl_apply_left, sub_self]
    have hfa : f a = (f.domRestrict Q) ⟨a - K.subtype (π a), haQ⟩ := by
      change f a = f (a - K.subtype (π a))
      have hK : f (K.subtype (π a)) = 0 := (π a).property
      rw [map_sub, hK, sub_zero]
    have hgfa : Q.subtype (g (f a)) = a - K.subtype (π a) := by
      rw [hfa]
      exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨a - K.subtype (π a), haQ⟩)
    change K.subtype (π a) + Q.subtype (g (f a)) = a
    rw [hgfa, add_sub_cancel]
  have hid : z = (K.subtype.rTensor B) (π.rTensor B z) +
      ((Q.subtype.comp g).rTensor B) (f.rTensor B z) := by
    calc z = (LinearMap.id : A ⊗[R] B →ₗ[R] A ⊗[R] B) z := rfl
      _ = ((K.subtype.comp π + (Q.subtype.comp g).comp f).rTensor B) z := by
        rw [hdecomp, LinearMap.rTensor_id]
      _ = (K.subtype.rTensor B) (π.rTensor B z) +
          ((Q.subtype.comp g).rTensor B) (f.rTensor B z) := by
        simp [LinearMap.rTensor_add, LinearMap.rTensor_comp]
  rw [hz, map_zero, add_zero] at hid
  exact ⟨π.rTensor B z, hid.symm⟩

private theorem mem_range_lTensor_subtype_of_lTensor_eq_zero {R : Type*} [Field R]
    {A B D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup D] [Module R D] (g : B →ₗ[R] D) (z : A ⊗[R] B) (hz : g.lTensor A z = 0) :
    z ∈ LinearMap.range ((LinearMap.ker g).subtype.lTensor A) := by
  have hcomm : g.rTensor A (TensorProduct.comm R A B z) = 0 := by
    have h1 := LinearMap.congr_fun (LinearMap.rTensor_comp_comm g (N := A)) z
    simpa [hz] using h1
  obtain ⟨y, hy⟩ := mem_range_rTensor_subtype_of_rTensor_eq_zero g _ hcomm
  refine ⟨TensorProduct.comm R (LinearMap.ker g) A y, ?_⟩
  apply (TensorProduct.comm R A B).injective
  have h1 := LinearMap.congr_fun
    (LinearMap.rTensor_comp_comm (LinearMap.ker g).subtype (N := A))
    (TensorProduct.comm R (LinearMap.ker g) A y)
  change (LinearMap.ker g).subtype.rTensor A
      ((TensorProduct.comm R A (LinearMap.ker g))
        (TensorProduct.comm R (LinearMap.ker g) A y)) =
    (TensorProduct.comm R A B) (((LinearMap.ker g).subtype.lTensor A)
      (TensorProduct.comm R (LinearMap.ker g) A y)) at h1
  rw [← h1]
  simpa [TensorProduct.comm_symm] using hy

private theorem rTensor_injective_of_field {R : Type*} [Field R]
    {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {f : A →ₗ[R] C} (hf : Function.Injective f) :
    Function.Injective (f.rTensor B) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  intro x y hxy
  have h1 := congrArg (g.rTensor B) hxy
  simpa [← LinearMap.rTensor_comp_apply, hg] using h1

private theorem lTensor_injective_of_field {R : Type*} [Field R]
    {A B D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup D] [Module R D] {g : B →ₗ[R] D} (hg : Function.Injective g) :
    Function.Injective (g.lTensor A) := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective g (LinearMap.ker_eq_bot.mpr hg)
  intro x y hxy
  have h1 := congrArg (f.lTensor A) hxy
  simpa [← LinearMap.lTensor_comp_apply, hf] using h1

private theorem mkQ_comp_subtype {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (S : Submodule R A) : S.mkQ.comp S.subtype = 0 := by
  ext x; simp

private theorem augJoinEval_augBoundary_tensorLift {R : Type w} [CommRing R]
    {r' : ℕ} {i j i' j' : ℤ} (hi' : -1 ≤ i') (hj' : -1 ≤ j')
    (h : i + j + 1 = ((r' + 1 : ℕ) : ℤ)) (h' : i' + j' + 1 = (r' : ℤ))
    (t : AugmentedRegularSpace R X i ⊗[R] AugmentedRegularSpace R Y j) :
    augJoinEval (X := X) (Y := Y) R i' j' h'
        (augCast R (X ⊕ Y) (by omega : ((r' + 1 : ℕ) : ℤ) - 1 = (r' : ℤ))
          (augBoundary R (X ⊕ Y) ((r' + 1 : ℕ) : ℤ)
            (augCast R (X ⊕ Y) h (TensorProduct.lift (joinPath R i j) t)))) =
      (if h1 : i - 1 = i' then
        (let hj_eq : j = j' := by omega
        ((augCast R X h1).toLinearMap.comp (augBoundary R X i)).rTensor _
          ((augCast R Y hj_eq).toLinearMap.lTensor _ t))
      else 0) +
      (i + 1).negOnePow • (if h2 : i = i' then
        (let hj_eq : j - 1 = j' := by omega
        ((augCast R Y hj_eq).toLinearMap.comp (augBoundary R Y j)).lTensor _
          ((augCast R X h2).toLinearMap.rTensor _ t))
      else 0) := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [TensorProduct.lift.tmul]
    have hL :
        augCast R (X ⊕ Y) (by omega : ((r' + 1 : ℕ) : ℤ) - 1 = (r' : ℤ))
          (augBoundary R (X ⊕ Y) ((r' + 1 : ℕ) : ℤ)
            (augCast R (X ⊕ Y) h (joinPath R i j u v))) =
        augCast R (X ⊕ Y) (by omega : (i - 1) + j + 1 = (r' : ℤ))
          (joinPath R (i - 1) j (augBoundary R X i u) v) +
        (i + 1).negOnePow • augCast R (X ⊕ Y) (by omega : i + (j - 1) + 1 = (r' : ℤ))
          (joinPath R i (j - 1) u (augBoundary R Y j v)) := by
      rw [augBoundary_augCast, augCast_cast, augBoundary_joinPath, map_add]
      congr 1
      · rw [augCast_cast]
      · rcases Int.units_eq_one_or (i + 1).negOnePow with hu | hu
        · rw [hu, one_smul, one_smul, augCast_cast]
        · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul, map_neg, augCast_cast]
    rw [hL, map_add]
    congr 1
    · by_cases h1 : i - 1 = i'
      · rw [dite_eq_left h1]
        have hj_eq : j = j' := by omega
        subst h1 hj_eq
        simp [augJoinEval_joinPath_eq R hi' hj' h']
      · rw [dite_eq_right h1]
        exact augJoinEval_joinPath_of_ne R h' (by omega) (Ne.symm h1) _ _
    · rcases Int.units_eq_one_or (i + 1).negOnePow with hu | hu
      · rw [hu, one_smul, one_smul]
        by_cases h2 : i = i'
        · rw [dite_eq_left h2]
          have hj_eq : j - 1 = j' := by omega
          subst h2 hj_eq
          simp [augJoinEval_joinPath_eq R hi' hj' h']
        · rw [dite_eq_right h2]
          exact augJoinEval_joinPath_of_ne R h' (by omega) (Ne.symm h2) _ _
      · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul, map_neg]
        congr 1
        by_cases h2 : i = i'
        · rw [dite_eq_left h2]
          have hj_eq : j - 1 = j' := by omega
          subst h2 hj_eq
          simp [augJoinEval_joinPath_eq R hi' hj' h']
        · rw [dite_eq_right h2]
          exact augJoinEval_joinPath_of_ne R h' (by omega) (Ne.symm h2) _ _
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [hx, hy]
    split_ifs <;> (try simp only [smul_add]) <;> abel

private theorem augJoinEval_augBoundary_sum {PX : PathComplex X} {PY : PathComplex Y}
    {R : Type w} [CommRing R] (r' : ℕ)
    (w : (PX.join PY).augInvariantSubmodule R ((r' + 1 : ℕ) : ℤ))
    {i' j' : ℤ} (hi' : -1 ≤ i') (hj' : -1 ≤ j') (h' : i' + j' + 1 = (r' : ℤ)) :
    augJoinEval R i' j' h'
        (regularBoundary R (X ⊕ Y) r' w.val : AugmentedRegularSpace R (X ⊕ Y) (r' : ℤ)) =
      ∑ m : Fin (r' + 3),
        ((if h1 : joinBidegLeft (r' + 1) m - 1 = i' then
          (let hj_eq : joinBidegRight (r' + 1) m = j' := by
            have := joinBideg_add_eq (r' + 1) m; omega
          ((augCast R X h1).toLinearMap.comp
            (augBoundary R X (joinBidegLeft (r' + 1) m))).rTensor _
            ((augCast R Y hj_eq).toLinearMap.lTensor _
              (augJoinEval R (joinBidegLeft (r' + 1) m) (joinBidegRight (r' + 1) m)
                (joinBideg_add_eq (r' + 1) m) w.val)))
        else 0) +
        (joinBidegLeft (r' + 1) m + 1).negOnePow •
          (if h2 : joinBidegLeft (r' + 1) m = i' then
            (let hj_eq : joinBidegRight (r' + 1) m - 1 = j' := by
              have := joinBideg_add_eq (r' + 1) m; omega
            ((augCast R Y hj_eq).toLinearMap.comp
              (augBoundary R Y (joinBidegRight (r' + 1) m))).lTensor _
              ((augCast R X h2).toLinearMap.rTensor _
                (augJoinEval R (joinBidegLeft (r' + 1) m) (joinBidegRight (r' + 1) m)
                  (joinBideg_add_eq (r' + 1) m) w.val)))
          else 0)) := by
  let w0 : RegularPathSpace R (X ⊕ Y) (r' + 1) := w.val
  have hwA : w0 ∈ (PX.join PY).allowedSubmodule R (r' + 1) :=
    (PX.join PY).augInvariantSubmodule_le_augAllowedSubmodule R ((r' + 1 : ℕ) : ℤ) w.property
  have hweq : augOfRegular R (X ⊕ Y) (r' + 1) w0 = w.val := augOfRegular_eq w0
  have hdec := sum_tensorLift_joinPath_augJoinEval_eq PX PY R (r' + 1) hwA
  rw [hweq] at hdec
  have hbd :
      (regularBoundary R (X ⊕ Y) r' w.val : AugmentedRegularSpace R (X ⊕ Y) (r' : ℤ)) =
        augCast R (X ⊕ Y) (by omega : ((r' + 1 : ℕ) : ℤ) - 1 = (r' : ℤ))
          (augBoundary R (X ⊕ Y) ((r' + 1 : ℕ) : ℤ) w.val) := by
    let w' : RegularPathSpace R (X ⊕ Y) (r' + 1) := w.val
    let bw : AugmentedRegularSpace R (X ⊕ Y) (Int.ofNat r') := regularBoundary R (X ⊕ Y) r' w'
    have h1 : augBoundary R (X ⊕ Y) ((r' + 1 : ℕ) : ℤ) w.val =
        augCast R (X ⊕ Y) (by simp [Int.ofNat_eq_natCast] :
          Int.ofNat r' = ((r' + 1 : ℕ) : ℤ) - 1) bw := rfl
    have h2 : augCast R (X ⊕ Y) (by omega : ((r' + 1 : ℕ) : ℤ) - 1 = (r' : ℤ))
        (augBoundary R (X ⊕ Y) ((r' + 1 : ℕ) : ℤ) w.val) =
        augCast R (X ⊕ Y) (by simp [Int.ofNat_eq_natCast] : Int.ofNat r' = (r' : ℤ)) bw := by
      rw [h1, augCast_cast]
    rw [h2]
    change (bw : AugmentedRegularSpace R (X ⊕ Y) (r' : ℤ)) = _
    have hid : (Int.ofNat r' = (r' : ℤ)) := by simp [Int.ofNat_eq_natCast]
    ext γ
    rw [augCast_apply]
    change bw γ = bw (γ.cast hid.symm)
    have hγ : γ = γ.cast hid.symm := by
      apply Subtype.ext; ext k; rfl
    rw [← hγ]
  conv_lhs => rw [hbd, ← hdec, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact augJoinEval_augBoundary_tensorLift hi' hj' (joinBideg_add_eq (r' + 1) m) h' _

private theorem augInvariantSubmodule_eq_augAllowedSubmodule_of_le_zero (P : PathComplex X)
    (R : Type*) [CommRing R] {i : ℤ} (hi : i ≤ 0) :
    P.augInvariantSubmodule R i = P.augAllowedSubmodule R i := by
  cases i with
  | ofNat p =>
    cases p with
    | zero => exact P.invariantSubmodule_zero R
    | succ _ => rw [Int.ofNat_eq_natCast] at hi; exact absurd hi (by omega)
  | negSucc k => cases k <;> rfl

private theorem augJoinEval_mem_range_invariantSubmodule (PX : PathComplex X) (PY : PathComplex Y)
    {R : Type w} [Field R] (r : ℕ) (m₀ : Fin (r + 2))
    (w : (PX.join PY).augInvariantSubmodule R (r : ℤ)) :
    augJoinEval R (joinBidegLeft r m₀) (joinBidegRight r m₀)
        (joinBideg_add_eq r m₀) w.val ∈
      LinearMap.range (TensorProduct.map
        (PX.augInvariantSubmodule R (joinBidegLeft r m₀)).subtype
        (PY.augInvariantSubmodule R (joinBidegRight r m₀)).subtype) := by
  let w0 : RegularPathSpace R (X ⊕ Y) r := w.val
  have hwA : w0 ∈ (PX.join PY).allowedSubmodule R r :=
    (PX.join PY).augInvariantSubmodule_le_augAllowedSubmodule R (r : ℤ) w.property
  have hweq : augOfRegular R (X ⊕ Y) r w0 = w.val := augOfRegular_eq w0
  obtain ⟨zA, hzA⟩ := augJoinEval_mem_range_allowedSubmodule PX PY R r m₀ hwA
  rw [hweq] at hzA
  let i₀ := joinBidegLeft r m₀
  let j₀ := joinBidegRight r m₀
  have hi₀ : -1 ≤ i₀ := neg_one_le_joinBidegLeft r m₀
  have hj₀ : -1 ≤ j₀ := neg_one_le_joinBidegRight r m₀
  have hz1 : ∃ z1 : PX.augInvariantSubmodule R i₀ ⊗[R] PY.augAllowedSubmodule R j₀,
      (Submodule.inclusion (PX.augInvariantSubmodule_le_augAllowedSubmodule R i₀)).rTensor
        (PY.augAllowedSubmodule R j₀) z1 = zA := by
    by_cases hi_le : i₀ ≤ 0
    · let e : PX.augAllowedSubmodule R i₀ ≃ₗ[R] PX.augInvariantSubmodule R i₀ :=
        LinearEquiv.ofEq _ _
          (augInvariantSubmodule_eq_augAllowedSubmodule_of_le_zero PX R hi_le).symm
      refine ⟨e.toLinearMap.rTensor _ zA, ?_⟩
      rw [← LinearMap.rTensor_comp_apply]
      have hid : (Submodule.inclusion (PX.augInvariantSubmodule_le_augAllowedSubmodule R i₀)).comp
          e.toLinearMap = LinearMap.id := by ext x; rfl
      rw [hid, LinearMap.rTensor_id, LinearMap.id_apply]
    · cases r with
      | zero =>
        have : m₀.val < 2 := m₀.isLt
        have : i₀ ≤ 0 := by dsimp [i₀]; rw [joinBidegLeft_def]; omega
        exact absurd this hi_le
      | succ r' =>
        have hm₀_eq : i₀ + j₀ + 1 = ((r' + 1 : ℕ) : ℤ) := joinBideg_add_eq (r' + 1) m₀
        obtain ⟨p, hp⟩ : ∃ p : ℕ, i₀ = ((p + 1 : ℕ) : ℤ) := by
          obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i₀)
          cases k with
          | zero => exact absurd (by omega) hi_le
          | succ p => exact ⟨p, hk⟩
        have hi₀_prev : i₀ - 1 = (p : ℤ) := by omega
        let fX : PX.augAllowedSubmodule R i₀ →ₗ[R]
            (AugmentedRegularSpace R X (p : ℤ) ⧸ PX.augAllowedSubmodule R (p : ℤ)) :=
          (PX.augAllowedSubmodule R (p : ℤ)).mkQ.comp
            ((augCast R X hi₀_prev).toLinearMap.comp
              ((augBoundary R X i₀).comp (PX.augAllowedSubmodule R i₀).subtype))
        have hker : ∀ v : LinearMap.ker fX, v.val.val ∈ PX.augInvariantSubmodule R i₀ := by
          intro v
          rw [PathComplex.mem_augInvariantSubmodule_iff]
          refine ⟨v.val.property, ?_⟩
          have hmem : augCast R X hi₀_prev (augBoundary R X i₀ v.val.val) ∈
              PX.augAllowedSubmodule R (p : ℤ) :=
            (Submodule.Quotient.mk_eq_zero _).mp v.property
          rwa [augCast_mem_augAllowedSubmodule_iff] at hmem
        have hbw : regularBoundary R (X ⊕ Y) r' w.val ∈ (PX.join PY).allowedSubmodule R r' :=
          ((PX.join PY).mem_invariantSubmodule_succ.mp w.property).2
        have hLHS_mem := augJoinEval_mem_range_allowedSubmodule_gen PX PY R
          (by omega : (p : ℤ) + j₀ + 1 = (r' : ℤ)) hbw
        rw [augOfRegular_eq] at hLHS_mem
        have hLHS_zero : ((PX.augAllowedSubmodule R (p : ℤ)).mkQ.rTensor
            (AugmentedRegularSpace R Y j₀))
            (augJoinEval R (p : ℤ) j₀ (by omega : (p : ℤ) + j₀ + 1 = (r' : ℤ))
              (regularBoundary R (X ⊕ Y) r' w.val :
                AugmentedRegularSpace R (X ⊕ Y) (r' : ℤ))) = 0 := by
          obtain ⟨y, hy⟩ := hLHS_mem
          rw [← hy, ← LinearMap.comp_apply, LinearMap.rTensor_comp_map, mkQ_comp_subtype,
            TensorProduct.map_zero_left, LinearMap.zero_apply]
        have hsum := congrArg ((PX.augAllowedSubmodule R (p : ℤ)).mkQ.rTensor
          (AugmentedRegularSpace R Y j₀))
          (augJoinEval_augBoundary_sum r' w (by omega : (-1 : ℤ) ≤ (p : ℤ)) hj₀
            (by omega : (p : ℤ) + j₀ + 1 = (r' : ℤ)))
        rw [hLHS_zero, map_sum] at hsum
        have hsum_eq :
            (∑ m : Fin (r' + 3),
              ((PX.augAllowedSubmodule R (p : ℤ)).mkQ.rTensor (AugmentedRegularSpace R Y j₀))
              ((if h1 : joinBidegLeft (r' + 1) m - 1 = (p : ℤ) then
                (let hj_eq : joinBidegRight (r' + 1) m = j₀ := by
                  have := joinBideg_add_eq (r' + 1) m; omega
                ((augCast R X h1).toLinearMap.comp
                  (augBoundary R X (joinBidegLeft (r' + 1) m))).rTensor _
                  ((augCast R Y hj_eq).toLinearMap.lTensor _
                    (augJoinEval R (joinBidegLeft (r' + 1) m) (joinBidegRight (r' + 1) m)
                      (joinBideg_add_eq (r' + 1) m) w.val)))
              else 0) +
              (joinBidegLeft (r' + 1) m + 1).negOnePow •
                (if h2 : joinBidegLeft (r' + 1) m = (p : ℤ) then
                  (let hj_eq : joinBidegRight (r' + 1) m - 1 = j₀ := by
                    have := joinBideg_add_eq (r' + 1) m; omega
                  ((augCast R Y hj_eq).toLinearMap.comp
                    (augBoundary R Y (joinBidegRight (r' + 1) m))).lTensor _
                    ((augCast R X h2).toLinearMap.rTensor _
                      (augJoinEval R (joinBidegLeft (r' + 1) m) (joinBidegRight (r' + 1) m)
                        (joinBideg_add_eq (r' + 1) m) w.val)))
                else 0))) =
            ((PX.augAllowedSubmodule R (p : ℤ)).mkQ.rTensor (AugmentedRegularSpace R Y j₀))
              (((augCast R X hi₀_prev).toLinearMap.comp (augBoundary R X i₀)).rTensor
                (AugmentedRegularSpace R Y j₀)
                (augJoinEval R i₀ j₀ (joinBideg_add_eq (r' + 1) m₀) w.val)) := by
          rw [Finset.sum_congr rfl fun m _ ↦ map_add _ _ _, Finset.sum_add_distrib]
          refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
          · rw [Finset.sum_eq_single m₀]
            · have hm0 : joinBidegLeft (r' + 1) m₀ - 1 = (p : ℤ) := by
                change i₀ - 1 = (p : ℤ); omega
              rw [dite_eq_left hm0]
              dsimp only
              have h_id : ((augCast R Y (by
                  have := joinBideg_add_eq (r' + 1) m₀; omega :
                    joinBidegRight (r' + 1) m₀ = j₀)).toLinearMap.lTensor
                  (AugmentedRegularSpace R X (joinBidegLeft (r' + 1) m₀)))
                  (augJoinEval R (joinBidegLeft (r' + 1) m₀) (joinBidegRight (r' + 1) m₀)
                    (joinBideg_add_eq (r' + 1) m₀) w.val) =
                  augJoinEval R i₀ j₀ (joinBideg_add_eq (r' + 1) m₀) w.val := by
                dsimp only [i₀, j₀]
                rw [augCast_rfl, LinearEquiv.refl_toLinearMap, LinearMap.lTensor_id,
                  LinearMap.id_apply]
              rw [h_id]
            · intro m _ hm
              have hne : joinBidegLeft (r' + 1) m - 1 ≠ (p : ℤ) := fun heq ↦
                hm (joinBidegLeft_injective (r' + 1) (by change _ = i₀; omega))
              rw [dite_eq_right hne, map_zero]
            · intro hm₀; exact absurd (Finset.mem_univ m₀) hm₀
          · refine Finset.sum_eq_zero fun m _ ↦ ?_
            by_cases h2 : joinBidegLeft (r' + 1) m = (p : ℤ)
            · rw [dite_eq_left h2]
              obtain ⟨ym, hym⟩ := augJoinEval_mem_range_allowedSubmodule PX PY R (r' + 1) m hwA
              rw [hweq] at hym
              dsimp only
              rw [← hym]
              have hcomp :
                  ((PX.augAllowedSubmodule R (p : ℤ)).mkQ.rTensor
                      (AugmentedRegularSpace R Y j₀)).comp
                    ((((augCast R Y
                        (by have := joinBideg_add_eq (r' + 1) m; omega :
                          joinBidegRight (r' + 1) m - 1 = j₀)).toLinearMap.comp
                        (augBoundary R Y (joinBidegRight (r' + 1) m))).lTensor
                        (AugmentedRegularSpace R X (p : ℤ))).comp
                      (((augCast R X h2).toLinearMap.rTensor
                          (AugmentedRegularSpace R Y (joinBidegRight (r' + 1) m))).comp
                        (TensorProduct.map
                          (PX.augAllowedSubmodule R (joinBidegLeft (r' + 1) m)).subtype
                          (PY.augAllowedSubmodule R (joinBidegRight (r' + 1) m)).subtype))) =
                    0 := by
                apply TensorProduct.ext'; intro a b
                simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
                  LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
                  Submodule.mkQ_apply, LinearMap.zero_apply]
                rw [(Submodule.Quotient.mk_eq_zero _).mpr
                    ((augCast_mem_augAllowedSubmodule_iff h2).mpr a.property),
                  TensorProduct.zero_tmul]
              have hzero := LinearMap.congr_fun hcomp ym
              simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hzero
              rcases Int.units_eq_one_or (joinBidegLeft (r' + 1) m + 1).negOnePow with hu | hu
              · rw [hu, one_smul, hzero]
              · rw [hu, Units.neg_smul, one_smul, map_neg, hzero, neg_zero]
            · rw [dite_eq_right h2, smul_zero, map_zero]
        rw [hsum_eq] at hsum
        have hfX_lift :
            ((PY.augAllowedSubmodule R j₀).subtype.lTensor _) (fX.rTensor _ zA) = 0 := by
          have hcomp :
              ((PY.augAllowedSubmodule R j₀).subtype.lTensor _).comp
                (fX.rTensor (PY.augAllowedSubmodule R j₀)) =
              ((PX.augAllowedSubmodule R (p : ℤ)).mkQ.rTensor (AugmentedRegularSpace R Y j₀)).comp
                ((((augCast R X hi₀_prev).toLinearMap.comp (augBoundary R X i₀)).rTensor
                    (AugmentedRegularSpace R Y j₀)).comp
                  (TensorProduct.map (PX.augAllowedSubmodule R i₀).subtype
                    (PY.augAllowedSubmodule R j₀).subtype)) :=
            TensorProduct.ext' fun _ _ ↦ rfl
          have heval := LinearMap.congr_fun hcomp zA
          simp only [LinearMap.comp_apply] at heval
          rw [heval, hzA]
          exact hsum.symm
        have hfX0 : fX.rTensor (PY.augAllowedSubmodule R j₀) zA = 0 :=
          lTensor_injective_of_field Subtype.coe_injective (hfX_lift.trans (map_zero _).symm)
        obtain ⟨w1, hw1⟩ := mem_range_rTensor_subtype_of_rTensor_eq_zero fX zA hfX0
        let φ : LinearMap.ker fX →ₗ[R] PX.augInvariantSubmodule R i₀ :=
          { toFun := fun v ↦ ⟨v.val.val, hker v⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        refine ⟨φ.rTensor _ w1, ?_⟩
        rw [← LinearMap.rTensor_comp_apply]
        have hcomp : (Submodule.inclusion
            (PX.augInvariantSubmodule_le_augAllowedSubmodule R i₀)).comp φ =
            (LinearMap.ker fX).subtype := by ext v; rfl
        rw [hcomp, hw1]
  obtain ⟨z1, hz1_eq⟩ := hz1
  have hzA' : (TensorProduct.map (PX.augInvariantSubmodule R i₀).subtype
      (PY.augAllowedSubmodule R j₀).subtype) z1 =
      augJoinEval R i₀ j₀ (joinBideg_add_eq r m₀) w.val := by
    rw [← hzA, ← hz1_eq, ← LinearMap.comp_apply, LinearMap.map_comp_rTensor]; rfl
  have hz2 : ∃ z2 : PX.augInvariantSubmodule R i₀ ⊗[R] PY.augInvariantSubmodule R j₀,
      (Submodule.inclusion (PY.augInvariantSubmodule_le_augAllowedSubmodule R j₀)).lTensor
        (PX.augInvariantSubmodule R i₀) z2 = z1 := by
    by_cases hj_le : j₀ ≤ 0
    · let e : PY.augAllowedSubmodule R j₀ ≃ₗ[R] PY.augInvariantSubmodule R j₀ :=
        LinearEquiv.ofEq _ _
          (augInvariantSubmodule_eq_augAllowedSubmodule_of_le_zero PY R hj_le).symm
      refine ⟨e.toLinearMap.lTensor _ z1, ?_⟩
      rw [← LinearMap.lTensor_comp_apply]
      have hid : (Submodule.inclusion (PY.augInvariantSubmodule_le_augAllowedSubmodule R j₀)).comp
          e.toLinearMap = LinearMap.id := by ext x; rfl
      rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]
    · cases r with
      | zero =>
        have : m₀.val < 2 := m₀.isLt
        have : j₀ ≤ 0 := by dsimp [j₀]; rw [joinBidegRight_def]; omega
        exact absurd this hj_le
      | succ r' =>
        have hm₀_eq : i₀ + j₀ + 1 = ((r' + 1 : ℕ) : ℤ) := joinBideg_add_eq (r' + 1) m₀
        obtain ⟨q, hq⟩ : ∃ q : ℕ, j₀ = ((q + 1 : ℕ) : ℤ) := by
          obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j₀)
          cases k with
          | zero => exact absurd (by omega) hj_le
          | succ q => exact ⟨q, hk⟩
        have hj₀_prev : j₀ - 1 = (q : ℤ) := by omega
        let fY : PY.augAllowedSubmodule R j₀ →ₗ[R]
            (AugmentedRegularSpace R Y (q : ℤ) ⧸ PY.augAllowedSubmodule R (q : ℤ)) :=
          (PY.augAllowedSubmodule R (q : ℤ)).mkQ.comp
            ((augCast R Y hj₀_prev).toLinearMap.comp
              ((augBoundary R Y j₀).comp (PY.augAllowedSubmodule R j₀).subtype))
        have hker : ∀ v : LinearMap.ker fY, v.val.val ∈ PY.augInvariantSubmodule R j₀ := by
          intro v
          rw [PathComplex.mem_augInvariantSubmodule_iff]
          refine ⟨v.val.property, ?_⟩
          have hmem : augCast R Y hj₀_prev (augBoundary R Y j₀ v.val.val) ∈
              PY.augAllowedSubmodule R (q : ℤ) :=
            (Submodule.Quotient.mk_eq_zero _).mp v.property
          rwa [augCast_mem_augAllowedSubmodule_iff] at hmem
        have hbw : regularBoundary R (X ⊕ Y) r' w.val ∈ (PX.join PY).allowedSubmodule R r' :=
          ((PX.join PY).mem_invariantSubmodule_succ.mp w.property).2
        have hLHS_mem := augJoinEval_mem_range_allowedSubmodule_gen PX PY R
          (by omega : i₀ + (q : ℤ) + 1 = (r' : ℤ)) hbw
        rw [augOfRegular_eq] at hLHS_mem
        have hLHS_zero : ((PY.augAllowedSubmodule R (q : ℤ)).mkQ.lTensor
            (AugmentedRegularSpace R X i₀))
            (augJoinEval R i₀ (q : ℤ) (by omega : i₀ + (q : ℤ) + 1 = (r' : ℤ))
              (regularBoundary R (X ⊕ Y) r' w.val :
                AugmentedRegularSpace R (X ⊕ Y) (r' : ℤ))) = 0 := by
          obtain ⟨y, hy⟩ := hLHS_mem
          rw [← hy, ← LinearMap.comp_apply, LinearMap.lTensor_comp_map, mkQ_comp_subtype,
            TensorProduct.map_zero_right, LinearMap.zero_apply]
        have hsum := congrArg ((PY.augAllowedSubmodule R (q : ℤ)).mkQ.lTensor
          (AugmentedRegularSpace R X i₀))
          (augJoinEval_augBoundary_sum r' w hi₀ (by omega : (-1 : ℤ) ≤ (q : ℤ))
            (by omega : i₀ + (q : ℤ) + 1 = (r' : ℤ)))
        rw [hLHS_zero, map_sum] at hsum
        have hsum_eq :
            (∑ m : Fin (r' + 3),
              ((PY.augAllowedSubmodule R (q : ℤ)).mkQ.lTensor (AugmentedRegularSpace R X i₀))
              ((if h1 : joinBidegLeft (r' + 1) m - 1 = i₀ then
                (let hj_eq : joinBidegRight (r' + 1) m = (q : ℤ) := by
                  have := joinBideg_add_eq (r' + 1) m; omega
                ((augCast R X h1).toLinearMap.comp
                  (augBoundary R X (joinBidegLeft (r' + 1) m))).rTensor _
                  ((augCast R Y hj_eq).toLinearMap.lTensor _
                    (augJoinEval R (joinBidegLeft (r' + 1) m) (joinBidegRight (r' + 1) m)
                      (joinBideg_add_eq (r' + 1) m) w.val)))
              else 0) +
              (joinBidegLeft (r' + 1) m + 1).negOnePow •
                (if h2 : joinBidegLeft (r' + 1) m = i₀ then
                  (let hj_eq : joinBidegRight (r' + 1) m - 1 = (q : ℤ) := by
                    have := joinBideg_add_eq (r' + 1) m; omega
                  ((augCast R Y hj_eq).toLinearMap.comp
                    (augBoundary R Y (joinBidegRight (r' + 1) m))).lTensor _
                    ((augCast R X h2).toLinearMap.rTensor _
                      (augJoinEval R (joinBidegLeft (r' + 1) m) (joinBidegRight (r' + 1) m)
                        (joinBideg_add_eq (r' + 1) m) w.val)))
                else 0))) =
            (i₀ + 1).negOnePow •
              ((PY.augAllowedSubmodule R (q : ℤ)).mkQ.lTensor (AugmentedRegularSpace R X i₀))
                (((augCast R Y hj₀_prev).toLinearMap.comp (augBoundary R Y j₀)).lTensor
                  (AugmentedRegularSpace R X i₀)
                  (augJoinEval R i₀ j₀ (joinBideg_add_eq (r' + 1) m₀) w.val)) := by
          rw [Finset.sum_congr rfl fun m _ ↦ map_add _ _ _, Finset.sum_add_distrib]
          refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
          · refine Finset.sum_eq_zero fun m _ ↦ ?_
            by_cases h1 : joinBidegLeft (r' + 1) m - 1 = i₀
            · rw [dite_eq_left h1]
              obtain ⟨ym, hym⟩ := augJoinEval_mem_range_allowedSubmodule PX PY R (r' + 1) m hwA
              rw [hweq] at hym
              dsimp only
              rw [← hym]
              have hcomp :
                  ((PY.augAllowedSubmodule R (q : ℤ)).mkQ.lTensor
                      (AugmentedRegularSpace R X i₀)).comp
                    ((((augCast R X h1).toLinearMap.comp
                        (augBoundary R X (joinBidegLeft (r' + 1) m))).rTensor
                        (AugmentedRegularSpace R Y (q : ℤ))).comp
                      (((augCast R Y
                          (by have := joinBideg_add_eq (r' + 1) m; omega :
                            joinBidegRight (r' + 1) m = (q : ℤ))).toLinearMap.lTensor
                          (AugmentedRegularSpace R X (joinBidegLeft (r' + 1) m))).comp
                        (TensorProduct.map
                          (PX.augAllowedSubmodule R (joinBidegLeft (r' + 1) m)).subtype
                          (PY.augAllowedSubmodule R (joinBidegRight (r' + 1) m)).subtype))) =
                    0 := by
                apply TensorProduct.ext'; intro a b
                simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
                  LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
                  Submodule.mkQ_apply, LinearMap.zero_apply]
                rw [(Submodule.Quotient.mk_eq_zero _).mpr
                    ((augCast_mem_augAllowedSubmodule_iff _).mpr b.property),
                  TensorProduct.tmul_zero]
              have hzero := LinearMap.congr_fun hcomp ym
              simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hzero
              exact hzero
            · rw [dite_eq_right h1, map_zero]
          · rw [Finset.sum_eq_single m₀]
            · have hm0 : joinBidegLeft (r' + 1) m₀ = i₀ := rfl
              rw [dite_eq_left hm0]
              dsimp only
              have h_id : ((augCast R X hm0).toLinearMap.rTensor
                  (AugmentedRegularSpace R Y (joinBidegRight (r' + 1) m₀)))
                  (augJoinEval R (joinBidegLeft (r' + 1) m₀) (joinBidegRight (r' + 1) m₀)
                    (joinBideg_add_eq (r' + 1) m₀) w.val) =
                  augJoinEval R i₀ j₀ (joinBideg_add_eq (r' + 1) m₀) w.val := by
                rw [augCast_rfl, LinearEquiv.refl_toLinearMap, LinearMap.rTensor_id,
                  LinearMap.id_apply]
              rw [h_id]
              rcases Int.units_eq_one_or (i₀ + 1).negOnePow with hu | hu
              · rw [hu, one_smul, one_smul]
              · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul, map_neg]
            · intro m _ hm
              have hne : joinBidegLeft (r' + 1) m ≠ i₀ := fun heq ↦
                hm (joinBidegLeft_injective (r' + 1) heq)
              rw [dite_eq_right hne, smul_zero, map_zero]
            · intro hm₀; exact absurd (Finset.mem_univ m₀) hm₀
        rw [hsum_eq] at hsum
        have hunit :
            ((PY.augAllowedSubmodule R (q : ℤ)).mkQ.lTensor (AugmentedRegularSpace R X i₀))
              (((augCast R Y hj₀_prev).toLinearMap.comp (augBoundary R Y j₀)).lTensor
                (AugmentedRegularSpace R X i₀)
                (augJoinEval R i₀ j₀ (joinBideg_add_eq (r' + 1) m₀) w.val)) = 0 := by
          rcases Int.units_eq_one_or (i₀ + 1).negOnePow with hu | hu
          · rw [hu, one_smul] at hsum; exact hsum.symm
          · rw [hu, Units.neg_smul, one_smul] at hsum; exact neg_eq_zero.mp hsum.symm
        have hfY_lift :
            ((PX.augInvariantSubmodule R i₀).subtype.rTensor _)
              (fY.lTensor (PX.augInvariantSubmodule R i₀) z1) = 0 := by
          have hcomp :
              ((PX.augInvariantSubmodule R i₀).subtype.rTensor _).comp
                (fY.lTensor (PX.augInvariantSubmodule R i₀)) =
              ((PY.augAllowedSubmodule R (q : ℤ)).mkQ.lTensor (AugmentedRegularSpace R X i₀)).comp
                ((((augCast R Y hj₀_prev).toLinearMap.comp (augBoundary R Y j₀)).lTensor
                    (AugmentedRegularSpace R X i₀)).comp
                  (TensorProduct.map (PX.augInvariantSubmodule R i₀).subtype
                    (PY.augAllowedSubmodule R j₀).subtype)) :=
            TensorProduct.ext' fun _ _ ↦ rfl
          have heval := LinearMap.congr_fun hcomp z1
          simp only [LinearMap.comp_apply] at heval
          rw [heval, hzA']
          exact hunit
        have hfY0 : fY.lTensor (PX.augInvariantSubmodule R i₀) z1 = 0 :=
          rTensor_injective_of_field Subtype.coe_injective (hfY_lift.trans (map_zero _).symm)
        obtain ⟨w2, hw2⟩ := mem_range_lTensor_subtype_of_lTensor_eq_zero fY z1 hfY0
        let ψ : LinearMap.ker fY →ₗ[R] PY.augInvariantSubmodule R j₀ :=
          { toFun := fun v ↦ ⟨v.val.val, hker v⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        refine ⟨ψ.lTensor _ w2, ?_⟩
        rw [← LinearMap.lTensor_comp_apply]
        have hcomp : (Submodule.inclusion
            (PY.augInvariantSubmodule_le_augAllowedSubmodule R j₀)).comp ψ =
            (LinearMap.ker fY).subtype := by ext v; rfl
        rw [hcomp, hw2]
  obtain ⟨z2, hz2_eq⟩ := hz2
  refine ⟨z2, ?_⟩
  rw [← hzA', ← hz2_eq, ← LinearMap.comp_apply, LinearMap.map_comp_lTensor]; rfl

private theorem augJoinEval_bideg_mem_range_invariantSubmodule (PX : PathComplex X)
    (PY : PathComplex Y) {R : Type w} [Field R] (r : ℕ) (m₀ : Fin (r + 2))
    (w : (PX.join PY).augInvariantSubmodule R (r : ℤ)) :
    augJoinEval R ((m₀.val : ℤ) - 1) ((r : ℤ) - (m₀.val : ℤ))
        (by omega : ((m₀.val : ℤ) - 1) + ((r : ℤ) - (m₀.val : ℤ)) + 1 = (r : ℤ)) w.val ∈
      LinearMap.range (TensorProduct.map
        (PX.augInvariantSubmodule R ((m₀.val : ℤ) - 1)).subtype
        (PY.augInvariantSubmodule R ((r : ℤ) - (m₀.val : ℤ))).subtype) :=
  augJoinEval_mem_range_invariantSubmodule PX PY r m₀ w

private noncomputable def augInvariantNatCast {V : Type*} (P : PathComplex V) (R : Type w)
    [CommRing R] {i : ℤ} {r : ℕ} (h : i = (r : ℤ)) :
    P.augInvariantSubmodule R i →ₗ[R] P.invariantSubmodule R r where
  toFun v := ⟨(augOfRegular R V r).symm (P.augInvariantCast R h v).val, by
    let z : AugmentedRegularSpace R V (r : ℤ) := (P.augInvariantCast R h v).val
    have hz : z ∈ P.augInvariantSubmodule R (r : ℤ) := (P.augInvariantCast R h v).property
    rw [P.augInvariantSubmodule_ofNat R r] at hz
    have hy : (augOfRegular R V r).symm z = z := by
      have h1 := (augOfRegular R V r).apply_symm_apply z
      rwa [augOfRegular_eq] at h1
    exact hy ▸ hz⟩
  map_add' _ _ := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  map_smul' _ _ := Subtype.ext (by simp only [SetLike.val_smul, map_smul, RingHom.id_apply])

private noncomputable def augInvariantNatEquiv {V : Type*} (P : PathComplex V) (R : Type w)
    [CommRing R] (r : ℕ) : P.augInvariantSubmodule R (r : ℤ) ≃ₗ[R] P.invariantSubmodule R r where
  toFun v := ⟨(augOfRegular R V r).symm v.val, by
    let z : AugmentedRegularSpace R V (r : ℤ) := v.val
    have hz : z ∈ P.augInvariantSubmodule R (r : ℤ) := v.property
    rw [P.augInvariantSubmodule_ofNat R r] at hz
    have hy : (augOfRegular R V r).symm z = z := by
      have h1 := (augOfRegular R V r).apply_symm_apply z
      rwa [augOfRegular_eq] at h1
    exact hy ▸ hz⟩
  invFun w := ⟨augOfRegular R V r w.val, by
    rw [P.augInvariantSubmodule_ofNat R r, augOfRegular_eq]
    exact w.property⟩
  map_add' _ _ := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  map_smul' _ _ := Subtype.ext (by simp only [SetLike.val_smul, map_smul, RingHom.id_apply])
  left_inv v := Subtype.ext ((augOfRegular R V r).apply_symm_apply v.val)
  right_inv w := Subtype.ext ((augOfRegular R V r).symm_apply_apply w.val)

/-- Sum map assembling bidegree tensor summands `(m - 1, r - m)` into
`(PX.join PY).invariantSubmodule R r`. -/
noncomputable def joinCrossSum (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [CommRing R] (r : ℕ) :
    (∀ m : Fin (r + 2),
      PX.augInvariantSubmodule R ((m.val : ℤ) - 1) ⊗[R]
        PY.augInvariantSubmodule R ((r : ℤ) - (m.val : ℤ))) →ₗ[R]
      (PX.join PY).invariantSubmodule R r where
  toFun f := ∑ m : Fin (r + 2), augInvariantNatCast (PX.join PY) R
    (by omega : ((m.val : ℤ) - 1) + ((r : ℤ) - (m.val : ℤ)) + 1 = (r : ℤ))
    (TensorProduct.lift (augInvariantJoin PX PY R ((m.val : ℤ) - 1) ((r : ℤ) - (m.val : ℤ))) (f m))
  map_add' f g := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]

theorem joinCrossSum_apply (PX : PathComplex X) (PY : PathComplex Y) (R : Type w) [CommRing R]
    (r : ℕ)
    (f : ∀ m : Fin (r + 2),
      PX.augInvariantSubmodule R ((m.val : ℤ) - 1) ⊗[R]
        PY.augInvariantSubmodule R ((r : ℤ) - (m.val : ℤ))) :
    (joinCrossSum PX PY R r f : RegularPathSpace R (X ⊕ Y) r) =
      (augOfRegular R (X ⊕ Y) r).symm
        (∑ m : Fin (r + 2), (((PX.join PY).augInvariantCast R
          (by omega : ((m.val : ℤ) - 1) + ((r : ℤ) - (m.val : ℤ)) + 1 = (r : ℤ))
          (TensorProduct.lift (augInvariantJoin PX PY R ((m.val : ℤ) - 1) ((r : ℤ) - (m.val : ℤ)))
            (f m)) : (PX.join PY).augInvariantSubmodule R (r : ℤ)) :
          AugmentedRegularSpace R (X ⊕ Y) (r : ℤ))) := by
  have h1 : (joinCrossSum PX PY R r f : RegularPathSpace R (X ⊕ Y) r) =
      ∑ m : Fin (r + 2), (augOfRegular R (X ⊕ Y) r).symm
        (((PX.join PY).augInvariantCast R
          (by omega : ((m.val : ℤ) - 1) + ((r : ℤ) - (m.val : ℤ)) + 1 = (r : ℤ))
          (TensorProduct.lift (augInvariantJoin PX PY R ((m.val : ℤ) - 1) ((r : ℤ) - (m.val : ℤ)))
            (f m)) : (PX.join PY).augInvariantSubmodule R (r : ℤ)) :
          AugmentedRegularSpace R (X ⊕ Y) (r : ℤ)) := by
    change ((∑ m : Fin (r + 2), augInvariantNatCast (PX.join PY) R
      (by omega : ((m.val : ℤ) - 1) + ((r : ℤ) - (m.val : ℤ)) + 1 = (r : ℤ))
      (TensorProduct.lift (augInvariantJoin PX PY R ((m.val : ℤ) - 1) ((r : ℤ) - (m.val : ℤ)))
        (f m)) : (PX.join PY).invariantSubmodule R r) : RegularPathSpace R (X ⊕ Y) r) = _
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [augInvariantNatCast]
  rw [h1, map_sum]

@[simp] theorem joinCrossSum_single (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [CommRing R] (r : ℕ) (m₀ : Fin (r + 2))
    (z : PX.augInvariantSubmodule R ((m₀.val : ℤ) - 1) ⊗[R]
      PY.augInvariantSubmodule R ((r : ℤ) - (m₀.val : ℤ))) :
    (joinCrossSum PX PY R r (Pi.single m₀ z) : RegularPathSpace R (X ⊕ Y) r) =
      (augOfRegular R (X ⊕ Y) r).symm
        (((PX.join PY).augInvariantCast R
          (by omega : ((m₀.val : ℤ) - 1) + ((r : ℤ) - (m₀.val : ℤ)) + 1 = (r : ℤ))
          (TensorProduct.lift (augInvariantJoin PX PY R ((m₀.val : ℤ) - 1) ((r : ℤ) - (m₀.val : ℤ)))
            z) : (PX.join PY).augInvariantSubmodule R (r : ℤ)) :
          AugmentedRegularSpace R (X ⊕ Y) (r : ℤ)) := by
  rw [joinCrossSum_apply]
  congr 1
  rw [Finset.sum_eq_single m₀]
  · simp [Pi.single_eq_same]
  · intro m _ hm
    rw [Pi.single_eq_of_ne hm, map_zero, map_zero, Submodule.coe_zero]
  · intro hm₀; exact absurd (Finset.mem_univ m₀) hm₀

private theorem coe_tensorLift_augInvariantJoin {PX : PathComplex X} {PY : PathComplex Y}
    {R : Type w} [CommRing R] {i j : ℤ}
    (z : PX.augInvariantSubmodule R i ⊗[R] PY.augInvariantSubmodule R j) :
    ((TensorProduct.lift (augInvariantJoin PX PY R i j) z :
        (PX.join PY).augInvariantSubmodule R (i + j + 1)) :
      AugmentedRegularSpace R (X ⊕ Y) (i + j + 1)) =
      TensorProduct.lift (joinPath R i j)
        (TensorProduct.map (PX.augInvariantSubmodule R i).subtype
          (PY.augInvariantSubmodule R j).subtype z) := by
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    rw [TensorProduct.lift.tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      augInvariantJoin_coe]; rfl
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]

/-- Over a field `R`, `joinCrossSum PX PY R r` is bijective. -/
theorem joinCrossSum_bijective (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [Field R] (r : ℕ) : Function.Bijective (joinCrossSum PX PY R r) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun f hf ↦ ?_, fun w ↦ ?_⟩
  · ext m₀
    have hf_val : (joinCrossSum PX PY R r f : RegularPathSpace R (X ⊕ Y) r) = 0 :=
      congrArg Subtype.val hf
    rw [joinCrossSum_apply] at hf_val
    have hf_aug : (∑ m : Fin (r + 2), (((PX.join PY).augInvariantCast R
        (by omega : ((m.val : ℤ) - 1) + ((r : ℤ) - (m.val : ℤ)) + 1 = (r : ℤ))
        (TensorProduct.lift (augInvariantJoin PX PY R ((m.val : ℤ) - 1) ((r : ℤ) - (m.val : ℤ)))
          (f m)) : (PX.join PY).augInvariantSubmodule R (r : ℤ)) :
        AugmentedRegularSpace R (X ⊕ Y) (r : ℤ))) = 0 := by
      have h1 := congrArg (augOfRegular R (X ⊕ Y) r) hf_val
      rwa [(augOfRegular R (X ⊕ Y) r).apply_symm_apply, map_zero] at h1
    have heval := congrArg (augJoinEval R ((m₀.val : ℤ) - 1) ((r : ℤ) - (m₀.val : ℤ))
      (by omega : ((m₀.val : ℤ) - 1) + ((r : ℤ) - (m₀.val : ℤ)) + 1 = (r : ℤ))) hf_aug
    rw [map_zero, map_sum] at heval
    have hsum :
        (∑ m : Fin (r + 2),
          augJoinEval R ((m₀.val : ℤ) - 1) ((r : ℤ) - (m₀.val : ℤ))
            (by omega : ((m₀.val : ℤ) - 1) + ((r : ℤ) - (m₀.val : ℤ)) + 1 = (r : ℤ))
            (((PX.join PY).augInvariantCast R
              (by omega : ((m.val : ℤ) - 1) + ((r : ℤ) - (m.val : ℤ)) + 1 = (r : ℤ))
              (TensorProduct.lift
                (augInvariantJoin PX PY R ((m.val : ℤ) - 1) ((r : ℤ) - (m.val : ℤ)))
                (f m)) : (PX.join PY).augInvariantSubmodule R (r : ℤ)) :
              AugmentedRegularSpace R (X ⊕ Y) (r : ℤ))) =
          TensorProduct.map (PX.augInvariantSubmodule R ((m₀.val : ℤ) - 1)).subtype
            (PY.augInvariantSubmodule R ((r : ℤ) - (m₀.val : ℤ))).subtype (f m₀) := by
      rw [Finset.sum_eq_single m₀]
      · rw [PathComplex.augInvariantCast_coe, coe_tensorLift_augInvariantJoin]
        generalize TensorProduct.map (PX.augInvariantSubmodule R ((m₀.val : ℤ) - 1)).subtype
          (PY.augInvariantSubmodule R ((r : ℤ) - (m₀.val : ℤ))).subtype (f m₀) = z
        induction z using TensorProduct.inductionOn with
        | tmul u v =>
          rw [TensorProduct.lift.tmul, augJoinEval_joinPath_eq R
            (by omega : -1 ≤ (m₀.val : ℤ) - 1)
            (by have := m₀.isLt; omega : -1 ≤ (r : ℤ) - (m₀.val : ℤ))]
        | add _ _ hx hy => simp only [map_add, hx, hy]
      · intro m _ hm
        rw [PathComplex.augInvariantCast_coe, coe_tensorLift_augInvariantJoin]
        generalize TensorProduct.map (PX.augInvariantSubmodule R ((m.val : ℤ) - 1)).subtype
          (PY.augInvariantSubmodule R ((r : ℤ) - (m.val : ℤ))).subtype (f m) = z
        induction z using TensorProduct.inductionOn with
        | tmul u v =>
          rw [TensorProduct.lift.tmul, augJoinEval_joinPath_of_ne R
            (by omega : ((m₀.val : ℤ) - 1) + ((r : ℤ) - (m₀.val : ℤ)) + 1 = (r : ℤ))
            (by omega : ((m.val : ℤ) - 1) + ((r : ℤ) - (m.val : ℤ)) + 1 = (r : ℤ))
            (fun heq ↦ hm (Fin.ext (by omega)))]
        | add _ _ hx hy => simp only [map_add, hx, hy, add_zero]
      · intro hm₀; exact absurd (Finset.mem_univ m₀) hm₀
    rw [hsum] at heval
    have hinj : Function.Injective (TensorProduct.map
        (PX.augInvariantSubmodule R ((m₀.val : ℤ) - 1)).subtype
        (PY.augInvariantSubmodule R ((r : ℤ) - (m₀.val : ℤ))).subtype) := by
      rw [← LinearMap.rTensor_comp_lTensor]
      exact (rTensor_injective_of_field Subtype.val_injective).comp
        (lTensor_injective_of_field Subtype.val_injective)
    exact hinj (heval.trans (map_zero _).symm)
  · choose z hz using fun m : Fin (r + 2) ↦
      augJoinEval_bideg_mem_range_invariantSubmodule PX PY r m
        ((augInvariantNatEquiv (PX.join PY) R r).symm w)
    refine ⟨z, Subtype.ext ?_⟩
    rw [joinCrossSum_apply]
    have hsum : (∑ m : Fin (r + 2),
        (((PX.join PY).augInvariantCast R
          (by omega : ((m.val : ℤ) - 1) + ((r : ℤ) - (m.val : ℤ)) + 1 = (r : ℤ))
          (TensorProduct.lift (augInvariantJoin PX PY R ((m.val : ℤ) - 1) ((r : ℤ) - (m.val : ℤ)))
            (z m)) : (PX.join PY).augInvariantSubmodule R (r : ℤ)) :
          AugmentedRegularSpace R (X ⊕ Y) (r : ℤ))) =
        ∑ m : Fin (r + 2), augCast R (X ⊕ Y) (joinBideg_add_eq r m)
          (TensorProduct.lift (joinPath R (joinBidegLeft r m) (joinBidegRight r m))
            (augJoinEval R (joinBidegLeft r m) (joinBidegRight r m)
              (joinBideg_add_eq r m) (augOfRegular R (X ⊕ Y) r w.val))) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [PathComplex.augInvariantCast_coe, coe_tensorLift_augInvariantJoin, hz m]
      rfl
    rw [hsum]
    have hwA : w.val ∈ (PX.join PY).allowedSubmodule R r :=
      (PX.join PY).invariantSubmodule_le_allowedSubmodule R r w.property
    rw [sum_tensorLift_joinPath_augJoinEval_eq PX PY R r hwA,
      (augOfRegular R (X ⊕ Y) r).symm_apply_apply]

/-- Chain-level Künneth isomorphism for `PX.join PY` in nonnegative degree `r : ℕ` over any
field `R`. -/
noncomputable def joinKunnethEquiv (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [Field R] (r : ℕ) :
    (PX.join PY).invariantSubmodule R r ≃ₗ[R]
      (∀ m : Fin (r + 2),
        PX.augInvariantSubmodule R ((m.val : ℤ) - 1) ⊗[R]
          PY.augInvariantSubmodule R ((r : ℤ) - (m.val : ℤ))) :=
  (LinearEquiv.ofBijective (joinCrossSum PX PY R r) (joinCrossSum_bijective PX PY R r)).symm

@[simp] theorem joinKunnethEquiv_symm_apply (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type w) [Field R] (r : ℕ)
    (f : ∀ m : Fin (r + 2),
      PX.augInvariantSubmodule R ((m.val : ℤ) - 1) ⊗[R]
        PY.augInvariantSubmodule R ((r : ℤ) - (m.val : ℤ))) :
    (joinKunnethEquiv PX PY R r).symm f = joinCrossSum PX PY R r f := by
  rfl

theorem joinKunnethEquiv_augInvariantJoin (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type w) [Field R] (r : ℕ) (m₀ : Fin (r + 2))
    (u : PX.augInvariantSubmodule R ((m₀.val : ℤ) - 1))
    (v : PY.augInvariantSubmodule R ((r : ℤ) - (m₀.val : ℤ)))
    (w : (PX.join PY).invariantSubmodule R r)
    (hw : augOfRegular R (X ⊕ Y) r w.val =
      (((PX.join PY).augInvariantCast R
        (by omega : ((m₀.val : ℤ) - 1) + ((r : ℤ) - (m₀.val : ℤ)) + 1 = (r : ℤ))
        (augInvariantJoin PX PY R ((m₀.val : ℤ) - 1) ((r : ℤ) - (m₀.val : ℤ)) u v) :
        (PX.join PY).augInvariantSubmodule R (r : ℤ)) :
        AugmentedRegularSpace R (X ⊕ Y) (r : ℤ))) :
    joinKunnethEquiv PX PY R r w = Pi.single m₀ (u ⊗ₜ[R] v) := by
  apply (joinKunnethEquiv PX PY R r).symm.injective
  rw [(joinKunnethEquiv PX PY R r).symm_apply_apply, joinKunnethEquiv_symm_apply]
  apply Subtype.ext
  rw [joinCrossSum_single, TensorProduct.lift.tmul, ← hw,
    (augOfRegular R (X ⊕ Y) r).symm_apply_apply]

/-- Degree `-1` Künneth isomorphism over any commutative ring `R`:
$\widetilde{\Omega}_{-1}(P_X \ast P_Y; R) \simeq_R
\widetilde{\Omega}_{-1}(P_X; R) \otimes_R \widetilde{\Omega}_{-1}(P_Y; R)$. -/
noncomputable def joinKunnethNegOneEquiv (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [CommRing R] :
    (PX.join PY).augInvariantSubmodule R (-1) ≃ₗ[R]
      PX.augInvariantSubmodule R (-1) ⊗[R] PY.augInvariantSubmodule R (-1) where
  toFun w := w.val (augEmpty (X ⊕ Y)) •
    ((⟨augEmptyElem R X, by
        rw [PathComplex.augInvariantSubmodule_negOne]; exact Submodule.mem_top⟩ :
      PX.augInvariantSubmodule R (-1)) ⊗ₜ[R]
      (⟨augEmptyElem R Y, by
          rw [PathComplex.augInvariantSubmodule_negOne]; exact Submodule.mem_top⟩ :
        PY.augInvariantSubmodule R (-1)))
  invFun z := (PX.join PY).augInvariantCast R (by decide : (-1 : ℤ) + (-1) + 1 = -1)
    (TensorProduct.lift (augInvariantJoin PX PY R (-1) (-1)) z)
  map_add' w₁ w₂ := by simp only [Submodule.coe_add, add_apply, add_smul]
  map_smul' c w := by
    simp only [SetLike.val_smul, smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
  left_inv w := by
    apply Subtype.ext
    rw [PathComplex.augInvariantCast_coe, map_smul, TensorProduct.lift.tmul, SetLike.val_smul,
      augInvariantJoin_coe, joinPath_negOne_negOne, augEmptyElem_apply, augEmptyElem_apply,
      mul_one, one_smul]
    ext e
    rw [eq_augEmpty e, augCast_apply, smul_apply, eq_augEmpty (AugPath.cast _ _),
      augEmptyElem_apply, smul_eq_mul, mul_one]
  right_inv z := by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      have hval : ((augCast R (X ⊕ Y) (by decide : (-1 : ℤ) + (-1) + 1 = -1)
          (joinPath R (-1) (-1) u.val v.val)) (augEmpty (X ⊕ Y))) =
          u.val (augEmpty X) * v.val (augEmpty Y) := by
        rw [joinPath_negOne_negOne, augCast_apply, smul_apply,
          eq_augEmpty (AugPath.cast _ _), augEmptyElem_apply, smul_eq_mul, mul_one]
      have h1 : (((PX.join PY).augInvariantCast R (by decide : (-1 : ℤ) + (-1) + 1 = -1)
          (TensorProduct.lift (augInvariantJoin PX PY R (-1) (-1)) (u ⊗ₜ[R] v))).val
          (augEmpty (X ⊕ Y))) = u.val (augEmpty X) * v.val (augEmpty Y) := by
        rw [TensorProduct.lift.tmul, PathComplex.augInvariantCast_coe, augInvariantJoin_coe]
        exact hval
      have hu_eq : u.val (augEmpty X) •
          (⟨augEmptyElem R X, by
              rw [PathComplex.augInvariantSubmodule_negOne]; exact Submodule.mem_top⟩ :
            PX.augInvariantSubmodule R (-1)) = u := by
        apply Subtype.ext; ext x
        rw [eq_augEmpty x, SetLike.val_smul, smul_apply, augEmptyElem_apply, smul_eq_mul,
          mul_one]
      have hv_eq : v.val (augEmpty Y) •
          (⟨augEmptyElem R Y, by
              rw [PathComplex.augInvariantSubmodule_negOne]; exact Submodule.mem_top⟩ :
            PY.augInvariantSubmodule R (-1)) = v := by
        apply Subtype.ext; ext y
        rw [eq_augEmpty y, SetLike.val_smul, smul_apply, augEmptyElem_apply, smul_eq_mul,
          mul_one]
      dsimp only
      rw [h1, mul_smul, ← TensorProduct.tmul_smul, hv_eq, TensorProduct.smul_tmul', hu_eq]
    | add _ _ hx hy =>
      simp only [map_add, Submodule.coe_add, add_apply, add_smul] at hx hy ⊢
      rw [hx, hy]

theorem joinKunnethNegOneEquiv_symm_tmul (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type w) [CommRing R] (u : PX.augInvariantSubmodule R (-1))
    (v : PY.augInvariantSubmodule R (-1)) :
    (joinKunnethNegOneEquiv PX PY R).symm (u ⊗ₜ[R] v) =
      (PX.join PY).augInvariantCast R (by decide : (-1 : ℤ) + (-1) + 1 = -1)
        (augInvariantJoin PX PY R (-1) (-1) u v) := by
  rfl

theorem joinKunnethNegOneEquiv_augInvariantJoin (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type w) [CommRing R]
    (u : PX.augInvariantSubmodule R (-1)) (v : PY.augInvariantSubmodule R (-1)) :
    joinKunnethNegOneEquiv PX PY R
        ((PX.join PY).augInvariantCast R (by decide : (-1 : ℤ) + (-1) + 1 = -1)
          (augInvariantJoin PX PY R (-1) (-1) u v)) = u ⊗ₜ[R] v := by
  exact (joinKunnethNegOneEquiv PX PY R).apply_symm_apply (u ⊗ₜ[R] v)

private theorem tensorProduct_exists_sum_tmul {R M N : Type*} [CommRing R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (z : M ⊗[R] N) :
    ∃ (n : ℕ) (u : Fin n → M) (v : Fin n → N), z = ∑ t : Fin n, u t ⊗ₜ[R] v t := by
  induction z using TensorProduct.inductionOn with
  | tmul m n => exact ⟨1, fun _ ↦ m, fun _ ↦ n, by simp⟩
  | add x y hx hy =>
    obtain ⟨n₁, u₁, v₁, rfl⟩ := hx
    obtain ⟨n₂, u₂, v₂, rfl⟩ := hy
    refine ⟨n₁ + n₂, Fin.append u₁ u₂, Fin.append v₁ v₂, ?_⟩
    rw [Fin.sum_univ_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- Every invariant `r`-chain (`r : ℕ`) in `PX.join PY` over a field `R` is a finite sum of
`augInvariantJoin` terms across bidegrees `(m - 1, r - m)` for `m : Fin (r + 2)`. -/
theorem exists_sum_augInvariantJoin (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [Field R] (r : ℕ) (w : (PX.join PY).augInvariantSubmodule R (r : ℤ)) :
    ∃ (n : Fin (r + 2) → ℕ)
      (u : ∀ m : Fin (r + 2), Fin (n m) → PX.augInvariantSubmodule R ((m.val : ℤ) - 1))
      (v : ∀ m : Fin (r + 2), Fin (n m) → PY.augInvariantSubmodule R ((r : ℤ) - (m.val : ℤ))),
      w = ∑ m : Fin (r + 2), ∑ t : Fin (n m),
        (PX.join PY).augInvariantCast R
          (by omega : ((m.val : ℤ) - 1) + ((r : ℤ) - (m.val : ℤ)) + 1 = (r : ℤ))
          (augInvariantJoin PX PY R ((m.val : ℤ) - 1) ((r : ℤ) - (m.val : ℤ)) (u m t) (v m t)) := by
  let e := augInvariantNatEquiv (PX.join PY) R r
  let f := joinKunnethEquiv PX PY R r (e w)
  choose n u v hf using fun m : Fin (r + 2) ↦ tensorProduct_exists_sum_tmul (f m)
  dsimp only [f] at hf
  refine ⟨n, u, v, ?_⟩
  have hw : w = e.symm ((joinKunnethEquiv PX PY R r).symm (joinKunnethEquiv PX PY R r (e w))) := by
    rw [(joinKunnethEquiv PX PY R r).symm_apply_apply, e.symm_apply_apply]
  apply Subtype.ext
  have hw1 : w.val = augOfRegular R (X ⊕ Y) r
      (((joinCrossSum PX PY R r (joinKunnethEquiv PX PY R r (e w))) :
        (PX.join PY).invariantSubmodule R r) : RegularPathSpace R (X ⊕ Y) r) := by
    conv_lhs => rw [hw]
    rw [← joinKunnethEquiv_symm_apply]
    rfl
  rw [hw1, joinCrossSum_apply, (augOfRegular R (X ⊕ Y) r).apply_symm_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hf m, map_sum, map_sum]
  simp only [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rfl

private theorem augInvariantJoin_negOne_cast {PX : PathComplex X} {PY : PathComplex Y}
    {R : Type w} [CommRing R] {i j : ℤ} (hi : -1 = i) (hj : -1 = j) (hk : i + j + 1 = -1)
    (u : PX.augInvariantSubmodule R (-1)) (v : PY.augInvariantSubmodule R (-1)) :
    (PX.join PY).augInvariantCast R (by decide : (-1 : ℤ) + (-1) + 1 = -1)
        (augInvariantJoin PX PY R (-1) (-1) u v) =
      (PX.join PY).augInvariantCast R hk
        (augInvariantJoin PX PY R i j (PX.augInvariantCast R hi u)
          (PY.augInvariantCast R hj v)) := by
  subst hi hj
  simp only [PathComplex.augInvariantCast_rfl, LinearEquiv.refl_apply]

/-- Unified `ℤ`-graded join-sum decomposition: over a field `R`, every invariant `k`-chain
(`k : ℤ`) in `PX.join PY` decomposes across bidegrees `((m : ℤ) - 1, k - m)` indexed by
`m : Fin (Int.toNat (k + 2))`. -/
theorem exists_sum_augInvariantJoin_int (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [Field R] (k : ℤ) (w : (PX.join PY).augInvariantSubmodule R k) :
    ∃ (n : Fin (Int.toNat (k + 2)) → ℕ)
      (u : ∀ m : Fin (Int.toNat (k + 2)),
        Fin (n m) → PX.augInvariantSubmodule R ((m.val : ℤ) - 1))
      (v : ∀ m : Fin (Int.toNat (k + 2)),
        Fin (n m) → PY.augInvariantSubmodule R (k - (m.val : ℤ))),
      w = ∑ m : Fin (Int.toNat (k + 2)), ∑ t : Fin (n m),
        (PX.join PY).augInvariantCast R
          (by omega : ((m.val : ℤ) - 1) + (k - (m.val : ℤ)) + 1 = k)
          (augInvariantJoin PX PY R ((m.val : ℤ) - 1) (k - (m.val : ℤ)) (u m t) (v m t)) := by
  rcases int_cases_aug k with ⟨r, rfl⟩ | rfl | hk
  · obtain ⟨n, u, v, hw⟩ := exists_sum_augInvariantJoin PX PY R r w
    have hcard : Int.toNat ((r : ℤ) + 2) = r + 2 := by omega
    refine ⟨fun m ↦ n (m.cast hcard), fun m ↦ u (m.cast hcard), fun m ↦ v (m.cast hcard), ?_⟩
    rw [hw]
    exact (Fintype.sum_equiv (finCongr hcard) _ _ fun m ↦ by rfl).symm
  · obtain ⟨N, u₀, v₀, hN⟩ := tensorProduct_exists_sum_tmul (joinKunnethNegOneEquiv PX PY R w)
    refine ⟨fun _ ↦ N,
      fun m t ↦ PX.augInvariantCast R
        (by have := m.isLt; omega : (-1 : ℤ) = (m.val : ℤ) - 1) (u₀ t),
      fun m t ↦ PY.augInvariantCast R
        (by have := m.isLt; omega : (-1 : ℤ) = (-1 : ℤ) - (m.val : ℤ)) (v₀ t), ?_⟩
    have hw : w = (joinKunnethNegOneEquiv PX PY R).symm (∑ t : Fin N, u₀ t ⊗ₜ[R] v₀ t) := by
      rw [← hN, (joinKunnethNegOneEquiv PX PY R).symm_apply_apply]
    rw [hw, map_sum]
    let m0 : Fin (Int.toNat ((-1 : ℤ) + 2)) := ⟨0, by decide⟩
    rw [Finset.sum_eq_single m0]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [joinKunnethNegOneEquiv_symm_tmul]
      exact augInvariantJoin_negOne_cast _ _ _ (u₀ t) (v₀ t)
    · intro m _ hm
      exfalso; apply hm; exact Fin.ext (by have := m.isLt; omega)
    · intro hm0; exact absurd (Finset.mem_univ m0) hm0
  · have hbot : (PX.join PY).augInvariantSubmodule R k = ⊥ :=
      (PX.join PY).augInvariantSubmodule_eq_bot_of_lt_negOne R hk
    have hsub : Subsingleton ((PX.join PY).augInvariantSubmodule R k) := by
      rw [hbot]; infer_instance
    refine ⟨fun _ ↦ 0, fun m ↦ absurd m.isLt (by omega), fun m ↦ absurd m.isLt (by omega),
      Subsingleton.elim _ _⟩

end FieldKunneth

section RankAndEuler
variable {X : Type u} {Y : Type v}

/-- Dimension formula for $\widetilde{\Omega}_r(P_X \ast P_Y; R)$ over a field `R` and finite
vertex types `X, Y`. -/
theorem finrank_augInvariantSubmodule_join (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [Field R] [Finite X] [Finite Y] (r : ℕ) :
    Module.finrank R ((PX.join PY).augInvariantSubmodule R (r : ℤ)) =
      ∑ m ∈ Finset.range (r + 2),
        Module.finrank R (PX.augInvariantSubmodule R ((m : ℤ) - 1)) *
          Module.finrank R (PY.augInvariantSubmodule R ((r : ℤ) - (m : ℤ))) := by
  rw [(augInvariantNatEquiv (PX.join PY) R r).finrank_eq,
    (joinKunnethEquiv PX PY R r).finrank_eq]
  have : ∀ m : Fin (r + 2), Module.Finite R
      (PX.augInvariantSubmodule R ((m.val : ℤ) - 1) ⊗[R]
        PY.augInvariantSubmodule R ((r : ℤ) - (m.val : ℤ))) :=
    fun _ ↦ Module.Finite.tensorProduct R _ _
  have : ∀ m : Fin (r + 2), Module.Free R
      (PX.augInvariantSubmodule R ((m.val : ℤ) - 1) ⊗[R]
        PY.augInvariantSubmodule R ((r : ℤ) - (m.val : ℤ))) :=
    fun _ ↦ Module.Free.of_divisionRing _ _
  rw [Module.finrank_pi_fintype]
  simp_rw [Module.finrank_tensorProduct]
  exact Fin.sum_univ_eq_sum_range
    (fun m ↦ Module.finrank R (PX.augInvariantSubmodule R ((m : ℤ) - 1)) *
      Module.finrank R (PY.augInvariantSubmodule R ((r : ℤ) - (m : ℤ)))) (r + 2)

private theorem finrank_augInvariantSubmodule_negOne {V : Type*} {R : Type*} [CommRing R]
    [StrongRankCondition R] (P : PathComplex V) :
    Module.finrank R (P.augInvariantSubmodule R (-1)) = 1 := by
  rw [PathComplex.augInvariantSubmodule_negOne, finrank_top]
  let eNeg : AugPath V (-1) ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ augEmpty V, fun x ↦ eq_augEmpty x, fun _ ↦ rfl⟩
  let e : AugmentedRegularSpace R V (-1) ≃ₗ[R] R := (Finsupp.domLCongr eNeg).trans
    ((Finsupp.linearEquivFunOnFinite R R Unit).trans (LinearEquiv.funUnique Unit R R))
  rw [e.finrank_eq, Module.finrank_self]

private theorem finsum_int_eq_sum_Icc {a b : ℤ} {M : Type*} [AddCommMonoid M]
    (f : ℤ → M) (hf : ∀ i : ℤ, i ∉ Finset.Icc a b → f i = 0) :
    (∑ᶠ i : ℤ, f i) = ∑ i ∈ Finset.Icc a b, f i := by
  classical
  have hfin : (Function.support f).Finite :=
    Set.Finite.subset (Finset.finite_toSet (Finset.Icc a b)) fun i hi ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc]
      by_contra hnot
      exact hi (hf i (by simpa [Finset.mem_Icc] using hnot))
  rw [finsum_eq_sum _ hfin]
  refine Finset.sum_subset (fun i hi ↦ ?_) fun i _ hi ↦ ?_
  · rw [Set.Finite.mem_toFinset] at hi
    by_contra hnot
    exact (Function.mem_support.mp hi) (hf i hnot)
  · by_contra h0
    exact hi ((Set.Finite.mem_toFinset hfin).mpr h0)

/-- `ℤ`-graded chain-rank convolution identity for `PX.join PY` over any field `R` and finite
vertex types `X, Y`. -/
theorem finsum_finrank_augmentedChainComplex_join (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type w) [Field R] [Finite X] [Finite Y] (k : ℤ) :
    Module.finrank R (((PX.join PY).augmentedChainComplex R).X k) =
      ∑ᶠ i : ℤ,
        Module.finrank R ((PX.augmentedChainComplex R).X i) *
          Module.finrank R ((PY.augmentedChainComplex R).X (k - i - 1)) := by
  have hfinX : ∀ i : ℤ, i < -1 →
      Module.finrank R ((PX.augmentedChainComplex R).X i) = 0 :=
    fun i hi ↦ let _ := PX.subsingleton_augmentedChainComplex_X_of_lt_negOne R hi
      Module.finrank_zero_of_subsingleton
  have hfinY : ∀ j : ℤ, j < -1 →
      Module.finrank R ((PY.augmentedChainComplex R).X j) = 0 :=
    fun j hj ↦ let _ := PY.subsingleton_augmentedChainComplex_X_of_lt_negOne R hj
      Module.finrank_zero_of_subsingleton
  rcases int_cases_aug k with ⟨r, rfl⟩ | rfl | hk
  · rw [((PX.join PY).augChainComplexXEquiv R (r : ℤ)).finrank_eq,
      finrank_augInvariantSubmodule_join, finsum_int_eq_sum_Icc _ (a := -1) (b := (r : ℤ)) ?_]
    · symm
      refine Finset.sum_bij (fun i _ ↦ (i + 1).toNat) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Icc] at hi
        rw [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ h
        rw [Finset.mem_Icc] at hi₁ hi₂; omega
      · intro m hm
        rw [Finset.mem_range] at hm
        refine ⟨(m : ℤ) - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        rw [Finset.mem_Icc] at hi
        rw [(PX.augChainComplexXEquiv R i).finrank_eq,
          (PY.augChainComplexXEquiv R ((r : ℤ) - i - 1)).finrank_eq,
          show ((i + 1).toNat : ℤ) - 1 = i by omega,
          show (r : ℤ) - ((i + 1).toNat : ℤ) = (r : ℤ) - i - 1 by omega]
    · intro i hi
      rw [Finset.mem_Icc] at hi
      by_cases hlt : i < -1
      · rw [hfinX i hlt, zero_mul]
      · rw [hfinY ((r : ℤ) - i - 1) (by omega), mul_zero]
  · rw [((PX.join PY).augChainComplexXEquiv R (-1)).finrank_eq,
      finrank_augInvariantSubmodule_negOne,
      finsum_eq_single (fun i ↦ Module.finrank R ((PX.augmentedChainComplex R).X i) *
        Module.finrank R ((PY.augmentedChainComplex R).X (-1 - i - 1))) (-1 : ℤ) ?_]
    · rw [(PX.augChainComplexXEquiv R (-1)).finrank_eq,
        (PY.augChainComplexXEquiv R (-1 - (-1) - 1)).finrank_eq,
        show (-1 : ℤ) - (-1) - 1 = -1 by decide,
        finrank_augInvariantSubmodule_negOne, finrank_augInvariantSubmodule_negOne, mul_one]
    · intro i hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · rw [hfinX i hlt, zero_mul]
      · rw [hfinY (-1 - i - 1) (by omega), mul_zero]
  · have hsub : Subsingleton (((PX.join PY).augmentedChainComplex R).X k) :=
      (PX.join PY).subsingleton_augmentedChainComplex_X_of_lt_negOne R hk
    rw [Module.finrank_zero_of_subsingleton, finsum_int_eq_sum_Icc _ (a := 0) (b := -1)]
    · rw [show Finset.Icc (0 : ℤ) (-1) = ∅ by decide, Finset.sum_empty]
    · intro i _
      by_cases hi : i < -1
      · rw [hfinX i hi, zero_mul]
      · rw [hfinY (k - i - 1) (by omega), mul_zero]

/-- If `PX` and `PY` have bounded $\partial$-invariant chains over a field `R`, so does
`PX.join PY`. -/
theorem PathComplex.HasBoundedInvariant.join {PX : PathComplex X} {PY : PathComplex Y}
    {R : Type w} [Field R] (hX : PX.HasBoundedInvariant R)
    (hY : PY.HasBoundedInvariant R) : (PX.join PY).HasBoundedInvariant R := by
  obtain ⟨N₁, hN₁⟩ := (PX.hasBoundedInvariant_iff R).mp hX
  obtain ⟨N₂, hN₂⟩ := (PY.hasBoundedInvariant_iff R).mp hY
  rw [PathComplex.hasBoundedInvariant_iff]
  refine ⟨N₁ + N₂ + 1, fun r hr ↦ ?_⟩
  have hsub : ∀ m : Fin (r + 2),
      Subsingleton (PX.augInvariantSubmodule R ((m.val : ℤ) - 1) ⊗[R]
        PY.augInvariantSubmodule R ((r : ℤ) - (m.val : ℤ))) := by
    intro m
    have hlt : N₁ < ((m.val : ℤ) - 1) ∨ N₂ < ((r : ℤ) - (m.val : ℤ)) := by omega
    rcases hlt with h1 | h2
    · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (m.val : ℤ) - 1)
      have hsub : Subsingleton (PX.augInvariantSubmodule R ((m.val : ℤ) - 1)) := by
        rw [hp, PathComplex.augInvariantSubmodule_ofNat]
        exact hN₁ p (by omega)
      exact ⟨fun x y ↦ by
        have hx : ∀ t : PX.augInvariantSubmodule R ((m.val : ℤ) - 1) ⊗[R]
            PY.augInvariantSubmodule R ((r : ℤ) - (m.val : ℤ)), t = 0 := fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul a _ => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
          | add _ _ ha hb => rw [ha, hb, add_zero]
        rw [hx x, hx y]⟩
    · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (r : ℤ) - (m.val : ℤ))
      have hsub : Subsingleton (PY.augInvariantSubmodule R ((r : ℤ) - (m.val : ℤ))) := by
        rw [hq, PathComplex.augInvariantSubmodule_ofNat]
        exact hN₂ q (by omega)
      exact ⟨fun x y ↦ by
        have hx : ∀ t : PX.augInvariantSubmodule R ((m.val : ℤ) - 1) ⊗[R]
            PY.augInvariantSubmodule R ((r : ℤ) - (m.val : ℤ)), t = 0 := fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul _ b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
          | add _ _ ha hb => rw [ha, hb, add_zero]
        rw [hx x, hx y]⟩
  have hpi : Subsingleton
      (∀ m : Fin (r + 2), PX.augInvariantSubmodule R ((m.val : ℤ) - 1) ⊗[R]
        PY.augInvariantSubmodule R ((r : ℤ) - (m.val : ℤ))) :=
    Pi.instSubsingleton
  exact (joinKunnethEquiv PX PY R r).toEquiv.subsingleton

private theorem finrankSupport_aug_subset_Icc {V : Type*} {P : PathComplex V} {R : Type w}
    [CommRing R] [Nontrivial R] {N : ℕ}
    (hN : ∀ p > N, Subsingleton (P.invariantSubmodule R p)) :
    GradedObject.finrankSupport (P.augmentedChainComplex R).X ⊆
      Finset.Icc (-1 : ℤ) (N : ℤ) := by
  intro i hi
  rw [Finset.mem_coe, Finset.mem_Icc]
  cases i with
  | negSucc k =>
    cases k with
    | zero => exact ⟨le_rfl, by omega⟩
    | succ k' =>
      have : Subsingleton ((P.augmentedChainComplex R).X (Int.negSucc (k' + 1))) :=
        P.subsingleton_augmentedChainComplex_X_of_lt_negOne R (by omega)
      exact absurd Module.finrank_zero_of_subsingleton hi
  | ofNat p =>
    rw [Int.ofNat_eq_natCast]; refine ⟨by omega, ?_⟩
    by_contra hgt
    have : Subsingleton ((P.augmentedChainComplex R).X (Int.ofNat p)) := hN p (by omega)
    exact hi Module.finrank_zero_of_subsingleton

/-- Multiplicative reduced Euler characteristic identity for the join over any field `R`:
$\widetilde{\chi}(P_X \ast P_Y; R) = -\,\widetilde{\chi}(P_X; R)\,\widetilde{\chi}(P_Y; R)$. -/
theorem PathComplex.reducedEulerChar_join (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [Field R] [Finite X] [Finite Y] (hX : PX.HasBoundedInvariant R)
    (hY : PY.HasBoundedInvariant R) :
    (PX.join PY).reducedEulerChar R =
      -(PX.reducedEulerChar R * PY.reducedEulerChar R) := by
  obtain ⟨N₁, hN₁⟩ := (PX.hasBoundedInvariant_iff R).mp hX
  obtain ⟨N₂, hN₂⟩ := (PY.hasBoundedInvariant_iff R).mp hY
  obtain ⟨N, hN⟩ := ((PX.join PY).hasBoundedInvariant_iff R).mp (hX.join hY)
  let M : ℕ := max N (N₁ + N₂ + 1)
  have hNM : ∀ p > M, Subsingleton ((PX.join PY).invariantSubmodule R p) :=
    fun p hp ↦ hN p (lt_of_le_of_lt (le_max_left _ _) hp)
  let S₁ : Finset ℤ := Finset.Icc (-1 : ℤ) (N₁ : ℤ)
  let S₂ : Finset ℤ := Finset.Icc (-1 : ℤ) (N₂ : ℤ)
  let S : Finset ℤ := Finset.Icc (-1 : ℤ) (M : ℤ)
  rw [PathComplex.reducedEulerChar_def, PathComplex.reducedEulerChar_def,
    PathComplex.reducedEulerChar_def,
    HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ S
      (finrankSupport_aug_subset_Icc hNM),
    HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ S₁
      (finrankSupport_aug_subset_Icc hN₁),
    HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ S₂
      (finrankSupport_aug_subset_Icc hN₂)]
  have hX0 : ∀ i : ℤ, i ∉ S₁ → Module.finrank R ((PX.augmentedChainComplex R).X i) = 0 :=
    fun i hi ↦ by
      by_contra hne
      exact hi (finrankSupport_aug_subset_Icc hN₁ hne)
  have hY0 : ∀ j : ℤ, j ∉ S₂ → Module.finrank R ((PY.augmentedChainComplex R).X j) = 0 :=
    fun j hj ↦ by
      by_contra hne
      exact hj (finrankSupport_aug_subset_Icc hN₂ hne)
  have hterm : ∀ k ∈ S,
      (((ComplexShape.down ℤ).χ k : ℤ) *
        (Module.finrank R (((PX.join PY).augmentedChainComplex R).X k) : ℤ)) =
      ∑ i ∈ S₁, ((ComplexShape.down ℤ).χ k : ℤ) *
        ((Module.finrank R ((PX.augmentedChainComplex R).X i) : ℤ) *
          (Module.finrank R ((PY.augmentedChainComplex R).X (k - i - 1)) : ℤ)) := by
    intro k _
    rw [finsum_finrank_augmentedChainComplex_join,
      finsum_int_eq_sum_Icc _ (a := -1) (b := (N₁ : ℤ))]
    · rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_mul]
    · intro i hi; rw [hX0 i hi, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ i ∈ S₁,
      (∑ k ∈ S, ((ComplexShape.down ℤ).χ k : ℤ) *
        ((Module.finrank R ((PX.augmentedChainComplex R).X i) : ℤ) *
          (Module.finrank R ((PY.augmentedChainComplex R).X (k - i - 1)) : ℤ))) =
      -((((ComplexShape.down ℤ).χ i : ℤ) *
          (Module.finrank R ((PX.augmentedChainComplex R).X i) : ℤ)) *
        ∑ j ∈ S₂, ((ComplexShape.down ℤ).χ j : ℤ) *
          (Module.finrank R ((PY.augmentedChainComplex R).X j) : ℤ)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hbij :
        (∑ k ∈ S, ((ComplexShape.down ℤ).χ k : ℤ) *
          ((Module.finrank R ((PX.augmentedChainComplex R).X i) : ℤ) *
            (Module.finrank R ((PY.augmentedChainComplex R).X (k - i - 1)) : ℤ))) =
        ∑ j ∈ S₂, ((ComplexShape.down ℤ).χ (i + j + 1) : ℤ) *
          ((Module.finrank R ((PX.augmentedChainComplex R).X i) : ℤ) *
            (Module.finrank R ((PY.augmentedChainComplex R).X j) : ℤ)) := by
      refine Finset.sum_bij_ne_zero (fun k _ _ ↦ k - i - 1) ?_ ?_ ?_ ?_
      · intro k _ hnz
        by_contra hj
        rw [hY0 (k - i - 1) hj, Nat.cast_zero, mul_zero, mul_zero] at hnz
        exact hnz rfl
      · intro k₁ _ _ k₂ _ _ h; omega
      · intro j hj _
        rw [Finset.mem_Icc] at hj
        refine ⟨i + j + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_, by omega⟩
        · have : (N₁ : ℤ) + (N₂ : ℤ) + 1 ≤ (M : ℤ) := by
            have := le_max_right N (N₁ + N₂ + 1); omega
          omega
        · intro h0
          rw [show i + j + 1 - i - 1 = j by omega] at h0
          contradiction
      · intro k _ _
        rw [show i + (k - i - 1) + 1 = k by omega]
    rw [hbij, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hχ : ((ComplexShape.down ℤ).χ (i + j + 1) : ℤ) =
        -(((ComplexShape.down ℤ).χ i : ℤ) * ((ComplexShape.down ℤ).χ j : ℤ)) := by
      change (((i + j + 1).negOnePow : ℤˣ) : ℤ) =
        -((((i.negOnePow : ℤˣ) : ℤ) * ((j.negOnePow : ℤˣ) : ℤ)))
      rw [Int.negOnePow_add, Int.negOnePow_add]
      simp
    rw [hχ]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_neg_distrib, ← Finset.sum_mul]

end RankAndEuler
end PathHomology
