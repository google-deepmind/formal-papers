module

public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveMem
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveHNN
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveAmalgProd
public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.Main
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Computability.RE

import PaperLib.Computability.EffectiveAlgebra.Basic
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Extension
import Mathlib.Computability.Primrec.List
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Effective Normal Forms in `HigmanBase` and Binary-Doubling Ascending HNN Extensions
Base groups `HigmanBase m` (re-exporting `HigmanEmbedding.HigmanBase m`), semidirect-product
normal form `FreeGroup (Fin m → ℤ) ⋊ Multiplicative (Fin m → ℤ)`, free-group product splitting,
general ascending HNN normal forms, binary-doubling box HNNs (`doubleHNN`), coordinate-box
witnesses (`exists_strongBenign_box`), and word-scaling HNNs (`wordScaleHNN`).
All proofs use only standard Lean axioms.
-/

public section
open scoped Monoid.Coprod Pointwise
namespace PaperLib.ClaphamEmbedding
/-! ### 1. Free-Group Subgroup Membership and Product Splitting -/
section FreeGroupSplitting
private lemma set_mul_bot_eq {G : Type*} [Group G] (S : Set G) :
    S * ((⊥ : Subgroup G) : Set G) = S := by ext; simp
private lemma bot_mul_set_eq {G : Type*} [Group G] (S : Set G) :
    ((⊥ : Subgroup G) : Set G) * S = S := by ext; simp
private lemma computablePred_comap {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β}
    {P : β → Prop} {Q : α → Prop} (hf : Computable f) (hP : ComputablePred P)
    (h : ∀ a, P (f a) ↔ Q a) : ComputablePred Q :=
  (ComputablePred.computable_of_manyOneReducible ⟨f, hf, fun _ ↦ Iff.rfl⟩ hP).of_eq h
/-- Applying `FreeGroup.map f` for an injective function `f` maps `toWord` letter-by-letter. -/
theorem freeGroup_toWord_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : FreeGroup α) :
    (FreeGroup.map f w).toWord = w.toWord.map fun p ↦ (f p.1, p.2) := by
  have hred : FreeGroup.IsReduced (w.toWord.map fun p ↦ (f p.1, p.2)) :=
    List.isChain_map_of_isChain (R := fun a b : α × Bool ↦ a.1 = b.1 → a.2 = b.2)
      (S := fun a b : β × Bool ↦ a.1 = b.1 → a.2 = b.2) (fun p ↦ (f p.1, p.2))
      (fun _ _ hab heq ↦ hab (hf heq)) FreeGroup.isReduced_toWord
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w), FreeGroup.map.mk]
  rw [FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hred]
/-- Membership in `Subgroup.closure (FreeGroup.of '' X)` holds iff every letter of `w.toWord` lies
in `X`. -/
theorem freeGroup_mem_closure_of_image_iff {α : Type*} [DecidableEq α] {X : Set α}
    {w : FreeGroup α} :
    w ∈ Subgroup.closure (FreeGroup.of '' X) ↔ ∀ p ∈ w.toWord, p.1 ∈ X :=
  FreeGroup.mem_closure_image_of_iff
/-- **Free-group product splitting lemma**: `w ∈ F(X) * F(Y)` iff `w.toWord` splits into an
`X`-prefix and a `Y`-suffix. -/
theorem freeGroup_mem_mul_closure_of_image_iff {α : Type*} [DecidableEq α] {X Y : Set α}
    {w : FreeGroup α} :
    w ∈ (Subgroup.closure (FreeGroup.of '' X) : Set (FreeGroup α)) *
        (Subgroup.closure (FreeGroup.of '' Y) : Set (FreeGroup α)) ↔
      ∃ k ≤ w.toWord.length,
        (∀ p ∈ w.toWord.take k, p.1 ∈ X) ∧ (∀ p ∈ w.toWord.drop k, p.1 ∈ Y) := by
  refine ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ?_, fun ⟨k, _, hX, hY⟩ ↦ ?_⟩
  · obtain ⟨P, Q, R, huw, hvw, hww⟩ :=
      FreeGroup.IsReduced.exists_eq_append_of_mk_mul_mk_eq_mk
        FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
        (by simpa [FreeGroup.mk_toWord] using huv)
    rw [hww]
    exact ⟨P.length, by simp,
      fun p hp ↦ FreeGroup.mem_closure_image_of_iff.mp hu p
        (huw ▸ List.mem_append_left R (by rwa [List.take_left] at hp)),
      fun p hp ↦ FreeGroup.mem_closure_image_of_iff.mp hv p
        (hvw ▸ List.mem_append_right _ (by rwa [List.drop_left] at hp))⟩
  · have hred := FreeGroup.isReduced_toWord (x := w)
    rw [← List.take_append_drop k w.toWord] at hred
    have hrt := (List.isChain_append.mp hred).1
    have hrd := (List.isChain_append.mp hred).2.1
    refine ⟨FreeGroup.mk (w.toWord.take k), FreeGroup.mem_closure_image_of_iff.mpr (by
        rwa [FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hrt]),
      FreeGroup.mk (w.toWord.drop k), FreeGroup.mem_closure_image_of_iff.mpr (by
        rwa [FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hrd]), ?_⟩
    change FreeGroup.mk (w.toWord.take k ++ w.toWord.drop k) = w
    rw [List.take_append_drop, FreeGroup.mk_toWord]
private def splitWordBool {α : Type*} (bX bY : α → Bool) (l : List (α × Bool)) : Bool :=
  (l.reverse.foldl
    (fun st p ↦ let allY := bY p.1 && st.1; (allY, (bX p.1 && st.2) || allY)) (true, true)).2
private lemma splitWordBool_foldl_spec {α : Type*} (bX bY : α → Bool) (l : List (α × Bool)) :
    let res := l.reverse.foldl
      (fun st p ↦ let allY := bY p.1 && st.1; (allY, (bX p.1 && st.2) || allY)) (true, true)
    (res.1 = true ↔ ∀ p ∈ l, bY p.1 = true) ∧
    (res.2 = true ↔ ∃ k ≤ l.length,
      (∀ p ∈ l.take k, bX p.1 = true) ∧ (∀ p ∈ l.drop k, bY p.1 = true)) := by
  induction l with
  | nil => exact ⟨by simp, ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ rfl⟩⟩
  | cons p t ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases ih with ⟨ih1, ih2⟩
    refine ⟨by simp only [Bool.and_eq_true, ih1, List.mem_cons, forall_eq_or_imp], ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, ih1, ih2]
    refine ⟨?_, fun ⟨k, hk, htk, hdk⟩ ↦ ?_⟩
    · rintro (⟨hX, k, hk, htk, hdk⟩ | ⟨hYp, hYt⟩)
      · exact ⟨k + 1, Nat.succ_le_succ hk,
          fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ hX) (htk q), by simpa using hdk⟩
      · exact ⟨0, Nat.zero_le _, by simp, fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ hYp) (hYt q)⟩
    · cases k with
      | zero => exact Or.inr ⟨hdk p (List.mem_cons_self ..),
          fun q hq ↦ hdk q (List.mem_cons_of_mem _ hq)⟩
      | succ k' => exact Or.inl ⟨htk p (List.mem_cons_self ..), k', Nat.le_of_succ_le_succ hk,
          fun q hq ↦ htk q (List.mem_cons_of_mem _ hq), by simpa using hdk⟩
/-- Parametric computability of the product of two generator-subset subgroups in `FreeGroup α`. -/
theorem computablePred_freeGroup_mul_closure_of_image_param {α β : Type*}
    [Primcodable α] [Primcodable β] {X Y : β → Set α}
    (hX : ComputablePred fun p : β × α ↦ p.2 ∈ X p.1)
    (hY : ComputablePred fun p : β × α ↦ p.2 ∈ Y p.1) :
    ComputablePred fun p : β × FreeGroup α ↦
      p.2 ∈ (Subgroup.closure (FreeGroup.of '' X p.1) : Set (FreeGroup α)) *
        (Subgroup.closure (FreeGroup.of '' Y p.1) : Set (FreeGroup α)) := by
  classical
  let bX : β × α → Bool := fun p ↦ decide (p.2 ∈ X p.1)
  let bY : β × α → Bool := fun p ↦ decide (p.2 ∈ Y p.1)
  have hbX := computablePred_iff_computable_decide.mp hX
  have hbY := computablePred_iff_computable_decide.mp hY
  let step : (β × FreeGroup α) → (Bool × Bool) × (α × Bool) → Bool × Bool :=
    fun a q ↦ let allY := bY (a.1, q.2.1) && q.1.1; (allY, (bX (a.1, q.2.1) && q.1.2) || allY)
  have hstep : Computable₂ step := by
    let P := (β × FreeGroup α) × ((Bool × Bool) × (α × Bool))
    have hba : Computable fun x : P ↦ (x.1.1, x.2.2.1) :=
      (Computable.fst.comp Computable.fst).pair
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
    have hallY : Computable fun x : P ↦ bY (x.1.1, x.2.2.1) && x.2.1.1 :=
      (Computable.cond (hbY.comp hba) (Computable.fst.comp (Computable.fst.comp Computable.snd))
        (Computable.const false)).of_eq fun x ↦ by
        cases h : decide (x.2.2.1 ∈ Y x.1.1) <;> simp [bY, h]
    have hok : Computable fun x : P ↦ bX (x.1.1, x.2.2.1) && x.2.1.2 :=
      (Computable.cond (hbX.comp hba) (Computable.snd.comp (Computable.fst.comp Computable.snd))
        (Computable.const false)).of_eq fun x ↦ by
        cases h : decide (x.2.2.1 ∈ X x.1.1) <;> simp [bX, h]
    exact hallY.pair ((Computable.cond hok (Computable.const true) hallY).of_eq fun x ↦ by
      cases h : (bX (x.1.1, x.2.2.1) && x.2.1.2) <;> simp)
  have hfold : Computable fun p : β × FreeGroup α ↦
      splitWordBool (fun a ↦ bX (p.1, a)) (fun a ↦ bY (p.1, a)) p.2.primToWord :=
    Computable.snd.comp <| Computable.list_foldl
      (Computable.list_reverse.comp (FreeGroup.computable_primToWord.comp Computable.snd))
      (Computable.const (true, true)) hstep
  refine (hfold.computablePred_eq (Computable.const true)).of_eq fun p ↦ ?_
  rw [freeGroup_mem_mul_closure_of_image_iff, ← FreeGroup.primToWord_eq_toWord]
  simpa [splitWordBool, bX, bY] using
    (splitWordBool_foldl_spec (fun a ↦ bX (p.1, a)) (fun a ↦ bY (p.1, a)) p.2.primToWord).2
/-- Computability of membership in `closure (of '' X) * closure (of '' Y)` in `FreeGroup α`. -/
theorem computablePred_freeGroup_mul_closure_of_image {α : Type*} [Primcodable α] {X Y : Set α}
    (hX : ComputablePred (· ∈ X)) (hY : ComputablePred (· ∈ Y)) :
    ComputablePred fun w : FreeGroup α ↦
      w ∈ (Subgroup.closure (FreeGroup.of '' X) : Set (FreeGroup α)) *
        (Subgroup.closure (FreeGroup.of '' Y) : Set (FreeGroup α)) :=
  computablePred_comap ((Computable.const ()).pair Computable.id)
    (computablePred_freeGroup_mul_closure_of_image_param (X := fun _ : Unit ↦ X)
      (Y := fun _ : Unit ↦ Y) (computablePred_comap Computable.snd hX fun _ ↦ Iff.rfl)
      (computablePred_comap Computable.snd hY fun _ ↦ Iff.rfl)) fun _ ↦ Iff.rfl
/-- Computability of membership in `Subgroup.closure (FreeGroup.of '' X)` for computable `X`. -/
theorem computablePred_freeGroup_closure_of_image {α : Type*} [Primcodable α] {X : Set α}
    (hX : ComputablePred (· ∈ X)) :
    ComputablePred fun w : FreeGroup α ↦ w ∈ Subgroup.closure (FreeGroup.of '' X) :=
  (computablePred_freeGroup_mul_closure_of_image hX Set.finite_empty.computablePred).of_eq
    fun _ ↦ by simp
end FreeGroupSplitting
/-! ### 2. `HigmanBase m`, Exact Semidirect-Product Normal Form, and Effective Membership -/
section HigmanBaseCore
/-- The base group `⟨c⟩ ∗ ℤ^m` re-exporting `HigmanEmbedding.HigmanBase m`. -/
abbrev HigmanBase (m : ℕ) : Type := HigmanEmbedding.HigmanBase m
/-- The free-factor generator `c` of `HigmanBase m`. -/
abbrev baseC (m : ℕ) : HigmanBase m := HigmanEmbedding.baseC m
/-- Definitional unfolding of `ClaphamEmbedding.baseC`. -/
theorem baseC_def (m : ℕ) : baseC m = Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ℤ)) := rfl
/-- Canonical embedding of `v : Fin m → ℤ` into the free abelian factor of `HigmanBase m`. -/
abbrev baseVec (m : ℕ) (v : Fin m → ℤ) : HigmanBase m := HigmanEmbedding.baseVec m v
/-- Definitional unfolding of `ClaphamEmbedding.baseVec`. -/
theorem baseVec_def (m : ℕ) (v : Fin m → ℤ) :
    baseVec m v = Monoid.Coprod.inr (fun i ↦ Multiplicative.ofAdd (v i)) := rfl
/-- `baseVec m 0 = 1`. -/
theorem baseVec_zero (m : ℕ) : baseVec m 0 = 1 := HigmanEmbedding.baseVec_zero m
/-- `baseVec m` converts vector addition to multiplication. -/
theorem baseVec_add (m : ℕ) (u v : Fin m → ℤ) :
    baseVec m (u + v) = baseVec m u * baseVec m v := HigmanEmbedding.baseVec_add m u v
/-- `baseVec m` converts vector negation to inversion. -/
theorem baseVec_neg (m : ℕ) (v : Fin m → ℤ) :
    baseVec m (-v) = (baseVec m v)⁻¹ := HigmanEmbedding.baseVec_neg m v
/-- Conjugate generator `c_v = v⁻¹ * c * v` in `HigmanBase m`. -/
abbrev conjC (m : ℕ) (v : Fin m → ℤ) : HigmanBase m := HigmanEmbedding.conjC m v
/-- Definitional unfolding of `ClaphamEmbedding.conjC`. -/
theorem conjC_def (m : ℕ) (v : Fin m → ℤ) :
    conjC m v = (baseVec m v)⁻¹ * baseC m * baseVec m v := rfl
/-- `conjC m 0 = baseC m`. -/
@[simp] theorem conjC_zero (m : ℕ) : conjC m 0 = baseC m := by simp [conjC_def]
/-- Conjugating `conjC m v` by `baseVec m u` shifts the index by `-u`. -/
theorem baseVec_mul_conjC_mul_inv (m : ℕ) (u v : Fin m → ℤ) :
    baseVec m u * conjC m v * (baseVec m u)⁻¹ = conjC m (v - u) := by
  simp only [conjC_def, ← baseVec_neg, ← baseVec_add, mul_assoc]
  rw [← mul_assoc (baseVec m u) (baseVec m (-v)), ← baseVec_add,
    show u + -v = -(v - u) by abel, show v + -u = v - u by abel]
/-- Canonical homomorphism `FreeGroup (Fin m → ℤ) →* HigmanBase m` sending `of v ↦ conjC m v`. -/
abbrev conjCHom (m : ℕ) : FreeGroup (Fin m → ℤ) →* HigmanBase m :=
  HigmanEmbedding.conjCHom m
/-- Definitional unfolding of `ClaphamEmbedding.conjCHom`. -/
theorem conjCHom_def (m : ℕ) : conjCHom m = FreeGroup.lift (conjC m) := rfl
/-- `conjCHom m (FreeGroup.of v) = conjC m v`. -/
theorem conjCHom_of (m : ℕ) (v : Fin m → ℤ) :
    conjCHom m (FreeGroup.of v) = conjC m v := HigmanEmbedding.conjCHom_of m v
/-- Subgroup of `HigmanBase m` generated by `{conjC m v | v ∈ X}`. -/
abbrev conjSubgroup (m : ℕ) (X : Set (Fin m → ℤ)) : Subgroup (HigmanBase m) :=
  HigmanEmbedding.conjSubgroup m X
/-- Definitional unfolding of `ClaphamEmbedding.conjSubgroup`. -/
theorem conjSubgroup_def (m : ℕ) (X : Set (Fin m → ℤ)) :
    conjSubgroup m X = Subgroup.closure (conjC m '' X) := rfl
/-- `conjSubgroup m X` is the image of `Subgroup.closure (FreeGroup.of '' X)` under `conjCHom m`. -/
theorem conjSubgroup_eq_map (m : ℕ) (X : Set (Fin m → ℤ)) :
    conjSubgroup m X = (Subgroup.closure (FreeGroup.of '' X)).map (conjCHom m) :=
  HigmanEmbedding.conjSubgroup_eq_map m X
/-- Shift action of `Multiplicative (Fin m → ℤ)` on `FreeGroup (Fin m → ℤ)`: `of u ↦ of (u - v)`. -/
def shiftAct (m : ℕ) : Multiplicative (Fin m → ℤ) →* MulAut (FreeGroup (Fin m → ℤ)) where
  toFun g := FreeGroup.freeGroupCongr (Equiv.subRight (Multiplicative.toAdd g))
  map_one' := MulEquiv.toMonoidHom_injective <| FreeGroup.ext_hom _ _ fun _ ↦ by simp
  map_mul' _ _ := MulEquiv.toMonoidHom_injective <| FreeGroup.ext_hom _ _ fun _ ↦ by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply, FreeGroup.freeGroupCongr_apply,
      FreeGroup.map.of, Equiv.subRight_apply, toAdd_mul]; congr 1; abel
/-- Evaluation of `shiftAct m g` on `FreeGroup.of u`. -/
@[simp] theorem shiftAct_apply_of (m : ℕ) (g : Multiplicative (Fin m → ℤ)) (u : Fin m → ℤ) :
    shiftAct m g (FreeGroup.of u) = FreeGroup.of (u - Multiplicative.toAdd g) := by simp [shiftAct]
/-- Inverse evaluation of `shiftAct m g` on `FreeGroup.of u`. -/
@[simp] theorem shiftAct_symm_apply_of (m : ℕ) (g : Multiplicative (Fin m → ℤ)) (u : Fin m → ℤ) :
    (shiftAct m g).symm (FreeGroup.of u) = FreeGroup.of (u + Multiplicative.toAdd g) := by
  simp [shiftAct]
private def piToMul (m : ℕ) :
    (Fin m → Multiplicative ℤ) ≃* Multiplicative (Fin m → ℤ) where
  toFun f := Multiplicative.ofAdd (fun i ↦ Multiplicative.toAdd (f i))
  invFun g i := Multiplicative.ofAdd (Multiplicative.toAdd g i)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl
/-- Exact semidirect-product isomorphism `HigmanBase m ≃* FreeGroup (Fin m → ℤ) ⋊ ℤ^m`. -/
def higmanBaseEquiv (m : ℕ) :
    HigmanBase m ≃* FreeGroup (Fin m → ℤ) ⋊[shiftAct m] Multiplicative (Fin m → ℤ) :=
  let toL := (SemidirectProduct.inl (φ := shiftAct m)).comp
    (zpowersHom (FreeGroup (Fin m → ℤ)) (FreeGroup.of 0))
  let toS := Monoid.Coprod.lift toL
    ((SemidirectProduct.inr (φ := shiftAct m)).comp (piToMul m).toMonoidHom)
  let ofS := SemidirectProduct.lift (conjCHom m)
    (Monoid.Coprod.inr.comp (piToMul m).symm.toMonoidHom) fun g ↦ by
      ext u; simpa [baseVec_def, piToMul] using
        (baseVec_mul_conjC_mul_inv m (Multiplicative.toAdd g) u).symm
  { toFun := toS, invFun := ofS, map_mul' := map_mul toS
    left_inv := DFunLike.congr_fun <|
      Monoid.Coprod.hom_ext (f := ofS.comp toS) (g := MonoidHom.id _)
      (MonoidHom.ext fun z ↦ by
        set k : ℤ := Multiplicative.toAdd z; rw [(ofAdd_toAdd z).symm]
        change ofS (SemidirectProduct.inl (FreeGroup.of 0 ^ k)) = Monoid.Coprod.inl (.ofAdd k)
        rw [map_zpow, map_zpow, show ofS (SemidirectProduct.inl (FreeGroup.of 0)) =
          Monoid.Coprod.inl (.ofAdd (1 : ℤ)) by simp [ofS, baseC_def], ← map_zpow]
        congr 1; exact Multiplicative.toAdd.injective (by simp))
      (MonoidHom.ext fun _ ↦ by simp [toS, ofS])
    right_inv := DFunLike.congr_fun <| SemidirectProduct.hom_ext (f := toS.comp ofS)
      (g := MonoidHom.id _) (FreeGroup.ext_hom _ _ fun _ ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ofS, SemidirectProduct.lift_inl,
          conjCHom_of, conjC_def, map_mul, map_inv, baseVec_def, baseC_def, toS, toL,
          Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr, zpowersHom_apply,
          toAdd_ofAdd, zpow_one, piToMul, MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk,
          Equiv.coe_fn_mk, toAdd_ofAdd]
        apply SemidirectProduct.ext <;> simp [SemidirectProduct.mul_left])
      (MonoidHom.ext fun _ ↦ by simp [toS, ofS]) }
/-- `higmanBaseEquiv m (baseC m) = SemidirectProduct.inl (FreeGroup.of 0)`. -/
@[simp] theorem higmanBaseEquiv_baseC (m : ℕ) :
    higmanBaseEquiv m (baseC m) = .inl (FreeGroup.of 0) := by simp [higmanBaseEquiv, baseC_def]
/-- `higmanBaseEquiv m (baseVec m v) = SemidirectProduct.inr (Multiplicative.ofAdd v)`. -/
@[simp] theorem higmanBaseEquiv_baseVec (m : ℕ) (v : Fin m → ℤ) :
    higmanBaseEquiv m (baseVec m v) = .inr (.ofAdd v) := by
  simp [higmanBaseEquiv, baseVec_def, piToMul]
/-- `higmanBaseEquiv m (conjC m v) = SemidirectProduct.inl (FreeGroup.of v)`. -/
@[simp] theorem higmanBaseEquiv_conjC (m : ℕ) (v : Fin m → ℤ) :
    higmanBaseEquiv m (conjC m v) = SemidirectProduct.inl (FreeGroup.of v) := by
  simp only [conjC_def, map_mul, map_inv, higmanBaseEquiv_baseVec, higmanBaseEquiv_baseC]
  apply SemidirectProduct.ext <;> simp [SemidirectProduct.mul_left]
/-- `higmanBaseEquiv m (conjCHom m w) = SemidirectProduct.inl w`. -/
@[simp] theorem higmanBaseEquiv_conjCHom (m : ℕ) (w : FreeGroup (Fin m → ℤ)) :
    higmanBaseEquiv m (conjCHom m w) = SemidirectProduct.inl w :=
  DFunLike.congr_fun (FreeGroup.ext_hom (f := (higmanBaseEquiv m).toMonoidHom.comp (conjCHom m))
    (g := SemidirectProduct.inl (φ := shiftAct m)) fun _ ↦ by simp) w
/-- Inverse evaluation of `higmanBaseEquiv m` on `SemidirectProduct.inl w`. -/
@[simp] theorem higmanBaseEquiv_symm_inl (m : ℕ) (w : FreeGroup (Fin m → ℤ)) :
    (higmanBaseEquiv m).symm (.inl w) = conjCHom m w := (higmanBaseEquiv m).injective (by simp)
/-- Inverse evaluation of `higmanBaseEquiv m` on `SemidirectProduct.inr g`. -/
@[simp] theorem higmanBaseEquiv_symm_inr (m : ℕ) (g : Multiplicative (Fin m → ℤ)) :
    (higmanBaseEquiv m).symm (.inr g) = baseVec m g.toAdd := (higmanBaseEquiv m).injective (by simp)
/-- `conjCHom m : FreeGroup (Fin m → ℤ) →* HigmanBase m` is injective. -/
theorem conjCHom_injective (m : ℕ) : Function.Injective (conjCHom m) :=
  HigmanEmbedding.conjCHom_injective m
/-- Exact normal-form membership test for `conjSubgroup m X`. -/
theorem mem_conjSubgroup_iff (m : ℕ) (X : Set (Fin m → ℤ)) (g : HigmanBase m) :
    g ∈ conjSubgroup m X ↔
      (higmanBaseEquiv m g).right = 1 ∧ ∀ p ∈ (higmanBaseEquiv m g).left.toWord, p.1 ∈ X := by
  rw [conjSubgroup_eq_map, Subgroup.mem_map]
  exact ⟨fun ⟨_, hw, hw'⟩ ↦ hw' ▸ by simpa [FreeGroup.mem_closure_image_of_iff] using hw,
    fun ⟨hr, hl⟩ ↦ ⟨(higmanBaseEquiv m g).left, FreeGroup.mem_closure_image_of_iff.mpr hl,
      (higmanBaseEquiv m).injective (SemidirectProduct.ext (by simp) (by simpa using hr.symm))⟩⟩
/-- `conjC m v ∈ conjSubgroup m X` if and only if `v ∈ X`. -/
theorem conjC_mem_conjSubgroup_iff (m : ℕ) (X : Set (Fin m → ℤ)) (v : Fin m → ℤ) :
    conjC m v ∈ conjSubgroup m X ↔ v ∈ X := HigmanEmbedding.conjC_mem_conjSubgroup_iff m X v
/-- `conjSubgroup m` preserves binary intersections. -/
theorem conjSubgroup_inter (m : ℕ) (X Y : Set (Fin m → ℤ)) :
    conjSubgroup m (X ∩ Y) = conjSubgroup m X ⊓ conjSubgroup m Y :=
  HigmanEmbedding.conjSubgroup_inter m X Y
/-- `conjSubgroup m` preserves binary unions as subgroup joins. -/
theorem conjSubgroup_union (m : ℕ) (X Y : Set (Fin m → ℤ)) :
    conjSubgroup m (X ∪ Y) = conjSubgroup m X ⊔ conjSubgroup m Y :=
  HigmanEmbedding.conjSubgroup_union m X Y
private lemma mem_conjSubgroup_mul_of_semidirect (m : ℕ) (X Y : Set (Fin m → ℤ))
    (P : (Fin m → ℤ) → Prop) (H : Subgroup (HigmanBase m))
    (hH : ∀ g : HigmanBase m, g ∈ H ↔ P (Multiplicative.toAdd (higmanBaseEquiv m g).right) ∧
      (higmanBaseEquiv m g).left ∈ Subgroup.closure (FreeGroup.of '' Y)) (g : HigmanBase m) :
    g ∈ (conjSubgroup m X : Set (HigmanBase m)) * (H : Set (HigmanBase m)) ↔
      P (Multiplicative.toAdd (higmanBaseEquiv m g).right) ∧ (higmanBaseEquiv m g).left ∈
        (Subgroup.closure (FreeGroup.of '' X) : Set (FreeGroup (Fin m → ℤ))) *
          (Subgroup.closure (FreeGroup.of '' Y) : Set (FreeGroup (Fin m → ℤ))) := by
  refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ?_, fun ⟨hP, w₁, hw₁, w₂, hw₂, hw12⟩ ↦ ?_⟩
  · subst hab; rw [SetLike.mem_coe, mem_conjSubgroup_iff] at ha; rw [SetLike.mem_coe, hH] at hb
    exact ⟨by simpa [map_mul, SemidirectProduct.mul_right, ha.1] using hb.1,
      (higmanBaseEquiv m a).left, FreeGroup.mem_closure_image_of_iff.mpr ha.2,
      (higmanBaseEquiv m b).left, hb.2, by simp [SemidirectProduct.mul_left, ha.1]⟩
  · refine ⟨(higmanBaseEquiv m).symm ⟨w₁, 1⟩, ?_,
      (higmanBaseEquiv m).symm ⟨w₂, (higmanBaseEquiv m g).right⟩, ?_,
      (higmanBaseEquiv m).injective ?_⟩
    · rw [SetLike.mem_coe, mem_conjSubgroup_iff, MulEquiv.apply_symm_apply]
      exact ⟨rfl, FreeGroup.mem_closure_image_of_iff.mp hw₁⟩
    · rw [SetLike.mem_coe, hH, MulEquiv.apply_symm_apply]; exact ⟨hP, hw₂⟩
    · rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      exact SemidirectProduct.ext (by simp [SemidirectProduct.mul_left, hw12]) (by simp)
/-- Normal-form characterization of `conjSubgroup m X * conjSubgroup m Y`. -/
theorem mem_mul_conjSubgroup_iff (m : ℕ) (X Y : Set (Fin m → ℤ)) (g : HigmanBase m) :
    g ∈ (conjSubgroup m X : Set (HigmanBase m)) * (conjSubgroup m Y : Set (HigmanBase m)) ↔
      (higmanBaseEquiv m g).right = 1 ∧ (higmanBaseEquiv m g).left ∈
        (Subgroup.closure (FreeGroup.of '' X) : Set (FreeGroup (Fin m → ℤ))) *
          (Subgroup.closure (FreeGroup.of '' Y) : Set (FreeGroup (Fin m → ℤ))) := by
  simpa [toAdd_eq_zero] using mem_conjSubgroup_mul_of_semidirect m X Y (· = 0) (conjSubgroup m Y)
    (fun _ ↦ by rw [mem_conjSubgroup_iff, FreeGroup.mem_closure_image_of_iff, toAdd_eq_zero]) g
private lemma higmanBase_affine_equiv {m₁ m₂ : ℕ} (φ : HigmanBase m₁ →* HigmanBase m₂)
    (A f : (Fin m₁ → ℤ) → (Fin m₂ → ℤ)) (hvec : ∀ v, φ (baseVec m₁ v) = baseVec m₂ (A v))
    (hconj : ∀ v, φ (conjC m₁ v) = conjC m₂ (f v)) (g : HigmanBase m₁) :
    higmanBaseEquiv m₂ (φ g) = ⟨FreeGroup.map f (higmanBaseEquiv m₁ g).left,
       Multiplicative.ofAdd (A (Multiplicative.toAdd (higmanBaseEquiv m₁ g).right))⟩ := by
  suffices ∀ x : FreeGroup (Fin m₁ → ℤ) ⋊[shiftAct m₁] Multiplicative (Fin m₁ → ℤ),
      higmanBaseEquiv m₂ (φ ((higmanBaseEquiv m₁).symm x)) =
        ⟨FreeGroup.map f x.left, Multiplicative.ofAdd (A (Multiplicative.toAdd x.right))⟩ by
    simpa using this (higmanBaseEquiv m₁ g)
  rintro ⟨w, _⟩
  rw [SemidirectProduct.mk_eq_inl_mul_inr, map_mul, map_mul, map_mul, higmanBaseEquiv_symm_inl,
    higmanBaseEquiv_symm_inr, hvec, higmanBaseEquiv_baseVec,
    show φ (conjCHom m₁ w) = conjCHom m₂ (FreeGroup.map f w) from DFunLike.congr_fun
      (FreeGroup.ext_hom (f := φ.comp (conjCHom m₁))
        (g := (conjCHom m₂).comp (FreeGroup.map f)) fun _ ↦ by simp [hconj]) w,
    higmanBaseEquiv_conjCHom]
  exact SemidirectProduct.ext (by simp [SemidirectProduct.mul_left]) (by simp)
private lemma higmanBase_affine_injective {m₁ m₂ : ℕ} (φ : HigmanBase m₁ →* HigmanBase m₂)
    (A f : (Fin m₁ → ℤ) → (Fin m₂ → ℤ)) (hA : Function.Injective A) (hf : Function.Injective f)
    (hvec : ∀ v, φ (baseVec m₁ v) = baseVec m₂ (A v))
    (hconj : ∀ v, φ (conjC m₁ v) = conjC m₂ (f v)) : Function.Injective φ := fun g₁ g₂ h ↦ by
  have h' := congrArg (higmanBaseEquiv m₂) h
  rw [higmanBase_affine_equiv φ A f hvec hconj, higmanBase_affine_equiv φ A f hvec hconj] at h'
  have htw := congrArg FreeGroup.toWord (congrArg SemidirectProduct.left h')
  rw [freeGroup_toWord_map_of_injective hf, freeGroup_toWord_map_of_injective hf] at htw
  refine (higmanBaseEquiv m₁).injective <| SemidirectProduct.ext (FreeGroup.toWord_injective <|
    List.map_injective_iff.mpr (fun ⟨_, _⟩ ⟨_, _⟩ e ↦ by
      simp only [Prod.mk.injEq] at e; exact Prod.ext (hf e.1) e.2) htw) <|
    Multiplicative.toAdd.injective (hA (by
      simpa using congrArg (fun x : _ ⋊[shiftAct m₂] _ ↦ Multiplicative.toAdd x.right) h'))
private lemma higmanBase_affine_mem_range {m₁ m₂ : ℕ} (φ : HigmanBase m₁ →* HigmanBase m₂)
    (A f : (Fin m₁ → ℤ) → (Fin m₂ → ℤ)) (hf : Function.Injective f)
    (hvec : ∀ v, φ (baseVec m₁ v) = baseVec m₂ (A v))
    (hconj : ∀ v, φ (conjC m₁ v) = conjC m₂ (f v))
    (PA Pf : (Fin m₂ → ℤ) → Prop) (AInv fInv : (Fin m₂ → ℤ) → (Fin m₁ → ℤ))
    (hPA_fwd : ∀ v, PA (A v)) (hPA_bwd : ∀ u, PA u → A (AInv u) = u)
    (hPf_fwd : ∀ v, Pf (f v)) (hPf_bwd : ∀ u, Pf u → f (fInv u) = u) (g : HigmanBase m₂) :
    g ∈ φ.range ↔ PA (Multiplicative.toAdd (higmanBaseEquiv m₂ g).right) ∧
      (higmanBaseEquiv m₂ g).left ∈ Subgroup.closure (FreeGroup.of '' {v | Pf v}) := by
  refine ⟨fun ⟨_, hr⟩ ↦ ?_, fun ⟨hu, hw⟩ ↦ ?_⟩
  · subst hr; rw [higmanBase_affine_equiv φ A f hvec hconj]
    refine ⟨by simpa using hPA_fwd _, FreeGroup.mem_closure_image_of_iff.mpr fun _ hp ↦ ?_⟩
    rw [freeGroup_toWord_map_of_injective hf] at hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact hPf_fwd _
  · refine ⟨(higmanBaseEquiv m₁).symm ⟨FreeGroup.map fInv (higmanBaseEquiv m₂ g).left,
        Multiplicative.ofAdd (AInv (Multiplicative.toAdd (higmanBaseEquiv m₂ g).right))⟩,
      (higmanBaseEquiv m₂).injective ?_⟩
    rw [higmanBase_affine_equiv φ A f hvec hconj, MulEquiv.apply_symm_apply]
    refine SemidirectProduct.ext ?_ (Multiplicative.toAdd.injective (by simpa using hPA_bwd _ hu))
    exact Subgroup.closure_induction (p := fun y _ ↦ FreeGroup.map f (FreeGroup.map fInv y) = y)
      (by rintro _ ⟨v, hv, rfl⟩; simp [hPf_bwd v hv]) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha ↦ by simp [ha]) hw
end HigmanBaseCore
/-! ### 3. Finite Presentability, Computable Normal Form, Translations, and `inclSnoc` -/
section HigmanBaseEffective
/-- `HigmanBase m` is finitely presented for every `m : ℕ`. -/
theorem isFinitelyPresented_higmanBase (m : ℕ) : Group.IsFinitelyPresented (HigmanBase m) :=
  inferInstance
/-- Canonical finite generating surjection `FreeGroup (Option (Fin m)) →* HigmanBase m`. -/
def higmanBaseSurj (m : ℕ) : FreeGroup (Option (Fin m)) →* HigmanBase m :=
  FreeGroup.lift fun o ↦ match o with | none => baseC m | some i => baseVec m (Pi.single i 1)
/-- Definitional unfolding of `ClaphamEmbedding.higmanBaseSurj`. -/
theorem higmanBaseSurj_def (m : ℕ) : higmanBaseSurj m = FreeGroup.lift fun o ↦
    match o with | none => baseC m | some i => baseVec m (Pi.single i 1) := (rfl)
/-- `higmanBaseSurj m (FreeGroup.of none) = baseC m`. -/
@[simp] theorem higmanBaseSurj_of_none (m : ℕ) :
    higmanBaseSurj m (FreeGroup.of none) = baseC m := by simp [higmanBaseSurj_def]
/-- `higmanBaseSurj m (FreeGroup.of (some i)) = baseVec m (Pi.single i 1)`. -/
@[simp] theorem higmanBaseSurj_of_some (m : ℕ) (i : Fin m) :
    higmanBaseSurj m (FreeGroup.of (some i)) = baseVec m (Pi.single i 1) := by
  simp [higmanBaseSurj_def]
/-- `higmanBaseSurj m` is surjective onto `HigmanBase m`. -/
theorem higmanBaseSurj_surjective (m : ℕ) : Function.Surjective (higmanBaseSurj m) := fun g ↦ by
  induction g using Monoid.Coprod.induction_on with
  | inl z =>
    refine ⟨FreeGroup.of none ^ (Multiplicative.toAdd z), ?_⟩
    rw [map_zpow, higmanBaseSurj_of_none, baseC_def, ← map_zpow]
    congr 1; exact Multiplicative.toAdd.injective (by simp)
  | inr v =>
    refine ⟨((List.finRange m).map fun i ↦
        FreeGroup.of (some i) ^ (Multiplicative.toAdd (v i))).prod, ?_⟩
    have hgen : ∀ l : List (Fin m), l.Nodup →
        higmanBaseSurj m (l.map fun i ↦
            FreeGroup.of (some i) ^ (Multiplicative.toAdd (v i))).prod =
          baseVec m (fun j ↦ if j ∈ l then Multiplicative.toAdd (v j) else 0) := fun l ↦ by
      induction l with
      | nil => intro _; exact (baseVec_zero m).symm
      | cons a t ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, map_mul, map_zpow, higmanBaseSurj_of_some, ih hnd.2,
          baseVec_def, baseVec_def, ← map_zpow (Monoid.Coprod.inr : _ →* HigmanBase m), ← map_mul]
        congr 1; ext j
        change (Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ℤ) a 1 j)) ^
            Multiplicative.toAdd (v a) *
            Multiplicative.ofAdd (if j ∈ t then Multiplicative.toAdd (v j) else 0) =
          Multiplicative.ofAdd (if j ∈ a :: t then Multiplicative.toAdd (v j) else 0)
        rw [← ofAdd_zsmul, ← ofAdd_add]; congr 1
        simp only [zsmul_eq_mul, List.mem_cons]
        by_cases hja : j = a <;> [(subst hja; simp [hnd.1]); simp [hja]]
    simpa [List.mem_finRange, baseVec_def] using hgen (List.finRange m) (List.nodup_finRange m)
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨w₁, rfl⟩ := ih₁; obtain ⟨w₂, rfl⟩ := ih₂; exact ⟨w₁ * w₂, map_mul _ _ _⟩
private lemma computable_fin_curry {α σ : Type*} [Primcodable α] [Primcodable σ]
    (d : σ) {n : ℕ} {f : Fin n → α → σ} (hf : ∀ i : Fin n, Computable (f i)) :
    Computable fun a ↦ (fun i : Fin n ↦ f i a) := by
  have hdec : Primrec fun l : List σ ↦ (fun i : Fin n ↦ (l[i.val]?).getD d) :=
    Primrec.fin_curry.mpr <| (Primrec.option_casesOn
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.fin_val.comp Primrec.snd))
      (Primrec.const d) (Primrec.snd.to₂ (α := List σ × Fin n) (β := σ))).of_eq fun p ↦ by
      cases h : p.1[p.2.val]? <;> simp [h]
  exact (hdec.to_comp.comp (Computable.list_ofFn hf)).of_eq fun _ ↦ by ext; simp
private lemma computable_finVec_eval {m : ℕ} (i : Fin m) : Computable fun v : Fin m → ℤ ↦ v i :=
  (Primrec.fin_app.comp Primrec.id (Primrec.const i)).to_comp
private lemma computable_finVec_neg (m : ℕ) : Computable fun v : Fin m → ℤ ↦ -v :=
  computable_fin_curry (0 : ℤ) fun i ↦ (computable_finVec_eval i).neg
private lemma computable_finVec_add (m : ℕ) :
    Computable₂ ((· + ·) : (Fin m → ℤ) → (Fin m → ℤ) → (Fin m → ℤ)) :=
  computable_fin_curry (0 : ℤ) fun i ↦
    ((computable_finVec_eval i).comp Computable.fst).add
      ((computable_finVec_eval i).comp Computable.snd)
private def nfVec (m : ℕ) : Option (Fin m) × Bool → (Fin m → ℤ)
  | (none, _) => 0
  | (some i, true) => Pi.single (M := fun _ : Fin m ↦ ℤ) i 1
  | (some i, false) => -Pi.single (M := fun _ : Fin m ↦ ℤ) i 1
private def nfStep (m : ℕ) (acc : FreeGroup (Fin m → ℤ) × (Fin m → ℤ))
    (c : Option (Fin m) × Bool) : FreeGroup (Fin m → ℤ) × (Fin m → ℤ) :=
  (Option.casesOn c.1
      (acc.1 * cond c.2 (FreeGroup.of (-acc.2)) (FreeGroup.of (-acc.2))⁻¹) (fun _ ↦ acc.1),
    acc.2 + nfVec m c)
private def higmanBaseNF (m : ℕ) (w : FreeGroup (Option (Fin m))) :
    FreeGroup (Fin m → ℤ) × (Fin m → ℤ) := w.primToWord.foldl (nfStep m) (1, 0)
private lemma computable_nfStep (m : ℕ) : Computable₂ (nfStep m) := by
  let A := FreeGroup (Fin m → ℤ) × (Fin m → ℤ); let B := Option (Fin m) × Bool
  have hW : Computable fun x : A × B ↦ x.1.1 := Computable.fst.comp Computable.fst
  have hV : Computable fun x : A × B ↦ x.1.2 := Computable.snd.comp Computable.fst
  have hof := FreeGroup.computable_of.comp ((computable_finVec_neg m).comp hV)
  have hfst : Computable fun x : A × B ↦ Option.casesOn (motive := fun _ ↦ FreeGroup (Fin m → ℤ))
      x.2.1 (x.1.1 * cond x.2.2 (FreeGroup.of (-x.1.2)) (FreeGroup.of (-x.1.2))⁻¹)
      (fun _ ↦ x.1.1) :=
    Computable.option_casesOn (Computable.fst.comp Computable.snd)
      (hW.mul (Computable.cond (Computable.snd.comp Computable.snd) hof hof.inv))
      (hW.comp Computable.fst)
  exact hfst.pair ((computable_finVec_add m).comp hV
    ((Primrec.dom_finite (nfVec m)).to_comp.comp Computable.snd))
private lemma computable_higmanBaseNF (m : ℕ) : Computable (higmanBaseNF m) := by
  have hstep : Computable₂ fun (_ : FreeGroup (Option (Fin m)))
      (p : (FreeGroup (Fin m → ℤ) × (Fin m → ℤ)) × (Option (Fin m) × Bool)) ↦ nfStep m p.1 p.2 :=
    (computable_nfStep m).comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)
  exact Computable.list_foldl FreeGroup.computable_primToWord (Computable.const (1, 0)) hstep
private lemma higmanBaseNF_spec (m : ℕ) (w : FreeGroup (Option (Fin m))) :
    higmanBaseEquiv m (higmanBaseSurj m w) =
      ⟨(higmanBaseNF m w).1, Multiplicative.ofAdd (higmanBaseNF m w).2⟩ := by
  let mkP : FreeGroup (Fin m → ℤ) × (Fin m → ℤ) →
      FreeGroup (Fin m → ℤ) ⋊[shiftAct m] Multiplicative (Fin m → ℤ) :=
    fun p ↦ ⟨p.1, Multiplicative.ofAdd p.2⟩
  have hstep : ∀ acc c, mkP (nfStep m acc c) =
      mkP acc * higmanBaseEquiv m (higmanBaseSurj m (FreeGroup.mk [c])) := fun ⟨u, v⟩ ⟨o, b⟩ ↦ by
    cases o with
    | none =>
      cases b <;> [
        (change mkP (u * (FreeGroup.of (-v))⁻¹, v + 0) =
          mkP (u, v) * higmanBaseEquiv m (higmanBaseSurj m (FreeGroup.of none)⁻¹));
        (change mkP (u * FreeGroup.of (-v), v + 0) =
          mkP (u, v) * higmanBaseEquiv m (higmanBaseSurj m (FreeGroup.of none)))] <;>
        (simp only [mkP, add_zero, map_inv, higmanBaseSurj_of_none, higmanBaseEquiv_baseC];
          apply SemidirectProduct.ext <;> simp [SemidirectProduct.mul_left])
    | some i =>
      cases b <;> [
        (change mkP (u, v + -Pi.single i 1) =
          mkP (u, v) * higmanBaseEquiv m (higmanBaseSurj m (FreeGroup.of (some i))⁻¹));
        (change mkP (u, v + Pi.single i 1) =
          mkP (u, v) * higmanBaseEquiv m (higmanBaseSurj m (FreeGroup.of (some i))))] <;>
        (simp only [mkP, map_inv, higmanBaseSurj_of_some, higmanBaseEquiv_baseVec];
          exact SemidirectProduct.ext (by simp [SemidirectProduct.mul_left])
            (by simp [ofAdd_add, ofAdd_neg]))
  have hfold : ∀ l, mkP (l.foldl (nfStep m) (1, 0)) =
      higmanBaseEquiv m (higmanBaseSurj m (FreeGroup.mk l)) := fun l ↦
    List.reverseRecOn l
      (by change (1 : _ ⋊[shiftAct m] _) = higmanBaseEquiv m (higmanBaseSurj m 1); simp)
      fun l' c ih ↦ by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hstep, ih,
          show FreeGroup.mk (l' ++ [c]) = FreeGroup.mk l' * FreeGroup.mk [c] from rfl,
          map_mul, map_mul]
  have h := (hfold w.primToWord).symm; rwa [FreeGroup.mk_primToWord] at h
/-- `HigmanBase m` has solvable word problem for every `m : ℕ`. -/
theorem hasSolvableWordProblem_higmanBase (m : ℕ) :
    Group.HasSolvableWordProblem (HigmanBase m) := by
  rw [Group.hasSolvableWordProblem_iff_of_surjective (higmanBaseSurj_surjective m)]
  refine ((computable_higmanBaseNF m).computablePred_eq (Computable.const (1, 0))).of_eq fun w ↦ ?_
  have hnf := higmanBaseNF_spec m w
  exact ⟨fun h ↦ (higmanBaseEquiv m).injective (by rw [hnf, h, map_one]; rfl), fun hw ↦ by
    rw [hw, map_one] at hnf
    exact Prod.ext (congrArg SemidirectProduct.left hnf).symm
      (congrArg (fun x : _ ⋊[shiftAct m] _ ↦ Multiplicative.toAdd x.right) hnf).symm⟩
/-- Decidability of `conjSubgroup m X * conjSubgroup m Y` for computable `X, Y ⊆ Fin m → ℤ`. -/
theorem hasDecidableMem_mul_conjSubgroup (m : ℕ) {X Y : Set (Fin m → ℤ)}
    (hX : ComputablePred (· ∈ X)) (hY : ComputablePred (· ∈ Y)) :
    Group.HasDecidableMem
      ((conjSubgroup m X : Set (HigmanBase m)) * (conjSubgroup m Y : Set (HigmanBase m))) := by
  rw [Group.hasDecidableMem_iff_of_surjective (higmanBaseSurj_surjective m)]
  refine (((Computable.snd.comp (computable_higmanBaseNF m)).computablePred_eq
      (Computable.const 0)).and (computablePred_comap (Computable.fst.comp
      (computable_higmanBaseNF m)) (computablePred_freeGroup_mul_closure_of_image hX hY)
      fun _ ↦ Iff.rfl)).of_eq fun _ ↦ by
    rw [mem_mul_conjSubgroup_iff, higmanBaseNF_spec]; simp [ofAdd_eq_one]
/-- Decidability of `conjSubgroup m X` for any computable subset `X ⊆ Fin m → ℤ`. -/
theorem hasDecidableMem_conjSubgroup (m : ℕ) {X : Set (Fin m → ℤ)} (hX : ComputablePred (· ∈ X)) :
    Group.HasDecidableMem (conjSubgroup m X : Set (HigmanBase m)) := by
  have h := hasDecidableMem_mul_conjSubgroup m hX Set.finite_empty.computablePred
  rwa [show conjSubgroup m ∅ = ⊥ by simp [conjSubgroup_def], set_mul_bot_eq] at h
/-- Translation automorphism of `HigmanBase m` sending `conjC m v ↦ conjC m (v + v₀)`. -/
abbrev translateAut (m : ℕ) (v₀ : Fin m → ℤ) : MulAut (HigmanBase m) :=
  HigmanEmbedding.translateAut m v₀
/-- Definitional unfolding of `ClaphamEmbedding.translateAut`. -/
theorem translateAut_def (m : ℕ) (v₀ : Fin m → ℤ) :
    translateAut m v₀ = MulAut.conj (baseVec m v₀)⁻¹ := by
  refine MulEquiv.toMonoidHom_injective (Monoid.Coprod.hom_ext
    (MonoidHom.ext_mint ?_) (MonoidHom.ext fun y ↦ ?_))
  · change HigmanEmbedding.translateAut m v₀ (HigmanEmbedding.baseC m) =
      (HigmanEmbedding.baseVec m v₀)⁻¹ * HigmanEmbedding.baseC m *
        ((HigmanEmbedding.baseVec m v₀)⁻¹)⁻¹
    rw [inv_inv]; exact HigmanEmbedding.translateAut_baseC m v₀
  · change HigmanEmbedding.translateAut m v₀ (Monoid.Coprod.inr y) =
      (baseVec m v₀)⁻¹ * Monoid.Coprod.inr y * ((baseVec m v₀)⁻¹)⁻¹
    rw [show Monoid.Coprod.inr y = baseVec m (fun i ↦ Multiplicative.toAdd (y i)) by
        simp [baseVec_def],
      HigmanEmbedding.translateAut_baseVec, inv_inv, ← baseVec_neg,
      ← baseVec_add, ← baseVec_add]
    congr 1; abel
/-- `translateAut m v₀` fixes every `baseVec m v`. -/
theorem translateAut_baseVec (m : ℕ) (v₀ v : Fin m → ℤ) :
    translateAut m v₀ (baseVec m v) = baseVec m v := HigmanEmbedding.translateAut_baseVec m v₀ v
/-- `translateAut m v₀` shifts `conjC m v` to `conjC m (v + v₀)`. -/
theorem translateAut_conjC (m : ℕ) (v₀ v : Fin m → ℤ) :
    translateAut m v₀ (conjC m v) = conjC m (v + v₀) :=
  HigmanEmbedding.translateAut_conjC m v₀ v
/-- `translateAut m v₀` maps `conjSubgroup m X` to `conjSubgroup m ((· + v₀) '' X)`. -/
theorem map_translateAut_conjSubgroup (m : ℕ) (v₀ : Fin m → ℤ) (X : Set (Fin m → ℤ)) :
    (conjSubgroup m X).map (translateAut m v₀).toMonoidHom = conjSubgroup m ((· + v₀) '' X) := by
  rw [conjSubgroup_def, conjSubgroup_def, MonoidHom.map_closure, ← Set.image_comp, ← Set.image_comp]
  congr 1; ext; simp
/-- Canonical inclusion `HigmanBase m →* HigmanBase (m + 1)` appending a `0` coordinate. -/
abbrev inclSnoc (m : ℕ) : HigmanBase m →* HigmanBase (m + 1) := HigmanEmbedding.inclSnoc m
/-- `inclSnoc m (baseC m) = baseC (m + 1)`. -/
theorem inclSnoc_baseC (m : ℕ) :
    inclSnoc m (baseC m) = baseC (m + 1) := HigmanEmbedding.inclSnoc_baseC m
/-- `inclSnoc m (baseVec m v) = baseVec (m + 1) (Fin.snoc v 0)`. -/
theorem inclSnoc_baseVec (m : ℕ) (v : Fin m → ℤ) :
    inclSnoc m (baseVec m v) = baseVec (m + 1) (Fin.snoc (α := fun _ ↦ ℤ) v 0) :=
  HigmanEmbedding.inclSnoc_baseVec m v
/-- `inclSnoc m (conjC m v) = conjC (m + 1) (Fin.snoc v 0)`. -/
theorem inclSnoc_conjC (m : ℕ) (v : Fin m → ℤ) :
    inclSnoc m (conjC m v) = conjC (m + 1) (Fin.snoc (α := fun _ ↦ ℤ) v 0) :=
  HigmanEmbedding.inclSnoc_conjC m v
private lemma snoc_zero_injective (m : ℕ) :
    Function.Injective (fun v : Fin m → ℤ ↦ Fin.snoc (α := fun _ ↦ ℤ) v (0 : ℤ)) :=
  fun _ _ huv ↦ by ext j; simpa using congrFun huv j.castSucc
/-- `inclSnoc m : HigmanBase m →* HigmanBase (m + 1)` is injective. -/
theorem inclSnoc_injective (m : ℕ) :
    Function.Injective (inclSnoc m) := HigmanEmbedding.inclSnoc_injective m
/-- Normal-form characterization of `(inclSnoc m).range` inside `HigmanBase (m + 1)`. -/
theorem mem_inclSnoc_range_iff (m : ℕ) (g : HigmanBase (m + 1)) :
    g ∈ (inclSnoc m).range ↔
      Multiplicative.toAdd (higmanBaseEquiv (m + 1) g).right (Fin.last m) = 0 ∧
      (higmanBaseEquiv (m + 1) g).left ∈
        Subgroup.closure (FreeGroup.of '' {v : Fin (m + 1) → ℤ | v (Fin.last m) = 0}) :=
  higmanBase_affine_mem_range (inclSnoc m) _ _ (snoc_zero_injective m) (inclSnoc_baseVec m)
    (inclSnoc_conjC m) (fun u ↦ u (Fin.last m) = 0) (fun u ↦ u (Fin.last m) = 0)
    (Fin.init (α := fun _ ↦ ℤ)) (Fin.init (α := fun _ ↦ ℤ)) (fun _ ↦ by simp)
    (fun _ hu ↦ by ext i; exact Fin.lastCases (by simp [hu]) (fun _ ↦ by simp [Fin.init]) i)
    (fun _ ↦ by simp)
    (fun _ hu ↦ by ext i; exact Fin.lastCases (by simp [hu]) (fun _ ↦ by simp [Fin.init]) i) g
/-- `(inclSnoc m).range * conjSubgroup (m + 1) X` has decidable membership for computable `X`. -/
theorem hasDecidableMem_inclSnoc_range_mul_conjSubgroup (m : ℕ) {X : Set (Fin (m + 1) → ℤ)}
    (hX : ComputablePred (· ∈ X)) :
    Group.HasDecidableMem (((inclSnoc m).range : Set (HigmanBase (m + 1))) *
      (conjSubgroup (m + 1) X : Set (HigmanBase (m + 1)))) := by
  rw [Group.hasDecidableMem_mul_subgroup_comm,
    Group.hasDecidableMem_iff_of_surjective (higmanBaseSurj_surjective (m + 1))]
  have hlast : ComputablePred (· ∈ {v : Fin (m + 1) → ℤ | v (Fin.last m) = 0}) :=
    (computable_finVec_eval (Fin.last m)).computablePred_eq (Computable.const 0)
  refine ((((computable_finVec_eval (Fin.last m)).comp
      (Computable.snd.comp (computable_higmanBaseNF (m + 1)))).computablePred_eq
      (Computable.const 0)).and (computablePred_comap
      (Computable.fst.comp (computable_higmanBaseNF (m + 1)))
      (computablePred_freeGroup_mul_closure_of_image hX hlast) fun _ ↦ Iff.rfl)).of_eq fun _ ↦ by
    rw [mem_conjSubgroup_mul_of_semidirect (m + 1) X {v | v (Fin.last m) = 0}
      (fun u ↦ u (Fin.last m) = 0) (inclSnoc m).range (mem_inclSnoc_range_iff m),
      higmanBaseNF_spec]; simp
/-- `(inclSnoc m).range` has decidable membership in `HigmanBase (m + 1)`. -/
theorem hasDecidableMem_inclSnoc_range (m : ℕ) :
    Group.HasDecidableMem ((inclSnoc m).range : Set (HigmanBase (m + 1))) := by
  have h := hasDecidableMem_inclSnoc_range_mul_conjSubgroup m Set.finite_empty.computablePred
  rwa [show conjSubgroup (m + 1) ∅ = ⊥ by simp [conjSubgroup_def], set_mul_bot_eq] at h
end HigmanBaseEffective
/-! ### 4. General Ascending HNN Normal Form and Subgroup Decidability -/
section AscendingHNN
variable {G : Type*} [Group G]
/-- Subgroup isomorphism `(⊤ : Subgroup G) ≃* σ.range` for injective `σ : G →* G`. -/
noncomputable def ascendingEquiv {σ : G →* G} (hσ : Function.Injective σ) :
    (⊤ : Subgroup G) ≃* σ.range := Subgroup.topEquiv.trans (MonoidHom.ofInjective hσ)
/-- Evaluation of `ascendingEquiv hσ` on `⟨g, trivial⟩`. -/
@[simp] theorem ascendingEquiv_apply {σ : G →* G} (hσ : Function.Injective σ) (g : G) :
    ((ascendingEquiv hσ ⟨g, trivial⟩ : σ.range) : G) = σ g := (rfl)
private lemma t_pow_mul_of_ascending {σ : G →* G} (hσ : Function.Injective σ) (k : ℕ) (g : G) :
    (HNNExtension.t : HNNExtension G ⊤ σ.range (ascendingEquiv hσ)) ^ (k : ℤ) * HNNExtension.of g =
      HNNExtension.of (σ^[k] g) *
        (HNNExtension.t : HNNExtension G ⊤ σ.range (ascendingEquiv hσ)) ^ (k : ℤ) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    have h1 : (HNNExtension.t : HNNExtension G ⊤ σ.range (ascendingEquiv hσ)) * HNNExtension.of g =
        HNNExtension.of (σ g) * HNNExtension.t := by
      simpa using HNNExtension.t_mul_of (φ := ascendingEquiv hσ) ⟨g, trivial⟩
    rw [Nat.cast_succ, zpow_add_one, mul_assoc, h1, ← mul_assoc, ih (σ g), mul_assoc,
      Function.iterate_succ_apply]
private lemma of_mul_t_zpow_neg_ascending {σ : G →* G} (hσ : Function.Injective σ) (k : ℕ) (g : G) :
    HNNExtension.of g *
        (HNNExtension.t : HNNExtension G ⊤ σ.range (ascendingEquiv hσ)) ^ (-(k : ℤ)) =
      (HNNExtension.t : HNNExtension G ⊤ σ.range (ascendingEquiv hσ)) ^ (-(k : ℤ)) *
        HNNExtension.of (σ^[k] g) := by
  rw [zpow_neg, mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq,
    t_pow_mul_of_ascending hσ]
private lemma ascSubgroup_eq {σ : G →* G} (hσ : Function.Injective σ) {S : Subgroup G}
    (hS : ∀ g ∈ S, σ g ∈ S) :
    ((S.map (HNNExtension.of (φ := ascendingEquiv hσ)) ⊔ Subgroup.zpowers HNNExtension.t :
        Subgroup _) : Set (HNNExtension G ⊤ σ.range (ascendingEquiv hσ))) =
      {x | ∃ (a b : ℕ) (s : G), s ∈ S ∧
        x = HNNExtension.t ^ (-(a : ℤ)) * HNNExtension.of s * HNNExtension.t ^ (b : ℤ)} := by
  let t : HNNExtension G ⊤ σ.range (ascendingEquiv hσ) := HNNExtension.t
  let of := HNNExtension.of (φ := ascendingEquiv hσ)
  have hpow : ∀ (k : ℕ) {g : G}, g ∈ S → σ^[k] g ∈ S := fun k _ hg ↦ by
    induction k with
    | zero => exact hg
    | succ _ ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  let L' : Subgroup (HNNExtension G ⊤ σ.range (ascendingEquiv hσ)) :=
    { carrier := {x | ∃ (a b : ℕ) (s : G), s ∈ S ∧ x = t ^ (-(a : ℤ)) * of s * t ^ (b : ℤ)}
      one_mem' := ⟨0, 0, 1, S.one_mem, by simp⟩
      inv_mem' := fun ⟨a, b, s, hs, h⟩ ↦ ⟨b, a, s⁻¹, S.inv_mem hs, by subst h; simp [mul_assoc]⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, s₁, hs₁, rfl⟩ ⟨a₂, b₂, s₂, hs₂, rfl⟩
        by_cases hle : a₂ ≤ b₁
        · refine ⟨a₁, b₁ - a₂ + b₂, s₁ * σ^[b₁ - a₂] s₂, S.mul_mem hs₁ (hpow _ hs₂), ?_⟩
          have hm : t ^ (b₁ : ℤ) * (t ^ (-(a₂ : ℤ)) * (of s₂ * t ^ (b₂ : ℤ))) =
              of (σ^[b₁ - a₂] s₂) * t ^ ((b₁ - a₂ + b₂ : ℕ) : ℤ) := by
            rw [← mul_assoc (t ^ (-(a₂ : ℤ))), ← mul_assoc (t ^ (b₁ : ℤ)),
              ← mul_assoc (t ^ (b₁ : ℤ)), ← zpow_add,
              show (b₁ : ℤ) + -(a₂ : ℤ) = ((b₁ - a₂ : ℕ) : ℤ) by omega,
              t_pow_mul_of_ascending hσ, Nat.cast_add, zpow_add]; simp [t, of, mul_assoc]
          simp only [mul_assoc, hm, map_mul]
        · refine ⟨a₁ + (a₂ - b₁), b₂, σ^[a₂ - b₁] s₁ * s₂, S.mul_mem (hpow _ hs₁) hs₂, ?_⟩
          have hm : of s₁ * (t ^ (b₁ : ℤ) * t ^ (-(a₂ : ℤ))) =
              t ^ (-((a₂ - b₁ : ℕ) : ℤ)) * of (σ^[a₂ - b₁] s₁) := by
            rw [← zpow_add, show (b₁ : ℤ) + -(a₂ : ℤ) = -((a₂ - b₁ : ℕ) : ℤ) by omega,
              of_mul_t_zpow_neg_ascending hσ]
          have hre : t ^ (-(a₁ : ℤ)) * of s₁ * t ^ (b₁ : ℤ) *
              (t ^ (-(a₂ : ℤ)) * of s₂ * t ^ (b₂ : ℤ)) =
              t ^ (-(a₁ : ℤ)) * (of s₁ * (t ^ (b₁ : ℤ) * t ^ (-(a₂ : ℤ)))) * of s₂ * t ^ (b₂ : ℤ) :=
            by simp [mul_assoc]
          rw [hre, hm, Nat.cast_add, neg_add, zpow_add, map_mul]; simp [t, of, mul_assoc] }
  exact congrArg SetLike.coe (show S.map of ⊔ Subgroup.zpowers t = L' from le_antisymm
    (sup_le (by rintro _ ⟨s, hs, rfl⟩; exact ⟨0, 0, s, hs, by simp⟩)
      (Subgroup.zpowers_le.mpr ⟨0, 1, 1, S.one_mem, by simp⟩))
    (by rintro _ ⟨a, b, s, hs, rfl⟩
        exact mul_mem (mul_mem (Subgroup.mem_sup_right ⟨-(a : ℤ), rfl⟩)
          (Subgroup.mem_sup_left ⟨s, hs, rfl⟩)) (Subgroup.mem_sup_right ⟨(b : ℤ), rfl⟩)))
/-- **Ascending HNN Normal Form**: every element of `HNNExtension G ⊤ σ.range (ascendingEquiv hσ)`
can be written as `t ^ (-a) * of g * t ^ b` with `a, b : ℕ` and `g : G`. -/
theorem exists_ascending_hnn_normalForm {σ : G →* G} (hσ : Function.Injective σ)
    (x : HNNExtension G ⊤ σ.range (ascendingEquiv hσ)) :
    ∃ (a b : ℕ) (g : G),
      x = HNNExtension.t ^ (-(a : ℤ)) * HNNExtension.of g * HNNExtension.t ^ (b : ℤ) := by
  have hx : x ∈ (((⊤ : Subgroup G).map (HNNExtension.of (φ := ascendingEquiv hσ)) ⊔
      Subgroup.zpowers HNNExtension.t : Subgroup _) : Set _) :=
    HNNExtension.induction_on x (fun g ↦ Subgroup.mem_sup_left ⟨g, trivial, rfl⟩)
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) (fun _ _ ha hb ↦ mul_mem ha hb)
      (fun _ ha ↦ inv_mem ha)
  rw [ascSubgroup_eq hσ (fun _ _ ↦ trivial)] at hx
  obtain ⟨a, b, g, _, hg⟩ := hx; exact ⟨a, b, g, hg⟩
/-- Membership criterion in `S.map of ⊔ zpowers t` when `S` is strictly `σ`-invariant. -/
theorem mem_sup_zpowers_t_iff_of_ascending {σ : G →* G} (hσ : Function.Injective σ)
    {S : Subgroup G} (hS : ∀ g : G, σ g ∈ S ↔ g ∈ S) (a b : ℕ) (g : G) :
    (HNNExtension.t : HNNExtension G ⊤ σ.range (ascendingEquiv hσ)) ^ (-(a : ℤ)) *
        HNNExtension.of g * HNNExtension.t ^ (b : ℤ) ∈
      S.map (HNNExtension.of (φ := ascendingEquiv hσ)) ⊔ Subgroup.zpowers HNNExtension.t ↔
      g ∈ S := by
  let t : HNNExtension G ⊤ σ.range (ascendingEquiv hσ) := HNNExtension.t
  let of := HNNExtension.of (φ := ascendingEquiv hσ)
  refine ⟨fun hx ↦ ?_, fun hg ↦ mul_mem (mul_mem (Subgroup.mem_sup_right ⟨-(a : ℤ), rfl⟩)
    (Subgroup.mem_sup_left ⟨g, hg, rfl⟩)) (Subgroup.mem_sup_right ⟨(b : ℤ), rfl⟩)⟩
  have hof : of g ∈ ((S.map of ⊔ Subgroup.zpowers t : Subgroup _) : Set _) := by
    simpa [t, of, mul_assoc] using mul_mem (mul_mem
      (Subgroup.mem_sup_right (S := S.map of) (T := Subgroup.zpowers t) ⟨(a : ℤ), rfl⟩) hx)
      (Subgroup.mem_sup_right (S := S.map of) (T := Subgroup.zpowers t) ⟨-(b : ℤ), rfl⟩)
  rw [ascSubgroup_eq hσ (fun _ hg ↦ (hS _).mpr hg)] at hof; obtain ⟨a', b', s, hs, heq⟩ := hof
  let deg : HNNExtension G ⊤ σ.range (ascendingEquiv hσ) →* Multiplicative ℤ :=
    HNNExtension.lift 1 (Multiplicative.ofAdd (1 : ℤ)) (fun _ ↦ by simp)
  have hab : a' = b' := by
    have hdeg := congrArg (fun x ↦ Multiplicative.toAdd (deg x)) heq
    simp only [deg, of, HNNExtension.lift_of, map_mul, map_zpow, HNNExtension.lift_t,
      MonoidHom.one_apply, mul_one, toAdd_one, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
      smul_eq_mul] at hdeg; omega
  subst hab; have h1 := congrArg (t ^ (a' : ℤ) * · * t ^ (-(a' : ℤ))) heq
  rw [t_pow_mul_of_ascending hσ] at h1
  have hpowS : σ^[a'] g ∈ S :=
    (HNNExtension.of_injective (ascendingEquiv hσ) (by simpa [t, of, mul_assoc] using h1)) ▸ hs
  clear heq h1 hx hs s a b
  induction a' generalizing g with
  | zero => exact hpowS
  | succ _ ih => rw [Function.iterate_succ_apply] at hpowS; exact (hS g).mp (ih (σ g) hpowS)
/-- Base-group intersection for an ascending HNN extension over a strictly `σ`-invariant `S ≤ G`. -/
theorem inf_of_range_sup_zpowers_t_of_ascending {σ : G →* G} (hσ : Function.Injective σ)
    {S : Subgroup G} (hS : ∀ g : G, σ g ∈ S ↔ g ∈ S) :
    (HNNExtension.of (φ := ascendingEquiv hσ)).range ⊓
      (S.map (HNNExtension.of (φ := ascendingEquiv hσ)) ⊔ Subgroup.zpowers HNNExtension.t) =
      S.map (HNNExtension.of (φ := ascendingEquiv hσ)) :=
  le_antisymm
    (by rintro _ ⟨⟨g, rfl⟩, hx⟩
        exact ⟨g, (mem_sup_zpowers_t_iff_of_ascending hσ hS 0 0 g).mp (by simpa using hx), rfl⟩)
    (by rintro _ ⟨s, hs, rfl⟩; exact ⟨⟨s, rfl⟩, Subgroup.mem_sup_left ⟨s, hs, rfl⟩⟩)
private lemma mem_sup_zpowers_t_mul_of_range_iff_of_ascending {σ : G →* G}
    (hσ : Function.Injective σ) {S : Subgroup G} (hS : ∀ g : G, σ g ∈ S ↔ g ∈ S)
    (a b : ℕ) (g : G) :
    (HNNExtension.t : HNNExtension G ⊤ σ.range (ascendingEquiv hσ)) ^ (-(a : ℤ)) *
        HNNExtension.of g * HNNExtension.t ^ (b : ℤ) ∈
      ((S.map (HNNExtension.of (φ := ascendingEquiv hσ)) ⊔ Subgroup.zpowers HNNExtension.t :
          Subgroup _) : Set _) *
        ((HNNExtension.of (φ := ascendingEquiv hσ)).range :
          Set (HNNExtension G ⊤ σ.range (ascendingEquiv hσ))) ↔
      g ∈ (S : Set G) * Set.range (σ^[b]) := by
  let t : HNNExtension G ⊤ σ.range (ascendingEquiv hσ) := HNNExtension.t
  let of := HNNExtension.of (φ := ascendingEquiv hσ)
  refine ⟨?_, ?_⟩
  · rintro ⟨l, hl, _, ⟨h, rfl⟩, heq⟩; change l * of h = _ at heq
    have hl' : l = t ^ (-(a : ℤ)) * of (g * σ^[b] h⁻¹) * t ^ (b : ℤ) := by
      have h1 := congrArg (· * of h⁻¹) heq
      rw [mul_assoc, mul_assoc, t_pow_mul_of_ascending hσ] at h1
      simpa [t, of, map_mul, mul_assoc] using h1
    have hinv : σ^[b] h⁻¹ = (σ^[b] h)⁻¹ := map_inv ((Monoid.End.equiv G).symm σ ^ b) h
    exact ⟨g * σ^[b] h⁻¹, (mem_sup_zpowers_t_iff_of_ascending hσ hS a b _).mp (hl' ▸ hl),
      σ^[b] h, ⟨h, rfl⟩, by rw [hinv]; group⟩
  · rintro ⟨s, hs, _, ⟨h, rfl⟩, rfl⟩
    refine ⟨t ^ (-(a : ℤ)) * of s * t ^ (b : ℤ),
      (mem_sup_zpowers_t_iff_of_ascending hσ hS a b s).mpr hs, of h, ⟨h, rfl⟩, ?_⟩
    change t ^ (-(a : ℤ)) * of s * t ^ (b : ℤ) * of h =
      t ^ (-(a : ℤ)) * of (s * σ^[b] h) * t ^ (b : ℤ)
    rw [mul_assoc, mul_assoc, t_pow_mul_of_ascending hσ, map_mul]; simp [t, of, mul_assoc]
private lemma computable_iterate {α : Type*} [Primcodable α] {f : α → α} (hf : Computable f) :
    Computable₂ (Nat.iterate f) :=
  (Computable.nat_rec (α := ℕ × α) (σ := α) Computable.fst Computable.snd
    ((hf.comp (Computable.snd.comp Computable.snd)).to₂)).of_eq fun ⟨n, _⟩ ↦ by
    induction n with | zero => rfl | succ _ ih => simp [Function.iterate_succ_apply', ih]
private def ascStep {α : Type*} (fσ : FreeGroup α → FreeGroup α)
    (acc : (ℕ × ℕ) × FreeGroup α) (c : Option α × Bool) : (ℕ × ℕ) × FreeGroup α :=
  Option.casesOn c.1
    (cond c.2 ((acc.1.1, acc.1.2 + 1), acc.2)
      (match acc.1.2 with | 0 => ((acc.1.1 + 1, 0), fσ acc.2) | b' + 1 => ((acc.1.1, b'), acc.2)))
    fun a ↦ (acc.1, acc.2 * fσ^[acc.1.2] (FreeGroup.mk [(a, c.2)]))
private lemma computable_ascStep_none {α : Type*} [Primcodable α]
    {fσ : FreeGroup α → FreeGroup α} (hfσ : Computable fσ) :
    Computable fun x : ((ℕ × ℕ) × FreeGroup α) × (Option α × Bool) ↦
      cond x.2.2 ((x.1.1.1, x.1.1.2 + 1), x.1.2)
        (match x.1.1.2 with
        | 0 => ((x.1.1.1 + 1, 0), fσ x.1.2) | b' + 1 => ((x.1.1.1, b'), x.1.2)) := by
  let S := (ℕ × ℕ) × FreeGroup α; let C := Option α × Bool
  have ha : Computable fun x : S × C ↦ x.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hb : Computable fun x : S × C ↦ x.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hw : Computable fun x : S × C ↦ x.1.2 := Computable.snd.comp Computable.fst
  have hnat : Computable fun x : S × C ↦ match x.1.1.2 with
      | 0 => ((x.1.1.1 + 1, 0), fσ x.1.2) | b' + 1 => ((x.1.1.1, b'), x.1.2) :=
    (Computable.nat_rec (α := S × C) (σ := S) hb
      (((Primrec.succ.to_comp.comp ha).pair (Computable.const 0)).pair (hfσ.comp hw))
      ((((ha.comp Computable.fst).pair (Computable.fst.comp Computable.snd)).pair
        (hw.comp Computable.fst)).to₂)).of_eq fun ⟨⟨⟨_, b⟩, _⟩, _⟩ ↦ by cases b <;> rfl
  exact Computable.cond (Computable.snd.comp Computable.snd)
    ((ha.pair (Primrec.succ.to_comp.comp hb)).pair hw) hnat
private lemma computable_ascStep_some {α : Type*} [Primcodable α]
    {fσ : FreeGroup α → FreeGroup α} (hfσ : Computable fσ) :
    Computable₂ fun (x : ((ℕ × ℕ) × FreeGroup α) × (Option α × Bool)) (a : α) ↦
      (x.1.1, x.1.2 * fσ^[x.1.1.2] (FreeGroup.mk [(a, x.2.2)])) := by
  let S := (ℕ × ℕ) × FreeGroup α; let C := Option α × Bool
  have hmk : Computable fun q : (S × C) × α ↦ FreeGroup.mk [(q.2, q.1.2.2)] :=
    FreeGroup.computable_mk.comp (Computable.list_cons.comp
      (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)))
      (Computable.const []))
  have hb : Computable fun q : (S × C) × α ↦ q.1.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  exact (Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
    ((Computable.snd.comp (Computable.fst.comp Computable.fst)).mul
      ((computable_iterate hfσ).comp hb hmk))
private lemma computable_ascStep {α : Type*} [Primcodable α] {fσ : FreeGroup α → FreeGroup α}
    (hfσ : Computable fσ) : Computable₂ (ascStep fσ) :=
  Computable.option_casesOn
    (Computable.fst.comp (Computable.snd (α := (ℕ × ℕ) × FreeGroup α) (β := Option α × Bool)))
    (computable_ascStep_none hfσ) (computable_ascStep_some hfσ)
private lemma exists_computable_ascending_hnn_reduce {α : Type*} [Primcodable α]
    (φG : FreeGroup α →* G) {σ : G →* G} (hσ : Function.Injective σ)
    (fσ : FreeGroup α → FreeGroup α) (hfσ : Computable fσ) (hspec : ∀ w, φG (fσ w) = σ (φG w)) :
    ∃ red : FreeGroup (Option α) → (ℕ × ℕ) × FreeGroup α, Computable red ∧ ∀ w,
      hnnWordHom φG (ascendingEquiv hσ) w = HNNExtension.t ^ (-((red w).1.1 : ℤ)) *
        HNNExtension.of (φG (red w).2) * HNNExtension.t ^ ((red w).1.2 : ℤ) := by
  let t : HNNExtension G ⊤ σ.range (ascendingEquiv hσ) := HNNExtension.t
  let of := HNNExtension.of (φ := ascendingEquiv hσ)
  let eval : (ℕ × ℕ) × FreeGroup α → HNNExtension G ⊤ σ.range (ascendingEquiv hσ) :=
    fun p ↦ t ^ (-(p.1.1 : ℤ)) * of (φG p.2) * t ^ (p.1.2 : ℤ)
  have hiter : ∀ k u, φG (fσ^[k] u) = σ^[k] (φG u) := fun k u ↦ by
    induction k with
    | zero => rfl
    | succ _ ih => rw [Function.iterate_succ_apply', hspec, ih, Function.iterate_succ_apply']
  have hstep : ∀ acc c, eval (ascStep fσ acc c) =
      eval acc * hnnWordHom φG (ascendingEquiv hσ) (FreeGroup.mk [c]) := fun ⟨⟨a, b⟩, u⟩ ⟨o, s⟩ ↦ by
    cases o with
    | some x =>
      have hlet : hnnWordHom φG (ascendingEquiv hσ) (FreeGroup.mk [(some x, s)]) =
          of (φG (FreeGroup.mk [(x, s)])) := by
        cases s
        · change hnnWordHom φG _ (FreeGroup.of (some x))⁻¹ = of (φG (FreeGroup.of x)⁻¹); simp [of]
        · change hnnWordHom φG _ (FreeGroup.of (some x)) = of (φG (FreeGroup.of x)); simp [of]
      simp only [eval, ascStep, hlet, map_mul, hiter]
      rw [mul_assoc, mul_assoc, ← t_pow_mul_of_ascending hσ]; simp [t, of, mul_assoc]
    | none =>
      cases s
      · rw [show hnnWordHom φG (ascendingEquiv hσ) (FreeGroup.mk [(none, false)]) = t⁻¹ by
          change hnnWordHom φG _ (FreeGroup.of none)⁻¹ = _; simp [t]]
        cases b with
        | zero =>
          change t ^ (-((a + 1 : ℕ) : ℤ)) * of (φG (fσ u)) * t ^ ((0 : ℕ) : ℤ) = _
          have h1 : of (φG u) * t⁻¹ = t⁻¹ * of (σ (φG u)) := by
            simpa [t, of] using HNNExtension.of_mul_inv_t (φ := ascendingEquiv hσ) ⟨φG u, trivial⟩
          simp only [eval, Nat.cast_add, Nat.cast_one, neg_add, zpow_add, zpow_neg_one,
            Nat.cast_zero, zpow_zero, mul_one, hspec]; rw [mul_assoc, ← h1, ← mul_assoc]
        | succ b' =>
          change t ^ (-(a : ℤ)) * of (φG u) * t ^ (b' : ℤ) = _
          simp only [eval, Nat.cast_succ, zpow_add_one, mul_assoc, mul_inv_cancel, mul_one]
      · rw [show hnnWordHom φG (ascendingEquiv hσ) (FreeGroup.mk [(none, true)]) = t by
          change hnnWordHom φG _ (FreeGroup.of none) = _; simp [t]]
        simp only [eval, ascStep, Bool.cond_true, Nat.cast_add, Nat.cast_one, zpow_add_one,
          mul_assoc]
  have hfold : ∀ l, hnnWordHom φG (ascendingEquiv hσ) (FreeGroup.mk l) =
      eval (l.foldl (ascStep fσ) ((0, 0), 1)) := fun l ↦
    List.reverseRecOn l (by change hnnWordHom φG _ 1 = _; simp [eval]) fun l' c ih ↦ by
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hstep, ← ih,
        show FreeGroup.mk (l' ++ [c]) = FreeGroup.mk l' * FreeGroup.mk [c] from rfl, map_mul]
  have hstepC : Computable₂ fun (_ : FreeGroup (Option α))
      (p : ((ℕ × ℕ) × FreeGroup α) × (Option α × Bool)) ↦ ascStep fσ p.1 p.2 :=
    (computable_ascStep hfσ).comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)
  exact ⟨fun w ↦ w.primToWord.foldl (ascStep fσ) ((0, 0), 1),
    Computable.list_foldl FreeGroup.computable_primToWord (Computable.const ((0, 0), 1)) hstepC,
    fun w ↦ by have h := hfold w.primToWord; rwa [FreeGroup.mk_primToWord] at h⟩
/-- Decidability of `S.map of ⊔ zpowers t` in an ascending HNN extension. -/
theorem hasDecidableMem_sup_zpowers_t_of_ascending {α : Type*} [Finite α] [Primcodable α]
    {φG : FreeGroup α →* G} (hφG : Function.Surjective φG)
    {σ : G →* G} (hσ : Function.Injective σ)
    (fσ : FreeGroup α → FreeGroup α) (hfσ : Computable fσ) (hspec : ∀ w, φG (fσ w) = σ (φG w))
    {S : Subgroup G} (hS_iff : ∀ g : G, σ g ∈ S ↔ g ∈ S) (hS : Group.HasDecidableMem (S : Set G)) :
    Group.HasDecidableMem
      ((S.map (HNNExtension.of (φ := ascendingEquiv hσ)) ⊔ Subgroup.zpowers HNNExtension.t :
          Subgroup _) : Set (HNNExtension G ⊤ σ.range (ascendingEquiv hσ))) := by
  obtain ⟨red, hred_c, hred_spec⟩ := exists_computable_ascending_hnn_reduce φG hσ fσ hfσ hspec
  rw [Group.hasDecidableMem_iff_of_surjective (hnnWordHom_surjective φG (ascendingEquiv hσ) hφG)]
  exact computablePred_comap (Computable.snd.comp hred_c)
    ((Group.hasDecidableMem_iff_of_surjective hφG).mp hS) fun w ↦ by
    rw [SetLike.mem_coe, SetLike.mem_coe, hred_spec w, mem_sup_zpowers_t_iff_of_ascending hσ hS_iff]
/-- Decidability of `of.range * (S.map of ⊔ zpowers t)` in an ascending HNN extension. -/
theorem hasDecidableMem_of_range_mul_sup_zpowers_t_of_ascending {α : Type*} [Finite α]
    [Primcodable α] {φG : FreeGroup α →* G} (hφG : Function.Surjective φG)
    {σ : G →* G} (hσ : Function.Injective σ)
    (fσ : FreeGroup α → FreeGroup α) (hfσ : Computable fσ) (hspec : ∀ w, φG (fσ w) = σ (φG w))
    {S : Subgroup G} (hS_iff : ∀ g : G, σ g ∈ S ↔ g ∈ S)
    (hprod : ComputablePred fun p : ℕ × FreeGroup α ↦
      φG p.2 ∈ (S : Set G) * Set.range (σ^[p.1])) :
    Group.HasDecidableMem
      ((((HNNExtension.of (φ := ascendingEquiv hσ)).range : Subgroup _) : Set _) *
        ((S.map (HNNExtension.of (φ := ascendingEquiv hσ)) ⊔ Subgroup.zpowers HNNExtension.t :
            Subgroup _) : Set (HNNExtension G ⊤ σ.range (ascendingEquiv hσ)))) := by
  rw [Group.hasDecidableMem_mul_subgroup_comm]
  obtain ⟨red, hred_c, hred_spec⟩ := exists_computable_ascending_hnn_reduce φG hσ fσ hfσ hspec
  rw [Group.hasDecidableMem_iff_of_surjective (hnnWordHom_surjective φG (ascendingEquiv hσ) hφG)]
  exact computablePred_comap
    ((Computable.snd.comp (Computable.fst.comp hred_c)).pair (Computable.snd.comp hred_c))
    hprod fun w ↦ by
    rw [hred_spec w, mem_sup_zpowers_t_mul_of_range_iff_of_ascending hσ hS_iff]
end AscendingHNN
/-! ### 5. Affine Scaling HNNs, `doubleHNN`, Coordinate Box Witnesses, and `wordScaleHNN` -/
section ScalingAndBoxes
private def scaleVecMulHom (m : ℕ) (j : Fin m) (q : ℕ) :
    (Fin m → Multiplicative ℤ) →* (Fin m → Multiplicative ℤ) where
  toFun f i := if i = j then (f i) ^ q else f i
  map_one' := by ext i; split_ifs <;> simp
  map_mul' _ _ := by ext i; by_cases h : i = j <;> simp [h, mul_pow]
private def scaleHom (m : ℕ) (j : Fin m) (q : ℕ) (r : ℤ) : HigmanBase m →* HigmanBase m :=
  Monoid.Coprod.lift (zpowersHom (HigmanBase m) (conjC m (Pi.single j r)))
    (Monoid.Coprod.inr.comp (scaleVecMulHom m j q))
private lemma scaleHom_baseVec (m : ℕ) (j : Fin m) (q : ℕ) (r : ℤ) (v : Fin m → ℤ) :
    scaleHom m j q r (baseVec m v) = baseVec m (Function.update v j ((q : ℤ) * v j)) := by
  simp only [scaleHom, baseVec_def, Monoid.Coprod.lift_apply_inr, MonoidHom.comp_apply,
    scaleVecMulHom, MonoidHom.coe_mk, OneHom.coe_mk]
  congr 1; ext i; by_cases hi : i = j <;> simp [hi, ← ofAdd_nsmul]
private lemma scaleHom_conjC (m : ℕ) (j : Fin m) (q : ℕ) (r : ℤ) (v : Fin m → ℤ) :
    scaleHom m j q r (conjC m v) = conjC m (Function.update v j ((q : ℤ) * v j + r)) := by
  rw [conjC_def, map_mul, map_mul, map_inv, show scaleHom m j q r (baseC m) =
    conjC m (Pi.single j r) by simp [scaleHom, baseC_def], scaleHom_baseVec]
  have h := baseVec_mul_conjC_mul_inv m (-(Function.update v j ((q : ℤ) * v j))) (Pi.single j r)
  simp only [baseVec_neg, inv_inv, sub_neg_eq_add] at h
  rw [h]; congr 1; ext i; by_cases hi : i = j <;> [(subst hi; simp [add_comm]); simp [hi]]
private def geomSum (q : ℕ) : ℕ → ℤ | 0 => 0 | b + 1 => (q : ℤ) * geomSum q b + 1
private lemma affine_update_injective (m : ℕ) (j : Fin m) {M : ℤ} (hM : M ≠ 0) (c : ℤ) :
    Function.Injective (fun v : Fin m → ℤ ↦ Function.update v j (M * v j + c)) := fun _ _ huv ↦ by
  ext i; by_cases hi : i = j
  · subst hi; have h := congrFun huv i; simp only [Function.update_self] at h
    exact mul_left_cancel₀ hM (add_right_cancel h)
  · simpa [hi] using congrFun huv i
private lemma scaleHom_pow_baseVec (m : ℕ) (j : Fin m) (q : ℕ) (r : ℤ) (b : ℕ) (v : Fin m → ℤ) :
    (scaleHom m j q r)^[b] (baseVec m v) =
      baseVec m (Function.update v j ((q : ℤ) ^ b * v j)) := by
  induction b with | zero => simp | succ _ ih =>
    rw [Function.iterate_succ_apply', ih, scaleHom_baseVec,
      Function.update_idem, Function.update_self, pow_succ', mul_assoc]
private lemma scaleHom_pow_conjC (m : ℕ) (j : Fin m) (q : ℕ) (r : ℤ) (b : ℕ) (v : Fin m → ℤ) :
    (scaleHom m j q r)^[b] (conjC m v) =
      conjC m (Function.update v j ((q : ℤ) ^ b * v j + r * geomSum q b)) := by
  induction b with | zero => simp [geomSum] | succ _ ih =>
    rw [Function.iterate_succ_apply', ih, scaleHom_conjC,
      Function.update_idem, Function.update_self, geomSum, pow_succ']
    congr 1; ext i; by_cases hi : i = j <;> [(subst hi; simp only [Function.update_self]; ring);
      simp [hi]]
private lemma scaleHom_injective (m : ℕ) (j : Fin m) (q : ℕ) (hq : 0 < q) (r : ℤ) :
    Function.Injective (scaleHom m j q r) :=
  let hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  higmanBase_affine_injective (scaleHom m j q r) _ _
    (by simpa using affine_update_injective m j hq0 0) (affine_update_injective m j hq0 r)
    (scaleHom_baseVec m j q r) (scaleHom_conjC m j q r)
private lemma mem_scaleHom_pow_range_iff (m : ℕ) (j : Fin m) (q : ℕ) (hq : 0 < q) (r : ℤ) (b : ℕ)
    (g : HigmanBase m) :
    g ∈ (Monoid.End.equiv (HigmanBase m)
          ((Monoid.End.equiv (HigmanBase m)).symm (scaleHom m j q r) ^ b)).range ↔
      ((q : ℤ) ^ b) ∣ Multiplicative.toAdd (higmanBaseEquiv m g).right j ∧
      (higmanBaseEquiv m g).left ∈ Subgroup.closure (FreeGroup.of ''
        {v : Fin m → ℤ | ((q : ℤ) ^ b) ∣ (v j - r * geomSum q b)}) := by
  set M : ℤ := (q : ℤ) ^ b; set c : ℤ := r * geomSum q b
  have hM0 : M ≠ 0 := pow_ne_zero b (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq))
  exact higmanBase_affine_mem_range
    (Monoid.End.equiv (HigmanBase m)
      ((Monoid.End.equiv (HigmanBase m)).symm (scaleHom m j q r) ^ b))
    (fun v ↦ Function.update v j (M * v j)) (fun v ↦ Function.update v j (M * v j + c))
    (affine_update_injective m j hM0 c) (scaleHom_pow_baseVec m j q r b)
    (scaleHom_pow_conjC m j q r b) (fun u ↦ M ∣ u j) (fun u ↦ M ∣ (u j - c))
    (fun u ↦ Function.update u j (u j / M)) (fun u ↦ Function.update u j ((u j - c) / M))
    (fun v ↦ ⟨v j, by simp⟩) (fun u ⟨t, ht⟩ ↦ by
      ext i; by_cases hi : i = j
      · subst hi; simp only [Function.update_self]
        rw [ht, mul_comm M t, Int.mul_ediv_cancel _ hM0, mul_comm]
      · simp [hi]) (fun v ↦ ⟨v j, by simp⟩) (fun u ⟨t, ht⟩ ↦ by
      ext i; by_cases hi : i = j
      · subst hi; simp only [Function.update_self]
        rw [ht, mul_comm M t, Int.mul_ediv_cancel _ hM0]; linarith
      · simp [hi]) g
private lemma computable_int_natAbs : Computable (Int.natAbs : ℤ → ℕ) :=
  ((Primrec.nat_div.comp (Primrec.nat_add.comp Primrec.encode (Primrec.const 1))
    (Primrec.const 2)).to_comp).of_eq fun z ↦ by
    cases z with
    | ofNat n => change (2 * n + 1) / 2 = n; omega
    | negSucc n => change (2 * n + 1 + 1) / 2 = n + 1; omega
private lemma computablePred_int_nonneg : ComputablePred fun z : ℤ ↦ 0 ≤ z :=
  ((Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)).to_comp.computablePred_eq
    (Computable.const 0)).of_eq fun z ↦ by
    cases z with
    | ofNat n => change (2 * n) % 2 = 0 ↔ _; simp
    | negSucc n => change (2 * n + 1) % 2 = 0 ↔ _; simp
private lemma computable_geomSum (q : ℕ) : Computable (geomSum q) := by
  have hstep : Computable₂ fun (_ : ℕ) (p : ℕ × ℤ) ↦ (q : ℤ) * p.2 + 1 :=
    ((Computable.const (q : ℤ)).mul (Computable.snd.comp Computable.snd)).add (Computable.const 1)
  exact (Computable.nat_rec (α := ℕ) (σ := ℤ) Computable.id (Computable.const 0) hstep).of_eq
    fun b ↦ by induction b with | zero => rfl | succ _ ih =>
      simpa [geomSum] using congrArg (fun x : ℤ ↦ (q : ℤ) * x + 1) ih
private lemma computablePred_pow_dvd (q : ℕ) :
    ComputablePred fun p : ℕ × ℤ ↦ ((q : ℤ) ^ p.1) ∣ p.2 := by
  have hmod : Computable fun p : ℕ × ℤ ↦ p.2.natAbs % (q ^ p.1) :=
    Primrec.nat_mod.to_comp.comp (computable_int_natAbs.comp Computable.snd)
      (Primrec.nat_pow.to_comp.comp (Computable.const q) Computable.fst)
  refine (hmod.computablePred_eq (Computable.const 0)).of_eq fun _ ↦ ?_
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast, Nat.dvd_iff_mod_eq_zero]
private def scaleWordLift (m : ℕ) (j : Fin m) (q : ℕ) (r : ℤ) :
    FreeGroup (Option (Fin m)) →* FreeGroup (Option (Fin m)) :=
  FreeGroup.lift fun o ↦ match o with
    | none => (FreeGroup.of (some j)) ^ (-r) * FreeGroup.of none * (FreeGroup.of (some j)) ^ r
    | some i => if i = j then (FreeGroup.of (some i)) ^ (q : ℤ) else FreeGroup.of (some i)
private lemma scaleWordLift_spec (m : ℕ) (j : Fin m) (q : ℕ) (r : ℤ)
    (w : FreeGroup (Option (Fin m))) :
    higmanBaseSurj m (scaleWordLift m j q r w) = scaleHom m j q r (higmanBaseSurj m w) :=
  DFunLike.congr_fun (FreeGroup.ext_hom
    (f := (higmanBaseSurj m).comp (scaleWordLift m j q r))
    (g := (scaleHom m j q r).comp (higmanBaseSurj m)) fun o ↦ by
      have hzpow : ∀ (i : Fin m) (k : ℤ),
          baseVec m (Pi.single i (1 : ℤ)) ^ k = baseVec m (Pi.single i k) := fun i k ↦ by
        rw [baseVec_def, baseVec_def, ← map_zpow (Monoid.Coprod.inr : _ →* HigmanBase m)]
        congr 1; ext t; change Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ℤ) i 1 t) ^ k =
          Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ℤ) i k t)
        rw [← ofAdd_zsmul]; congr 1; by_cases ht : t = i <;> simp [ht]
      cases o with
      | none => simp [scaleWordLift, scaleHom, baseC_def, conjC_def, hzpow]
      | some i =>
        simp only [MonoidHom.comp_apply, higmanBaseSurj_of_some, scaleHom_baseVec]
        rw [show scaleWordLift m j q r (FreeGroup.of (some i)) =
          if i = j then (FreeGroup.of (some i)) ^ (q : ℤ) else FreeGroup.of (some i) by
            simp [scaleWordLift]]
        split_ifs with hi
        · subst hi; rw [map_zpow, higmanBaseSurj_of_some, hzpow]
          congr 1; ext k; by_cases hk : k = i <;> simp [hk]
        · rw [higmanBaseSurj_of_some]
          congr 1; ext k; by_cases hk : k = j <;> [(subst hk; simp [Ne.symm hi]); simp [hk]]) w
private lemma computablePred_scaleHom_pow_cond (m : ℕ) (j : Fin m) (q : ℕ) (r : ℤ) :
    ComputablePred fun p : ℕ × (Fin m → ℤ) ↦
      p.2 ∈ {v : Fin m → ℤ | ((q : ℤ) ^ p.1) ∣ (v j - r * geomSum q p.1)} :=
  computablePred_comap (Computable.fst.pair (((computable_finVec_eval j).comp Computable.snd).sub
    ((Computable.const r).mul ((computable_geomSum q).comp Computable.fst))))
    (computablePred_pow_dvd q) fun _ ↦ Iff.rfl
private lemma computablePred_scaleHom_pow_freePart (m : ℕ) (j : Fin m) (q : ℕ) (r : ℤ)
    {X : Set (Fin m → ℤ)} (hX : ComputablePred (· ∈ X)) :
    ComputablePred fun p : ℕ × FreeGroup (Option (Fin m)) ↦
      (higmanBaseNF m p.2).1 ∈
        (Subgroup.closure (FreeGroup.of '' X) : Set (FreeGroup (Fin m → ℤ))) *
          (Subgroup.closure (FreeGroup.of ''
            {v : Fin m → ℤ | ((q : ℤ) ^ p.1) ∣ (v j - r * geomSum q p.1)}) :
            Set (FreeGroup (Fin m → ℤ))) :=
  computablePred_comap (Computable.fst.pair
      ((Computable.fst.comp (computable_higmanBaseNF m)).comp Computable.snd))
    (computablePred_freeGroup_mul_closure_of_image_param (X := fun _ : ℕ ↦ X)
      (Y := fun b : ℕ ↦ {v : Fin m → ℤ | ((q : ℤ) ^ b) ∣ (v j - r * geomSum q b)})
      (computablePred_comap Computable.snd hX fun _ ↦ Iff.rfl)
      (computablePred_scaleHom_pow_cond m j q r)) fun _ ↦ Iff.rfl
private lemma computablePred_conjSubgroup_mul_scaleHom_pow (m : ℕ) (j : Fin m) (q : ℕ)
    (hq : 0 < q) (r : ℤ) {X : Set (Fin m → ℤ)} (hX : ComputablePred (· ∈ X)) :
    ComputablePred fun p : ℕ × FreeGroup (Option (Fin m)) ↦
      higmanBaseSurj m p.2 ∈ (conjSubgroup m X : Set (HigmanBase m)) *
        Set.range ((scaleHom m j q r)^[p.1]) := by
  have h1 : ComputablePred fun p : ℕ × FreeGroup (Option (Fin m)) ↦
      ((q : ℤ) ^ p.1) ∣ (higmanBaseNF m p.2).2 j :=
    computablePred_comap (Computable.fst.pair ((computable_finVec_eval j).comp
      ((Computable.snd.comp (computable_higmanBaseNF m)).comp Computable.snd)))
      (computablePred_pow_dvd q) fun _ ↦ Iff.rfl
  refine (h1.and (computablePred_scaleHom_pow_freePart m j q r hX)).of_eq fun ⟨b, _⟩ ↦ ?_
  have hR : ((Monoid.End.equiv (HigmanBase m)
        ((Monoid.End.equiv (HigmanBase m)).symm (scaleHom m j q r) ^ b)).range :
        Set (HigmanBase m)) = Set.range ((scaleHom m j q r)^[b]) :=
    MonoidHom.coe_range _
  rw [← hR, mem_conjSubgroup_mul_of_semidirect m X
    {v : Fin m → ℤ | ((q : ℤ) ^ b) ∣ (v j - r * geomSum q b)}
    (fun u ↦ ((q : ℤ) ^ b) ∣ u j)
    (Monoid.End.equiv (HigmanBase m)
      ((Monoid.End.equiv (HigmanBase m)).symm (scaleHom m j q r) ^ b)).range
    (mem_scaleHom_pow_range_iff m j q hq r b), higmanBaseNF_spec]; simp
private lemma hasDecidableMem_scaleHom_range (m : ℕ) (j : Fin m) (q : ℕ) (hq : 0 < q) (r : ℤ) :
    Group.HasDecidableMem ((scaleHom m j q r).range : Set (HigmanBase m)) := by
  rw [Group.hasDecidableMem_iff_of_surjective (higmanBaseSurj_surjective m)]
  exact computablePred_comap ((Computable.const 1).pair Computable.id)
    (computablePred_conjSubgroup_mul_scaleHom_pow m j q hq r Set.finite_empty.computablePred)
    fun _ ↦ by
      rw [show conjSubgroup m ∅ = ⊥ by simp [conjSubgroup_def], bot_mul_set_eq]; simp
private lemma scaleHNN_basic_props (m : ℕ) (j : Fin m) (q : ℕ) (hq : 0 < q) (r : ℤ) :
    let e := ascendingEquiv (scaleHom_injective m j q hq r)
    Group.IsFinitelyPresented (HNNExtension (HigmanBase m) ⊤ (scaleHom m j q r).range e) ∧
    Group.HasSolvableWordProblem (HNNExtension (HigmanBase m) ⊤ (scaleHom m j q r).range e) ∧
    Group.HasDecidableMem ((HNNExtension.of (φ := e)).range :
      Set (HNNExtension (HigmanBase m) ⊤ (scaleHom m j q r).range e)) := by
  have : Group.IsFinitelyPresented (HigmanBase m) := isFinitelyPresented_higmanBase m
  have : Group.FG (HigmanBase m) := (hasSolvableWordProblem_higmanBase m).fg
  have : Group.FG (⊤ : Subgroup (HigmanBase m)) := let e := Subgroup.topEquiv (G := HigmanBase m)
    Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have htop : Group.HasDecidableMem ((⊤ : Subgroup (HigmanBase m)) : Set (HigmanBase m)) := by
    simpa using Group.hasDecidableMem_univ (G := HigmanBase m)
  have hr := hasDecidableMem_scaleHom_range m j q hq r
  exact ⟨isFinitelyPresented_hnnExtension ⊤ _ _,
    hasSolvableWordProblem_hnnExtension ⊤ _ _ (hasSolvableWordProblem_higmanBase m) htop hr,
    hasDecidableMem_of_range_hnnExtension ⊤ _ _ (hasSolvableWordProblem_higmanBase m) htop hr⟩
/-- Binary-doubling endomorphism of `HigmanBase m` on coordinate `j` with bit `δ : Bool`. -/
def doubleHom (m : ℕ) (j : Fin m) (δ : Bool) : HigmanBase m →* HigmanBase m :=
  scaleHom m j 2 (if δ then 1 else 0)
/-- `doubleHom m j δ (baseVec m v) = baseVec m (Function.update v j (2 * v j))`. -/
@[simp] theorem doubleHom_baseVec (m : ℕ) (j : Fin m) (δ : Bool) (v : Fin m → ℤ) :
    doubleHom m j δ (baseVec m v) = baseVec m (Function.update v j (2 * v j)) :=
  scaleHom_baseVec m j 2 (if δ then 1 else 0) v
/-- `doubleHom m j δ (conjC m v) = conjC m (Function.update v j (2 * v j + bit))`. -/
@[simp] theorem doubleHom_conjC (m : ℕ) (j : Fin m) (δ : Bool) (v : Fin m → ℤ) :
    doubleHom m j δ (conjC m v) =
      conjC m (Function.update v j (2 * v j + if δ then 1 else 0)) :=
  scaleHom_conjC m j 2 (if δ then 1 else 0) v
/-- `doubleHom m j δ` is injective. -/
theorem doubleHom_injective (m : ℕ) (j : Fin m) (δ : Bool) :
    Function.Injective (doubleHom m j δ) :=
  scaleHom_injective m j 2 (by norm_num) (if δ then 1 else 0)
/-- Subgroup isomorphism `(⊤ : Subgroup (HigmanBase m)) ≃* (doubleHom m j δ).range`. -/
noncomputable def doubleEquiv (m : ℕ) (j : Fin m) (δ : Bool) :
    (⊤ : Subgroup (HigmanBase m)) ≃* (doubleHom m j δ).range :=
  ascendingEquiv (doubleHom_injective m j δ)
/-- One-letter binary-doubling ascending HNN extension of `HigmanBase m`. -/
abbrev doubleHNN (m : ℕ) (j : Fin m) (δ : Bool) : Type :=
  HNNExtension (HigmanBase m) ⊤ (doubleHom m j δ).range (doubleEquiv m j δ)
/-- `doubleHNN m j δ` is finitely presented. -/
theorem isFinitelyPresented_doubleHNN (m : ℕ) (j : Fin m) (δ : Bool) :
    Group.IsFinitelyPresented (doubleHNN m j δ) :=
  (scaleHNN_basic_props m j 2 (by norm_num) (if δ then 1 else 0)).1
/-- `doubleHNN m j δ` has solvable word problem. -/
theorem hasSolvableWordProblem_doubleHNN (m : ℕ) (j : Fin m) (δ : Bool) :
    Group.HasSolvableWordProblem (doubleHNN m j δ) :=
  (scaleHNN_basic_props m j 2 (by norm_num) (if δ then 1 else 0)).2.1
/-- Base-group membership `HNNExtension.of.range` is decidable in `doubleHNN m j δ`. -/
theorem hasDecidableMem_of_range_doubleHNN (m : ℕ) (j : Fin m) (δ : Bool) :
    Group.HasDecidableMem (((HNNExtension.of : HigmanBase m →* doubleHNN m j δ).range :
      Subgroup _) : Set (doubleHNN m j δ)) :=
  (scaleHNN_basic_props m j 2 (by norm_num) (if δ then 1 else 0)).2.2
/-- Origin-anchored coordinate box `{v | (∀ i ∈ fixed, v i = 0) ∧ (∀ i ∉ fixed, 0 ≤ v i)}`. -/
def boxSet (m : ℕ) (fixed : Finset (Fin m)) : Set (Fin m → ℤ) :=
  {v : Fin m → ℤ | (∀ i ∈ fixed, v i = 0) ∧ (∀ i ∉ fixed, 0 ≤ v i)}
/-- Membership characterization of `ClaphamEmbedding.boxSet`. -/
theorem mem_boxSet_iff (m : ℕ) (fixed : Finset (Fin m)) (v : Fin m → ℤ) :
    v ∈ boxSet m fixed ↔ (∀ i ∈ fixed, v i = 0) ∧ (∀ i ∉ fixed, 0 ≤ v i) := Iff.rfl
private lemma computablePred_boxSet (m : ℕ) (fixed : Finset (Fin m)) :
    ComputablePred (· ∈ boxSet m fixed) := by
  have hcoord : ∀ i : Fin m, ComputablePred fun v : Fin m → ℤ ↦
      if i ∈ fixed then v i = 0 else 0 ≤ v i := fun i ↦ by
    by_cases hi : i ∈ fixed <;> simp only [hi, ↓reduceIte]
    · exact (computable_finVec_eval i).computablePred_eq (Computable.const 0)
    · exact computablePred_comap (computable_finVec_eval i) computablePred_int_nonneg
        fun _ ↦ Iff.rfl
  have hall : ∀ s : Finset (Fin m), ComputablePred fun v : Fin m → ℤ ↦
      ∀ i ∈ s, if i ∈ fixed then v i = 0 else 0 ≤ v i := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => exact (Computable.computablePred (p := fun _ : Fin m → ℤ ↦ True)
        (Computable.const true)).of_eq fun _ ↦ by simp
    | cons a _ _ ih => exact ((hcoord a).and ih).of_eq fun _ ↦ by simp
  exact (hall Finset.univ).of_eq fun v ↦ by
    simp only [Finset.mem_univ, forall_true_left, mem_boxSet_iff]
    exact ⟨fun h ↦ ⟨fun i hi ↦ by simpa [hi] using h i, fun i hi ↦ by simpa [hi] using h i⟩,
      fun ⟨h1, h2⟩ i ↦ by by_cases hi : i ∈ fixed <;> simp [hi, h1, h2]⟩
private lemma doubleHom_mem_conjSubgroup_boxSet_iff (m : ℕ) (fixed : Finset (Fin m))
    {j : Fin m} (hj : j ∉ fixed) (δ : Bool) (g : HigmanBase m) :
    doubleHom m j δ g ∈ conjSubgroup m (boxSet m fixed) ↔ g ∈ conjSubgroup m (boxSet m fixed) := by
  set d : ℤ := if δ then 1 else 0
  rw [mem_conjSubgroup_iff, mem_conjSubgroup_iff, higmanBase_affine_equiv (doubleHom m j δ)
    (fun v ↦ Function.update v j (2 * v j)) (fun v ↦ Function.update v j (2 * v j + d))
    (doubleHom_baseVec m j δ) (doubleHom_conjC m j δ) g]
  dsimp only; refine and_congr ?_ ?_
  · rw [ofAdd_eq_one, ← toAdd_eq_zero]
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by ext i; by_cases hi : i = j <;> simp [hi, h]⟩
    by_cases hi : i = j
    · subst hi; have := congrFun h i; simp only [Function.update_self, Pi.zero_apply] at this ⊢
      omega
    · simpa [hi] using congrFun h i
  · rw [freeGroup_toWord_map_of_injective (affine_update_injective m j (by norm_num) d)]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_boxSet_iff]
    refine forall_congr' fun _ ↦ imp_congr_right fun _ ↦
      and_congr (forall_congr' fun i ↦ imp_congr_right fun hi ↦ by
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi); simp [hij])
        (forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_)
    by_cases hij : i = j
    · subst hij; simp only [Function.update_self]
      cases δ <;> simp only [d, Bool.false_eq_true, ↓reduceIte] <;> omega
    · simp [hij]
/-- Single binary-doubling HNN step properties for a coordinate box subgroup. -/
theorem doubleHNN_box_properties (m : ℕ) (fixed : Finset (Fin m)) {j : Fin m} (hj : j ∉ fixed)
    (δ : Bool) :
    let S := conjSubgroup m (boxSet m fixed)
    let L : Subgroup (doubleHNN m j δ) := S.map HNNExtension.of ⊔ Subgroup.zpowers HNNExtension.t
    (HNNExtension.of : HigmanBase m →* doubleHNN m j δ).range ⊓ L = S.map HNNExtension.of ∧
      Group.HasDecidableMem (L : Set (doubleHNN m j δ)) ∧
      Group.HasDecidableMem
        (((HNNExtension.of : HigmanBase m →* doubleHNN m j δ).range : Set _) *
          (L : Set (doubleHNN m j δ))) := by
  dsimp only; have hinv := doubleHom_mem_conjSubgroup_boxSet_iff m fixed hj δ
  exact ⟨inf_of_range_sup_zpowers_t_of_ascending (doubleHom_injective m j δ) hinv,
    hasDecidableMem_sup_zpowers_t_of_ascending (higmanBaseSurj_surjective m)
      (doubleHom_injective m j δ) _ (FreeGroup.computable_lift (Primrec.dom_finite _).to_comp)
      (scaleWordLift_spec m j 2 (if δ then 1 else 0)) hinv
      (hasDecidableMem_conjSubgroup m (computablePred_boxSet m fixed)),
    hasDecidableMem_of_range_mul_sup_zpowers_t_of_ascending (higmanBaseSurj_surjective m)
      (doubleHom_injective m j δ) _ (FreeGroup.computable_lift (Primrec.dom_finite _).to_comp)
      (scaleWordLift_spec m j 2 (if δ then 1 else 0)) hinv
      (computablePred_conjSubgroup_mul_scaleHom_pow m j 2 (by norm_num) (if δ then 1 else 0)
        (computablePred_boxSet m fixed))⟩
private lemma exists_box_amalg_tower (m : ℕ) (fixed : Finset (Fin m)) :
    ∀ ps : List (Fin m × Bool), (∀ p ∈ ps, p.1 ∉ fixed) →
      ∃ (K : Type) (_ : Group K) (_ : Group.IsFinitelyPresented K)
        (ι : HigmanBase m →* K) (L : Subgroup K) (T : Set K),
        Group.HasSolvableWordProblem K ∧ Function.Injective ι ∧ T.Finite ∧
        L = (conjSubgroup m (boxSet m fixed)).map ι ⊔ Subgroup.closure T ∧
        ι.range ⊓ L = (conjSubgroup m (boxSet m fixed)).map ι ∧
        Group.HasDecidableMem (L : Set K) ∧ Group.HasDecidableMem (ι.range : Set K) ∧
        Group.HasDecidableMem ((ι.range : Set K) * (L : Set K)) ∧
        ∀ p ∈ ps, ∃ t ∈ T, ∀ g : HigmanBase m, t * ι g * t⁻¹ = ι (doubleHom m p.1 p.2 g) := by
  set S := conjSubgroup m (boxSet m fixed)
  have : Group.IsFinitelyPresented (HigmanBase m) := isFinitelyPresented_higmanBase m
  have : Group.FG (HigmanBase m) := (hasSolvableWordProblem_higmanBase m).fg
  intro ps; induction ps with
  | nil =>
    intro _
    have htop : ((MonoidHom.id (HigmanBase m)).range : Set (HigmanBase m)) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun g ↦ ⟨g, rfl⟩
    have hmulU :
        ((MonoidHom.id (HigmanBase m)).range : Set (HigmanBase m)) * (S : Set _) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun g ↦ ⟨g, ⟨g, rfl⟩, 1, one_mem _, mul_one g⟩
    exact ⟨HigmanBase m, inferInstance, inferInstance, MonoidHom.id _, S, ∅,
      hasSolvableWordProblem_higmanBase m, Function.injective_id, Set.finite_empty,
      by simp, by ext; simp, hasDecidableMem_conjSubgroup m (computablePred_boxSet m fixed),
      htop ▸ Group.hasDecidableMem_univ, hmulU ▸ Group.hasDecidableMem_univ,
      fun _ hp ↦ (List.not_mem_nil hp).elim⟩
  | cons p _ ih =>
    intro hps; rcases p with ⟨j, δ⟩; have hj : j ∉ fixed := hps (j, δ) (List.mem_cons_self ..)
    obtain ⟨_, _, _, ι₁, L₁, T₁, hWP₁, hι₁, hT₁fin, hL₁eq, hinf₁, hL₁dec, hι₁dec,
      hι₁L₁dec, hconj₁⟩ := ih fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)
    let ι₂ : HigmanBase m →* doubleHNN m j δ := HNNExtension.of
    let L₂ : Subgroup (doubleHNN m j δ) := S.map ι₂ ⊔ Subgroup.zpowers HNNExtension.t
    have : Group.IsFinitelyPresented (doubleHNN m j δ) := isFinitelyPresented_doubleHNN m j δ
    have hWP₂ := hasSolvableWordProblem_doubleHNN m j δ
    have hι₂ : Function.Injective ι₂ := HNNExtension.of_injective _
    have hι₂dec := hasDecidableMem_of_range_doubleHNN m j δ
    obtain ⟨hinf₂, hL₂dec, hι₂L₂dec⟩ := doubleHNN_box_properties m fixed hj δ
    let inl := AmalgProd.inl ι₁ ι₂; let inr := AmalgProd.inr ι₁ ι₂; let ι := inl.comp ι₁
    have : Group.IsFinitelyPresented (AmalgProd ι₁ ι₂) := isFinitelyPresented_amalgProd ι₁ ι₂
    obtain ⟨hinf, hLdec, hιLdec⟩ := hasDecidableMem_sup_amalgProd hWP₁ hWP₂ hι₁ hι₂ hι₁dec hι₂dec
      (by rwa [inf_comm]) (by rwa [inf_comm]) hL₁dec hL₂dec
      ((Group.hasDecidableMem_mul_subgroup_comm _ _).mp hι₁L₁dec)
      ((Group.hasDecidableMem_mul_subgroup_comm _ _).mp hι₂L₂dec)
    refine ⟨AmalgProd ι₁ ι₂, inferInstance, inferInstance, ι, L₁.map inl ⊔ L₂.map inr,
      inl '' T₁ ∪ {inr HNNExtension.t},
      hasSolvableWordProblem_amalgProd hWP₁ hWP₂ hι₁ hι₂ hι₁dec hι₂dec,
      (AmalgProd.inl_injective hι₁ hι₂).comp hι₁, (hT₁fin.image _).union (Set.finite_singleton _),
      ?_, hinf, hLdec, hasDecidableMem_amalgProd_base_range hWP₁ hWP₂ hι₁ hι₂ hι₁dec hι₂dec,
      hιLdec, ?_⟩
    · rw [hL₁eq, show L₂ = S.map ι₂ ⊔ Subgroup.closure {HNNExtension.t} by
        simp [L₂, Subgroup.zpowers_eq_closure]]
      simp only [Subgroup.map_sup, Subgroup.map_map, (AmalgProd.inl_comp ι₁ ι₂).symm,
        MonoidHom.map_closure, Set.image_singleton, Subgroup.closure_union, inl, inr, ι]
      rw [sup_sup_sup_comm, sup_idem]
    · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
      · refine ⟨inr HNNExtension.t, Or.inr rfl, fun g ↦ ?_⟩
        have hrel : (HNNExtension.t : doubleHNN m j δ) * ι₂ g * HNNExtension.t⁻¹ =
            ι₂ (doubleHom m j δ g) :=
          (HNNExtension.equiv_eq_conj (φ := doubleEquiv m j δ) ⟨g, trivial⟩).symm
        rw [show ι g = inr (ι₂ g) from AmalgProd.inl_apply_eq_inr ι₁ ι₂ g,
          ← map_inv, ← map_mul, ← map_mul, hrel]; exact (AmalgProd.inl_apply_eq_inr ι₁ ι₂ _).symm
      · obtain ⟨t₁, ht₁, hconj⟩ := hconj₁ q hq'
        exact ⟨inl t₁, Or.inl ⟨t₁, ht₁, rfl⟩, fun g ↦ by
          simp only [ι, MonoidHom.comp_apply, ← map_inv, ← map_mul, hconj g]⟩
private lemma box_fg_of_doubling {m : ℕ} {fixed : Finset (Fin m)} {K : Type*} [Group K]
    (ι : HigmanBase m →* K) (T : Set K) (hTfin : T.Finite)
    (hconj : ∀ (j : Fin m), j ∉ fixed → ∀ (δ : Bool),
      ∃ t ∈ T, ∀ g : HigmanBase m, t * ι g * t⁻¹ = ι (doubleHom m j δ g)) :
    Group.FG ((conjSubgroup m (boxSet m fixed)).map ι ⊔ Subgroup.closure T : Subgroup K) := by
  let U : Set K := insert (ι (baseC m)) T
  have hUeq :
      (conjSubgroup m (boxSet m fixed)).map ι ⊔ Subgroup.closure T = Subgroup.closure U := by
    refine le_antisymm (sup_le ?_ (Subgroup.closure_mono (Set.subset_insert _ _)))
      ((Subgroup.closure_le _).mpr <| Set.insert_subset (Subgroup.mem_sup_left ⟨baseC m, by
          rw [← conjC_zero]; exact (conjC_mem_conjSubgroup_iff m _ 0).mpr ⟨by simp, by simp⟩, rfl⟩)
        (Set.Subset.trans Subgroup.subset_closure fun _ hx ↦ Subgroup.mem_sup_right hx))
    rw [conjSubgroup_def, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine Nat.strongRecOn (motive := fun N ↦ ∀ v : Fin m → ℤ, v ∈ boxSet m fixed →
        (∑ i : Fin m, (v i).toNat) = N → ι (conjC m v) ∈ Subgroup.closure U)
      (∑ i : Fin m, (v i).toNat) (fun N ih v hv hN ↦ ?_) v hv rfl
    by_cases h0 : N = 0
    · have hv0 : v = 0 := funext fun i ↦ by
        have := Nat.eq_zero_of_le_zero (h0 ▸ hN ▸ Finset.single_le_sum
          (f := fun k : Fin m ↦ (v k).toNat) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
        have : 0 ≤ v i := if hi : i ∈ fixed then le_of_eq (hv.1 i hi).symm else hv.2 i hi
        simp only [Pi.zero_apply]; omega
      subst hv0; simpa using Subgroup.subset_closure (Set.mem_insert (ι (baseC m)) T)
    · obtain ⟨j, hjpos⟩ : ∃ j : Fin m, 0 < (v j).toNat := by
        by_contra hall; push Not at hall
        exact h0 (hN.symm.trans (Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (hall i)))
      have hj : j ∉ fixed := fun hmem ↦ by have := hv.1 j hmem; omega
      let δ : Bool := decide (v j % 2 = 1); let v' := Function.update v j (v j / 2)
      have hv' : v' ∈ boxSet m fixed :=
        ⟨fun i hi ↦ by have : i ≠ j := fun h ↦ hj (h ▸ hi); simp [v', this, hv.1 i hi],
         fun i hi ↦ by by_cases hij : i = j <;>
          [(subst hij; simp only [v', Function.update_self]; omega); simp [v', hij, hv.2 i hi]]⟩
      have hlt : (∑ i : Fin m, (v' i).toNat) < N := by
        rw [← hN]; refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, by
          simp only [v', Function.update_self]; omega⟩
        by_cases hij : i = j <;> [(subst hij; simp only [v', Function.update_self]; omega);
          simp [v', hij]]
      have hdbl : doubleHom m j δ (conjC m v') = conjC m v := by
        rw [doubleHom_conjC]; congr 1; ext i; by_cases hij : i = j
        · subst hij; simp only [Function.update_self, v', δ]
          by_cases hmod : v i % 2 = 1 <;> simp [hmod] <;> omega
        · simp [v', hij]
      obtain ⟨t, htT, htconj⟩ := hconj j hj δ
      rw [show ι (conjC m v) = t * ι (conjC m v') * t⁻¹ by rw [htconj, hdbl]]
      exact mul_mem (mul_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ htT))
        (ih _ hlt v' hv' rfl)) (inv_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ htT)))
  rw [hUeq]; have : Finite U := (hTfin.insert _).to_subtype
  let U' : Set (Subgroup.closure U) :=
      Set.range fun u : U ↦ ⟨u.val, Subgroup.subset_closure u.property⟩
  exact Group.fg_iff.mpr ⟨U', eq_top_iff.mpr fun ⟨_, hx⟩ _ ↦ Subgroup.closure_induction
    (p := fun y hy ↦ (⟨y, hy⟩ : Subgroup.closure U) ∈ Subgroup.closure U')
    (fun y hy ↦ Subgroup.subset_closure ⟨⟨y, hy⟩, rfl⟩) (one_mem _)
    (fun _ _ _ _ ha hb ↦ mul_mem ha hb) (fun _ _ ha ↦ inv_mem ha) hx, Set.finite_range _⟩
/-- **Coordinate Box Witness Theorem**: every coordinate-box subgroup embeds into a finitely
presented group `K` with solvable word problem via injective `ι` and f.g. `L ≤ K` satisfying
`ι.range ⊓ L = S.map ι` and decidable membership for `L`, `ι.range`, and `ι.range * L`. -/
theorem exists_strongBenign_box (m : ℕ) (fixed : Finset (Fin m)) (c : Fin m → ℤ) :
    let S := conjSubgroup m
      {v : Fin m → ℤ | (∀ i ∈ fixed, v i = c i) ∧ (∀ i ∉ fixed, c i ≤ v i)}
    ∃ (K : Type) (_ : Group K) (_ : Group.IsFinitelyPresented K)
      (ι : HigmanBase m →* K) (L : Subgroup K),
      Group.HasSolvableWordProblem K ∧ Function.Injective ι ∧ Group.FG L ∧
      ι.range ⊓ L = S.map ι ∧ Group.HasDecidableMem (L : Set K) ∧
      Group.HasDecidableMem (ι.range : Set K) ∧
      Group.HasDecidableMem ((ι.range : Set K) * (L : Set K)) := by
  dsimp only
  let ps : List (Fin m × Bool) :=
    ((List.finRange m).filter fun j ↦ decide (j ∉ fixed)).flatMap fun j ↦ [(j, false), (j, true)]
  have hmem_ps : ∀ p, p ∈ ps ↔ p.1 ∉ fixed := fun ⟨j, δ⟩ ↦ by
    simp only [ps, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun ⟨_, hj, h⟩ ↦ by rcases h with h | h <;> cases h <;> exact hj,
      fun hj ↦ ⟨j, hj, by cases δ <;> simp⟩⟩
  obtain ⟨K, instG, instFP, ι₀, L, T, hWP, hι₀, hTfin, hLeq, hinf₀, hLdec, hι₀dec, hι₀Ldec,
      hconj⟩ := exists_box_amalg_tower m fixed ps fun p hp ↦ (hmem_ps p).mp hp
  have hLfg : Group.FG L := hLeq ▸ box_fg_of_doubling ι₀ T hTfin fun j hj δ ↦
    hconj (j, δ) ((hmem_ps (j, δ)).mpr hj)
  let ι : HigmanBase m →* K := ι₀.comp (translateAut m c).symm.toMonoidHom
  have hrange : ι.range = ι₀.range := by
    ext; exact ⟨fun ⟨_, hg⟩ ↦ ⟨_, hg⟩, fun ⟨g, hg⟩ ↦ ⟨translateAut m c g, by simp [ι, hg]⟩⟩
  have hbox : {v : Fin m → ℤ | (∀ i ∈ fixed, v i = c i) ∧ (∀ i ∉ fixed, c i ≤ v i)} =
      (· + c) '' boxSet m fixed := by
    ext v; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨v - c,
        ⟨fun i hi ↦ by simp [h1 i hi], fun i hi ↦ sub_nonneg.mpr (h2 i hi)⟩, sub_add_cancel v c⟩,
      fun ⟨_, ⟨h1, h2⟩, hu⟩ ↦ hu ▸ ⟨fun i hi ↦ by simp [h1 i hi],
        fun i hi ↦ by simpa using add_le_add_right (h2 i hi) (c i)⟩⟩
  have hSmap : (conjSubgroup m
      {v : Fin m → ℤ | (∀ i ∈ fixed, v i = c i) ∧ (∀ i ∉ fixed, c i ≤ v i)}).map ι =
      (conjSubgroup m (boxSet m fixed)).map ι₀ := by
    rw [hbox, ← map_translateAut_conjSubgroup, Subgroup.map_map]
    congr 1; exact MonoidHom.ext fun _ ↦ by simp [ι]
  exact ⟨K, instG, instFP, ι, L, hWP, hι₀.comp (translateAut m c).symm.injective, hLfg,
    by rw [hrange, hSmap, hinf₀], hLdec, hrange ▸ hι₀dec, hrange ▸ hι₀Ldec⟩
/-- Word-scaling endomorphism `d ↦ d ^ (2 * n + 1)` on `HigmanBase 1`. -/
abbrev wordScaleHom (n : ℕ) : HigmanBase 1 →* HigmanBase 1 :=
  HigmanEmbedding.wordScaleHom (HigmanEmbedding.wordBase n)
private lemma wordScaleHom_eq_scaleHom (n : ℕ) :
    wordScaleHom n = scaleHom 1 0 (2 * n + 1) 0 := by
  refine Monoid.Coprod.hom_ext (MonoidHom.ext_mint ?_) (MonoidHom.ext fun f ↦ ?_)
  · simp [wordScaleHom, HigmanEmbedding.wordScaleHom, HigmanEmbedding.wordBase,
      scaleHom, baseC_def]
  · simp only [MonoidHom.comp_apply, wordScaleHom, HigmanEmbedding.wordScaleHom,
      HigmanEmbedding.wordBase, scaleHom, Monoid.Coprod.lift_apply_inr, scaleVecMulHom,
      MonoidHom.coe_mk, OneHom.coe_mk]
    apply congrArg (Monoid.Coprod.inr : (Fin 1 → Multiplicative ℤ) →* HigmanBase 1)
    ext i; fin_cases i; simp
/-- `wordScaleHom n` fixes `baseC 1`. -/
@[simp] theorem wordScaleHom_baseC (n : ℕ) : wordScaleHom n (baseC 1) = baseC 1 := rfl
/-- `wordScaleHom n` scales `baseVec 1 v` by `2 * n + 1`. -/
@[simp] theorem wordScaleHom_baseVec (n : ℕ) (v : Fin 1 → ℤ) :
    wordScaleHom n (baseVec 1 v) = baseVec 1 (fun i ↦ ((2 * n + 1 : ℕ) : ℤ) * v i) := by
  rw [wordScaleHom_eq_scaleHom, scaleHom_baseVec]
  apply congrArg (baseVec 1); ext i; fin_cases i; simp
/-- `wordScaleHom n` is injective. -/
theorem wordScaleHom_injective (n : ℕ) : Function.Injective (wordScaleHom n) :=
  HigmanEmbedding.wordScaleHom_injective (HigmanEmbedding.wordBase n)
    (by unfold HigmanEmbedding.wordBase; omega)
/-- Subgroup isomorphism `(⊤ : Subgroup (HigmanBase 1)) ≃* (wordScaleHom n).range`. -/
noncomputable abbrev wordScaleEquiv (n : ℕ) :
    (⊤ : Subgroup (HigmanBase 1)) ≃* (wordScaleHom n).range :=
  HigmanEmbedding.wordScaleEquiv n
/-- Word-scaling ascending HNN extension of `HigmanBase 1` by `d ↦ d ^ (2 * n + 1)`. -/
noncomputable abbrev wordScaleHNN (n : ℕ) : Type := HigmanEmbedding.wordScaleHNN n
/-- `wordScaleHNN n` is finitely presented. -/
theorem isFinitelyPresented_wordScaleHNN (n : ℕ) : Group.IsFinitelyPresented (wordScaleHNN n) :=
  inferInstance
private lemma wordScaleHNN_props (n : ℕ) :
    Group.HasSolvableWordProblem (wordScaleHNN n) ∧
    Group.HasDecidableMem (((HNNExtension.of : HigmanBase 1 →* wordScaleHNN n).range :
      Subgroup _) : Set (wordScaleHNN n)) := by
  have : Group.FG (HigmanBase 1) := (hasSolvableWordProblem_higmanBase 1).fg
  have : Group.FG (⊤ : Subgroup (HigmanBase 1)) := let e := Subgroup.topEquiv (G := HigmanBase 1)
    Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have htop : Group.HasDecidableMem ((⊤ : Subgroup (HigmanBase 1)) : Set (HigmanBase 1)) := by
    simpa using Group.hasDecidableMem_univ (G := HigmanBase 1)
  have hr : Group.HasDecidableMem ((wordScaleHom n).range : Set (HigmanBase 1)) :=
    wordScaleHom_eq_scaleHom n ▸ hasDecidableMem_scaleHom_range 1 0 (2 * n + 1) (Nat.succ_pos _) 0
  exact ⟨hasSolvableWordProblem_hnnExtension ⊤ _ _
      (hasSolvableWordProblem_higmanBase 1) htop hr,
    hasDecidableMem_of_range_hnnExtension ⊤ _ _ (hasSolvableWordProblem_higmanBase 1) htop hr⟩
/-- `wordScaleHNN n` has solvable word problem. -/
theorem hasSolvableWordProblem_wordScaleHNN (n : ℕ) :
    Group.HasSolvableWordProblem (wordScaleHNN n) := (wordScaleHNN_props n).1
/-- Base-group membership `HNNExtension.of.range` is decidable in `wordScaleHNN n`. -/
theorem hasDecidableMem_of_range_wordScaleHNN (n : ℕ) :
    Group.HasDecidableMem (((HNNExtension.of : HigmanBase 1 →* wordScaleHNN n).range :
      Subgroup _) : Set (wordScaleHNN n)) := (wordScaleHNN_props n).2
end ScalingAndBoxes
end PaperLib.ClaphamEmbedding
