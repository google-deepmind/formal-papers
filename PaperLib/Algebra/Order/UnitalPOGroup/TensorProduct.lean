module

public import PaperLib.Algebra.Order.UnitalPOGroup.Defs
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Unital Positive Bihomomorphisms and Tensor Products of Unital PO-Groups

This module constructs unital positive bihomomorphisms (`Order.UnitalPOGBihom`), proves
Goodearl–Handelman pointedness of the positive tensor cone `A⁺ ⊗ B⁺` (`Order.POGTensor.cone`,
`Order.POGTensor.isPointed_cone`), defines the universal tensor product `(A, u) ⊗ (B, v)`
(`Order.POGTensor`, `Order.POGTensor.lift`, `Order.POGTensor.lift_unique`), and equips
`Order.POGUnitCat.{u}` with its universe-polymorphic monoidal category structure
(`Order.POGUnitCat.instMonoidalCategory`) with unit `Order.uliftIntUnitalPOGroup`, proved under
standard Lean axioms.

## Main declarations

- `Order.UnitalPOGBihom`, `Order.UnitalPOGBihom.toTensorAddHom`, `Order.UnitalPOGBihom.postcomp`:
  unital positive bihomomorphisms and induced `ℤ`-tensor homomorphisms.
- `Order.POGTensor.cone`, `Order.POGTensor.isPointed_cone`, `Order.POGTensor.isOrderUnit_unit`:
  Goodearl–Handelman pointedness of `A⁺ ⊗ B⁺` and the order-unit property of `u ⊗ v`.
- `Order.POGTensor`, `Order.POGTensor.tmul`, `Order.POGTensor.lift`, `Order.POGTensor.lift_unique`,
  `Order.POGTensor.homEquivBihom`: universal tensor product of unital PO-groups.
- `Order.POGUnitCat.instMonoidalCategoryStruct`, `Order.POGUnitCat.instMonoidalCategory`,
  `Order.uliftIntTensorULiftIntIso`, `Order.intTensorIntIsoInt`: universe-polymorphic monoidal
  category structure on `Order.POGUnitCat.{u}` and unit tensor isomorphisms.

## References

* Dominik Lachman, *Tensor Product in the Category of Effect Algebras*, arXiv:2503.01365 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Order

open CategoryTheory

universe u

section AlgebraicTensor

open scoped TensorProduct

/-- A *unital positive bihomomorphism* `β : A × B → C` between unital partially ordered abelian
groups `(A, u)`, `(B, v)`, `(C, w)` is a biadditive map `toFun : A → B → C` mapping `A⁺ × B⁺`
into `C⁺` and satisfying `toFun u v = w`. -/
structure UnitalPOGBihom (A B C : UnitalPOGroup.{u}) : Type u where
  /-- The underlying two-variable function `A → B → C`. -/
  toFun : A → B → C
  /-- Additivity in the first variable. -/
  map_add_left' : ∀ (a₁ a₂ : A) (b : B), toFun (a₁ + a₂) b = toFun a₁ b + toFun a₂ b
  /-- Additivity in the second variable. -/
  map_add_right' : ∀ (a : A) (b₁ b₂ : B), toFun a (b₁ + b₂) = toFun a b₁ + toFun a b₂
  /-- Positivity on pairs of nonnegative elements. -/
  map_nonneg' : ∀ ⦃a : A⦄ ⦃b : B⦄, 0 ≤ a → 0 ≤ b → 0 ≤ toFun a b
  /-- Normalization on the distinguished order units. -/
  map_unit' : toFun A.unit B.unit = C.unit

namespace UnitalPOGBihom

/-- Coercion of a `UnitalPOGBihom` to a two-argument function `A → B → C`. -/
instance instCoeFun {A B C : UnitalPOGroup.{u}} :
    CoeFun (UnitalPOGBihom A B C) (fun _ ↦ A → B → C) := ⟨UnitalPOGBihom.toFun⟩

@[ext] theorem ext {A B C : UnitalPOGroup.{u}} {β₁ β₂ : UnitalPOGBihom A B C}
    (h : ∀ (a : A) (b : B), β₁ a b = β₂ a b) : β₁ = β₂ := by
  cases β₁; cases β₂; congr 1; ext a b; exact h a b

@[simp] theorem mk_apply {A B C : UnitalPOGroup.{u}} (f : A → B → C)
    (haddL : ∀ (a₁ a₂ : A) (b : B), f (a₁ + a₂) b = f a₁ b + f a₂ b)
    (haddR : ∀ (a : A) (b₁ b₂ : B), f a (b₁ + b₂) = f a b₁ + f a b₂)
    (hnonneg : ∀ ⦃a : A⦄ ⦃b : B⦄, 0 ≤ a → 0 ≤ b → 0 ≤ f a b)
    (hunit : f A.unit B.unit = C.unit) (a : A) (b : B) :
    (UnitalPOGBihom.mk f haddL haddR hnonneg hunit) a b = f a b := (rfl)

@[simp, grind =] theorem map_add_left {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C)
    (a₁ a₂ : A) (b : B) : β (a₁ + a₂) b = β a₁ b + β a₂ b := β.map_add_left' a₁ a₂ b

@[simp, grind =] theorem map_add_right {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C)
    (a : A) (b₁ b₂ : B) : β a (b₁ + b₂) = β a b₁ + β a b₂ := β.map_add_right' a b₁ b₂

@[simp, grind =] theorem map_zero_left {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C)
    (b : B) : β 0 b = 0 := add_left_cancel (by rw [← β.map_add_left, zero_add, add_zero])

@[simp, grind =] theorem map_zero_right {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C)
    (a : A) : β a 0 = 0 := add_left_cancel (by rw [← β.map_add_right, zero_add, add_zero])

/-- View `β a` as an additive group homomorphism `B →+ C`. -/
def toAddMonoidHomRight {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C) (a : A) :
    B →+ C := ⟨⟨β a, β.map_zero_right a⟩, β.map_add_right a⟩

@[simp, grind =] theorem toAddMonoidHomRight_apply {A B C : UnitalPOGroup.{u}}
    (β : UnitalPOGBihom A B C) (a : A) (b : B) : β.toAddMonoidHomRight a b = β a b := (rfl)

/-- View `β` as a biadditive homomorphism `A →+ B →+ C`. -/
def toBiAddHom {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C) : A →+ B →+ C :=
  ⟨⟨β.toAddMonoidHomRight, by ext b; simp⟩, fun a₁ a₂ ↦ by ext b; simp⟩

@[simp, grind =] theorem toBiAddHom_apply {A B C : UnitalPOGroup.{u}}
    (β : UnitalPOGBihom A B C) (a : A) (b : B) : β.toBiAddHom a b = β a b := (rfl)

@[simp, grind =] theorem map_neg_left {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C)
    (a : A) (b : B) : β (-a) b = -(β a b) :=
  eq_neg_of_add_eq_zero_left (by rw [← β.map_add_left, neg_add_cancel, β.map_zero_left])

@[simp, grind =] theorem map_neg_right {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C)
    (a : A) (b : B) : β a (-b) = -(β a b) := map_neg (β.toAddMonoidHomRight a) b

@[simp, grind =] theorem map_zsmul_left {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C)
    (k : ℤ) (a : A) (b : B) : β (k • a) b = k • β a b := by
  change (β.toBiAddHom (k • a)) b = (k • β.toBiAddHom a) b; rw [map_zsmul]

@[simp, grind =] theorem map_zsmul_right {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C)
    (a : A) (k : ℤ) (b : B) : β a (k • b) = k • β a b := map_zsmul (β.toAddMonoidHomRight a) k b

/-- Positivity of `β a b` when `0 ≤ a` and `0 ≤ b`. -/
theorem map_nonneg {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C)
    {a : A} {b : B} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ β a b := β.map_nonneg' ha hb

@[simp, grind =] theorem map_unit {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C) :
    β A.unit B.unit = C.unit := β.map_unit'

/-- The induced additive group homomorphism `A ⊗[ℤ] B →+ C` on the `ℤ`-tensor product. -/
noncomputable def toTensorAddHom {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C) :
    A ⊗[ℤ] B →+ C :=
  TensorProduct.liftAddHom β.toBiAddHom fun k a b ↦ by
    change β (k • a) b = β a (k • b); rw [β.map_zsmul_left, β.map_zsmul_right]

@[simp, grind =] theorem toTensorAddHom_tmul {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C)
    (a : A) (b : B) : β.toTensorAddHom (a ⊗ₜ[ℤ] b) = β a b := TensorProduct.liftAddHom_tmul _ _ a b

/-- Postcompose a unital positive bihomomorphism with a `UnitalPOGroupHom`. -/
def postcomp {A B C D : UnitalPOGroup.{u}} (f : UnitalPOGroupHom C D)
    (β : UnitalPOGBihom A B C) : UnitalPOGBihom A B D :=
  ⟨fun a b ↦ f (β a b), fun a₁ a₂ b ↦ by simp [map_add], fun a b₁ b₂ ↦ by simp [map_add],
    fun _ _ ha hb ↦ by simpa using OrderHomClass.mono f (β.map_nonneg ha hb), by simp⟩

@[simp, grind =] theorem postcomp_apply {A B C D : UnitalPOGroup.{u}} (f : UnitalPOGroupHom C D)
    (β : UnitalPOGBihom A B C) (a : A) (b : B) : β.postcomp f a b = f (β a b) := (rfl)

end UnitalPOGBihom

namespace POGTensor

/-- The positive cone `A⁺ ⊗ B⁺` inside `A ⊗[ℤ] B`, generated by pure tensors `a ⊗ₜ[ℤ] b`
with `0 ≤ a` in `A` and `0 ≤ b` in `B`. -/
def cone (A B : UnitalPOGroup.{u}) : AddSubmonoid (A ⊗[ℤ] B) :=
  AddSubmonoid.closure { x : A ⊗[ℤ] B | ∃ (a : A) (b : B), 0 ≤ a ∧ 0 ≤ b ∧ x = a ⊗ₜ[ℤ] b }

/-- Every pure tensor `a ⊗ₜ[ℤ] b` of nonnegative elements belongs to `POGTensor.cone A B`. -/
theorem tmul_mem_cone {A B : UnitalPOGroup.{u}} {a : A} {b : B} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ⊗ₜ[ℤ] b ∈ cone A B := AddSubmonoid.subset_closure ⟨a, b, ha, hb, rfl⟩

private lemma exists_fin_sum_of_mem_cone {A B : UnitalPOGroup.{u}} {x : A ⊗[ℤ] B}
    (hx : x ∈ cone A B) : ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ x = ∑ i, a i ⊗ₜ[ℤ] b i := by
  induction hx using AddSubmonoid.closure_induction with
  | mem _ hy =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hy
    exact ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ ha, fun _ ↦ hb, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨n₁, a₁, b₁, ha₁, hb₁, rfl⟩ := ihx; obtain ⟨n₂, a₂, b₂, ha₂, hb₂, rfl⟩ := ihy
    refine ⟨n₁ + n₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_, ?_, by simp [Fin.sum_univ_add]⟩
    · intro i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [ha₁, ha₂]
    · intro i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [hb₁, hb₂]

private lemma addMonoidHom_nonneg_of_mem_cone {A B : UnitalPOGroup.{u}} {G : Type*}
    [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G] (φ : A ⊗[ℤ] B →+ G)
    (hφ : ∀ ⦃a : A⦄ ⦃b : B⦄, 0 ≤ a → 0 ≤ b → 0 ≤ φ (a ⊗ₜ[ℤ] b)) {z : A ⊗[ℤ] B}
    (hz : z ∈ cone A B) : 0 ≤ φ z := by
  obtain ⟨n, a, b, ha, hb, rfl⟩ := exists_fin_sum_of_mem_cone hz
  rw [map_sum]; exact Finset.sum_nonneg fun i _ ↦ hφ (ha i) (hb i)

private lemma eq_zero_of_nonneg_of_nsmul_eq_zero {A : Type*} [AddCommGroup A] [PartialOrder A]
    [IsOrderedAddMonoid A] {a : A} (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) (hna : n • a = 0) :
    a = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rw [succ_nsmul'] at hna
  exact le_antisymm (hna ▸ le_add_of_nonneg_right (nsmul_nonneg ha k)) ha

private lemma exists_pos_rat_sum_eq_zero_aux :
    ∀ (n s : ℕ) {ι : Type} [Fintype ι] (_ : Fintype.card ι = n) (w : ι → Fin s → ℚ)
      (α : ι → ℝ), (∀ i, 0 < α i) → (∀ k, ∑ i, α i * (w i k : ℝ) = 0) →
      ∃ q : ι → ℚ, (∀ i, 0 < q i) ∧ (∀ k, ∑ i, q i * w i k = 0) := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s ι _ hcard w α hα hsum
    rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
    · exact ⟨fun i ↦ IsEmpty.elim hEmpty i, fun i ↦ IsEmpty.elim hEmpty i, fun _ ↦ by simp⟩
    · by_cases hw : LinearIndependent ℚ w
      · obtain ⟨φ, hφ⟩ := ((Module.Basis.span hw).coord i₀).exists_extend
        have hφ_w : ∀ i : ι, φ (w i) = if i₀ = i then 1 else 0 := fun i ↦ by
          have h1 : φ (w i) =
              (Module.Basis.span hw).coord i₀ ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ :=
            DFunLike.congr_fun hφ ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩
          have h2 : (⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ : Submodule.span ℚ (Set.range w)) =
              Module.Basis.span hw i := by ext k; simp [Module.Basis.span_apply]
          rw [h1, h2, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        have hφ_eval : ∀ x : Fin s → ℚ, φ x = ∑ k : Fin s, x k * φ (Pi.single k 1) := fun x ↦ by
          have hx : x = ∑ k : Fin s, x k • Pi.single k (1 : ℚ) := by ext k; simp [Pi.single_apply]
          simpa [map_sum, smul_eq_mul] using congrArg φ hx
        have hcontra : α i₀ = 0 := by
          calc α i₀ = ∑ i : ι, α i * (if i₀ = i then (1 : ℝ) else 0) := by simp
            _ = ∑ i : ι, α i * (φ (w i) : ℝ) :=
                Finset.sum_congr rfl fun i _ ↦ by rw [hφ_w i]; split_ifs <;> simp
            _ = ∑ i : ι, α i * ∑ k : Fin s, (w i k : ℝ) * (φ (Pi.single k 1) : ℝ) :=
                Finset.sum_congr rfl fun i _ ↦ by rw [hφ_eval (w i)]; push_cast; rfl
            _ = ∑ k : Fin s, (φ (Pi.single k 1) : ℝ) * ∑ i : ι, α i * (w i k : ℝ) := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = 0 := by simp [hsum]
        exact absurd hcontra (hα i₀).ne'
      · obtain ⟨β', hβ'_sum, i₁, hi₁⟩ := Fintype.not_linearIndependent_iff.mp hw
        let β : ι → ℚ := fun i ↦ if 0 < β' i₁ then β' i else -β' i
        have hβ_pos1 : 0 < β i₁ := by
          dsimp [β]; split_ifs with h
          · exact h
          · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hi₁)
        have hβ_sum : ∑ i : ι, β i • w i = 0 := by
          dsimp [β]; split_ifs
          · exact hβ'_sum
          · simpa [neg_smul, Finset.sum_neg_distrib] using congrArg Neg.neg hβ'_sum
        let Ip : Finset ι := Finset.univ.filter (fun i ↦ 0 < β i)
        obtain ⟨iStar, hiStar, hmin⟩ := Ip.exists_min_image (fun i ↦ α i / (β i : ℝ))
          ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hβ_pos1⟩⟩
        have hβStar_pos : (0 : ℝ) < β iStar := Rat.cast_pos.mpr (Finset.mem_filter.mp hiStar).2
        let t₀ : ℝ := α iStar / (β iStar : ℝ)
        have ht₀_pos : 0 < t₀ := div_pos (hα iStar) hβStar_pos
        let α' : ι → ℝ := fun i ↦ α i - t₀ * (β i : ℝ)
        have hα'_nn : ∀ i : ι, 0 ≤ α' i := fun i ↦ by
          by_cases hβi : 0 < β i
          · exact sub_nonneg.mpr ((le_div_iff₀ (Rat.cast_pos.mpr hβi)).mp
              (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hβi⟩)))
          · exact sub_nonneg.mpr (le_trans
              (mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le (Rat.cast_nonpos.mpr (not_lt.mp hβi)))
              (hα i).le)
        have hα'Star : α' iStar = 0 := by
          dsimp [α', t₀]; rw [div_mul_cancel₀ _ hβStar_pos.ne', sub_self]
        let J : Finset ι := Finset.univ.filter (fun i ↦ 0 < α' i)
        have hJ_lt : J.card < n := by
          rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun huniv ↦ by
            have hmem : iStar ∈ J := huniv ▸ Finset.mem_univ iStar; simp [J, hα'Star] at hmem)
        have hsum_J : ∀ k : Fin s, ∑ i : ↥J, α' i.val * (w i.val k : ℝ) = 0 := fun k ↦ by
          rw [Finset.sum_coe_sort J (fun i ↦ α' i * (w i k : ℝ)),
            Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiJ ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiJ
              rw [le_antisymm (not_lt.mp hiJ) (hα'_nn i), zero_mul]]
          have hβk : ∑ i : ι, (β i : ℝ) * (w i k : ℝ) = 0 := by
            simpa [Finset.sum_apply, smul_eq_mul] using
              congrArg (fun z : Fin s → ℚ ↦ (z k : ℝ)) hβ_sum
          calc ∑ i : ι, (α i - t₀ * (β i : ℝ)) * (w i k : ℝ)
              = (∑ i : ι, α i * (w i k : ℝ)) - t₀ * ∑ i : ι, (β i : ℝ) * (w i k : ℝ) := by
                simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
            _ = 0 := by rw [hsum k, hβk, mul_zero, sub_zero]
        obtain ⟨q', hq'_pos, hq'_sum⟩ := ih J.card hJ_lt s (Fintype.card_coe J) (fun i ↦ w i.val)
          (fun i ↦ α' i.val) (fun i ↦ (Finset.mem_filter.mp i.property).2) hsum_J
        have hε_exists : ∃ ε : ℚ, 0 < ε ∧ ∀ i : ↥J, 0 < q' i + ε * β i.val := by
          let Jneg := Finset.univ.filter (fun i : ↥J ↦ β i.val < 0)
          by_cases hJneg : Jneg.Nonempty
          · obtain ⟨iMin, hiMin_mem, hiMin⟩ :=
              Jneg.exists_min_image (fun i : ↥J ↦ q' i / (-β i.val)) hJneg
            let r0 : ℚ := q' iMin / (-β iMin.val)
            have hr0 : 0 < r0 :=
              div_pos (hq'_pos iMin) (neg_pos.mpr (Finset.mem_filter.mp hiMin_mem).2)
            refine ⟨r0 / 2, half_pos hr0, fun i ↦ ?_⟩
            by_cases hi_neg : β i.val < 0
            · have hle := hiMin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_neg⟩)
              have hmul : (r0 / 2) * (-β i.val) < q' i :=
                (lt_div_iff₀ (neg_pos.mpr hi_neg)).mp ((half_lt_self hr0).trans_le hle)
              linarith
            · linarith [hq'_pos i, mul_nonneg (half_pos hr0).le (not_lt.mp hi_neg)]
          · rw [Finset.not_nonempty_iff_eq_empty] at hJneg
            refine ⟨1, zero_lt_one, fun i ↦ ?_⟩
            have hge : 0 ≤ β i.val := by
              by_contra hlt; push Not at hlt
              have hmem : i ∈ Jneg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
              rw [hJneg] at hmem; exact Finset.notMem_empty i hmem
            linarith [hq'_pos i, one_mul (β i.val)]
        obtain ⟨ε, hε_pos, hε_bound⟩ := hε_exists
        let q : ι → ℚ := fun i ↦ (if hi : i ∈ J then q' ⟨i, hi⟩ else 0) + ε * β i
        refine ⟨q, fun i ↦ ?_, fun k ↦ ?_⟩
        · dsimp [q]; split_ifs with hi
          · exact hε_bound ⟨i, hi⟩
          · rw [zero_add]
            have hα'0 : α' i = 0 := le_antisymm
              (not_lt.mp fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)) (hα'_nn i)
            have hmul : t₀ * (β i : ℝ) = α i := (sub_eq_zero.mp hα'0).symm
            exact mul_pos hε_pos (Rat.cast_pos.mp
              ((pos_iff_pos_of_mul_pos (hmul.symm ▸ hα i)).mp ht₀_pos))
        · have h1 : (∑ i : ι, (if hi : i ∈ J then q' ⟨i, hi⟩ else 0) * w i k) =
              ∑ i : ↥J, q' i * w i.val k := by
            rw [← Finset.sum_subset (Finset.subset_univ J) (fun i _ hi ↦ by simp [hi]),
              ← Finset.sum_coe_sort J]
            exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [hi]
          have h2 : ∑ i : ι, β i * w i k = 0 := by
            simpa [Finset.sum_apply, smul_eq_mul] using congrArg (fun z : Fin s → ℚ ↦ z k) hβ_sum
          simp_rw [q, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          rw [h1, h2, hq'_sum k, mul_zero, add_zero]

private lemma exists_pos_nat_sum_eq_zero_of_pos_real_sum_eq_zero {s : ℕ}
    {ι : Type} [Fintype ι] (w : ι → Fin s → ℤ) (α : ι → ℝ) (hα : ∀ i, 0 < α i)
    (hsum : ∀ k, ∑ i, α i * (w i k : ℝ) = 0) :
    ∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ (∀ k, ∑ i, (m i : ℤ) * w i k = 0) := by
  classical
  obtain ⟨q, hq_pos, hq_sum⟩ := exists_pos_rat_sum_eq_zero_aux (Fintype.card ι) s rfl
    (fun i k ↦ (w i k : ℚ)) α hα (by simpa using hsum)
  let D : ℕ := ∏ j : ι, (q j).den
  let m : ι → ℕ := fun i ↦ ((q i).num).toNat * ∏ j ∈ Finset.univ.erase i, (q j).den
  refine ⟨m, fun i ↦ mul_pos (Int.lt_toNat.mpr (Rat.num_pos.mpr (hq_pos i)))
    (Finset.prod_pos fun j _ ↦ (q j).den_pos), fun k ↦ ?_⟩
  have hm_rat : ∀ i, (m i : ℚ) = (D : ℚ) * q i := fun i ↦ by
    have hnum : ((q i).num.toNat : ℚ) = ((q i).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq_pos i).le)
    have hden : (D : ℚ) = ((q i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℚ) := by
      simp only [D, Nat.cast_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((q j).den : ℚ)) (Finset.mem_univ i)]
    have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_pos.ne'
    rw [← Rat.num_div_den (q i)]; simp only [m, Nat.cast_mul, Nat.cast_prod, hnum, hden]
    field_simp [hden_ne]
  have hq_z : ((∑ i, (m i : ℤ) * w i k : ℤ) : ℚ) = 0 := by
    push_cast
    calc ∑ i, (m i : ℚ) * (w i k : ℚ) = ∑ i, (D : ℚ) * (q i * (w i k : ℚ)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hm_rat i, mul_assoc]
      _ = (D : ℚ) * ∑ i, q i * (w i k : ℚ) := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hq_sum k, mul_zero]
  exact Int.cast_injective hq_z

private lemma eq_zero_of_pos_real_sum_mem_pointed {s : ℕ} {ι : Type} [Fintype ι]
    (C : AddSubmonoid (Fin s → ℤ)) (hC : C.IsPointed) (w : ι → Fin s → ℤ)
    (hw : ∀ i, w i ∈ C) (α : ι → ℝ) (hα : ∀ i, 0 < α i)
    (hsum : ∀ k, ∑ i, α i * (w i k : ℝ) = 0) (i : ι) : w i = 0 := by
  classical
  obtain ⟨m, hm_pos, hm_sum⟩ := exists_pos_nat_sum_eq_zero_of_pos_real_sum_eq_zero w α hα hsum
  have hsumZ : ∑ j : ι, m j • w j = 0 := by ext k; simpa [smul_eq_mul] using hm_sum k
  have hneg : -(m i • w i) ∈ C := by
    have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ m j • w j) (Finset.mem_univ i)
    rw [hsumZ] at hadd; rw [(eq_neg_of_add_eq_zero_right hadd).symm]
    exact C.sum_mem fun j _ ↦ C.nsmul_mem (hw j) _
  have h0 : m i • w i = 0 := hC _ (C.nsmul_mem (hw i) _) hneg
  ext k; have hk : (m i : ℤ) * w i k = 0 := by
    simpa [smul_eq_mul] using congrArg (fun z : Fin s → ℤ ↦ z k) h0
  exact (mul_eq_zero.mp hk).resolve_left (Nat.cast_ne_zero.mpr (hm_pos i).ne')

private lemma exists_nonzero_nonneg_hom_pi_int {r : ℕ} (hr : 0 < r)
    (C : AddSubmonoid (Fin r → ℤ)) (hC : C.IsPointed) :
    ∃ f : (Fin r → ℤ) →+ ℝ, f ≠ 0 ∧ ∀ x ∈ C, 0 ≤ f x := by
  classical
  let E := EuclideanSpace ℝ (Fin r)
  let e := WithLp.linearEquiv 2 ℝ (Fin r → ℝ)
  let ι : (Fin r → ℤ) →+ E :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ (x j : ℝ)), map_zero' := by ext j; simp,
      map_add' := fun x y ↦ by
        ext j; change ((x j + y j : ℤ) : ℝ) = (x j : ℝ) + (y j : ℝ); push_cast; rfl }
  let S : Set E := { z : E | ∃ (m : ℕ) (c : Fin m → ℝ) (x : Fin m → (Fin r → ℤ)),
    (∀ k, 0 ≤ c k) ∧ (∀ k, x k ∈ C) ∧ z = ∑ k, c k • ι (x k) }
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨m₁, c₁, x₁, hc₁, hx₁, rfl⟩ _ ⟨m₂, c₂, x₂, hc₂, hx₂, rfl⟩ a b ha hb _
    refine ⟨m₁ + m₂, Fin.addCases (fun k ↦ a * c₁ k) (fun k ↦ b * c₂ k),
      Fin.addCases x₁ x₂, ?_, ?_, ?_⟩
    · intro k
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k <;> simp [mul_nonneg, ha, hb, hc₁, hc₂]
    · intro k; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k <;> simp [hx₁, hx₂]
    · simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Finset.smul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul]
  have hS_ne_univ : closure S ≠ Set.univ := by
    intro huniv; by_cases hspan : Submodule.span ℝ (ι '' (C : Set (Fin r → ℤ))) = ⊤
    · obtain ⟨Bset, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℝ (ι '' (C : Set (Fin r → ℤ)))
      have _ : Finite Bset := hBli.finite
      let _ : Fintype Bset := Fintype.ofFinite Bset
      have hBtop : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : Bset → E)) := by
        rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hBspan, hspan]
      let b : Module.Basis Bset ℝ E := Module.Basis.mk hBli hBtop
      have hB_ne : Nonempty Bset := by
        by_contra hEmpty; rw [not_nonempty_iff] at hEmpty
        have h0 : (WithLp.toLp 2 (Pi.single ⟨0, hr⟩ (1 : ℝ)) : E) = 0 := by
          rw [← b.sum_repr (WithLp.toLp 2 (Pi.single ⟨0, hr⟩ (1 : ℝ)))]
          exact Finset.sum_eq_zero fun k _ ↦ IsEmpty.elim hEmpty k
        have h1 := congrArg (fun z : E ↦ z.ofLp ⟨0, hr⟩) h0; simp at h1
      let v₀ : E := -∑ k : Bset, (k : E)
      let U : Set E := ⋂ k : Bset, { z : E | b.coord k z < 0 }
      have hU_open : IsOpen U := isOpen_iInter_of_finite fun k ↦
        isOpen_Iio.preimage (b.coord k).continuous_of_finiteDimensional
      have hv₀_mem : v₀ ∈ U := Set.mem_iInter.mpr fun k ↦ by
        have hjk : ∀ j : Bset, b.coord k (j : E) = if k = j then 1 else 0 := fun j ↦ by
          rw [(Module.Basis.mk_apply hBli hBtop j).symm, Module.Basis.coord_apply,
            Module.Basis.repr_self, Finsupp.single_apply]
        change b.coord k v₀ < 0; simp [v₀, map_neg, map_sum, hjk]
      obtain ⟨w, hw_mem_U, m, c, x, hc, hx, hw_eq⟩ :=
        mem_closure_iff_nhds.mp (huniv ▸ Set.mem_univ v₀) U (hU_open.mem_nhds hv₀_mem)
      have hw_U : ∀ k : Bset, b.coord k w < 0 := Set.mem_iInter.mp hw_mem_U
      let yB : Bset → (Fin r → ℤ) := fun k ↦ (hBsub k.property).choose
      have hyB_mem : ∀ k : Bset, yB k ∈ C := fun k ↦ (hBsub k.property).choose_spec.1
      have hyB_eq : ∀ k : Bset, ι (yB k) = (k : E) := fun k ↦ (hBsub k.property).choose_spec.2
      have hsum_repr : w + ∑ k : Bset, (-(b.coord k w)) • ι (yB k) = 0 := by
        have hrepr : ∑ k : Bset, (b.coord k w) • (k : E) = w := by
          simpa [b, Module.Basis.coord_apply] using b.sum_repr w
        simp_rw [hyB_eq, neg_smul, Finset.sum_neg_distrib, hrepr, add_neg_cancel]
      let Idx := Fin m ⊕ Bset
      let αT : Idx → ℝ := Sum.elim c (fun k ↦ -(b.coord k w))
      let xT : Idx → (Fin r → ℤ) := Sum.elim x yB
      have hαT_nn : ∀ p, 0 ≤ αT p := Sum.rec hc fun k ↦ (neg_pos.mpr (hw_U k)).le
      have hxT_mem : ∀ p, xT p ∈ C := Sum.rec hx hyB_mem
      have hsumT : ∑ p : Idx, αT p • ι (xT p) = 0 := by
        rw [Fintype.sum_sum_type]; simpa [αT, xT, ← hw_eq] using hsum_repr
      let J : Finset Idx := Finset.univ.filter (fun p ↦ 0 < αT p ∧ xT p ≠ 0)
      obtain ⟨k₀⟩ := hB_ne
      have hk₀_ne : yB k₀ ≠ 0 := fun hy0 ↦ b.ne_zero k₀
        ((Module.Basis.mk_apply hBli hBtop k₀).trans (by rw [← hyB_eq k₀, hy0, map_zero]))
      let idx₀ : ↥J := ⟨Sum.inr k₀,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_pos.mpr (hw_U k₀), hk₀_ne⟩⟩
      refine hk₀_ne (eq_zero_of_pos_real_sum_mem_pointed C hC (fun i : ↥J ↦ xT i.val)
        (fun i ↦ hxT_mem i.val) (fun i : ↥J ↦ αT i.val) (fun i ↦
            (Finset.mem_filter.mp i.property).2.1)
        (fun j ↦ ?_) idx₀)
      have hj : ∑ p : Idx, αT p * (xT p j : ℝ) = 0 := by
        simpa [e, ι, map_sum] using congrArg (fun z : E ↦ e z j) hsumT
      rw [Finset.sum_coe_sort J (fun p ↦ αT p * (xT p j : ℝ)), ← hj]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hpJ ↦ ?_
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hpJ
      by_cases hxp : xT p = 0
      · simp [hxp]
      · simp [le_antisymm (not_lt.mp fun hlt ↦ hxp (hpJ hlt)) (hαT_nn p)]
    · have hsub : S ⊆ (Submodule.span ℝ (ι '' (C : Set (Fin r → ℤ))) : Set E) := by
        rintro _ ⟨m, c, x, _, hx, rfl⟩
        exact Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨x k, hx k, rfl⟩)
      have hclos : closure S ⊆ (Submodule.span ℝ (ι '' (C : Set (Fin r → ℤ))) : Set E) :=
        (Submodule.isClosed_of_finiteDimensional _).closure_subset_iff.mpr hsub
      exact hspan (top_le_iff.mp fun z _ ↦ hclos (huniv ▸ Set.mem_univ z))
  have hy_exists : ∃ y : E, y ∉ closure S := by
    by_contra h; push Not at h; exact hS_ne_univ (Set.eq_univ_of_forall h)
  obtain ⟨y, hy⟩ := hy_exists
  obtain ⟨ℓ, u, v, hS_lt, huv, hy_gt⟩ :=
    geometric_hahn_banach_closed_compact (Convex.closure hS_conv) isClosed_closure
      (convex_singleton y) isCompact_singleton (Set.disjoint_singleton_right.mpr hy)
  have hu_pos : 0 < u := by
    have h0S : (0 : E) ∈ S :=
      ⟨0, Fin.elim0, Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, by simp⟩
    simpa using hS_lt 0 (subset_closure h0S)
  have hy_lt : ℓ y > 0 := hu_pos.trans (huv.trans (hy_gt y (Set.mem_singleton y)))
  let f : (Fin r → ℤ) →+ ℝ := (-ℓ).toLinearMap.toAddMonoidHom.comp ι
  refine ⟨f, ?_, fun x hx ↦ ?_⟩
  · intro hf0
    have hℓ_zero : ∀ z : E, ℓ z = 0 := fun z ↦ by
      have hz : z = ∑ k : Fin r, (e z k) • ι (Pi.single k 1) := e.injective <| by
        ext j; simp [e, ι, map_sum, Pi.single_apply]
      rw [hz, map_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      have hk : -ℓ (ι (Pi.single k 1)) = 0 := DFunLike.congr_fun hf0 (Pi.single k 1)
      rw [neg_eq_zero.mp hk, mul_zero]
    rw [hℓ_zero y] at hy_lt; exact lt_irrefl 0 hy_lt
  · by_contra hfx; push Not at hfx
    obtain ⟨n, hn⟩ := exists_nat_gt (u / (-f x))
    have hn_mul : u < (n : ℝ) * (-f x) := (div_lt_iff₀ (neg_pos.mpr hfx)).mp hn
    have hnS : (n : ℝ) • ι x ∈ S := ⟨1, fun _ ↦ (n : ℝ), fun _ ↦ x,
      fun _ ↦ Nat.cast_nonneg n, fun _ ↦ hx, by simp⟩
    have hlt := hS_lt ((n : ℝ) • ι x) (subset_closure hnS); rw [map_smul, smul_eq_mul] at hlt
    have hlt' : (n : ℝ) * (-f x) < u := by rwa [← neg_neg (ℓ (ι x))] at hlt
    linarith [hn_mul, hlt']

private lemma linearIndependent_real_of_int {r' r : ℕ} (v : Fin r' → Fin r → ℤ)
    (hv : LinearIndependent ℤ v) : LinearIndependent ℝ (fun k j ↦ (v k j : ℝ)) := by
  classical
  rw [linearIndependent_iff']; intro t c hsum_c k₀ hk₀; by_contra hck₀
  let Jc : Finset (Fin r') := t.filter (fun k ↦ c k ≠ 0)
  let vSigned : ↥Jc → Fin r → ℤ := fun m ↦ if 0 ≤ c m.val then v m.val else -v m.val
  let αSigned : ↥Jc → ℝ := fun m ↦ |c m.val|
  have hsumSigned : ∀ j : Fin r, ∑ m : ↥Jc, αSigned m * (vSigned m j : ℝ) = 0 := fun j ↦ by
    have hj_eval := congrArg (fun z : Fin r → ℝ ↦ z j) hsum_c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj_eval
    rw [Finset.sum_coe_sort Jc (fun k ↦ |c k| * ((if 0 ≤ c k then v k else -v k) j : ℝ))]
    have hterm : ∀ k : Fin r',
        |c k| * ((if 0 ≤ c k then v k else -v k) j : ℝ) = c k * (v k j : ℝ) := fun k ↦ by
      split_ifs with hck
      · rw [abs_of_nonneg hck]
      · push Not at hck; rw [abs_of_neg hck, Pi.neg_apply, Int.cast_neg]; ring
    simp_rw [hterm]; rw [← hj_eval]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hkt hkJc ↦ ?_
    simp only [Jc, Finset.mem_filter, not_and, not_not] at hkJc; rw [hkJc hkt, zero_mul]
  obtain ⟨mNat, hmNat_pos, hmNat_sum⟩ := exists_pos_nat_sum_eq_zero_of_pos_real_sum_eq_zero
    vSigned αSigned (fun m ↦ abs_pos.mpr (Finset.mem_filter.mp m.property).2) hsumSigned
  let coeff : Fin r' → ℤ := fun k ↦
    if hk : k ∈ Jc then (if 0 ≤ c k then (mNat ⟨k, hk⟩ : ℤ) else -(mNat ⟨k, hk⟩ : ℤ)) else 0
  have hZ_rel : ∑ k : Fin r', coeff k • v k = 0 := by
    ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← Finset.sum_subset (Finset.subset_univ Jc) (fun k _ hk ↦ by simp [coeff, hk]),
      ← Finset.sum_coe_sort Jc, ← hmNat_sum j]
    exact Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ by
      by_cases hck : 0 ≤ c k <;> simp [coeff, vSigned, hk, hck, Pi.neg_apply]
  have hcoeff := linearIndependent_iff'.mp hv Finset.univ coeff hZ_rel k₀ (Finset.mem_univ k₀)
  have hk₀_mem : k₀ ∈ Jc := Finset.mem_filter.mpr ⟨hk₀, hck₀⟩
  have hm₀_pos := hmNat_pos ⟨k₀, hk₀_mem⟩
  simp only [coeff, hk₀_mem, ↓reduceDIte] at hcoeff; split_ifs at hcoeff <;> omega

private lemma fin_pi_int_tensor_zero_imp :
    ∀ (r : ℕ) {s : ℕ} {ι : Type} [Fintype ι]
      (C_A : AddSubmonoid (Fin r → ℤ)) (_ : C_A.IsPointed)
      (C_B : AddSubmonoid (Fin s → ℤ)) (_ : C_B.IsPointed)
      (u : ι → (Fin r → ℤ)) (_ : ∀ i, u i ∈ C_A)
      (v : ι → (Fin s → ℤ)) (_ : ∀ i, v i ∈ C_B),
      ∑ i : ι, u i ⊗ₜ[ℤ] v i = 0 → ∀ i : ι, u i = 0 ∨ v i = 0 := by
  classical
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro s ι _ C_A hCA C_B hCB u hu v hv hsum
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact fun i ↦ Or.inl (Subsingleton.elim (u i) 0)
    · obtain ⟨f, hf_ne, hf_nonneg⟩ := exists_nonzero_nonneg_hom_pi_int hr C_A hCA
      let J : Finset ι := Finset.univ.filter (fun i ↦ 0 < f (u i))
      have hreal_sum : ∀ k : Fin s, ∑ i : ↥J, f (u i.val) * (v i.val k : ℝ) = 0 := fun k ↦ by
        let bil : (Fin r → ℤ) →+ (Fin s → ℤ) →+ ℝ :=
          { toFun := fun a ↦ ⟨⟨fun b ↦ f a * (b k : ℝ), by simp⟩, fun _ _ ↦ by simp [mul_add]⟩
            map_zero' := by ext b; simp
            map_add' := fun a₁ a₂ ↦ by ext b; simp [add_mul] }
        let φ : (Fin r → ℤ) ⊗[ℤ] (Fin s → ℤ) →+ ℝ :=
          TensorProduct.liftAddHom bil fun m a b ↦ by
            change f (m • a) * (b k : ℝ) = f a * ((m • b) k : ℝ)
            rw [f.map_zsmul, Pi.smul_apply]; simp only [zsmul_eq_mul, smul_eq_mul]
            push_cast; ring
        have hφ0 : φ (∑ i : ι, u i ⊗ₜ[ℤ] v i) = 0 := by rw [hsum, map_zero]
        rw [map_sum] at hφ0
        simp only [φ, TensorProduct.liftAddHom_tmul, bil, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk] at hφ0
        rw [Finset.sum_coe_sort J (fun i ↦ f (u i) * (v i k : ℝ)), ← hφ0]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiJ ↦ ?_
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hiJ
        simp [le_antisymm (not_lt.mp hiJ) (hf_nonneg (u i) (hu i))]
      have hv_zero_of_mem_J : ∀ i ∈ J, v i = 0 := fun i hi ↦
        eq_zero_of_pos_real_sum_mem_pointed C_B hCB (fun j : ↥J ↦ v j.val) (fun j ↦ hv j.val)
          (fun j : ↥J ↦ f (u j.val)) (fun j ↦ (Finset.mem_filter.mp j.property).2) hreal_sum ⟨i, hi⟩
      let K : Submodule ℤ (Fin r → ℤ) :=
        { carrier := { x : Fin r → ℤ | f x = 0 }, zero_mem' := map_zero f
          add_mem' := fun {x y} hx hy ↦ by change f (x + y) = 0; rw [map_add, hx, hy, add_zero]
          smul_mem' := fun m {x} hx ↦ by change f (m • x) = 0; rw [map_zsmul, hx, smul_zero] }
      have hu_mem_K : ∀ i ∉ J, u i ∈ K := fun i hiJ ↦ by
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hiJ
        exact le_antisymm (not_lt.mp hiJ) (hf_nonneg (u i) (hu i))
      obtain ⟨r', bK⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin r)) K
      have hr'_lt : r' < r := by
        let w : Fin r' → (Fin r → ℝ) := fun k j ↦ ((bK k : Fin r → ℤ) j : ℝ)
        have hw_indep : LinearIndependent ℝ w := linearIndependent_real_of_int
          (fun k ↦ (bK k : Fin r → ℤ)) (bK.linearIndependent.map' K.subtype K.ker_subtype)
        let ιℝ : (Fin r → ℤ) →+ (Fin r → ℝ) :=
          ⟨⟨fun x j ↦ (x j : ℝ), by ext j; simp⟩, fun x y ↦ by ext j; simp⟩
        let Fℝ : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun z ↦ ∑ j : Fin r, z j * f (Pi.single j 1)
            map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun _ _ ↦ by dsimp; simp_rw [mul_assoc, ← Finset.mul_sum] }
        have hFℝ_eq : ∀ x : Fin r → ℤ, Fℝ (ιℝ x) = f x := fun x ↦ by
          have hx : x = ∑ j : Fin r, x j • Pi.single j (1 : ℤ) := by ext k; simp [Pi.single_apply]
          calc Fℝ (ιℝ x) = ∑ j : Fin r, (x j : ℝ) * f (Pi.single j 1) := rfl
            _ = ∑ j : Fin r, f (x j • Pi.single j 1) :=
                Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul, zsmul_eq_mul]
            _ = f x := by rw [← map_sum, ← hx]
        have hFℝ_ne : LinearMap.ker Fℝ ≠ ⊤ := fun htop ↦ hf_ne <| DFunLike.ext _ _ fun x ↦ by
          have hmem : ιℝ x ∈ LinearMap.ker Fℝ := htop ▸ Submodule.mem_top
          rw [LinearMap.mem_ker, hFℝ_eq] at hmem; exact hmem
        have hspan_le : Submodule.span ℝ (Set.range w) ≤ LinearMap.ker Fℝ := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
          change Fℝ (ιℝ (bK k : Fin r → ℤ)) = 0; rw [hFℝ_eq]; exact (bK k).property
        have hcard_le := Submodule.finrank_mono hspan_le
        rw [finrank_span_eq_card hw_indep, Fintype.card_fin] at hcard_le
        have hlt_top := Submodule.finrank_lt hFℝ_ne
        rw [Module.finrank_fin_fun ℝ] at hlt_top; exact hcard_le.trans_lt hlt_top
      let Jc := { i : ι // i ∉ J }
      let u' : Jc → (Fin r' → ℤ) := fun i ↦ bK.equivFun ⟨u i.val, hu_mem_K i.val i.property⟩
      let v' : Jc → (Fin s → ℤ) := fun i ↦ v i.val
      let C_A' : AddSubmonoid (Fin r' → ℤ) :=
        (C_A.comap K.subtype.toAddMonoidHom).map bK.equivFun.toAddMonoidHom
      have hCA' : C_A'.IsPointed := by
        rintro y ⟨x, hx, rfl⟩ ⟨nx, hnx, heq⟩
        have hx_eq : nx = -x := bK.equivFun.injective (by simpa using heq)
        rw [hx_eq] at hnx; have hx0 : x = 0 := Subtype.ext (hCA _ hx hnx); simp [hx0]
      have hsum' : ∑ i : Jc, u' i ⊗ₜ[ℤ] v' i = 0 := by
        apply (TensorProduct.piScalarRight ℤ ℤ (Fin r' → ℤ) (Fin s)).injective
        rw [map_sum, map_zero]; ext j : 1
        simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
          Finset.sum_apply, Pi.zero_apply]
        apply bK.equivFun.symm.injective; apply Subtype.ext
        simp only [map_sum, map_zsmul, LinearEquiv.symm_apply_apply, map_zero, u', v']
        change K.subtype (∑ x : Jc, v x.val j • ⟨u x.val, hu_mem_K x.val x.property⟩) = 0
        rw [map_sum]; simp only [map_zsmul, Submodule.coe_subtype]
        have hpi := congrArg (fun t : (Fin r → ℤ) ⊗[ℤ] (Fin s → ℤ) ↦
          TensorProduct.piScalarRight ℤ ℤ (Fin r → ℤ) (Fin s) t j) hsum
        rw [map_zero, Pi.zero_apply, map_sum] at hpi
        simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
          Finset.sum_apply] at hpi
        rw [← Finset.sum_subtype (p := fun i ↦ i ∉ J) (Finset.univ.filter (fun i ↦ i ∉ J))
          (fun _ ↦ by simp) (fun i ↦ v i j • u i), ← hpi]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiJc ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hiJc
        rw [hv_zero_of_mem_J i hiJc, Pi.zero_apply, zero_smul]
      have ih_res := ih r' hr'_lt C_A' hCA' C_B hCB u'
        (fun i ↦ ⟨⟨u i.val, hu_mem_K i.val i.property⟩, hu i.val, rfl⟩) v' (fun i ↦ hv i.val) hsum'
      intro i; by_cases hiJ : i ∈ J
      · exact Or.inr (hv_zero_of_mem_J i hiJ)
      · rcases ih_res ⟨i, hiJ⟩ with hum | hvm
        · have hum' : bK.equivFun ⟨u i, hu_mem_K i hiJ⟩ = 0 := hum
          exact Or.inl (congrArg Subtype.val (bK.equivFun.injective (hum'.trans (map_zero _).symm)))
        · exact Or.inr hvm

private noncomputable def evalSub {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (A₀ : Submodule ℤ A) (B₀ : Submodule ℤ B) : FreeAddMonoid (A × B) →+ A₀ ⊗[ℤ] B₀ := by
  classical exact FreeAddMonoid.lift fun p ↦
    if h : p.1 ∈ A₀ ∧ p.2 ∈ B₀ then (⟨p.1, h.1⟩ : A₀) ⊗ₜ[ℤ] (⟨p.2, h.2⟩ : B₀) else 0

private lemma evalSub_of {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (A₀ : Submodule ℤ A) (B₀ : Submodule ℤ B) {a : A} {b : B} (ha : a ∈ A₀) (hb : b ∈ B₀) :
    evalSub A₀ B₀ (FreeAddMonoid.of (a, b)) = (⟨a, ha⟩ : A₀) ⊗ₜ[ℤ] (⟨b, hb⟩ : B₀) := by
  classical
  change (if h : a ∈ A₀ ∧ b ∈ B₀ then (⟨a, h.1⟩ : A₀) ⊗ₜ[ℤ] (⟨b, h.2⟩ : B₀) else 0) = _
  simp [ha, hb]

private lemma evalSub_mono {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {A₀ A₁ : Submodule ℤ A} {B₀ B₁ : Submodule ℤ B} (hA : A₀ ≤ A₁) (hB : B₀ ≤ B₁)
    (x : FreeAddMonoid (A × B)) (hx : ∀ p ∈ x.toList, p.1 ∈ A₀ ∧ p.2 ∈ B₀) :
    TensorProduct.map (Submodule.inclusion hA) (Submodule.inclusion hB) (evalSub A₀ B₀ x) =
      evalSub A₁ B₁ x := by
  induction x using FreeAddMonoid.inductionOn with
  | zero => simp
  | of p =>
    have hp := hx p (by simp)
    rw [evalSub_of A₀ B₀ hp.1 hp.2, TensorProduct.map_tmul, evalSub_of A₁ B₁ (hA hp.1) (hB hp.2)]
    rfl
  | add x y ihx ihy =>
    rw [map_add, map_add, map_add, ihx (fun p hp ↦ hx p (by simp [hp])),
      ihy (fun p hp ↦ hx p (by simp [hp]))]

private lemma mem_span_toList {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (z : FreeAddMonoid (A × B)) :
    ∃ (A₀ : Submodule ℤ A) (B₀ : Submodule ℤ B), Module.Finite ℤ A₀ ∧ Module.Finite ℤ B₀ ∧
      ∀ p ∈ z.toList, p.1 ∈ A₀ ∧ p.2 ∈ B₀ := by
  classical
  let S : Set (A × B) := (z.toList.toFinset : Set (A × B))
  have hS : S.Finite := Finset.finite_toSet _
  refine ⟨Submodule.span ℤ (Prod.fst '' S), Submodule.span ℤ (Prod.snd '' S),
    Module.Finite.span_of_finite ℤ (hS.image Prod.fst),
    Module.Finite.span_of_finite ℤ (hS.image Prod.snd), fun p hp ↦ ?_⟩
  have hpS : p ∈ S := Finset.mem_coe.mpr (List.mem_toFinset.mpr hp)
  exact ⟨Submodule.subset_span ⟨p, hpS, rfl⟩, Submodule.subset_span ⟨p, hpS, rfl⟩⟩

private lemma tensor_addConGen_rel_fg {A B : Type*} [AddCommGroup A] [AddCommGroup B] :
    ∀ {x y : FreeAddMonoid (A × B)}, AddConGen.Rel (TensorProduct.Eqv ℤ A B) x y →
      ∃ (A₀ : Submodule ℤ A) (B₀ : Submodule ℤ B), Module.Finite ℤ A₀ ∧ Module.Finite ℤ B₀ ∧
        (∀ p ∈ x.toList, p.1 ∈ A₀ ∧ p.2 ∈ B₀) ∧ (∀ p ∈ y.toList, p.1 ∈ A₀ ∧ p.2 ∈ B₀) ∧
        evalSub A₀ B₀ x = evalSub A₀ B₀ y := by
  intro x y h; induction h with
  | of x y h_eqv =>
    obtain ⟨A₀, B₀, hA, hB, hmem⟩ := mem_span_toList (x + y)
    have hx : ∀ p ∈ x.toList, p.1 ∈ A₀ ∧ p.2 ∈ B₀ := fun p hp ↦ hmem p (by simp [hp])
    have hy : ∀ p ∈ y.toList, p.1 ∈ A₀ ∧ p.2 ∈ B₀ := fun p hp ↦ hmem p (by simp [hp])
    refine ⟨A₀, B₀, hA, hB, hx, hy, ?_⟩
    cases h_eqv with
    | of_zero_left n =>
      have h0 := hx (0, n) (by simp)
      simp [evalSub_of A₀ B₀ h0.1 h0.2, show (⟨0, h0.1⟩ : A₀) = 0 from rfl]
    | of_zero_right m =>
      have h0 := hx (m, 0) (by simp)
      simp [evalSub_of A₀ B₀ h0.1 h0.2, show (⟨0, h0.2⟩ : B₀) = 0 from rfl]
    | of_add_left m₁ m₂ n =>
      have h1 := hx (m₁, n) (by simp); have h2 := hx (m₂, n) (by simp)
      have h3 := hy (m₁ + m₂, n) (by simp)
      rw [map_add, evalSub_of A₀ B₀ h1.1 h1.2, evalSub_of A₀ B₀ h2.1 h2.2,
        evalSub_of A₀ B₀ h3.1 h3.2, ← TensorProduct.add_tmul]; rfl
    | of_add_right m n₁ n₂ =>
      have h1 := hx (m, n₁) (by simp); have h2 := hx (m, n₂) (by simp)
      have h3 := hy (m, n₁ + n₂) (by simp)
      rw [map_add, evalSub_of A₀ B₀ h1.1 h1.2, evalSub_of A₀ B₀ h2.1 h2.2,
        evalSub_of A₀ B₀ h3.1 h3.2, ← TensorProduct.tmul_add]; rfl
    | of_smul r m n =>
      have h1 := hx (r • m, n) (by simp); have h2 := hy (m, r • n) (by simp)
      rw [evalSub_of A₀ B₀ h1.1 h1.2, evalSub_of A₀ B₀ h2.1 h2.2,
        show (⟨r • m, h1.1⟩ : A₀) = r • ⟨m, h2.1⟩ from rfl,
        show (⟨r • n, h2.2⟩ : B₀) = r • ⟨n, h1.2⟩ from rfl, TensorProduct.smul_tmul]
    | add_comm u v => simp [add_comm]
  | refl x =>
    obtain ⟨A₀, B₀, hA, hB, hm⟩ := mem_span_toList x; exact ⟨A₀, B₀, hA, hB, hm, hm, rfl⟩
  | symm _ ih =>
    obtain ⟨A₀, B₀, h1, h2, hx, hy, heq⟩ := ih; exact ⟨A₀, B₀, h1, h2, hy, hx, heq.symm⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨A₁, B₁, _, _, hx₁, hz₁, heq₁⟩ := ih₁; obtain ⟨A₂, B₂, _, _, hz₂, hy₂, heq₂⟩ := ih₂
    refine ⟨A₁ ⊔ A₂, B₁ ⊔ B₂, inferInstance, inferInstance,
      fun p hp ↦ ⟨Submodule.mem_sup_left (hx₁ p hp).1, Submodule.mem_sup_left (hx₁ p hp).2⟩,
      fun p hp ↦ ⟨Submodule.mem_sup_right (hy₂ p hp).1, Submodule.mem_sup_right (hy₂ p hp).2⟩, ?_⟩
    rw [← evalSub_mono le_sup_left le_sup_left _ hx₁, heq₁,
      evalSub_mono le_sup_left le_sup_left _ hz₁, ← evalSub_mono le_sup_right le_sup_right _ hz₂,
      heq₂, evalSub_mono le_sup_right le_sup_right _ hy₂]
  | add _ _ ih₁ ih₂ =>
    obtain ⟨A₁, B₁, _, _, hx₁, hy₁, heq₁⟩ := ih₁; obtain ⟨A₂, B₂, _, _, hx₂, hy₂, heq₂⟩ := ih₂
    refine ⟨A₁ ⊔ A₂, B₁ ⊔ B₂, inferInstance, inferInstance, ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_append.mp (by simpa using hp) with hp₁ | hp₂
      · exact ⟨Submodule.mem_sup_left (hx₁ p hp₁).1, Submodule.mem_sup_left (hx₁ p hp₁).2⟩
      · exact ⟨Submodule.mem_sup_right (hx₂ p hp₂).1, Submodule.mem_sup_right (hx₂ p hp₂).2⟩
    · intro p hp; rcases List.mem_append.mp (by simpa using hp) with hp₁ | hp₂
      · exact ⟨Submodule.mem_sup_left (hy₁ p hp₁).1, Submodule.mem_sup_left (hy₁ p hp₁).2⟩
      · exact ⟨Submodule.mem_sup_right (hy₂ p hp₂).1, Submodule.mem_sup_right (hy₂ p hp₂).2⟩
    · simp only [map_add]; rw [← evalSub_mono le_sup_left le_sup_left _ hx₁, heq₁,
        evalSub_mono le_sup_left le_sup_left _ hy₁, ← evalSub_mono le_sup_right le_sup_right _ hx₂,
        heq₂, evalSub_mono le_sup_right le_sup_right _ hy₂]

private lemma torsionQuot_zero_of_nonneg {A : Type*} [AddCommGroup A] [PartialOrder A]
    [IsOrderedAddMonoid A] (A₀ : Submodule ℤ A) {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (A₀ ⧸ Submodule.torsion ℤ A₀)) (a : A₀) (ha : 0 ≤ (a : A))
    (hφ : b.equivFun ((Submodule.torsion ℤ A₀).mkQ a) = 0) : (a : A) = 0 := by
  obtain ⟨n, hn⟩ := (Submodule.Quotient.mk_eq_zero _).mp (b.equivFun.injective (by simpa using hφ))
  have hn_pos : 0 < (n : ℤ).natAbs := Int.natAbs_pos.mpr (nonZeroDivisors.coe_ne_zero n)
  have hnsmul : (n : ℤ).natAbs • (a : A) = 0 := by
    have ha0 : (n : ℤ) • (a : A) = 0 := congrArg Subtype.val hn
    rcases Int.natAbs_eq (n : ℤ) with hpos | hneg
    · rw [← natCast_zsmul, ← hpos]; exact ha0
    · have h1 : -(((n : ℤ).natAbs : ℤ) • (a : A)) = 0 := by rw [← neg_zsmul, ← hneg]; exact ha0
      rw [← natCast_zsmul]; exact neg_eq_zero.mp h1
  exact eq_zero_of_nonneg_of_nsmul_eq_zero ha hn_pos hnsmul

private lemma torsionQuot_pointed {A : Type*} [AddCommGroup A] [PartialOrder A]
    [IsOrderedAddMonoid A] (A₀ : Submodule ℤ A) {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (A₀ ⧸ Submodule.torsion ℤ A₀)) :
    (((AddSubmonoid.nonneg A).comap A₀.subtype.toAddMonoidHom).map
      (b.equivFun.toLinearMap.comp (Submodule.torsion ℤ A₀).mkQ).toAddMonoidHom).IsPointed := by
  rintro y ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, heq⟩
  let φ := (b.equivFun.toLinearMap.comp (Submodule.torsion ℤ A₀).mkQ).toAddMonoidHom
  have hadd : (b.equivFun.toLinearMap.comp (Submodule.torsion ℤ A₀).mkQ) (a₁ + a₂) = 0 := by
    change φ (a₁ + a₂) = 0; rw [map_add, show φ a₂ = -φ a₁ from heq, add_neg_cancel]
  have hsum0 : (a₁ : A) + (a₂ : A) = 0 :=
    torsionQuot_zero_of_nonneg A₀ b (a₁ + a₂) (add_nonneg ha₁ ha₂) hadd
  have ha₁0 : a₁ = 0 := Subtype.ext (le_antisymm ((le_add_of_nonneg_right ha₂).trans_eq hsum0) ha₁)
  simp [ha₁0]

private lemma sum_tmul_eq_zero_imp {A B : Type*} [AddCommGroup A] [PartialOrder A]
    [IsOrderedAddMonoid A] [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B]
    {N : ℕ} {u : Fin N → A} {v : Fin N → B} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i : Fin N, u i ⊗ₜ[ℤ] v i = 0) : ∀ i : Fin N, u i ⊗ₜ[ℤ] v i = 0 := by
  let l : List (A × B) := List.ofFn fun i : Fin N ↦ (u i, v i)
  let x : FreeAddMonoid (A × B) := (l.map FreeAddMonoid.of).sum
  let mkT : FreeAddMonoid (A × B) →+ A ⊗[ℤ] B := (addConGen (TensorProduct.Eqv ℤ A B)).mk'
  have hx_quot : mkT x = mkT 0 := by
    rw [map_zero]
    simp only [x, l, map_list_sum, List.map_ofFn, Function.comp_def, List.sum_ofFn]; exact hsum
  obtain ⟨A₀, B₀, _, _, hx_mem, _, heq⟩ := tensor_addConGen_rel_fg (Quotient.exact hx_quot)
  have hmem_sum : ∀ (ys : List (A × B)) (p : A × B),
      p ∈ ys → p ∈ (ys.map FreeAddMonoid.of).sum.toList := by
    intro ys p hp; induction ys with
    | nil => cases hp
    | cons q ys ih =>
      simp only [List.map_cons, List.sum_cons, FreeAddMonoid.toList_add, FreeAddMonoid.toList_of,
        List.singleton_append, List.mem_cons]
      exact (List.mem_cons.mp hp).imp_right ih
  have hi_mem : ∀ i : Fin N, u i ∈ A₀ ∧ v i ∈ B₀ := fun i ↦
    hx_mem (u i, v i) (hmem_sum l (u i, v i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
  let u₀ : Fin N → A₀ := fun i ↦ ⟨u i, (hi_mem i).1⟩
  let v₀ : Fin N → B₀ := fun i ↦ ⟨v i, (hi_mem i).2⟩
  have hsum₀ : ∑ i : Fin N, u₀ i ⊗ₜ[ℤ] v₀ i = 0 := by
    rw [show evalSub A₀ B₀ 0 = 0 from map_zero _] at heq; rw [← heq]
    simp only [x, l, map_list_sum, List.map_ofFn, Function.comp_def, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ ↦ (evalSub_of A₀ B₀ (hi_mem i).1 (hi_mem i).2).symm
  obtain ⟨r, bA⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := A₀ ⧸ Submodule.torsion ℤ A₀)
  obtain ⟨s, bB⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := B₀ ⧸ Submodule.torsion ℤ B₀)
  let φA : A₀ →ₗ[ℤ] (Fin r → ℤ) := bA.equivFun.toLinearMap.comp (Submodule.torsion ℤ A₀).mkQ
  let φB : B₀ →ₗ[ℤ] (Fin s → ℤ) := bB.equivFun.toLinearMap.comp (Submodule.torsion ℤ B₀).mkQ
  have hsum_pi : ∑ i : Fin N, φA (u₀ i) ⊗ₜ[ℤ] φB (v₀ i) = 0 := by
    simpa [map_sum, TensorProduct.map_tmul] using congrArg (TensorProduct.map φA φB) hsum₀
  have hres := fin_pi_int_tensor_zero_imp r _ (torsionQuot_pointed A₀ bA) _
    (torsionQuot_pointed B₀ bB) (fun i ↦ φA (u₀ i)) (fun i ↦ ⟨u₀ i, hu i, rfl⟩)
    (fun i ↦ φB (v₀ i)) (fun i ↦ ⟨v₀ i, hv i, rfl⟩) hsum_pi
  intro i; rcases hres i with hu0 | hv0
  · have hu_eq : u i = 0 := torsionQuot_zero_of_nonneg A₀ bA (u₀ i) (hu i) hu0
    rw [hu_eq, TensorProduct.zero_tmul]
  · have hv_eq : v i = 0 := torsionQuot_zero_of_nonneg B₀ bB (v₀ i) (hv i) hv0
    rw [hv_eq, TensorProduct.tmul_zero]

/-- Goodearl–Handelman pointedness theorem: the tensor cone `POGTensor.cone A B` in `A ⊗[ℤ] B`
is pointed (`x ∈ cone A B → -x ∈ cone A B → x = 0`). -/
theorem isPointed_cone (A B : UnitalPOGroup.{u}) : (cone A B).IsPointed := by
  intro x hx hnx
  obtain ⟨m, a, b, ha, hb, rfl⟩ := exists_fin_sum_of_mem_cone hx
  obtain ⟨k, a', b', ha', hb', hnx_eq⟩ := exists_fin_sum_of_mem_cone hnx
  let u : Fin (m + k) → A := Fin.addCases a a'
  let v : Fin (m + k) → B := Fin.addCases b b'
  have hsum : ∑ i : Fin (m + k), u i ⊗ₜ[ℤ] v i = 0 := by
    rw [Fin.sum_univ_add]; simp only [u, v, Fin.addCases_left, Fin.addCases_right]
    rw [← hnx_eq, add_neg_cancel]
  have hu' : ∀ i : Fin (m + k), 0 ≤ u i := fun i ↦ by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [u, ha, ha']
  have hv' : ∀ i : Fin (m + k), 0 ≤ v i := fun i ↦ by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [v, hb, hb']
  have hzero := sum_tmul_eq_zero_imp hu' hv' hsum
  exact Finset.sum_eq_zero fun i _ ↦ by simpa [u, v] using hzero (Fin.castAdd k i)

/-- Pointedness `Fact` instance for `POGTensor.cone A B`. -/
instance instFactIsPointedCone (A B : UnitalPOGroup.{u}) :
    Fact (cone A B).IsPointed := ⟨isPointed_cone A B⟩

/-- Proof that `A.unit ⊗ₜ[ℤ] B.unit` is an order unit in `Order.WithCone (POGTensor.cone A B)`. -/
theorem isOrderUnit_unit (A B : UnitalPOGroup.{u}) :
    Order.IsOrderUnit (Order.WithCone.toCone (G := A ⊗[ℤ] B) (cone A B) (A.unit ⊗ₜ[ℤ] B.unit)) := by
  refine Order.IsOrderUnit.of_forall_exists_le_nsmul
    (Order.WithCone.nonneg_iff_mem.mpr
      (tmul_mem_cone A.isOrderUnit_unit.nonneg B.isOrderUnit_unit.nonneg)) fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (Order.WithCone.toCone (G := A ⊗[ℤ] B) (cone A B)).surjective x
  suffices h : ∀ z : A ⊗[ℤ] B, ∃ n : ℕ, n • (A.unit ⊗ₜ[ℤ] B.unit) - z ∈ cone A B by
    obtain ⟨n, hn⟩ := h y
    exact ⟨n, Order.WithCone.le_iff_sub_mem.mpr (by simpa [← map_nsmul, ← map_sub] using hn)⟩
  intro z; refine TensorProduct.inductionOn z (fun a b ↦ ?_) ?_
  · obtain ⟨m, hm_lo, hm_hi⟩ := A.isOrderUnit_unit.2 a
    obtain ⟨k, hk_lo, hk_hi⟩ := B.isOrderUnit_unit.2 b
    refine ⟨3 * m * k, ?_⟩
    have hmem := add_mem (add_mem
      (tmul_mem_cone (sub_nonneg.mpr hm_hi) (neg_le_iff_add_nonneg'.mp hk_lo))
      (tmul_mem_cone (nsmul_nonneg A.isOrderUnit_unit.nonneg m) (sub_nonneg.mpr hk_hi)))
      (tmul_mem_cone (neg_le_iff_add_nonneg'.mp hm_lo) (nsmul_nonneg B.isOrderUnit_unit.nonneg k))
    have hid :
        (m • A.unit - a) ⊗ₜ[ℤ] (k • B.unit + b) + (m • A.unit) ⊗ₜ[ℤ] (k • B.unit - b) +
        (m • A.unit + a) ⊗ₜ[ℤ] (k • B.unit) =
        (3 * m * k) • (A.unit ⊗ₜ[ℤ] B.unit) - a ⊗ₜ[ℤ] b := by
      simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.add_tmul,
        TensorProduct.tmul_add, ← natCast_zsmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
        smul_add, smul_sub, smul_smul]
      push_cast
      have h3 : (3 * (m : ℤ) * (k : ℤ)) • (A.unit ⊗ₜ[ℤ] B.unit) =
          ((k : ℤ) * (m : ℤ)) • (A.unit ⊗ₜ[ℤ] B.unit) +
          ((k : ℤ) * (m : ℤ)) • (A.unit ⊗ₜ[ℤ] B.unit) +
          ((k : ℤ) * (m : ℤ)) • (A.unit ⊗ₜ[ℤ] B.unit) := by
        rw [← add_smul, ← add_smul]; congr 1; ring
      rw [h3]; abel
    rwa [hid] at hmem
  · rintro z₁ z₂ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩; refine ⟨n₁ + n₂, ?_⟩
    rw [show (n₁ + n₂) • (A.unit ⊗ₜ[ℤ] B.unit) - (z₁ + z₂) =
      (n₁ • (A.unit ⊗ₜ[ℤ] B.unit) - z₁) + (n₂ • (A.unit ⊗ₜ[ℤ] B.unit) - z₂) by
      rw [add_nsmul]; abel]
    exact add_mem hn₁ hn₂

end POGTensor

/-- The tensor product `(A, u) ⊗ (B, v) = (A ⊗[ℤ] B, u ⊗ v)` of two unital partially ordered
abelian groups, ordered by the pointed positive cone `POGTensor.cone A B`. -/
@[expose] noncomputable def POGTensor (A B : UnitalPOGroup.{u}) : UnitalPOGroup.{u} where
  carrier := Order.WithCone (POGTensor.cone A B)
  unit := Order.WithCone.toCone (G := A ⊗[ℤ] B) (POGTensor.cone A B) (A.unit ⊗ₜ[ℤ] B.unit)
  isOrderUnit_unit := POGTensor.isOrderUnit_unit A B

namespace POGTensor

/-- Underlying carrier definition of `POGTensor A B`. -/
theorem carrier_def (A B : UnitalPOGroup.{u}) :
    (POGTensor A B : Type u) = Order.WithCone (cone A B) := rfl

/-- Order unit definition of `POGTensor A B`. -/
theorem unit_def (A B : UnitalPOGroup.{u}) :
    (POGTensor A B).unit = Order.WithCone.toCone (G := A ⊗[ℤ] B) (cone A B) (A.unit ⊗ₜ[ℤ] B.unit) :=
  rfl

/-- Characterization of the partial order on `POGTensor A B` via `POGTensor.cone A B`. -/
theorem le_iff {A B : UnitalPOGroup.{u}} {x y : POGTensor A B} :
    x ≤ y ↔ Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B) y -
      Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B) x ∈ cone A B :=
  @Order.WithCone.le_iff_sub_mem (A ⊗[ℤ] B) _ (cone A B) _ x y

@[simp, grind =] theorem nonneg_iff_mem_cone {A B : UnitalPOGroup.{u}} {x : POGTensor A B} :
    0 ≤ x ↔ Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B) x ∈ cone A B :=
  @Order.WithCone.nonneg_iff_mem (A ⊗[ℤ] B) _ (cone A B) _ x

/-- The canonical pure tensor element `a ⊗ₜ b` in `POGTensor A B`. -/
noncomputable def tmul {A B : UnitalPOGroup.{u}} (a : A) (b : B) : POGTensor A B :=
  Order.WithCone.toCone (G := A ⊗[ℤ] B) (cone A B) (a ⊗ₜ[ℤ] b)

@[simp, grind =] theorem ofCone_tmul {A B : UnitalPOGroup.{u}} (a : A) (b : B) :
    Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B) (tmul a b) = a ⊗ₜ[ℤ] b := (rfl)

private lemma ofCone_add {A B : UnitalPOGroup.{u}} (x y : POGTensor A B) :
    Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B) (x + y) =
      Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B) x +
      Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B) y :=
  map_add (Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B)) x y

private lemma ofCone_zsmul {A B : UnitalPOGroup.{u}} (k : ℤ) (x : POGTensor A B) :
    Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B) (k • x) =
      k • Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B) x :=
  map_zsmul (Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B)) k x

@[simp, grind =] theorem tmul_add_left {A B : UnitalPOGroup.{u}} (a₁ a₂ : A) (b : B) :
    tmul (a₁ + a₂) b = tmul a₁ b + tmul a₂ b :=
  (Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B)).injective <| by
    rw [ofCone_tmul, ofCone_add, ofCone_tmul, ofCone_tmul, TensorProduct.add_tmul]

@[simp, grind =] theorem tmul_add_right {A B : UnitalPOGroup.{u}} (a : A) (b₁ b₂ : B) :
    tmul a (b₁ + b₂) = tmul a b₁ + tmul a b₂ :=
  (Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B)).injective <| by
    rw [ofCone_tmul, ofCone_add, ofCone_tmul, ofCone_tmul, TensorProduct.tmul_add]

@[simp, grind =] theorem tmul_zero_left {A B : UnitalPOGroup.{u}} (b : B) :
    tmul (0 : A) b = 0 :=
  (Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B)).injective <| by
    rw [ofCone_tmul, TensorProduct.zero_tmul]; exact (map_zero _).symm

@[simp, grind =] theorem tmul_zero_right {A B : UnitalPOGroup.{u}} (a : A) :
    tmul a (0 : B) = 0 :=
  (Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B)).injective <| by
    rw [ofCone_tmul, TensorProduct.tmul_zero]; exact (map_zero _).symm

@[simp, grind =] theorem tmul_neg_left {A B : UnitalPOGroup.{u}} (a : A) (b : B) :
    tmul (-a) b = -tmul a b :=
  eq_neg_of_add_eq_zero_left (by rw [← tmul_add_left, neg_add_cancel, tmul_zero_left])

@[simp, grind =] theorem tmul_neg_right {A B : UnitalPOGroup.{u}} (a : A) (b : B) :
    tmul a (-b) = -tmul a b :=
  eq_neg_of_add_eq_zero_left (by rw [← tmul_add_right, neg_add_cancel, tmul_zero_right])

@[simp, grind =] theorem tmul_sub_left {A B : UnitalPOGroup.{u}} (a₁ a₂ : A) (b : B) :
    tmul (a₁ - a₂) b = tmul a₁ b - tmul a₂ b := by
  rw [sub_eq_add_neg, tmul_add_left, tmul_neg_left, sub_eq_add_neg]

@[simp, grind =] theorem tmul_sub_right {A B : UnitalPOGroup.{u}} (a : A) (b₁ b₂ : B) :
    tmul a (b₁ - b₂) = tmul a b₁ - tmul a b₂ := by
  rw [sub_eq_add_neg, tmul_add_right, tmul_neg_right, sub_eq_add_neg]

@[simp, grind =] theorem tmul_zsmul_left {A B : UnitalPOGroup.{u}} (k : ℤ) (a : A) (b : B) :
    tmul (k • a) b = k • tmul a b :=
  (Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B)).injective <| by
    rw [ofCone_tmul, ofCone_zsmul, ofCone_tmul, TensorProduct.smul_tmul']

@[simp, grind =] theorem tmul_zsmul_right {A B : UnitalPOGroup.{u}} (a : A) (k : ℤ) (b : B) :
    tmul a (k • b) = k • tmul a b :=
  (Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B)).injective <| by
    rw [ofCone_tmul, ofCone_zsmul, ofCone_tmul, TensorProduct.tmul_smul]

theorem tmul_zsmul {A B : UnitalPOGroup.{u}} (k : ℤ) (a : A) (b : B) :
    tmul (k • a) b = tmul a (k • b) := by rw [tmul_zsmul_left, tmul_zsmul_right]

@[simp, grind =] theorem tmul_unit (A B : UnitalPOGroup.{u}) :
    tmul A.unit B.unit = (POGTensor A B).unit := (rfl)

/-- Positivity of `tmul a b` for `0 ≤ a` and `0 ≤ b`. -/
theorem tmul_nonneg {A B : UnitalPOGroup.{u}} {a : A} {b : B} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ tmul a b := nonneg_iff_mem_cone.mpr (tmul_mem_cone ha hb)

/-- Induction principle on `POGTensor A B` reducing to pure tensors `tmul a b` and sums. -/
@[elab_as_elim]
theorem inductionOn {A B : UnitalPOGroup.{u}} {P : POGTensor A B → Prop} (x : POGTensor A B)
    (tmul_case : ∀ a b, P (tmul a b)) (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  have h := TensorProduct.inductionOn
    (motive := fun y : A ⊗[ℤ] B ↦ P (Order.WithCone.toCone (G := A ⊗[ℤ] B) (cone A B) y))
    (Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B) x) (fun a b ↦ tmul_case a b)
    (fun y₁ y₂ ih₁ ih₂ ↦ by
      rw [map_add (Order.WithCone.toCone (G := A ⊗[ℤ] B) (cone A B)) y₁ y₂]
      exact add _ _ ih₁ ih₂)
  rwa [Order.WithCone.toCone_ofCone (cone A B) x] at h

/-- The canonical universal unital positive bihomomorphism `A × B → POGTensor A B`. -/
noncomputable def bihom (A B : UnitalPOGroup.{u}) : UnitalPOGBihom A B (POGTensor A B) :=
  ⟨tmul, tmul_add_left, tmul_add_right, fun _ _ ha hb ↦ tmul_nonneg ha hb, tmul_unit A B⟩

@[simp, grind =] theorem bihom_apply (A B : UnitalPOGroup.{u}) (a : A) (b : B) :
    bihom A B a b = tmul a b := (rfl)

/-- Universal property of `POGTensor A B`: lift a unital positive bihomomorphism
`β : UnitalPOGBihom A B C` to a `UnitalPOGroupHom (POGTensor A B) C`. -/
noncomputable def lift {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C) :
    UnitalPOGroupHom (POGTensor A B) C where
  toOrderAddMonoidHom :=
    { toAddMonoidHom :=
        β.toTensorAddHom.comp (Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B)).toAddMonoidHom
      monotone' := fun x y hxy ↦ by
        rw [← sub_nonneg]
        change 0 ≤ β.toTensorAddHom (Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B) y) -
          β.toTensorAddHom (Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B) x)
        rw [← map_sub]
        exact addMonoidHom_nonneg_of_mem_cone _ (fun _ _ ha hb ↦ by simpa using β.map_nonneg ha hb)
          (le_iff.mp hxy) }
  map_unit' := by change β.toTensorAddHom (A.unit ⊗ₜ[ℤ] B.unit) = C.unit; simp

@[simp, grind =] theorem lift_tmul {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C)
    (a : A) (b : B) : lift β (tmul a b) = β a b := β.toTensorAddHom_tmul a b

/-- Uniqueness of the universal lift `POGTensor.lift β`. -/
theorem lift_unique {A B C : UnitalPOGroup.{u}} (β : UnitalPOGBihom A B C)
    (f : UnitalPOGroupHom (POGTensor A B) C) (hf : ∀ (a : A) (b : B), f (tmul a b) = β a b) :
    f = lift β := by
  ext x; induction x using POGTensor.inductionOn with
  | tmul_case a b => simp [hf a b]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

/-- Natural bijection between `UnitalPOGroupHom (POGTensor A B) C` and `UnitalPOGBihom A B C`. -/
noncomputable def homEquivBihom (A B C : UnitalPOGroup.{u}) :
    UnitalPOGroupHom (POGTensor A B) C ≃ UnitalPOGBihom A B C where
  toFun f := (bihom A B).postcomp f
  invFun := lift
  left_inv f := (lift_unique _ f fun _ _ ↦ rfl).symm
  right_inv β := by ext a b; simp

@[simp, grind =] theorem homEquivBihom_apply {A B C : UnitalPOGroup.{u}}
    (f : UnitalPOGroupHom (POGTensor A B) C) (a : A) (b : B) :
    homEquivBihom A B C f a b = f (tmul a b) := (rfl)

@[simp, grind =] theorem homEquivBihom_symm_apply {A B C : UnitalPOGroup.{u}}
    (β : UnitalPOGBihom A B C) : (homEquivBihom A B C).symm β = lift β := (rfl)

/-- Functorial tensor product of morphisms in `UnitalPOGroupHom`. -/
noncomputable def mapHom {A₁ B₁ A₂ B₂ : UnitalPOGroup.{u}} (f : UnitalPOGroupHom A₁ B₁)
    (g : UnitalPOGroupHom A₂ B₂) : UnitalPOGroupHom (POGTensor A₁ A₂) (POGTensor B₁ B₂) :=
  lift ⟨fun a₁ a₂ ↦ tmul (f a₁) (g a₂), fun _ _ _ ↦ by simp [map_add],
    fun _ _ _ ↦ by simp [map_add], fun _ _ ha₁ ha₂ ↦
      tmul_nonneg (by simpa using OrderHomClass.mono f ha₁)
        (by simpa using OrderHomClass.mono g ha₂), by simp⟩

@[simp, grind =] theorem mapHom_tmul {A₁ B₁ A₂ B₂ : UnitalPOGroup.{u}}
    (f : UnitalPOGroupHom A₁ B₁) (g : UnitalPOGroupHom A₂ B₂) (a₁ : A₁) (a₂ : A₂) :
    mapHom f g (tmul a₁ a₂) = tmul (f a₁) (g a₂) := by simp [mapHom]

private noncomputable def assocSliceL (A B C : UnitalPOGroup.{u}) (c : C) :
    A ⊗[ℤ] B →+ POGTensor A (POGTensor B C) :=
  TensorProduct.liftAddHom
    ⟨⟨fun a ↦ ⟨⟨fun b ↦ tmul a (tmul b c), by simp⟩, fun _ _ ↦ by simp⟩, by ext b; simp⟩,
      fun _ _ ↦ by ext b; simp⟩
    fun k a b ↦ by
      change tmul (k • a) (tmul b c) = tmul a (tmul (k • b) c)
      rw [tmul_zsmul_left, tmul_zsmul_left, tmul_zsmul_right]

/-- Forward associator morphism `(A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)` in `UnitalPOGroupHom`. -/
noncomputable def assocHom (A B C : UnitalPOGroup.{u}) :
    UnitalPOGroupHom (POGTensor (POGTensor A B) C) (POGTensor A (POGTensor B C)) :=
  lift
    { toFun := fun x c ↦ assocSliceL A B C c (Order.WithCone.ofCone (G := A ⊗[ℤ] B) (cone A B) x)
      map_add_left' := fun x₁ x₂ c ↦ by rw [ofCone_add, map_add]
      map_add_right' := fun x c₁ c₂ ↦ by
        induction x using POGTensor.inductionOn with
        | tmul_case a b => simp [assocSliceL]
        | add x₁ x₂ ih₁ ih₂ => rw [ofCone_add, map_add, map_add, map_add, ih₁, ih₂]; abel
      map_nonneg' := fun {_ c} hx hc ↦ addMonoidHom_nonneg_of_mem_cone _
        (fun _ _ ha hb ↦ by simpa [assocSliceL] using tmul_nonneg ha (tmul_nonneg hb hc))
        (nonneg_iff_mem_cone.mp hx)
      map_unit' := by
        change assocSliceL A B C C.unit (A.unit ⊗ₜ[ℤ] B.unit) = _; simp [assocSliceL] }

@[simp, grind =] theorem assocHom_tmul (A B C : UnitalPOGroup.{u}) (a : A) (b : B) (c : C) :
    assocHom A B C (tmul (tmul a b) c) = tmul a (tmul b c) := by simp [assocHom, assocSliceL]

private noncomputable def assocSliceR (A B C : UnitalPOGroup.{u}) (a : A) :
    B ⊗[ℤ] C →+ POGTensor (POGTensor A B) C :=
  TensorProduct.liftAddHom
    ⟨⟨fun b ↦ ⟨⟨fun c ↦ tmul (tmul a b) c, by simp⟩, fun _ _ ↦ by simp⟩, by ext c; simp⟩,
      fun _ _ ↦ by ext c; simp⟩
    fun k b c ↦ by
      change tmul (tmul a (k • b)) c = tmul (tmul a b) (k • c)
      rw [tmul_zsmul_right, tmul_zsmul_left, tmul_zsmul_right]

/-- Inverse associator morphism `A ⊗ (B ⊗ C) → (A ⊗ B) ⊗ C` in `UnitalPOGroupHom`. -/
noncomputable def assocInv (A B C : UnitalPOGroup.{u}) :
    UnitalPOGroupHom (POGTensor A (POGTensor B C)) (POGTensor (POGTensor A B) C) :=
  lift
    { toFun := fun a y ↦ assocSliceR A B C a (Order.WithCone.ofCone (G := B ⊗[ℤ] C) (cone B C) y)
      map_add_left' := fun a₁ a₂ y ↦ by
        induction y using POGTensor.inductionOn with
        | tmul_case b c => simp [assocSliceR]
        | add y₁ y₂ ih₁ ih₂ => rw [ofCone_add, map_add, map_add, map_add, ih₁, ih₂]; abel
      map_add_right' := fun a y₁ y₂ ↦ by rw [ofCone_add, map_add]
      map_nonneg' := fun {a _} ha hy ↦ addMonoidHom_nonneg_of_mem_cone _
        (fun _ _ hb hc ↦ by simpa [assocSliceR] using tmul_nonneg (tmul_nonneg ha hb) hc)
        (nonneg_iff_mem_cone.mp hy)
      map_unit' := by
        change assocSliceR A B C A.unit (B.unit ⊗ₜ[ℤ] C.unit) = _; simp [assocSliceR] }

@[simp, grind =] theorem assocInv_tmul (A B C : UnitalPOGroup.{u}) (a : A) (b : B) (c : C) :
    assocInv A B C (tmul a (tmul b c)) = tmul (tmul a b) c := by simp [assocInv, assocSliceR]

/-- Extensionality on threefold left-associated tensor products. -/
theorem ext_threefold {A B C D : UnitalPOGroup.{u}}
    {f g : UnitalPOGroupHom (POGTensor (POGTensor A B) C) D}
    (h : ∀ (a : A) (b : B) (c : C), f (tmul (tmul a b) c) = g (tmul (tmul a b) c)) : f = g := by
  ext x; induction x using POGTensor.inductionOn with
  | tmul_case ab c =>
    induction ab using POGTensor.inductionOn with
    | tmul_case a b => exact h a b c
    | add x₁ x₂ ih₁ ih₂ => simp [tmul_add_left, map_add, ih₁, ih₂]
  | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- Extensionality on threefold right-associated tensor products. -/
theorem ext_threefold_right {A B C D : UnitalPOGroup.{u}}
    {f g : UnitalPOGroupHom (POGTensor A (POGTensor B C)) D}
    (h : ∀ (a : A) (b : B) (c : C), f (tmul a (tmul b c)) = g (tmul a (tmul b c))) : f = g := by
  ext x; induction x using POGTensor.inductionOn with
  | tmul_case a bc =>
    induction bc using POGTensor.inductionOn with
    | tmul_case b c => exact h a b c
    | add y₁ y₂ ih₁ ih₂ => simp [tmul_add_right, map_add, ih₁, ih₂]
  | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- Extensionality on fourfold left-associated tensor products. -/
theorem ext_fourfold {W X Y Z D : UnitalPOGroup.{u}}
    {f g : UnitalPOGroupHom (POGTensor (POGTensor (POGTensor W X) Y) Z) D}
    (h : ∀ (w : W) (x : X) (y : Y) (z : Z),
      f (tmul (tmul (tmul w x) y) z) = g (tmul (tmul (tmul w x) y) z)) : f = g := by
  apply ext_threefold; intro wx y z; induction wx using POGTensor.inductionOn with
  | tmul_case w x => exact h w x y z
  | add u₁ u₂ ih₁ ih₂ => simp [tmul_add_left, map_add, ih₁, ih₂]

/-- Universe-polymorphic forward left unitor `POGTensor uliftIntUnitalPOGroup.{u} A → A`. -/
noncomputable def leftUnitorHom (A : UnitalPOGroup.{u}) :
    UnitalPOGroupHom (POGTensor uliftIntUnitalPOGroup.{u} A) A :=
  lift ⟨fun (k : uliftIntUnitalPOGroup.{u}) a ↦ ULift.down k • a,
    fun k₁ k₂ a ↦ add_zsmul a (ULift.down k₁) (ULift.down k₂),
    fun k a₁ a₂ ↦ zsmul_add a₁ a₂ (ULift.down k),
    fun {_ _} hk ha ↦ by
      rw [← Int.toNat_of_nonneg (ULift.down_le.mpr hk), natCast_zsmul]; exact nsmul_nonneg ha _,
    one_zsmul A.unit⟩

@[simp, grind =] theorem leftUnitorHom_tmul (A : UnitalPOGroup.{u})
    (k : uliftIntUnitalPOGroup.{u}) (a : A) :
    leftUnitorHom A (tmul k a) = ULift.down k • a := by simp [leftUnitorHom]

/-- Universe-polymorphic inverse left unitor `A → POGTensor uliftIntUnitalPOGroup.{u} A`. -/
noncomputable def leftUnitorInv (A : UnitalPOGroup.{u}) :
    UnitalPOGroupHom A (POGTensor uliftIntUnitalPOGroup.{u} A) :=
  ⟨⟨⟨⟨fun a ↦ tmul uliftIntUnitalPOGroup.{u}.unit a, tmul_zero_right _⟩, tmul_add_right _⟩,
    fun _ _ ha ↦ by
      rw [← sub_nonneg, ← tmul_sub_right]
      exact tmul_nonneg uliftIntUnitalPOGroup.{u}.isOrderUnit_unit.nonneg (sub_nonneg.mpr ha)⟩,
    tmul_unit uliftIntUnitalPOGroup.{u} A⟩

@[simp, grind =] theorem leftUnitorInv_apply (A : UnitalPOGroup.{u}) (a : A) :
    leftUnitorInv A a = tmul uliftIntUnitalPOGroup.{u}.unit a := (rfl)

/-- Universe-polymorphic forward right unitor `POGTensor A uliftIntUnitalPOGroup.{u} → A`. -/
noncomputable def rightUnitorHom (A : UnitalPOGroup.{u}) :
    UnitalPOGroupHom (POGTensor A uliftIntUnitalPOGroup.{u}) A :=
  lift ⟨fun a (k : uliftIntUnitalPOGroup.{u}) ↦ ULift.down k • a,
    fun a₁ a₂ k ↦ zsmul_add a₁ a₂ (ULift.down k),
    fun a k₁ k₂ ↦ add_zsmul a (ULift.down k₁) (ULift.down k₂),
    fun {_ _} ha hk ↦ by
      rw [← Int.toNat_of_nonneg (ULift.down_le.mpr hk), natCast_zsmul]; exact nsmul_nonneg ha _,
    one_zsmul A.unit⟩

@[simp, grind =] theorem rightUnitorHom_tmul (A : UnitalPOGroup.{u})
    (a : A) (k : uliftIntUnitalPOGroup.{u}) :
    rightUnitorHom A (tmul a k) = ULift.down k • a := by simp [rightUnitorHom]

/-- Universe-polymorphic inverse right unitor `A → POGTensor A uliftIntUnitalPOGroup.{u}`. -/
noncomputable def rightUnitorInv (A : UnitalPOGroup.{u}) :
    UnitalPOGroupHom A (POGTensor A uliftIntUnitalPOGroup.{u}) :=
  ⟨⟨⟨⟨fun a ↦ tmul a uliftIntUnitalPOGroup.{u}.unit, tmul_zero_left _⟩,
    fun a₁ a₂ ↦ tmul_add_left a₁ a₂ _⟩,
    fun _ _ ha ↦ by
      rw [← sub_nonneg, ← tmul_sub_left]
      exact tmul_nonneg (sub_nonneg.mpr ha) uliftIntUnitalPOGroup.{u}.isOrderUnit_unit.nonneg⟩,
    tmul_unit A uliftIntUnitalPOGroup.{u}⟩

@[simp, grind =] theorem rightUnitorInv_apply (A : UnitalPOGroup.{u}) (a : A) :
    rightUnitorInv A a = tmul a uliftIntUnitalPOGroup.{u}.unit := (rfl)

end POGTensor
end AlgebraicTensor

namespace POGUnitCat

open POGTensor

/-- Associator isomorphism `(A ⊗ B) ⊗ C ≅ A ⊗ (B ⊗ C)` in `POGUnitCat.{u}`. -/
noncomputable def associatorIso (A B C : POGUnitCat.{u}) :
    POGTensor (POGTensor A B) C ≅ POGTensor A (POGTensor B C) where
  hom := ofHom (assocHom A B C)
  inv := ofHom (assocInv A B C)
  hom_inv_id := Hom.ext <| ext_threefold fun a b c ↦ by
    change assocInv A B C (assocHom A B C (tmul (tmul a b) c)) = tmul (tmul a b) c; simp
  inv_hom_id := Hom.ext <| ext_threefold_right fun a b c ↦ by
    change assocHom A B C (assocInv A B C (tmul a (tmul b c))) = tmul a (tmul b c); simp

/-- Left unitor isomorphism `POGTensor uliftIntUnitalPOGroup.{u} A ≅ A` in `POGUnitCat.{u}`. -/
noncomputable def leftUnitorIso (A : POGUnitCat.{u}) :
    POGTensor uliftIntUnitalPOGroup.{u} A ≅ A where
  hom := ofHom (leftUnitorHom A)
  inv := ofHom (leftUnitorInv A)
  hom_inv_id := POGUnitCat.ext fun x ↦ by
    induction x using POGTensor.inductionOn with
    | tmul_case k a =>
      have hk : ULift.down k • uliftIntUnitalPOGroup.{u}.unit = k := by
        apply ULift.ext; change ULift.down k • (1 : ℤ) = ULift.down k; simp
      simp only [comp_apply, id_apply, ConcreteCategory.hom_ofHom, leftUnitorHom_tmul,
        leftUnitorInv_apply, tmul_zsmul_right, ← tmul_zsmul_left, hk]
    | add x₁ x₂ ih₁ ih₂ =>
      simp only [comp_apply, id_apply] at ih₁ ih₂ ⊢; rw [map_add, map_add, ih₁, ih₂]
  inv_hom_id := POGUnitCat.ext fun a ↦ by
    change leftUnitorHom A (leftUnitorInv A a) = a
    rw [leftUnitorInv_apply, leftUnitorHom_tmul, uliftIntUnitalPOGroup_unit_down, one_zsmul]

/-- Right unitor isomorphism `POGTensor A uliftIntUnitalPOGroup.{u} ≅ A` in `POGUnitCat.{u}`. -/
noncomputable def rightUnitorIso (A : POGUnitCat.{u}) :
    POGTensor A uliftIntUnitalPOGroup.{u} ≅ A where
  hom := ofHom (rightUnitorHom A)
  inv := ofHom (rightUnitorInv A)
  hom_inv_id := POGUnitCat.ext fun x ↦ by
    induction x using POGTensor.inductionOn with
    | tmul_case a k =>
      have hk : ULift.down k • uliftIntUnitalPOGroup.{u}.unit = k := by
        apply ULift.ext; change ULift.down k • (1 : ℤ) = ULift.down k; simp
      simp only [comp_apply, id_apply, ConcreteCategory.hom_ofHom, rightUnitorHom_tmul,
        rightUnitorInv_apply, tmul_zsmul_left, ← tmul_zsmul_right, hk]
    | add x₁ x₂ ih₁ ih₂ =>
      simp only [comp_apply, id_apply] at ih₁ ih₂ ⊢; rw [map_add, map_add, ih₁, ih₂]
  inv_hom_id := POGUnitCat.ext fun a ↦ by
    change rightUnitorHom A (rightUnitorInv A a) = a
    rw [rightUnitorInv_apply, rightUnitorHom_tmul, uliftIntUnitalPOGroup_unit_down, one_zsmul]

/-- Monoidal category data on `POGUnitCat.{u}` with tensor product `POGTensor` and unit
`uliftIntUnitalPOGroup.{u}`. -/
noncomputable instance instMonoidalCategoryStruct : MonoidalCategoryStruct POGUnitCat.{u} where
  tensorObj A B := POGTensor A B
  whiskerLeft A {_ _} f := ofHom (mapHom (UnitalPOGroupHom.id A) f.hom)
  whiskerRight {_ _} f B := ofHom (mapHom f.hom (UnitalPOGroupHom.id B))
  tensorHom f g := ofHom (mapHom f.hom g.hom)
  tensorUnit := uliftIntUnitalPOGroup.{u}
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

open MonoidalCategory

/-- Underlying object definition of the monoidal product `A ⊗ B` in `POGUnitCat.{u}`. -/
theorem tensorObj_def (A B : POGUnitCat.{u}) : (A ⊗ B : POGUnitCat.{u}) = POGTensor A B := rfl

/-- Underlying object definition of the monoidal unit `𝟙_ POGUnitCat.{u}`. -/
theorem tensorUnit_def : (𝟙_ POGUnitCat.{u}) = uliftIntUnitalPOGroup.{u} := rfl

@[simp, grind =] theorem tensorHom_tmul {A₁ B₁ A₂ B₂ : POGUnitCat.{u}}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (a₁ : A₁) (a₂ : A₂) :
    (f ⊗ₘ g) (tmul a₁ a₂) = tmul (f a₁) (g a₂) := mapHom_tmul f.hom g.hom a₁ a₂

@[simp, grind =] theorem whiskerLeft_tmul (A : POGUnitCat.{u}) {B₁ B₂ : POGUnitCat.{u}}
    (f : B₁ ⟶ B₂) (a : A) (b : B₁) : (A ◁ f) (tmul a b) = tmul a (f b) := by
  change mapHom (UnitalPOGroupHom.id A) f.hom (tmul a b) = tmul a (f b); simp

@[simp, grind =] theorem whiskerRight_tmul {A₁ A₂ : POGUnitCat.{u}} (f : A₁ ⟶ A₂)
    (B : POGUnitCat.{u}) (a : A₁) (b : B) : (f ▷ B) (tmul a b) = tmul (f a) b := by
  change mapHom f.hom (UnitalPOGroupHom.id B) (tmul a b) = tmul (f a) b; simp

@[simp, grind =] theorem associator_hom_tmul (A B C : POGUnitCat.{u}) (a : A) (b : B) (c : C) :
    (α_ A B C).hom (tmul (tmul a b) c) = tmul a (tmul b c) := assocHom_tmul A B C a b c

@[simp, grind =] theorem associator_inv_tmul (A B C : POGUnitCat.{u}) (a : A) (b : B) (c : C) :
    (α_ A B C).inv (tmul a (tmul b c)) = tmul (tmul a b) c := assocInv_tmul A B C a b c

@[simp, grind =] theorem leftUnitor_hom_tmul (A : POGUnitCat.{u})
    (k : uliftIntUnitalPOGroup.{u}) (a : A) :
    (λ_ A).hom (tmul k a) = ULift.down k • a := leftUnitorHom_tmul A k a

@[simp, grind =] theorem leftUnitor_inv_apply (A : POGUnitCat.{u}) (a : A) :
    (λ_ A).inv a = tmul uliftIntUnitalPOGroup.{u}.unit a := (rfl)

@[simp, grind =] theorem rightUnitor_hom_tmul (A : POGUnitCat.{u})
    (a : A) (k : uliftIntUnitalPOGroup.{u}) :
    (ρ_ A).hom (tmul a k) = ULift.down k • a := rightUnitorHom_tmul A a k

@[simp, grind =] theorem rightUnitor_inv_apply (A : POGUnitCat.{u}) (a : A) :
    (ρ_ A).inv a = tmul a uliftIntUnitalPOGroup.{u}.unit := (rfl)

/-- Universe-polymorphic monoidal category structure on `POGUnitCat.{u}` with tensor product
`POGTensor` and unit `(ULift.{u} ℤ, up 1)` (`uliftIntUnitalPOGroup.{u}`). -/
noncomputable instance instMonoidalCategory : MonoidalCategory POGUnitCat.{u} :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ ↦ POGUnitCat.ext fun x ↦ by
      induction x using POGTensor.inductionOn with
      | tmul_case a b => simp
      | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂])
    (tensorHom_comp_tensorHom := fun _ _ _ _ ↦ POGUnitCat.ext fun x ↦ by
      induction x using POGTensor.inductionOn with
      | tmul_case a b => simp
      | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂])
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦
      Hom.ext <| ext_threefold fun a b c ↦ by
        change (α_ Y₁ Y₂ Y₃).hom (((f₁ ⊗ₘ f₂) ⊗ₘ f₃) (tmul (tmul a b) c)) =
          (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ((α_ X₁ X₂ X₃).hom (tmul (tmul a b) c)); simp)
    (leftUnitor_naturality := fun {X Y} f ↦ POGUnitCat.ext fun x ↦ by
      induction x using POGTensor.inductionOn with
      | tmul_case k a =>
        change (λ_ Y).hom ((𝟙 (𝟙_ POGUnitCat.{u}) ⊗ₘ f) (tmul k a)) = f ((λ_ X).hom (tmul k a))
        rw [tensorHom_tmul, id_apply, leftUnitor_hom_tmul, leftUnitor_hom_tmul, map_zsmul]
      | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂])
    (rightUnitor_naturality := fun {X Y} f ↦ POGUnitCat.ext fun x ↦ by
      induction x using POGTensor.inductionOn with
      | tmul_case a k =>
        change (ρ_ Y).hom ((f ⊗ₘ 𝟙 (𝟙_ POGUnitCat.{u})) (tmul a k)) = f ((ρ_ X).hom (tmul a k))
        rw [tensorHom_tmul, id_apply, rightUnitor_hom_tmul, rightUnitor_hom_tmul, map_zsmul]
      | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂])
    (pentagon := fun W X Y Z ↦ Hom.ext <| ext_fourfold fun w x y z ↦ by
      change (𝟙 W ⊗ₘ (α_ X Y Z).hom)
          ((α_ W (X ⊗ Y) Z).hom (((α_ W X Y).hom ⊗ₘ 𝟙 Z) (tmul (tmul (tmul w x) y) z))) =
        (α_ W X (Y ⊗ Z)).hom ((α_ (W ⊗ X) Y Z).hom (tmul (tmul (tmul w x) y) z)); simp)
    (triangle := fun X Y ↦ Hom.ext <| ext_threefold fun x (k : uliftIntUnitalPOGroup.{u}) y ↦ by
      change (𝟙 X ⊗ₘ (λ_ Y).hom) ((α_ X (𝟙_ POGUnitCat.{u}) Y).hom (tmul (tmul x k) y)) =
        ((ρ_ X).hom ⊗ₘ 𝟙 Y) (tmul (tmul x k) y)
      rw [associator_hom_tmul, tensorHom_tmul, id_apply, leftUnitor_hom_tmul,
        tensorHom_tmul, rightUnitor_hom_tmul, id_apply, tmul_zsmul_right, tmul_zsmul_left])

private noncomputable def leftUnitorIntHom (A : UnitalPOGroup.{0}) :
    UnitalPOGroupHom (POGTensor intUnitalPOGroup A) A :=
  lift ⟨fun (k : intUnitalPOGroup) a ↦ @id ℤ k • a,
    fun k₁ k₂ a ↦ add_zsmul a (@id ℤ k₁) (@id ℤ k₂), fun k a₁ a₂ ↦ zsmul_add a₁ a₂ (@id ℤ k),
    fun {k _} hk ha ↦ by
      have hk' : (0 : ℤ) ≤ @id ℤ k := hk
      rw [show @id ℤ k = (Int.toNat (@id ℤ k) : ℤ) from (Int.toNat_of_nonneg hk').symm,
        natCast_zsmul]
      exact nsmul_nonneg ha _,
    one_zsmul A.unit⟩

/-- Convenience left unitor isomorphism `POGTensor intUnitalPOGroup A ≅ A` in `POGUnitCat.{0}`. -/
noncomputable def leftUnitorIntIso (A : POGUnitCat.{0}) :
    POGTensor intUnitalPOGroup A ≅ A where
  hom := ofHom (leftUnitorIntHom A)
  inv := ofHom ⟨⟨⟨⟨fun a ↦ tmul intUnitalPOGroup.unit a, tmul_zero_right _⟩, tmul_add_right _⟩,
    fun _ _ ha ↦ by
      rw [← sub_nonneg, ← tmul_sub_right]
      exact tmul_nonneg intUnitalPOGroup.isOrderUnit_unit.nonneg (sub_nonneg.mpr ha)⟩,
    tmul_unit intUnitalPOGroup A⟩
  hom_inv_id := POGUnitCat.ext fun x ↦ by
    induction x using POGTensor.inductionOn with
    | tmul_case k a =>
      have hk : @id ℤ k • intUnitalPOGroup.unit = k :=
        (smul_eq_mul (@id ℤ k) (1 : ℤ)).trans (mul_one _)
      change tmul intUnitalPOGroup.unit (leftUnitorIntHom A (tmul k a)) = tmul k a
      rw [show leftUnitorIntHom A (tmul k a) = @id ℤ k • a from lift_tmul _ k a,
        tmul_zsmul_right, ← tmul_zsmul_left, hk]
    | add x₁ x₂ ih₁ ih₂ =>
      simp only [comp_apply, id_apply] at ih₁ ih₂ ⊢; rw [map_add, map_add, ih₁, ih₂]
  inv_hom_id := POGUnitCat.ext fun a ↦ (lift_tmul _ intUnitalPOGroup.unit a).trans (one_zsmul a)

@[simp, grind =] theorem leftUnitorIntIso_hom_tmul (A : POGUnitCat.{0})
    (k : intUnitalPOGroup) (a : A) :
    (leftUnitorIntIso A).hom (tmul k a) = @id ℤ k • a := lift_tmul _ k a

@[simp, grind =] theorem leftUnitorIntIso_inv_apply (A : POGUnitCat.{0}) (a : A) :
    (leftUnitorIntIso A).inv a = tmul intUnitalPOGroup.unit a := (rfl)

private noncomputable def rightUnitorIntHom (A : UnitalPOGroup.{0}) :
    UnitalPOGroupHom (POGTensor A intUnitalPOGroup) A :=
  lift ⟨fun a (k : intUnitalPOGroup) ↦ @id ℤ k • a,
    fun a₁ a₂ k ↦ zsmul_add a₁ a₂ (@id ℤ k), fun a k₁ k₂ ↦ add_zsmul a (@id ℤ k₁) (@id ℤ k₂),
    fun {_ k} ha hk ↦ by
      have hk' : (0 : ℤ) ≤ @id ℤ k := hk
      rw [show @id ℤ k = (Int.toNat (@id ℤ k) : ℤ) from (Int.toNat_of_nonneg hk').symm,
        natCast_zsmul]
      exact nsmul_nonneg ha _,
    one_zsmul A.unit⟩

/-- Convenience right unitor isomorphism `POGTensor A intUnitalPOGroup ≅ A` in `POGUnitCat.{0}`. -/
noncomputable def rightUnitorIntIso (A : POGUnitCat.{0}) :
    POGTensor A intUnitalPOGroup ≅ A where
  hom := ofHom (rightUnitorIntHom A)
  inv := ofHom ⟨⟨⟨⟨fun a ↦ tmul a intUnitalPOGroup.unit, tmul_zero_left _⟩,
    fun a₁ a₂ ↦ tmul_add_left a₁ a₂ _⟩,
    fun _ _ ha ↦ by
      rw [← sub_nonneg, ← tmul_sub_left]
      exact tmul_nonneg (sub_nonneg.mpr ha) intUnitalPOGroup.isOrderUnit_unit.nonneg⟩,
    tmul_unit A intUnitalPOGroup⟩
  hom_inv_id := POGUnitCat.ext fun x ↦ by
    induction x using POGTensor.inductionOn with
    | tmul_case a k =>
      have hk : @id ℤ k • intUnitalPOGroup.unit = k :=
        (smul_eq_mul (@id ℤ k) (1 : ℤ)).trans (mul_one _)
      change tmul (rightUnitorIntHom A (tmul a k)) intUnitalPOGroup.unit = tmul a k
      rw [show rightUnitorIntHom A (tmul a k) = @id ℤ k • a from lift_tmul _ a k,
        tmul_zsmul_left, ← tmul_zsmul_right, hk]
    | add x₁ x₂ ih₁ ih₂ =>
      simp only [comp_apply, id_apply] at ih₁ ih₂ ⊢; rw [map_add, map_add, ih₁, ih₂]
  inv_hom_id := POGUnitCat.ext fun a ↦ (lift_tmul _ a intUnitalPOGroup.unit).trans (one_zsmul a)

@[simp, grind =] theorem rightUnitorIntIso_hom_tmul (A : POGUnitCat.{0})
    (a : A) (k : intUnitalPOGroup) :
    (rightUnitorIntIso A).hom (tmul a k) = @id ℤ k • a := lift_tmul _ a k

@[simp, grind =] theorem rightUnitorIntIso_inv_apply (A : POGUnitCat.{0}) (a : A) :
    (rightUnitorIntIso A).inv a = tmul a intUnitalPOGroup.unit := (rfl)

end POGUnitCat

open MonoidalCategory in
/-- The canonical universe-polymorphic isomorphism
`(ULift.{u} ℤ, up 1) ⊗ (ULift.{u} ℤ, up 1) ≅ (ULift.{u} ℤ, up 1)` in `POGUnitCat.{u}`. -/
noncomputable def uliftIntTensorULiftIntIso :
    (uliftIntUnitalPOGroup.{u} : POGUnitCat.{u}) ⊗ (uliftIntUnitalPOGroup.{u} : POGUnitCat.{u}) ≅
      (uliftIntUnitalPOGroup.{u} : POGUnitCat.{u}) :=
  eqToIso (POGUnitCat.tensorObj_def _ _) ≪≫ POGUnitCat.leftUnitorIso uliftIntUnitalPOGroup.{u}

open MonoidalCategory in
/-- The canonical isomorphism `(ℤ, 1) ⊗ (ℤ, 1) ≅ (ℤ, 1)` in `POGUnitCat.{0}`. -/
noncomputable def intTensorIntIsoInt :
    (intUnitalPOGroup : POGUnitCat.{0}) ⊗ (intUnitalPOGroup : POGUnitCat.{0}) ≅
      (intUnitalPOGroup : POGUnitCat.{0}) :=
  eqToIso (POGUnitCat.tensorObj_def _ _) ≪≫ POGUnitCat.leftUnitorIntIso intUnitalPOGroup

end Order
