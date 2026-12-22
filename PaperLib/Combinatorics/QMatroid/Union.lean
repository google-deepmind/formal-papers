module

public import PaperLib.Combinatorics.QMatroid.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import TauCeti.LinearAlgebra.Submodule.Prod.Basic
public import TauCeti.LinearAlgebra.Submodule.Prod.Index

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Q-Matroid Union and Direct Sum

This module constructs the union `QMatroid.union` of two $q$-matroids on the same ground space,
the coordinate lifts `QMatroid.liftFst` and `QMatroid.liftSnd` to a product vector space
`E₁ × E₂`, and the direct sum `QMatroid.directSum` over an arbitrary division ring `F`. It
develops the full-lattice, split-subspace, projected split-subspace, and excess-set rank
formulas, characterizes independence and circuits of a direct sum via `QMatroid.directSumExcessSet`,
establishes split-subspace rank additivity and restriction/contraction minor equivalences, proves
symmetry, equivalence congruence, and the coproduct universal property, and includes concrete
witnesses over `ZMod 2`.

## Main declarations

- `QMatroid.union`, `QMatroid.union_def`, `QMatroid.union_rk_apply`, `QMatroid.union_rk_le`,
  `QMatroid.exists_le_union_rk_eq`, `QMatroid.union_rk_coe_int`, `QMatroid.union_comm`,
  `QMatroid.union_trivial_right`, `QMatroid.union_trivial_left`.
- `QMatroid.liftFst`, `QMatroid.liftSnd`, `QMatroid.directSum`, `QMatroid.directSum_def`.
- `QMatroid.directSum_rk_eq_sInf_univ`, `QMatroid.directSum_rk_eq_sInf_prod`,
  `QMatroid.exists_prod_directSum_rk_eq`, `QMatroid.directSum_rk_coe_int_eq_sInf_prod`,
  `QMatroid.directSum_rk_eq_sInf_prod_le_map`, `QMatroid.exists_prod_le_map_directSum_rk_eq`.
- `QMatroid.directSumExcessSet`, `QMatroid.mem_directSumExcessSet_iff`,
  `QMatroid.directSum_rk_eq_sInf_excessSet`, `QMatroid.directSum_isIndep_iff_disjoint_excessSet`,
  `QMatroid.directSum_isCircuit_iff_minimal_excessSet`.
- `QMatroid.directSum_rk_prod`, `QMatroid.directSum_rank`, `QMatroid.directSum_rk_map_inl`,
  `QMatroid.directSum_rk_map_inr`, `QMatroid.directSumRestrictFstEquiv`,
  `QMatroid.directSumRestrictSndEquiv`, `QMatroid.liftFstRestrictFstEquiv`,
  `QMatroid.liftFst_restrict_snd`, `QMatroid.liftSndRestrictSndEquiv`,
  `QMatroid.liftSnd_restrict_fst`, `QMatroid.directSumContractFstEquiv`,
  `QMatroid.directSumContractSndEquiv`, `QMatroid.directSumCommEquiv`,
  `QMatroid.Equiv.directSum`, `QMatroid.IsEquiv.directSum`,
  `QMatroid.trivial_directSum_trivial`, `QMatroid.free_directSum_free`.
- `QMatroid.directSum_rk_ge_of_le`, `QMatroid.isIndep_directSum_of_le`.

## References

* Heide Gluesing-Luerssen, Benjamin Jany, *Decompositions of q-Matroids Using Cyclic Flats*,
  arXiv:2302.02260 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Submodule

namespace QMatroid

private lemma sInf_image_le {α : Type*} (f : α → ℕ) {s : Set α} {a : α} (ha : a ∈ s) :
    sInf (f '' s) ≤ f a := Nat.sInf_le ⟨a, ha, rfl⟩

private lemma exists_sInf_image_eq {α : Type*} (f : α → ℕ) {s : Set α} (hs : s.Nonempty) :
    ∃ a ∈ s, sInf (f '' s) = f a :=
  let ⟨a, ha, hEq⟩ := Nat.sInf_mem (hs.image f); ⟨a, ha, hEq.symm⟩

private lemma coe_nat_sInf_eq_add_sInf_int {α : Type*} {s : Set α} (c : ℕ) (g d : α → ℕ)
    (hd : ∀ a ∈ s, d a ≤ c) (hs : s.Nonempty) :
    ((sInf ((fun a ↦ g a + (c - d a)) '' s) : ℕ) : ℤ) =
      c + sInf ((fun a ↦ (g a : ℤ) - d a) '' s) := by
  obtain ⟨a₀, ha₀, hEq⟩ := exists_sInf_image_eq (fun a ↦ g a + (c - d a)) hs
  have hle0 := hd a₀ ha₀
  have hlb : ∀ z ∈ (fun a ↦ (g a : ℤ) - d a) '' s, (g a₀ : ℤ) - d a₀ ≤ z := by
    rintro _ ⟨a, ha, rfl⟩
    have hle := sInf_image_le (fun a ↦ g a + (c - d a)) ha; have hda := hd a ha
    dsimp only; omega
  have hsInf : sInf ((fun a ↦ (g a : ℤ) - d a) '' s) = (g a₀ : ℤ) - d a₀ :=
    le_antisymm (csInf_le ⟨_, hlb⟩ ⟨a₀, ha₀, rfl⟩) (le_csInf ⟨_, ⟨a₀, ha₀, rfl⟩⟩ hlb)
  rw [hsInf, hEq]; omega

/-! ### 1. Q-Matroid Union -/

section Union

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- The union `M₁.union M₂` of two $q$-matroids on the same finite-dimensional ground space `E`,
defined via rank convolution over subspaces `X ≤ V`. -/
noncomputable def union (M₁ M₂ : QMatroid F E) : QMatroid F E where
  rk V := sInf ((fun X : Submodule F E ↦
    M₁.rk X + M₂.rk X + (Module.finrank F V - Module.finrank F X)) '' {X | X ≤ V})
  rk_le_finrank V := by
    have h := sInf_image_le
      (fun X : Submodule F E ↦ M₁.rk X + M₂.rk X + (Module.finrank F V - Module.finrank F X))
      (s := {X | X ≤ V}) (bot_le : (⊥ : Submodule F E) ≤ V)
    simpa [M₁.rk_bot, M₂.rk_bot, finrank_bot] using h
  rk_mono V W hVW := by
    obtain ⟨Y, hYW, hYeq⟩ := exists_sInf_image_eq
      (fun X : Submodule F E ↦ M₁.rk X + M₂.rk X + (Module.finrank F W - Module.finrank F X))
      (s := {X | X ≤ W}) ⟨⊥, (bot_le : (⊥ : Submodule F E) ≤ W)⟩
    have hle := sInf_image_le
      (fun Z : Submodule F E ↦ M₁.rk Z + M₂.rk Z + (Module.finrank F V - Module.finrank F Z))
      (s := {Z | Z ≤ V}) (inf_le_left : V ⊓ Y ≤ V)
    have h1 := M₁.rk_mono (inf_le_right : V ⊓ Y ≤ Y)
    have h2 := M₂.rk_mono (inf_le_right : V ⊓ Y ≤ Y)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq V Y
    have hdimX := Submodule.finrank_mono (inf_le_left : V ⊓ Y ≤ V)
    have hdimY := Submodule.finrank_mono hYW
    have hdimSup := Submodule.finrank_mono (sup_le hVW hYW)
    have hdimVY := Submodule.finrank_mono (le_sup_right : Y ≤ V ⊔ Y)
    change sInf _ ≤ sInf _; rw [hYeq]; omega
  rk_submodular V W := by
    obtain ⟨X, hXV, hXeq⟩ := exists_sInf_image_eq
      (fun Z : Submodule F E ↦ M₁.rk Z + M₂.rk Z + (Module.finrank F V - Module.finrank F Z))
      (s := {Z | Z ≤ V}) ⟨⊥, (bot_le : (⊥ : Submodule F E) ≤ V)⟩
    obtain ⟨Y, hYW, hYeq⟩ := exists_sInf_image_eq
      (fun Z : Submodule F E ↦ M₁.rk Z + M₂.rk Z + (Module.finrank F W - Module.finrank F Z))
      (s := {Z | Z ≤ W}) ⟨⊥, (bot_le : (⊥ : Submodule F E) ≤ W)⟩
    have hsup_le : X ⊔ Y ≤ V ⊔ W := sup_le_sup hXV hYW
    have hinf_le : X ⊓ Y ≤ V ⊓ W := inf_le_inf hXV hYW
    have hle_sup := sInf_image_le (fun Z : Submodule F E ↦
      M₁.rk Z + M₂.rk Z + (Module.finrank F ↥(V ⊔ W) - Module.finrank F Z))
      (s := {Z | Z ≤ V ⊔ W}) hsup_le
    have hle_inf := sInf_image_le (fun Z : Submodule F E ↦
      M₁.rk Z + M₂.rk Z + (Module.finrank F ↥(V ⊓ W) - Module.finrank F Z))
      (s := {Z | Z ≤ V ⊓ W}) hinf_le
    have hsub1 := M₁.rk_submodular X Y; have hsub2 := M₂.rk_submodular X Y
    have hmodVW := Submodule.finrank_sup_add_finrank_inf_eq V W
    have hmodXY := Submodule.finrank_sup_add_finrank_inf_eq X Y
    have hdimXV := Submodule.finrank_mono hXV; have hdimYW := Submodule.finrank_mono hYW
    have hdimSup := Submodule.finrank_mono hsup_le; have hdimInf := Submodule.finrank_mono hinf_le
    change sInf _ + sInf _ ≤ sInf _ + sInf _; rw [hXeq, hYeq]; omega

/-- Unfolded definition of the rank function of `M₁.union M₂`. -/
theorem union_def (M₁ M₂ : QMatroid F E) (V : Submodule F E) :
    (M₁.union M₂).rk V = sInf ((fun X : Submodule F E ↦
      M₁.rk X + M₂.rk X + (Module.finrank F V - Module.finrank F X)) '' {X | X ≤ V}) := rfl

@[simp, grind =] theorem union_rk_apply (M₁ M₂ : QMatroid F E) (V : Submodule F E) :
    (M₁.union M₂).rk V = sInf ((fun X : Submodule F E ↦
      M₁.rk X + M₂.rk X + (Module.finrank F V - Module.finrank F X)) '' {X | X ≤ V}) := rfl

/-- Upper bound on `(M₁.union M₂).rk V` from any subspace `X ≤ V`. -/
theorem union_rk_le (M₁ M₂ : QMatroid F E) {X V : Submodule F E} (hXV : X ≤ V) :
    (M₁.union M₂).rk V ≤ M₁.rk X + M₂.rk X + (Module.finrank F V - Module.finrank F X) :=
  sInf_image_le _ (s := {X | X ≤ V}) hXV

/-- Attainment of the minimum in `(M₁.union M₂).rk V` at some subspace `X ≤ V`. -/
theorem exists_le_union_rk_eq (M₁ M₂ : QMatroid F E) (V : Submodule F E) :
    ∃ X ≤ V, (M₁.union M₂).rk V = M₁.rk X + M₂.rk X + (Module.finrank F V - Module.finrank F X) :=
  exists_sInf_image_eq _ (s := {X | X ≤ V}) ⟨⊥, (bot_le : (⊥ : Submodule F E) ≤ V)⟩

/-- Integer-valued rank formula for `M₁.union M₂`:
`rk V = dim V + sInf {rk₁ X + rk₂ X - dim X | X ≤ V}`. -/
theorem union_rk_coe_int (M₁ M₂ : QMatroid F E) (V : Submodule F E) :
    ((M₁.union M₂).rk V : ℤ) = Module.finrank F V +
      sInf ((fun X : Submodule F E ↦
        (M₁.rk X : ℤ) + M₂.rk X - Module.finrank F X) '' {X | X ≤ V}) := by
  rw [union_rk_apply]
  simpa only [Nat.cast_add] using coe_nat_sInf_eq_add_sInf_int (s := {X | X ≤ V})
    (Module.finrank F V) (fun X ↦ M₁.rk X + M₂.rk X) (fun X ↦ Module.finrank F X)
    (fun _ hXV ↦ Submodule.finrank_mono hXV) ⟨⊥, (bot_le : (⊥ : Submodule F E) ≤ V)⟩

/-- Q-matroid union is commutative. -/
theorem union_comm (M₁ M₂ : QMatroid F E) : M₁.union M₂ = M₂.union M₁ := by
  have hle : ∀ N₁ N₂ : QMatroid F E, ∀ V, (N₁.union N₂).rk V ≤ (N₂.union N₁).rk V :=
    fun N₁ N₂ V ↦ by
      obtain ⟨X, hXV, hXeq⟩ := N₂.exists_le_union_rk_eq N₁ V
      have h := N₁.union_rk_le N₂ hXV; omega
  exact ext_rk fun V ↦ le_antisymm (hle M₁ M₂ V) (hle M₂ M₁ V)

/-- The trivial $q$-matroid is a right identity for `QMatroid.union`. -/
@[simp] theorem union_trivial_right (M : QMatroid F E) : M.union (trivial F E) = M := by
  refine ext_rk fun V ↦ le_antisymm ?_ ?_
  · have h := M.union_rk_le (trivial F E) (le_rfl : V ≤ V)
    rw [trivial_rk_apply, Nat.sub_self, add_zero, add_zero] at h; exact h
  · obtain ⟨X, hXV, hXeq⟩ := M.exists_le_union_rk_eq (trivial F E) V
    have hnull := M.rk_sub_le_rk_sup_add_finrank hXV; have hdim := Submodule.finrank_mono hXV
    rw [trivial_rk_apply] at hXeq; omega

/-- The trivial $q$-matroid is a left identity for `QMatroid.union`. -/
@[simp] theorem union_trivial_left (M : QMatroid F E) : (trivial F E).union M = M := by
  rw [union_comm, union_trivial_right]

end Union

/-! ### 2. Lifted Coordinate Q-Matroids and Direct Sum -/

section DirectSumDef

variable {F : Type*} [DivisionRing F]

/-- Lift of a $q$-matroid `M₁` on `E₁` to `E₁ × E₂` via the first coordinate projection. -/
def liftFst {E₁ : Type*} [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    (M₁ : QMatroid F E₁) (E₂ : Type*) [AddCommGroup E₂] [Module F E₂]
    [FiniteDimensional F E₂] : QMatroid F (E₁ × E₂) where
  rk V := M₁.rk (V.map (LinearMap.fst F E₁ E₂))
  rk_le_finrank V := (M₁.rk_le_finrank _).trans (Submodule.finrank_map_le _ _)
  rk_mono _ _ h := M₁.rk_mono (Submodule.map_mono h)
  rk_submodular V W := by
    rw [Submodule.map_sup]
    have hinf := M₁.rk_mono (Submodule.map_inf_le (f := LinearMap.fst F E₁ E₂) (p := V) (q := W))
    have hsub := M₁.rk_submodular (V.map (LinearMap.fst F E₁ E₂)) (W.map (LinearMap.fst F E₁ E₂))
    omega

/-- Lift of a $q$-matroid `M₂` on `E₂` to `E₁ × E₂` via the second coordinate projection. -/
def liftSnd (E₁ : Type*) [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    {E₂ : Type*} [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₂ : QMatroid F E₂) : QMatroid F (E₁ × E₂) where
  rk V := M₂.rk (V.map (LinearMap.snd F E₁ E₂))
  rk_le_finrank V := (M₂.rk_le_finrank _).trans (Submodule.finrank_map_le _ _)
  rk_mono _ _ h := M₂.rk_mono (Submodule.map_mono h)
  rk_submodular V W := by
    rw [Submodule.map_sup]
    have hinf := M₂.rk_mono (Submodule.map_inf_le (f := LinearMap.snd F E₁ E₂) (p := V) (q := W))
    have hsub := M₂.rk_submodular (V.map (LinearMap.snd F E₁ E₂)) (W.map (LinearMap.snd F E₁ E₂))
    omega

/-- Unfolded definition of `QMatroid.liftFst`. -/
theorem liftFst_def {E₁ : Type*} [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    (M₁ : QMatroid F E₁) (E₂ : Type*) [AddCommGroup E₂] [Module F E₂]
    [FiniteDimensional F E₂] (V : Submodule F (E₁ × E₂)) :
    (M₁.liftFst E₂).rk V = M₁.rk (V.map (LinearMap.fst F E₁ E₂)) := rfl

/-- Unfolded definition of `QMatroid.liftSnd`. -/
theorem liftSnd_def (E₁ : Type*) [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    {E₂ : Type*} [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₂ : QMatroid F E₂) (V : Submodule F (E₁ × E₂)) :
    (liftSnd E₁ M₂).rk V = M₂.rk (V.map (LinearMap.snd F E₁ E₂)) := rfl

@[simp] theorem liftFst_rank {E₁ : Type*} [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    (M₁ : QMatroid F E₁) (E₂ : Type*) [AddCommGroup E₂] [Module F E₂]
    [FiniteDimensional F E₂] : (M₁.liftFst E₂).rank = M₁.rank := by
  rw [rank_def, liftFst_def, Submodule.map_top, Submodule.range_fst, rk_top]

@[simp] theorem liftSnd_rank (E₁ : Type*) [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    {E₂ : Type*} [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₂ : QMatroid F E₂) : (liftSnd E₁ M₂).rank = M₂.rank := by
  rw [rank_def, liftSnd_def, Submodule.map_top, Submodule.range_snd, rk_top]

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

@[simp, grind =] theorem liftFst_rk_apply (M₁ : QMatroid F E₁) (V : Submodule F (E₁ × E₂)) :
    (M₁.liftFst E₂).rk V = M₁.rk (V.map (LinearMap.fst F E₁ E₂)) := rfl

@[simp, grind =] theorem liftSnd_rk_apply (M₂ : QMatroid F E₂) (V : Submodule F (E₁ × E₂)) :
    (liftSnd E₁ M₂).rk V = M₂.rk (V.map (LinearMap.snd F E₁ E₂)) := rfl

@[simp high] theorem liftFst_rk_prod (M₁ : QMatroid F E₁)
    (V₁ : Submodule F E₁) (V₂ : Submodule F E₂) :
    (M₁.liftFst E₂).rk (V₁.prod V₂) = M₁.rk V₁ := by simp

@[simp high] theorem liftSnd_rk_prod (M₂ : QMatroid F E₂)
    (V₁ : Submodule F E₁) (V₂ : Submodule F E₂) :
    (liftSnd E₁ M₂).rk (V₁.prod V₂) = M₂.rk V₂ := by simp

/-- Rank of `V₁.map inl` in `M₁.liftFst E₂` equals `M₁.rk V₁`. -/
theorem liftFst_rk_map_inl (M₁ : QMatroid F E₁) (V₁ : Submodule F E₁) :
    (M₁.liftFst E₂).rk (V₁.map (LinearMap.inl F E₁ E₂)) = M₁.rk V₁ := by
  rw [Submodule.map_inl, liftFst_rk_prod]

/-- Rank of `V₂.map inr` in `M₁.liftFst E₂` is `0`. -/
theorem liftFst_rk_map_inr (M₁ : QMatroid F E₁) (V₂ : Submodule F E₂) :
    (M₁.liftFst E₂).rk (V₂.map (LinearMap.inr F E₁ E₂)) = 0 := by
  rw [Submodule.map_inr, liftFst_rk_prod, M₁.rk_bot]

/-- Rank of `V₁.map inl` in `liftSnd E₁ M₂` is `0`. -/
theorem liftSnd_rk_map_inl (M₂ : QMatroid F E₂) (V₁ : Submodule F E₁) :
    (liftSnd E₁ M₂).rk (V₁.map (LinearMap.inl F E₁ E₂)) = 0 := by
  rw [Submodule.map_inl, liftSnd_rk_prod, M₂.rk_bot]

/-- Rank of `V₂.map inr` in `liftSnd E₁ M₂` equals `M₂.rk V₂`. -/
theorem liftSnd_rk_map_inr (M₂ : QMatroid F E₂) (V₂ : Submodule F E₂) :
    (liftSnd E₁ M₂).rk (V₂.map (LinearMap.inr F E₁ E₂)) = M₂.rk V₂ := by
  rw [Submodule.map_inr, liftSnd_rk_prod]

/-- The direct sum `M₁.directSum M₂` of two $q$-matroids on `E₁` and `E₂`, constructed as the
union of their coordinate lifts on `E₁ × E₂`. -/
noncomputable def directSum (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) : QMatroid F (E₁ × E₂) :=
  (M₁.liftFst E₂).union (liftSnd E₁ M₂)

/-- Unfolded definition of `QMatroid.directSum`. -/
theorem directSum_def (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    M₁.directSum M₂ = (M₁.liftFst E₂).union (liftSnd E₁ M₂) := rfl

end DirectSumDef

/-! ### 3. Direct Sum Rank Simplifications, Independence, and Circuits -/

section DirectSumProps

variable {F E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- Full-lattice `sInf` rank formula for `M₁.directSum M₂`. -/
theorem directSum_rk_eq_sInf_univ (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    (M₁.directSum M₂).rk V =
      sInf ((fun X : Submodule F (E₁ × E₂) ↦
        (M₁.liftFst E₂).rk X + (liftSnd E₁ M₂).rk X +
          (Module.finrank F V - Module.finrank F ↥(X ⊓ V))) '' Set.univ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, -, hXeq⟩ := exists_sInf_image_eq
      (fun Z : Submodule F (E₁ × E₂) ↦ (M₁.liftFst E₂).rk Z + (liftSnd E₁ M₂).rk Z +
        (Module.finrank F V - Module.finrank F ↥(Z ⊓ V))) (s := Set.univ) ⟨⊥, Set.mem_univ _⟩
    have hle := (M₁.liftFst E₂).union_rk_le (liftSnd E₁ M₂) (inf_le_right : X ⊓ V ≤ V)
    have h1 := (M₁.liftFst E₂).rk_mono (inf_le_left : X ⊓ V ≤ X)
    have h2 := (liftSnd E₁ M₂).rk_mono (inf_le_left : X ⊓ V ≤ X)
    rw [directSum_def, hXeq]; omega
  · rw [directSum_def]
    obtain ⟨X, hXV, hXeq⟩ := (M₁.liftFst E₂).exists_le_union_rk_eq (liftSnd E₁ M₂) V
    have hle := sInf_image_le (fun Z : Submodule F (E₁ × E₂) ↦
      (M₁.liftFst E₂).rk Z + (liftSnd E₁ M₂).rk Z +
        (Module.finrank F V - Module.finrank F ↥(Z ⊓ V))) (Set.mem_univ X)
    rwa [inf_eq_left.mpr hXV, ← hXeq] at hle

/-- Split-subspace `sInf` rank formula for `M₁.directSum M₂`. -/
theorem directSum_rk_eq_sInf_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    (M₁.directSum M₂).rk V =
      sInf ((fun p : Submodule F E₁ × Submodule F E₂ ↦
        M₁.rk p.1 + M₂.rk p.2 +
          (Module.finrank F V - Module.finrank F ↥(p.1.prod p.2 ⊓ V))) '' Set.univ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, -, hpeq⟩ := exists_sInf_image_eq
      (fun q : Submodule F E₁ × Submodule F E₂ ↦ M₁.rk q.1 + M₂.rk q.2 +
        (Module.finrank F V - Module.finrank F ↥(q.1.prod q.2 ⊓ V)))
      (s := Set.univ) ⟨(⊥, ⊥), Set.mem_univ _⟩
    rw [directSum_rk_eq_sInf_univ, hpeq]
    have hle := sInf_image_le (fun X : Submodule F (E₁ × E₂) ↦
      (M₁.liftFst E₂).rk X + (liftSnd E₁ M₂).rk X +
        (Module.finrank F V - Module.finrank F ↥(X ⊓ V))) (Set.mem_univ (p.1.prod p.2))
    rwa [liftFst_rk_prod, liftSnd_rk_prod] at hle
  · rw [directSum_rk_eq_sInf_univ]
    obtain ⟨X, -, hXeq⟩ := exists_sInf_image_eq
      (fun Z : Submodule F (E₁ × E₂) ↦ (M₁.liftFst E₂).rk Z + (liftSnd E₁ M₂).rk Z +
        (Module.finrank F V - Module.finrank F ↥(Z ⊓ V))) (s := Set.univ) ⟨⊥, Set.mem_univ _⟩
    let p : Submodule F E₁ × Submodule F E₂ :=
      (X.map (LinearMap.fst F E₁ E₂), X.map (LinearMap.snd F E₁ E₂))
    have hXp : X ≤ p.1.prod p.2 := (Submodule.le_prod_iff F E₁ E₂).mpr ⟨le_rfl, le_rfl⟩
    have hdim := Submodule.finrank_mono (inf_le_inf_right V hXp)
    have hle := sInf_image_le (fun q : Submodule F E₁ × Submodule F E₂ ↦
      M₁.rk q.1 + M₂.rk q.2 +
        (Module.finrank F V - Module.finrank F ↥(q.1.prod q.2 ⊓ V))) (Set.mem_univ p)
    rw [← liftFst_rk_apply, ← liftSnd_rk_apply] at hle; rw [hXeq]; omega

/-- Attainment of the minimum in the split-subspace rank formula for `M₁.directSum M₂`. -/
theorem exists_prod_directSum_rk_eq (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    ∃ p : Submodule F E₁ × Submodule F E₂,
      (M₁.directSum M₂).rk V =
        M₁.rk p.1 + M₂.rk p.2 + (Module.finrank F V - Module.finrank F ↥(p.1.prod p.2 ⊓ V)) := by
  rw [directSum_rk_eq_sInf_prod]
  obtain ⟨p, -, hpeq⟩ := exists_sInf_image_eq
    (fun q : Submodule F E₁ × Submodule F E₂ ↦ M₁.rk q.1 + M₂.rk q.2 +
      (Module.finrank F V - Module.finrank F ↥(q.1.prod q.2 ⊓ V)))
    (s := Set.univ) ⟨(⊥, ⊥), Set.mem_univ _⟩
  exact ⟨p, hpeq⟩

/-- Integer-valued split-subspace rank formula for `M₁.directSum M₂`. -/
theorem directSum_rk_coe_int_eq_sInf_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    ((M₁.directSum M₂).rk V : ℤ) = Module.finrank F V +
      sInf ((fun p : Submodule F E₁ × Submodule F E₂ ↦
        (M₁.rk p.1 : ℤ) + M₂.rk p.2 - Module.finrank F ↥(p.1.prod p.2 ⊓ V)) '' Set.univ) := by
  rw [directSum_rk_eq_sInf_prod]
  simpa only [Nat.cast_add] using coe_nat_sInf_eq_add_sInf_int (s := Set.univ)
    (Module.finrank F V) (fun p : Submodule F E₁ × Submodule F E₂ ↦ M₁.rk p.1 + M₂.rk p.2)
    (fun p ↦ Module.finrank F ↥(p.1.prod p.2 ⊓ V)) (fun _ _ ↦ Submodule.finrank_mono inf_le_right)
    ⟨(⊥, ⊥), Set.mem_univ _⟩

/-- Projected split-subspace `sInf` rank formula for `M₁.directSum M₂`. -/
theorem directSum_rk_eq_sInf_prod_le_map (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    (M₁.directSum M₂).rk V =
      sInf ((fun p : Submodule F E₁ × Submodule F E₂ ↦
        M₁.rk p.1 + M₂.rk p.2 +
          (Module.finrank F V - Module.finrank F ↥(p.1.prod p.2 ⊓ V))) ''
        {p | p.1 ≤ V.map (LinearMap.fst F E₁ E₂) ∧ p.2 ≤ V.map (LinearMap.snd F E₁ E₂)}) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, -, hpeq⟩ := exists_sInf_image_eq
      (fun q : Submodule F E₁ × Submodule F E₂ ↦ M₁.rk q.1 + M₂.rk q.2 +
        (Module.finrank F V - Module.finrank F ↥(q.1.prod q.2 ⊓ V)))
      (s := {p | p.1 ≤ V.map (LinearMap.fst F E₁ E₂) ∧ p.2 ≤ V.map (LinearMap.snd F E₁ E₂)})
      ⟨(⊥, ⊥), ⟨bot_le, bot_le⟩⟩
    rw [directSum_rk_eq_sInf_prod, hpeq]; exact sInf_image_le _ (Set.mem_univ p)
  · obtain ⟨p, hpeq⟩ := M₁.exists_prod_directSum_rk_eq M₂ V
    let q : Submodule F E₁ × Submodule F E₂ :=
      (p.1 ⊓ V.map (LinearMap.fst F E₁ E₂), p.2 ⊓ V.map (LinearMap.snd F E₁ E₂))
    have hinf_eq : q.1.prod q.2 ⊓ V = p.1.prod p.2 ⊓ V := by
      refine le_antisymm (inf_le_inf_right V (Submodule.prod_mono inf_le_left inf_le_left)) ?_
      rintro ⟨x₁, x₂⟩ ⟨⟨hx₁, hx₂⟩, hxV⟩
      exact ⟨⟨⟨hx₁, ⟨(x₁, x₂), hxV, rfl⟩⟩, ⟨hx₂, ⟨(x₁, x₂), hxV, rfl⟩⟩⟩, hxV⟩
    have hle := sInf_image_le (fun r : Submodule F E₁ × Submodule F E₂ ↦
      M₁.rk r.1 + M₂.rk r.2 + (Module.finrank F V - Module.finrank F ↥(r.1.prod r.2 ⊓ V)))
      (s := {r | r.1 ≤ V.map (LinearMap.fst F E₁ E₂) ∧ r.2 ≤ V.map (LinearMap.snd F E₁ E₂)})
      (⟨inf_le_right, inf_le_right⟩ : q.1 ≤ _ ∧ q.2 ≤ _)
    have h1 : M₁.rk q.1 ≤ M₁.rk p.1 := M₁.rk_mono inf_le_left
    have h2 : M₂.rk q.2 ≤ M₂.rk p.2 := M₂.rk_mono inf_le_left
    rw [hinf_eq] at hle; omega

/-- Attainment of the minimum in the projected split-subspace rank formula for `M₁.directSum M₂`. -/
theorem exists_prod_le_map_directSum_rk_eq (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    ∃ p : Submodule F E₁ × Submodule F E₂,
      p.1 ≤ V.map (LinearMap.fst F E₁ E₂) ∧ p.2 ≤ V.map (LinearMap.snd F E₁ E₂) ∧
        (M₁.directSum M₂).rk V =
          M₁.rk p.1 + M₂.rk p.2 + (Module.finrank F V - Module.finrank F ↥(p.1.prod p.2 ⊓ V)) := by
  rw [directSum_rk_eq_sInf_prod_le_map]
  obtain ⟨p, hp, hpeq⟩ := exists_sInf_image_eq
    (fun q : Submodule F E₁ × Submodule F E₂ ↦ M₁.rk q.1 + M₂.rk q.2 +
      (Module.finrank F V - Module.finrank F ↥(q.1.prod q.2 ⊓ V)))
    (s := {p | p.1 ≤ V.map (LinearMap.fst F E₁ E₂) ∧ p.2 ≤ V.map (LinearMap.snd F E₁ E₂)})
    ⟨(⊥, ⊥), ⟨bot_le, bot_le⟩⟩
  exact ⟨p, hp.1, hp.2, hpeq⟩

/-- The excess set `\mathcal{X}` of subspaces `X ≤ E₁ × E₂` satisfying
`rk₁(π₁(X)) + rk₂(π₂(X)) < dim X`. -/
def directSumExcessSet (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    Set (Submodule F (E₁ × E₂)) :=
  {X | (M₁.liftFst E₂).rk X + (liftSnd E₁ M₂).rk X < Module.finrank F X}

@[simp, grind =] theorem mem_directSumExcessSet_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (X : Submodule F (E₁ × E₂)) :
    X ∈ directSumExcessSet M₁ M₂ ↔
      (M₁.liftFst E₂).rk X + (liftSnd E₁ M₂).rk X < Module.finrank F X := Iff.rfl

/-- Excess-set `sInf` rank formula for `M₁.directSum M₂`. -/
theorem directSum_rk_eq_sInf_excessSet (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    (M₁.directSum M₂).rk V =
      sInf ((fun X : Submodule F (E₁ × E₂) ↦
        (M₁.liftFst E₂).rk X + (liftSnd E₁ M₂).rk X +
          (Module.finrank F V - Module.finrank F X)) ''
        ({⊥} ∪ {X | X ∈ directSumExcessSet M₁ M₂ ∧ X ≤ V})) := by
  let S : Set (Submodule F (E₁ × E₂)) := {⊥} ∪ {X | X ∈ directSumExcessSet M₁ M₂ ∧ X ≤ V}
  refine le_antisymm ?_ ?_
  · obtain ⟨X, hX, hXeq⟩ := exists_sInf_image_eq (fun Z : Submodule F (E₁ × E₂) ↦
      (M₁.liftFst E₂).rk Z + (liftSnd E₁ M₂).rk Z + (Module.finrank F V - Module.finrank F Z))
      (s := S) ⟨⊥, Or.inl rfl⟩
    have hXV : X ≤ V := by rcases hX with rfl | ⟨_, hXV⟩; exacts [bot_le, hXV]
    rw [directSum_def, hXeq]; exact (M₁.liftFst E₂).union_rk_le (liftSnd E₁ M₂) hXV
  · rw [directSum_def]
    obtain ⟨X, hXV, hXeq⟩ := (M₁.liftFst E₂).exists_le_union_rk_eq (liftSnd E₁ M₂) V
    change sInf ((fun Z : Submodule F (E₁ × E₂) ↦
      (M₁.liftFst E₂).rk Z + (liftSnd E₁ M₂).rk Z +
        (Module.finrank F V - Module.finrank F Z)) '' S) ≤ _
    by_cases hlt : (M₁.liftFst E₂).rk X + (liftSnd E₁ M₂).rk X < Module.finrank F X
    · have hle := sInf_image_le (fun Z : Submodule F (E₁ × E₂) ↦
        (M₁.liftFst E₂).rk Z + (liftSnd E₁ M₂).rk Z + (Module.finrank F V - Module.finrank F Z))
        (s := S) (Or.inr ⟨hlt, hXV⟩)
      omega
    · have hleBot := sInf_image_le (fun Z : Submodule F (E₁ × E₂) ↦
        (M₁.liftFst E₂).rk Z + (liftSnd E₁ M₂).rk Z + (Module.finrank F V - Module.finrank F Z))
        (s := S) (Or.inl rfl : (⊥ : Submodule F (E₁ × E₂)) ∈ S)
      simp only [(M₁.liftFst E₂).rk_bot, (liftSnd E₁ M₂).rk_bot, finrank_bot, zero_add,
        Nat.sub_zero] at hleBot
      have hdim := Submodule.finrank_mono hXV; omega

/-- A subspace `V ≤ E₁ × E₂` is independent in `M₁.directSum M₂` iff no subspace of `V` lies in
`directSumExcessSet M₁ M₂`. -/
theorem directSum_isIndep_iff_disjoint_excessSet (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    (M₁.directSum M₂).IsIndep V ↔ ∀ X ≤ V, X ∉ directSumExcessSet M₁ M₂ := by
  rw [isIndep_def]
  refine ⟨fun hV X hXV hX ↦ ?_, fun hdisj ↦ ?_⟩
  · rw [directSum_def] at hV; have hle := (M₁.liftFst E₂).union_rk_le (liftSnd E₁ M₂) hXV
    rw [mem_directSumExcessSet_iff] at hX; have hdim := Submodule.finrank_mono hXV; omega
  · refine le_antisymm ((M₁.directSum M₂).rk_le_finrank V) ?_; rw [directSum_def]
    obtain ⟨X, hXV, hXeq⟩ := (M₁.liftFst E₂).exists_le_union_rk_eq (liftSnd E₁ M₂) V
    have hnot := hdisj X hXV; rw [mem_directSumExcessSet_iff, not_lt] at hnot
    have hdim := Submodule.finrank_mono hXV; omega

/-- Circuits of `M₁.directSum M₂` are precisely the inclusion-minimal elements of
`directSumExcessSet M₁ M₂`. -/
theorem directSum_isCircuit_iff_minimal_excessSet (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (C : Submodule F (E₁ × E₂)) :
    (M₁.directSum M₂).IsCircuit C ↔ Minimal (· ∈ directSumExcessSet M₁ M₂) C := by
  rw [isCircuit_def, isDep_def]
  refine ⟨fun ⟨hCdep, hmin⟩ ↦ ⟨?_, fun X hXC hXle ↦ ?_⟩,
    fun ⟨hCexc, hmin⟩ ↦ ⟨?_, fun D hDC ↦ ?_⟩⟩
  · by_contra hnot; apply hCdep; rw [directSum_isIndep_iff_disjoint_excessSet]
    intro X hXC hXC_exc
    have hXlt : X < C := lt_of_le_of_ne hXC fun heq ↦ hnot (heq ▸ hXC_exc)
    exact (directSum_isIndep_iff_disjoint_excessSet M₁ M₂ X).mp (hmin X hXlt) X le_rfl hXC_exc
  · by_contra hnot
    exact (directSum_isIndep_iff_disjoint_excessSet M₁ M₂ X).mp
      (hmin X (lt_of_le_not_ge hXle hnot)) X le_rfl hXC
  · exact fun hCind ↦ (directSum_isIndep_iff_disjoint_excessSet M₁ M₂ C).mp hCind C le_rfl hCexc
  · rw [directSum_isIndep_iff_disjoint_excessSet]
    exact fun X hXD hXexc ↦ hDC.not_ge (hXD.trans' (hmin hXexc (hXD.trans hDC.le)))

end DirectSumProps

/-! ### 4. Split-Subspace Rank, Minors, Symmetry, and Universal Property -/

section MinorsLift

variable {F : Type*} [DivisionRing F]

private lemma map_subtype_fst_eq_map_inl {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
    (V : Submodule F (Submodule.fst F E₁ E₂)) :
    V.map (Submodule.fst F E₁ E₂).subtype =
      (V.map (Submodule.fstEquiv F E₁ E₂).toLinearMap).map (LinearMap.inl F E₁ E₂) := by
  rw [← Submodule.map_comp]; ext ⟨x, y⟩
  simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.fstEquiv_apply, LinearMap.inl_apply, Submodule.coe_subtype]
  constructor <;>
    · rintro ⟨⟨⟨a, b⟩, hab⟩, hmem, heq⟩
      have hb : b = 0 := Submodule.mem_fst_iff.mp hab; subst hb; exact ⟨⟨⟨a, 0⟩, hab⟩, hmem, heq⟩

private lemma map_subtype_snd_eq_map_inr {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
    (V : Submodule F (Submodule.snd F E₁ E₂)) :
    V.map (Submodule.snd F E₁ E₂).subtype =
      (V.map (Submodule.sndEquiv F E₁ E₂).toLinearMap).map (LinearMap.inr F E₁ E₂) := by
  rw [← Submodule.map_comp]; ext ⟨x, y⟩
  simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.sndEquiv_apply, LinearMap.inr_apply, Submodule.coe_subtype]
  constructor <;>
    · rintro ⟨⟨⟨a, b⟩, hab⟩, hmem, heq⟩
      have ha : a = 0 := Submodule.mem_snd_iff.mp hab; subst ha; exact ⟨⟨⟨0, b⟩, hab⟩, hmem, heq⟩

/-- Linear equivalence `(M₁.liftFst E₂).restrict (Submodule.fst F E₁ E₂) ≃ M₁`. -/
def liftFstRestrictFstEquiv {E₁ : Type*} [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    (M₁ : QMatroid F E₁) (E₂ : Type*) [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂] :
    ((M₁.liftFst E₂).restrict (Submodule.fst F E₁ E₂)).Equiv M₁ where
  toLinearEquiv := Submodule.fstEquiv F E₁ E₂
  map_rk' V := by rw [restrict_rk_apply, map_subtype_fst_eq_map_inl, liftFst_rk_map_inl]

/-- `(M₁.liftFst E₂).restrict (Submodule.fst F E₁ E₂)` is linearly equivalent to `M₁`. -/
theorem liftFst_restrict_fst_isEquiv {E₁ : Type*} [AddCommGroup E₁] [Module F E₁]
    [FiniteDimensional F E₁] (M₁ : QMatroid F E₁) (E₂ : Type*) [AddCommGroup E₂] [Module F E₂]
    [FiniteDimensional F E₂] :
    ((M₁.liftFst E₂).restrict (Submodule.fst F E₁ E₂)).IsEquiv M₁ :=
  ⟨M₁.liftFstRestrictFstEquiv E₂⟩

/-- Restricting `M₁.liftFst E₂` to `Submodule.snd F E₁ E₂` yields the trivial $q$-matroid. -/
@[simp] theorem liftFst_restrict_snd {E₁ : Type*} [AddCommGroup E₁] [Module F E₁]
    [FiniteDimensional F E₁] (M₁ : QMatroid F E₁) (E₂ : Type*) [AddCommGroup E₂] [Module F E₂]
    [FiniteDimensional F E₂] :
    (M₁.liftFst E₂).restrict (Submodule.snd F E₁ E₂) = trivial F (Submodule.snd F E₁ E₂) :=
  ext_rk fun V ↦ by
    rw [restrict_rk_apply, map_subtype_snd_eq_map_inr, liftFst_rk_map_inr, trivial_rk_apply]

/-- Linear equivalence `(liftSnd E₁ M₂).restrict (Submodule.snd F E₁ E₂) ≃ M₂`. -/
def liftSndRestrictSndEquiv (E₁ : Type*) [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    {E₂ : Type*} [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂] (M₂ : QMatroid F E₂) :
    ((liftSnd E₁ M₂).restrict (Submodule.snd F E₁ E₂)).Equiv M₂ where
  toLinearEquiv := Submodule.sndEquiv F E₁ E₂
  map_rk' V := by rw [restrict_rk_apply, map_subtype_snd_eq_map_inr, liftSnd_rk_map_inr]

/-- `(liftSnd E₁ M₂).restrict (Submodule.snd F E₁ E₂)` is linearly equivalent to `M₂`. -/
theorem liftSnd_restrict_snd_isEquiv (E₁ : Type*) [AddCommGroup E₁] [Module F E₁]
    [FiniteDimensional F E₁] {E₂ : Type*} [AddCommGroup E₂] [Module F E₂]
    [FiniteDimensional F E₂] (M₂ : QMatroid F E₂) :
    ((liftSnd E₁ M₂).restrict (Submodule.snd F E₁ E₂)).IsEquiv M₂ :=
  ⟨liftSndRestrictSndEquiv E₁ M₂⟩

/-- Restricting `liftSnd E₁ M₂` to `Submodule.fst F E₁ E₂` yields the trivial $q$-matroid. -/
@[simp] theorem liftSnd_restrict_fst (E₁ : Type*) [AddCommGroup E₁] [Module F E₁]
    [FiniteDimensional F E₁] {E₂ : Type*} [AddCommGroup E₂] [Module F E₂]
    [FiniteDimensional F E₂] (M₂ : QMatroid F E₂) :
    (liftSnd E₁ M₂).restrict (Submodule.fst F E₁ E₂) = trivial F (Submodule.fst F E₁ E₂) :=
  ext_rk fun V ↦ by
    rw [restrict_rk_apply, map_subtype_fst_eq_map_inl, liftSnd_rk_map_inl, trivial_rk_apply]

end MinorsLift

section MinorsAndUniversal

variable {F E₁ E₂ E₁' E₂' : Type*} [DivisionRing F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
  [AddCommGroup E₁'] [Module F E₁'] [FiniteDimensional F E₁']
  [AddCommGroup E₂'] [Module F E₂'] [FiniteDimensional F E₂']

private lemma finrank_submodule_prod (V₁ : Submodule F E₁) (V₂ : Submodule F E₂) :
    Module.finrank F ↥(V₁.prod V₂) = Module.finrank F V₁ + Module.finrank F V₂ := by
  let e : ↥(V₁.prod V₂) ≃ₗ[F] V₁ × V₂ :=
    { toFun := fun x ↦ (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun p ↦ ⟨(p.1.val, p.2.val), ⟨p.1.property, p.2.property⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  exact e.finrank_eq.trans (Module.finrank_prod (R := F))

/-- Split-subspace rank additivity: `(M₁.directSum M₂).rk (V₁.prod V₂) = M₁.rk V₁ + M₂.rk V₂`. -/
@[simp] theorem directSum_rk_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V₁ : Submodule F E₁) (V₂ : Submodule F E₂) :
    (M₁.directSum M₂).rk (V₁.prod V₂) = M₁.rk V₁ + M₂.rk V₂ := by
  refine le_antisymm ?_ ?_
  · rw [directSum_rk_eq_sInf_prod]
    have hle := sInf_image_le (fun p : Submodule F E₁ × Submodule F E₂ ↦
      M₁.rk p.1 + M₂.rk p.2 +
        (Module.finrank F ↥(V₁.prod V₂) - Module.finrank F ↥(p.1.prod p.2 ⊓ V₁.prod V₂)))
      (Set.mem_univ (V₁, V₂))
    rw [inf_idem, Nat.sub_self, add_zero] at hle; exact hle
  · obtain ⟨⟨X₁, X₂⟩, hX₁, hX₂, hEq⟩ := M₁.exists_prod_le_map_directSum_rk_eq M₂ (V₁.prod V₂)
    dsimp only at hX₁ hX₂ hEq
    rw [Submodule.prod_map_fst] at hX₁; rw [Submodule.prod_map_snd] at hX₂
    have hinf : X₁.prod X₂ ⊓ V₁.prod V₂ = X₁.prod X₂ :=
      inf_eq_left.mpr (Submodule.prod_mono hX₁ hX₂)
    have hnull1 := M₁.rk_sub_le_rk_sup_add_finrank hX₁
    have hnull2 := M₂.rk_sub_le_rk_sup_add_finrank hX₂
    have hdim1 := Submodule.finrank_mono hX₁; have hdim2 := Submodule.finrank_mono hX₂
    rw [hinf, finrank_submodule_prod, finrank_submodule_prod] at hEq; omega

/-- Ambient rank of a direct sum is the sum of the ambient ranks. -/
@[simp] theorem directSum_rank (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    (M₁.directSum M₂).rank = M₁.rank + M₂.rank := by
  rw [rank_def, ← Submodule.prod_top, directSum_rk_prod, rank_def, rank_def]

/-- Rank of `V₁.map inl` in `M₁.directSum M₂` equals `M₁.rk V₁`. -/
theorem directSum_rk_map_inl (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) (V₁ : Submodule F E₁) :
    (M₁.directSum M₂).rk (V₁.map (LinearMap.inl F E₁ E₂)) = M₁.rk V₁ := by
  rw [Submodule.map_inl, directSum_rk_prod, M₂.rk_bot, add_zero]

/-- Rank of `V₂.map inr` in `M₁.directSum M₂` equals `M₂.rk V₂`. -/
theorem directSum_rk_map_inr (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) (V₂ : Submodule F E₂) :
    (M₁.directSum M₂).rk (V₂.map (LinearMap.inr F E₁ E₂)) = M₂.rk V₂ := by
  rw [Submodule.map_inr, directSum_rk_prod, M₁.rk_bot, zero_add]

/-- Linear equivalence `(M₁.directSum M₂).restrict (Submodule.fst F E₁ E₂) ≃ M₁`. -/
def directSumRestrictFstEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    ((M₁.directSum M₂).restrict (Submodule.fst F E₁ E₂)).Equiv M₁ where
  toLinearEquiv := Submodule.fstEquiv F E₁ E₂
  map_rk' V := by rw [restrict_rk_apply, map_subtype_fst_eq_map_inl, directSum_rk_map_inl]

/-- `(M₁.directSum M₂).restrict (Submodule.fst F E₁ E₂)` is linearly equivalent to `M₁`. -/
theorem directSum_restrict_fst_isEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    ((M₁.directSum M₂).restrict (Submodule.fst F E₁ E₂)).IsEquiv M₁ :=
  ⟨M₁.directSumRestrictFstEquiv M₂⟩

/-- Linear equivalence `(M₁.directSum M₂).restrict (Submodule.snd F E₁ E₂) ≃ M₂`. -/
def directSumRestrictSndEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    ((M₁.directSum M₂).restrict (Submodule.snd F E₁ E₂)).Equiv M₂ where
  toLinearEquiv := Submodule.sndEquiv F E₁ E₂
  map_rk' V := by rw [restrict_rk_apply, map_subtype_snd_eq_map_inr, directSum_rk_map_inr]

/-- `(M₁.directSum M₂).restrict (Submodule.snd F E₁ E₂)` is linearly equivalent to `M₂`. -/
theorem directSum_restrict_snd_isEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    ((M₁.directSum M₂).restrict (Submodule.snd F E₁ E₂)).IsEquiv M₂ :=
  ⟨M₁.directSumRestrictSndEquiv M₂⟩

/-- Linear equivalence `(M₁.directSum M₂).contract (Submodule.fst F E₁ E₂) ≃ M₂`. -/
def directSumContractFstEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    ((M₁.directSum M₂).contract (Submodule.fst F E₁ E₂)).Equiv M₂ :=
  let e : ((E₁ × E₂) ⧸ Submodule.fst F E₁ E₂) ≃ₗ[F] E₂ :=
    { toFun := (Submodule.fst F E₁ E₂).liftQ (LinearMap.snd F E₁ E₂) fun _ hx ↦
        LinearMap.mem_ker.mpr (Submodule.mem_fst_iff.mp hx)
      invFun := (Submodule.fst F E₁ E₂).mkQ.comp (LinearMap.inr F E₁ E₂)
      map_add' := fun x y ↦ map_add _ x y, map_smul' := fun c x ↦ map_smul _ c x
      left_inv := fun x ↦ Submodule.Quotient.induction_on _ x fun ⟨x₁, x₂⟩ ↦ by
        change (Submodule.fst F E₁ E₂).mkQ (0, x₂) = (Submodule.fst F E₁ E₂).mkQ (x₁, x₂)
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_fst_iff]
        simp
      right_inv := fun _ ↦ rfl }
  { toLinearEquiv := e
    map_rk' := fun U ↦ by
      have hcomap : U.comap (Submodule.fst F E₁ E₂).mkQ =
          (⊤ : Submodule F E₁).prod (U.map e.toLinearMap) := by
        ext ⟨x₁, x₂⟩
        simp only [Submodule.mem_comap, Submodule.mem_prod, Submodule.mem_top, true_and,
          Submodule.mem_map, LinearEquiv.coe_toLinearMap]
        refine ⟨fun hx ↦ ⟨_, hx, rfl⟩, fun ⟨q, hqU, hqeq⟩ ↦ ?_⟩
        have hq : q = (Submodule.fst F E₁ E₂).mkQ (x₁, x₂) := e.injective hqeq
        rwa [← hq]
      have hfst : (M₁.directSum M₂).rk (Submodule.fst F E₁ E₂) = M₁.rk ⊤ := by
        have h : Submodule.fst F E₁ E₂ = (⊤ : Submodule F E₁).prod ⊥ := by
          ext ⟨_, _⟩; simp [Submodule.mem_fst_iff]
        rw [h, directSum_rk_prod, M₂.rk_bot, add_zero]
      rw [contract_rk_apply, hcomap, directSum_rk_prod, hfst]; omega }

/-- `(M₁.directSum M₂).contract (Submodule.fst F E₁ E₂)` is linearly equivalent to `M₂`. -/
theorem directSum_contract_fst_isEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    ((M₁.directSum M₂).contract (Submodule.fst F E₁ E₂)).IsEquiv M₂ :=
  ⟨M₁.directSumContractFstEquiv M₂⟩

/-- Linear equivalence `(M₁.directSum M₂).contract (Submodule.snd F E₁ E₂) ≃ M₁`. -/
def directSumContractSndEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    ((M₁.directSum M₂).contract (Submodule.snd F E₁ E₂)).Equiv M₁ :=
  let e : ((E₁ × E₂) ⧸ Submodule.snd F E₁ E₂) ≃ₗ[F] E₁ :=
    { toFun := (Submodule.snd F E₁ E₂).liftQ (LinearMap.fst F E₁ E₂) fun _ hx ↦
        LinearMap.mem_ker.mpr (Submodule.mem_snd_iff.mp hx)
      invFun := (Submodule.snd F E₁ E₂).mkQ.comp (LinearMap.inl F E₁ E₂)
      map_add' := fun x y ↦ map_add _ x y, map_smul' := fun c x ↦ map_smul _ c x
      left_inv := fun x ↦ Submodule.Quotient.induction_on _ x fun ⟨x₁, x₂⟩ ↦ by
        change (Submodule.snd F E₁ E₂).mkQ (x₁, 0) = (Submodule.snd F E₁ E₂).mkQ (x₁, x₂)
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_snd_iff]
        simp
      right_inv := fun _ ↦ rfl }
  { toLinearEquiv := e
    map_rk' := fun U ↦ by
      have hcomap : U.comap (Submodule.snd F E₁ E₂).mkQ = (U.map e.toLinearMap).prod ⊤ := by
        ext ⟨x₁, x₂⟩
        simp only [Submodule.mem_comap, Submodule.mem_prod, Submodule.mem_top, and_true,
          Submodule.mem_map, LinearEquiv.coe_toLinearMap]
        refine ⟨fun hx ↦ ⟨_, hx, rfl⟩, fun ⟨q, hqU, hqeq⟩ ↦ ?_⟩
        have hq : q = (Submodule.snd F E₁ E₂).mkQ (x₁, x₂) := e.injective hqeq
        rwa [← hq]
      have hsnd : (M₁.directSum M₂).rk (Submodule.snd F E₁ E₂) = M₂.rk ⊤ := by
        have h : Submodule.snd F E₁ E₂ = (⊥ : Submodule F E₁).prod ⊤ := by
          ext ⟨_, _⟩; simp [Submodule.mem_snd_iff]
        rw [h, directSum_rk_prod, M₁.rk_bot, zero_add]
      rw [contract_rk_apply, hcomap, directSum_rk_prod, hsnd]; omega }

/-- `(M₁.directSum M₂).contract (Submodule.snd F E₁ E₂)` is linearly equivalent to `M₁`. -/
theorem directSum_contract_snd_isEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    ((M₁.directSum M₂).contract (Submodule.snd F E₁ E₂)).IsEquiv M₁ :=
  ⟨M₁.directSumContractSndEquiv M₂⟩

private lemma directSum_rk_map_equiv_le {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module F A₁] [FiniteDimensional F A₁]
    [AddCommGroup B₁] [Module F B₁] [FiniteDimensional F B₁]
    [AddCommGroup A₂] [Module F A₂] [FiniteDimensional F A₂]
    [AddCommGroup B₂] [Module F B₂] [FiniteDimensional F B₂]
    {N₁ : QMatroid F A₁} {N₂ : QMatroid F B₁} {N₁' : QMatroid F A₂} {N₂' : QMatroid F B₂}
    (e : (A₁ × B₁) ≃ₗ[F] (A₂ × B₂))
    (hsum : ∀ X : Submodule F (A₁ × B₁),
      (N₁'.liftFst B₂).rk (X.map e.toLinearMap) + (liftSnd A₂ N₂').rk (X.map e.toLinearMap) =
        (N₁.liftFst B₁).rk X + (liftSnd A₁ N₂).rk X)
    (V : Submodule F (A₁ × B₁)) :
    (N₁'.directSum N₂').rk (V.map e.toLinearMap) ≤ (N₁.directSum N₂).rk V := by
  rw [directSum_def, directSum_def]
  obtain ⟨X, hXV, hXeq⟩ := (N₁.liftFst B₁).exists_le_union_rk_eq (liftSnd A₁ N₂) V
  have hle := (N₁'.liftFst B₂).union_rk_le (liftSnd A₂ N₂')
    (Submodule.map_mono (f := e.toLinearMap) hXV)
  have hdimV := (Submodule.equivMapOfInjective e.toLinearMap e.injective V).finrank_eq.symm
  have hdimX := (Submodule.equivMapOfInjective e.toLinearMap e.injective X).finrank_eq.symm
  rw [hXeq, ← hsum X, ← hdimV, ← hdimX]; exact hle

private lemma directSum_rk_map_equiv_eq {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module F A₁] [FiniteDimensional F A₁]
    [AddCommGroup B₁] [Module F B₁] [FiniteDimensional F B₁]
    [AddCommGroup A₂] [Module F A₂] [FiniteDimensional F A₂]
    [AddCommGroup B₂] [Module F B₂] [FiniteDimensional F B₂]
    {N₁ : QMatroid F A₁} {N₂ : QMatroid F B₁} {N₁' : QMatroid F A₂} {N₂' : QMatroid F B₂}
    (e : (A₁ × B₁) ≃ₗ[F] (A₂ × B₂))
    (h1 : ∀ X : Submodule F (A₁ × B₁),
      (N₁'.liftFst B₂).rk (X.map e.toLinearMap) + (liftSnd A₂ N₂').rk (X.map e.toLinearMap) =
        (N₁.liftFst B₁).rk X + (liftSnd A₁ N₂).rk X)
    (h2 : ∀ Y : Submodule F (A₂ × B₂),
      (N₁.liftFst B₁).rk (Y.map e.symm.toLinearMap) +
        (liftSnd A₁ N₂).rk (Y.map e.symm.toLinearMap) =
        (N₁'.liftFst B₂).rk Y + (liftSnd A₂ N₂').rk Y)
    (V : Submodule F (A₁ × B₁)) :
    (N₁'.directSum N₂').rk (V.map e.toLinearMap) = (N₁.directSum N₂).rk V := by
  refine le_antisymm (directSum_rk_map_equiv_le e h1 V) ?_
  have hle := directSum_rk_map_equiv_le e.symm h2 (V.map e.toLinearMap)
  have hV : (V.map e.toLinearMap).map e.symm.toLinearMap = V := by
    rw [← Submodule.map_comp]; ext x; simp
  rwa [hV] at hle

/-- Commutativity equivalence `(M₁.directSum M₂).Equiv (M₂.directSum M₁)`. -/
def directSumCommEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    (M₁.directSum M₂).Equiv (M₂.directSum M₁) where
  toLinearEquiv := LinearEquiv.prodComm F E₁ E₂
  map_rk' V := by
    exact directSum_rk_map_equiv_eq (LinearEquiv.prodComm F E₁ E₂)
      (fun X ↦ by
        rw [liftFst_rk_apply, liftSnd_rk_apply, liftFst_rk_apply, liftSnd_rk_apply,
          ← Submodule.map_comp, ← Submodule.map_comp, LinearEquiv.fst_comp_prodComm,
          LinearEquiv.snd_comp_prodComm, add_comm])
      (fun Y ↦ by
        rw [liftFst_rk_apply, liftSnd_rk_apply, liftFst_rk_apply, liftSnd_rk_apply,
          LinearEquiv.symm_prodComm, ← Submodule.map_comp, ← Submodule.map_comp,
          LinearEquiv.fst_comp_prodComm, LinearEquiv.snd_comp_prodComm, add_comm]) V

/-- Symmetry of the direct sum: `M₁.directSum M₂` is linearly equivalent to `M₂.directSum M₁`. -/
theorem directSum_comm_isEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    (M₁.directSum M₂).IsEquiv (M₂.directSum M₁) :=
  ⟨M₁.directSumCommEquiv M₂⟩

private lemma map_prodCongr_fst {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module F A₁] [AddCommGroup B₁] [Module F B₁]
    [AddCommGroup A₂] [Module F A₂] [AddCommGroup B₂] [Module F B₂]
    (e₁ : A₁ ≃ₗ[F] A₂) (e₂ : B₁ ≃ₗ[F] B₂) (X : Submodule F (A₁ × B₁)) :
    (X.map (e₁.prodCongr e₂).toLinearMap).map (LinearMap.fst F A₂ B₂) =
      (X.map (LinearMap.fst F A₁ B₁)).map e₁.toLinearMap := by
  ext y; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.prodCongr_apply,
    LinearMap.fst_apply]
  refine ⟨fun ⟨_, ⟨⟨a, b⟩, hX, heq⟩, hfst⟩ ↦ ⟨a, ⟨(a, b), hX, rfl⟩,
    (congrArg Prod.fst heq).trans hfst⟩, ?_⟩
  rintro ⟨a, ⟨⟨a', b'⟩, hX, ha⟩, rfl⟩; dsimp only at ha; subst ha
  exact ⟨(e₁ a', e₂ b'), ⟨(a', b'), hX, rfl⟩, rfl⟩

private lemma map_prodCongr_snd {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module F A₁] [AddCommGroup B₁] [Module F B₁]
    [AddCommGroup A₂] [Module F A₂] [AddCommGroup B₂] [Module F B₂]
    (e₁ : A₁ ≃ₗ[F] A₂) (e₂ : B₁ ≃ₗ[F] B₂) (X : Submodule F (A₁ × B₁)) :
    (X.map (e₁.prodCongr e₂).toLinearMap).map (LinearMap.snd F A₂ B₂) =
      (X.map (LinearMap.snd F A₁ B₁)).map e₂.toLinearMap := by
  ext z; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.prodCongr_apply,
    LinearMap.snd_apply]
  refine ⟨fun ⟨_, ⟨⟨a, b⟩, hX, heq⟩, hsnd⟩ ↦ ⟨b, ⟨(a, b), hX, rfl⟩,
    (congrArg Prod.snd heq).trans hsnd⟩, ?_⟩
  rintro ⟨b, ⟨⟨a', b'⟩, hX, hb⟩, rfl⟩; dsimp only at hb; subst hb
  exact ⟨(e₁ a', e₂ b'), ⟨(a', b'), hX, rfl⟩, rfl⟩

/-- Congruence of `QMatroid.directSum` under bundled linear equivalences. -/
def Equiv.directSum {M₁ : QMatroid F E₁} {M₁' : QMatroid F E₁'}
    {M₂ : QMatroid F E₂} {M₂' : QMatroid F E₂'}
    (e₁ : M₁.Equiv M₁') (e₂ : M₂.Equiv M₂') :
    (M₁.directSum M₂).Equiv (M₁'.directSum M₂') where
  toLinearEquiv := e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv
  map_rk' V := by
    exact directSum_rk_map_equiv_eq (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv)
      (fun X ↦ by
        rw [liftFst_rk_apply, liftSnd_rk_apply, liftFst_rk_apply, liftSnd_rk_apply,
          map_prodCongr_fst, map_prodCongr_snd, e₁.map_rk, e₂.map_rk])
      (fun Y ↦ by
        change (M₁.liftFst E₂).rk (Y.map (e₁.symm.toLinearEquiv.prodCongr
            e₂.symm.toLinearEquiv).toLinearMap) +
          (liftSnd E₁ M₂).rk (Y.map (e₁.symm.toLinearEquiv.prodCongr
            e₂.symm.toLinearEquiv).toLinearMap) = _
        rw [liftFst_rk_apply, liftSnd_rk_apply, liftFst_rk_apply, liftSnd_rk_apply,
          map_prodCongr_fst, map_prodCongr_snd, e₁.symm.map_rk, e₂.symm.map_rk]) V

/-- Congruence of `QMatroid.directSum` under `QMatroid.IsEquiv`. -/
theorem IsEquiv.directSum {M₁ : QMatroid F E₁} {M₁' : QMatroid F E₁'}
    {M₂ : QMatroid F E₂} {M₂' : QMatroid F E₂'}
    (h₁ : M₁.IsEquiv M₁') (h₂ : M₂.IsEquiv M₂') :
    (M₁.directSum M₂).IsEquiv (M₁'.directSum M₂') :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.directSum e₂⟩

/-- The direct sum of two trivial $q$-matroids is the trivial $q$-matroid on `E₁ × E₂`. -/
@[simp] theorem trivial_directSum_trivial :
    (trivial F E₁).directSum (trivial F E₂) = trivial F (E₁ × E₂) := by
  have h1 : (trivial F E₁).liftFst E₂ = trivial F (E₁ × E₂) :=
    ext_rk fun V ↦ by rw [liftFst_rk_apply, trivial_rk_apply, trivial_rk_apply]
  have h2 : liftSnd E₁ (trivial F E₂) = trivial F (E₁ × E₂) :=
    ext_rk fun V ↦ by rw [liftSnd_rk_apply, trivial_rk_apply, trivial_rk_apply]
  rw [directSum_def, h1, h2, union_trivial_right]

/-- The direct sum of two free $q$-matroids is the free $q$-matroid on `E₁ × E₂`. -/
@[simp] theorem free_directSum_free :
    (free F E₁).directSum (free F E₂) = free F (E₁ × E₂) := by
  refine ext_rk fun V ↦ le_antisymm ?_ ?_
  · rw [free_rk_apply]; exact ((free F E₁).directSum (free F E₂)).rk_le_finrank V
  · rw [directSum_def, free_rk_apply]
    obtain ⟨X, hXV, hXeq⟩ :=
      ((free F E₁).liftFst E₂).exists_le_union_rk_eq (liftSnd E₁ (free F E₂)) V
    have hXp : X ≤ (X.map (LinearMap.fst F E₁ E₂)).prod (X.map (LinearMap.snd F E₁ E₂)) :=
      (Submodule.le_prod_iff F E₁ E₂).mpr ⟨le_rfl, le_rfl⟩
    have hdimX_prod : Module.finrank F X ≤
        Module.finrank F (X.map (LinearMap.fst F E₁ E₂)) +
          Module.finrank F (X.map (LinearMap.snd F E₁ E₂)) :=
      (Submodule.finrank_mono hXp).trans_eq (finrank_submodule_prod _ _)
    have hdimXV := Submodule.finrank_mono hXV
    rw [liftFst_rk_apply, liftSnd_rk_apply, free_rk_apply, free_rk_apply] at hXeq; omega

/-- Coproduct universal property: `M₁.directSum M₂` dominates every $q$-matroid `N` on `E₁ × E₂`
whose restrictions along `inl` and `inr` are bounded by `M₁` and `M₂`. -/
theorem directSum_rk_ge_of_le (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (N : QMatroid F (E₁ × E₂))
    (h₁ : ∀ V₁ : Submodule F E₁, N.rk (V₁.map (LinearMap.inl F E₁ E₂)) ≤ M₁.rk V₁)
    (h₂ : ∀ V₂ : Submodule F E₂, N.rk (V₂.map (LinearMap.inr F E₁ E₂)) ≤ M₂.rk V₂)
    (V : Submodule F (E₁ × E₂)) :
    N.rk V ≤ (M₁.directSum M₂).rk V := by
  obtain ⟨⟨X₁, X₂⟩, hEq⟩ := M₁.exists_prod_directSum_rk_eq M₂ V; dsimp only at hEq
  have hnull := N.rk_sub_le_rk_sup_add_finrank (inf_le_right : X₁.prod X₂ ⊓ V ≤ V)
  have hmono := N.rk_mono (inf_le_left : X₁.prod X₂ ⊓ V ≤ X₁.prod X₂)
  have hsup : N.rk (X₁.prod X₂) ≤
      N.rk (X₁.map (LinearMap.inl F E₁ E₂)) + N.rk (X₂.map (LinearMap.inr F E₁ E₂)) := by
    rw [LinearMap.prod_eq_sup_map]; exact N.rk_sup_le_add _ _
  have h1' := h₁ X₁; have h2' := h₂ X₂
  have hdim := Submodule.finrank_mono (inf_le_right : X₁.prod X₂ ⊓ V ≤ V); omega

/-- Coproduct universal property on independent subspaces: under weak-map domination on the two
coordinate factors, every `N`-independent subspace is independent in `M₁.directSum M₂`. -/
theorem isIndep_directSum_of_le (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (N : QMatroid F (E₁ × E₂))
    (h₁ : ∀ V₁ : Submodule F E₁, N.rk (V₁.map (LinearMap.inl F E₁ E₂)) ≤ M₁.rk V₁)
    (h₂ : ∀ V₂ : Submodule F E₂, N.rk (V₂.map (LinearMap.inr F E₁ E₂)) ≤ M₂.rk V₂)
    {I : Submodule F (E₁ × E₂)} (hI : N.IsIndep I) :
    (M₁.directSum M₂).IsIndep I := by
  rw [isIndep_def]
  have hle := (M₁.directSum M₂).rk_le_finrank I
  have hge := directSum_rk_ge_of_le M₁ M₂ N h₁ h₂ I
  rw [hI.rk_eq_finrank] at hge; exact le_antisymm hle hge

end MinorsAndUniversal

/-! ### 5. Concrete Non-Vacuity and Negative Witnesses over `ZMod 2` -/

section Witnesses

private lemma zmod_two_diag_ne_zero :
    ((![1, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2)) ≠ 0 := fun h ↦ by
  have h0 := congrFun (congrArg Prod.fst h) 0; simp at h0

private lemma zmod_two_e1_ne_zero : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0; simp at h0

private lemma zmod_two_diag_finrank :
    Module.finrank (ZMod 2)
      ((ZMod 2) ∙ ((![1, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2))) = 1 :=
  finrank_span_singleton zmod_two_diag_ne_zero

/-- Non-vacuity witness: the union of two copies of `uniform (ZMod 2) (Fin 3 → ZMod 2) 1` has
ambient rank `2`. -/
theorem union_uniform_one_zmod_two_rank :
    ((uniform (ZMod 2) (Fin 3 → ZMod 2) 1).union
      (uniform (ZMod 2) (Fin 3 → ZMod 2) 1)).rank = 2 := by
  refine le_antisymm ?_ ?_
  · rw [rank_def]
    have hle := (uniform (ZMod 2) (Fin 3 → ZMod 2) 1).union_rk_le
      (uniform (ZMod 2) (Fin 3 → ZMod 2) 1) (le_rfl : (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) ≤ ⊤)
    rw [uniform_rk_apply, finrank_top, Module.finrank_fin_fun] at hle; omega
  · rw [rank_def]
    obtain ⟨X, -, hXeq⟩ := (uniform (ZMod 2) (Fin 3 → ZMod 2) 1).exists_le_union_rk_eq
      (uniform (ZMod 2) (Fin 3 → ZMod 2) 1) ⊤
    rw [uniform_rk_apply, finrank_top, Module.finrank_fin_fun] at hXeq
    have hXdim : Module.finrank (ZMod 2) X ≤ 3 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le X
    omega

/-- Non-vacuity witness: the direct sum of two copies of `uniform (ZMod 2) (Fin 2 → ZMod 2) 1`
has ambient rank `2`. -/
theorem directSum_uniform_one_zmod_two_rank :
    ((uniform (ZMod 2) (Fin 2 → ZMod 2) 1).directSum
      (uniform (ZMod 2) (Fin 2 → ZMod 2) 1)).rank = 2 := by
  rw [directSum_rank, uniform_rank, Module.finrank_fin_fun]; decide

/-- Positive independence witness: the diagonal line `ZMod 2 ∙ (![1, 0], ![1, 0])` is independent
in the direct sum of two `uniform (ZMod 2) (Fin 2 → ZMod 2) 1` $q$-matroids. -/
theorem directSum_uniform_one_zmod_two_isIndep_diag :
    ((uniform (ZMod 2) (Fin 2 → ZMod 2) 1).directSum
      (uniform (ZMod 2) (Fin 2 → ZMod 2) 1)).IsIndep
      ((ZMod 2) ∙ ((![1, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2))) := by
  rw [directSum_isIndep_iff_disjoint_excessSet]
  intro X hXL hXexc; rw [mem_directSumExcessSet_iff] at hXexc
  have hdim : Module.finrank (ZMod 2) X ≤ 1 := by
    simpa only [zmod_two_diag_finrank] using Submodule.finrank_mono hXL
  have hXeq : X = (ZMod 2) ∙ ((![1, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2)) :=
    Submodule.eq_of_le_of_finrank_eq hXL (by rw [zmod_two_diag_finrank]; omega)
  subst hXeq
  have hfst : (((ZMod 2) ∙ ((![1, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2))).map
      (LinearMap.fst (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2))) =
      (ZMod 2) ∙ (![1, 0] : Fin 2 → ZMod 2) := by
    rw [Submodule.map_span, Set.image_singleton, LinearMap.fst_apply]
  have hsnd : (((ZMod 2) ∙ ((![1, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2))).map
      (LinearMap.snd (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2))) =
      (ZMod 2) ∙ (![1, 0] : Fin 2 → ZMod 2) := by
    rw [Submodule.map_span, Set.image_singleton, LinearMap.snd_apply]
  simp only [liftFst_rk_apply, liftSnd_rk_apply, hfst, hsnd, uniform_rk_apply,
    finrank_span_singleton zmod_two_e1_ne_zero] at hXexc
  omega

/-- Non-vacuity rank witness: the diagonal line `ZMod 2 ∙ (![1, 0], ![1, 0])` has rank `1` in
the direct sum of two `uniform (ZMod 2) (Fin 2 → ZMod 2) 1` $q$-matroids. -/
theorem directSum_uniform_one_zmod_two_rk_diag :
    ((uniform (ZMod 2) (Fin 2 → ZMod 2) 1).directSum
      (uniform (ZMod 2) (Fin 2 → ZMod 2) 1)).rk
      ((ZMod 2) ∙ ((![1, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2))) = 1 :=
  directSum_uniform_one_zmod_two_isIndep_diag.rk_eq_finrank.trans zmod_two_diag_finrank

/-- Negative witness: `(⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥` lies in
`directSumExcessSet` of the direct sum of two `uniform (ZMod 2) (Fin 2 → ZMod 2) 1` $q$-matroids. -/
theorem directSum_uniform_one_zmod_two_mem_excessSet_prod_top_bot :
    ((⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥) ∈
      directSumExcessSet (uniform (ZMod 2) (Fin 2 → ZMod 2) 1)
        (uniform (ZMod 2) (Fin 2 → ZMod 2) 1) := by
  rw [mem_directSumExcessSet_iff, liftFst_rk_prod, liftSnd_rk_prod, uniform_rk_apply,
    uniform_rk_apply, finrank_submodule_prod, finrank_top, finrank_bot, Module.finrank_fin_fun]
  decide

/-- Negative independence witness: `(⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥` is
dependent in the direct sum of two `uniform (ZMod 2) (Fin 2 → ZMod 2) 1` $q$-matroids. -/
theorem directSum_uniform_one_zmod_two_not_isIndep_prod_top_bot :
    ¬ ((uniform (ZMod 2) (Fin 2 → ZMod 2) 1).directSum
      (uniform (ZMod 2) (Fin 2 → ZMod 2) 1)).IsIndep
      ((⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥) := by
  rw [directSum_isIndep_iff_disjoint_excessSet]
  exact fun h ↦ h _ le_rfl directSum_uniform_one_zmod_two_mem_excessSet_prod_top_bot

/-- Circuit witness: `(⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥` is a circuit of the
direct sum of two `uniform (ZMod 2) (Fin 2 → ZMod 2) 1` $q$-matroids. -/
theorem directSum_uniform_one_zmod_two_isCircuit_prod_top_bot :
    ((uniform (ZMod 2) (Fin 2 → ZMod 2) 1).directSum
      (uniform (ZMod 2) (Fin 2 → ZMod 2) 1)).IsCircuit
      ((⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥) := by
  rw [directSum_isCircuit_iff_minimal_excessSet]
  refine ⟨directSum_uniform_one_zmod_two_mem_excessSet_prod_top_bot, fun X hXexc hXle ↦ ?_⟩
  dsimp only at hXexc
  have hXfst : X.map (LinearMap.snd (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2)) = ⊥ := by
    rw [eq_bot_iff]
    have hmap := Submodule.map_mono (f := LinearMap.snd (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2))
      hXle
    rwa [Submodule.prod_map_snd] at hmap
  have hXp : X ≤ (X.map (LinearMap.fst (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2))).prod ⊥ := by
    rw [← hXfst]
    exact (Submodule.le_prod_iff (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2)).mpr ⟨le_rfl, le_rfl⟩
  have hdim_le : Module.finrank (ZMod 2) X ≤ Module.finrank (ZMod 2)
      (X.map (LinearMap.fst (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2))) := by
    have h := Submodule.finrank_mono hXp; rwa [finrank_submodule_prod, finrank_bot, add_zero] at h
  have hdim_eq : Module.finrank (ZMod 2)
      (X.map (LinearMap.fst (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2))) =
      Module.finrank (ZMod 2) X := le_antisymm (Submodule.finrank_map_le _ _) hdim_le
  rw [mem_directSumExcessSet_iff, liftFst_rk_apply, liftSnd_rk_apply, hXfst, uniform_rk_apply,
    uniform_rk_apply, finrank_bot, min_zero, add_zero, hdim_eq] at hXexc
  have hdimTop : Module.finrank (ZMod 2)
      ((⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2))) =
      2 := by rw [finrank_submodule_prod, finrank_top, finrank_bot, Module.finrank_fin_fun]
  have hdim_ub : Module.finrank (ZMod 2) X ≤ 2 := (Submodule.finrank_mono hXle).trans_eq hdimTop
  exact (Submodule.eq_of_le_of_finrank_eq hXle (by omega)).ge

end Witnesses

end QMatroid
