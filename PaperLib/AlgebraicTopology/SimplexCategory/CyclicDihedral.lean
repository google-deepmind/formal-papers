/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplexCategory.Cyclic
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Reflexive and Dihedral Categories and Dunn's Self-Duality

This file constructs the reflexive category `ReflexiveCategory` (`ΔR`) and the dihedral category
`DihedralCategory` (`ΔD`) on top of `CyclicCategory` (`ΔC`), together with their canonical
inclusions, unique factorizations (`ΔR = Δ ∘ R`, `ΔD = Δ ∘ D`), automorphism group identifications,
and Dunn's dihedral self-duality `DihedralCategory ≌ DihedralCategoryᵒᵖ`.

## Main declarations

* `CategoryTheory.ReflexiveCategory`: the reflexive category `ΔR`, faithful `toReflexive`,
  involution `refl`, cosimplicial and reflexive relations (`δ_comp_δ`, `δ_comp_σ_of_le`,
  `δ_comp_σ_of_gt`, `σ_comp_σ`, `δ_comp_refl`, `σ_comp_refl`), unique factorization
  `existsUnique_factorization`, and `autMulEquiv : Aut (mk n) ≃* Multiplicative (ZMod 2)`.
* `CategoryTheory.DihedralCategory`: the dihedral category `ΔD`, faithful embeddings
  `toDihedral`, `cyclicToDihedral`, `reflexiveToDihedral`, dihedral relations, unique
  factorization `existsUnique_dihedral_comp_toDihedral`,
  `autMulEquiv : Aut (mk n) ≃* DihedralGroup (n + 1)`, and Dunn's dihedral self-duality
  `dualEquiv : DihedralCategory ≌ DihedralCategoryᵒᵖ` with explicit generator formulas and
  `dunn_r_eval`.

## References

* Daniel Graves, *Pirashvili--Richter-type theorems for the reflexive and dihedral homology
  theories*, arXiv:2401.12884 (2024) (source licensed under CC BY 4.0).
-/

public section

open Opposite Simplicial PaperLib.CategoryTheory

namespace CategoryTheory

/-! ### Common Finite Order Utility -/

private lemma strictMono_fin_eq_id {n : ℕ} (f : Fin (n + 1) → Fin (n + 1))
    (hf : StrictMono f) : f = id := by
  have hge : ∀ k : ℕ, (hk : k < n + 1) → k ≤ (f ⟨k, hk⟩).val := fun k hk ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk))
        (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))
  have hle : ∀ m : ℕ, m ≤ n → (f ⟨n - m, by omega⟩).val ≤ n - m := fun m hm ↦ by
    induction m with
    | zero => simpa using Nat.le_of_lt_succ (f ⟨n - 0, by omega⟩).isLt
    | succ m ih =>
      have hlt : f ⟨n - (m + 1), by omega⟩ < f ⟨n - m, by omega⟩ :=
        hf (Fin.mk_lt_mk.mpr (by omega))
      have hprev := ih (Nat.le_of_succ_le hm); omega
  ext i
  have h1 := hge i.val i.isLt
  have h2 := hle (n - i.val) (Nat.sub_le n i.val)
  have hsub : n - (n - i.val) = i.val := Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)
  have hidx : (⟨n - (n - i.val), by omega⟩ : Fin (n + 1)) = i := Fin.ext hsub
  rw [hidx, hsub] at h2; simp only [id_eq]; exact Nat.le_antisymm h2 h1

private lemma eq_id_of_simplex_comp_eq_id {n : ℕ} {φ ψ : ⦋n⦌ ⟶ ⦋n⦌}
    (h : φ ≫ ψ = 𝟙 ⦋n⦌) : φ = 𝟙 ⦋n⦌ := by
  have hinj : Function.Injective φ.toOrderHom := fun i j hij ↦ by
    have hc := congrArg (fun u : ⦋n⦌ ⟶ ⦋n⦌ ↦ u.toOrderHom i) h
    have hd := congrArg (fun u : ⦋n⦌ ⟶ ⦋n⦌ ↦ u.toOrderHom j) h
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq] at hc hd
    rw [hij] at hc; exact hc.symm.trans hd
  ext1; exact OrderHom.ext _ _ (strictMono_fin_eq_id φ.toOrderHom
    fun _ _ hlt ↦ lt_of_le_of_ne (φ.toOrderHom.monotone hlt.le) fun heq ↦ hlt.ne (hinj heq))


/-! ### 2. The Reflexive Category `ReflexiveCategory` -/

/-- The reflexive category `ΔR`: skeletal objects `mk n` with morphisms `(φ, ε)` denoting
`refl^ε ≫ φ`. -/
@[ext] structure ReflexiveCategory : Type where
  /-- Constructor `ℕ → ReflexiveCategory`. -/
  mk ::
  /-- Combinatorial dimension of an object in `ReflexiveCategory`. -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace ReflexiveCategory

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := (rfl)

@[simp] theorem mk_len (x : ReflexiveCategory) : mk x.len = x := (rfl)

/-- Morphisms `n ⟶ m` in `ReflexiveCategory`, representing `(refl n)^reflect ≫ simplex`. -/
@[ext] structure Hom (n m : ReflexiveCategory) : Type where
  /-- Underlying simplex morphism `⦋n.len⦌ ⟶ ⦋m.len⦌`. -/
  simplex : ⦋n.len⦌ ⟶ ⦋m.len⦌
  /-- Reflection parity (`true` iff precomposed with `refl n`). -/
  reflect : Bool
  deriving DecidableEq

/-- Small category structure on `ReflexiveCategory` twisted by `SimplexCategory.rev`. -/
instance smallCategory : SmallCategory.{0} ReflexiveCategory where
  Hom n m := Hom n m
  id n := ⟨𝟙 ⦋n.len⦌, false⟩
  comp f g := ⟨(if g.reflect then SimplexCategory.rev.map f.simplex else f.simplex) ≫ g.simplex,
    f.reflect ^^ g.reflect⟩
  id_comp f := by cases f with | mk _ ε => apply Hom.ext <;> cases ε <;> simp
  comp_id f := by cases f with | mk _ _ => apply Hom.ext <;> simp
  assoc f g h := by
    cases f with | mk _ ε₁ => cases g with | mk _ ε₂ => cases h with | mk _ ε₃ =>
    apply Hom.ext
    · cases ε₂ <;> cases ε₃ <;> simp [SimplexCategory.rev.map_comp, Category.assoc]
    · exact Bool.xor_assoc ε₁ ε₂ ε₃

@[simp] theorem id_simplex (n : ReflexiveCategory) : (𝟙 n : n ⟶ n).simplex = 𝟙 ⦋n.len⦌ := (rfl)

@[simp] theorem id_reflect (n : ReflexiveCategory) : (𝟙 n : n ⟶ n).reflect = false := (rfl)

@[simp] theorem comp_simplex {n m k : ReflexiveCategory} (f : n ⟶ m) (g : m ⟶ k) :
    (f ≫ g).simplex =
      (if g.reflect then SimplexCategory.rev.map f.simplex else f.simplex) ≫ g.simplex := (rfl)

@[simp] theorem comp_reflect {n m k : ReflexiveCategory} (f : n ⟶ m) (g : m ⟶ k) :
    (f ≫ g).reflect = (f.reflect ^^ g.reflect) := (rfl)

@[ext] theorem hom_ext {n m : ReflexiveCategory} {f g : n ⟶ m}
    (hs : f.simplex = g.simplex) (hr : f.reflect = g.reflect) : f = g := Hom.ext hs hr

/-- Lift of a simplex morphism `φ : a ⟶ b` into `ReflexiveCategory`. -/
@[expose] def ofSimplexHom {a b : SimplexCategory} (φ : a ⟶ b) : mk a.len ⟶ mk b.len := ⟨φ, false⟩

@[simp] theorem ofSimplexHom_simplex {a b : SimplexCategory} (φ : a ⟶ b) :
    (ofSimplexHom φ).simplex = φ := (rfl)

@[simp] theorem ofSimplexHom_reflect {a b : SimplexCategory} (φ : a ⟶ b) :
    (ofSimplexHom φ).reflect = false := (rfl)

@[simp] theorem ofSimplexHom_id (a : SimplexCategory) : ofSimplexHom (𝟙 a) = 𝟙 (mk a.len) := (rfl)

@[simp] theorem ofSimplexHom_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    ofSimplexHom (f ≫ g) = ofSimplexHom f ≫ ofSimplexHom g := by ext <;> simp

/-- Canonical faithful inclusion `SimplexCategory ⥤ ReflexiveCategory`. -/
@[expose] def toReflexive : SimplexCategory ⥤ ReflexiveCategory where
  obj a := mk a.len; map φ := ofSimplexHom φ; map_id := ofSimplexHom_id
  map_comp := ofSimplexHom_comp

@[simp, grind =] theorem toReflexive_obj (a : SimplexCategory) :
    toReflexive.obj a = mk a.len := (rfl)

theorem toReflexive_map_def {a b : SimplexCategory} (φ : a ⟶ b) :
    (toReflexive.map φ : mk a.len ⟶ mk b.len) = ofSimplexHom φ := (rfl)

theorem toReflexive_map_id (n : ℕ) : toReflexive.map (𝟙 ⦋n⦌) = 𝟙 (mk n) := (rfl)

theorem toReflexive_map_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    (toReflexive.map (f ≫ g) : mk a.len ⟶ mk c.len) = toReflexive.map f ≫ toReflexive.map g :=
  ofSimplexHom_comp f g

instance instFaithfulToReflexive : toReflexive.Faithful where
  map_injective h := congrArg Hom.simplex h

/-- Coface morphism `mk n ⟶ mk (n + 1)` in `ReflexiveCategory`. -/
def δ {n : ℕ} (i : Fin (n + 2)) : mk n ⟶ mk (n + 1) := ofSimplexHom (SimplexCategory.δ i)

/-- Codegeneracy morphism `mk (n + 1) ⟶ mk n` in `ReflexiveCategory`. -/
def σ {n : ℕ} (i : Fin (n + 1)) : mk (n + 1) ⟶ mk n := ofSimplexHom (SimplexCategory.σ i)

@[simp, grind =] theorem toReflexive_map_δ {n : ℕ} (i : Fin (n + 2)) :
    toReflexive.map (SimplexCategory.δ i) = δ i := (rfl)

@[simp, grind =] theorem toReflexive_map_σ {n : ℕ} (i : Fin (n + 1)) :
    toReflexive.map (SimplexCategory.σ i) = σ i := (rfl)

/-- Parity-indexed reflection isomorphism `reflBool n ε : mk n ≅ mk n`. -/
@[expose] def reflBool (n : ℕ) (ε : Bool) : mk n ≅ mk n where
  hom := ⟨𝟙 ⦋n⦌, ε⟩; inv := ⟨𝟙 ⦋n⦌, ε⟩
  hom_inv_id := by ext <;> cases ε <;> simp
  inv_hom_id := by ext <;> cases ε <;> simp

@[simp] theorem reflBool_hom_simplex (n : ℕ) (ε : Bool) : (reflBool n ε).hom.simplex = 𝟙 ⦋n⦌ :=
  (rfl)

@[simp] theorem reflBool_hom_reflect (n : ℕ) (ε : Bool) : (reflBool n ε).hom.reflect = ε := (rfl)

@[simp] theorem reflBool_false (n : ℕ) : reflBool n false = Iso.refl (mk n) := by ext <;> simp

/-- Fundamental order-reversal involution `refl n : mk n ≅ mk n` in `ReflexiveCategory`. -/
@[expose] def refl (n : ℕ) : mk n ≅ mk n := reflBool n true

theorem refl_def (n : ℕ) : refl n = reflBool n true := (rfl)

@[simp] theorem refl_hom_simplex (n : ℕ) : (refl n).hom.simplex = 𝟙 ⦋n⦌ := (rfl)

@[simp] theorem refl_hom_reflect (n : ℕ) : (refl n).hom.reflect = true := (rfl)

@[simp] theorem refl_symm (n : ℕ) : (refl n).symm = refl n := rfl

@[simp, reassoc] theorem refl_comp_refl (n : ℕ) : (refl n).hom ≫ (refl n).hom = 𝟙 (mk n) := by
  ext <;> simp

@[reassoc] theorem reflBool_comp (n : ℕ) (a b : Bool) :
    (reflBool n a).hom ≫ (reflBool n b).hom = (reflBool n (a ^^ b)).hom := by
  ext <;> cases b <;> simp

@[reassoc] theorem δ_comp_δ {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) :
    δ i ≫ δ j.succ = δ j ≫ δ i.castSucc := by
  rw [δ, δ, δ, δ, ← ofSimplexHom_comp, ← ofSimplexHom_comp, SimplexCategory.δ_comp_δ H]

@[reassoc] theorem δ_comp_σ_of_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : i ≤ j.castSucc) :
    δ i.castSucc ≫ σ j.succ = σ j ≫ δ i := by
  rw [δ, σ, σ, δ, ← ofSimplexHom_comp, ← ofSimplexHom_comp, SimplexCategory.δ_comp_σ_of_le H]

@[simp, reassoc] theorem δ_comp_σ_self {n : ℕ} {i : Fin (n + 1)} :
    δ i.castSucc ≫ σ i = 𝟙 (mk n) := by
  rw [δ, σ, ← ofSimplexHom_comp, SimplexCategory.δ_comp_σ_self]; rfl

@[simp, reassoc] theorem δ_comp_σ_succ {n : ℕ} {i : Fin (n + 1)} :
    δ i.succ ≫ σ i = 𝟙 (mk n) := by
  rw [δ, σ, ← ofSimplexHom_comp, SimplexCategory.δ_comp_σ_succ]; rfl

@[reassoc] theorem δ_comp_σ_of_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : j.castSucc < i) :
    δ i.succ ≫ σ j.castSucc = σ j ≫ δ i := by
  rw [δ, σ, σ, δ, ← ofSimplexHom_comp, ← ofSimplexHom_comp, SimplexCategory.δ_comp_σ_of_gt H]

@[reassoc] theorem σ_comp_σ {n : ℕ} {i j : Fin (n + 1)} (H : i ≤ j) :
    σ i.castSucc ≫ σ j = σ j.succ ≫ σ i := by
  rw [σ, σ, σ, σ, ← ofSimplexHom_comp, ← ofSimplexHom_comp, SimplexCategory.σ_comp_σ H]

@[reassoc] theorem refl_comp_ofSimplexHom {a b : SimplexCategory} (φ : a ⟶ b) :
    (refl a.len).hom ≫ ofSimplexHom φ =
      ofSimplexHom (SimplexCategory.rev.map φ) ≫ (refl b.len).hom := by ext <;> simp

theorem refl_comp_toReflexive {a b : SimplexCategory} (φ : a ⟶ b) :
    (refl a.len).hom ≫ toReflexive.map φ =
      toReflexive.map (SimplexCategory.rev.map φ) ≫ (refl b.len).hom :=
  refl_comp_ofSimplexHom φ

@[reassoc] theorem δ_comp_refl {n : ℕ} (i : Fin (n + 2)) :
    δ i ≫ (refl (n + 1)).hom = (refl n).hom ≫ δ i.rev := by rw [δ, δ]; ext <;> simp

@[reassoc] theorem σ_comp_refl {n : ℕ} (i : Fin (n + 1)) :
    σ i ≫ (refl n).hom = (refl (n + 1)).hom ≫ σ i.rev := by rw [σ, σ]; ext <;> simp

theorem eq_reflBool_comp_toReflexive {n m : ℕ} (f : mk n ⟶ mk m) :
    f = (reflBool n f.reflect).hom ≫ toReflexive.map f.simplex := by
  change f = (reflBool n f.reflect).hom ≫ ofSimplexHom f.simplex; ext <;> simp

/-- Canonical equivalence `(mk n ⟶ mk m) ≃ Bool × (⦋n⦌ ⟶ ⦋m⦌)`. -/
def homEquiv (n m : ℕ) : (mk n ⟶ mk m) ≃ Bool × (⦋n⦌ ⟶ ⦋m⦌) where
  toFun f := (f.reflect, f.simplex)
  invFun p := (reflBool n p.1).hom ≫ toReflexive.map p.2
  left_inv f := (eq_reflBool_comp_toReflexive f).symm
  right_inv p := Prod.ext
    (by change ((reflBool n p.1).hom ≫ ofSimplexHom p.2).reflect = p.1; simp)
    (by change ((reflBool n p.1).hom ≫ ofSimplexHom p.2).simplex = p.2; simp)

@[simp, grind =] theorem homEquiv_apply {n m : ℕ} (f : mk n ⟶ mk m) :
    homEquiv n m f = (f.reflect, f.simplex) := (rfl)

@[simp, grind =] theorem homEquiv_symm_apply {n m : ℕ} (p : Bool × (⦋n⦌ ⟶ ⦋m⦌)) :
    (homEquiv n m).symm p = (reflBool n p.1).hom ≫ toReflexive.map p.2 := (rfl)

/-- **Unique Factorization Theorem (`ΔR = Δ ∘ R`)**. -/
theorem existsUnique_factorization {n m : ℕ} (f : mk n ⟶ mk m) :
    ∃! p : Bool × (⦋n⦌ ⟶ ⦋m⦌), f = (reflBool n p.1).hom ≫ toReflexive.map p.2 :=
  ⟨homEquiv n m f, eq_reflBool_comp_toReflexive f, fun p hp ↦ by
    rw [hp, ← homEquiv_symm_apply, (homEquiv n m).apply_symm_apply]⟩

lemma simplex_eq_id_of_splitMono {n : ℕ} {f g : mk n ⟶ mk n}
    (h : f ≫ g = 𝟙 (mk n)) : f.simplex = 𝟙 ⦋n⦌ := by
  have hs := congrArg Hom.simplex h; simp only [comp_simplex, id_simplex] at hs
  have h1 := eq_id_of_simplex_comp_eq_id hs
  cases hg : g.reflect
  · simpa [hg] using h1
  · simp only [hg, ↓reduceIte] at h1; simpa using congrArg SimplexCategory.rev.map h1

/-- Group isomorphism `Aut (mk n) ≃* Multiplicative (ZMod 2)`. -/
def autMulEquiv (n : ℕ) : Aut (mk n) ≃* Multiplicative (ZMod 2) where
  toFun e := Multiplicative.ofAdd (if e.asIso.hom.reflect then (1 : ZMod 2) else 0)
  invFun k := Aut.of (reflBool n (decide (Multiplicative.toAdd k ≠ 0)))
  left_inv e := by
    apply Aut.ext; apply Iso.ext; apply Hom.ext
    · exact (simplex_eq_id_of_splitMono e.asIso.hom_inv_id).symm
    · cases h : e.asIso.hom.reflect <;> simp [h]
  right_inv k := Multiplicative.toAdd.injective (by
    change (if decide (Multiplicative.toAdd k ≠ 0) then (1 : ZMod 2) else 0) =
      Multiplicative.toAdd k
    generalize Multiplicative.toAdd k = x; revert x; decide)
  map_mul' e₁ e₂ := by
    change Multiplicative.ofAdd (if e₂.asIso.hom.reflect ^^ e₁.asIso.hom.reflect then 1 else 0) =
      Multiplicative.ofAdd (if e₁.asIso.hom.reflect then 1 else 0) *
        Multiplicative.ofAdd (if e₂.asIso.hom.reflect then 1 else 0)
    rw [← ofAdd_add]; cases e₁.asIso.hom.reflect <;> cases e₂.asIso.hom.reflect <;> decide

@[simp, grind =] theorem autMulEquiv_apply (n : ℕ) (e : Aut (mk n)) :
    autMulEquiv n e = Multiplicative.ofAdd (if e.asIso.hom.reflect then (1 : ZMod 2) else 0) :=
  (rfl)

@[simp, grind =] theorem autMulEquiv_symm_apply (n : ℕ) (k : Multiplicative (ZMod 2)) :
    (autMulEquiv n).symm k = Aut.of (reflBool n (decide (Multiplicative.toAdd k ≠ 0))) := (rfl)

theorem autMulEquiv_refl (n : ℕ) :
    autMulEquiv n (Aut.of (refl n)) = Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd (if (refl n).hom.reflect then (1 : ZMod 2) else 0) = _; simp

theorem refl_hom_ne_id (n : ℕ) : (refl n).hom ≠ 𝟙 (mk n) := fun h ↦ by
  have hr := congrArg Hom.reflect h; simp at hr

instance instNontrivialAut (n : ℕ) : Nontrivial (Aut (mk n)) :=
  (autMulEquiv n).symm.injective.nontrivial

end ReflexiveCategory

/-! ### 4. The Dihedral Category `DihedralCategory` and Dunn's Duality -/

/-- The dihedral category `ΔD`: skeletal objects `mk n` (`n : ℕ`) with morphisms `(ε, c)` denoting
`r_n^ε ≫ c`. -/
@[ext] structure DihedralCategory : Type where
  /-- Constructor `ℕ → DihedralCategory`. -/
  mk ::
  /-- Combinatorial dimension of an object in `DihedralCategory`. -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace DihedralCategory

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := (rfl)

@[simp] theorem mk_len (x : DihedralCategory) : mk x.len = x := (rfl)

/-- Morphisms `n ⟶ m` in `DihedralCategory`, representing `(r n)^reflect ≫ cyclic`. -/
@[ext] structure Hom (n m : DihedralCategory) : Type where
  /-- Reflection parity (`true` iff precomposed with `r n`). -/
  reflect : Bool
  /-- Underlying cyclic morphism `CyclicCategory.mk n.len ⟶ CyclicCategory.mk m.len`. -/
  cyclic : CyclicCategory.mk n.len ⟶ CyclicCategory.mk m.len
  deriving DecidableEq

/-- Small category structure on `DihedralCategory` twisted by `CyclicCategory.conjRev`. -/
instance smallCategory : SmallCategory.{0} DihedralCategory where
  Hom n m := Hom n m
  id n := ⟨false, 𝟙 (CyclicCategory.mk n.len)⟩
  comp f g := ⟨f.reflect ^^ g.reflect,
    (if g.reflect then CyclicCategory.conjRev f.cyclic else f.cyclic) ≫ g.cyclic⟩
  id_comp f := by cases f with | mk ε _ => apply Hom.ext <;> cases ε <;> simp
  comp_id f := by cases f with | mk _ _ => apply Hom.ext <;> simp
  assoc f g h := by
    cases f with | mk ε₁ _ => cases g with | mk ε₂ _ => cases h with | mk ε₃ _ =>
    apply Hom.ext
    · exact Bool.xor_assoc ε₁ ε₂ ε₃
    · cases ε₂ <;> cases ε₃ <;> simp [Category.assoc]

@[simp] theorem id_reflect (n : DihedralCategory) : (𝟙 n : n ⟶ n).reflect = false := (rfl)

@[simp] theorem id_cyclic (n : DihedralCategory) :
    (𝟙 n : n ⟶ n).cyclic = 𝟙 (CyclicCategory.mk n.len) := (rfl)

@[simp] theorem comp_reflect {n m k : DihedralCategory} (f : n ⟶ m) (g : m ⟶ k) :
    (f ≫ g).reflect = (f.reflect ^^ g.reflect) := (rfl)

@[simp] theorem comp_cyclic {n m k : DihedralCategory} (f : n ⟶ m) (g : m ⟶ k) :
    (f ≫ g).cyclic =
      (if g.reflect then CyclicCategory.conjRev f.cyclic else f.cyclic) ≫ g.cyclic := (rfl)

@[ext] theorem hom_ext {n m : DihedralCategory} {f g : n ⟶ m}
    (hr : f.reflect = g.reflect) (hc : f.cyclic = g.cyclic) : f = g := Hom.ext hr hc

/-- Lift of a simplex morphism `φ : a ⟶ b` into `DihedralCategory`. -/
@[expose] def ofSimplexHom {a b : SimplexCategory} (φ : a ⟶ b) : mk a.len ⟶ mk b.len :=
  ⟨false, CyclicCategory.ofSimplexHom φ⟩

@[simp] theorem ofSimplexHom_reflect {a b : SimplexCategory} (φ : a ⟶ b) :
    (ofSimplexHom φ).reflect = false := (rfl)

@[simp] theorem ofSimplexHom_cyclic {a b : SimplexCategory} (φ : a ⟶ b) :
    (ofSimplexHom φ).cyclic = CyclicCategory.ofSimplexHom φ := (rfl)

@[simp] theorem ofSimplexHom_id (a : SimplexCategory) : ofSimplexHom (𝟙 a) = 𝟙 (mk a.len) := by
  ext <;> simp

@[simp] theorem ofSimplexHom_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    ofSimplexHom (f ≫ g) = ofSimplexHom f ≫ ofSimplexHom g := by ext <;> simp

/-- Faithful embedding `CyclicCategory ⥤ DihedralCategory`. -/
@[expose] def cyclicToDihedral : CyclicCategory ⥤ DihedralCategory where
  obj n := mk n.len; map c := ⟨false, c⟩; map_id _ := rfl; map_comp _ _ := by ext <;> simp

@[simp, grind =] theorem cyclicToDihedral_obj (n : CyclicCategory) :
    cyclicToDihedral.obj n = mk n.len := (rfl)

@[simp] theorem cyclicToDihedral_map_reflect {n m : CyclicCategory} (c : n ⟶ m) :
    (cyclicToDihedral.map c).reflect = false := (rfl)

@[simp] theorem cyclicToDihedral_map_cyclic {n m : CyclicCategory} (c : n ⟶ m) :
    (cyclicToDihedral.map c).cyclic = c := (rfl)

instance instFaithfulCyclicToDihedral : cyclicToDihedral.Faithful where
  map_injective h := congrArg Hom.cyclic h

/-- Faithful embedding `ReflexiveCategory ⥤ DihedralCategory`. -/
@[expose] def reflexiveToDihedral : ReflexiveCategory ⥤ DihedralCategory where
  obj n := mk n.len
  map f := ⟨f.reflect, CyclicCategory.ofSimplexHom f.simplex⟩
  map_id _ := by ext <;> simp
  map_comp f g := by
    apply Hom.ext
    · rfl
    · by_cases hg : g.reflect <;> simp [hg]

@[simp, grind =] theorem reflexiveToDihedral_obj (n : ReflexiveCategory) :
    reflexiveToDihedral.obj n = mk n.len := (rfl)

@[simp] theorem reflexiveToDihedral_map_reflect {n m : ReflexiveCategory} (f : n ⟶ m) :
    (reflexiveToDihedral.map f).reflect = f.reflect := (rfl)

@[simp] theorem reflexiveToDihedral_map_cyclic {n m : ReflexiveCategory} (f : n ⟶ m) :
    (reflexiveToDihedral.map f).cyclic = CyclicCategory.ofSimplexHom f.simplex := (rfl)

instance instFaithfulReflexiveToDihedral : reflexiveToDihedral.Faithful where
  map_injective h := ReflexiveCategory.hom_ext
    (CyclicCategory.toCyclic.map_injective (congrArg Hom.cyclic h)) (congrArg Hom.reflect h)

/-- Canonical faithful inclusion `SimplexCategory ⥤ DihedralCategory`. -/
@[expose] def toDihedral : SimplexCategory ⥤ DihedralCategory where
  obj a := mk a.len; map φ := ofSimplexHom φ; map_id := ofSimplexHom_id
  map_comp := ofSimplexHom_comp

@[simp, grind =] theorem toDihedral_obj (a : SimplexCategory) : toDihedral.obj a = mk a.len := (rfl)

theorem toDihedral_map_def {a b : SimplexCategory} (φ : a ⟶ b) :
    (toDihedral.map φ : mk a.len ⟶ mk b.len) = ofSimplexHom φ := (rfl)

theorem toDihedral_map_id (n : ℕ) : toDihedral.map (𝟙 ⦋n⦌) = 𝟙 (mk n) :=
  ofSimplexHom_id ⦋n⦌

instance instFaithfulToDihedral : toDihedral.Faithful where
  map_injective h := CyclicCategory.toCyclic.map_injective (congrArg Hom.cyclic h)

theorem toDihedral_eq_toCyclic_comp :
    toDihedral = CyclicCategory.toCyclic ⋙ cyclicToDihedral :=
  Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    simp only [Functor.comp_obj, Functor.comp_map]
    rfl

theorem toDihedral_eq_toReflexive_comp :
    toDihedral = ReflexiveCategory.toReflexive ⋙ reflexiveToDihedral :=
  Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    simp only [Functor.comp_obj, Functor.comp_map]
    rfl

/-- Coface morphism `mk n ⟶ mk (n + 1)` in `DihedralCategory`. -/
def δ {n : ℕ} (i : Fin (n + 2)) : mk n ⟶ mk (n + 1) := ofSimplexHom (SimplexCategory.δ i)

/-- Codegeneracy morphism `mk (n + 1) ⟶ mk n` in `DihedralCategory`. -/
def σ {n : ℕ} (i : Fin (n + 1)) : mk (n + 1) ⟶ mk n := ofSimplexHom (SimplexCategory.σ i)

/-- Integer power `τPow n k : mk n ≅ mk n` of the cyclic shift in `DihedralCategory`. -/
@[expose] def τPow (n : ℕ) (k : ℤ) : mk n ≅ mk n :=
  cyclicToDihedral.mapIso (CyclicCategory.τPow n k)

/-- Cyclic shift isomorphism indexed by `ZMod (n + 1)` in `DihedralCategory`. -/
@[expose] def τZMod (n : ℕ) (k : ZMod (n + 1)) : mk n ≅ mk n :=
  cyclicToDihedral.mapIso (CyclicCategory.τZMod n k)

/-- Fundamental cyclic shift automorphism `τ n : mk n ≅ mk n` in `DihedralCategory`. -/
@[expose] def τ (n : ℕ) : mk n ≅ mk n := τPow n 1

/-- Parity-indexed reflection isomorphism `rBool n ε : mk n ≅ mk n`. -/
@[expose] def rBool (n : ℕ) (ε : Bool) : mk n ≅ mk n where
  hom := ⟨ε, 𝟙 (CyclicCategory.mk n)⟩; inv := ⟨ε, 𝟙 (CyclicCategory.mk n)⟩
  hom_inv_id := by ext <;> cases ε <;> simp
  inv_hom_id := by ext <;> cases ε <;> simp

/-- Fundamental reflection automorphism `r n : mk n ≅ mk n` in `DihedralCategory`. -/
@[expose] def r (n : ℕ) : mk n ≅ mk n := rBool n true

/-- Dunn reflection automorphism `s n = r n ≪≫ τPow n n` (`y ↦ -y` modulo `n + 1`). -/
@[expose] def s (n : ℕ) : mk n ≅ mk n := r n ≪≫ τPow n n

@[simp] theorem δ_reflect {n : ℕ} (i : Fin (n + 2)) : (δ i).reflect = false := (rfl)

@[simp] theorem δ_cyclic {n : ℕ} (i : Fin (n + 2)) : (δ i).cyclic = CyclicCategory.δ i :=
  CyclicCategory.toCyclic_map_δ i

@[simp] theorem σ_reflect {n : ℕ} (i : Fin (n + 1)) : (σ i).reflect = false := (rfl)

@[simp] theorem σ_cyclic {n : ℕ} (i : Fin (n + 1)) : (σ i).cyclic = CyclicCategory.σ i :=
  CyclicCategory.toCyclic_map_σ i

@[simp] theorem τPow_hom_reflect (n : ℕ) (k : ℤ) : (τPow n k).hom.reflect = false := (rfl)

@[simp] theorem τPow_hom_cyclic (n : ℕ) (k : ℤ) :
    (τPow n k).hom.cyclic = (CyclicCategory.τPow n k).hom := (rfl)

@[simp] theorem τPow_inv_reflect (n : ℕ) (k : ℤ) : (τPow n k).inv.reflect = false := (rfl)

@[simp] theorem τPow_inv_cyclic (n : ℕ) (k : ℤ) :
    (τPow n k).inv.cyclic = (CyclicCategory.τPow n k).inv := (rfl)

@[simp] theorem τZMod_hom_reflect (n : ℕ) (k : ZMod (n + 1)) : (τZMod n k).hom.reflect = false :=
  (rfl)

@[simp] theorem τZMod_hom_cyclic (n : ℕ) (k : ZMod (n + 1)) :
    (τZMod n k).hom.cyclic = (CyclicCategory.τZMod n k).hom := (rfl)

@[simp] theorem τ_hom_reflect (n : ℕ) : (τ n).hom.reflect = false := (rfl)

@[simp] theorem τ_hom_cyclic (n : ℕ) : (τ n).hom.cyclic = (CyclicCategory.τ n).hom := (rfl)

@[simp] theorem τ_inv_reflect (n : ℕ) : (τ n).inv.reflect = false := (rfl)

@[simp] theorem τ_inv_cyclic (n : ℕ) : (τ n).inv.cyclic = (CyclicCategory.τ n).inv := (rfl)

@[simp] theorem rBool_hom_reflect (n : ℕ) (ε : Bool) : (rBool n ε).hom.reflect = ε := (rfl)

@[simp] theorem rBool_hom_cyclic (n : ℕ) (ε : Bool) :
    (rBool n ε).hom.cyclic = 𝟙 (CyclicCategory.mk n) := (rfl)

@[simp] theorem r_hom_reflect (n : ℕ) : (r n).hom.reflect = true := (rfl)

@[simp] theorem r_hom_cyclic (n : ℕ) : (r n).hom.cyclic = 𝟙 (CyclicCategory.mk n) := (rfl)

@[simp] theorem r_symm (n : ℕ) : (r n).symm = r n := (rfl)

@[reassoc] theorem δ_comp_δ {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) :
    δ i ≫ δ j.succ = δ j ≫ δ i.castSucc := by ext <;> simp [CyclicCategory.δ_comp_δ H]

@[reassoc] theorem δ_comp_σ_of_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : i ≤ j.castSucc) :
    δ i.castSucc ≫ σ j.succ = σ j ≫ δ i := by ext <;> simp [CyclicCategory.δ_comp_σ_of_le H]

@[simp, reassoc] theorem δ_comp_σ_self {n : ℕ} {i : Fin (n + 1)} :
    δ i.castSucc ≫ σ i = 𝟙 (mk n) := by ext <;> simp

@[simp, reassoc] theorem δ_comp_σ_succ {n : ℕ} {i : Fin (n + 1)} :
    δ i.succ ≫ σ i = 𝟙 (mk n) := by ext <;> simp

@[reassoc] theorem δ_comp_σ_of_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : j.castSucc < i) :
    δ i.succ ≫ σ j.castSucc = σ j ≫ δ i := by ext <;> simp [CyclicCategory.δ_comp_σ_of_gt H]

@[reassoc] theorem σ_comp_σ {n : ℕ} {i j : Fin (n + 1)} (H : i ≤ j) :
    σ i.castSucc ≫ σ j = σ j.succ ≫ σ i := by ext <;> simp [CyclicCategory.σ_comp_σ H]

@[reassoc] theorem δ_succ_comp_τ {n : ℕ} (i : Fin (n + 1)) :
    δ i.succ ≫ (τ (n + 1)).hom = (τ n).hom ≫ δ i.castSucc := by
  ext <;> simp [CyclicCategory.δ_succ_comp_τ i]

@[reassoc] theorem δ_zero_comp_τ (n : ℕ) :
    δ (0 : Fin (n + 2)) ≫ (τ (n + 1)).hom = δ (Fin.last (n + 1)) := by
  ext <;> simp [CyclicCategory.δ_zero_comp_τ n]

@[reassoc] theorem σ_succ_comp_τ {n : ℕ} (i : Fin n) :
    σ i.succ ≫ (τ n).hom = (τ (n + 1)).hom ≫ σ i.castSucc := by
  ext <;> simp [CyclicCategory.σ_succ_comp_τ i]

@[reassoc] theorem σ_zero_comp_τ (n : ℕ) :
    σ (0 : Fin (n + 1)) ≫ (τ n).hom =
      ((τ (n + 1)).hom ≫ (τ (n + 1)).hom) ≫ σ (Fin.last n) := by
  ext <;> simp [CyclicCategory.σ_zero_comp_τ n]

@[simp] theorem τPow_period (n : ℕ) : τPow n (n + 1 : ℤ) = Iso.refl (mk n) := by ext <;> simp

@[simp] theorem τPow_symm (n : ℕ) (k : ℤ) : (τPow n k).symm = τPow n (-k) := by
  apply Iso.ext; ext <;> simp [← CyclicCategory.τPow_symm]

@[simp, reassoc] theorem τPow_hom_comp (n : ℕ) (a b : ℤ) :
    (τPow n a).hom ≫ (τPow n b).hom = (τPow n (a + b)).hom := by ext <;> simp

@[simp, reassoc] theorem τZMod_hom_comp (n : ℕ) (a b : ZMod (n + 1)) :
    (τZMod n a).hom ≫ (τZMod n b).hom = (τZMod n (a + b)).hom := by ext <;> simp

@[simp] theorem τZMod_one (n : ℕ) : τZMod n 1 = τ n := by ext <;> simp

@[simp] theorem τZMod_intCast (n : ℕ) (a : ℤ) : τZMod n (a : ZMod (n + 1)) = τPow n a := by
  ext <;> simp

@[simp, reassoc] theorem r_comp_r (n : ℕ) : (r n).hom ≫ (r n).hom = 𝟙 (mk n) := by ext <;> simp

@[reassoc] theorem r_comp_τPow (n : ℕ) (k : ℤ) :
    (r n).hom ≫ (τPow n k).hom = (τPow n (-k)).hom ≫ (r n).hom := by ext <;> simp

@[reassoc] theorem r_comp_τZMod (n : ℕ) (k : ZMod (n + 1)) :
    (r n).hom ≫ (τZMod n k).hom = (τZMod n (-k)).hom ≫ (r n).hom := by ext <;> simp

@[reassoc] theorem r_comp_τ (n : ℕ) : (r n).hom ≫ (τ n).hom = (τ n).inv ≫ (r n).hom := by
  ext <;> simp

@[reassoc] theorem δ_comp_r {n : ℕ} (i : Fin (n + 2)) :
    δ i ≫ (r (n + 1)).hom = (r n).hom ≫ δ i.rev := by ext <;> simp

@[reassoc] theorem σ_comp_r {n : ℕ} (i : Fin (n + 1)) :
    σ i ≫ (r n).hom = (r (n + 1)).hom ≫ σ i.rev := by ext <;> simp

theorem s_hom_eq (n : ℕ) : (s n).hom = (τPow n (-n)).hom ≫ (r n).hom := by ext <;> simp [s]

theorem s_hom_eq_inv (n : ℕ) : (s n).hom = ⟨true, (CyclicCategory.τ n).inv⟩ := by
  ext
  · rfl
  · change (CyclicCategory.τPow n n).hom = (CyclicCategory.τPow n (-1)).hom
    apply CyclicCategory.τPow_hom_eq_of_modeq; rw [Int.modEq_iff_dvd]
    exact ⟨-1, by push_cast; ring⟩

@[simp, reassoc] theorem s_comp_s (n : ℕ) : (s n).hom ≫ (s n).hom = 𝟙 (mk n) := by
  rw [s_hom_eq_inv]; ext <;> simp

@[reassoc] theorem s_comp_τ (n : ℕ) : (s n).hom ≫ (τ n).hom = (τ n).inv ≫ (s n).hom := by
  rw [s_hom_eq_inv]; ext <;> simp

theorem aut_τ_zpow_eq_τPow (n : ℕ) (k : ℤ) : ((Aut.of (τ n)) ^ k).asIso = τPow n k := by
  induction k using Int.induction_on with
  | zero => apply Iso.ext; ext <;> simp
  | succ a ih =>
    have hrf : ((Aut.of (τ n) ^ a).asIso.hom).reflect = false := by
      rw [← zpow_natCast, ih]; rfl
    rw [zpow_add, zpow_one, Aut.mul_asIso]; apply Iso.ext; ext
    · simp [hrf]
    · simp only [Iso.trans_hom, comp_cyclic, τ_hom_cyclic, CyclicCategory.τ_def]
      rw [ih]; simp [add_comm]
  | pred a ih =>
    apply Iso.ext; apply (cancel_mono (τ n).hom).mp
    have hmul := congrArg (fun u : Aut (mk n) ↦ u.asIso.hom)
      (zpow_add (Aut.of (τ n)) 1 (-(a : ℤ) - 1))
    have h1 : ((Aut.of (τ n)) ^ (-(a : ℤ) - 1)).asIso.hom ≫ (τ n).hom =
        ((Aut.of (τ n)) ^ (-(a : ℤ))).asIso.hom := by
      simpa [Aut.mul_asIso, show (1 : ℤ) + (-(a : ℤ) - 1) = -(a : ℤ) by ring] using hmul.symm
    rw [h1, ih]; ext
    · simp
    · simp only [comp_cyclic, τ_hom_reflect, Bool.false_eq_true, ↓reduceIte, τ_hom_cyclic,
        τPow_hom_cyclic, CyclicCategory.τ_def]
      rw [CyclicCategory.τPow_hom_comp, show -(a : ℤ) - 1 + 1 = -(a : ℤ) by ring]

@[simp] theorem aut_τ_pow_succ (n : ℕ) : (Aut.of (τ n)) ^ (n + 1) = 1 := by
  ext1; rw [← zpow_natCast, aut_τ_zpow_eq_τPow]; simp

@[simp] theorem orderOf_aut_τ (n : ℕ) : orderOf (Aut.of (τ n)) = n + 1 := by
  rw [orderOf_eq_iff (Nat.succ_pos n)]
  refine ⟨aut_τ_pow_succ n, fun m hm hm0 hpow ↦ ?_⟩
  have h1 : (Aut.of (CyclicCategory.τ n)) ^ m = 1 := by
    apply Aut.ext; apply Iso.ext; rw [← zpow_natCast, CyclicCategory.aut_τ_zpow_eq_τPow]
    have h2 := congrArg (fun u : Aut (mk n) ↦ u.asIso.hom.cyclic) hpow
    rw [← zpow_natCast, aut_τ_zpow_eq_τPow] at h2; exact h2
  have hord := orderOf_dvd_of_pow_eq_one h1; rw [CyclicCategory.orderOf_aut_τ] at hord
  exact absurd (Nat.le_of_dvd hm0 hord) (not_le_of_gt hm)

/-! #### Unique Factorization (`ΔD = Δ ∘ D`) and `Aut (mk n) ≃* DihedralGroup (n + 1)` -/

/-- Dihedral group element extracted from `f : mk n ⟶ mk m`. -/
def dihedralPart {n m : ℕ} (f : mk n ⟶ mk m) : DihedralGroup (n + 1) :=
  if f.reflect then DihedralGroup.sr (-CyclicCategory.cyclicShift f.cyclic)
  else DihedralGroup.r (CyclicCategory.cyclicShift f.cyclic)

/-- Simplex morphism extracted from `f : mk n ⟶ mk m`. -/
def simplexPart {n m : ℕ} (f : mk n ⟶ mk m) : ⦋n⦌ ⟶ ⦋m⦌ := CyclicCategory.simplexPart f.cyclic

/-- Canonical isomorphism `dihedralIso n g : mk n ≅ mk n` realizing `g : DihedralGroup (n + 1)`. -/
@[expose] def dihedralIso (n : ℕ) : DihedralGroup (n + 1) → (mk n ≅ mk n)
  | .r i => τZMod n i
  | .sr i => r n ≪≫ τZMod n (-i)

@[simp] theorem dihedralIso_r_reflect (n : ℕ) (i : ZMod (n + 1)) :
    (dihedralIso n (.r i)).hom.reflect = false := (rfl)

@[simp] theorem dihedralIso_r_cyclic (n : ℕ) (i : ZMod (n + 1)) :
    (dihedralIso n (.r i)).hom.cyclic = (CyclicCategory.τZMod n i).hom := (rfl)

@[simp] theorem dihedralIso_sr_reflect (n : ℕ) (i : ZMod (n + 1)) :
    (dihedralIso n (.sr i)).hom.reflect = true := by simp [dihedralIso]

@[simp] theorem dihedralIso_sr_cyclic (n : ℕ) (i : ZMod (n + 1)) :
    (dihedralIso n (.sr i)).hom.cyclic = (CyclicCategory.τZMod n (-i)).hom := by
  simp [dihedralIso]

theorem eq_dihedralIso_comp_toDihedral {n m : ℕ} (f : mk n ⟶ mk m) :
    f = (dihedralIso n (dihedralPart f)).hom ≫ toDihedral.map (simplexPart f) := by
  change f = (dihedralIso n (dihedralPart f)).hom ≫ ofSimplexHom (simplexPart f)
  cases f with | mk ε c =>
  have hc : c = (CyclicCategory.τZMod n (CyclicCategory.cyclicShift c)).hom ≫
      CyclicCategory.ofSimplexHom (CyclicCategory.simplexPart c) :=
    CyclicCategory.eq_τZMod_comp_toCyclic c
  cases ε <;> ext <;> simp [dihedralPart]
  · simpa [simplexPart] using hc
  · simpa [simplexPart] using hc

@[simp, grind =] theorem dihedralPart_dihedralIso_comp_toDihedral {n m : ℕ}
    (g : DihedralGroup (n + 1)) (φ : ⦋n⦌ ⟶ ⦋m⦌) :
    dihedralPart ((dihedralIso n g).hom ≫ toDihedral.map φ) = g := by
  change dihedralPart ((dihedralIso n g).hom ≫ ofSimplexHom φ) = g
  cases g with
  | r i =>
    simp only [dihedralPart, comp_reflect, dihedralIso_r_reflect, ofSimplexHom_reflect,
      Bool.xor_false, Bool.false_eq_true, ↓reduceIte, comp_cyclic, dihedralIso_r_cyclic,
      ofSimplexHom_cyclic, DihedralGroup.r.injEq]
    exact CyclicCategory.cyclicShift_τZMod_comp_toCyclic _ φ
  | sr i =>
    simp only [dihedralPart, comp_reflect, dihedralIso_sr_reflect, ofSimplexHom_reflect,
      Bool.xor_false, ↓reduceIte, comp_cyclic, dihedralIso_sr_cyclic, ofSimplexHom_cyclic,
      DihedralGroup.sr.injEq]
    change -CyclicCategory.cyclicShift ((CyclicCategory.τZMod n _).hom ≫
        CyclicCategory.toCyclic.map φ) = _
    rw [CyclicCategory.cyclicShift_τZMod_comp_toCyclic, neg_neg]

@[simp, grind =] theorem simplexPart_dihedralIso_comp_toDihedral {n m : ℕ}
    (g : DihedralGroup (n + 1)) (φ : ⦋n⦌ ⟶ ⦋m⦌) :
    simplexPart ((dihedralIso n g).hom ≫ toDihedral.map φ) = φ := by
  change simplexPart ((dihedralIso n g).hom ≫ ofSimplexHom φ) = φ
  cases g with
  | r i =>
    simp only [simplexPart, comp_cyclic, ofSimplexHom_reflect, Bool.false_eq_true, ↓reduceIte,
      dihedralIso_r_cyclic, ofSimplexHom_cyclic]
    exact CyclicCategory.simplexPart_τZMod_comp_toCyclic _ φ
  | sr i =>
    simp only [simplexPart, comp_cyclic, ofSimplexHom_reflect, Bool.false_eq_true, ↓reduceIte,
      dihedralIso_sr_cyclic, ofSimplexHom_cyclic]
    exact CyclicCategory.simplexPart_τZMod_comp_toCyclic _ φ

/-- Canonical equivalence `(mk n ⟶ mk m) ≃ DihedralGroup (n + 1) × (⦋n⦌ ⟶ ⦋m⦌)`. -/
def homEquiv (n m : ℕ) : (mk n ⟶ mk m) ≃ DihedralGroup (n + 1) × (⦋n⦌ ⟶ ⦋m⦌) where
  toFun f := (dihedralPart f, simplexPart f)
  invFun p := (dihedralIso n p.1).hom ≫ toDihedral.map p.2
  left_inv f := (eq_dihedralIso_comp_toDihedral f).symm
  right_inv p := Prod.ext (dihedralPart_dihedralIso_comp_toDihedral p.1 p.2)
    (simplexPart_dihedralIso_comp_toDihedral p.1 p.2)

/-- **Unique Factorization Theorem (`ΔD = Δ ∘ D`)**. -/
theorem existsUnique_dihedral_comp_toDihedral {n m : ℕ} (f : mk n ⟶ mk m) :
    ∃! p : DihedralGroup (n + 1) × (⦋n⦌ ⟶ ⦋m⦌),
      f = (dihedralIso n p.1).hom ≫ toDihedral.map p.2 :=
  ⟨homEquiv n m f, eq_dihedralIso_comp_toDihedral f, fun p hp ↦ by
    rw [hp]; exact ((homEquiv n m).apply_symm_apply p).symm⟩

private lemma simplexPart_eq_id_of_aut {n : ℕ} (e : Aut (mk n)) :
    simplexPart e.asIso.hom = 𝟙 ⦋n⦌ := by
  have hc := congrArg Hom.cyclic e.asIso.hom_inv_id
  simp only [comp_cyclic, id_cyclic] at hc
  have hsp := CyclicCategory.simplexPart_eq_id_of_splitMono hc
  cases hinv : e.asIso.inv.reflect
  · simp only [hinv] at hsp; exact hsp
  · simp only [hinv, ↓reduceIte, CyclicCategory.simplexPart_conjRev] at hsp
    have hrev := congrArg SimplexCategory.rev.map hsp
    simpa [simplexPart] using hrev

private lemma aut_closure_eq_top (n : ℕ) :
    Subgroup.closure ({Aut.of (r n), Aut.of (r n) * Aut.of (τ n)} : Set (Aut (mk n))) = ⊤ := by
  let s₀ : Aut (mk n) := Aut.of (r n)
  let t₀ : Aut (mk n) := s₀ * Aut.of (τ n)
  have ht : Aut.of (τ n) ∈ Subgroup.closure ({s₀, t₀} : Set (Aut (mk n))) := by
    have hmul : s₀ * t₀ = Aut.of (τ n) := by
      apply Aut.ext; apply Iso.ext; ext <;> simp [s₀, t₀, Aut.mul_asIso]
    rw [← hmul]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))
  have hs : s₀ ∈ Subgroup.closure ({s₀, t₀} : Set (Aut (mk n))) :=
    Subgroup.subset_closure (by simp)
  rw [eq_top_iff]; intro e _
  have hsp := simplexPart_eq_id_of_aut e
  have heq : e.asIso.hom = (dihedralIso n (dihedralPart e.asIso.hom)).hom := by
    have h1 : e.asIso.hom = (dihedralIso n (dihedralPart e.asIso.hom)).hom ≫
        ofSimplexHom (simplexPart e.asIso.hom) := eq_dihedralIso_comp_toDihedral e.asIso.hom
    rw [hsp, ofSimplexHom_id, Category.comp_id] at h1; exact h1
  cases hg : dihedralPart e.asIso.hom with
  | r i =>
    have he : e = (Aut.of (τ n)) ^ (ZMod.cast i : ℤ) := by
      apply Aut.ext; apply Iso.ext; rw [aut_τ_zpow_eq_τPow, heq, hg]
      ext <;> simp [← CyclicCategory.τZMod_def]
    rw [he]; exact Subgroup.zpow_mem _ ht _
  | sr i =>
    have he : e = s₀ * (Aut.of (τ n)) ^ (ZMod.cast i : ℤ) := by
      apply Aut.ext; apply Iso.ext; rw [Aut.mul_asIso, aut_τ_zpow_eq_τPow, heq, hg]
      ext
      · simp [s₀]
      · simp only [Iso.trans_hom, comp_cyclic, dihedralIso_sr_cyclic, s₀,
          τPow_hom_cyclic, r_hom_reflect, ↓reduceIte, r_hom_cyclic, Category.comp_id,
          CyclicCategory.conjRev_τPow_hom]
        rw [← CyclicCategory.τZMod_intCast]; simp [Int.cast_neg]
    rw [he]; exact Subgroup.mul_mem _ hs (Subgroup.zpow_mem _ ht _)

private noncomputable def autMulEquivInv (n : ℕ) : DihedralGroup (n + 1) ≃* Aut (mk n) :=
  TauCeti.dihedralGroupMulEquiv
    (s := Aut.of (r n)) (t := Aut.of (r n) * Aut.of (τ n))
    (by apply Aut.ext; apply Iso.ext; ext <;> simp [Aut.mul_asIso])
    (by apply Aut.ext; apply Iso.ext; ext <;> simp [Aut.mul_asIso])
    (fun h ↦ by have hr := congrArg (fun u : Aut (mk n) ↦ u.asIso.hom.reflect) h; simp at hr)
    (fun h ↦ by
      have hr := congrArg (fun u : Aut (mk n) ↦ u.asIso.hom.reflect) h
      simp [Aut.mul_asIso] at hr)
    (by
      have hst : Aut.of (r n) * (Aut.of (r n) * Aut.of (τ n)) = Aut.of (τ n) := by
        apply Aut.ext; apply Iso.ext; ext <;> simp [Aut.mul_asIso]
      rw [hst, orderOf_aut_τ])
    (aut_closure_eq_top n)

/-- Group isomorphism `Aut (mk n) ≃* DihedralGroup (n + 1)` via `TauCeti.dihedralGroupMulEquiv`. -/
noncomputable def autMulEquiv (n : ℕ) : Aut (mk n) ≃* DihedralGroup (n + 1) :=
  (autMulEquivInv n).symm

@[simp] theorem autMulEquiv_τ (n : ℕ) :
    autMulEquiv n (Aut.of (τ n)) = DihedralGroup.r 1 := by
  apply (autMulEquivInv n).injective
  have hL : autMulEquivInv n (autMulEquiv n (Aut.of (τ n))) = Aut.of (τ n) :=
    (autMulEquivInv n).apply_symm_apply _
  rw [hL, autMulEquivInv, TauCeti.dihedralGroupMulEquiv_apply, TauCeti.dihedralHom_r]
  have hst : Aut.of (r n) * (Aut.of (r n) * Aut.of (τ n)) = Aut.of (τ n) := by
    apply Aut.ext; apply Iso.ext; ext <;> simp [Aut.mul_asIso]
  rw [hst]; apply Aut.ext; apply Iso.ext; rw [aut_τ_zpow_eq_τPow]
  ext <;> simp [← CyclicCategory.τZMod_def]

@[simp] theorem autMulEquiv_r (n : ℕ) :
    autMulEquiv n (Aut.of (r n)) = DihedralGroup.sr 0 := by
  apply (autMulEquivInv n).injective
  have hL : autMulEquivInv n (autMulEquiv n (Aut.of (r n))) = Aut.of (r n) :=
    (autMulEquivInv n).apply_symm_apply _
  rw [hL, autMulEquivInv, TauCeti.dihedralGroupMulEquiv_apply, TauCeti.dihedralHom_sr]; simp

/-! #### Dunn's Dihedral Duality `DihedralCategory ≌ DihedralCategoryᵒᵖ` -/

/-- Contravariant Dunn duality map on morphisms `n ⟶ m` in `DihedralCategory`. -/
def dualHom {n m : DihedralCategory} (f : n ⟶ m) : m ⟶ n :=
  ⟨f.reflect,
   if f.reflect then
     (CyclicCategory.τ m.len).inv ≫ CyclicCategory.dualHom (CyclicCategory.conjRev f.cyclic)
   else CyclicCategory.dualHom f.cyclic⟩

/-- Inverse Dunn duality map on morphisms `m ⟶ n` in `DihedralCategory`. -/
def dualInvHom {n m : DihedralCategory} (h : m ⟶ n) : n ⟶ m :=
  ⟨h.reflect,
   if h.reflect then
     CyclicCategory.conjRev (CyclicCategory.dualInvHom ((CyclicCategory.τ m.len).hom ≫ h.cyclic))
   else CyclicCategory.dualInvHom h.cyclic⟩

@[simp] theorem dualHom_id (n : DihedralCategory) : dualHom (𝟙 n) = 𝟙 n := by
  ext <;> simp [dualHom]

@[simp] theorem dualHom_comp {n m k : DihedralCategory} (f : n ⟶ m) (g : m ⟶ k) :
    dualHom (f ≫ g) = dualHom g ≫ dualHom f := by
  cases f with | mk ε₁ c₁ => cases g with | mk ε₂ c₂ =>
  cases ε₁
  · cases ε₂ <;> apply Hom.ext <;> simp [dualHom]
  · cases ε₂
    · apply Hom.ext
      · simp [dualHom]
      · simp only [dualHom, comp_reflect, Bool.true_xor, Bool.not_false, ↓reduceIte, comp_cyclic,
          Bool.false_eq_true, CyclicCategory.conjRev_comp, CyclicCategory.dualHom_comp]
        rw [← Category.assoc, ← CyclicCategory.conjRev_dualHom_comp_τ_inv c₂, Category.assoc]
    · apply Hom.ext
      · simp [dualHom]
      · simp only [dualHom, comp_reflect, Bool.true_xor, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, comp_cyclic, CyclicCategory.conjRev_comp, CyclicCategory.dualHom_comp,
          Category.assoc]
        rw [CyclicCategory.conjRev_dualHom_conjRev]
        simp [Category.assoc]

@[simp] theorem dualInvHom_dualHom {n m : DihedralCategory} (f : n ⟶ m) :
    dualInvHom (dualHom f) = f := by
  cases f with | mk ε c => cases ε <;> apply Hom.ext <;> simp [dualHom, dualInvHom]

@[simp] theorem dualHom_dualInvHom {n m : DihedralCategory} (h : m ⟶ n) :
    dualHom (dualInvHom h) = h := by
  cases h with | mk ε c => cases ε <;> apply Hom.ext <;> simp [dualHom, dualInvHom]

@[simp] theorem dualInvHom_id (n : DihedralCategory) : dualInvHom (𝟙 n) = 𝟙 n := by
  have h := dualInvHom_dualHom (𝟙 n); rwa [dualHom_id] at h

@[simp] theorem dualInvHom_comp {n m k : DihedralCategory} (f : m ⟶ n) (g : k ⟶ m) :
    dualInvHom (g ≫ f) = dualInvHom f ≫ dualInvHom g := by
  have h : dualHom (dualInvHom f ≫ dualInvHom g) = g ≫ f := by simp
  rw [← h, dualInvHom_dualHom]

/-- Dunn's dihedral self-duality functor `DihedralCategory ⥤ DihedralCategoryᵒᵖ`. -/
@[expose] def dual : DihedralCategory ⥤ DihedralCategoryᵒᵖ where
  obj x := op x; map f := (dualHom f).op
  map_id _ := by simp
  map_comp _ _ := by simp

/-- Quasi-inverse `DihedralCategoryᵒᵖ ⥤ DihedralCategory` via `dualInvHom`. -/
@[expose] def dualInv : DihedralCategoryᵒᵖ ⥤ DihedralCategory where
  obj x := x.unop; map f := dualInvHom f.unop
  map_id _ := by simp
  map_comp _ _ := by simp

@[simp, grind =] theorem dual_obj (x : DihedralCategory) : dual.obj x = op x := (rfl)

@[simp, grind =] theorem dual_map {n m : DihedralCategory} (f : n ⟶ m) :
    dual.map f = (dualHom f).op := (rfl)

@[simp, grind =] theorem dualInv_obj (x : DihedralCategoryᵒᵖ) : dualInv.obj x = x.unop := (rfl)

@[simp, grind =] theorem dualInv_map {n m : DihedralCategoryᵒᵖ} (f : n ⟶ m) :
    dualInv.map f = dualInvHom f.unop := (rfl)

/-- **Dunn's Dihedral Self-Duality Equivalence** `DihedralCategory ≌ DihedralCategoryᵒᵖ`. -/
@[expose] def dualEquiv : DihedralCategory ≌ DihedralCategoryᵒᵖ where
  functor := dual; inverse := dualInv
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    change f ≫ 𝟙 _ = 𝟙 _ ≫ dualInvHom (dualHom f)
    rw [Category.comp_id, Category.id_comp, dualInvHom_dualHom]
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ Quiver.Hom.unop_inj (by
    change 𝟙 _ ≫ dualHom (dualInvHom f.unop) = f.unop ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, dualHom_dualInvHom])
  functor_unitIso_comp X := Quiver.Hom.unop_inj (by
    change 𝟙 X ≫ dualHom (𝟙 X) = 𝟙 X; rw [Category.id_comp, dualHom_id])

instance instIsEquivalenceDual : dual.IsEquivalence := dualEquiv.isEquivalence_functor

instance instIsEquivalenceDualInv : dualInv.IsEquivalence := dualEquiv.isEquivalence_inverse

@[simp] theorem dualHom_δ_castSucc {n : ℕ} (i : Fin (n + 1)) : dualHom (δ i.castSucc) = σ i := by
  ext <;> simp [dualHom]

theorem dualHom_δ_last (n : ℕ) :
    dualHom (δ (Fin.last (n + 1))) = (τ (n + 1)).inv ≫ σ (0 : Fin (n + 1)) := by
  ext <;> simp [dualHom, CyclicCategory.dualHom_δ_last]

@[simp] theorem dualHom_σ {n : ℕ} (i : Fin (n + 1)) : dualHom (σ i) = δ i.succ := by
  ext <;> simp [dualHom]

@[simp] theorem dualHom_τ_hom (n : ℕ) : dualHom (τ n).hom = (τ n).inv := by
  ext <;> simp [dualHom]

@[simp] theorem dualHom_τ_inv (n : ℕ) : dualHom (τ n).inv = (τ n).hom := by
  ext <;> simp [dualHom]

@[simp] theorem dualHom_r (n : ℕ) : dualHom (r n).hom = (τPow n (-n)).hom ≫ (r n).hom := by
  ext
  · simp [dualHom]
  · simp only [dualHom, r_hom_reflect, ↓reduceIte, r_hom_cyclic, CyclicCategory.conjRev_id,
      CyclicCategory.dualHom_id, Category.comp_id, comp_cyclic, τPow_hom_cyclic,
      CyclicCategory.conjRev_τPow_hom, neg_neg]
    change (CyclicCategory.τPow n (-1)).hom = (CyclicCategory.τPow n n).hom
    apply CyclicCategory.τPow_hom_eq_of_modeq; rw [Int.modEq_iff_dvd]; exact ⟨1, by push_cast; ring⟩

theorem dual_map_δ_castSucc {n : ℕ} (i : Fin (n + 1)) :
    dual.map (δ i.castSucc) = (σ i).op := congrArg Quiver.Hom.op (dualHom_δ_castSucc i)

theorem dual_map_δ_last (n : ℕ) :
    dual.map (δ (Fin.last (n + 1))) = ((τ (n + 1)).inv ≫ σ (0 : Fin (n + 1))).op :=
  congrArg Quiver.Hom.op (dualHom_δ_last n)

theorem dual_map_σ {n : ℕ} (i : Fin (n + 1)) : dual.map (σ i) = (δ i.succ).op :=
  congrArg Quiver.Hom.op (dualHom_σ i)

theorem dual_map_τ_hom (n : ℕ) : dual.map (τ n).hom = (τ n).inv.op :=
  congrArg Quiver.Hom.op (dualHom_τ_hom n)

theorem dual_map_τ_inv (n : ℕ) : dual.map (τ n).inv = (τ n).hom.op :=
  congrArg Quiver.Hom.op (dualHom_τ_inv n)

theorem dual_map_r (n : ℕ) : dual.map (r n).hom = ((τPow n (-n)).hom ≫ (r n).hom).op :=
  congrArg Quiver.Hom.op (dualHom_r n)

/-- Explicit vertex action `l ↦ -l mod (n + 1)` of `dual.map (r n).hom` on `Fin (n + 1)`:
fixes `0` and swaps `i ↔ n + 1 - i` for `i > 0`. -/
def dunnREval (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(n + 1 - i.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

@[simp] theorem dunnREval_zero (n : ℕ) : dunnREval n 0 = 0 := by ext; simp [dunnREval]

theorem dunnREval_of_pos {n : ℕ} {i : Fin (n + 1)} (hi : 0 < i.val) :
    (dunnREval n i).val = n + 1 - i.val := by
  simp [dunnREval, Nat.mod_eq_of_lt (show n + 1 - i.val < n + 1 by omega)]

@[simp] theorem dunnREval_dunnREval (n : ℕ) (i : Fin (n + 1)) :
    dunnREval n (dunnREval n i) = i := by
  by_cases hi : i.val = 0
  · have h0 : i = 0 := Fin.ext hi; subst h0; simp
  · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi; have h1 := dunnREval_of_pos hpos
    have hpos' : 0 < (dunnREval n i).val := by rw [h1]; have := i.isLt; omega
    ext; rw [dunnREval_of_pos hpos', h1]; have := i.isLt; omega

/-- `dual.map (r n).hom` acts on `Fin (n + 1)` as `i ↦ -i mod (n + 1) = dunnREval n i`, and its
cyclic shift component is `-1 : ZMod (n + 1)`. -/
theorem dunn_r_eval (n : ℕ) (i : Fin (n + 1)) :
    ((-(i.val : ℤ)) % (n + 1 : ℤ)) = ((dunnREval n i).val : ℤ) ∧
      CyclicCategory.cyclicShift (dualHom (r n).hom).cyclic = (-1 : ZMod (n + 1)) := by
  constructor
  · by_cases hi : i.val = 0
    · have h0 : i = 0 := Fin.ext hi; subst h0; simp
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi; rw [dunnREval_of_pos hpos]
      have h1 : 0 ≤ ((n + 1 - i.val : ℕ) : ℤ) := Int.natCast_nonneg _
      have h2 : ((n + 1 - i.val : ℕ) : ℤ) < (n + 1 : ℤ) := by
        have := i.isLt; exact_mod_cast (show n + 1 - i.val < n + 1 by omega)
      have heq : -(i.val : ℤ) = ((n + 1 - i.val : ℕ) : ℤ) + (-1 : ℤ) * (n + 1 : ℤ) := by
        have := i.isLt; omega
      rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h1 h2]
  · simp [dualHom]

theorem r_hom_ne_id (n : ℕ) : (r n).hom ≠ 𝟙 (mk n) := fun h ↦ by
  have hr := congrArg Hom.reflect h; simp at hr

theorem τ_hom_ne_id {n : ℕ} (hn : 1 ≤ n) : (τ n).hom ≠ 𝟙 (mk n) := fun h ↦ by
  have hc := congrArg Hom.cyclic h; exact CyclicCategory.τ_hom_ne_id hn hc

instance instNontrivialAut (n : ℕ) : Nontrivial (Aut (mk n)) :=
  ⟨⟨Aut.of (r n), 1, fun h ↦ r_hom_ne_id n (congrArg (fun u : Aut (mk n) ↦ u.asIso.hom) h)⟩⟩

theorem dualInv_map_dual_map {n m : DihedralCategory} (f : n ⟶ m) :
    dualInv.map (dual.map f) = f := dualInvHom_dualHom f

theorem dualHom_dualHom {n m : DihedralCategory} (f : n ⟶ m) :
    dualHom (dualHom f) = (τ n.len).hom ≫ f ≫ (τ m.len).inv := by
  cases f with | mk ε c =>
  cases ε
  · apply Hom.ext <;> simp [dualHom, CyclicCategory.dualHom_dualHom]
  · apply Hom.ext
    · simp [dualHom]
    · simp only [dualHom, ↓reduceIte, CyclicCategory.conjRev_comp,
        CyclicCategory.conjRev_τ_inv, CyclicCategory.dualHom_comp, CyclicCategory.dualHom_τ_hom,
        comp_cyclic, τ_inv_reflect, Bool.false_eq_true, τ_hom_cyclic, τ_inv_cyclic]
      rw [CyclicCategory.conjRev_dualHom_conjRev]
      simp [CyclicCategory.dualHom_dualHom]

end DihedralCategory

end CategoryTheory
