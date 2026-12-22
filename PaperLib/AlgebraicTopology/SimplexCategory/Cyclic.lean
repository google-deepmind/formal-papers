/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import PaperLib.AlgebraicTopology.SimplexCategory.ParacyclicDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connes' Cyclic Category, Connes Self-Duality, and Order Reversal

This file constructs Connes' cyclic category `CyclicCategory` (`ΔC`) as the period-shift quotient
of `ParacyclicCategory` (`Λ_∞`), together with its canonical inclusion
`toCyclic : SimplexCategory ⥤ CyclicCategory`, unique shift-simplex factorization (`ΔC = Δ ∘ C`),
automorphism group identification `Aut (mk n) ≃* Multiplicative (ZMod (n + 1))`, Connes
self-duality `CyclicCategory ≌ CyclicCategoryᵒᵖ`, and the covariant order-reversal involution
`conjRev` on paracyclic and cyclic morphisms.

## Main declarations

* `PaperLib.CategoryTheory.CyclicCategory`: Connes' cyclic category `ΔC`, quotient functor
  `paracyclicToCyclic`, faithful `toCyclic`, generators `δ`, `σ`, `τ`, unique factorization
  `existsUnique_factorization`, `autMulEquiv : Aut (mk n) ≃* Multiplicative (ZMod (n + 1))`, and
  Connes self-duality `dualEquiv : CyclicCategory ≌ CyclicCategoryᵒᵖ`.
* `PaperLib.CategoryTheory.ParacyclicCategory.conjRev`,
  `PaperLib.CategoryTheory.CyclicCategory.conjRev`: covariant order-reversal involution
  `l ↦ m - f (n - l)` with `dualHom (conjRev f) y = -dualHom f (-y)`.

## References

* A. Connes, *Cohomologie cyclique et foncteurs $\mathrm{Ext}^n$*, C. R. Acad. Sci. Paris
  Sér. I Math. 296 (1983), 953–958.
* E. Getzler and J. D. S. Jones, *The cyclic homology of crossed product algebras*,
  J. Reine Angew. Math. 445 (1993), 161–174.
* J.-L. Loday, *Cyclic Homology*, 2nd ed., Grundlehren der mathematischen Wissenschaften 301,
  Springer, 1998, ISBN 978-3-540-63074-6.
* Daniel Graves, *Pirashvili--Richter-type theorems for the reflexive and dihedral homology
  theories*, arXiv:2401.12884 (2024) (source licensed under CC BY 4.0).
-/

public section

open _root_.CategoryTheory Opposite Simplicial

namespace PaperLib.CategoryTheory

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

/-! ### 1. Connes' Cyclic Category `CyclicCategory` and Connes Duality -/

/-- Connes' cyclic category `ΔC`: skeletal objects `mk n` (`n : ℕ`) with morphisms defined as
period-shift equivalence classes of paracyclic morphisms. -/
@[ext] structure CyclicCategory : Type where
  /-- Constructor `ℕ → CyclicCategory`. -/
  mk ::
  /-- Combinatorial dimension of an object in `CyclicCategory`. -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace CyclicCategory

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := (rfl)

@[simp] theorem mk_len (x : CyclicCategory) : mk x.len = x := (rfl)

/-- Period-shift equivalence `f ~ g` iff `g l = f l + q * (m.len + 1)` for some `q : ℤ`. -/
@[expose] def periodShiftRel {n m : CyclicCategory}
    (f g : ParacyclicCategory.mk n.len ⟶ ParacyclicCategory.mk m.len) : Prop :=
  ∃ q : ℤ, ∀ l : ℤ, g l = f l + q * (m.len + 1 : ℤ)

theorem periodShiftRel_iff {n m : CyclicCategory}
    (f g : ParacyclicCategory.mk n.len ⟶ ParacyclicCategory.mk m.len) :
    periodShiftRel f g ↔ ∃ q : ℤ, ∀ l : ℤ, g l = f l + q * (m.len + 1 : ℤ) := Iff.rfl

/-- Setoid of period-shift equivalence on `ParacyclicCategory` morphisms. -/
@[expose] def periodShiftSetoid (n m : CyclicCategory) :
    Setoid (ParacyclicCategory.mk n.len ⟶ ParacyclicCategory.mk m.len) where
  r := periodShiftRel
  iseqv := ⟨fun _ ↦ ⟨0, fun _ ↦ by ring⟩, fun ⟨q, hq⟩ ↦ ⟨-q, fun l ↦ by rw [hq l]; ring⟩,
    fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ + q₂, fun l ↦ by rw [h₂ l, h₁ l]; ring⟩⟩

/-- Morphisms `n ⟶ m` in `CyclicCategory`. -/
@[expose] def Hom (n m : CyclicCategory) : Type := Quotient (periodShiftSetoid n m)

/-- Small category structure on `CyclicCategory` induced from `ParacyclicCategory`. -/
instance smallCategory : SmallCategory.{0} CyclicCategory where
  Hom n m := Hom n m
  id n := Quotient.mk (periodShiftSetoid n n) (𝟙 (ParacyclicCategory.mk n.len))
  comp := Quotient.map₂ (· ≫ ·) fun _ _ ⟨q₁, hq₁⟩ _ _ ⟨q₂, hq₂⟩ ↦ ⟨q₁ + q₂, fun l ↦ by
    simp only [ParacyclicCategory.comp_apply]
    rw [hq₁ l, hq₂, ParacyclicCategory.map_add_zsmul_period]; ring⟩
  id_comp f := Quotient.inductionOn f fun p ↦ congrArg (Quotient.mk _) (Category.id_comp p)
  comp_id f := Quotient.inductionOn f fun p ↦ congrArg (Quotient.mk _) (Category.comp_id p)
  assoc f g h := Quotient.inductionOn₃ f g h fun a b c ↦
    congrArg (Quotient.mk _) (Category.assoc a b c)

/-- Constructor mapping a paracyclic morphism to its equivalence class in `CyclicCategory`. -/
@[expose] def mkHom {n m : CyclicCategory}
    (f : ParacyclicCategory.mk n.len ⟶ ParacyclicCategory.mk m.len) : n ⟶ m :=
  Quotient.mk (periodShiftSetoid n m) f

@[simp] theorem mkHom_id (n : CyclicCategory) : mkHom (𝟙 (ParacyclicCategory.mk n.len)) = 𝟙 n :=
  (rfl)

@[simp] theorem mkHom_comp {n m k : CyclicCategory}
    (f : ParacyclicCategory.mk n.len ⟶ ParacyclicCategory.mk m.len)
    (g : ParacyclicCategory.mk m.len ⟶ ParacyclicCategory.mk k.len) :
    mkHom (f ≫ g) = mkHom f ≫ mkHom g := (rfl)

theorem mkHom_mk_comp {n m k : ℕ} (f : ParacyclicCategory.mk n ⟶ ParacyclicCategory.mk m)
    (g : ParacyclicCategory.mk m ⟶ ParacyclicCategory.mk k) :
    mkHom (n := mk n) (m := mk k) (f ≫ g) =
      mkHom (n := mk n) (m := mk m) f ≫ mkHom (n := mk m) (m := mk k) g := (rfl)

theorem mkHom_eq_iff {n m : CyclicCategory}
    (f g : ParacyclicCategory.mk n.len ⟶ ParacyclicCategory.mk m.len) :
    mkHom f = mkHom g ↔ periodShiftRel f g := Quotient.eq (r := periodShiftSetoid n m)

/-- Full quotient functor `ParacyclicCategory ⥤ CyclicCategory`. -/
@[expose] def paracyclicToCyclic : ParacyclicCategory ⥤ CyclicCategory where
  obj n := mk n.len; map f := mkHom f; map_id _ := rfl; map_comp _ _ := rfl

@[simp, grind =] theorem paracyclicToCyclic_obj (n : ParacyclicCategory) :
    paracyclicToCyclic.obj n = mk n.len := (rfl)

@[simp, grind =] theorem paracyclicToCyclic_map {n m : ParacyclicCategory} (f : n ⟶ m) :
    paracyclicToCyclic.map f = mkHom f := (rfl)

theorem paracyclicToCyclic_map_eq_iff {n m : ℕ}
    (f g : ParacyclicCategory.mk n ⟶ ParacyclicCategory.mk m) :
    paracyclicToCyclic.map f = paracyclicToCyclic.map g ↔ periodShiftRel f g := mkHom_eq_iff f g

instance instFullParacyclicToCyclic : paracyclicToCyclic.Full where
  map_surjective f := Quotient.inductionOn f fun p ↦ ⟨p, rfl⟩

/-- Lift of a simplex morphism `g : a ⟶ b` to `mk a.len ⟶ mk b.len` in `CyclicCategory`. -/
@[expose] def ofSimplexHom {a b : SimplexCategory} (g : a ⟶ b) : mk a.len ⟶ mk b.len :=
  mkHom (ParacyclicCategory.ofSimplexHom g)

@[simp] theorem ofSimplexHom_id (a : SimplexCategory) : ofSimplexHom (𝟙 a) = 𝟙 (mk a.len) := by
  rw [ofSimplexHom, ParacyclicCategory.ofSimplexHom_id]; rfl

@[simp] theorem ofSimplexHom_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    ofSimplexHom (f ≫ g) = ofSimplexHom f ≫ ofSimplexHom g := by
  rw [ofSimplexHom, ofSimplexHom, ofSimplexHom, ParacyclicCategory.ofSimplexHom_comp]; rfl

/-- Canonical faithful inclusion `SimplexCategory ⥤ CyclicCategory`. -/
@[expose] def toCyclic : SimplexCategory ⥤ CyclicCategory where
  obj a := mk a.len; map g := ofSimplexHom g; map_id := ofSimplexHom_id
  map_comp := ofSimplexHom_comp

@[simp, grind =] theorem toCyclic_obj (a : SimplexCategory) : toCyclic.obj a = mk a.len := (rfl)

theorem toCyclic_map_def {a b : SimplexCategory} (g : a ⟶ b) :
    (toCyclic.map g : mk a.len ⟶ mk b.len) = ofSimplexHom g := (rfl)

theorem toCyclic_map_id (n : ℕ) : toCyclic.map (𝟙 ⦋n⦌) = 𝟙 (mk n) := ofSimplexHom_id ⦋n⦌

theorem toCyclic_map_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    (toCyclic.map (f ≫ g) : mk a.len ⟶ mk c.len) = toCyclic.map f ≫ toCyclic.map g :=
  ofSimplexHom_comp f g

instance instFaithfulToCyclic : toCyclic.Faithful where
  map_injective {a b} f g h := by
    have h' : mkHom (n := mk a.len) (m := mk b.len) (ParacyclicCategory.ofSimplexHom f) =
        mkHom (n := mk a.len) (m := mk b.len) (ParacyclicCategory.ofSimplexHom g) := h
    rw [mkHom_eq_iff] at h'; obtain ⟨q, hq⟩ := h'; have h0 := hq (0 : ℤ)
    have hfa : 0 ≤ ParacyclicCategory.ofSimplexHom f 0 ∧
        ParacyclicCategory.ofSimplexHom f 0 < (b.len + 1 : ℤ) :=
      ParacyclicCategory.toParacyclic_map_apply_of_bounds f (r := 0) le_rfl (by positivity)
    have hga : 0 ≤ ParacyclicCategory.ofSimplexHom g 0 ∧
        ParacyclicCategory.ofSimplexHom g 0 < (b.len + 1 : ℤ) :=
      ParacyclicCategory.toParacyclic_map_apply_of_bounds g (r := 0) le_rfl (by positivity)
    have hq0 : q = 0 := by nlinarith
    subst hq0; apply ParacyclicCategory.toParacyclic.map_injective; ext l
    change ParacyclicCategory.ofSimplexHom f l = ParacyclicCategory.ofSimplexHom g l
    simpa only [zero_mul, add_zero] using (hq l).symm

/-- Coface morphism `mk n ⟶ mk (n + 1)` in `CyclicCategory`. -/
def δ {n : ℕ} (i : Fin (n + 2)) : mk n ⟶ mk (n + 1) := ofSimplexHom (SimplexCategory.δ i)

/-- Codegeneracy morphism `mk (n + 1) ⟶ mk n` in `CyclicCategory`. -/
def σ {n : ℕ} (i : Fin (n + 1)) : mk (n + 1) ⟶ mk n := ofSimplexHom (SimplexCategory.σ i)

theorem δ_def {n : ℕ} (i : Fin (n + 2)) : δ i = mkHom (ParacyclicCategory.δ i) := by
  rw [ParacyclicCategory.δ_def]; rfl

theorem σ_def {n : ℕ} (i : Fin (n + 1)) : σ i = mkHom (ParacyclicCategory.σ i) := by
  rw [ParacyclicCategory.σ_def]; rfl

@[grind =] theorem paracyclicToCyclic_map_δ {n : ℕ} (i : Fin (n + 2)) :
    paracyclicToCyclic.map (ParacyclicCategory.δ i) = δ i := (δ_def i).symm

@[grind =] theorem paracyclicToCyclic_map_σ {n : ℕ} (i : Fin (n + 1)) :
    paracyclicToCyclic.map (ParacyclicCategory.σ i) = σ i := (σ_def i).symm

@[simp, grind =] theorem toCyclic_map_δ {n : ℕ} (i : Fin (n + 2)) :
    toCyclic.map (SimplexCategory.δ i) = δ i := (rfl)

@[simp, grind =] theorem toCyclic_map_σ {n : ℕ} (i : Fin (n + 1)) :
    toCyclic.map (SimplexCategory.σ i) = σ i := (rfl)

/-- Integer power `τPow n k : mk n ≅ mk n` of the cyclic shift in `CyclicCategory`. -/
@[expose] def τPow (n : ℕ) (k : ℤ) : mk n ≅ mk n :=
  paracyclicToCyclic.mapIso (ParacyclicCategory.τPow n k)

theorem τPow_hom_def (n : ℕ) (k : ℤ) :
    (τPow n k).hom = mkHom (ParacyclicCategory.τPow n k).hom := (rfl)

theorem τPow_inv_def (n : ℕ) (k : ℤ) :
    (τPow n k).inv = mkHom (ParacyclicCategory.τPow n k).inv := (rfl)

@[simp] theorem τPow_zero (n : ℕ) : τPow n 0 = Iso.refl (mk n) := by
  ext; rw [τPow_hom_def, ParacyclicCategory.τPow_zero, Iso.refl_hom, mkHom_id]; rfl

@[simp] theorem τPow_symm (n : ℕ) (k : ℤ) : (τPow n k).symm = τPow n (-k) := by
  ext; rw [Iso.symm_hom, τPow_inv_def, τPow_hom_def, ← ParacyclicCategory.τPow_symm]; rfl

@[simp, reassoc] theorem τPow_hom_comp (n : ℕ) (a b : ℤ) :
    (τPow n a).hom ≫ (τPow n b).hom = (τPow n (a + b)).hom := by
  rw [τPow_hom_def, τPow_hom_def, ← mkHom_mk_comp, ParacyclicCategory.τPow_hom_comp]; rfl

@[simp] theorem τPow_period (n : ℕ) : τPow n (n + 1 : ℤ) = Iso.refl (mk n) := by
  ext; rw [τPow_hom_def, Iso.refl_hom, ← mkHom_id, mkHom_eq_iff]
  exact ⟨1, fun l ↦ by
    simp only [ParacyclicCategory.id_apply, ParacyclicCategory.τPow_hom_apply]; ring⟩

theorem τPow_hom_eq_of_modeq {n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (n + 1 : ℕ)]) :
    (τPow n a).hom = (τPow n b).hom := by
  rw [τPow_hom_def, τPow_hom_def, mkHom_eq_iff]; obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h
  refine ⟨-q, fun l ↦ ?_⟩; simp only [ParacyclicCategory.τPow_hom_apply]
  have hq' : b - a = (n + 1 : ℤ) * q := by exact_mod_cast hq
  linarith

/-- Fundamental cyclic shift automorphism `τ n : mk n ≅ mk n` in `CyclicCategory`. -/
@[expose] def τ (n : ℕ) : mk n ≅ mk n := τPow n 1

theorem τ_def (n : ℕ) : τ n = τPow n 1 := (rfl)

theorem τPow_one (n : ℕ) : τPow n 1 = τ n := (rfl)

theorem τ_hom_def (n : ℕ) : (τ n).hom = mkHom (ParacyclicCategory.τ n).hom := (rfl)

theorem τ_inv_def (n : ℕ) : (τ n).inv = mkHom (ParacyclicCategory.τ n).inv := (rfl)

theorem end_τ_pow_eq_τPow (n m : ℕ) : ((End.of (τ n).hom) ^ m).asHom = (τPow n m).hom := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, End.mul_asHom, ih, τ_def, τPow_hom_comp, add_comm, Nat.cast_add, Nat.cast_one]

theorem aut_τ_zpow_eq_τPow (n : ℕ) (k : ℤ) : ((Aut.of (τ n)) ^ k).asIso = τPow n k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ a ih =>
    rw [zpow_add, zpow_one, Aut.mul_asIso]
    ext; change (τ n).hom ≫ ((Aut.of (τ n) ^ (a : ℤ)).asIso).hom = (τPow n ((a : ℤ) + 1)).hom
    rw [ih, τ_def, τPow_hom_comp, add_comm]
  | pred a ih =>
    apply Iso.ext; apply (cancel_mono (τ n).hom).mp
    have hmul := congrArg (fun u : Aut (mk n) ↦ u.asIso.hom)
      (zpow_add (Aut.of (τ n)) 1 (-(a : ℤ) - 1))
    have h1 : ((Aut.of (τ n)) ^ (-(a : ℤ) - 1)).asIso.hom ≫ (τ n).hom =
        ((Aut.of (τ n)) ^ (-(a : ℤ))).asIso.hom := by
      simpa [Aut.mul_asIso, show (1 : ℤ) + (-(a : ℤ) - 1) = -(a : ℤ) by ring] using hmul.symm
    rw [h1, ih, τ_def, τPow_hom_comp, show -(a : ℤ) - 1 + 1 = -(a : ℤ) by ring]

/-- Cyclic order relation `(End.of (τ n).hom) ^ (n + 1) = 1`. -/
@[simp] theorem end_τ_pow_succ (n : ℕ) : (End.of (τ n).hom) ^ (n + 1) = 1 := by
  ext1; rw [end_τ_pow_eq_τPow, Nat.cast_add, Nat.cast_one, τPow_period, Iso.refl_hom]; rfl

@[simp] theorem aut_τ_pow_succ (n : ℕ) : (Aut.of (τ n)) ^ (n + 1) = 1 := by
  ext1; rw [← zpow_natCast, aut_τ_zpow_eq_τPow]; simp

/-- Canonical shift isomorphism indexed by `ZMod (n + 1)`. -/
@[expose] def τZMod (n : ℕ) (k : ZMod (n + 1)) : mk n ≅ mk n := τPow n (ZMod.cast k : ℤ)

theorem τZMod_def (n : ℕ) (k : ZMod (n + 1)) : τZMod n k = τPow n (ZMod.cast k : ℤ) := (rfl)

@[simp] theorem τZMod_zero (n : ℕ) : τZMod n 0 = Iso.refl (mk n) := by simp [τZMod_def]

@[simp] theorem τZMod_intCast (n : ℕ) (a : ℤ) : τZMod n (a : ZMod (n + 1)) = τPow n a := by
  apply Iso.ext; apply τPow_hom_eq_of_modeq
  rw [← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast]

@[simp] theorem τZMod_one (n : ℕ) : τZMod n 1 = τ n := by
  rw [τ_def]; simpa using τZMod_intCast n 1

@[simp, reassoc] theorem τZMod_hom_comp (n : ℕ) (a b : ZMod (n + 1)) :
    (τZMod n a).hom ≫ (τZMod n b).hom = (τZMod n (a + b)).hom := by
  rw [τZMod_def, τZMod_def, τPow_hom_comp]
  have hcast : ((ZMod.cast a + ZMod.cast b : ℤ) : ZMod (n + 1)) = a + b := by
    rw [Int.cast_add, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast]
  rw [← hcast, τZMod_intCast]

@[simp] theorem τZMod_symm (n : ℕ) (k : ZMod (n + 1)) : (τZMod n k).symm = τZMod n (-k) := by
  rw [τZMod_def, τPow_symm]
  have hcast : ((-(ZMod.cast k : ℤ) : ℤ) : ZMod (n + 1)) = -k := by
    rw [Int.cast_neg, ZMod.intCast_zmod_cast]
  rw [← hcast, τZMod_intCast]

/-! #### Cosimplicial and Cyclic Relations -/

@[reassoc] theorem δ_comp_δ {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) :
    δ i ≫ δ j.succ = δ j ≫ δ i.castSucc := by
  rw [δ_def, δ_def, δ_def, δ_def, ← mkHom_mk_comp, ← mkHom_mk_comp, ParacyclicCategory.δ_comp_δ H]

@[reassoc] theorem δ_comp_σ_of_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : i ≤ j.castSucc) :
    δ i.castSucc ≫ σ j.succ = σ j ≫ δ i := by
  rw [δ_def, σ_def, σ_def, δ_def, ← mkHom_mk_comp, ← mkHom_mk_comp,
    ParacyclicCategory.δ_comp_σ_of_le H]

@[simp, reassoc] theorem δ_comp_σ_self {n : ℕ} {i : Fin (n + 1)} :
    δ i.castSucc ≫ σ i = 𝟙 (mk n) := by
  rw [δ_def, σ_def, ← mkHom_mk_comp, ParacyclicCategory.δ_comp_σ_self]; rfl

@[simp, reassoc] theorem δ_comp_σ_succ {n : ℕ} {i : Fin (n + 1)} :
    δ i.succ ≫ σ i = 𝟙 (mk n) := by
  rw [δ_def, σ_def, ← mkHom_mk_comp, ParacyclicCategory.δ_comp_σ_succ]; rfl

@[reassoc] theorem δ_comp_σ_of_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : j.castSucc < i) :
    δ i.succ ≫ σ j.castSucc = σ j ≫ δ i := by
  rw [δ_def, σ_def, σ_def, δ_def, ← mkHom_mk_comp, ← mkHom_mk_comp,
    ParacyclicCategory.δ_comp_σ_of_gt H]

@[reassoc] theorem σ_comp_σ {n : ℕ} {i j : Fin (n + 1)} (H : i ≤ j) :
    σ i.castSucc ≫ σ j = σ j.succ ≫ σ i := by
  rw [σ_def, σ_def, σ_def, σ_def, ← mkHom_mk_comp, ← mkHom_mk_comp, ParacyclicCategory.σ_comp_σ H]

@[reassoc] theorem δ_succ_comp_τ {n : ℕ} (i : Fin (n + 1)) :
    δ i.succ ≫ (τ (n + 1)).hom = (τ n).hom ≫ δ i.castSucc := by
  rw [δ_def, τ_hom_def, τ_hom_def, δ_def, ← mkHom_mk_comp, ← mkHom_mk_comp,
    ParacyclicCategory.δ_succ_comp_τ i]

@[reassoc] theorem δ_comp_τ_of_pos {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i.val) :
    δ i ≫ (τ (n + 1)).hom = (τ n).hom ≫ δ (i.pred (Fin.pos_iff_ne_zero.mp hi)).castSucc := by
  rw [δ_def, τ_hom_def, τ_hom_def, δ_def, ← mkHom_mk_comp, ← mkHom_mk_comp,
    ParacyclicCategory.δ_comp_τ_of_pos i hi]

@[reassoc] theorem δ_zero_comp_τ (n : ℕ) :
    δ (0 : Fin (n + 2)) ≫ (τ (n + 1)).hom = δ (Fin.last (n + 1)) := by
  rw [δ_def, τ_hom_def, δ_def, ← mkHom_mk_comp, ParacyclicCategory.δ_zero_comp_τ n]

@[reassoc] theorem σ_succ_comp_τ {n : ℕ} (i : Fin n) :
    σ i.succ ≫ (τ n).hom = (τ (n + 1)).hom ≫ σ i.castSucc := by
  rw [σ_def, τ_hom_def, τ_hom_def, σ_def, ← mkHom_mk_comp, ← mkHom_mk_comp,
    ParacyclicCategory.σ_succ_comp_τ i]

@[reassoc] theorem σ_comp_τ_of_pos {n : ℕ} (i : Fin (n + 1)) (hi : 0 < i.val) :
    σ i ≫ (τ n).hom = (τ (n + 1)).hom ≫ σ (i.pred (Fin.pos_iff_ne_zero.mp hi)).castSucc := by
  rw [σ_def, τ_hom_def, τ_hom_def, σ_def, ← mkHom_mk_comp, ← mkHom_mk_comp,
    ParacyclicCategory.σ_comp_τ_of_pos i hi]

@[reassoc] theorem σ_zero_comp_τ (n : ℕ) :
    σ (0 : Fin (n + 1)) ≫ (τ n).hom = ((τ (n + 1)).hom ≫ (τ (n + 1)).hom) ≫ σ (Fin.last n) := by
  rw [σ_def, τ_hom_def, τ_hom_def, σ_def, ← mkHom_mk_comp, ← mkHom_mk_comp, ← mkHom_mk_comp,
    ParacyclicCategory.σ_zero_comp_τ n]

/-! #### Unique Factorization and Automorphisms in `CyclicCategory` -/

private lemma zeroThreshold_of_periodShiftRel {n m : ℕ}
    {f g : ParacyclicCategory.mk n ⟶ ParacyclicCategory.mk m}
    (h : periodShiftRel (n := mk n) (m := mk m) f g) :
    ∃ q : ℤ, ParacyclicCategory.zeroThreshold g =
      ParacyclicCategory.zeroThreshold f - q * (n + 1 : ℤ) := by
  obtain ⟨q, hq⟩ := h; refine ⟨q, ?_⟩
  rw [ParacyclicCategory.zeroThreshold_eq_iff]
  obtain ⟨hneg, hnonneg⟩ := ParacyclicCategory.zeroThreshold_spec f
  have hsub (x : ℤ) : g (x - q * (n + 1 : ℤ)) = f x := by
    rw [hq, show x - q * (n + 1 : ℤ) = x + (-q) * (n + 1 : ℤ) by ring,
      ParacyclicCategory.map_add_zsmul_period]; ring
  rw [show (ParacyclicCategory.zeroThreshold f - q * (n + 1 : ℤ)) - 1 =
      (ParacyclicCategory.zeroThreshold f - 1) - q * (n + 1 : ℤ) by ring, hsub, hsub]
  exact ⟨hneg, hnonneg⟩

private lemma simplexPart_of_periodShiftRel {n m : ℕ}
    {f g : ParacyclicCategory.mk n ⟶ ParacyclicCategory.mk m}
    (h : periodShiftRel (n := mk n) (m := mk m) f g) :
    ParacyclicCategory.simplexPart g = ParacyclicCategory.simplexPart f := by
  obtain ⟨q, hq⟩ := h; obtain ⟨q', hzt⟩ := zeroThreshold_of_periodShiftRel ⟨q, hq⟩
  have hshift (x : ℤ) : g (x - q' * (n + 1 : ℤ)) = f x + (q - q') * (m + 1 : ℤ) := by
    rw [hq, show x - q' * (n + 1 : ℤ) = x + (-q') * (n + 1 : ℤ) by ring,
      ParacyclicCategory.map_add_zsmul_period]; ring
  have h1 : g (ParacyclicCategory.zeroThreshold g - 1) =
      f (ParacyclicCategory.zeroThreshold f - 1) + (q - q') * (m + 1 : ℤ) := by
    rw [hzt, show ParacyclicCategory.zeroThreshold f - q' * (n + 1 : ℤ) - 1 =
      (ParacyclicCategory.zeroThreshold f - 1) - q' * (n + 1 : ℤ) by ring, hshift]
  have h2 : g (ParacyclicCategory.zeroThreshold g) =
      f (ParacyclicCategory.zeroThreshold f) + (q - q') * (m + 1 : ℤ) := by rw [hzt, hshift]
  have hneg := (ParacyclicCategory.zeroThreshold_spec g).1
  have hnonneg := (ParacyclicCategory.zeroThreshold_spec g).2
  have hfneg := (ParacyclicCategory.zeroThreshold_spec f).1
  have hfnonneg := (ParacyclicCategory.zeroThreshold_spec f).2
  have hdvd : q - q' = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : q - q' ≤ -1 := by omega
      have hmul : (q - q') * (m + 1 : ℤ) ≤ -(m + 1 : ℤ) := by nlinarith
      have hper := ParacyclicCategory.map_add_len_succ f (ParacyclicCategory.zeroThreshold f - 1)
      have hm : f (ParacyclicCategory.zeroThreshold f) ≤
          f (ParacyclicCategory.zeroThreshold f - 1 + (n + 1 : ℤ)) :=
        f.toOrderHom.monotone (by omega)
      rw [hper] at hm; linarith
    · have hge : 1 ≤ q - q' := by omega
      have hmul : (m + 1 : ℤ) ≤ (q - q') * (m + 1 : ℤ) := by nlinarith
      have hper := ParacyclicCategory.map_sub_len_succ f (ParacyclicCategory.zeroThreshold f)
      have hm : f (ParacyclicCategory.zeroThreshold f - (n + 1 : ℤ)) ≤
          f (ParacyclicCategory.zeroThreshold f - 1) := f.toOrderHom.monotone (by omega)
      rw [hper] at hm; linarith
  ext i : 3; apply Fin.ext; rw [← Int.ofNat_inj]
  have hcg := ParacyclicCategory.coe_simplexPart_apply g i
  have hcf := ParacyclicCategory.coe_simplexPart_apply f i
  have hqq : q = q' := sub_eq_zero.mp hdvd
  rw [hzt, show (i.val : ℤ) + (ParacyclicCategory.zeroThreshold f - q' * (n + 1 : ℤ)) =
    ((i.val : ℤ) + ParacyclicCategory.zeroThreshold f) - q' * (n + 1 : ℤ) by ring, hshift] at hcg
  subst hqq; linarith

/-- Canonical `ZMod (n + 1)` shift component of a cyclic morphism `mk n ⟶ mk m`. -/
def cyclicShift {n m : ℕ} (f : mk n ⟶ mk m) : ZMod (n + 1) :=
  Quotient.liftOn f (fun p ↦ (ParacyclicCategory.zeroThreshold p : ZMod (n + 1))) fun _ _ h ↦ by
    obtain ⟨q, hq⟩ := zeroThreshold_of_periodShiftRel h
    have hper : ((ParacyclicCategory.mk n).len + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) := by simp
    rw [hq, Int.cast_sub, Int.cast_mul, hper, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, sub_zero]

@[simp, grind =] theorem cyclicShift_mk {n m : ℕ}
    (p : ParacyclicCategory.mk n ⟶ ParacyclicCategory.mk m) :
    cyclicShift (mkHom (n := mk n) (m := mk m) p) =
      (ParacyclicCategory.zeroThreshold p : ZMod (n + 1)) := (rfl)

/-- Canonical simplex component `⦋n⦌ ⟶ ⦋m⦌` of a cyclic morphism `mk n ⟶ mk m`. -/
def simplexPart {n m : ℕ} (f : mk n ⟶ mk m) : ⦋n⦌ ⟶ ⦋m⦌ :=
  Quotient.liftOn f (fun p ↦ ParacyclicCategory.simplexPart p)
    fun _ _ h ↦ (simplexPart_of_periodShiftRel h).symm

@[simp, grind =] theorem simplexPart_mk {n m : ℕ}
    (p : ParacyclicCategory.mk n ⟶ ParacyclicCategory.mk m) :
    simplexPart (mkHom (n := mk n) (m := mk m) p) = ParacyclicCategory.simplexPart p := (rfl)

theorem eq_τZMod_comp_toCyclic {n m : ℕ} (f : mk n ⟶ mk m) :
    f = (τZMod n (cyclicShift f)).hom ≫ toCyclic.map (simplexPart f) := by
  refine Quotient.inductionOn f fun p ↦ ?_
  change mkHom (n := mk n) (m := mk m) p =
    (τZMod n (ParacyclicCategory.zeroThreshold p : ZMod (n + 1))).hom ≫
      ofSimplexHom (ParacyclicCategory.simplexPart p)
  rw [τZMod_intCast, τPow_hom_def, ofSimplexHom, ← mkHom_mk_comp]
  exact congrArg (mkHom (n := mk n) (m := mk m)) (ParacyclicCategory.eq_τPow_comp_ofSimplexHom p)

@[simp, grind =] theorem cyclicShift_τZMod_comp_toCyclic {n m : ℕ}
    (k : ZMod (n + 1)) (φ : ⦋n⦌ ⟶ ⦋m⦌) :
    cyclicShift ((τZMod n k).hom ≫ toCyclic.map φ) = k := by
  change cyclicShift ((τZMod n k).hom ≫ ofSimplexHom φ) = k
  rw [τZMod_def, τPow_hom_def, ofSimplexHom, ← mkHom_mk_comp, cyclicShift_mk,
    ParacyclicCategory.zeroThreshold_τPow_comp_ofSimplexHom, ZMod.intCast_zmod_cast]

@[simp, grind =] theorem simplexPart_τZMod_comp_toCyclic {n m : ℕ}
    (k : ZMod (n + 1)) (φ : ⦋n⦌ ⟶ ⦋m⦌) :
    simplexPart ((τZMod n k).hom ≫ toCyclic.map φ) = φ := by
  change simplexPart ((τZMod n k).hom ≫ ofSimplexHom φ) = φ
  rw [τZMod_def, τPow_hom_def, ofSimplexHom, ← mkHom_mk_comp, simplexPart_mk,
    ParacyclicCategory.simplexPart_τPow_comp_ofSimplexHom]

@[simp] theorem cyclicShift_τPow_hom (n : ℕ) (k : ℤ) :
    cyclicShift (τPow n k).hom = (k : ZMod (n + 1)) := by
  have h := cyclicShift_τZMod_comp_toCyclic (k : ZMod (n + 1)) (𝟙 ⦋n⦌)
  rwa [τZMod_intCast, toCyclic_map_id, Category.comp_id] at h

@[simp] theorem cyclicShift_τ_hom (n : ℕ) : cyclicShift (τ n).hom = 1 := by simp [τ_def]

@[simp] theorem cyclicShift_τ_inv (n : ℕ) : cyclicShift (τ n).inv = -1 := by
  simpa [τ_def, ← τPow_symm] using cyclicShift_τPow_hom n (-1)

/-- Canonical equivalence `(mk n ⟶ mk m) ≃ ZMod (n + 1) × (⦋n⦌ ⟶ ⦋m⦌)`. -/
def homEquiv (n m : ℕ) : (mk n ⟶ mk m) ≃ ZMod (n + 1) × (⦋n⦌ ⟶ ⦋m⦌) where
  toFun f := (cyclicShift f, simplexPart f)
  invFun p := (τZMod n p.1).hom ≫ toCyclic.map p.2
  left_inv f := (eq_τZMod_comp_toCyclic f).symm
  right_inv p := Prod.ext (cyclicShift_τZMod_comp_toCyclic p.1 p.2)
    (simplexPart_τZMod_comp_toCyclic p.1 p.2)

@[simp, grind =] theorem homEquiv_apply {n m : ℕ} (f : mk n ⟶ mk m) :
    homEquiv n m f = (cyclicShift f, simplexPart f) := (rfl)

@[simp, grind =] theorem homEquiv_symm_apply {n m : ℕ} (p : ZMod (n + 1) × (⦋n⦌ ⟶ ⦋m⦌)) :
    (homEquiv n m).symm p = (τZMod n p.1).hom ≫ toCyclic.map p.2 := (rfl)

instance instDecidableEqHom {n m : CyclicCategory} : DecidableEq (n ⟶ m) :=
  (homEquiv n.len m.len).decidableEq

/-- **Unique Factorization Theorem (`ΔC = Δ ∘ C`)**. -/
theorem existsUnique_factorization {n m : ℕ} (f : mk n ⟶ mk m) :
    ∃! p : ZMod (n + 1) × (⦋n⦌ ⟶ ⦋m⦌), f = (τZMod n p.1).hom ≫ toCyclic.map p.2 :=
  ⟨homEquiv n m f, eq_τZMod_comp_toCyclic f, fun p hp ↦ by
    rw [hp, ← homEquiv_symm_apply, (homEquiv n m).apply_symm_apply]⟩

private lemma eq_id_of_ofSimplexHom_splitMono {n : ℕ} {φ : ⦋n⦌ ⟶ ⦋n⦌} {d : mk n ⟶ mk n}
    (h : ofSimplexHom φ ≫ d = 𝟙 (mk n)) : φ = 𝟙 ⦋n⦌ := by
  refine Quotient.inductionOn d (fun g hg ↦ ?_) h
  change mkHom (n := mk n) (m := mk n) (ParacyclicCategory.ofSimplexHom φ ≫ g) =
    mkHom (n := mk n) (m := mk n) (𝟙 (ParacyclicCategory.mk n)) at hg
  rw [mkHom_eq_iff] at hg; obtain ⟨q, hq⟩ := hg
  have hinj : Function.Injective φ.toOrderHom := fun i j hij ↦ by
    have hi := hq (i.val : ℤ); have hj := hq (j.val : ℤ)
    have hid : ∀ x : ℤ, (𝟙 (ParacyclicCategory.mk n) :
        ParacyclicCategory.mk n ⟶ ParacyclicCategory.mk n) x = x := fun _ ↦ rfl
    have hcomp : ∀ x : ℤ, (ParacyclicCategory.ofSimplexHom φ ≫ g) x =
        g (ParacyclicCategory.ofSimplexHom φ x) := fun _ ↦ rfl
    rw [hid] at hi hj; rw [hcomp, ParacyclicCategory.ofSimplexHom_coe_fin] at hi hj; rw [hij] at hi
    exact Fin.ext (by exact_mod_cast (show (i.val : ℤ) = (j.val : ℤ) by linarith))
  ext1; exact OrderHom.ext _ _ (strictMono_fin_eq_id φ.toOrderHom
    fun _ _ hlt ↦ lt_of_le_of_ne (φ.toOrderHom.monotone hlt.le) fun heq ↦ hlt.ne (hinj heq))

lemma simplexPart_eq_id_of_splitMono {n : ℕ} {c d : mk n ⟶ mk n}
    (h : c ≫ d = 𝟙 (mk n)) : simplexPart c = 𝟙 ⦋n⦌ := by
  have hc : c = (τZMod n (cyclicShift c)).hom ≫ ofSimplexHom (simplexPart c) :=
    eq_τZMod_comp_toCyclic c
  rw [hc, Category.assoc] at h
  refine eq_id_of_ofSimplexHom_splitMono (d := d ≫ (τZMod n (cyclicShift c)).hom) ?_
  calc ofSimplexHom (simplexPart c) ≫ (d ≫ (τZMod n (cyclicShift c)).hom)
      = (τZMod n (cyclicShift c)).inv ≫ ((τZMod n (cyclicShift c)).hom ≫
          (ofSimplexHom (simplexPart c) ≫ d)) ≫ (τZMod n (cyclicShift c)).hom := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = 𝟙 (mk n) := by rw [h, Category.id_comp, (τZMod n (cyclicShift c)).inv_hom_id]

/-- Group isomorphism `Aut (mk n) ≃* Multiplicative (ZMod (n + 1))`. -/
def autMulEquiv (n : ℕ) : Aut (mk n) ≃* Multiplicative (ZMod (n + 1)) where
  toFun e := Multiplicative.ofAdd (cyclicShift e.asIso.hom)
  invFun k := Aut.of (τZMod n (Multiplicative.toAdd k))
  left_inv e := by
    ext; have heq : e.asIso.hom = (τZMod n (cyclicShift e.asIso.hom)).hom ≫
        ofSimplexHom (simplexPart e.asIso.hom) := eq_τZMod_comp_toCyclic e.asIso.hom
    rw [simplexPart_eq_id_of_splitMono e.asIso.hom_inv_id, ofSimplexHom_id,
      Category.comp_id] at heq
    exact heq.symm
  right_inv k := by
    have h1 : cyclicShift ((τZMod n (Multiplicative.toAdd k)).hom ≫ ofSimplexHom (𝟙 ⦋n⦌)) =
        Multiplicative.toAdd k := cyclicShift_τZMod_comp_toCyclic (Multiplicative.toAdd k) (𝟙 ⦋n⦌)
    rw [ofSimplexHom_id, Category.comp_id] at h1
    change Multiplicative.ofAdd (cyclicShift (τZMod n (Multiplicative.toAdd k)).hom) = k
    rw [h1]; rfl
  map_mul' e₁ e₂ := by
    have hunit (e : Aut (mk n)) : e.asIso.hom = (τZMod n (cyclicShift e.asIso.hom)).hom := by
      have heq : e.asIso.hom = (τZMod n (cyclicShift e.asIso.hom)).hom ≫
          ofSimplexHom (simplexPart e.asIso.hom) := eq_τZMod_comp_toCyclic e.asIso.hom
      rwa [simplexPart_eq_id_of_splitMono e.asIso.hom_inv_id, ofSimplexHom_id,
        Category.comp_id] at heq
    have hmul : (e₁ * e₂).asIso.hom =
        (τZMod n (cyclicShift e₁.asIso.hom + cyclicShift e₂.asIso.hom)).hom := by
      calc (e₁ * e₂).asIso.hom = e₂.asIso.hom ≫ e₁.asIso.hom := rfl
        _ = (τZMod n (cyclicShift e₂.asIso.hom)).hom ≫
              (τZMod n (cyclicShift e₁.asIso.hom)).hom := by rw [← hunit e₂, ← hunit e₁]
        _ = (τZMod n (cyclicShift e₁.asIso.hom + cyclicShift e₂.asIso.hom)).hom := by
              rw [τZMod_hom_comp, add_comm]
    have hcs : cyclicShift ((τZMod n (cyclicShift e₁.asIso.hom +
          cyclicShift e₂.asIso.hom)).hom ≫ ofSimplexHom (𝟙 ⦋n⦌)) =
        cyclicShift e₁.asIso.hom + cyclicShift e₂.asIso.hom :=
      cyclicShift_τZMod_comp_toCyclic _ (𝟙 ⦋n⦌)
    rw [ofSimplexHom_id, Category.comp_id] at hcs
    change Multiplicative.ofAdd (cyclicShift (e₁ * e₂).asIso.hom) =
      Multiplicative.ofAdd (cyclicShift e₁.asIso.hom) *
        Multiplicative.ofAdd (cyclicShift e₂.asIso.hom)
    rw [hmul, hcs, ofAdd_add]

@[simp, grind =] theorem autMulEquiv_apply (n : ℕ) (e : Aut (mk n)) :
    autMulEquiv n e = Multiplicative.ofAdd (cyclicShift e.asIso.hom) := (rfl)

@[simp, grind =] theorem autMulEquiv_symm_apply (n : ℕ) (k : Multiplicative (ZMod (n + 1))) :
    (autMulEquiv n).symm k = Aut.of (τZMod n (Multiplicative.toAdd k)) := (rfl)

theorem autMulEquiv_τ (n : ℕ) : autMulEquiv n (Aut.of (τ n)) = Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd (cyclicShift (τ n).hom) = _; simp

/-- Exact order of the cyclic shift generator `τ n` in `Aut (mk n)`. -/
@[simp] theorem orderOf_aut_τ (n : ℕ) : orderOf (Aut.of (τ n)) = n + 1 := by
  rw [orderOf_eq_iff (Nat.succ_pos n)]
  refine ⟨aut_τ_pow_succ n, fun m hm hm0 hpow ↦ ?_⟩
  have heq := congrArg (autMulEquiv n) hpow
  rw [map_pow, map_one, autMulEquiv_τ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one] at heq
  have hz : (m : ZMod (n + 1)) = 0 := Multiplicative.ofAdd.injective heq
  rw [ZMod.natCast_eq_zero_iff] at hz; exact Nat.not_dvd_of_pos_of_lt hm0 hm hz

theorem τ_hom_ne_id {n : ℕ} (hn : 1 ≤ n) : (τ n).hom ≠ 𝟙 (mk n) := fun h ↦ by
  have h1 : (Aut.of (τ n)) ^ 1 = 1 := by rw [pow_one]; ext; exact h
  have hord := orderOf_dvd_of_pow_eq_one h1; rw [orderOf_aut_τ] at hord
  have hle := Nat.le_of_dvd zero_lt_one hord; omega

instance instNontrivialAut {n : ℕ} [NeZero n] : Nontrivial (Aut (mk n)) := by
  have : Fact (1 < n + 1) := ⟨Nat.succ_lt_succ (NeZero.pos n)⟩
  exact (autMulEquiv n).symm.injective.nontrivial

/-! #### Connes Self-Duality `CyclicCategory ≌ CyclicCategoryᵒᵖ` -/

private lemma dualHom_periodShiftRel {n m : CyclicCategory}
    {f g : ParacyclicCategory.mk n.len ⟶ ParacyclicCategory.mk m.len}
    (h : periodShiftRel f g) :
    periodShiftRel (n := m) (m := n)
      (ParacyclicCategory.dualHom f) (ParacyclicCategory.dualHom g) := by
  obtain ⟨q, hq⟩ := h; refine ⟨-q, fun y ↦ ?_⟩
  have hle (z : ℤ) : ParacyclicCategory.dualHom g y ≤ z ↔
      ParacyclicCategory.dualHom f y + (-q) * (n.len + 1 : ℤ) ≤ z := by
    rw [ParacyclicCategory.dualHom_le_iff, hq z]
    have hshift : ParacyclicCategory.dualHom f (y + (-q) * (m.len + 1 : ℤ)) =
        ParacyclicCategory.dualHom f y + (-q) * (n.len + 1 : ℤ) :=
      ParacyclicCategory.map_add_zsmul_period (ParacyclicCategory.dualHom f) y (-q)
    rw [← hshift, ParacyclicCategory.dualHom_le_iff]; constructor <;> intro hxy <;> linarith
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

private lemma dualInvHom_periodShiftRel {n m : CyclicCategory}
    {f g : ParacyclicCategory.mk m.len ⟶ ParacyclicCategory.mk n.len}
    (h : periodShiftRel (n := m) (m := n) f g) :
    periodShiftRel (n := n) (m := m)
      (ParacyclicCategory.dualInvHom f) (ParacyclicCategory.dualInvHom g) := by
  obtain ⟨q, hq⟩ := dualHom_periodShiftRel h; refine ⟨q, fun z ↦ ?_⟩
  change ParacyclicCategory.dualHom g (z + 1) - 1 =
    (ParacyclicCategory.dualHom f (z + 1) - 1) + q * (m.len + 1 : ℤ)
  rw [hq (z + 1)]; ring

/-- Lower Galois adjoint `dualHom f : m ⟶ n` of `f : n ⟶ m` in `CyclicCategory`. -/
def dualHom {n m : CyclicCategory} (f : n ⟶ m) : m ⟶ n :=
  Quotient.liftOn f (fun p ↦ mkHom (n := m) (m := n) (ParacyclicCategory.dualHom p))
    fun _ _ h ↦ (mkHom_eq_iff _ _).mpr (dualHom_periodShiftRel h)

@[simp, grind =] theorem dualHom_mk {n m : CyclicCategory}
    (p : ParacyclicCategory.mk n.len ⟶ ParacyclicCategory.mk m.len) :
    dualHom (mkHom p) = mkHom (n := m) (m := n) (ParacyclicCategory.dualHom p) := (rfl)

@[simp] theorem dualHom_id (n : CyclicCategory) : dualHom (𝟙 n) = 𝟙 n := by
  change dualHom (mkHom (𝟙 (ParacyclicCategory.mk n.len))) = _
  rw [dualHom_mk, ParacyclicCategory.dualHom_id]; rfl

@[simp] theorem dualHom_comp {n m k : CyclicCategory} (f : n ⟶ m) (g : m ⟶ k) :
    dualHom (f ≫ g) = dualHom g ≫ dualHom f := by
  refine Quotient.inductionOn₂ f g fun p q ↦ ?_
  change dualHom (mkHom (p ≫ q)) = _; rw [dualHom_mk, ParacyclicCategory.dualHom_comp]; rfl

/-- Upper Galois adjoint `dualInvHom h : n ⟶ m` of `h : m ⟶ n` in `CyclicCategory`. -/
def dualInvHom {n m : CyclicCategory} (h : m ⟶ n) : n ⟶ m :=
  Quotient.liftOn h (fun p ↦ mkHom (n := n) (m := m) (ParacyclicCategory.dualInvHom p))
    fun _ _ hp ↦ (mkHom_eq_iff _ _).mpr (dualInvHom_periodShiftRel hp)

@[simp, grind =] theorem dualInvHom_mk {n m : CyclicCategory}
    (p : ParacyclicCategory.mk m.len ⟶ ParacyclicCategory.mk n.len) :
    dualInvHom (mkHom p) = mkHom (n := n) (m := m) (ParacyclicCategory.dualInvHom p) := (rfl)

@[simp] theorem dualInvHom_dualHom {n m : CyclicCategory} (f : n ⟶ m) :
    dualInvHom (dualHom f) = f := by
  refine Quotient.inductionOn f fun p ↦ ?_; change dualInvHom (dualHom (mkHom p)) = _
  rw [dualHom_mk, dualInvHom_mk, ParacyclicCategory.dualInvHom_dualHom]; rfl

@[simp] theorem dualHom_dualInvHom {n m : CyclicCategory} (h : m ⟶ n) :
    dualHom (dualInvHom h) = h := by
  refine Quotient.inductionOn h fun p ↦ ?_; change dualHom (dualInvHom (mkHom p)) = _
  rw [dualInvHom_mk, dualHom_mk, ParacyclicCategory.dualHom_dualInvHom]; rfl

@[simp] theorem dualInvHom_id (n : CyclicCategory) : dualInvHom (𝟙 n) = 𝟙 n := by
  have h := dualInvHom_dualHom (𝟙 n); rwa [dualHom_id] at h

@[simp] theorem dualInvHom_comp {n m k : CyclicCategory} (f : m ⟶ n) (g : k ⟶ m) :
    dualInvHom (g ≫ f) = dualInvHom f ≫ dualInvHom g := by
  have h : dualHom (dualInvHom f ≫ dualInvHom g) = g ≫ f := by simp
  rw [← h, dualInvHom_dualHom]

/-- Connes self-duality functor `CyclicCategory ⥤ CyclicCategoryᵒᵖ`. -/
@[expose] def dual : CyclicCategory ⥤ CyclicCategoryᵒᵖ where
  obj x := op x; map f := (dualHom f).op
  map_id _ := by simp
  map_comp _ _ := by simp

/-- Quasi-inverse `CyclicCategoryᵒᵖ ⥤ CyclicCategory` via `dualInvHom`. -/
@[expose] def dualInv : CyclicCategoryᵒᵖ ⥤ CyclicCategory where
  obj x := x.unop; map f := dualInvHom f.unop
  map_id _ := by simp
  map_comp _ _ := by simp

@[simp, grind =] theorem dual_obj (x : CyclicCategory) : dual.obj x = op x := (rfl)

@[simp, grind =] theorem dual_map {n m : CyclicCategory} (f : n ⟶ m) :
    dual.map f = (dualHom f).op := (rfl)

@[simp, grind =] theorem dualInv_obj (x : CyclicCategoryᵒᵖ) : dualInv.obj x = x.unop := (rfl)

@[simp, grind =] theorem dualInv_map {n m : CyclicCategoryᵒᵖ} (f : n ⟶ m) :
    dualInv.map f = dualInvHom f.unop := (rfl)

/-- **Connes Self-Duality Equivalence** `CyclicCategory ≌ CyclicCategoryᵒᵖ`. -/
@[expose] def dualEquiv : CyclicCategory ≌ CyclicCategoryᵒᵖ where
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

@[simp, grind =] theorem dualHom_τPow_hom (n : ℕ) (k : ℤ) :
    dualHom (τPow n k).hom = (τPow n (-k)).hom := by
  rw [τPow_hom_def, dualHom_mk, ParacyclicCategory.dualHom_τPow_hom]; rfl

@[simp, grind =] theorem dualHom_τ_hom (n : ℕ) : dualHom (τ n).hom = (τ n).inv := by
  rw [τ_hom_def, dualHom_mk, ParacyclicCategory.dualHom_τ_hom]; rfl

@[simp, grind =] theorem dualHom_τ_inv (n : ℕ) : dualHom (τ n).inv = (τ n).hom := by
  rw [τ_inv_def, dualHom_mk, ParacyclicCategory.dualHom_τ_inv]; rfl

@[simp, grind =] theorem dualHom_δ_castSucc {n : ℕ} (i : Fin (n + 1)) :
    dualHom (δ i.castSucc) = σ i := by
  rw [δ_def, dualHom_mk, ParacyclicCategory.dualHom_δ_castSucc, ← σ_def]

theorem dualHom_δ_last (n : ℕ) :
    dualHom (δ (Fin.last (n + 1))) = (τ (n + 1)).inv ≫ σ (0 : Fin (n + 1)) := by
  rw [δ_def, dualHom_mk, ParacyclicCategory.dualHom_δ_last, mkHom_mk_comp, ← τ_inv_def, ← σ_def]

@[simp, grind =] theorem dualHom_σ {n : ℕ} (i : Fin (n + 1)) : dualHom (σ i) = δ i.succ := by
  rw [σ_def, dualHom_mk, ParacyclicCategory.dualHom_σ, ← δ_def]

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

theorem dualHom_dualHom {n m : CyclicCategory} (f : n ⟶ m) :
    dualHom (dualHom f) = (τ n.len).hom ≫ f ≫ (τ m.len).inv := by
  cases n with | mk n => cases m with | mk m =>
  refine Quotient.inductionOn f fun p ↦ ?_
  change dualHom (dualHom (mkHom p)) = (τ n).hom ≫ mkHom p ≫ (τ m).inv
  rw [dualHom_mk, dualHom_mk, τ_hom_def, τ_inv_def, ← mkHom_mk_comp, ← mkHom_mk_comp]
  refine congrArg (mkHom (n := mk n) (m := mk m)) (ParacyclicCategory.hom_ext fun y ↦ ?_)
  have h1 : ((ParacyclicCategory.τ n).hom ≫ p ≫ (ParacyclicCategory.τ m).inv) y =
      p (y - 1) + 1 := by simp [ParacyclicCategory.comp_apply]
  have h2 : ParacyclicCategory.dualInvHom (ParacyclicCategory.dualHom p) (y - 1) = p (y - 1) := by
    rw [ParacyclicCategory.dualInvHom_dualHom]
  have h3 : ParacyclicCategory.dualHom (ParacyclicCategory.dualHom p) y =
      ParacyclicCategory.dualInvHom (ParacyclicCategory.dualHom p) (y - 1) + 1 := by
    rw [ParacyclicCategory.dualInvHom_apply]; simp
  rw [h3, h2, h1]

end CyclicCategory

/-! ### 3. Order Reversal `conjRev`, the Dihedral Category `DihedralCategory`, and Dunn Duality -/

namespace ParacyclicCategory

open _root_.CategoryTheory.ParacyclicCategory

/-- Order-reversal involution `conjRev f` sending `l ↦ m.len - f (n.len - l)`. -/
def conjRev {n m : ParacyclicCategory} (f : n ⟶ m) : n ⟶ m :=
  mkHom
    { toFun := fun l ↦ (m.len : ℤ) - f ((n.len : ℤ) - l)
      monotone' := fun _ _ h ↦ Int.sub_le_sub_left (f.toOrderHom.monotone (by linarith)) _ }
    fun l ↦ by
      change (m.len : ℤ) - f ((n.len : ℤ) - (l + (n.len + 1 : ℤ))) =
        ((m.len : ℤ) - f ((n.len : ℤ) - l)) + (m.len + 1 : ℤ)
      rw [show (n.len : ℤ) - (l + (n.len + 1 : ℤ)) = ((n.len : ℤ) - l) - (n.len + 1 : ℤ) by ring,
        map_sub_len_succ]; ring

@[simp, grind =] theorem conjRev_apply {n m : ParacyclicCategory} (f : n ⟶ m) (l : ℤ) :
    conjRev f l = (m.len : ℤ) - f ((n.len : ℤ) - l) := (rfl)

@[simp] theorem conjRev_id (n : ParacyclicCategory) : conjRev (𝟙 n) = 𝟙 n :=
  hom_ext fun l ↦ by simp

@[simp] theorem conjRev_comp {n m k : ParacyclicCategory} (f : n ⟶ m) (g : m ⟶ k) :
    conjRev (f ≫ g) = conjRev f ≫ conjRev g := hom_ext fun l ↦ by simp

@[simp] theorem conjRev_conjRev {n m : ParacyclicCategory} (f : n ⟶ m) :
    conjRev (conjRev f) = f := hom_ext fun l ↦ by simp

@[simp] theorem conjRev_ofSimplexHom {a b : SimplexCategory} (φ : a ⟶ b) :
    conjRev (ofSimplexHom φ) = ofSimplexHom (SimplexCategory.rev.map φ) :=
  hom_ext_fundamental fun r hr0 hr1 ↦ by
    lift r to ℕ using hr0; let i : Fin (a.len + 1) := ⟨r, by exact_mod_cast hr1⟩
    have hirev : (a.len : ℤ) - (i.val : ℤ) = (i.rev.val : ℤ) := by
      have hi := i.isLt; rw [Fin.val_rev]; omega
    change conjRev (ofSimplexHom φ) (i.val : ℤ) =
      (ofSimplexHom (SimplexCategory.rev.map φ) : mk a.len ⟶ mk b.len) (i.val : ℤ)
    rw [conjRev_apply, len_mk, len_mk, hirev, ofSimplexHom_coe_fin φ i.rev,
      ofSimplexHom_coe_fin (SimplexCategory.rev.map φ) i, SimplexCategory.rev_map_apply]
    simp only [Fin.val_rev, SimplexCategory.rev_obj]
    have hlt := (φ.toOrderHom i.rev).isLt; omega

@[simp] theorem conjRev_δ {n : ℕ} (i : Fin (n + 2)) : conjRev (δ i) = δ i.rev := by
  rw [δ_def, δ_def]; exact (conjRev_ofSimplexHom (SimplexCategory.δ i)).trans
    (congrArg toParacyclic.map (SimplexCategory.rev_map_δ i))

@[simp] theorem conjRev_σ {n : ℕ} (i : Fin (n + 1)) : conjRev (σ i) = σ i.rev := by
  rw [σ_def, σ_def]; exact (conjRev_ofSimplexHom (SimplexCategory.σ i)).trans
    (congrArg toParacyclic.map (SimplexCategory.rev_map_σ i))

@[simp] theorem conjRev_τPow_hom (n : ℕ) (k : ℤ) : conjRev (τPow n k).hom = (τPow n (-k)).hom :=
  hom_ext fun l ↦ by simp; ring

@[simp] theorem conjRev_τ_hom (n : ℕ) : conjRev (τ n).hom = (τ n).inv :=
  hom_ext fun l ↦ by simp; ring

@[simp] theorem conjRev_τ_inv (n : ℕ) : conjRev (τ n).inv = (τ n).hom :=
  hom_ext fun l ↦ by simp; ring

/-- Exact duality symmetry of `conjRev`: `dualHom (conjRev f) y = -dualHom f (-y)`. -/
@[grind =] theorem dualHom_conjRev_apply {n m : ParacyclicCategory} (f : n ⟶ m) (y : ℤ) :
    dualHom (conjRev f) y = -dualHom f (-y) := by
  have hle (z : ℤ) : dualHom (conjRev f) y ≤ z ↔ -dualHom f (-y) ≤ z := by
    rw [dualHom_le_iff, conjRev_apply]
    have h1 : y ≤ (m.len : ℤ) - f ((n.len : ℤ) - z) ↔ f ((n.len : ℤ) - z) ≤ (m.len : ℤ) - y :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [h1, ← le_dualInvHom_iff, dualInvHom_apply, ← dualHom_apply]
    have hper := map_add_len_succ (dualHom f) (-y)
    have heq : (m.len : ℤ) - y + 1 = -y + (m.len + 1 : ℤ) := by ring
    rw [heq, hper]; constructor <;> intro h <;> linarith
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

theorem conjRev_dualHom_conjRev {n m : ParacyclicCategory} (f : n ⟶ m) :
    conjRev (dualHom (conjRev f)) = (τ m.len).inv ≫ dualHom f ≫ (τ n.len).hom :=
  hom_ext fun y ↦ by
    rw [conjRev_apply, dualHom_conjRev_apply, comp_apply, comp_apply, τ_inv_apply, τ_hom_apply]
    have hper : dualHom f ((y - (m.len : ℤ)) + (m.len + 1 : ℤ)) =
        dualHom f (y - (m.len : ℤ)) + (n.len + 1 : ℤ) := map_add_len_succ (dualHom f) _
    have heq : y - (m.len : ℤ) + (m.len + 1 : ℤ) = y + 1 := by ring
    rw [heq] at hper; rw [show -(m.len - y) = y - m.len by ring]; linarith

theorem conjRev_dualHom {n m : ParacyclicCategory} (f : n ⟶ m) :
    conjRev (dualHom f) = (τ m.len).inv ≫ dualHom (conjRev f) ≫ (τ n.len).hom := by
  have h := conjRev_dualHom_conjRev (conjRev f); rwa [conjRev_conjRev] at h

end ParacyclicCategory

namespace CyclicCategory

/-- Order-reversal involution `conjRev` on `CyclicCategory`. -/
def conjRev {n m : CyclicCategory} (f : n ⟶ m) : n ⟶ m :=
  Quotient.liftOn f (fun p ↦ mkHom (n := n) (m := m) (ParacyclicCategory.conjRev p))
    fun _ _ ⟨q, hq⟩ ↦ (mkHom_eq_iff _ _).mpr ⟨-q, fun l ↦ by
      simp only [ParacyclicCategory.conjRev_apply]; rw [hq]; ring⟩

@[simp, grind =] theorem conjRev_mk {n m : CyclicCategory}
    (p : ParacyclicCategory.mk n.len ⟶ ParacyclicCategory.mk m.len) :
    conjRev (mkHom p) = mkHom (n := n) (m := m) (ParacyclicCategory.conjRev p) := (rfl)

@[simp] theorem conjRev_id (n : CyclicCategory) : conjRev (𝟙 n) = 𝟙 n := by
  change conjRev (mkHom (𝟙 (ParacyclicCategory.mk n.len))) = _
  rw [conjRev_mk, ParacyclicCategory.conjRev_id]; rfl

@[simp] theorem conjRev_comp {n m k : CyclicCategory} (f : n ⟶ m) (g : m ⟶ k) :
    conjRev (f ≫ g) = conjRev f ≫ conjRev g := by
  refine Quotient.inductionOn₂ f g fun p q ↦ ?_
  change conjRev (mkHom (p ≫ q)) = _; rw [conjRev_mk, ParacyclicCategory.conjRev_comp]; rfl

@[simp] theorem conjRev_conjRev {n m : CyclicCategory} (f : n ⟶ m) : conjRev (conjRev f) = f := by
  refine Quotient.inductionOn f fun p ↦ ?_; change conjRev (conjRev (mkHom p)) = _
  rw [conjRev_mk, conjRev_mk, ParacyclicCategory.conjRev_conjRev]; rfl

@[simp] theorem conjRev_ofSimplexHom {a b : SimplexCategory} (φ : a ⟶ b) :
    conjRev (ofSimplexHom φ) = ofSimplexHom (SimplexCategory.rev.map φ) := by
  change conjRev (mkHom (n := mk a.len) (m := mk b.len) (ParacyclicCategory.ofSimplexHom φ)) = _
  rw [conjRev_mk, ParacyclicCategory.conjRev_ofSimplexHom]; rfl

@[simp] theorem conjRev_toCyclic {a b : SimplexCategory} (φ : a ⟶ b) :
    conjRev (toCyclic.map φ) = toCyclic.map (SimplexCategory.rev.map φ) := conjRev_ofSimplexHom φ

@[simp] theorem conjRev_δ {n : ℕ} (i : Fin (n + 2)) : conjRev (δ i) = δ i.rev := by
  rw [δ_def, δ_def, conjRev_mk, ParacyclicCategory.conjRev_δ]

@[simp] theorem conjRev_σ {n : ℕ} (i : Fin (n + 1)) : conjRev (σ i) = σ i.rev := by
  rw [σ_def, σ_def, conjRev_mk, ParacyclicCategory.conjRev_σ]

@[simp] theorem conjRev_τPow_hom (n : ℕ) (k : ℤ) : conjRev (τPow n k).hom = (τPow n (-k)).hom := by
  rw [τPow_hom_def, τPow_hom_def, conjRev_mk, ParacyclicCategory.conjRev_τPow_hom]

@[simp] theorem conjRev_τ_hom (n : ℕ) : conjRev (τ n).hom = (τ n).inv := by
  rw [τ_hom_def, τ_inv_def, conjRev_mk, ParacyclicCategory.conjRev_τ_hom]

@[simp] theorem conjRev_τ_inv (n : ℕ) : conjRev (τ n).inv = (τ n).hom := by
  rw [τ_inv_def, τ_hom_def, conjRev_mk, ParacyclicCategory.conjRev_τ_inv]

@[simp] theorem conjRev_τZMod_hom (n : ℕ) (k : ZMod (n + 1)) :
    conjRev (τZMod n k).hom = (τZMod n (-k)).hom := by
  rw [τZMod_def, conjRev_τPow_hom]
  have hcast : ((-(ZMod.cast k : ℤ) : ℤ) : ZMod (n + 1)) = -k := by
    rw [Int.cast_neg, ZMod.intCast_zmod_cast]
  rw [← hcast, τZMod_intCast]

@[simp] theorem simplexPart_conjRev {n m : ℕ} (f : mk n ⟶ mk m) :
    simplexPart (conjRev f) = SimplexCategory.rev.map (simplexPart f) := by
  have heq : f = (τZMod n (cyclicShift f)).hom ≫ ofSimplexHom (simplexPart f) :=
    eq_τZMod_comp_toCyclic f
  conv_lhs => rw [heq, conjRev_comp, conjRev_τZMod_hom, conjRev_ofSimplexHom]
  exact simplexPart_τZMod_comp_toCyclic (-cyclicShift f) (SimplexCategory.rev.map (simplexPart f))

@[simp] theorem cyclicShift_conjRev {n m : ℕ} (f : mk n ⟶ mk m) :
    cyclicShift (conjRev f) = -cyclicShift f := by
  have heq : f = (τZMod n (cyclicShift f)).hom ≫ ofSimplexHom (simplexPart f) :=
    eq_τZMod_comp_toCyclic f
  conv_lhs => rw [heq, conjRev_comp, conjRev_τZMod_hom, conjRev_ofSimplexHom]
  exact cyclicShift_τZMod_comp_toCyclic (-cyclicShift f) (SimplexCategory.rev.map (simplexPart f))

theorem conjRev_dualHom_conjRev {n m : CyclicCategory} (f : n ⟶ m) :
    conjRev (dualHom (conjRev f)) = (τ m.len).inv ≫ dualHom f ≫ (τ n.len).hom := by
  cases n with | mk n => cases m with | mk m =>
  refine Quotient.inductionOn f fun p ↦ ?_
  change conjRev (dualHom (conjRev (mkHom p))) = (τ m).inv ≫ dualHom (mkHom p) ≫ (τ n).hom
  rw [conjRev_mk, dualHom_mk, conjRev_mk, dualHom_mk, τ_inv_def, τ_hom_def, ← mkHom_mk_comp,
    ← mkHom_mk_comp, ParacyclicCategory.conjRev_dualHom_conjRev]

theorem conjRev_dualHom {n m : CyclicCategory} (f : n ⟶ m) :
    conjRev (dualHom f) = (τ m.len).inv ≫ dualHom (conjRev f) ≫ (τ n.len).hom := by
  have h := conjRev_dualHom_conjRev (conjRev f); rwa [conjRev_conjRev] at h

theorem conjRev_dualHom_comp_τ_inv {n m : CyclicCategory} (f : n ⟶ m) :
    conjRev (dualHom f) ≫ (τ n.len).inv = (τ m.len).inv ≫ dualHom (conjRev f) := by
  rw [conjRev_dualHom, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end CyclicCategory

end PaperLib.CategoryTheory
