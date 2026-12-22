/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.WithTerminal.Basic
public import PaperLib.AlgebraicTopology.SimplexCategory.Paracyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Duality and Joins of the Paracyclic Category

This file establishes the canonical Galois self-duality `Λ_∞ ≌ Λ_∞ᵒᵖ` of
`CategoryTheory.ParacyclicCategory`, computes its action on the cosimplicial and paracyclic
generators `δ`, `σ`, and `τ`, and develops the adjoined initial and terminal join categories
`(Λ_∞)^◁`, `(Λ_∞ᵒᵖ)^▷`, and `(Λ_∞)^{◁▷}` together with their fully faithful inclusions and overlap
compatibility.

## Main declarations

* `CategoryTheory.ParacyclicCategory.dualHom`, `CategoryTheory.ParacyclicCategory.dualInvHom`:
  lower and upper Galois adjoints between morphisms `n ⟶ m` and `m ⟶ n` in `ParacyclicCategory`.
* `CategoryTheory.ParacyclicCategory.dual`, `CategoryTheory.ParacyclicCategory.dualInv`,
  `CategoryTheory.ParacyclicCategory.paracyclicDualEquiv`: canonical self-duality equivalence
  `ParacyclicCategory ≌ ParacyclicCategoryᵒᵖ`, swapping `δ` and `σ` (`dualHom_δ_castSucc`,
  `dualHom_δ_last`, `dualHom_σ`) and inverting `τ` (`dualHom_τ_hom`, `dualHom_τ_inv`).
* `CategoryTheory.ParacyclicLhd`, `CategoryTheory.ParacyclicOpRhd`,
  `CategoryTheory.ParacyclicLhdRhd`: adjoined initial and terminal cone categories
  `WithInitial ParacyclicCategory`, `WithTerminal ParacyclicCategoryᵒᵖ`, and
  `WithTerminal (WithInitial ParacyclicCategory)`.
* `CategoryTheory.ParacyclicCategory.instUniqueInitialToTerminal`,
  `CategoryTheory.ParacyclicCategory.instIsEmptyHomToInitialStar`: unique morphism from initial to
  terminal in `(Λ_∞)^{◁▷}` and `[Nontrivial]` emptiness witness on `(Λ_∞)^◁`.
* `CategoryTheory.ParacyclicCategory.lhdToLhdRhd`,
  `CategoryTheory.ParacyclicCategory.opRhdToLhdRhd`,
  `CategoryTheory.ParacyclicCategory.opRhdToLhdRhdIsoLhdToLhdRhd`: canonical fully faithful cone
  inclusions into `(Λ_∞)^{◁▷}` and natural isomorphism witnessing their agreement on
  `ParacyclicCategory` via `dual`.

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

open Opposite

namespace CategoryTheory

/-- Left cone `(Λ_∞)^◁` obtained by formally adjoining an initial object to `ParacyclicCategory`. -/
abbrev ParacyclicLhd : Type := WithInitial ParacyclicCategory

/-- Right cone `(Λ_∞ᵒᵖ)^▷` obtained by formally adjoining a terminal object to
`ParacyclicCategoryᵒᵖ`. -/
abbrev ParacyclicOpRhd : Type := WithTerminal ParacyclicCategoryᵒᵖ

/-- Double cone `(Λ_∞)^{◁▷}` obtained by formally adjoining an initial and then a terminal object
to `ParacyclicCategory`. -/
abbrev ParacyclicLhdRhd : Type := WithTerminal (WithInitial ParacyclicCategory)

namespace ParacyclicCategory

/-! ### Self-Duality `Λ_∞ ≌ Λ_∞ᵒᵖ` -/

/-- Lower Galois adjoint `dualHom f : m ⟶ n` of `f : n ⟶ m` (`y ↦ min {z : ℤ | y ≤ f z}`). -/
@[expose]
def dualHom {n m : ParacyclicCategory} (f : n ⟶ m) : m ⟶ n :=
  mkHom
    { toFun := dualFun f
      monotone' := fun y₁ y₂ h ↦ (dualFun_le_iff f y₁ _).mpr
        (le_trans h ((dualFun_le_iff f y₂ _).mp le_rfl)) }
    (fun y ↦ by
      change dualFun f (y + (m.len + 1 : ℤ)) = dualFun f y + (n.len + 1 : ℤ)
      refine le_antisymm ((dualFun_le_iff f _ _).mpr ?_) ?_
      · rw [map_add_len_succ]
        exact add_le_add ((dualFun_le_iff f y _).mp le_rfl) le_rfl
      · have h := (dualFun_le_iff f _ (dualFun f (y + (m.len + 1 : ℤ)))).mp le_rfl
        have h' : y ≤ f (dualFun f (y + (m.len + 1 : ℤ)) - (n.len + 1 : ℤ)) := by
          rw [map_sub_len_succ]; linarith
        have hle := (dualFun_le_iff f y _).mpr h'; linarith)

@[simp, grind =]
theorem dualHom_apply {n m : ParacyclicCategory} (f : n ⟶ m) (y : ℤ) :
    dualHom f y = dualFun f y := (rfl)

/-- Lower Galois connection for `dualHom f`: `dualHom f y ≤ z ↔ y ≤ f z`. -/
theorem dualHom_le_iff {n m : ParacyclicCategory} (f : n ⟶ m) (y z : ℤ) :
    dualHom f y ≤ z ↔ y ≤ f z := dualFun_le_iff f y z

@[simp]
theorem dualHom_id (n : ParacyclicCategory) : dualHom (𝟙 n) = 𝟙 n := by
  ext y
  exact le_antisymm ((dualHom_le_iff (𝟙 n) y y).mpr le_rfl)
    ((dualHom_le_iff (𝟙 n) y (dualHom (𝟙 n) y)).mp le_rfl)

@[simp]
theorem dualHom_comp {n m k : ParacyclicCategory} (f : n ⟶ m) (g : m ⟶ k) :
    dualHom (f ≫ g) = dualHom g ≫ dualHom f := by
  ext y
  exact le_antisymm
    ((dualHom_le_iff (f ≫ g) y _).mpr
      ((dualHom_le_iff g y _).mp ((dualHom_le_iff f (dualHom g y) _).mp le_rfl)))
    ((dualHom_le_iff f _ _).mpr ((dualHom_le_iff g y _).mpr
      ((dualHom_le_iff (f ≫ g) y _).mp le_rfl)))

/-- Upper Galois adjoint `dualInvHom h : n ⟶ m` of `h : m ⟶ n` (`z ↦ dualHom h (z + 1) - 1`). -/
@[expose]
def dualInvHom {n m : ParacyclicCategory} (h : m ⟶ n) : n ⟶ m :=
  mkHom
    { toFun := fun z ↦ dualHom h (z + 1) - 1
      monotone' := fun _ _ hle ↦ sub_le_sub_right
        ((dualHom h).toOrderHom.monotone (add_le_add hle le_rfl)) 1 }
    (fun z ↦ by
      change dualHom h ((z + (n.len + 1 : ℤ)) + 1) - 1 = (dualHom h (z + 1) - 1) + (m.len + 1 : ℤ)
      rw [show (z + (n.len + 1 : ℤ)) + 1 = (z + 1) + (n.len + 1 : ℤ) by ring, map_add_len_succ]
      ring)

@[simp, grind =]
theorem dualInvHom_apply {n m : ParacyclicCategory} (h : m ⟶ n) (z : ℤ) :
    dualInvHom h z = dualFun h (z + 1) - 1 := (rfl)

/-- Upper Galois connection for `dualInvHom h`: `y ≤ dualInvHom h z ↔ h y ≤ z`. -/
theorem le_dualInvHom_iff {n m : ParacyclicCategory} (h : m ⟶ n) (y z : ℤ) :
    y ≤ dualInvHom h z ↔ h y ≤ z := by
  rw [dualInvHom_apply]
  have hlt := lt_dualFun_iff h (z + 1) y; omega

@[simp]
theorem dualInvHom_dualHom {n m : ParacyclicCategory} (f : n ⟶ m) :
    dualInvHom (dualHom f) = f := by
  ext z
  exact le_antisymm
    ((dualHom_le_iff f _ z).mp ((le_dualInvHom_iff (dualHom f) _ z).mp le_rfl))
    ((le_dualInvHom_iff (dualHom f) (f z) z).mpr ((dualHom_le_iff f (f z) z).mpr le_rfl))

@[simp]
theorem dualHom_dualInvHom {n m : ParacyclicCategory} (h : m ⟶ n) :
    dualHom (dualInvHom h) = h := by
  ext y
  exact le_antisymm
    ((dualHom_le_iff (dualInvHom h) y (h y)).mpr ((le_dualInvHom_iff h y (h y)).mpr le_rfl))
    ((le_dualInvHom_iff h y _).mp ((dualHom_le_iff (dualInvHom h) y _).mp le_rfl))

@[simp]
theorem dualInvHom_id (n : ParacyclicCategory) : dualInvHom (𝟙 n) = 𝟙 n := by
  have h := dualInvHom_dualHom (𝟙 n); rwa [dualHom_id] at h

@[simp]
theorem dualInvHom_comp {n m k : ParacyclicCategory} (f : m ⟶ n) (g : k ⟶ m) :
    dualInvHom (g ≫ f) = dualInvHom f ≫ dualInvHom g := by
  have h : dualHom (dualInvHom f ≫ dualInvHom g) = g ≫ f := by
    rw [dualHom_comp, dualHom_dualInvHom, dualHom_dualInvHom]
  rw [← h, dualInvHom_dualHom]

/-- Self-duality functor `dual : ParacyclicCategory ⥤ ParacyclicCategoryᵒᵖ`. -/
@[expose]
def dual : ParacyclicCategory ⥤ ParacyclicCategoryᵒᵖ where
  obj x := op x
  map f := (dualHom f).op
  map_id _ := by simp
  map_comp _ _ := by simp

/-- Quasi-inverse `dualInv : ParacyclicCategoryᵒᵖ ⥤ ParacyclicCategory` via `dualInvHom`. -/
@[expose]
def dualInv : ParacyclicCategoryᵒᵖ ⥤ ParacyclicCategory where
  obj x := x.unop
  map f := dualInvHom f.unop
  map_id _ := by simp
  map_comp _ _ := by simp

@[simp, grind =] theorem dual_obj (x : ParacyclicCategory) : dual.obj x = op x := (rfl)

@[simp, grind =]
theorem dual_map {n m : ParacyclicCategory} (f : n ⟶ m) : dual.map f = (dualHom f).op := (rfl)

@[simp, grind =] theorem dualInv_obj (x : ParacyclicCategoryᵒᵖ) : dualInv.obj x = x.unop := (rfl)

@[simp, grind =]
theorem dualInv_map {n m : ParacyclicCategoryᵒᵖ} (f : n ⟶ m) :
    dualInv.map f = dualInvHom f.unop := (rfl)

/-- **Self-Duality Equivalence** `ParacyclicCategory ≌ ParacyclicCategoryᵒᵖ`. -/
@[expose]
def paracyclicDualEquiv : ParacyclicCategory ≌ ParacyclicCategoryᵒᵖ where
  functor := dual
  inverse := dualInv
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    change f ≫ 𝟙 _ = 𝟙 _ ≫ dualInvHom (dualHom f)
    rw [Category.comp_id, Category.id_comp, dualInvHom_dualHom])
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ Quiver.Hom.unop_inj (by
    change 𝟙 _ ≫ dualHom (dualInvHom f.unop) = f.unop ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, dualHom_dualInvHom]))
  functor_unitIso_comp X := Quiver.Hom.unop_inj (by
    change 𝟙 X ≫ dualHom (𝟙 X) = 𝟙 X
    rw [Category.id_comp, dualHom_id])

/-- The forward functor of `paracyclicDualEquiv` is `dual`. -/
@[simp, grind =]
theorem paracyclicDualEquiv_functor : paracyclicDualEquiv.functor = dual := (rfl)

/-- The inverse functor of `paracyclicDualEquiv` is `dualInv`. -/
@[simp, grind =]
theorem paracyclicDualEquiv_inverse : paracyclicDualEquiv.inverse = dualInv := (rfl)

/-- `dual : ParacyclicCategory ⥤ ParacyclicCategoryᵒᵖ` is an equivalence of categories. -/
instance instIsEquivalenceDual : dual.IsEquivalence :=
  paracyclicDualEquiv.isEquivalence_functor

/-- `dualInv : ParacyclicCategoryᵒᵖ ⥤ ParacyclicCategory` is an equivalence of categories. -/
instance instIsEquivalenceDualInv : dualInv.IsEquivalence :=
  paracyclicDualEquiv.isEquivalence_inverse

@[simp, grind =]
theorem dualHom_τPow_hom (n : ℕ) (k : ℤ) : dualHom (τPow n k).hom = (τPow n (-k)).hom := by
  ext y; rw [dualHom_apply, dualFun_eq_iff]; simp only [τPow_hom_apply, sub_neg_eq_add]; omega

@[simp, grind =]
theorem dualHom_τ_hom (n : ℕ) : dualHom (τ n).hom = (τ n).inv := by
  ext y
  rw [dualHom_apply, dualFun_eq_iff]
  simp only [τ_inv_apply, τ_hom_apply]
  omega

@[simp, grind =]
theorem dualHom_τ_inv (n : ℕ) : dualHom (τ n).inv = (τ n).hom := by
  ext y
  rw [dualHom_apply, dualFun_eq_iff]
  simp only [τ_inv_apply, τ_hom_apply]
  omega

private lemma predAbove_le_iff_le_succAbove {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2))
    (k : Fin (n + 1)) : i.predAbove j ≤ k ↔ j ≤ i.castSucc.succAbove k := by
  rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
  simp only [Fin.predAbove, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp at * <;> omega

/-- Action of `dualHom` on cofaces `δ i.castSucc` (`i : Fin (n + 1)`):
`dualHom (δ i.castSucc) = σ i`. -/
@[simp, grind =]
theorem dualHom_δ_castSucc {n : ℕ} (i : Fin (n + 1)) : dualHom (δ i.castSucc) = σ i := by
  refine hom_ext_fundamental fun r hr0 hr1 ↦ ?_
  lift r to ℕ using hr0
  let j : Fin (n + 2) := ⟨r, by exact_mod_cast hr1⟩
  have hbounds : ∀ z : ℤ, (j.val : ℤ) ≤ δ i.castSucc z ↔ (i.predAbove j).val ≤ z := fun z ↦ by
    constructor
    · intro hz
      have hm1 : δ i.castSucc (-1 : ℤ) = -1 := by
        have hsub := map_sub_len_succ (δ i.castSucc) (n : ℤ)
        have hle : i.castSucc ≤ (Fin.last n).castSucc :=
          Fin.castSucc_le_castSucc_iff.mpr i.le_last
        have hn : δ i.castSucc (n : ℤ) = (n : ℤ) + 1 := by
          simpa [Fin.succAbove_of_le_castSucc _ _ hle] using δ_coe_fin i.castSucc (Fin.last n)
        rw [len_mk, len_mk, Nat.cast_add, Nat.cast_one,
          show (n : ℤ) - ((n : ℤ) + 1) = -1 by ring, hn] at hsub; linarith
      have hz0 : 0 ≤ z := by
        by_contra hlt
        have hle : δ i.castSucc z ≤ δ i.castSucc (-1) :=
          (δ i.castSucc).toOrderHom.monotone (by omega)
        rw [hm1] at hle; have hj0 : (0 : ℤ) ≤ j.val := Nat.cast_nonneg _; linarith
      rcases lt_or_ge z (n + 1 : ℤ) with hzlt | hzge
      · lift z to ℕ using hz0
        let k : Fin (n + 1) := ⟨z, by exact_mod_cast hzlt⟩
        have hc : (j.val : ℤ) ≤ (i.castSucc.succAbove k).val := by
          have hk : δ i.castSucc (z : ℤ) = (i.castSucc.succAbove k).val := δ_coe_fin i.castSucc k
          linarith
        exact_mod_cast (predAbove_le_iff_le_succAbove i j k).mpr (by exact_mod_cast hc)
      · have hp : ((i.predAbove j).val : ℤ) < (n + 1 : ℤ) := by
          exact_mod_cast (i.predAbove j).isLt
        omega
    · intro hz
      have hz0 : 0 ≤ z := le_trans (Nat.cast_nonneg _) hz
      rcases lt_or_ge z (n + 1 : ℤ) with hzlt | hzge
      · lift z to ℕ using hz0
        let k : Fin (n + 1) := ⟨z, by exact_mod_cast hzlt⟩
        have hjk : j ≤ i.castSucc.succAbove k :=
          (predAbove_le_iff_le_succAbove i j k).mp (by exact_mod_cast hz)
        change (j.val : ℤ) ≤ δ i.castSucc (k.val : ℤ)
        rw [δ_coe_fin]; exact_mod_cast hjk
      · have hd_ge : (n + 2 : ℤ) ≤ δ i.castSucc (n + 1 : ℤ) := by
          have h0 : 0 ≤ δ i.castSucc 0 := by
            rw [δ_def]
            exact (toParacyclic_map_apply_of_bounds
              (SimplexCategory.δ i.castSucc) (r := 0) le_rfl (by positivity)).1
          have hadd := map_add_len_succ (δ i.castSucc) 0
          rw [zero_add, len_mk, len_mk] at hadd; push_cast at hadd ⊢; linarith
        have hjlt : (j.val : ℤ) < (n + 2 : ℤ) := by exact_mod_cast j.isLt
        exact le_trans (le_of_lt hjlt)
          (le_trans hd_ge ((δ i.castSucc).toOrderHom.monotone hzge))
  change dualHom (δ i.castSucc) (j.val : ℤ) = σ i (j.val : ℤ)
  rw [σ_coe_fin]
  exact le_antisymm ((dualHom_le_iff _ _ _).mpr ((hbounds _).mpr le_rfl))
    ((hbounds _).mp ((dualHom_le_iff _ _ _).mp le_rfl))

/-- Action of `dualHom` on the top coface:
`dualHom (δ (Fin.last (n + 1))) = (τ (n + 1)).inv ≫ σ 0`. -/
theorem dualHom_δ_last (n : ℕ) :
    dualHom (δ (Fin.last (n + 1))) = (τ (n + 1)).inv ≫ σ (0 : Fin (n + 1)) := by
  rw [← δ_zero_comp_τ n, dualHom_comp, dualHom_τ_hom]
  exact congrArg ((τ (n + 1)).inv ≫ ·) (dualHom_δ_castSucc (0 : Fin (n + 1)))

/-- Action of `dualHom` on codegeneracies `σ i`: `dualHom (σ i) = δ i.succ`. -/
@[simp, grind =]
theorem dualHom_σ {n : ℕ} (i : Fin (n + 1)) : dualHom (σ i) = δ i.succ := by
  have hrel : (τ n).inv ≫ dualHom (σ i) ≫ (τ (n + 1)).hom = dualInvHom (σ i) := by
    ext z
    simp only [comp_apply, τ_inv_apply, τ_hom_apply, dualHom_apply, dualInvHom_apply]
  have hinv : dualInvHom (σ i) = δ i.castSucc := by
    rw [← dualHom_δ_castSucc i, dualInvHom_dualHom]
  rw [hinv] at hrel
  apply (cancel_epi (τ n).inv).mp
  apply (cancel_mono (τ (n + 1)).hom).mp
  rw [Category.assoc, hrel, Category.assoc, δ_succ_comp_τ, Iso.inv_hom_id_assoc]

/-- Action of `dual` on `δ i.castSucc`. -/
theorem dual_map_δ_castSucc {n : ℕ} (i : Fin (n + 1)) :
    dual.map (δ i.castSucc) = (σ i).op :=
  congrArg Quiver.Hom.op (dualHom_δ_castSucc i)

/-- Action of `dual` on the top coface `δ (Fin.last (n + 1))`. -/
theorem dual_map_δ_last (n : ℕ) :
    dual.map (δ (Fin.last (n + 1))) = ((τ (n + 1)).inv ≫ σ (0 : Fin (n + 1))).op :=
  congrArg Quiver.Hom.op (dualHom_δ_last n)

/-- Action of `dual` on `σ i`. -/
theorem dual_map_σ {n : ℕ} (i : Fin (n + 1)) : dual.map (σ i) = (δ i.succ).op :=
  congrArg Quiver.Hom.op (dualHom_σ i)

/-- Action of `dual` on `(τ n).hom`. -/
theorem dual_map_τ_hom (n : ℕ) : dual.map (τ n).hom = (τ n).inv.op :=
  congrArg Quiver.Hom.op (dualHom_τ_hom n)

/-- Action of `dual` on `(τ n).inv`. -/
theorem dual_map_τ_inv (n : ℕ) : dual.map (τ n).inv = (τ n).hom.op :=
  congrArg Quiver.Hom.op (dualHom_τ_inv n)

/-! ### Joins `(Λ_∞)^◁`, `(Λ_∞ᵒᵖ)^▷`, and `(Λ_∞)^{◁▷}` -/

/-- Unique morphism from the initial object `WithTerminal.of WithInitial.star` to the terminal
object `WithTerminal.star` in `ParacyclicLhdRhd`. -/
instance instUniqueInitialToTerminal :
    Unique ((WithTerminal.of WithInitial.star : ParacyclicLhdRhd) ⟶ WithTerminal.star) :=
  inferInstance

/-- `[Nontrivial]` witness on `ParacyclicLhd`: there is no morphism from `mk 0` into the formally
adjoined initial object `WithInitial.star`. -/
instance instIsEmptyHomToInitialStar :
    IsEmpty (WithInitial.of (mk 0) ⟶ (WithInitial.star : ParacyclicLhd)) :=
  ⟨WithInitial.false_of_to_star⟩

/-- Canonical fully faithful inclusion `(Λ_∞)^◁ ⥤ (Λ_∞)^{◁▷}`. -/
@[expose]
def lhdToLhdRhd : ParacyclicLhd ⥤ ParacyclicLhdRhd := WithTerminal.incl

/-- `lhdToLhdRhd` is a full functor. -/
instance instFullLhdToLhdRhd : lhdToLhdRhd.Full :=
  inferInstanceAs (WithTerminal.incl : ParacyclicLhd ⥤ ParacyclicLhdRhd).Full

/-- `lhdToLhdRhd` is a faithful functor. -/
instance instFaithfulLhdToLhdRhd : lhdToLhdRhd.Faithful :=
  inferInstanceAs (WithTerminal.incl : ParacyclicLhd ⥤ ParacyclicLhdRhd).Faithful

/-- Canonical fully faithful inclusion `(Λ_∞ᵒᵖ)^▷ ⥤ (Λ_∞)^{◁▷}` induced by `dualInv`. -/
@[expose]
def opRhdToLhdRhd : ParacyclicOpRhd ⥤ ParacyclicLhdRhd :=
  WithTerminal.map (dualInv ⋙ WithInitial.incl)

/-- `opRhdToLhdRhd` is a full functor. -/
instance instFullOpRhdToLhdRhd : opRhdToLhdRhd.Full where
  map_surjective {X Y} g := by
    match X, Y with
    | .of x, .of y =>
      exact ⟨(dualHom (WithInitial.down (WithTerminal.down g))).op, by
        change dualInvHom (dualHom _) = _; exact dualInvHom_dualHom _⟩
    | .of _, .star => exact ⟨PUnit.unit, rfl⟩
    | .star, .of _ => exact PEmpty.elim g
    | .star, .star => exact ⟨PUnit.unit, rfl⟩

/-- `opRhdToLhdRhd` is a faithful functor. -/
instance instFaithfulOpRhdToLhdRhd : opRhdToLhdRhd.Faithful where
  map_injective {X Y} f₁ f₂ h := by
    match X, Y with
    | .of x, .of y =>
      have hinj : dualInvHom f₁.unop = dualInvHom f₂.unop := h
      exact Quiver.Hom.unop_inj ((Function.LeftInverse.injective dualHom_dualInvHom) hinj)
    | .of _, .star => exact Subsingleton.elim _ _
    | .star, .of _ => exact PEmpty.elim f₁
    | .star, .star => exact Subsingleton.elim _ _

/-- Overlap agreement on `ParacyclicCategory`: the two fully faithful inclusions `lhdToLhdRhd` and
`opRhdToLhdRhd` into `(Λ_∞)^{◁▷}` agree on `ParacyclicCategory` via `dual`. -/
@[expose]
def opRhdToLhdRhdIsoLhdToLhdRhd :
    dual ⋙ WithTerminal.incl ⋙ opRhdToLhdRhd ≅ WithInitial.incl ⋙ lhdToLhdRhd :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    change dualInvHom (dualHom f) ≫ 𝟙 _ = 𝟙 _ ≫ f
    rw [Category.comp_id, Category.id_comp, dualInvHom_dualHom]

@[simp, grind =]
theorem opRhdToLhdRhdIsoLhdToLhdRhd_hom_app (x : ParacyclicCategory) :
    opRhdToLhdRhdIsoLhdToLhdRhd.hom.app x = 𝟙 (WithTerminal.of (WithInitial.of x)) := (rfl)

@[simp, grind =]
theorem opRhdToLhdRhdIsoLhdToLhdRhd_inv_app (x : ParacyclicCategory) :
    opRhdToLhdRhdIsoLhdToLhdRhd.inv.app x = 𝟙 (WithTerminal.of (WithInitial.of x)) := (rfl)

end ParacyclicCategory

end CategoryTheory
