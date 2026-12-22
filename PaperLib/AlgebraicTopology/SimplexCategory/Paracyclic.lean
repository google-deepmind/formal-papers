/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ScopedNS
import TauCeti.AlgebraicTopology.SimplexCategory.GeneratorsRelations

/-!
# The Paracyclic Category, Unique Factorization, and Presentation

This file develops the skeletal paracyclic category `CategoryTheory.ParacyclicCategory` (`Λ_∞`),
its faithful cosimplicial embedding from `SimplexCategory` (`Δ`), its cosimplicial and paracyclic
generators and relations, its unique shift-simplex morphism factorization, and its universal
property (presentation by generators and relations).

## Main declarations

* `CategoryTheory.ParacyclicCategory`, `CategoryTheory.ParacyclicCategory.Hom`: the skeletal
  paracyclic category whose objects are natural numbers `mk n` and whose morphisms `n ⟶ m` are
  monotone maps `f : ℤ →o ℤ` satisfying `f (l + (n.len + 1)) = f l + (m.len + 1)`.
* `CategoryTheory.ParacyclicCategory.toParacyclic`: faithful embedding
  `SimplexCategory ⥤ ParacyclicCategory` preserving cofaces `δ` and codegeneracies `σ`.
* `CategoryTheory.ParacyclicCategory.τ`, `CategoryTheory.ParacyclicCategory.τPow`: the fundamental
  cyclic shift automorphism `l ↦ l - 1` on `mk n` and its integer powers `l ↦ l - k`, together
  with the four paracyclic relations (`δ_comp_τ_of_pos`, `δ_zero_comp_τ`, `σ_comp_τ_of_pos`,
  `σ_zero_comp_τ`).
* `CategoryTheory.ParacyclicCategory.dualFun`, `CategoryTheory.ParacyclicCategory.zeroThreshold`,
  `CategoryTheory.ParacyclicCategory.simplexPart`,
  `CategoryTheory.ParacyclicCategory.existsUnique_factorization`: computable lower Galois threshold
  and unique shift-simplex factorization `f = (τPow n (-k)).hom ≫ toParacyclic.map g`.
* `CategoryTheory.ParacyclicCategory.lift`, `CategoryTheory.ParacyclicCategory.lift_unique`,
  `CategoryTheory.ParacyclicCategory.functor_ext_of_generators`: universal property / presentation
  of `ParacyclicCategory` by cosimplicial and paracyclic generators and relations.
* `CategoryTheory.ParacyclicCategory.autMkZeroMulEquiv`,
  `CategoryTheory.ParacyclicCategory.τ_zero_hom_ne_id`,
  `CategoryTheory.ParacyclicCategory.instNontrivialAutMkZero`: `[Nontrivial]` witnesses and group
  isomorphism `Aut (mk 0) ≃* Multiplicative ℤ`.

## References

* John Boiquaye, Ralph Twum, *Duplicial sets, crossed $G$-sets and descent categories*,
  arXiv:2605.27092 (2026) (source licensed under CC0 1.0).
-/

public section

open Simplicial

namespace CategoryTheory

/-- The skeletal paracyclic category `Λ_∞`: objects are natural numbers `mk n`, and morphisms
`n ⟶ m` are monotone maps `f : ℤ →o ℤ` satisfying `f (l + (n.len + 1)) = f l + (m.len + 1)`. -/
@[ext]
structure ParacyclicCategory : Type where
  /-- Constructor `ℕ → ParacyclicCategory`. -/
  mk ::
  /-- Combinatorial dimension of an object in `ParacyclicCategory`. -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace ParacyclicCategory

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := (rfl)

@[simp] theorem mk_len (x : ParacyclicCategory) : mk x.len = x := (rfl)

/-- Morphisms `n ⟶ m` in `ParacyclicCategory`: monotone maps `ℤ →o ℤ` translating
`(n.len + 1)`-steps to `(m.len + 1)`-steps. -/
@[ext]
structure Hom (n m : ParacyclicCategory) where
  /-- The underlying monotone map `ℤ →o ℤ`. -/
  toOrderHom : ℤ →o ℤ
  /-- Covariant periodicity: shifting input by `n.len + 1` shifts output by `m.len + 1`. -/
  map_add_period : ∀ l : ℤ, toOrderHom (l + (n.len + 1 : ℤ)) = toOrderHom l + (m.len + 1 : ℤ)

/-- Small category structure on `ParacyclicCategory` with diagrammatic composition
`(f ≫ g).toOrderHom = g.toOrderHom.comp f.toOrderHom`. -/
instance smallCategory : SmallCategory.{0} ParacyclicCategory where
  Hom n m := Hom n m
  id _ := { toOrderHom := OrderHom.id, map_add_period := fun _ ↦ rfl }
  comp f g :=
    { toOrderHom := g.toOrderHom.comp f.toOrderHom
      map_add_period := fun l ↦ by
        simp only [OrderHom.comp_coe, Function.comp_apply]
        rw [f.map_add_period, g.map_add_period] }

/-- Coercion from `ParacyclicCategory.Hom n m` to functions `ℤ → ℤ`. -/
@[expose, macro_inline, instance_reducible]
def instFunLikeHom {n m : ParacyclicCategory} :
    FunLike (ParacyclicCategory.Hom n m) ℤ ℤ where
  coe f := f.toOrderHom
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)

scoped[CategoryTheory.ParacyclicCategory] attribute [instance] instFunLikeHom

/-- Order-homomorphism class structure on `ParacyclicCategory.Hom n m`. -/
theorem instOrderHomClassHom {n m : ParacyclicCategory} :
    OrderHomClass (ParacyclicCategory.Hom n m) ℤ ℤ :=
  ⟨fun f _ _ h ↦ f.toOrderHom.monotone h⟩

scoped[CategoryTheory.ParacyclicCategory] attribute [instance] instOrderHomClassHom

/-- Coercion from `n ⟶ m` in `ParacyclicCategory` to functions `ℤ → ℤ`. -/
@[macro_inline]
instance instFunLike {n m : ParacyclicCategory} : FunLike (n ⟶ m) ℤ ℤ := instFunLikeHom

/-- Order-homomorphism class structure on `n ⟶ m` in `ParacyclicCategory`. -/
instance instOrderHomClass {n m : ParacyclicCategory} : OrderHomClass (n ⟶ m) ℤ ℤ :=
  instOrderHomClassHom

@[simp, grind =]
theorem coe_toOrderHom {n m : ParacyclicCategory} (f : n ⟶ m) :
    (f.toOrderHom : ℤ → ℤ) = f := (rfl)

/-- Constructor building `n ⟶ m` in `ParacyclicCategory` from `f : ℤ →o ℤ` and periodicity. -/
@[expose]
def mkHom {n m : ParacyclicCategory} (f : ℤ →o ℤ)
    (hf : ∀ l : ℤ, f (l + (n.len + 1 : ℤ)) = f l + (m.len + 1 : ℤ)) : n ⟶ m := ⟨f, hf⟩

@[simp, grind =]
theorem mkHom_toOrderHom {n m : ParacyclicCategory} (f : ℤ →o ℤ)
    (hf : ∀ l : ℤ, f (l + (n.len + 1 : ℤ)) = f l + (m.len + 1 : ℤ)) :
    (mkHom f hf).toOrderHom = f := (rfl)

@[simp, grind =]
theorem mkHom_apply {n m : ParacyclicCategory} (f : ℤ →o ℤ)
    (hf : ∀ l : ℤ, f (l + (n.len + 1 : ℤ)) = f l + (m.len + 1 : ℤ)) (l : ℤ) :
    mkHom f hf l = f l := (rfl)

/-- Morphisms in `ParacyclicCategory` are determined by their values on `ℤ`. -/
@[ext]
theorem hom_ext {n m : ParacyclicCategory} {f g : n ⟶ m} (h : ∀ l : ℤ, f l = g l) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem id_toOrderHom (n : ParacyclicCategory) : (𝟙 n : n ⟶ n).toOrderHom = OrderHom.id := (rfl)

@[simp, grind =]
theorem comp_toOrderHom {n m k : ParacyclicCategory} (f : n ⟶ m) (g : m ⟶ k) :
    (f ≫ g).toOrderHom = g.toOrderHom.comp f.toOrderHom := (rfl)

@[simp, grind =]
theorem id_apply (n : ParacyclicCategory) (l : ℤ) : (𝟙 n : n ⟶ n) l = l := (rfl)

@[simp, grind =]
theorem comp_apply {n m k : ParacyclicCategory} (f : n ⟶ m) (g : m ⟶ k) (l : ℤ) :
    (f ≫ g) l = g (f l) := (rfl)

@[simp, grind =]
theorem map_add_len_succ {n m : ParacyclicCategory} (f : n ⟶ m) (l : ℤ) :
    f (l + (n.len + 1 : ℤ)) = f l + (m.len + 1 : ℤ) := f.map_add_period l

/-- Iterated periodicity of a paracyclic morphism across integer multiples of the period. -/
theorem map_add_zsmul_period {n m : ParacyclicCategory} (f : n ⟶ m) (l q : ℤ) :
    f (l + q * (n.len + 1 : ℤ)) = f l + q * (m.len + 1 : ℤ) := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show l + ((k : ℤ) + 1) * (n.len + 1 : ℤ) =
      (l + (k : ℤ) * (n.len + 1 : ℤ)) + (n.len + 1 : ℤ) by ring, map_add_len_succ, ih]; ring
  | pred k ih =>
    have hstep := map_add_len_succ f (l + (-(k : ℤ) - 1) * (n.len + 1 : ℤ))
    rw [show (l + (-(k : ℤ) - 1) * (n.len + 1 : ℤ)) + (n.len + 1 : ℤ) =
      l + (-(k : ℤ)) * (n.len + 1 : ℤ) by ring, ih] at hstep; linarith

@[simp, grind =]
theorem map_sub_len_succ {n m : ParacyclicCategory} (f : n ⟶ m) (l : ℤ) :
    f (l - (n.len + 1 : ℤ)) = f l - (m.len + 1 : ℤ) := by
  simpa [sub_eq_add_neg] using map_add_zsmul_period f l (-1)

/-- Two paracyclic morphisms `n ⟶ m` are equal when they agree on `0 ≤ r < n.len + 1`. -/
theorem hom_ext_fundamental {n m : ParacyclicCategory} {f g : n ⟶ m}
    (h : ∀ r : ℤ, 0 ≤ r → r < (n.len + 1 : ℤ) → f r = g r) : f = g := by
  ext l
  have hp : (0 : ℤ) < (n.len + 1 : ℤ) := by positivity
  have hdiv : l = l % (n.len + 1 : ℤ) + (l / (n.len + 1 : ℤ)) * (n.len + 1 : ℤ) := by
    linarith [Int.emod_add_mul_ediv l (n.len + 1 : ℤ)]
  rw [hdiv, map_add_zsmul_period, map_add_zsmul_period,
    h _ (Int.emod_nonneg l hp.ne') (Int.emod_lt_of_pos l hp)]

/-- Decidable equality on `n ⟶ m` by checking values on `Fin (n.len + 1)`. -/
instance instDecidableEqHom {n m : ParacyclicCategory} : DecidableEq (n ⟶ m) := fun f g ↦
  decidable_of_iff (∀ i : Fin (n.len + 1), f i.val = g i.val)
    ⟨fun h ↦ hom_ext_fundamental fun r hr0 hr1 ↦ by
      lift r to ℕ using hr0; exact h ⟨r, by exact_mod_cast hr1⟩, fun h i ↦ by rw [h]⟩

/-! ### Simplex Embedding and Paracyclic Generators -/

private def finMod (n : ℕ) (l : ℤ) : Fin (n + 1) :=
  ⟨(l % (n + 1 : ℤ)).toNat, by
    have hp : (0 : ℤ) < (n + 1 : ℤ) := by positivity
    have h0 := Int.emod_nonneg l hp.ne'; have hlt := Int.emod_lt_of_pos l hp; omega⟩

private lemma coe_finMod (n : ℕ) (l : ℤ) : ((finMod n l).val : ℤ) = l % (n + 1 : ℤ) := by
  have hp : (0 : ℤ) < (n + 1 : ℤ) := by positivity
  exact Int.toNat_of_nonneg (Int.emod_nonneg l hp.ne')

private lemma finMod_coe_fin {n : ℕ} (i : Fin (n + 1)) : finMod n (i.val : ℤ) = i := by
  ext
  have hlt : (i.val : ℤ) < (n + 1 : ℤ) := by exact_mod_cast i.isLt
  simp [finMod, Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt]

private def liftSimplexOrderHom {a b : SimplexCategory} (g : a ⟶ b) : ℤ →o ℤ where
  toFun l := (g.toOrderHom (finMod a.len l)).val + (l / (a.len + 1 : ℤ)) * (b.len + 1 : ℤ)
  monotone' l₁ l₂ hle := by
    have hp : (0 : ℤ) < (a.len + 1 : ℤ) := by positivity
    have hm : (0 : ℤ) ≤ (b.len + 1 : ℤ) := by positivity
    have hd₁ := Int.emod_add_mul_ediv l₁ (a.len + 1 : ℤ)
    have hd₂ := Int.emod_add_mul_ediv l₂ (a.len + 1 : ℤ)
    rcases lt_or_eq_of_le (Int.ediv_le_ediv hp hle) with hqlt | hqeq
    · have hg₁ : ((g.toOrderHom (finMod a.len l₁)).val : ℤ) < (b.len + 1 : ℤ) := by
        exact_mod_cast (g.toOrderHom (finMod a.len l₁)).isLt
      have hg₂ : (0 : ℤ) ≤ (g.toOrderHom (finMod a.len l₂)).val := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_right (show l₁ / (a.len + 1 : ℤ) + 1 ≤ _ from hqlt) hm
      dsimp only; linarith
    · have hfin : finMod a.len l₁ ≤ finMod a.len l₂ := by
        rw [Fin.le_iff_val_le_val, ← Int.ofNat_le, coe_finMod, coe_finMod]
        rw [← hqeq] at hd₂; linarith
      have hg : ((g.toOrderHom (finMod a.len l₁)).val : ℤ) ≤
          (g.toOrderHom (finMod a.len l₂)).val := by exact_mod_cast g.toOrderHom.monotone hfin
      dsimp only; rw [hqeq]; linarith

/-- Periodic extension of `g : a ⟶ b` in `SimplexCategory` to `mk a.len ⟶ mk b.len`. -/
def ofSimplexHom {a b : SimplexCategory} (g : a ⟶ b) : mk a.len ⟶ mk b.len :=
  mkHom (liftSimplexOrderHom g) fun l ↦ by
    have hp : (0 : ℤ) < (a.len + 1 : ℤ) := by positivity
    have hdiv : (l + (a.len + 1 : ℤ)) / (a.len + 1 : ℤ) = l / (a.len + 1 : ℤ) + 1 := by
      simpa using Int.add_mul_ediv_right l 1 hp.ne'
    have hfm : finMod a.len (l + (a.len + 1 : ℤ)) = finMod a.len l := by ext; simp [finMod]
    change (g.toOrderHom (finMod a.len (l + (a.len + 1 : ℤ)))).val +
        ((l + (a.len + 1 : ℤ)) / (a.len + 1 : ℤ)) * (b.len + 1 : ℤ) =
      ((g.toOrderHom (finMod a.len l)).val + (l / (a.len + 1 : ℤ)) * (b.len + 1 : ℤ)) +
        (b.len + 1 : ℤ)
    rw [hfm, hdiv]; ring

@[simp, grind =]
theorem ofSimplexHom_coe_fin {a b : SimplexCategory} (g : a ⟶ b) (i : Fin (a.len + 1)) :
    ofSimplexHom g (i.val : ℤ) = (g.toOrderHom i).val := by
  have hlt : (i.val : ℤ) < (a.len + 1 : ℤ) := by exact_mod_cast i.isLt
  have hdiv : (i.val : ℤ) / (a.len + 1 : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hlt
  change (g.toOrderHom (finMod a.len (i.val : ℤ))).val +
    ((i.val : ℤ) / (a.len + 1 : ℤ)) * (b.len + 1 : ℤ) = (g.toOrderHom i).val
  rw [finMod_coe_fin, hdiv]; ring

@[simp, grind =]
theorem ofSimplexHom_id (a : SimplexCategory) : ofSimplexHom (𝟙 a) = 𝟙 (mk a.len) :=
  hom_ext_fundamental fun r hr0 hr1 ↦ by
    lift r to ℕ using hr0; exact ofSimplexHom_coe_fin (𝟙 a) ⟨r, by exact_mod_cast hr1⟩

@[simp, grind =]
theorem ofSimplexHom_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    ofSimplexHom (f ≫ g) = ofSimplexHom f ≫ ofSimplexHom g :=
  hom_ext_fundamental fun r hr0 hr1 ↦ by
    lift r to ℕ using hr0
    let i : Fin (a.len + 1) := ⟨r, by exact_mod_cast hr1⟩
    change ofSimplexHom (f ≫ g) (i.val : ℤ) = ofSimplexHom g (ofSimplexHom f (i.val : ℤ))
    rw [ofSimplexHom_coe_fin, ofSimplexHom_coe_fin, ofSimplexHom_coe_fin]; rfl

/-- The faithful embedding `SimplexCategory ⥤ ParacyclicCategory` extending each order-preserving
map `Fin (n + 1) →o Fin (m + 1)` periodically to `ℤ`. -/
@[expose]
def toParacyclic : SimplexCategory ⥤ ParacyclicCategory where
  obj a := mk a.len
  map g := ofSimplexHom g
  map_id := ofSimplexHom_id
  map_comp := ofSimplexHom_comp

@[simp, grind =]
theorem toParacyclic_obj (a : SimplexCategory) : toParacyclic.obj a = mk a.len := (rfl)

/-- `toParacyclic` sends `⦋n⦌` to `mk n`. -/
theorem toParacyclic_obj_mk (n : ℕ) : toParacyclic.obj ⦋n⦌ = mk n := (rfl)

@[simp, grind =]
theorem toParacyclic_map_coe_fin {a b : SimplexCategory} (g : a ⟶ b) (i : Fin (a.len + 1)) :
    toParacyclic.map g (i.val : ℤ) = (g.toOrderHom i).val := ofSimplexHom_coe_fin g i

/-- Image bounds on the fundamental domain `0 ≤ r < a.len + 1` for a lifted simplex morphism. -/
theorem toParacyclic_map_apply_of_bounds {a b : SimplexCategory} (g : a ⟶ b) {r : ℤ}
    (hr0 : 0 ≤ r) (hr1 : r < (a.len + 1 : ℤ)) :
    0 ≤ toParacyclic.map g r ∧ toParacyclic.map g r < (b.len + 1 : ℤ) := by
  lift r to ℕ using hr0
  let i : Fin (a.len + 1) := ⟨r, by exact_mod_cast hr1⟩
  rw [toParacyclic_map_coe_fin g i]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast (g.toOrderHom i).isLt⟩

/-- `toParacyclic` is a faithful functor. -/
instance instFaithfulToParacyclic : toParacyclic.Faithful where
  map_injective {a b} f g h := by
    ext i : 3
    have hi := congrArg (fun φ : toParacyclic.obj a ⟶ toParacyclic.obj b ↦ φ (i.val : ℤ)) h
    rw [toParacyclic_map_coe_fin, toParacyclic_map_coe_fin] at hi
    exact Fin.ext (Int.ofNat.inj hi)

/-- The `i`-th coface morphism `mk n ⟶ mk (n + 1)` in `ParacyclicCategory`. -/
def δ {n : ℕ} (i : Fin (n + 2)) : mk n ⟶ mk (n + 1) := toParacyclic.map (SimplexCategory.δ i)

/-- The `i`-th codegeneracy morphism `mk (n + 1) ⟶ mk n` in `ParacyclicCategory`. -/
def σ {n : ℕ} (i : Fin (n + 1)) : mk (n + 1) ⟶ mk n := toParacyclic.map (SimplexCategory.σ i)

/-- Explicit definition of the `i`-th paracyclic coface morphism via `toParacyclic`. -/
theorem δ_def {n : ℕ} (i : Fin (n + 2)) : δ i = toParacyclic.map (SimplexCategory.δ i) := (rfl)

/-- Explicit definition of the `i`-th paracyclic codegeneracy morphism via `toParacyclic`. -/
theorem σ_def {n : ℕ} (i : Fin (n + 1)) : σ i = toParacyclic.map (SimplexCategory.σ i) := (rfl)

@[simp, grind =]
theorem toParacyclic_map_δ {n : ℕ} (i : Fin (n + 2)) :
    toParacyclic.map (SimplexCategory.δ i) = δ i := (rfl)

@[simp, grind =]
theorem toParacyclic_map_σ {n : ℕ} (i : Fin (n + 1)) :
    toParacyclic.map (SimplexCategory.σ i) = σ i := (rfl)

@[simp, grind =]
theorem δ_coe_fin {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    δ i (j.val : ℤ) = (i.succAbove j).val := toParacyclic_map_coe_fin (SimplexCategory.δ i) j

@[simp, grind =]
theorem σ_coe_fin {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    σ i (j.val : ℤ) = (i.predAbove j).val := toParacyclic_map_coe_fin (SimplexCategory.σ i) j

/-- Integer shift endomorphism `l ↦ l - k` on `mk n` in `ParacyclicCategory`. -/
@[expose]
def τPowHom (n : ℕ) (k : ℤ) : mk n ⟶ mk n :=
  mkHom ⟨fun l ↦ l - k, fun _ _ h ↦ sub_le_sub_right h k⟩ fun l ↦ by
    change (l + ((mk n).len + 1 : ℤ)) - k = (l - k) + ((mk n).len + 1 : ℤ); ring

@[simp, grind =] theorem τPowHom_apply (n : ℕ) (k l : ℤ) : τPowHom n k l = l - k := (rfl)

@[simp] theorem τPowHom_zero (n : ℕ) : τPowHom n 0 = 𝟙 (mk n) := by ext l; simp

@[simp, reassoc]
theorem τPowHom_comp (n : ℕ) (a b : ℤ) : τPowHom n a ≫ τPowHom n b = τPowHom n (a + b) := by
  ext l; simp; ring

/-- Integer power `τPow n k : mk n ≅ mk n` of the cyclic shift automorphism (`l ↦ l - k`). -/
@[expose]
def τPow (n : ℕ) (k : ℤ) : mk n ≅ mk n where
  hom := τPowHom n k
  inv := τPowHom n (-k)
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp, grind =] theorem τPow_hom_apply (n : ℕ) (k l : ℤ) : (τPow n k).hom l = l - k := (rfl)

@[simp, grind =]
theorem τPow_inv_apply (n : ℕ) (k l : ℤ) : (τPow n k).inv l = l + k := by
  change l - -k = l + k; ring

@[simp] theorem τPow_zero (n : ℕ) : τPow n 0 = Iso.refl (mk n) := by ext l; simp

@[simp] theorem τPow_symm (n : ℕ) (k : ℤ) : (τPow n k).symm = τPow n (-k) := by ext l; simp

@[simp, reassoc]
theorem τPow_hom_comp (n : ℕ) (a b : ℤ) :
    (τPow n a).hom ≫ (τPow n b).hom = (τPow n (a + b)).hom := τPowHom_comp n a b

/-- The fundamental cyclic shift automorphism `τ n : mk n ≅ mk n` (`l ↦ l - 1`, inverse `l + 1`). -/
@[expose] def τ (n : ℕ) : mk n ≅ mk n := τPow n 1

/-- Explicit definition of `τ n` as `τPow n 1`. -/
theorem τ_def (n : ℕ) : τ n = τPow n 1 := (rfl)

@[simp, grind =] theorem τ_hom_apply (n : ℕ) (l : ℤ) : (τ n).hom l = l - 1 := (rfl)

@[simp, grind =] theorem τ_inv_apply (n : ℕ) (l : ℤ) : (τ n).inv l = l + 1 := by simp [τ]

/-- First integer power of `τPow` agrees with `τ`. -/
theorem τPow_one (n : ℕ) : τPow n 1 = τ n := (rfl)

/-! ### Cosimplicial and Paracyclic Relations -/

/-- Cosimplicial coface–coface relation in `ParacyclicCategory`. -/
@[reassoc]
theorem δ_comp_δ {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) :
    δ i ≫ δ j.succ = δ j ≫ δ i.castSucc :=
  (toParacyclic.map_comp _ _).symm.trans
    ((congrArg toParacyclic.map (SimplexCategory.δ_comp_δ H)).trans (toParacyclic.map_comp _ _))

/-- Cosimplicial coface–codegeneracy relation for `i ≤ j.castSucc` in `ParacyclicCategory`. -/
@[reassoc]
theorem δ_comp_σ_of_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : i ≤ j.castSucc) :
    δ i.castSucc ≫ σ j.succ = σ j ≫ δ i :=
  (toParacyclic.map_comp _ _).symm.trans
    ((congrArg toParacyclic.map (SimplexCategory.δ_comp_σ_of_le H)).trans
      (toParacyclic.map_comp _ _))

/-- First cosimplicial section–retraction identity `δ i.castSucc ≫ σ i = 𝟙 (mk n)`. -/
@[simp, reassoc]
theorem δ_comp_σ_self {n : ℕ} {i : Fin (n + 1)} : δ i.castSucc ≫ σ i = 𝟙 (mk n) :=
  (toParacyclic.map_comp _ _).symm.trans
    ((congrArg toParacyclic.map SimplexCategory.δ_comp_σ_self).trans (toParacyclic.map_id ⦋n⦌))

/-- Second cosimplicial section–retraction identity `δ i.succ ≫ σ i = 𝟙 (mk n)`. -/
@[simp, reassoc]
theorem δ_comp_σ_succ {n : ℕ} {i : Fin (n + 1)} : δ i.succ ≫ σ i = 𝟙 (mk n) :=
  (toParacyclic.map_comp _ _).symm.trans
    ((congrArg toParacyclic.map SimplexCategory.δ_comp_σ_succ).trans (toParacyclic.map_id ⦋n⦌))

/-- Cosimplicial coface–codegeneracy relation for `j.castSucc < i` in `ParacyclicCategory`. -/
@[reassoc]
theorem δ_comp_σ_of_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : j.castSucc < i) :
    δ i.succ ≫ σ j.castSucc = σ j ≫ δ i :=
  (toParacyclic.map_comp _ _).symm.trans
    ((congrArg toParacyclic.map (SimplexCategory.δ_comp_σ_of_gt H)).trans
      (toParacyclic.map_comp _ _))

/-- Cosimplicial codegeneracy–codegeneracy relation in `ParacyclicCategory`. -/
@[reassoc]
theorem σ_comp_σ {n : ℕ} {i j : Fin (n + 1)} (H : i ≤ j) :
    σ i.castSucc ≫ σ j = σ j.succ ≫ σ i :=
  (toParacyclic.map_comp _ _).symm.trans
    ((congrArg toParacyclic.map (SimplexCategory.σ_comp_σ H)).trans (toParacyclic.map_comp _ _))

/-- First paracyclic relation (`Fin.succ` form): `δ i.succ ≫ τ_{n+1} = τ_n ≫ δ i.castSucc`. -/
@[reassoc]
theorem δ_succ_comp_τ {n : ℕ} (i : Fin (n + 1)) :
    δ i.succ ≫ (τ (n + 1)).hom = (τ n).hom ≫ δ i.castSucc := by
  refine hom_ext_fundamental fun r hr0 hr1 ↦ ?_
  lift r to ℕ using hr0
  have hr' : r < n + 1 := by exact_mod_cast hr1
  rcases eq_or_ne r 0 with rfl | hrpos
  · have hsub := map_sub_len_succ (δ i.castSucc) (n : ℤ)
    rw [len_mk, len_mk, Nat.cast_add, Nat.cast_one,
      show (n : ℤ) - ((n : ℤ) + 1) = -1 by ring] at hsub
    have h0 : δ i.succ (0 : ℤ) = 0 := by simpa using δ_coe_fin i.succ (0 : Fin (n + 1))
    have hn : δ i.castSucc (n : ℤ) = (n : ℤ) + 1 := by
      have hle : i.castSucc ≤ (Fin.last n).castSucc := Fin.castSucc_le_castSucc_iff.mpr i.le_last
      simpa [Fin.succAbove_of_le_castSucc _ _ hle] using δ_coe_fin i.castSucc (Fin.last n)
    simp only [comp_apply, τ_hom_apply, Nat.cast_zero, zero_sub, h0, hsub, hn]; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos
    have hk : k < n + 1 := by omega
    simp only [comp_apply, τ_hom_apply, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring]
    change δ i.succ ((⟨k + 1, hr'⟩ : Fin (n + 1)).val : ℤ) - 1 =
      δ i.castSucc ((⟨k, hk⟩ : Fin (n + 1)).val : ℤ)
    rw [δ_coe_fin, δ_coe_fin]
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp <;> omega

/-- First paracyclic relation (`0 < i.val` form): for `i : Fin (n + 2)` with `0 < i.val`,
`δ i ≫ τ_{n+1} = τ_n ≫ δ (i.pred _).castSucc`. -/
@[reassoc]
theorem δ_comp_τ_of_pos {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i.val) :
    δ i ≫ (τ (n + 1)).hom = (τ n).hom ≫ δ (i.pred (Fin.pos_iff_ne_zero.mp hi)).castSucc := by
  conv_lhs => rw [← Fin.succ_pred i (Fin.pos_iff_ne_zero.mp hi)]
  exact δ_succ_comp_τ _

/-- Second paracyclic relation: `δ 0 ≫ τ_{n+1} = δ (Fin.last (n + 1))`. -/
@[reassoc]
theorem δ_zero_comp_τ (n : ℕ) :
    δ (0 : Fin (n + 2)) ≫ (τ (n + 1)).hom = δ (Fin.last (n + 1)) := by
  refine hom_ext_fundamental fun r hr0 hr1 ↦ ?_
  lift r to ℕ using hr0
  let j : Fin (n + 1) := ⟨r, by exact_mod_cast hr1⟩
  have h1 : δ (0 : Fin (n + 2)) (j.val : ℤ) = r + 1 := by simpa [j] using δ_coe_fin 0 j
  have h2 : δ (Fin.last (n + 1)) (j.val : ℤ) = r := by simpa [j] using δ_coe_fin (Fin.last _) j
  simp only [comp_apply, τ_hom_apply]
  change δ (0 : Fin (n + 2)) (j.val : ℤ) - 1 = δ (Fin.last (n + 1)) (j.val : ℤ)
  rw [h1, h2]; ring

/-- Third paracyclic relation (`Fin.succ` form): `σ i.succ ≫ τ_n = τ_{n+1} ≫ σ i.castSucc`. -/
@[reassoc]
theorem σ_succ_comp_τ {n : ℕ} (i : Fin n) :
    σ i.succ ≫ (τ n).hom = (τ (n + 1)).hom ≫ σ i.castSucc := by
  refine hom_ext_fundamental fun r hr0 hr1 ↦ ?_
  lift r to ℕ using hr0
  have hr' : r < n + 2 := by exact_mod_cast hr1
  rcases eq_or_ne r 0 with rfl | hrpos
  · have hsub := map_sub_len_succ (σ i.castSucc) ((n : ℤ) + 1)
    rw [len_mk, len_mk, Nat.cast_add, Nat.cast_one,
      show ((n : ℤ) + 1) - (((n : ℤ) + 1) + 1) = -1 by ring] at hsub
    have h0 : σ i.succ (0 : ℤ) = 0 := by simpa using σ_coe_fin i.succ (0 : Fin (n + 2))
    have hn : σ i.castSucc ((n : ℤ) + 1) = n := by
      simpa using σ_coe_fin i.castSucc (Fin.last (n + 1))
    simp only [comp_apply, τ_hom_apply, Nat.cast_zero, zero_sub, h0, hsub, hn]; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos
    have hk : k < n + 2 := by omega
    simp only [comp_apply, τ_hom_apply, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring]
    change σ i.succ ((⟨k + 1, hr'⟩ : Fin (n + 2)).val : ℤ) - 1 =
      σ i.castSucc ((⟨k, hk⟩ : Fin (n + 2)).val : ℤ)
    rw [σ_coe_fin, σ_coe_fin]
    simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp <;> omega

/-- Third paracyclic relation (`0 < i.val` form): for `i : Fin (n + 1)` with `0 < i.val`,
`σ i ≫ τ_n = τ_{n+1} ≫ σ (i.pred _).castSucc`. -/
@[reassoc]
theorem σ_comp_τ_of_pos {n : ℕ} (i : Fin (n + 1)) (hi : 0 < i.val) :
    σ i ≫ (τ n).hom = (τ (n + 1)).hom ≫ σ (i.pred (Fin.pos_iff_ne_zero.mp hi)).castSucc := by
  conv_lhs => rw [← Fin.succ_pred i (Fin.pos_iff_ne_zero.mp hi)]
  exact σ_succ_comp_τ _

/-- Fourth paracyclic relation: `σ 0 ≫ τ_n = (τ_{n+1} ≫ τ_{n+1}) ≫ σ (Fin.last n)`. -/
@[reassoc]
theorem σ_zero_comp_τ (n : ℕ) :
    σ (0 : Fin (n + 1)) ≫ (τ n).hom =
      ((τ (n + 1)).hom ≫ (τ (n + 1)).hom) ≫ σ (Fin.last n) := by
  refine hom_ext_fundamental fun r hr0 hr1 ↦ ?_
  lift r to ℕ using hr0
  have hr' : r < n + 2 := by exact_mod_cast hr1
  rcases r with _ | _ | k
  · have h0 : σ (0 : Fin (n + 1)) (0 : ℤ) = 0 := by simpa using σ_coe_fin 0 (0 : Fin (n + 2))
    have hsub := map_sub_len_succ (σ (Fin.last n)) (n : ℤ)
    rw [len_mk, len_mk, Nat.cast_add, Nat.cast_one,
      show (n : ℤ) - (((n : ℤ) + 1) + 1) = -2 by ring] at hsub
    have hn : σ (Fin.last n) (n : ℤ) = n := by
      simpa [Fin.predAbove_of_le_castSucc _ _ le_rfl] using
        σ_coe_fin (Fin.last n) (Fin.last n).castSucc
    simp only [comp_apply, τ_hom_apply, Nat.cast_zero, zero_sub, show (-1 : ℤ) - 1 = -2 by ring,
      h0, hsub, hn]; ring
  · have h1 : σ (0 : Fin (n + 1)) (1 : ℤ) = 0 := by
      have hp : (0 : Fin (n + 1)).predAbove (1 : Fin (n + 2)) = 0 := by
        rw [Fin.predAbove_of_castSucc_lt _ _ Fin.zero_lt_one]; exact Fin.pred_one
      simpa [hp] using σ_coe_fin (0 : Fin (n + 1)) (1 : Fin (n + 2))
    have hsub := map_sub_len_succ (σ (Fin.last n)) ((n : ℤ) + 1)
    rw [len_mk, len_mk, Nat.cast_add, Nat.cast_one,
      show ((n : ℤ) + 1) - (((n : ℤ) + 1) + 1) = -1 by ring] at hsub
    have hn1 : σ (Fin.last n) ((n : ℤ) + 1) = n := by
      simpa using σ_coe_fin (Fin.last n) (Fin.last (n + 1))
    simp only [comp_apply, τ_hom_apply, show ((0 + 1 : ℕ) : ℤ) = 1 by norm_num, sub_self, zero_sub,
      h1, hsub, hn1]; ring
  · have hk2 : k + 2 < n + 2 := hr'
    have hk : k < n + 2 := by omega
    have hp1 : ((0 : Fin (n + 1)).predAbove ⟨k + 2, hk2⟩).val = k + 1 := by
      rw [Fin.predAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp)]; simp
    have hp2 : ((Fin.last n).predAbove ⟨k, hk⟩).val = k := by
      rw [Fin.predAbove_of_le_castSucc _ _ (by rw [Fin.le_iff_val_le_val]; simp; omega)]; rfl
    simp only [comp_apply, τ_hom_apply,
      show ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
      show (k : ℤ) + 2 - 1 - 1 = (k : ℤ) by ring]
    change (σ (0 : Fin (n + 1)) (⟨k + 2, hk2⟩ : Fin (n + 2)).val) - 1 =
      σ (Fin.last n) (⟨k, hk⟩ : Fin (n + 2)).val
    rw [σ_coe_fin, σ_coe_fin, hp1, hp2]; push_cast; ring

/-! ### Unique Shift-Simplex Factorization and Automorphisms of `mk 0` -/

private lemma lowerBound_le_of_le {n m : ParacyclicCategory} (f : n ⟶ m) {z y : ℤ}
    (hy : y ≤ f z) : ((y - f 0) / (m.len + 1 : ℤ) - 1) * (n.len + 1 : ℤ) ≤ z := by
  by_contra hlt; push Not at hlt
  set q := (y - f 0) / (m.len + 1 : ℤ) - 1
  have hp : (0 : ℤ) < (m.len + 1 : ℤ) := by positivity
  have hfz : f z ≤ f (q * (n.len + 1 : ℤ)) := f.toOrderHom.monotone (le_of_lt hlt)
  have hfq : f (q * (n.len + 1 : ℤ)) = f 0 + q * (m.len + 1 : ℤ) := by
    simpa using map_add_zsmul_period f 0 q
  have hrem := (Int.emod_add_mul_ediv (y - f 0) (m.len + 1 : ℤ)).symm
  have hmod := Int.emod_nonneg (y - f 0) hp.ne'
  have hmul : (((y - f 0) / (m.len + 1 : ℤ) - 1) * (m.len + 1 : ℤ)) =
      (m.len + 1 : ℤ) * ((y - f 0) / (m.len + 1 : ℤ)) - (m.len + 1 : ℤ) := by ring
  dsimp [q] at hfq; linarith

private lemma exists_le_apply {n m : ParacyclicCategory} (f : n ⟶ m) (y : ℤ) :
    ∃ z : ℤ, y ≤ f z := by
  set q := (y - f 0) / (m.len + 1 : ℤ) + 1
  refine ⟨q * (n.len + 1 : ℤ), ?_⟩
  have hp : (0 : ℤ) < (m.len + 1 : ℤ) := by positivity
  have hfq : f (q * (n.len + 1 : ℤ)) = f 0 + q * (m.len + 1 : ℤ) := by
    simpa using map_add_zsmul_period f 0 q
  have hrem := Int.emod_add_mul_ediv (y - f 0) (m.len + 1 : ℤ)
  have hlt := Int.emod_lt_of_pos (y - f 0) hp
  have hmul : (((y - f 0) / (m.len + 1 : ℤ) + 1) * (m.len + 1 : ℤ)) =
      (m.len + 1 : ℤ) * ((y - f 0) / (m.len + 1 : ℤ)) + (m.len + 1 : ℤ) := by ring
  rw [hfq]; dsimp [q]; linarith

/-- Computable lower Galois adjoint `y ↦ min {z : ℤ | y ≤ f z}` of `f : n ⟶ m`. -/
def dualFun {n m : ParacyclicCategory} (f : n ⟶ m) (y : ℤ) : ℤ :=
  (Int.leastOfBdd (((y - f 0) / (m.len + 1 : ℤ) - 1) * (n.len + 1 : ℤ))
    (fun _ hz ↦ lowerBound_le_of_le f hz) (exists_le_apply f y)).val

/-- Galois connection characterizing `dualFun f`: `dualFun f y ≤ z ↔ y ≤ f z`. -/
@[simp, grind =]
theorem dualFun_le_iff {n m : ParacyclicCategory} (f : n ⟶ m) (y z : ℤ) :
    dualFun f y ≤ z ↔ y ≤ f z := by
  have hleast := Int.isLeast_coe_leastOfBdd
    (((y - f 0) / (m.len + 1 : ℤ) - 1) * (n.len + 1 : ℤ))
    (fun _ hz ↦ lowerBound_le_of_le f hz) (exists_le_apply f y)
  exact ⟨fun h ↦ le_trans hleast.1 (f.toOrderHom.monotone h), fun h ↦ hleast.2 h⟩

/-- Strict-inequality form of the Galois connection for `dualFun f`. -/
theorem lt_dualFun_iff {n m : ParacyclicCategory} (f : n ⟶ m) (y z : ℤ) :
    z < dualFun f y ↔ f z < y := by rw [← not_le, dualFun_le_iff, not_le]

/-- Threshold characterization: `dualFun f y = k ↔ f (k - 1) < y ∧ y ≤ f k`. -/
theorem dualFun_eq_iff {n m : ParacyclicCategory} (f : n ⟶ m) (y k : ℤ) :
    dualFun f y = k ↔ f (k - 1) < y ∧ y ≤ f k := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨(lt_dualFun_iff f y (dualFun f y - 1)).mp (by omega),
      (dualFun_le_iff f y (dualFun f y)).mp le_rfl⟩
  · have hle := (dualFun_le_iff f y k).mpr h2
    have hlt := (lt_dualFun_iff f y (k - 1)).mpr h1; omega

/-- The unique threshold integer `k = dualFun f 0` satisfying `f (k - 1) < 0 ≤ f k`. -/
@[expose] def zeroThreshold {n m : ParacyclicCategory} (f : n ⟶ m) : ℤ := dualFun f 0

/-- Explicit definition of `zeroThreshold f` as `dualFun f 0`. -/
theorem zeroThreshold_def {n m : ParacyclicCategory} (f : n ⟶ m) :
    zeroThreshold f = dualFun f 0 := (rfl)

/-- Defining inequalities `f (zeroThreshold f - 1) < 0 ≤ f (zeroThreshold f)`. -/
theorem zeroThreshold_spec {n m : ParacyclicCategory} (f : n ⟶ m) :
    f (zeroThreshold f - 1) < 0 ∧ 0 ≤ f (zeroThreshold f) :=
  (dualFun_eq_iff f 0 (zeroThreshold f)).mp rfl

/-- Characterization of `zeroThreshold f` by `f (k - 1) < 0 ∧ 0 ≤ f k`. -/
theorem zeroThreshold_eq_iff {n m : ParacyclicCategory} (f : n ⟶ m) (k : ℤ) :
    zeroThreshold f = k ↔ f (k - 1) < 0 ∧ 0 ≤ f k := dualFun_eq_iff f 0 k

private lemma simplexPart_bounds {n m : ParacyclicCategory} (f : n ⟶ m) (i : Fin (n.len + 1)) :
    0 ≤ f (i.val + zeroThreshold f) ∧ f (i.val + zeroThreshold f) < (m.len + 1 : ℤ) := by
  obtain ⟨hneg, hnonneg⟩ := zeroThreshold_spec f
  refine ⟨le_trans hnonneg (f.toOrderHom.monotone (by omega)), ?_⟩
  have hi : (i.val : ℤ) < (n.len + 1 : ℤ) := by exact_mod_cast i.isLt
  calc f (i.val + zeroThreshold f)
      ≤ f ((zeroThreshold f - 1) + (n.len + 1 : ℤ)) := f.toOrderHom.monotone (by omega)
    _ = f (zeroThreshold f - 1) + (m.len + 1 : ℤ) := map_add_len_succ f _
    _ < (m.len + 1 : ℤ) := by linarith

/-- The canonical simplex component `⦋n.len⦌ ⟶ ⦋m.len⦌` of a paracyclic morphism `f : n ⟶ m`,
sending `i : Fin (n.len + 1)` to `f (i + zeroThreshold f) ∈ Fin (m.len + 1)`. -/
def simplexPart {n m : ParacyclicCategory} (f : n ⟶ m) : ⦋n.len⦌ ⟶ ⦋m.len⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i ↦ ⟨(f (i.val + zeroThreshold f)).toNat, by
        obtain ⟨h0, h1⟩ := simplexPart_bounds f i; omega⟩
      monotone' := fun i j hij ↦ by
        rw [Fin.le_iff_val_le_val, ← Int.ofNat_le]; dsimp only
        rw [Int.toNat_of_nonneg (simplexPart_bounds f i).1,
          Int.toNat_of_nonneg (simplexPart_bounds f j).1]
        have hij' : (i.val : ℤ) ≤ j.val := by exact_mod_cast hij
        exact f.toOrderHom.monotone (by linarith) }

@[simp, grind =]
theorem coe_simplexPart_apply {n m : ParacyclicCategory} (f : n ⟶ m) (i : Fin (n.len + 1)) :
    (((simplexPart f).toOrderHom i).val : ℤ) = f (i.val + zeroThreshold f) :=
  Int.toNat_of_nonneg (simplexPart_bounds f i).1

/-- Canonical factorization `f = (τPow n (zeroThreshold f)).hom ≫ ofSimplexHom (simplexPart f)`. -/
theorem eq_τPow_comp_ofSimplexHom {n m : ℕ} (f : mk n ⟶ mk m) :
    f = (τPow n (zeroThreshold f)).hom ≫ ofSimplexHom (simplexPart f) := by
  have heq : (τPow n (-zeroThreshold f)).hom ≫ f = ofSimplexHom (simplexPart f) :=
    hom_ext_fundamental fun r hr0 hr1 ↦ by
      lift r to ℕ using hr0
      let i : Fin (n + 1) := ⟨r, by exact_mod_cast hr1⟩
      simp only [comp_apply, τPow_hom_apply, sub_neg_eq_add]
      exact (coe_simplexPart_apply f i).symm.trans (ofSimplexHom_coe_fin (simplexPart f) i).symm
  rw [← heq, ← Category.assoc, τPow_hom_comp, add_neg_cancel, τPow_zero, Iso.refl_hom,
    Category.id_comp]

/-- Canonical factorization
`f = (τPow n (zeroThreshold f)).hom ≫ toParacyclic.map (simplexPart f)`. -/
theorem eq_τPow_comp_toParacyclic {n m : ℕ} (f : mk n ⟶ mk m) :
    f = (τPow n (zeroThreshold f)).hom ≫ toParacyclic.map (simplexPart f) :=
  eq_τPow_comp_ofSimplexHom f

@[simp, grind =]
theorem zeroThreshold_τPow_comp_ofSimplexHom {n m : ℕ} (a : ℤ) (g : ⦋n⦌ ⟶ ⦋m⦌) :
    zeroThreshold ((τPow n a).hom ≫ ofSimplexHom g) = a := by
  rw [zeroThreshold_eq_iff]
  change (ofSimplexHom g) ((a - 1) - a) < 0 ∧ 0 ≤ (ofSimplexHom g) (a - a)
  rw [sub_self, show (a - 1) - a = (n : ℤ) - ((n : ℤ) + 1) by ring]
  have hb0 := toParacyclic_map_apply_of_bounds g (r := 0) le_rfl (by positivity)
  have hbn := toParacyclic_map_apply_of_bounds g (r := n) (Nat.cast_nonneg _)
    (by change (n : ℤ) < (n : ℤ) + 1; linarith)
  have hbn' : (ofSimplexHom g) (n : ℤ) < (m : ℤ) + 1 := hbn.2
  have hb0' : 0 ≤ (ofSimplexHom g) 0 := hb0.1
  have hsub := map_sub_len_succ (ofSimplexHom g) (n : ℤ)
  change (ofSimplexHom g) ((n : ℤ) - ((n : ℤ) + 1)) =
      (ofSimplexHom g) (n : ℤ) - ((m : ℤ) + 1) at hsub
  rw [hsub]; exact ⟨by linarith, hb0'⟩

/-- Threshold of a shift-simplex composite `(τPow n a).hom ≫ toParacyclic.map g`. -/
theorem zeroThreshold_τPow_comp_toParacyclic {n m : ℕ} (a : ℤ) (g : ⦋n⦌ ⟶ ⦋m⦌) :
    zeroThreshold ((τPow n a).hom ≫ toParacyclic.map g) = a :=
  zeroThreshold_τPow_comp_ofSimplexHom a g

@[simp, grind =]
theorem simplexPart_τPow_comp_ofSimplexHom {n m : ℕ} (a : ℤ) (g : ⦋n⦌ ⟶ ⦋m⦌) :
    simplexPart ((τPow n a).hom ≫ ofSimplexHom g) = g := by
  apply toParacyclic.map_injective
  have hfac := eq_τPow_comp_ofSimplexHom ((τPow n a).hom ≫ ofSimplexHom g)
  rw [zeroThreshold_τPow_comp_ofSimplexHom] at hfac
  exact (cancel_epi (τPow n a).hom).mp hfac.symm

/-- Simplex component of a shift-simplex composite `(τPow n a).hom ≫ toParacyclic.map g`. -/
theorem simplexPart_τPow_comp_toParacyclic {n m : ℕ} (a : ℤ) (g : ⦋n⦌ ⟶ ⦋m⦌) :
    simplexPart ((τPow n a).hom ≫ toParacyclic.map g) = g :=
  simplexPart_τPow_comp_ofSimplexHom a g

/-- **Unique Factorization Theorem** for `ParacyclicCategory`: every morphism `f : mk n ⟶ mk m`
factors uniquely as `f = (τPow n (-k)).hom ≫ toParacyclic.map g` with `k : ℤ` and
`g : ⦋n⦌ ⟶ ⦋m⦌` (where `k = -zeroThreshold f`, i.e., `f (-k - 1) < 0 ≤ f (-k)`). -/
theorem existsUnique_factorization {n m : ℕ} (f : mk n ⟶ mk m) :
    ∃! p : ℤ × (⦋n⦌ ⟶ ⦋m⦌), f = (τPow n (-p.1)).hom ≫ toParacyclic.map p.2 := by
  refine ⟨⟨-zeroThreshold f, simplexPart f⟩, by simpa using eq_τPow_comp_toParacyclic f, ?_⟩
  rintro ⟨k, g⟩ hfg
  have hfg' : f = (τPow n (-k)).hom ≫ ofSimplexHom g := hfg
  rw [hfg']
  exact Prod.ext (by rw [zeroThreshold_τPow_comp_ofSimplexHom, neg_neg])
    (simplexPart_τPow_comp_ofSimplexHom (-k) g).symm

/-- Direct-sign form of `existsUnique_factorization`: every `f : mk n ⟶ mk m` factors uniquely as
`f = (τPow n k).hom ≫ toParacyclic.map g`, where `k = zeroThreshold f` (`f (k - 1) < 0 ≤ f k`). -/
theorem existsUnique_τPow_comp_toParacyclic {n m : ℕ} (f : mk n ⟶ mk m) :
    ∃! p : ℤ × (⦋n⦌ ⟶ ⦋m⦌), f = (τPow n p.1).hom ≫ toParacyclic.map p.2 := by
  refine ⟨⟨zeroThreshold f, simplexPart f⟩, eq_τPow_comp_toParacyclic f, ?_⟩
  rintro ⟨k, g⟩ hfg
  have hfg' : f = (τPow n k).hom ≫ ofSimplexHom g := hfg
  rw [hfg']
  exact Prod.ext (zeroThreshold_τPow_comp_ofSimplexHom k g).symm
    (simplexPart_τPow_comp_ofSimplexHom k g).symm

/-- Group isomorphism `Aut (mk 0) ≃* Multiplicative ℤ` sending `τPow 0 k` to `ofAdd k`. -/
@[expose]
def autMkZeroMulEquiv : Aut (mk 0) ≃* Multiplicative ℤ where
  toFun e := Multiplicative.ofAdd (-e.asIso.hom 0)
  invFun k := Aut.of (τPow 0 (Multiplicative.toAdd k))
  left_inv e := by
    ext l
    have hperiod : e.asIso.hom l = e.asIso.hom 0 + l := by
      simpa using map_add_zsmul_period e.asIso.hom 0 l
    change l - -e.asIso.hom 0 = e.asIso.hom l; linarith
  right_inv k := Multiplicative.toAdd.injective (by
    change -(0 - Multiplicative.toAdd k) = Multiplicative.toAdd k; ring)
  map_mul' e₁ e₂ := by
    have hperiod : e₁.asIso.hom (e₂.asIso.hom 0) = e₁.asIso.hom 0 + e₂.asIso.hom 0 := by
      simpa using map_add_zsmul_period e₁.asIso.hom 0 (e₂.asIso.hom 0)
    change Multiplicative.ofAdd (-(e₁.asIso.hom (e₂.asIso.hom 0))) =
      Multiplicative.ofAdd (-e₁.asIso.hom 0) * Multiplicative.ofAdd (-e₂.asIso.hom 0)
    rw [← ofAdd_add, hperiod]; congr 1; ring

@[simp, grind =]
theorem autMkZeroMulEquiv_apply (e : Aut (mk 0)) :
    autMkZeroMulEquiv e = Multiplicative.ofAdd (-e.asIso.hom 0) := (rfl)

@[simp, grind =]
theorem autMkZeroMulEquiv_symm_apply (k : Multiplicative ℤ) :
    autMkZeroMulEquiv.symm k = Aut.of (τPow 0 (Multiplicative.toAdd k)) := (rfl)

/-- `[Nontrivial]` witness: `(τ 0).hom ≠ 𝟙 (mk 0)`. -/
theorem τ_zero_hom_ne_id : (τ 0).hom ≠ 𝟙 (mk 0) := fun h ↦ by
  have h0 := congrArg (fun φ : mk 0 ⟶ mk 0 ↦ φ 0) h; simp at h0

/-- `[Nontrivial]` witness: the automorphism group of `mk 0` in `ParacyclicCategory` is
nontrivial. -/
instance instNontrivialAutMkZero : Nontrivial (Aut (mk 0)) :=
  autMkZeroMulEquiv.symm.injective.nontrivial

/-! ### Universal Property / Presentation of `ParacyclicCategory` -/

section Presentation

variable {C : Type*} [Category* C]

private def isoZPow {X : C} (e : X ≅ X) (k : ℤ) : X ≅ X := ((Aut.of e) ^ k).asIso

private lemma isoZPow_zero {X : C} (e : X ≅ X) : isoZPow e 0 = Iso.refl X := (rfl)

private lemma isoZPow_one {X : C} (e : X ≅ X) : isoZPow e 1 = e := by ext; simp [isoZPow]

private lemma isoZPow_hom_comp {X : C} (e : X ≅ X) (a b : ℤ) :
    (isoZPow e a).hom ≫ (isoZPow e b).hom = (isoZPow e (a + b)).hom := by
  have hhom := congrArg (fun u : Aut X ↦ u.asIso.hom) (zpow_add (Aut.of e) b a)
  dsimp [isoZPow] at hhom ⊢; rw [add_comm a b, hhom]

private lemma comm_τPow_of_closed (FObj : ℕ → C)
    (Gmap : ∀ {a b : SimplexCategory}, (a ⟶ b) → (FObj a.len ⟶ FObj b.len))
    (Fτ : ∀ k : ℕ, FObj k ≅ FObj k) {n m : ℕ} (P : (⦋n⦌ ⟶ ⦋m⦌) → Prop)
    (hclosed : ∀ g : ⦋n⦌ ⟶ ⦋m⦌, P g →
      (∃ g₀ : ⦋n⦌ ⟶ ⦋m⦌, P g₀ ∧ simplexPart (ofSimplexHom g₀ ≫ (τ m).hom) = g) ∧
      P (simplexPart (ofSimplexHom g ≫ (τ m).hom)) ∧
      Gmap g ≫ (Fτ m).hom =
        (isoZPow (Fτ n) (zeroThreshold (ofSimplexHom g ≫ (τ m).hom))).hom ≫
          Gmap (simplexPart (ofSimplexHom g ≫ (τ m).hom)))
    (g : ⦋n⦌ ⟶ ⦋m⦌) (hg : P g) (q : ℤ) :
    P (simplexPart (ofSimplexHom g ≫ (τPow m q).hom)) ∧
    Gmap g ≫ (isoZPow (Fτ m) q).hom =
      (isoZPow (Fτ n) (zeroThreshold (ofSimplexHom g ≫ (τPow m q).hom))).hom ≫
        Gmap (simplexPart (ofSimplexHom g ≫ (τPow m q).hom)) := by
  induction q using Int.induction_on generalizing g with
  | zero =>
    have h0 : ofSimplexHom g ≫ (τPow m 0).hom = (τPow n 0).hom ≫ ofSimplexHom g := by
      rw [τPow_zero, τPow_zero, Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rw [h0, zeroThreshold_τPow_comp_ofSimplexHom, simplexPart_τPow_comp_ofSimplexHom,
      isoZPow_zero, isoZPow_zero, Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact ⟨hg, rfl⟩
  | succ k ih =>
    obtain ⟨hpg₁, hih⟩ := ih g hg
    obtain ⟨_, hpg₂, hh1⟩ := hclosed _ hpg₁
    have hsplit : (isoZPow (Fτ m) ((k : ℤ) + 1)).hom =
        (isoZPow (Fτ m) (k : ℤ)).hom ≫ (Fτ m).hom := by
      simpa [isoZPow_one] using (isoZPow_hom_comp (Fτ m) (k : ℤ) 1).symm
    let f₁ : mk n ⟶ mk m := ofSimplexHom g ≫ (τPow m (k : ℤ)).hom
    let f₂ : mk n ⟶ mk m := ofSimplexHom (simplexPart f₁) ≫ (τ m).hom
    have hf₁ := eq_τPow_comp_ofSimplexHom f₁
    have hf₂ := eq_τPow_comp_ofSimplexHom f₂
    have hcomb : ofSimplexHom g ≫ (τPow m ((k : ℤ) + 1)).hom =
        (τPow n (zeroThreshold f₁ + zeroThreshold f₂)).hom ≫ ofSimplexHom (simplexPart f₂) := by
      calc ofSimplexHom g ≫ (τPow m ((k : ℤ) + 1)).hom
          = f₁ ≫ (τ m).hom := by dsimp [f₁]; rw [Category.assoc, τ_def, τPow_hom_comp]
        _ = ((τPow n (zeroThreshold f₁)).hom ≫ ofSimplexHom (simplexPart f₁)) ≫ (τ m).hom :=
              congrArg (· ≫ (τ m).hom) hf₁
        _ = (τPow n (zeroThreshold f₁)).hom ≫
              ((τPow n (zeroThreshold f₂)).hom ≫ ofSimplexHom (simplexPart f₂)) := by
              rw [Category.assoc]; exact congrArg ((τPow n (zeroThreshold f₁)).hom ≫ ·) hf₂
        _ = (τPow n (zeroThreshold f₁ + zeroThreshold f₂)).hom ≫
              ofSimplexHom (simplexPart f₂) := by rw [← Category.assoc, τPow_hom_comp]
    rw [hcomb, zeroThreshold_τPow_comp_ofSimplexHom, simplexPart_τPow_comp_ofSimplexHom]
    exact ⟨hpg₂, by
      rw [hsplit, ← Category.assoc, hih, Category.assoc, hh1, ← Category.assoc, isoZPow_hom_comp]⟩
  | pred k ih =>
    obtain ⟨hpg_cur, hih⟩ := ih g hg
    let g_cur := simplexPart (ofSimplexHom g ≫ (τPow m (-(k : ℤ))).hom)
    obtain ⟨⟨g₀, hpg₀, hg₀_eq⟩, _⟩ := hclosed g_cur hpg_cur
    let a' := zeroThreshold (ofSimplexHom g₀ ≫ (τ m).hom)
    have hfac' : ofSimplexHom g₀ ≫ (τ m).hom = (τPow n a').hom ≫ ofSimplexHom g_cur := by
      have hf := eq_τPow_comp_ofSimplexHom (ofSimplexHom g₀ ≫ (τ m).hom); rwa [hg₀_eq] at hf
    let a_cur := zeroThreshold (ofSimplexHom g ≫ (τPow m (-(k : ℤ))).hom)
    have hcomb : ofSimplexHom g ≫ (τPow m (-(k : ℤ) - 1)).hom =
        (τPow n (a_cur - a')).hom ≫ ofSimplexHom g₀ := by
      apply (cancel_mono (τ m).hom).mp
      have h1 : (ofSimplexHom g ≫ (τPow m (-(k : ℤ) - 1)).hom) ≫ (τ m).hom =
          ofSimplexHom g ≫ (τPow m (-(k : ℤ))).hom := by
        rw [Category.assoc, τ_def, τPow_hom_comp, show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring]
      have h2 : ((τPow n (a_cur - a')).hom ≫ ofSimplexHom g₀) ≫ (τ m).hom =
          (τPow n a_cur).hom ≫ ofSimplexHom g_cur := by
        rw [Category.assoc, hfac', ← Category.assoc, τPow_hom_comp,
          show a_cur - a' + a' = a_cur by ring]
      rw [h1, h2, ← eq_τPow_comp_ofSimplexHom]
    rw [hcomb, zeroThreshold_τPow_comp_ofSimplexHom, simplexPart_τPow_comp_ofSimplexHom]
    refine ⟨hpg₀, ?_⟩
    obtain ⟨_, _, hh1⟩ := hclosed g₀ hpg₀; rw [hg₀_eq] at hh1
    apply (cancel_mono (Fτ m).hom).mp
    have hsplit : (isoZPow (Fτ m) (-(k : ℤ) - 1)).hom ≫ (Fτ m).hom =
        (isoZPow (Fτ m) (-(k : ℤ))).hom := by
      have hc := isoZPow_hom_comp (Fτ m) (-(k : ℤ) - 1) 1
      rwa [isoZPow_one, show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hc
    have hzsplit : (isoZPow (Fτ n) (a_cur - a')).hom ≫ (isoZPow (Fτ n) a').hom =
        (isoZPow (Fτ n) a_cur).hom := by
      rw [isoZPow_hom_comp, show a_cur - a' + a' = a_cur by ring]
    calc (Gmap g ≫ (isoZPow (Fτ m) (-(k : ℤ) - 1)).hom) ≫ (Fτ m).hom
        = Gmap g ≫ (isoZPow (Fτ m) (-(k : ℤ))).hom := by rw [Category.assoc, hsplit]
      _ = ((isoZPow (Fτ n) (a_cur - a')).hom ≫ (isoZPow (Fτ n) a').hom) ≫ Gmap g_cur := by
            rw [hih, ← hzsplit]
      _ = ((isoZPow (Fτ n) (a_cur - a')).hom ≫ Gmap g₀) ≫ (Fτ m).hom := by
            rw [Category.assoc, ← hh1, Category.assoc]

private noncomputable def liftSimplexQuiverFunctor (FObj : ℕ → C)
    (Fδ : ∀ {n : ℕ}, Fin (n + 2) → (FObj n ⟶ FObj (n + 1)))
    (Fσ : ∀ {n : ℕ}, Fin (n + 1) → (FObj (n + 1) ⟶ FObj n)) :
    FreeSimplexQuiver ⥤q C where
  obj := FObj
  map := fun | FreeSimplexQuiver.Hom.δ i => Fδ i | FreeSimplexQuiver.Hom.σ i => Fσ i

private noncomputable def liftSimplexMap (FObj : ℕ → C)
    (Fδ : ∀ {n : ℕ}, Fin (n + 2) → (FObj n ⟶ FObj (n + 1)))
    (Fσ : ∀ {n : ℕ}, Fin (n + 1) → (FObj (n + 1) ⟶ FObj n))
    (hδδ : ∀ {n : ℕ} {i j : Fin (n + 2)}, i ≤ j → Fδ i ≫ Fδ j.succ = Fδ j ≫ Fδ i.castSucc)
    (hδσ_le : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
      Fδ i.castSucc ≫ Fσ j.succ = Fσ j ≫ Fδ i)
    (hδσ_self : ∀ {n : ℕ} {i : Fin (n + 1)}, Fδ i.castSucc ≫ Fσ i = 𝟙 (FObj n))
    (hδσ_succ : ∀ {n : ℕ} {i : Fin (n + 1)}, Fδ i.succ ≫ Fσ i = 𝟙 (FObj n))
    (hδσ_gt : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
      Fδ i.succ ≫ Fσ j.castSucc = Fσ j ≫ Fδ i)
    (hσσ : ∀ {n : ℕ} {i j : Fin (n + 1)}, i ≤ j → Fσ i.castSucc ≫ Fσ j = Fσ j.succ ≫ Fσ i)
    {a b : SimplexCategory} (g : a ⟶ b) : FObj a.len ⟶ FObj b.len :=
  let φ := liftSimplexQuiverFunctor FObj Fδ Fσ
  let Q : CategoryTheory.Quotient FreeSimplexQuiver.homRel ⥤ C :=
    CategoryTheory.Quotient.lift FreeSimplexQuiver.homRel (Paths.lift φ) (fun _ _ _ _ h ↦ by
      have hφδ : ∀ {n : ℕ} (i : Fin (n + 2)),
          (Paths.lift φ).map ((Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.δ i)) = Fδ i :=
        fun i ↦ Paths.lift_toPath φ (FreeSimplexQuiver.δ i)
      have hφσ : ∀ {n : ℕ} (i : Fin (n + 1)),
          (Paths.lift φ).map ((Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.σ i)) = Fσ i :=
        fun i ↦ Paths.lift_toPath φ (FreeSimplexQuiver.σ i)
      rcases h with H | H | _ | _ | H | H
      · rw [(Paths.lift φ).map_comp, hφδ, hφδ, (Paths.lift φ).map_comp, hφδ, hφδ]; exact hδδ H
      · rw [(Paths.lift φ).map_comp, hφδ, hφσ, (Paths.lift φ).map_comp, hφσ, hφδ]; exact hδσ_le H
      · rw [(Paths.lift φ).map_comp, hφδ, hφσ, (Paths.lift φ).map_id]; exact hδσ_self
      · rw [(Paths.lift φ).map_comp, hφδ, hφσ, (Paths.lift φ).map_id]; exact hδσ_succ
      · rw [(Paths.lift φ).map_comp, hφδ, hφσ, (Paths.lift φ).map_comp, hφσ, hφδ]; exact hδσ_gt H
      · rw [(Paths.lift φ).map_comp, hφσ, hφσ, (Paths.lift φ).map_comp, hφσ, hφσ]; exact hσσ H)
  (SimplexCategoryGenRel.fromSimplexCategory ⋙ Q).map g

section LiftSimplexLemmas

variable (FObj : ℕ → C)
  (Fδ : ∀ {n : ℕ}, Fin (n + 2) → (FObj n ⟶ FObj (n + 1)))
  (Fσ : ∀ {n : ℕ}, Fin (n + 1) → (FObj (n + 1) ⟶ FObj n))
  (hδδ : ∀ {n : ℕ} {i j : Fin (n + 2)}, i ≤ j → Fδ i ≫ Fδ j.succ = Fδ j ≫ Fδ i.castSucc)
  (hδσ_le : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
    Fδ i.castSucc ≫ Fσ j.succ = Fσ j ≫ Fδ i)
  (hδσ_self : ∀ {n : ℕ} {i : Fin (n + 1)}, Fδ i.castSucc ≫ Fσ i = 𝟙 (FObj n))
  (hδσ_succ : ∀ {n : ℕ} {i : Fin (n + 1)}, Fδ i.succ ≫ Fσ i = 𝟙 (FObj n))
  (hδσ_gt : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
    Fδ i.succ ≫ Fσ j.castSucc = Fσ j ≫ Fδ i)
  (hσσ : ∀ {n : ℕ} {i j : Fin (n + 1)}, i ≤ j → Fσ i.castSucc ≫ Fσ j = Fσ j.succ ≫ Fσ i)

private lemma liftSimplexMap_id (a : SimplexCategory) :
    liftSimplexMap FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ (𝟙 a) = 𝟙 (FObj a.len) := by
  unfold liftSimplexMap; exact Functor.map_id _ a

private lemma liftSimplexMap_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    liftSimplexMap FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ (f ≫ g) =
      liftSimplexMap FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ f ≫
        liftSimplexMap FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ g := by
  unfold liftSimplexMap; exact Functor.map_comp _ f g

private lemma liftSimplexMap_δ {n : ℕ} (i : Fin (n + 2)) :
    liftSimplexMap FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ (SimplexCategory.δ i) =
      Fδ i := by
  unfold liftSimplexMap
  refine (congrArg _ (SimplexCategoryGenRel.fromSimplexCategory_map_δ i)).trans ?_
  exact Paths.lift_toPath (liftSimplexQuiverFunctor FObj Fδ Fσ) (FreeSimplexQuiver.δ i)

private lemma liftSimplexMap_σ {n : ℕ} (i : Fin (n + 1)) :
    liftSimplexMap FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ (SimplexCategory.σ i) =
      Fσ i := by
  unfold liftSimplexMap
  refine (congrArg _ (SimplexCategoryGenRel.fromSimplexCategory_map_σ i)).trans ?_
  exact Paths.lift_toPath (liftSimplexQuiverFunctor FObj Fδ Fσ) (FreeSimplexQuiver.σ i)

private lemma liftSimplexMap_comm_τPow (Fτ : ∀ n : ℕ, FObj n ≅ FObj n)
    (hτ_δ_pos : ∀ {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i.val),
      Fδ i ≫ (Fτ (n + 1)).hom = (Fτ n).hom ≫ Fδ (i.pred (Fin.pos_iff_ne_zero.mp hi)).castSucc)
    (hτ_δ_zero : ∀ n : ℕ, Fδ (0 : Fin (n + 2)) ≫ (Fτ (n + 1)).hom = Fδ (Fin.last (n + 1)))
    (hτ_σ_pos : ∀ {n : ℕ} (i : Fin (n + 1)) (hi : 0 < i.val),
      Fσ i ≫ (Fτ n).hom = (Fτ (n + 1)).hom ≫ Fσ (i.pred (Fin.pos_iff_ne_zero.mp hi)).castSucc)
    (hτ_σ_zero : ∀ n : ℕ,
      Fσ (0 : Fin (n + 1)) ≫ (Fτ n).hom = ((Fτ (n + 1)).hom ≫ (Fτ (n + 1)).hom) ≫ Fσ (Fin.last n))
    {a b : SimplexCategory} (g : a ⟶ b) (q : ℤ) :
    let Gmap : ∀ {x y : SimplexCategory}, (x ⟶ y) → (FObj x.len ⟶ FObj y.len) :=
      liftSimplexMap FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ
    Gmap g ≫ (isoZPow (Fτ b.len) q).hom =
      (isoZPow (Fτ a.len) (zeroThreshold (ofSimplexHom g ≫ (τPow b.len q).hom))).hom ≫
        Gmap (simplexPart (ofSimplexHom g ≫ (τPow b.len q).hom)) := by
  let Gmap : ∀ {x y : SimplexCategory}, (x ⟶ y) → (FObj x.len ⟶ FObj y.len) :=
    liftSimplexMap FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ
  have hGid : ∀ x : SimplexCategory, Gmap (𝟙 x) = 𝟙 (FObj x.len) :=
    liftSimplexMap_id FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ
  have hGcomp : ∀ {x y z : SimplexCategory} (u : x ⟶ y) (v : y ⟶ z),
      Gmap (u ≫ v) = Gmap u ≫ Gmap v :=
    liftSimplexMap_comp FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ
  have hGδ : ∀ {n : ℕ} (i : Fin (n + 2)), Gmap (SimplexCategory.δ i) = Fδ i :=
    fun i ↦ liftSimplexMap_δ FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ i
  have hGσ : ∀ {n : ℕ} (i : Fin (n + 1)), Gmap (SimplexCategory.σ i) = Fσ i :=
    fun i ↦ liftSimplexMap_σ FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ i
  let W : MorphismProperty SimplexCategory := fun a b g ↦ ∀ q : ℤ,
    Gmap g ≫ (isoZPow (Fτ b.len) q).hom =
      (isoZPow (Fτ a.len) (zeroThreshold (ofSimplexHom g ≫ (τPow b.len q).hom))).hom ≫
        Gmap (simplexPart (ofSimplexHom g ≫ (τPow b.len q).hom))
  have : W.IsMultiplicative :=
    { id_mem := fun a q ↦ by
        have hid : ofSimplexHom (𝟙 a) ≫ (τPow a.len q).hom =
            (τPow a.len q).hom ≫ ofSimplexHom (𝟙 ⦋a.len⦌) := by
          rw [ofSimplexHom_id a]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
        dsimp only [W]
        rw [hGid a, Category.id_comp, hid, zeroThreshold_τPow_comp_ofSimplexHom,
          simplexPart_τPow_comp_ofSimplexHom, hGid ⦋a.len⦌]
        exact (Category.comp_id _).symm
      comp_mem := fun {a b c} g₁ g₂ hg₁ hg₂ q ↦ by
        let f₂ : mk b.len ⟶ mk c.len := ofSimplexHom g₂ ≫ (τPow c.len q).hom
        let f₁ : mk a.len ⟶ mk b.len := ofSimplexHom g₁ ≫ (τPow b.len (zeroThreshold f₂)).hom
        have hcomb : ofSimplexHom (g₁ ≫ g₂) ≫ (τPow c.len q).hom =
            (τPow a.len (zeroThreshold f₁)).hom ≫
              ofSimplexHom (simplexPart f₁ ≫ simplexPart f₂) := by
          rw [ofSimplexHom_comp, Category.assoc]
          refine (congrArg (ofSimplexHom g₁ ≫ ·) (eq_τPow_comp_ofSimplexHom f₂)).trans ?_
          rw [← Category.assoc]
          refine (congrArg (· ≫ ofSimplexHom (simplexPart f₂))
            (eq_τPow_comp_ofSimplexHom f₁)).trans ?_
          rw [Category.assoc, ← ofSimplexHom_comp]
        dsimp only [W] at hg₁ hg₂ ⊢
        calc Gmap (g₁ ≫ g₂) ≫ (isoZPow (Fτ c.len) q).hom
            = (Gmap g₁ ≫ (isoZPow (Fτ b.len) (zeroThreshold f₂)).hom) ≫
                Gmap (simplexPart f₂) := by rw [hGcomp, Category.assoc, hg₂ q, Category.assoc]
          _ = _ := by
                rw [hg₁ (zeroThreshold f₂), Category.assoc, ← hGcomp, hcomb,
                  zeroThreshold_τPow_comp_ofSimplexHom, simplexPart_τPow_comp_ofSimplexHom] }
  have hW := SimplexCategory.morphismProperty_eq_top W
    (fun {n} i q ↦ by
      have hd0 : ofSimplexHom (SimplexCategory.δ (0 : Fin (n + 2))) ≫ (τ (n + 1)).hom =
          (τPow n 0).hom ≫ ofSimplexHom (SimplexCategory.δ (Fin.last (n + 1))) := by
        rw [τPow_zero, Iso.refl_hom, Category.id_comp]; exact δ_zero_comp_τ n
      refine (comm_τPow_of_closed FObj Gmap Fτ
        (fun h : ⦋n⦌ ⟶ ⦋n + 1⦌ ↦ ∃ j : Fin (n + 2), h = SimplexCategory.δ j)
        (fun _ ⟨j, hj⟩ ↦ ?_) (SimplexCategory.δ i) ⟨i, rfl⟩ q).2
      subst hj; refine ⟨?_, ?_⟩
      · cases j using Fin.lastCases with
        | last => exact ⟨SimplexCategory.δ 0, ⟨0, rfl⟩,
            by rw [hd0, simplexPart_τPow_comp_ofSimplexHom]⟩
        | cast k =>
          have hdk : ofSimplexHom (SimplexCategory.δ k.succ) ≫ (τ (n + 1)).hom =
              (τPow n 1).hom ≫ ofSimplexHom (SimplexCategory.δ k.castSucc) := δ_succ_comp_τ k
          exact ⟨SimplexCategory.δ k.succ, ⟨k.succ, rfl⟩,
            by rw [hdk, simplexPart_τPow_comp_ofSimplexHom]⟩
      · rcases eq_or_ne j 0 with rfl | hne
        · rw [hd0, zeroThreshold_τPow_comp_ofSimplexHom, simplexPart_τPow_comp_ofSimplexHom,
            isoZPow_zero, Iso.refl_hom, hGδ, hGδ, Category.id_comp]
          exact ⟨⟨Fin.last (n + 1), rfl⟩, hτ_δ_zero n⟩
        · have hj : 0 < j.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
          have hdj : ofSimplexHom (SimplexCategory.δ j) ≫ (τ (n + 1)).hom =
              (τPow n 1).hom ≫
                ofSimplexHom (SimplexCategory.δ (j.pred (Fin.pos_iff_ne_zero.mp hj)).castSucc) :=
            δ_comp_τ_of_pos j hj
          rw [hdj, zeroThreshold_τPow_comp_ofSimplexHom, simplexPart_τPow_comp_ofSimplexHom,
            isoZPow_one, hGδ, hGδ]
          exact ⟨⟨(j.pred hne).castSucc, rfl⟩, hτ_δ_pos j hj⟩)
    (fun {n} i q ↦ by
      have hs0 : ofSimplexHom (SimplexCategory.σ (0 : Fin (n + 1))) ≫ (τ n).hom =
          (τPow (n + 1) 2).hom ≫ ofSimplexHom (SimplexCategory.σ (Fin.last n)) := by
        refine (σ_zero_comp_τ n).trans ?_
        have h2 : (τ (n + 1)).hom ≫ (τ (n + 1)).hom = (τPow (n + 1) 2).hom := by
          change (τPow (n + 1) 1).hom ≫ (τPow (n + 1) 1).hom = (τPow (n + 1) (1 + 1)).hom
          exact τPow_hom_comp (n + 1) 1 1
        exact congrArg (· ≫ _) h2
      refine (comm_τPow_of_closed FObj Gmap Fτ
        (fun h : ⦋n + 1⦌ ⟶ ⦋n⦌ ↦ ∃ j : Fin (n + 1), h = SimplexCategory.σ j)
        (fun _ ⟨j, hj⟩ ↦ ?_) (SimplexCategory.σ i) ⟨i, rfl⟩ q).2
      subst hj; refine ⟨?_, ?_⟩
      · cases j using Fin.lastCases with
        | last => exact ⟨SimplexCategory.σ 0, ⟨0, rfl⟩,
            by rw [hs0, simplexPart_τPow_comp_ofSimplexHom]⟩
        | cast k =>
          have hsk : ofSimplexHom (SimplexCategory.σ k.succ) ≫ (τ n).hom =
              (τPow (n + 1) 1).hom ≫ ofSimplexHom (SimplexCategory.σ k.castSucc) := σ_succ_comp_τ k
          exact ⟨SimplexCategory.σ k.succ, ⟨k.succ, rfl⟩,
            by rw [hsk, simplexPart_τPow_comp_ofSimplexHom]⟩
      · rcases eq_or_ne j 0 with rfl | hne
        · have hz2 : (isoZPow (Fτ (n + 1)) 2).hom = (Fτ (n + 1)).hom ≫ (Fτ (n + 1)).hom := by
            simpa [isoZPow_one] using (isoZPow_hom_comp (Fτ (n + 1)) 1 1).symm
          rw [hs0, zeroThreshold_τPow_comp_ofSimplexHom, simplexPart_τPow_comp_ofSimplexHom,
            hz2, hGσ, hGσ]
          exact ⟨⟨Fin.last n, rfl⟩, hτ_σ_zero n⟩
        · have hj : 0 < j.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
          have hsj : ofSimplexHom (SimplexCategory.σ j) ≫ (τ n).hom =
              (τPow (n + 1) 1).hom ≫
                ofSimplexHom (SimplexCategory.σ (j.pred (Fin.pos_iff_ne_zero.mp hj)).castSucc) :=
            σ_comp_τ_of_pos j hj
          rw [hsj, zeroThreshold_τPow_comp_ofSimplexHom, simplexPart_τPow_comp_ofSimplexHom,
            isoZPow_one, hGσ, hGσ]
          exact ⟨⟨(j.pred hne).castSucc, rfl⟩, hτ_σ_pos j hj⟩)
  exact (hW ▸ trivial : W g) q

end LiftSimplexLemmas

/-- Two functors `F₁ F₂ : ParacyclicCategory ⥤ C` agreeing on objects and on `δ`, `σ`, `τ` are
equal. -/
theorem functor_ext_of_generators {F₁ F₂ : ParacyclicCategory ⥤ C}
    (hObj : ∀ n : ℕ, F₁.obj (mk n) = F₂.obj (mk n))
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)),
      F₁.map (δ i) = eqToHom (hObj n) ≫ F₂.map (δ i) ≫ eqToHom (hObj (n + 1)).symm)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)),
      F₁.map (σ i) = eqToHom (hObj (n + 1)) ≫ F₂.map (σ i) ≫ eqToHom (hObj n).symm)
    (hτ : ∀ n : ℕ,
      F₁.map (τ n).hom = eqToHom (hObj n) ≫ F₂.map (τ n).hom ≫ eqToHom (hObj n).symm) :
    F₁ = F₂ := by
  refine CategoryTheory.Functor.ext (fun x ↦ hObj x.len) (fun x y f ↦ ?_)
  cases x with | mk n => cases y with | mk m =>
  have hτPow : ∀ k : ℤ,
      F₁.map (τPow n k).hom = eqToHom (hObj n) ≫ F₂.map (τPow n k).hom ≫ eqToHom (hObj n).symm := by
    intro k; induction k using Int.induction_on with
    | zero => rw [τPow_zero, Iso.refl_hom, F₁.map_id, F₂.map_id]; simp
    | succ q ih =>
      rw [show (τPow n ((q : ℤ) + 1)).hom = (τPow n (q : ℤ)).hom ≫ (τ n).hom by
        rw [τ_def, τPow_hom_comp], F₁.map_comp, F₂.map_comp, ih, hτ n]; simp [Category.assoc]
    | pred q ih =>
      apply (cancel_mono (F₁.map (τ n).hom)).mp
      have hsplit : (τPow n (-(q : ℤ) - 1)).hom ≫ (τ n).hom = (τPow n (-(q : ℤ))).hom := by
        rw [τ_def, τPow_hom_comp, show -(q : ℤ) - 1 + 1 = -(q : ℤ) by ring]
      rw [← F₁.map_comp, hsplit, ih, hτ n]
      calc eqToHom (hObj n) ≫ F₂.map (τPow n (-(q : ℤ))).hom ≫ eqToHom (hObj n).symm
          = eqToHom (hObj n) ≫ (F₂.map (τPow n (-(q : ℤ) - 1)).hom ≫ F₂.map (τ n).hom) ≫
              eqToHom (hObj n).symm := by rw [← F₂.map_comp, hsplit]
        _ = _ := by simp [Category.assoc]
  let W : MorphismProperty SimplexCategory := fun a b g ↦
    F₁.map (ofSimplexHom g) =
      eqToHom (hObj a.len) ≫ F₂.map (ofSimplexHom g) ≫ eqToHom (hObj b.len).symm
  have : W.IsMultiplicative :=
    { id_mem := fun a ↦ by dsimp [W]; rw [ofSimplexHom_id, F₁.map_id, F₂.map_id]; simp
      comp_mem := fun {a b c} g₁ g₂ hg₁ hg₂ ↦ by
        dsimp [W] at hg₁ hg₂ ⊢
        rw [ofSimplexHom_comp, F₁.map_comp, F₂.map_comp, hg₁, hg₂]; simp [Category.assoc] }
  have hW := SimplexCategory.morphismProperty_eq_top W (fun i ↦ hδ i) (fun i ↦ hσ i)
  have hfac := eq_τPow_comp_ofSimplexHom f
  conv_lhs => rw [hfac]
  conv_rhs => rw [hfac]
  rw [F₁.map_comp, F₂.map_comp, hτPow, (hW ▸ trivial : W (simplexPart f))]; simp [Category.assoc]

section LiftLemmas

variable (FObj : ℕ → C)
  (Fδ : ∀ {n : ℕ}, Fin (n + 2) → (FObj n ⟶ FObj (n + 1)))
  (Fσ : ∀ {n : ℕ}, Fin (n + 1) → (FObj (n + 1) ⟶ FObj n))
  (Fτ : ∀ n : ℕ, FObj n ≅ FObj n)
  (hδδ : ∀ {n : ℕ} {i j : Fin (n + 2)}, i ≤ j → Fδ i ≫ Fδ j.succ = Fδ j ≫ Fδ i.castSucc)
  (hδσ_le : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
    Fδ i.castSucc ≫ Fσ j.succ = Fσ j ≫ Fδ i)
  (hδσ_self : ∀ {n : ℕ} {i : Fin (n + 1)}, Fδ i.castSucc ≫ Fσ i = 𝟙 (FObj n))
  (hδσ_succ : ∀ {n : ℕ} {i : Fin (n + 1)}, Fδ i.succ ≫ Fσ i = 𝟙 (FObj n))
  (hδσ_gt : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
    Fδ i.succ ≫ Fσ j.castSucc = Fσ j ≫ Fδ i)
  (hσσ : ∀ {n : ℕ} {i j : Fin (n + 1)}, i ≤ j → Fσ i.castSucc ≫ Fσ j = Fσ j.succ ≫ Fσ i)

/-- Underlying morphism action `(x ⟶ y) → (FObj x.len ⟶ FObj y.len)` of
`ParacyclicCategory.lift`. -/
noncomputable def liftMap {x y : ParacyclicCategory} (f : x ⟶ y) : FObj x.len ⟶ FObj y.len :=
  (isoZPow (Fτ x.len) (zeroThreshold f)).hom ≫
    liftSimplexMap FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ (simplexPart f)

variable
  (hτ_δ_pos : ∀ {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i.val),
    Fδ i ≫ (Fτ (n + 1)).hom = (Fτ n).hom ≫ Fδ (i.pred (Fin.pos_iff_ne_zero.mp hi)).castSucc)
  (hτ_δ_zero : ∀ n : ℕ, Fδ (0 : Fin (n + 2)) ≫ (Fτ (n + 1)).hom = Fδ (Fin.last (n + 1)))
  (hτ_σ_pos : ∀ {n : ℕ} (i : Fin (n + 1)) (hi : 0 < i.val),
    Fσ i ≫ (Fτ n).hom = (Fτ (n + 1)).hom ≫ Fσ (i.pred (Fin.pos_iff_ne_zero.mp hi)).castSucc)
  (hτ_σ_zero : ∀ n : ℕ,
    Fσ (0 : Fin (n + 1)) ≫ (Fτ n).hom = ((Fτ (n + 1)).hom ≫ (Fτ (n + 1)).hom) ≫ Fσ (Fin.last n))

/-- **Presentation / Universal Property** of `ParacyclicCategory`: objects `FObj : ℕ → C`,
morphisms `Fδ`, `Fσ`, and isomorphisms `Fτ` satisfying the cosimplicial identities and the four
paracyclic relations assemble into a functor `ParacyclicCategory ⥤ C`. -/
@[expose]
noncomputable def lift : ParacyclicCategory ⥤ C where
  obj x := FObj x.len
  map := liftMap FObj Fδ Fσ Fτ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ
  map_id x := by
    cases x with | mk n =>
    unfold liftMap; dsimp only [len_mk]
    have hid : (𝟙 (mk n) : mk n ⟶ mk n) = (τPow n 0).hom ≫ ofSimplexHom (𝟙 ⦋n⦌) := by
      rw [τPow_zero, Iso.refl_hom, ofSimplexHom_id ⦋n⦌]; exact (Category.id_comp _).symm
    rw [hid, zeroThreshold_τPow_comp_ofSimplexHom, simplexPart_τPow_comp_ofSimplexHom,
      isoZPow_zero, Iso.refl_hom,
      liftSimplexMap_id FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ ⦋n⦌]
    exact Category.id_comp _
  map_comp {x y z} f₁ f₂ := by
    cases x with | mk n => cases y with | mk m => cases z with | mk l =>
    unfold liftMap; dsimp only [len_mk]
    let Gmap : ∀ {a b : SimplexCategory}, (a ⟶ b) → (FObj a.len ⟶ FObj b.len) :=
      liftSimplexMap FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ
    let a₁ := zeroThreshold f₁; let g₁ : ⦋n⦌ ⟶ ⦋m⦌ := simplexPart f₁
    let a₂ := zeroThreshold f₂; let g₂ : ⦋m⦌ ⟶ ⦋l⦌ := simplexPart f₂
    let fmid : mk n ⟶ mk m := ofSimplexHom g₁ ≫ (τPow m a₂).hom
    let amid := zeroThreshold fmid; let gmid : ⦋n⦌ ⟶ ⦋m⦌ := simplexPart fmid
    have hcomb : f₁ ≫ f₂ = (τPow n (a₁ + amid)).hom ≫ ofSimplexHom (gmid ≫ g₂) := by
      calc f₁ ≫ f₂
          = ((τPow n a₁).hom ≫ ofSimplexHom g₁) ≫ ((τPow m a₂).hom ≫ ofSimplexHom g₂) :=
              congrArg₂ (· ≫ ·) (eq_τPow_comp_ofSimplexHom f₁) (eq_τPow_comp_ofSimplexHom f₂)
        _ = (τPow n a₁).hom ≫ (fmid ≫ ofSimplexHom g₂) := by
              dsimp [fmid]; simp only [Category.assoc]
        _ = (τPow n a₁).hom ≫ (((τPow n amid).hom ≫ ofSimplexHom gmid) ≫ ofSimplexHom g₂) :=
              congrArg ((τPow n a₁).hom ≫ ·)
                (congrArg (· ≫ ofSimplexHom g₂) (eq_τPow_comp_ofSimplexHom fmid))
        _ = (τPow n (a₁ + amid)).hom ≫ ofSimplexHom (gmid ≫ g₂) := by
              rw [Category.assoc, ← ofSimplexHom_comp, ← Category.assoc, τPow_hom_comp]
    have hcomm : Gmap g₁ ≫ (isoZPow (Fτ m) a₂).hom =
        (isoZPow (Fτ n) amid).hom ≫ Gmap gmid :=
      liftSimplexMap_comm_τPow FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ Fτ
        hτ_δ_pos hτ_δ_zero hτ_σ_pos hτ_σ_zero g₁ a₂
    change (isoZPow (Fτ n) (zeroThreshold (f₁ ≫ f₂))).hom ≫ Gmap (simplexPart (f₁ ≫ f₂)) =
      ((isoZPow (Fτ n) a₁).hom ≫ Gmap g₁) ≫ ((isoZPow (Fτ m) a₂).hom ≫ Gmap g₂)
    rw [hcomb, zeroThreshold_τPow_comp_ofSimplexHom, simplexPart_τPow_comp_ofSimplexHom]
    have hGcomp := liftSimplexMap_comp FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ gmid g₂
    change Gmap (gmid ≫ g₂) = Gmap gmid ≫ Gmap g₂ at hGcomp
    calc (isoZPow (Fτ n) (a₁ + amid)).hom ≫ Gmap (gmid ≫ g₂)
        = (isoZPow (Fτ n) a₁).hom ≫ (((isoZPow (Fτ n) amid).hom ≫ Gmap gmid) ≫ Gmap g₂) := by
            rw [← isoZPow_hom_comp, hGcomp]; simp only [Category.assoc]
      _ = ((isoZPow (Fτ n) a₁).hom ≫ Gmap g₁) ≫ ((isoZPow (Fτ m) a₂).hom ≫ Gmap g₂) := by
            rw [← hcomm]; simp only [Category.assoc]

@[simp, grind =]
theorem lift_obj (n : ℕ) :
    (lift FObj Fδ Fσ Fτ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ
      hτ_δ_pos hτ_δ_zero hτ_σ_pos hτ_σ_zero).obj (mk n) = FObj n := (rfl)

@[simp, grind =]
theorem lift_map_δ {n : ℕ} (i : Fin (n + 2)) :
    (lift FObj Fδ Fσ Fτ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ
      hτ_δ_pos hτ_δ_zero hτ_σ_pos hτ_σ_zero).map (δ i) = Fδ i := by
  have hd : δ i = (τPow n 0).hom ≫ ofSimplexHom (SimplexCategory.δ i) := by
    rw [τPow_zero, Iso.refl_hom, Category.id_comp]; rfl
  dsimp [lift]; unfold liftMap
  rw [hd, zeroThreshold_τPow_comp_ofSimplexHom, simplexPart_τPow_comp_ofSimplexHom,
    isoZPow_zero, Iso.refl_hom,
    liftSimplexMap_δ FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ i, Category.id_comp]

@[simp, grind =]
theorem lift_map_σ {n : ℕ} (i : Fin (n + 1)) :
    (lift FObj Fδ Fσ Fτ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ
      hτ_δ_pos hτ_δ_zero hτ_σ_pos hτ_σ_zero).map (σ i) = Fσ i := by
  have hs : σ i = (τPow (n + 1) 0).hom ≫ ofSimplexHom (SimplexCategory.σ i) := by
    rw [τPow_zero, Iso.refl_hom, Category.id_comp]; rfl
  dsimp [lift]; unfold liftMap
  rw [hs, zeroThreshold_τPow_comp_ofSimplexHom, simplexPart_τPow_comp_ofSimplexHom,
    isoZPow_zero, Iso.refl_hom,
    liftSimplexMap_σ FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ i, Category.id_comp]

@[simp, grind =]
theorem lift_map_τ (n : ℕ) :
    (lift FObj Fδ Fσ Fτ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ
      hτ_δ_pos hτ_δ_zero hτ_σ_pos hτ_σ_zero).map (τ n).hom = (Fτ n).hom := by
  have ht : (τ n).hom = (τPow n 1).hom ≫ ofSimplexHom (𝟙 ⦋n⦌) := by
    rw [ofSimplexHom_id ⦋n⦌, τ_def]; exact (Category.comp_id _).symm
  dsimp [lift]; unfold liftMap
  rw [ht, zeroThreshold_τPow_comp_ofSimplexHom, simplexPart_τPow_comp_ofSimplexHom,
    isoZPow_one, liftSimplexMap_id FObj Fδ Fσ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ ⦋n⦌]
  exact Category.comp_id _

/-- Strict uniqueness in the universal property of `ParacyclicCategory.lift`. -/
theorem lift_unique (F : ParacyclicCategory ⥤ C)
    (hObj : ∀ n : ℕ, F.obj (mk n) = FObj n)
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)),
      F.map (δ i) = eqToHom (hObj n) ≫ Fδ i ≫ eqToHom (hObj (n + 1)).symm)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)),
      F.map (σ i) = eqToHom (hObj (n + 1)) ≫ Fσ i ≫ eqToHom (hObj n).symm)
    (hτ : ∀ n : ℕ, F.map (τ n).hom = eqToHom (hObj n) ≫ (Fτ n).hom ≫ eqToHom (hObj n).symm) :
    F = lift FObj Fδ Fσ Fτ hδδ hδσ_le hδσ_self hδσ_succ hδσ_gt hσσ
      hτ_δ_pos hτ_δ_zero hτ_σ_pos hτ_σ_zero :=
  functor_ext_of_generators hObj
    (fun i ↦ (hδ i).trans (by rw [lift_map_δ]; rfl))
    (fun i ↦ (hσ i).trans (by rw [lift_map_σ]; rfl))
    (fun n ↦ (hτ n).trans (by rw [lift_map_τ]; rfl))

end LiftLemmas

end Presentation

end ParacyclicCategory

end CategoryTheory
