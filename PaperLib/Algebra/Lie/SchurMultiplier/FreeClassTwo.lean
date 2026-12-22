module

public import Mathlib.Algebra.Lie.Free
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.Algebra.Lie.Quotient

import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Lie.Free.LowerCentral

/-!
# Free Class-2 Nilpotent Lie Algebras

This module constructs the free nilpotent Lie algebra of class at most `2` over an arbitrary
commutative ring `R` on an index set `α`, modeled canonically as
`LieAlgebra.FreeClassTwo R α = (α →₀ R) × ⋀[R]^2 (α →₀ R)` with Lie bracket
`⁅(u₁, w₁), (u₂, w₂)⁆ = (0, u₁ ∧ u₂)`:

1. **Algebraic structure and generators** (`LieAlgebra.FreeClassTwo`,
   `LieAlgebra.FreeClassTwo.toProdEquiv`, `LieAlgebra.FreeClassTwo.gen`): establishes the
   `R`-module and `R`-Lie algebra structures together with coordinate projection `simp` lemmas.
2. **Nilpotency, center, and derived ideal** (`LieAlgebra.FreeClassTwo.lie_lie_eq_zero`,
   `LieAlgebra.FreeClassTwo.lowerCentralSeries_two_eq_bot`,
   `LieAlgebra.FreeClassTwo.mem_derivedSeries_one_iff`,
   `LieAlgebra.FreeClassTwo.mem_center_iff_of_nontrivial`,
   `LieAlgebra.FreeClassTwo.center_eq_derivedSeries_one`): proves nilpotency of class at most `2`
   and identifies `center R (FreeClassTwo R α) = derivedSeries R (FreeClassTwo R α) 1` when `α` is
   nontrivial.
3. **Quotient presentation and dimension formulas** (`LieAlgebra.FreeClassTwo.quotientEquiv`,
   `LieAlgebra.FreeClassTwo.finrank_fin`, `LieAlgebra.FreeClassTwo.finrank_derivedSeries_fin`):
   identifies
   `FreeLieAlgebra R α ⧸ lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2`
   with `FreeClassTwo R α` over every commutative ring `R` and computes the finite-rank
   dimensions `d + d.choose 2` and `d.choose 2` over a field.

## Main declarations

* `LieAlgebra.FreeClassTwo`, `LieAlgebra.FreeClassTwo.toProdEquiv`,
  `LieAlgebra.FreeClassTwo.toProdEquiv_apply`, `LieAlgebra.FreeClassTwo.toProdEquiv_symm_apply`,
  `LieAlgebra.FreeClassTwo.gen`, `LieAlgebra.FreeClassTwo.fst_gen`,
  `LieAlgebra.FreeClassTwo.snd_gen`.
* `LieAlgebra.FreeClassTwo.lie_lie_eq_zero`,
  `LieAlgebra.FreeClassTwo.lowerCentralSeries_two_eq_bot`,
  `LieAlgebra.FreeClassTwo.instIsNilpotent`, `LieAlgebra.FreeClassTwo.mem_derivedSeries_one_iff`,
  `LieAlgebra.FreeClassTwo.mem_center_iff_of_nontrivial`,
  `LieAlgebra.FreeClassTwo.center_eq_derivedSeries_one`.
* `LieAlgebra.FreeClassTwo.quotientEquiv`, `LieAlgebra.FreeClassTwo.quotientEquiv_mkQ_of`,
  `LieAlgebra.FreeClassTwo.quotientEquiv_symm_gen`,
  `LieAlgebra.FreeClassTwo.instFiniteDimensional`, `LieAlgebra.FreeClassTwo.finrank`,
  `LieAlgebra.FreeClassTwo.finrank_derivedSeries_one`, `LieAlgebra.FreeClassTwo.finrank_fin`,
  `LieAlgebra.FreeClassTwo.finrank_derivedSeries_fin`.

## References

* Pradeep K. Rai, *Bogomolov multiplier of Lie algebras*, arXiv:2301.01963 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace LieAlgebra

/-! ### Free Class-2 Nilpotent Lie Algebras -/

/-- The **free nilpotent Lie algebra of class at most `2`** over `R` on an alphabet `α`, modeled
canonically on `(α →₀ R) × ⋀[R]^2 (α →₀ R)` with bracket `⁅(u₁, w₁), (u₂, w₂)⁆ = (0, u₁ ∧ u₂)`. -/
@[ext]
structure FreeClassTwo (R α : Type*) [CommRing R] where
  /-- The degree-`1` coordinate in `α →₀ R`. -/
  fst : α →₀ R
  /-- The degree-`2` exterior-square coordinate in `⋀[R]^2 (α →₀ R)`. -/
  snd : ⋀[R]^2 (α →₀ R)

namespace FreeClassTwo

section Instances

variable {R α : Type*} [CommRing R]

private lemma ιMulti_add_left (u₁ u₂ v : α →₀ R) :
    exteriorPower.ιMulti R 2 ![u₁ + u₂, v] =
      exteriorPower.ιMulti R 2 ![u₁, v] + exteriorPower.ιMulti R 2 ![u₂, v] := by
  have h := (exteriorPower.ιMulti R 2).map_update_add ![u₁, v] 0 u₁ u₂
  have h0 : Function.update ![u₁, v] 0 (u₁ + u₂) = ![u₁ + u₂, v] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![u₁, v] 0 u₁ = ![u₁, v] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![u₁, v] 0 u₂ = ![u₂, v] := by ext i; fin_cases i <;> rfl
  rwa [h0, h1, h2] at h

private lemma ιMulti_add_right (u v₁ v₂ : α →₀ R) :
    exteriorPower.ιMulti R 2 ![u, v₁ + v₂] =
      exteriorPower.ιMulti R 2 ![u, v₁] + exteriorPower.ιMulti R 2 ![u, v₂] := by
  have h := (exteriorPower.ιMulti R 2).map_update_add ![u, v₁] 1 v₁ v₂
  have h0 : Function.update ![u, v₁] 1 (v₁ + v₂) = ![u, v₁ + v₂] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![u, v₁] 1 v₁ = ![u, v₁] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![u, v₁] 1 v₂ = ![u, v₂] := by ext i; fin_cases i <;> rfl
  rwa [h0, h1, h2] at h

private lemma ιMulti_smul_right (r : R) (u v : α →₀ R) :
    exteriorPower.ιMulti R 2 ![u, r • v] = r • exteriorPower.ιMulti R 2 ![u, v] := by
  have h := (exteriorPower.ιMulti R 2).map_update_smul ![u, v] 1 r v
  have h0 : Function.update ![u, v] 1 (r • v) = ![u, r • v] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![u, v] 1 v = ![u, v] := by ext i; fin_cases i <;> rfl
  rwa [h0, h1] at h

private lemma ιMulti_zero_left (v : α →₀ R) :
    exteriorPower.ιMulti R 2 ![0, v] = 0 :=
  (exteriorPower.ιMulti R 2).map_coord_zero 0 rfl

private lemma ιMulti_zero_right (u : α →₀ R) :
    exteriorPower.ιMulti R 2 ![u, 0] = 0 :=
  (exteriorPower.ιMulti R 2).map_coord_zero 1 rfl

/-- Coordinatewise additive commutative group structure on `FreeClassTwo R α`. -/
noncomputable instance instAddCommGroup : AddCommGroup (FreeClassTwo R α) :=
  ({ toFun := fun x ↦ (x.fst, x.snd)
     invFun := fun p ↦ ⟨p.1, p.2⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl } : FreeClassTwo R α ≃ (α →₀ R) × ⋀[R]^2 (α →₀ R)).addCommGroup

/-- Coordinatewise `R`-module structure on `FreeClassTwo R α`. -/
noncomputable instance instModule : Module R (FreeClassTwo R α) :=
  ({ toFun := fun x ↦ (x.fst, x.snd)
     invFun := fun p ↦ ⟨p.1, p.2⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl } :
    FreeClassTwo R α ≃+ (α →₀ R) × ⋀[R]^2 (α →₀ R)).module R

@[simp, grind =] theorem fst_zero : (0 : FreeClassTwo R α).fst = 0 := rfl

@[simp, grind =] theorem snd_zero : (0 : FreeClassTwo R α).snd = 0 := rfl

@[simp, grind =] theorem fst_add (x y : FreeClassTwo R α) :
    (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] theorem snd_add (x y : FreeClassTwo R α) :
    (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] theorem fst_neg (x : FreeClassTwo R α) : (-x).fst = -x.fst := rfl

@[simp, grind =] theorem snd_neg (x : FreeClassTwo R α) : (-x).snd = -x.snd := rfl

@[simp, grind =] theorem fst_sub (x y : FreeClassTwo R α) :
    (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =] theorem snd_sub (x y : FreeClassTwo R α) :
    (x - y).snd = x.snd - y.snd := rfl

@[simp, grind =] theorem fst_smul (r : R) (x : FreeClassTwo R α) :
    (r • x).fst = r • x.fst := rfl

@[simp, grind =] theorem snd_smul (r : R) (x : FreeClassTwo R α) :
    (r • x).snd = r • x.snd := rfl

@[simp, grind =] theorem fst_sum {ι : Type*} (s : Finset ι) (f : ι → FreeClassTwo R α) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum ({ toFun := fst, map_zero' := fst_zero, map_add' := fst_add } :
    FreeClassTwo R α →+ (α →₀ R)) f s

@[simp, grind =] theorem snd_sum {ι : Type*} (s : Finset ι) (f : ι → FreeClassTwo R α) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd :=
  map_sum ({ toFun := snd, map_zero' := snd_zero, map_add' := snd_add } :
    FreeClassTwo R α →+ ⋀[R]^2 (α →₀ R)) f s

@[simp, grind =] theorem fst_finsupp_sum {ι M : Type*} [Zero M]
    (g : ι →₀ M) (f : ι → M → FreeClassTwo R α) :
    (g.sum f).fst = g.sum fun i c ↦ (f i c).fst :=
  fst_sum g.support _

@[simp, grind =] theorem snd_finsupp_sum {ι M : Type*} [Zero M]
    (g : ι →₀ M) (f : ι → M → FreeClassTwo R α) :
    (g.sum f).snd = g.sum fun i c ↦ (f i c).snd :=
  snd_sum g.support _

/-- Lie ring structure on `FreeClassTwo R α` with bracket `⁅(u₁, w₁), (u₂, w₂)⁆ = (0, u₁ ∧ u₂)`. -/
noncomputable instance instLieRing : LieRing (FreeClassTwo R α) where
  bracket x y := ⟨0, exteriorPower.ιMulti R 2 ![x.fst, y.fst]⟩
  add_lie x y z := by
    apply FreeClassTwo.ext
    · simp
    · exact ιMulti_add_left x.fst y.fst z.fst
  lie_add x y z := by
    apply FreeClassTwo.ext
    · simp
    · exact ιMulti_add_right x.fst y.fst z.fst
  lie_self x := by
    apply FreeClassTwo.ext
    · simp
    · exact (exteriorPower.ιMulti R 2).map_eq_zero_of_eq ![x.fst, x.fst] (i := 0) (j := 1) rfl
        (by decide)
  leibniz_lie x y z := by
    apply FreeClassTwo.ext
    · simp
    · change exteriorPower.ιMulti R 2 ![x.fst, 0] =
        exteriorPower.ιMulti R 2 ![0, z.fst] + exteriorPower.ιMulti R 2 ![y.fst, 0]
      rw [ιMulti_zero_right, ιMulti_zero_left, ιMulti_zero_right, add_zero]

/-- `R`-Lie algebra structure on `FreeClassTwo R α`. -/
noncomputable instance instLieAlgebra : LieAlgebra R (FreeClassTwo R α) where
  lie_smul r x y := by
    apply FreeClassTwo.ext
    · change (0 : α →₀ R) = r • (0 : α →₀ R)
      rw [smul_zero]
    · exact ιMulti_smul_right r x.fst y.fst

@[simp, grind =]
theorem fst_bracket (x y : FreeClassTwo R α) : (⁅x, y⁆ : FreeClassTwo R α).fst = 0 := rfl

@[simp, grind =]
theorem snd_bracket (x y : FreeClassTwo R α) :
    (⁅x, y⁆ : FreeClassTwo R α).snd = exteriorPower.ιMulti R 2 ![x.fst, y.fst] := rfl

variable (R α)

/-- Canonical `R`-linear equivalence `FreeClassTwo R α ≃ₗ[R] (α →₀ R) × ⋀[R]^2 (α →₀ R)`. -/
@[expose] def toProdEquiv : FreeClassTwo R α ≃ₗ[R] (α →₀ R) × ⋀[R]^2 (α →₀ R) where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem toProdEquiv_apply (x : FreeClassTwo R α) : toProdEquiv R α x = (x.fst, x.snd) := rfl

@[simp, grind =]
theorem toProdEquiv_symm_apply (p : (α →₀ R) × ⋀[R]^2 (α →₀ R)) :
    (toProdEquiv R α).symm p = ⟨p.1, p.2⟩ := rfl

/-- The `i`-th canonical generator `xᵢ` of `FreeClassTwo R α`. -/
@[expose] noncomputable def gen (i : α) : FreeClassTwo R α := ⟨Finsupp.single i 1, 0⟩

@[simp, grind =]
theorem fst_gen (i : α) : (gen R α i).fst = Finsupp.single i 1 := rfl

@[simp, grind =]
theorem snd_gen (i : α) : (gen R α i).snd = 0 := rfl

end Instances

section Structure

variable (R α : Type*) [CommRing R]

/-- Every triple bracket in `FreeClassTwo R α` vanishes identically. -/
@[simp]
theorem lie_lie_eq_zero (x y z : FreeClassTwo R α) : ⁅x, ⁅y, z⁆⁆ = 0 := by
  apply FreeClassTwo.ext
  · simp
  · exact ιMulti_zero_right x.fst

/-- `FreeClassTwo R α` is nilpotent of class at most `2`:
`lowerCentralSeries R (FreeClassTwo R α) (FreeClassTwo R α) 2 = ⊥`. -/
theorem lowerCentralSeries_two_eq_bot :
    LieModule.lowerCentralSeries R (FreeClassTwo R α) (FreeClassTwo R α) 2 = ⊥ := by
  rw [LieModule.lowerCentralSeries_succ R, LieSubmodule.lie_eq_bot_iff]
  intro x _ y hy
  rw [LieModule.lowerCentralSeries_succ R, LieModule.lowerCentralSeries_zero,
    ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, _, v, _, rfl⟩ := h
    exact lie_lie_eq_zero R α x u v
  | zero => simp
  | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
  | smul r _ _ ha => rw [lie_smul, ha, smul_zero]

/-- `FreeClassTwo R α` is nilpotent as a Lie algebra. -/
instance instIsNilpotent : LieModule.IsNilpotent (FreeClassTwo R α) (FreeClassTwo R α) :=
  (LieModule.isNilpotent_iff R _ _).mpr ⟨2, lowerCentralSeries_two_eq_bot R α⟩

variable {R α}

/-- An element `x : FreeClassTwo R α` belongs to the derived ideal `derivedSeries R _ 1` iff
its degree-`1` coordinate `x.fst` vanishes. -/
@[grind =]
theorem mem_derivedSeries_one_iff (x : FreeClassTwo R α) :
    x ∈ derivedSeries R (FreeClassTwo R α) 1 ↔ x.fst = 0 := by
  constructor
  · intro hx
    rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
      coe_derivedSeries_one_eq] at hx
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨u, v, rfl⟩ := h; rfl
    | zero => exact fst_zero
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  · intro hx
    rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
      coe_derivedSeries_one_eq]
    have hmem : ∀ w : ⋀[R]^2 (α →₀ R),
        (⟨0, w⟩ : FreeClassTwo R α) ∈
          Submodule.span R {z | ∃ u v : FreeClassTwo R α, ⁅u, v⁆ = z} := by
      intro w
      have hw : w ∈ (⊤ : Submodule R (⋀[R]^2 (α →₀ R))) := Submodule.mem_top
      rw [← exteriorPower.ιMulti_span] at hw
      induction hw using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨v, rfl⟩ := h
        exact Submodule.subset_span ⟨⟨v 0, 0⟩, ⟨v 1, 0⟩, FreeClassTwo.ext rfl (by
          change exteriorPower.ιMulti R 2 ![v 0, v 1] = exteriorPower.ιMulti R 2 v
          rw [← FinVec.etaExpand_eq v]
          rfl)⟩
      | zero =>
        change (0 : FreeClassTwo R α) ∈ _
        exact Submodule.zero_mem _
      | add a b _ _ ha hb =>
        have hadd : (⟨0, a⟩ : FreeClassTwo R α) + ⟨0, b⟩ = ⟨0, a + b⟩ :=
          FreeClassTwo.ext (add_zero (0 : α →₀ R)) rfl
        exact hadd ▸ Submodule.add_mem _ ha hb
      | smul r a _ ha =>
        have hsmul : r • (⟨0, a⟩ : FreeClassTwo R α) = ⟨0, r • a⟩ :=
          FreeClassTwo.ext (by simp) rfl
        exact hsmul ▸ Submodule.smul_mem _ r ha
    have hxeq : x = ⟨0, x.snd⟩ := FreeClassTwo.ext hx rfl
    exact hxeq ▸ hmem x.snd

/-- When `α` is nontrivial, an element `x : FreeClassTwo R α` is central iff `x.fst = 0`. -/
@[grind =]
theorem mem_center_iff_of_nontrivial [Nontrivial α] (x : FreeClassTwo R α) :
    x ∈ center R (FreeClassTwo R α) ↔ x.fst = 0 := by
  classical
  constructor
  · intro hx
    rw [LieModule.mem_maxTrivSubmodule] at hx
    ext i
    obtain ⟨j, hij⟩ := exists_ne i
    have hbr := congrArg FreeClassTwo.snd (hx (gen R α j))
    simp only [snd_bracket, fst_gen, snd_zero] at hbr
    let b : Module.Basis α R (α →₀ R) := Finsupp.basisSingleOne
    let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
    have hbij : i ≠ j := hij.symm
    let s : Set.powersetCard α 2 := ⟨{i, j}, Finset.card_pair hbij⟩
    have hcoord := congrArg (exteriorPower.ιMultiDual R 2 b s) hbr
    rw [map_zero, exteriorPower.ιMultiDual_apply_ιMulti] at hcoord
    have hs01 :
        (Set.powersetCard.ofFinEmbEquiv.symm s 0 : α) = min i j ∧
          (Set.powersetCard.ofFinEmbEquiv.symm s 1 : α) = max i j := by
      have hcard : ({i, j} : Finset α).card = 2 := Finset.card_pair hbij
      have hm0 := DFunLike.congr_fun (Set.powersetCard.ofFinEmbEquiv_symm_apply s) 0
      have hm1 := DFunLike.congr_fun (Set.powersetCard.ofFinEmbEquiv_symm_apply s) 1
      have hlt : Set.powersetCard.ofFinEmbEquiv.symm s 0 <
          Set.powersetCard.ofFinEmbEquiv.symm s 1 := by
        rw [hm0, hm1]
        exact (({i, j} : Finset α).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
      have hmem0 : (Set.powersetCard.ofFinEmbEquiv.symm s 0 : α) ∈ ({i, j} : Finset α) := by
        rw [hm0]; exact Finset.orderEmbOfFin_mem _ hcard 0
      have hmem1 : (Set.powersetCard.ofFinEmbEquiv.symm s 1 : α) ∈ ({i, j} : Finset α) := by
        rw [hm1]; exact Finset.orderEmbOfFin_mem _ hcard 1
      rcases Finset.mem_insert.mp hmem0 with h0 | h0 <;>
        rcases Finset.mem_insert.mp hmem1 with h1 | h1
      · exfalso; exact hlt.ne (h0.trans h1.symm)
      · rw [Finset.mem_singleton] at h1
        rw [h0, h1] at hlt ⊢
        exact ⟨(min_eq_left hlt.le).symm, (max_eq_right hlt.le).symm⟩
      · rw [Finset.mem_singleton] at h0
        rw [h0, h1] at hlt ⊢
        exact ⟨(min_eq_left hlt.le).symm.trans (min_comm _ _),
          (max_eq_right hlt.le).symm.trans (max_comm _ _)⟩
      · rw [Finset.mem_singleton] at h0 h1
        exfalso; exact hlt.ne (h0.trans h1.symm)
    rw [Matrix.det_fin_two] at hcoord
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Module.Basis.coord_apply, b, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
      Finsupp.single_apply, FunLike.coe_zero, Pi.zero_apply] at hcoord ⊢
    rcases lt_or_gt_of_ne hbij with hlt | hgt
    · rw [hs01.1, hs01.2, min_eq_left hlt.le, max_eq_right hlt.le] at hcoord
      simp only [eq_false hbij, ↓reduceIte, one_mul, zero_mul, zero_sub, neg_eq_zero] at hcoord
      exact hcoord
    · rw [hs01.1, hs01.2, min_eq_right hgt.le, max_eq_left hgt.le] at hcoord
      simp only [eq_false hbij, ↓reduceIte, one_mul, zero_mul, sub_zero] at hcoord
      exact hcoord
  · intro hx
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    apply FreeClassTwo.ext
    · simp
    · simp only [snd_bracket, snd_zero, hx]
      exact ιMulti_zero_right y.fst

variable (R α)

/-- When `α` is nontrivial, the center of `FreeClassTwo R α` equals its derived ideal. -/
theorem center_eq_derivedSeries_one [Nontrivial α] :
    center R (FreeClassTwo R α) = derivedSeries R (FreeClassTwo R α) 1 := by
  ext x
  exact (mem_center_iff_of_nontrivial x).trans (mem_derivedSeries_one_iff x).symm

private theorem word_mem_lowerCentralSeries_two_of_le_length
    (w : FreeMagma α) (hw : 3 ≤ w.length) :
    TauCeti.FreeLieAlgebra.word R w ∈
      LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2 :=
  LieModule.antitone_lowerCentralSeries R _ _ (by omega : 2 ≤ w.length - 1)
    (TauCeti.FreeLieAlgebra.word_mem_lowerCentralSeries R w)

private lemma lift_gen_ker_ge_lowerCentralSeries_two :
    LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2 ≤
      (FreeLieAlgebra.lift R (gen R α)).ker := by
  rw [LieModule.lowerCentralSeries_succ R, LieSubmodule.lie_le_iff]
  intro x _ y hy
  rw [LieModule.lowerCentralSeries_succ R, LieModule.lowerCentralSeries_zero,
    ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
  rw [LieHom.mem_ker, (FreeLieAlgebra.lift R (gen R α)).map_lie]
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, _, v, _, rfl⟩ := h
    rw [(FreeLieAlgebra.lift R (gen R α)).map_lie]
    exact lie_lie_eq_zero R α _ _ _
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, lie_add, ha, hb, add_zero]
  | smul r _ _ ha => rw [map_smul, lie_smul, ha, smul_zero]

private noncomputable def quotientEquivInv :
    FreeClassTwo R α →ₗ[R]
      (FreeLieAlgebra R α ⧸
        LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2) :=
  let C₂ : LieIdeal R (FreeLieAlgebra R α) :=
    LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2
  let lsumF : (α →₀ R) →ₗ[R] (FreeLieAlgebra R α ⧸ C₂) :=
    Finsupp.lsum R fun i ↦ LinearMap.toSpanSingleton R _ (C₂.mkQ (FreeLieAlgebra.of R i))
  let altF : (α →₀ R) [⋀^Fin 2]→ₗ[R] (FreeLieAlgebra R α ⧸ C₂) :=
    { toFun := fun v ↦ ⁅lsumF (v 0), lsumF (v 1)⁆
      map_update_add' := fun v i a b ↦ by fin_cases i <;> simp [add_lie, lie_add]
      map_update_smul' := fun v i r a ↦ by fin_cases i <;> simp [smul_lie, lie_smul]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | (dsimp at hv; rw [hv, lie_self]) }
  let g2 : ⋀[R]^2 (α →₀ R) →ₗ[R] (FreeLieAlgebra R α ⧸ C₂) :=
    exteriorPower.alternatingMapLinearEquiv altF
  (lsumF.coprod g2).comp (toProdEquiv R α).toLinearMap

private noncomputable def quotientEquivHom :
    (FreeLieAlgebra R α ⧸
      LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2) →ₗ⁅R⁆
      FreeClassTwo R α :=
  LieIdeal.liftQ (LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2)
    (FreeLieAlgebra.lift R (gen R α)) (lift_gen_ker_ge_lowerCentralSeries_two R α)

private lemma quotientEquiv_left_inv
    (q : FreeLieAlgebra R α ⧸
      LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2) :
    quotientEquivInv R α (quotientEquivHom R α q) = q := by
  let C₂ : LieIdeal R (FreeLieAlgebra R α) :=
    LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2
  let lsumF : (α →₀ R) →ₗ[R] (FreeLieAlgebra R α ⧸ C₂) :=
    Finsupp.lsum R fun i ↦ LinearMap.toSpanSingleton R _ (C₂.mkQ (FreeLieAlgebra.of R i))
  let altF : (α →₀ R) [⋀^Fin 2]→ₗ[R] (FreeLieAlgebra R α ⧸ C₂) :=
    { toFun := fun v ↦ ⁅lsumF (v 0), lsumF (v 1)⁆
      map_update_add' := fun v i a b ↦ by fin_cases i <;> simp [add_lie, lie_add]
      map_update_smul' := fun v i r a ↦ by fin_cases i <;> simp [smul_lie, lie_smul]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | (dsimp at hv; rw [hv, lie_self]) }
  let g2 : ⋀[R]^2 (α →₀ R) →ₗ[R] (FreeLieAlgebra R α ⧸ C₂) :=
    exteriorPower.alternatingMapLinearEquiv altF
  have hψ_def : quotientEquivInv R α = (lsumF.coprod g2).comp (toProdEquiv R α).toLinearMap :=
    rfl
  obtain ⟨y, rfl⟩ := C₂.surjective_mkQ q
  have hy : y ∈ (⊤ : Submodule R (FreeLieAlgebra R α)) := Submodule.mem_top
  rw [← TauCeti.FreeLieAlgebra.span_range_word R α] at hy
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, rfl⟩ := h
    cases w with
    | of i =>
      rw [TauCeti.FreeLieAlgebra.word_of, hψ_def]
      simp only [quotientEquivHom, LieIdeal.mkQ_apply, LieIdeal.liftQ_apply,
        FreeLieAlgebra.lift_of_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        toProdEquiv_apply, fst_gen, snd_gen, LinearMap.coprod_apply, map_zero, add_zero, lsumF,
        Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
    | mul u v =>
      cases u with
      | of i =>
        cases v with
        | of j =>
          change quotientEquivInv R α (quotientEquivHom R α (C₂.mkQ (TauCeti.FreeLieAlgebra.word R
              (FreeMagma.of i * FreeMagma.of j)))) =
            C₂.mkQ (TauCeti.FreeLieAlgebra.word R (FreeMagma.of i * FreeMagma.of j))
          rw [TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of,
            TauCeti.FreeLieAlgebra.word_of, hψ_def]
          simp only [quotientEquivHom, LieIdeal.mkQ_apply, LieIdeal.liftQ_apply, LieHom.map_lie,
            FreeLieAlgebra.lift_of_apply]
          change ((lsumF.coprod g2).comp (toProdEquiv R α).toLinearMap)
              ⟨0, exteriorPower.ιMulti R 2 ![Finsupp.single i 1, Finsupp.single j 1]⟩ =
            C₂.mkQ ⁅FreeLieAlgebra.of R i, FreeLieAlgebra.of R j⁆
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, toProdEquiv_apply,
            LinearMap.coprod_apply, map_zero, zero_add, g2,
            exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, altF, AlternatingMap.coe_mk,
            MultilinearMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, lsumF,
            Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul, ← LieHom.map_lie]
        | mul v₁ v₂ =>
          have hq0 : C₂.mkQ (TauCeti.FreeLieAlgebra.word R ((FreeMagma.of i).mul (v₁.mul v₂))) =
              0 := by
            rw [LieIdeal.mkQ_eq_zero]
            exact word_mem_lowerCentralSeries_two_of_le_length R α _ (by
              have h1 := v₁.length_pos; have h2 := v₂.length_pos
              simp [FreeMagma.length]; omega)
          rw [hq0, map_zero, map_zero]
      | mul u₁ u₂ =>
        have hq0 : C₂.mkQ (TauCeti.FreeLieAlgebra.word R ((u₁.mul u₂).mul v)) = 0 := by
          rw [LieIdeal.mkQ_eq_zero]
          exact word_mem_lowerCentralSeries_two_of_le_length R α _ (by
            have h1 := u₁.length_pos; have h2 := u₂.length_pos; have h3 := v.length_pos
            simp [FreeMagma.length]; omega)
        rw [hq0, map_zero, map_zero]
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add C₂.mkQ, map_add, map_add, ha, hb]
  | smul r a _ ha =>
    rw [map_smul C₂.mkQ, map_smul, map_smul, ha]

private lemma quotientEquiv_right_inv (x : FreeClassTwo R α) :
    quotientEquivHom R α (quotientEquivInv R α x) = x := by
  let C₂ : LieIdeal R (FreeLieAlgebra R α) :=
    LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2
  let lsumF : (α →₀ R) →ₗ[R] (FreeLieAlgebra R α ⧸ C₂) :=
    Finsupp.lsum R fun i ↦ LinearMap.toSpanSingleton R _ (C₂.mkQ (FreeLieAlgebra.of R i))
  let altF : (α →₀ R) [⋀^Fin 2]→ₗ[R] (FreeLieAlgebra R α ⧸ C₂) :=
    { toFun := fun v ↦ ⁅lsumF (v 0), lsumF (v 1)⁆
      map_update_add' := fun v i a b ↦ by fin_cases i <;> simp [add_lie, lie_add]
      map_update_smul' := fun v i r a ↦ by fin_cases i <;> simp [smul_lie, lie_smul]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | (dsimp at hv; rw [hv, lie_self]) }
  let g2 : ⋀[R]^2 (α →₀ R) →ₗ[R] (FreeLieAlgebra R α ⧸ C₂) :=
    exteriorPower.alternatingMapLinearEquiv altF
  have hψ_def : quotientEquivInv R α = (lsumF.coprod g2).comp (toProdEquiv R α).toLinearMap :=
    rfl
  have h1 : ∀ u : α →₀ R, quotientEquivHom R α (lsumF u) = ⟨u, 0⟩ := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, map_zero]
      exact FreeClassTwo.ext (by simp) (by simp)
    | add u₁ u₂ hu₁ hu₂ =>
      rw [map_add, map_add, hu₁, hu₂]
      exact FreeClassTwo.ext rfl (by simp)
    | single i r =>
      simp only [lsumF, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, map_smul,
        quotientEquivHom, LieIdeal.mkQ_apply, LieIdeal.liftQ_apply, FreeLieAlgebra.lift_of_apply]
      ext <;> simp [gen]
  have h2 : ∀ w : ⋀[R]^2 (α →₀ R), quotientEquivHom R α (g2 w) = ⟨0, w⟩ := by
    have hlin : ((quotientEquivHom R α).toLinearMap.comp g2) =
        { toFun := fun w ↦ ⟨0, w⟩
          map_add' := fun _ _ ↦ FreeClassTwo.ext (by simp) rfl
          map_smul' := fun _ _ ↦ FreeClassTwo.ext (by simp) rfl } := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        LieHom.coe_toLinearMap, g2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
        LinearMap.coe_mk, AddHom.coe_mk, altF, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
        (quotientEquivHom R α).map_lie]
      rw [h1 (v 0), h1 (v 1)]
      apply FreeClassTwo.ext
      · simp
      · change exteriorPower.ιMulti R 2 ![v 0, v 1] = exteriorPower.ιMulti R 2 v
        rw [← FinVec.etaExpand_eq v]
        rfl
    exact DFunLike.congr_fun hlin
  have hx : x = (⟨x.fst, 0⟩ : FreeClassTwo R α) + ⟨0, x.snd⟩ :=
    FreeClassTwo.ext (add_zero _).symm (zero_add _).symm
  conv_lhs => rw [hx, map_add, map_add]
  have hψ1 : quotientEquivInv R α ⟨x.fst, 0⟩ = lsumF x.fst := by
    rw [hψ_def]; simp [LinearMap.coprod_apply]
  have hψ2 : quotientEquivInv R α ⟨0, x.snd⟩ = g2 x.snd := by
    rw [hψ_def]; simp [LinearMap.coprod_apply]
  rw [hψ1, hψ2, h1, h2]
  exact hx.symm

/-- The `R`-Lie algebra isomorphism identifying the class-2 truncation
`FreeLieAlgebra R α ⧸ lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2`
with `FreeClassTwo R α`. -/
noncomputable def quotientEquiv :
    (FreeLieAlgebra R α ⧸
      LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2) ≃ₗ⁅R⁆
      FreeClassTwo R α :=
  { quotientEquivHom R α with
    invFun := quotientEquivInv R α
    left_inv := quotientEquiv_left_inv R α
    right_inv := quotientEquiv_right_inv R α }

/-- `FreeClassTwo.quotientEquiv` maps the class of `FreeLieAlgebra.of R i` to `gen R α i`. -/
@[grind =]
theorem quotientEquiv_mkQ_of (i : α) :
    quotientEquiv R α
        ((LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2).mkQ
          (FreeLieAlgebra.of R i)) =
      gen R α i := by
  change quotientEquivHom R α _ = _
  simp [quotientEquivHom]

/-- `(FreeClassTwo.quotientEquiv R α).symm` maps `gen R α i` to the class of
`FreeLieAlgebra.of R i`. -/
@[simp, grind =]
theorem quotientEquiv_symm_gen (i : α) :
    (quotientEquiv R α).symm (gen R α i) =
      (LieModule.lowerCentralSeries R (FreeLieAlgebra R α) (FreeLieAlgebra R α) 2).mkQ
        (FreeLieAlgebra.of R i) :=
  (quotientEquiv R α).symm_apply_eq.mpr (quotientEquiv_mkQ_of R α i).symm

section Finrank

variable {K : Type*} [Field K]

/-- When `α` is finite, `FreeClassTwo K α` is finite-dimensional over `K`. -/
instance instFiniteDimensional [Finite α] : Module.Finite K (FreeClassTwo K α) := by
  have _ : Module.Finite K (α →₀ K) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne : Module.Basis α K (α →₀ K))
  exact Module.Finite.equiv (toProdEquiv K α).symm

/-- Over a field `K`, `FreeClassTwo K α` has dimension
`Fintype.card α + (Fintype.card α).choose 2` when `α` is finite. -/
theorem finrank [Fintype α] :
    Module.finrank K (FreeClassTwo K α) = Fintype.card α + (Fintype.card α).choose 2 := by
  have _ : Module.Finite K (α →₀ K) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne : Module.Basis α K (α →₀ K))
  rw [(toProdEquiv K α).finrank_eq, Module.finrank_prod, exteriorPower.finrank_eq,
    Module.finrank_eq_card_basis (Finsupp.basisSingleOne : Module.Basis α K (α →₀ K))]

/-- Over a field `K`, the derived ideal of `FreeClassTwo K α` has dimension
`(Fintype.card α).choose 2` when `α` is finite. -/
theorem finrank_derivedSeries_one [Fintype α] :
    Module.finrank K (derivedSeries K (FreeClassTwo K α) 1) = (Fintype.card α).choose 2 := by
  let e : derivedSeries K (FreeClassTwo K α) 1 ≃ₗ[K] ⋀[K]^2 (α →₀ K) :=
    { toFun := fun x ↦ x.val.snd
      invFun := fun w ↦ ⟨⟨0, w⟩, (mem_derivedSeries_one_iff _).mpr rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦
        Subtype.ext (FreeClassTwo.ext ((mem_derivedSeries_one_iff _).mp x.property).symm rfl)
      right_inv := fun _ ↦ rfl }
  have _ : Module.Finite K (α →₀ K) :=
    Module.Finite.of_basis (Finsupp.basisSingleOne : Module.Basis α K (α →₀ K))
  rw [e.finrank_eq, exteriorPower.finrank_eq,
    Module.finrank_eq_card_basis (Finsupp.basisSingleOne : Module.Basis α K (α →₀ K))]

/-- Over a field `K`, `FreeClassTwo K (Fin d)` has dimension `d + d.choose 2`. -/
theorem finrank_fin (d : ℕ) :
    Module.finrank K (FreeClassTwo K (Fin d)) = d + d.choose 2 := by
  rw [finrank (Fin d) (K := K), Fintype.card_fin]

/-- Over a field `K`, the derived ideal of `FreeClassTwo K (Fin d)` has dimension `d.choose 2`. -/
theorem finrank_derivedSeries_fin (d : ℕ) :
    Module.finrank K (derivedSeries K (FreeClassTwo K (Fin d)) 1) = d.choose 2 := by
  rw [finrank_derivedSeries_one (Fin d) (K := K), Fintype.card_fin]

end Finrank

end Structure

end FreeClassTwo

end LieAlgebra
