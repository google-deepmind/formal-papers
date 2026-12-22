module

public import PaperLib.Algebra.Lie.SchurMultiplier.Isoclinism
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Higher-Dimensional Heisenberg Lie Algebras and Isoclinism Witnesses

This module constructs the `(2n + 1)`-dimensional Heisenberg Lie algebra
`LieAlgebra.SymplecticHeisenbergLie R n` over an arbitrary commutative ring `R`, modeled canonically
on `(Fin (2 * n) → R) × R` with the standard symplectic central bracket:

1. **Symplectic bracket and instances** (`LieAlgebra.SymplecticHeisenbergLie`,
   `LieAlgebra.SymplecticHeisenbergLie.sympForm`,
   `LieAlgebra.SymplecticHeisenbergLie.toProdEquiv`): establishes the `R`-module, `R`-Lie algebra,
   finite-rank, and freeness instances.
2. **Comparison at `n = 1` and structural invariants**
   (`LieAlgebra.SymplecticHeisenbergLie.equivTauCeti`,
   `LieAlgebra.SymplecticHeisenbergLie.finrank_eq`,
   `LieAlgebra.SymplecticHeisenbergLie.lowerCentralSeries_two_eq_bot`,
   `LieAlgebra.SymplecticHeisenbergLie.mem_derivedSeries_one_iff`,
   `LieAlgebra.SymplecticHeisenbergLie.center_eq_derivedSeries_one`): identifies
   `SymplecticHeisenbergLie R 1` with `TauCeti.heisenberg R`, computes
   `finrank K (SymplecticHeisenbergLie K n) = 2 * n + 1`, and proves
   `center R (SymplecticHeisenbergLie R n) = derivedSeries R (SymplecticHeisenbergLie R n) 1`
   for `0 < n`.
3. **Non-isomorphic isoclinic witnesses** (`LieAlgebra.areIsoclinic_heisenberg_prod_rat`,
   `LieAlgebra.isEmpty_lieEquiv_heisenberg_prod_rat`): shows `TauCeti.heisenberg ℚ` and
   `TauCeti.heisenberg ℚ × ℚ` are isoclinic yet non-isomorphic.

## Main declarations

* `LieAlgebra.SymplecticHeisenbergLie`, `LieAlgebra.SymplecticHeisenbergLie.sympForm`,
  `LieAlgebra.SymplecticHeisenbergLie.sympForm_def`,
  `LieAlgebra.SymplecticHeisenbergLie.toProdEquiv`,
  `LieAlgebra.SymplecticHeisenbergLie.toProdEquiv_apply`,
  `LieAlgebra.SymplecticHeisenbergLie.toProdEquiv_symm_apply`.
* `LieAlgebra.SymplecticHeisenbergLie.equivTauCeti`,
  `LieAlgebra.SymplecticHeisenbergLie.equivTauCeti_apply`,
  `LieAlgebra.SymplecticHeisenbergLie.equivTauCeti_symm_apply`,
  `LieAlgebra.SymplecticHeisenbergLie.finrank_eq`,
  `LieAlgebra.SymplecticHeisenbergLie.lowerCentralSeries_two_eq_bot`,
  `LieAlgebra.SymplecticHeisenbergLie.mem_derivedSeries_one_iff`,
  `LieAlgebra.SymplecticHeisenbergLie.center_eq_derivedSeries_one`.
* `LieAlgebra.areIsoclinic_heisenberg_prod_rat`,
  `LieAlgebra.isEmpty_lieEquiv_heisenberg_prod_rat`.

## References

* Pradeep K. Rai, *Bogomolov multiplier of Lie algebras*, arXiv:2301.01963 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace LieAlgebra

/-! ### Higher-Dimensional Heisenberg Lie Algebras -/

/-- The `(2n + 1)`-dimensional **Heisenberg Lie algebra** `SymplecticHeisenbergLie R n` over
`R`, modeled on `(Fin (2 * n) → R) × R` with the standard symplectic central bracket. -/
@[ext]
structure SymplecticHeisenbergLie (R : Type*) (n : ℕ) [CommRing R] where
  /-- The `2n`-dimensional symplectic coordinate vector. -/
  vec : Fin (2 * n) → R
  /-- The central coordinate. -/
  centerCoord : R

namespace SymplecticHeisenbergLie

section Instances

variable {R : Type*} {n : ℕ} [CommRing R]

private def evenIdx (k : Fin n) : Fin (2 * n) := ⟨2 * k.val, by omega⟩

private def oddIdx (k : Fin n) : Fin (2 * n) := ⟨2 * k.val + 1, by omega⟩

private lemma evenIdx_ne_oddIdx (k m : Fin n) : evenIdx k ≠ oddIdx m := by
  intro h
  have := congrArg Fin.val h
  dsimp [evenIdx, oddIdx] at this
  omega

private lemma evenIdx_injective : Function.Injective (evenIdx (n := n)) := by
  intro k m h
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp [evenIdx] at this
  omega

private lemma oddIdx_injective : Function.Injective (oddIdx (n := n)) := by
  intro k m h
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp [oddIdx] at this
  omega

/-- The standard symplectic bilinear form on `Fin (2 * n) → R`:
`∑ i : Fin n, (u (2i) * v (2i + 1) - u (2i + 1) * v (2i))`. -/
@[expose] def sympForm (u v : Fin (2 * n) → R) : R :=
  ∑ i : Fin n,
    (u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ -
      u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩)

/-- Definitional expansion of `SymplecticHeisenbergLie.sympForm`. -/
theorem sympForm_def (u v : Fin (2 * n) → R) :
    sympForm u v = ∑ i : Fin n,
      (u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ -
        u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩) := rfl

@[simp, grind =]
theorem sympForm_self (u : Fin (2 * n) → R) : sympForm u u = 0 := by
  simp only [sympForm_def]
  exact Finset.sum_eq_zero fun i _ ↦ by ring

/-- Left additivity of `SymplecticHeisenbergLie.sympForm`. -/
theorem sympForm_add_left (u₁ u₂ v : Fin (2 * n) → R) :
    sympForm (u₁ + u₂) v = sympForm u₁ v + sympForm u₂ v := by
  simp only [sympForm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right additivity of `SymplecticHeisenbergLie.sympForm`. -/
theorem sympForm_add_right (u v₁ v₂ : Fin (2 * n) → R) :
    sympForm u (v₁ + v₂) = sympForm u v₁ + sympForm u v₂ := by
  simp only [sympForm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Left scalar linearity of `SymplecticHeisenbergLie.sympForm`. -/
theorem sympForm_smul_left (r : R) (u v : Fin (2 * n) → R) :
    sympForm (r • u) v = r * sympForm u v := by
  simp only [sympForm_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right scalar linearity of `SymplecticHeisenbergLie.sympForm`. -/
theorem sympForm_smul_right (r : R) (u v : Fin (2 * n) → R) :
    sympForm u (r • v) = r * sympForm u v := by
  simp only [sympForm_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sympForm_single_even (k : Fin n) (v : Fin (2 * n) → R) :
    sympForm (Pi.single (evenIdx k) (1 : R)) v = v (oddIdx k) := by
  classical
  rw [sympForm_def, Finset.sum_eq_single k]
  · change (Pi.single (evenIdx k) (1 : R) : Fin (2 * n) → R) (evenIdx k) * v (oddIdx k) -
      (Pi.single (evenIdx k) (1 : R) : Fin (2 * n) → R) (oddIdx k) * v (evenIdx k) = v (oddIdx k)
    simp [evenIdx_ne_oddIdx]
  · intro m _ hm
    change (Pi.single (evenIdx k) (1 : R) : Fin (2 * n) → R) (evenIdx m) * v (oddIdx m) -
      (Pi.single (evenIdx k) (1 : R) : Fin (2 * n) → R) (oddIdx m) * v (evenIdx m) = 0
    simp [(evenIdx_ne_oddIdx k m).symm, evenIdx_injective.ne hm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma sympForm_single_odd (k : Fin n) (v : Fin (2 * n) → R) :
    sympForm (Pi.single (oddIdx k) (1 : R)) v = -v (evenIdx k) := by
  classical
  rw [sympForm_def, Finset.sum_eq_single k]
  · change (Pi.single (oddIdx k) (1 : R) : Fin (2 * n) → R) (evenIdx k) * v (oddIdx k) -
      (Pi.single (oddIdx k) (1 : R) : Fin (2 * n) → R) (oddIdx k) * v (evenIdx k) = -v (evenIdx k)
    simp [evenIdx_ne_oddIdx]
  · intro m _ hm
    change (Pi.single (oddIdx k) (1 : R) : Fin (2 * n) → R) (evenIdx m) * v (oddIdx m) -
      (Pi.single (oddIdx k) (1 : R) : Fin (2 * n) → R) (oddIdx m) * v (evenIdx m) = 0
    simp [evenIdx_ne_oddIdx m k, oddIdx_injective.ne hm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Coordinatewise additive commutative group structure on `SymplecticHeisenbergLie R n`. -/
instance instAddCommGroup : AddCommGroup (SymplecticHeisenbergLie R n) :=
  ({ toFun := fun x ↦ (x.vec, x.centerCoord)
     invFun := fun p ↦ ⟨p.1, p.2⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl } : SymplecticHeisenbergLie R n ≃ (Fin (2 * n) → R) × R).addCommGroup

/-- Coordinatewise `R`-module structure on `SymplecticHeisenbergLie R n`. -/
instance instModule : Module R (SymplecticHeisenbergLie R n) :=
  ({ toFun := fun x ↦ (x.vec, x.centerCoord)
     invFun := fun p ↦ ⟨p.1, p.2⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl } : SymplecticHeisenbergLie R n ≃+ (Fin (2 * n) → R) × R).module R

@[simp, grind =] theorem vec_zero : (0 : SymplecticHeisenbergLie R n).vec = 0 := rfl

@[simp, grind =] theorem centerCoord_zero : (0 : SymplecticHeisenbergLie R n).centerCoord = 0 := rfl

@[simp, grind =] theorem vec_add (x y : SymplecticHeisenbergLie R n) :
    (x + y).vec = x.vec + y.vec := rfl

@[simp, grind =] theorem centerCoord_add (x y : SymplecticHeisenbergLie R n) :
    (x + y).centerCoord = x.centerCoord + y.centerCoord := rfl

@[simp, grind =] theorem vec_neg (x : SymplecticHeisenbergLie R n) : (-x).vec = -x.vec := rfl

@[simp, grind =] theorem centerCoord_neg (x : SymplecticHeisenbergLie R n) :
    (-x).centerCoord = -x.centerCoord := rfl

@[simp, grind =] theorem vec_sub (x y : SymplecticHeisenbergLie R n) :
    (x - y).vec = x.vec - y.vec := rfl

@[simp, grind =] theorem centerCoord_sub (x y : SymplecticHeisenbergLie R n) :
    (x - y).centerCoord = x.centerCoord - y.centerCoord := rfl

@[simp, grind =] theorem vec_smul (r : R) (x : SymplecticHeisenbergLie R n) :
    (r • x).vec = r • x.vec := rfl

@[simp, grind =] theorem centerCoord_smul (r : R) (x : SymplecticHeisenbergLie R n) :
    (r • x).centerCoord = r • x.centerCoord := rfl

/-- Lie ring structure on `SymplecticHeisenbergLie R n` with bracket
`⁅x, y⁆ = (0, sympForm x.vec y.vec)`. -/
instance instLieRing : LieRing (SymplecticHeisenbergLie R n) where
  bracket x y := ⟨0, sympForm x.vec y.vec⟩
  add_lie x y z := by ext <;> simp [sympForm_add_left]
  lie_add x y z := by ext <;> simp [sympForm_add_right]
  lie_self x := by ext <;> simp
  leibniz_lie x y z := by
    ext
    · simp
    · change sympForm x.vec 0 = sympForm 0 z.vec + sympForm y.vec 0
      simp [sympForm_def]

/-- `R`-Lie algebra structure on `SymplecticHeisenbergLie R n`. -/
instance instLieAlgebra : LieAlgebra R (SymplecticHeisenbergLie R n) where
  lie_smul r x y := by
    ext
    · change (0 : Fin (2 * n) → R) _ = (r • (0 : Fin (2 * n) → R)) _
      rw [smul_zero]
    · exact sympForm_smul_right r x.vec y.vec

@[simp, grind =] theorem vec_bracket (x y : SymplecticHeisenbergLie R n) :
    (⁅x, y⁆ : SymplecticHeisenbergLie R n).vec = 0 := rfl

@[simp, grind =] theorem centerCoord_bracket (x y : SymplecticHeisenbergLie R n) :
    (⁅x, y⁆ : SymplecticHeisenbergLie R n).centerCoord = sympForm x.vec y.vec := rfl

variable (R n)

/-- Canonical `R`-linear equivalence `SymplecticHeisenbergLie R n ≃ₗ[R] (Fin (2 * n) → R) × R`. -/
@[expose] def toProdEquiv : SymplecticHeisenbergLie R n ≃ₗ[R] (Fin (2 * n) → R) × R where
  toFun x := (x.vec, x.centerCoord)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem toProdEquiv_apply (x : SymplecticHeisenbergLie R n) :
    toProdEquiv R n x = (x.vec, x.centerCoord) := rfl

@[simp, grind =]
theorem toProdEquiv_symm_apply (p : (Fin (2 * n) → R) × R) :
    (toProdEquiv R n).symm p = ⟨p.1, p.2⟩ := rfl

/-- `SymplecticHeisenbergLie R n` is finitely generated as an `R`-module. -/
instance instModuleFinite : Module.Finite R (SymplecticHeisenbergLie R n) :=
  Module.Finite.equiv (toProdEquiv R n).symm

/-- `SymplecticHeisenbergLie R n` is free as an `R`-module. -/
instance instModuleFree : Module.Free R (SymplecticHeisenbergLie R n) :=
  Module.Free.of_equiv (toProdEquiv R n).symm

end Instances

section Structure

variable (R : Type*) [CommRing R]

/-- At `n = 1`, `SymplecticHeisenbergLie R 1` is canonically isomorphic as an `R`-Lie algebra to
`TauCeti.heisenberg R`. -/
def equivTauCeti : SymplecticHeisenbergLie R 1 ≃ₗ⁅R⁆ TauCeti.heisenberg R where
  toFun x :=
    x.vec 0 • TauCeti.heisenbergX R + x.vec 1 • TauCeti.heisenbergY R +
      x.centerCoord • TauCeti.heisenbergZ R
  invFun A :=
    ⟨![(A : Matrix (Fin 3) (Fin 3) R) 0 1, (A : Matrix (Fin 3) (Fin 3) R) 1 2],
      (A : Matrix (Fin 3) (Fin 3) R) 0 2⟩
  map_add' x y := by
    simp only [vec_add, centerCoord_add, Pi.add_apply, add_smul]
    abel
  map_smul' r x := by
    simp only [vec_smul, centerCoord_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
      smul_smul]
  map_lie' {x y} := by
    change (0 : R) • TauCeti.heisenbergX R + (0 : R) • TauCeti.heisenbergY R +
        sympForm x.vec y.vec • TauCeti.heisenbergZ R = _
    rw [zero_smul, zero_smul, zero_add, zero_add, TauCeti.lie_eq_smul_heisenbergZ]
    have hx01 : ((x.vec 0 • TauCeti.heisenbergX R + x.vec 1 • TauCeti.heisenbergY R +
        x.centerCoord • TauCeti.heisenbergZ R : TauCeti.heisenberg R) :
        Matrix (Fin 3) (Fin 3) R) 0 1 = x.vec 0 := by simp
    have hx12 : ((x.vec 0 • TauCeti.heisenbergX R + x.vec 1 • TauCeti.heisenbergY R +
        x.centerCoord • TauCeti.heisenbergZ R : TauCeti.heisenberg R) :
        Matrix (Fin 3) (Fin 3) R) 1 2 = x.vec 1 := by simp
    have hy01 : ((y.vec 0 • TauCeti.heisenbergX R + y.vec 1 • TauCeti.heisenbergY R +
        y.centerCoord • TauCeti.heisenbergZ R : TauCeti.heisenberg R) :
        Matrix (Fin 3) (Fin 3) R) 0 1 = y.vec 0 := by simp
    have hy12 : ((y.vec 0 • TauCeti.heisenbergX R + y.vec 1 • TauCeti.heisenbergY R +
        y.centerCoord • TauCeti.heisenbergZ R : TauCeti.heisenberg R) :
        Matrix (Fin 3) (Fin 3) R) 1 2 = y.vec 1 := by simp
    rw [hx01, hx12, hy01, hy12]
    simp only [sympForm_def, Fin.sum_univ_one, Fin.val_zero, mul_zero, zero_add, Fin.zero_eta]
    change (x.vec 0 * y.vec 1 - x.vec 1 * y.vec 0) • TauCeti.heisenbergZ R =
      (x.vec 0 * y.vec 1 - y.vec 0 * x.vec 1) • TauCeti.heisenbergZ R
    rw [mul_comm (y.vec 0) (x.vec 1)]
  left_inv x := by
    ext i
    · fin_cases i <;> simp
    · simp
  right_inv A := by
    simpa using (TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A).symm

/-- Evaluation of `SymplecticHeisenbergLie.equivTauCeti` on `x : SymplecticHeisenbergLie R 1`. -/
@[simp, grind =]
theorem equivTauCeti_apply (x : SymplecticHeisenbergLie R 1) :
    equivTauCeti R x =
      x.vec 0 • TauCeti.heisenbergX R + x.vec 1 • TauCeti.heisenbergY R +
        x.centerCoord • TauCeti.heisenbergZ R := by rfl

/-- Evaluation of `(SymplecticHeisenbergLie.equivTauCeti R).symm` on `A : TauCeti.heisenberg R`. -/
@[simp, grind =]
theorem equivTauCeti_symm_apply (A : TauCeti.heisenberg R) :
    (equivTauCeti R).symm A =
      ⟨![(A : Matrix (Fin 3) (Fin 3) R) 0 1, (A : Matrix (Fin 3) (Fin 3) R) 1 2],
        (A : Matrix (Fin 3) (Fin 3) R) 0 2⟩ := by rfl

/-- Over a field `K`, `SymplecticHeisenbergLie K n` has dimension `2 * n + 1`. -/
theorem finrank_eq (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (SymplecticHeisenbergLie K n) = 2 * n + 1 := by
  rw [(toProdEquiv K n).finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Fintype.card_fin]

/-- `SymplecticHeisenbergLie R n` is nilpotent of class at most `2`:
`lowerCentralSeries R (SymplecticHeisenbergLie R n) (SymplecticHeisenbergLie R n) 2 = ⊥`. -/
theorem lowerCentralSeries_two_eq_bot (n : ℕ) :
    LieModule.lowerCentralSeries R (SymplecticHeisenbergLie R n)
      (SymplecticHeisenbergLie R n) 2 = ⊥ := by
  rw [LieModule.lowerCentralSeries_succ R, LieSubmodule.lie_eq_bot_iff]
  intro x _ y hy
  rw [LieModule.lowerCentralSeries_succ R, LieModule.lowerCentralSeries_zero,
    ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, _, v, _, rfl⟩ := h
    ext <;> simp [sympForm_def]
  | zero => simp
  | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
  | smul r _ _ ha => rw [lie_smul, ha, smul_zero]

/-- For `n > 0`, an element `x : SymplecticHeisenbergLie R n` belongs to `derivedSeries R _ 1` iff
`x.vec = 0`. -/
theorem mem_derivedSeries_one_iff {n : ℕ} (hn : 0 < n) (x : SymplecticHeisenbergLie R n) :
    x ∈ derivedSeries R (SymplecticHeisenbergLie R n) 1 ↔ x.vec = 0 := by
  classical
  constructor
  · intro hx
    rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
      coe_derivedSeries_one_eq] at hx
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨u, v, rfl⟩ := h; rfl
    | zero => exact vec_zero
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul r _ _ ha => simp [ha]
  · intro hx
    rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
      coe_derivedSeries_one_eq]
    let k0 : Fin n := ⟨0, hn⟩
    let e₀ : SymplecticHeisenbergLie R n := ⟨Pi.single (evenIdx k0) 1, 0⟩
    let e₁ : SymplecticHeisenbergLie R n := ⟨Pi.single (oddIdx k0) 1, 0⟩
    have h01 : ⁅e₀, e₁⁆ = ⟨0, 1⟩ := by
      refine SymplecticHeisenbergLie.ext rfl ?_
      change sympForm (Pi.single (evenIdx k0) 1) (Pi.single (oddIdx k0) 1) = 1
      rw [sympForm_single_even, Pi.single_eq_same]
    have hsp : x.centerCoord • ⁅e₀, e₁⁆ = x := by
      rw [h01]
      exact SymplecticHeisenbergLie.ext (by simp [hx]) (by simp)
    exact hsp ▸ Submodule.smul_mem _ x.centerCoord (Submodule.subset_span ⟨e₀, e₁, rfl⟩)

/-- For `n > 0`, the center of `SymplecticHeisenbergLie R n` equals its derived ideal. -/
theorem center_eq_derivedSeries_one {n : ℕ} (hn : 0 < n) :
    center R (SymplecticHeisenbergLie R n) = derivedSeries R (SymplecticHeisenbergLie R n) 1 := by
  classical
  ext x
  rw [LieModule.mem_maxTrivSubmodule, mem_derivedSeries_one_iff R hn]
  constructor
  · intro hx
    ext j
    let k : Fin n := ⟨j.val / 2, by omega⟩
    by_cases hev : j.val % 2 = 0
    · let y : SymplecticHeisenbergLie R n := ⟨Pi.single (oddIdx k) 1, 0⟩
      have hj : j = evenIdx k := Fin.ext (by dsimp [evenIdx, k]; omega)
      have hbr := congrArg centerCoord (hx y)
      change sympForm (Pi.single (oddIdx k) 1) x.vec = 0 at hbr
      rw [sympForm_single_odd, neg_eq_zero] at hbr
      rw [hj, hbr]
      rfl
    · let y : SymplecticHeisenbergLie R n := ⟨Pi.single (evenIdx k) 1, 0⟩
      have hj : j = oddIdx k := Fin.ext (by dsimp [oddIdx, k]; omega)
      have hbr := congrArg centerCoord (hx y)
      change sympForm (Pi.single (evenIdx k) 1) x.vec = 0 at hbr
      rw [sympForm_single_even] at hbr
      rw [hj, hbr]
      rfl
  · intro hx y
    ext
    · simp
    · simp [hx, sympForm_def]

end Structure

end SymplecticHeisenbergLie

/-! ### Concrete Non-Isomorphic Isoclinic Witness -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `TauCeti.heisenberg ℚ` and `TauCeti.heisenberg ℚ × ℚ` are isoclinic Lie algebras over `ℚ`. -/
theorem areIsoclinic_heisenberg_prod_rat :
    AreIsoclinic ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenberg ℚ × ℚ) := by
  let _ : IsLieAbelian ℚ := isMulCommutative_iff_isLieAbelian.mp inferInstance
  exact AreIsoclinic.prodAbelian (TauCeti.heisenberg ℚ) ℚ

/-- `TauCeti.heisenberg ℚ` and `TauCeti.heisenberg ℚ × ℚ` are not isomorphic as `ℚ`-Lie algebras
because their dimensions are `3` and `4`. -/
theorem isEmpty_lieEquiv_heisenberg_prod_rat :
    IsEmpty (TauCeti.heisenberg ℚ ≃ₗ⁅ℚ⁆ TauCeti.heisenberg ℚ × ℚ) := by
  refine ⟨fun e ↦ ?_⟩
  have hfin : Module.finrank ℚ (TauCeti.heisenberg ℚ) =
      Module.finrank ℚ (TauCeti.heisenberg ℚ × ℚ) := e.toLinearEquiv.finrank_eq
  rw [TauCeti.finrank_heisenberg, Module.finrank_prod, TauCeti.finrank_heisenberg,
    Module.finrank_self] at hfin
  omega

end Witnesses

end LieAlgebra
