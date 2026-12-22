module

public import PaperLib.Algebra.Lie.FreeMetabelian.Defs

import Mathlib.SetTheory.Cardinal.Order

/-!
# Shmel'kin's Wreath Product, Metabelian Fox Derivatives, and Embedding Theorem

This module develops Shmel'kin's wreath product embedding for the free metabelian Lie algebra
`LieAlgebra.FreeMetabelianLie R X` over an arbitrary commutative ring `R` and arbitrary generating
type `X`:

1. **Shmel'kin's wreath product**: `LieAlgebra.ShmelkinWreath R X` with components
   `yPart : X →₀ R` and `tPart : X →₀ MvPolynomial X R`, equipped with `AddCommGroup`, `Module R`,
   `LieRing`, `LieAlgebra R`, `LieAlgebra.IsMetabelian R`, and basis elements `ofY`, `ofT`, `gen`.
2. **Shmel'kin homomorphism and metabelian Fox derivatives**:
   `LieAlgebra.FreeMetabelianLie.shmelkinHom`, `LieAlgebra.FreeMetabelianLie.foxDeriv`, the
   abelianization projection `shmelkinHom_yPart`, the Fox derivative calculus (`foxDeriv_of`,
   `foxDeriv_lie`), the fundamental Fox identity `sum_foxDeriv_mul_X` (and `[Fintype X]` variant
   `sum_fintype_foxDeriv_mul_X`), and the derived-ideal characterizations
   `mem_derivedSeries_one_iff_yPart_eq_zero` and
   `mem_derivedSeries_one_iff_sum_foxDeriv_mul_X_eq_zero`.
3. **Shmel'kin's embedding theorem and exact image**:
   `LieAlgebra.FreeMetabelianLie.shmelkinHom_injective`,
   `LieAlgebra.FreeMetabelianLie.foxDeriv_eq_zero_iff`, and the exact image characterization
   `LieAlgebra.FreeMetabelianLie.mem_range_shmelkinHom_iff` via Koszul 1-cycle elimination.

## Main declarations

* `LieAlgebra.ShmelkinWreath`, `LieAlgebra.ShmelkinWreath.instIsMetabelian`: Shmel'kin's
  metabelian wreath product Lie algebra over `R` on `X`.
* `LieAlgebra.ShmelkinWreath.ofY`, `LieAlgebra.ShmelkinWreath.ofT`,
  `LieAlgebra.ShmelkinWreath.gen`: standard generators of the wreath product.
* `LieAlgebra.FreeMetabelianLie.shmelkinHom`, `LieAlgebra.FreeMetabelianLie.foxDeriv`: the
  Shmel'kin embedding and metabelian Fox derivatives.
* `LieAlgebra.FreeMetabelianLie.shmelkinHom_yPart`, `LieAlgebra.FreeMetabelianLie.foxDeriv_lie`,
  `LieAlgebra.FreeMetabelianLie.sum_foxDeriv_mul_X`,
  `LieAlgebra.FreeMetabelianLie.sum_fintype_foxDeriv_mul_X`: abelianization projection, Fox
  derivation law, and fundamental Fox identity.
* `LieAlgebra.FreeMetabelianLie.mem_derivedSeries_one_iff_yPart_eq_zero`,
  `LieAlgebra.FreeMetabelianLie.mem_derivedSeries_one_iff_sum_foxDeriv_mul_X_eq_zero`,
  `LieAlgebra.FreeMetabelianLie.sum_foxDeriv_mul_X_of_mem_derivedSeries_one`: derived-ideal
  criteria.
* `LieAlgebra.FreeMetabelianLie.shmelkinHom_injective`,
  `LieAlgebra.FreeMetabelianLie.foxDeriv_eq_zero_iff`,
  `LieAlgebra.FreeMetabelianLie.mem_range_shmelkinHom_iff`: Shmel'kin's embedding theorem and exact
  range.

## References

* Ualbai Umirbaev, *Erroneous proofs of the wildness of some automorphisms of free metabelian
  Lie algebras*, arXiv:2401.07182 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

/-! ### 1. Shmel'kin's wreath product -/

namespace LieAlgebra

/-- Shmel'kin's wreath product Lie `R`-algebra on `X`, realized on pairs
`(yPart, tPart) : (X →₀ R) × (X →₀ MvPolynomial X R)` with bracket
`⁅(a, t), (b, s)⁆ = (0, a(Y) • s - b(Y) • t)`. -/
@[ext]
structure ShmelkinWreath (R X : Type*) [CommRing R] where
  /-- The abelianization (`Y`) component in `X →₀ R`. -/
  yPart : X →₀ R
  /-- The polynomial-module (`T`) component in `X →₀ MvPolynomial X R`. -/
  tPart : X →₀ MvPolynomial X R

namespace ShmelkinWreath

section Instances

variable {R X : Type*} [CommRing R]

instance : Zero (ShmelkinWreath R X) := ⟨⟨0, 0⟩⟩

instance : Inhabited (ShmelkinWreath R X) := ⟨0⟩

instance : Add (ShmelkinWreath R X) := ⟨fun a b ↦ ⟨a.yPart + b.yPart, a.tPart + b.tPart⟩⟩

instance : Neg (ShmelkinWreath R X) := ⟨fun a ↦ ⟨-a.yPart, -a.tPart⟩⟩

instance : Sub (ShmelkinWreath R X) := ⟨fun a b ↦ ⟨a.yPart - b.yPart, a.tPart - b.tPart⟩⟩

instance : SMul R (ShmelkinWreath R X) := ⟨fun r a ↦ ⟨r • a.yPart, r • a.tPart⟩⟩

@[simp] theorem zero_yPart : (0 : ShmelkinWreath R X).yPart = 0 := rfl

@[simp] theorem zero_tPart : (0 : ShmelkinWreath R X).tPart = 0 := rfl

@[simp] theorem add_yPart (a b : ShmelkinWreath R X) : (a + b).yPart = a.yPart + b.yPart := rfl

@[simp] theorem add_tPart (a b : ShmelkinWreath R X) : (a + b).tPart = a.tPart + b.tPart := rfl

@[simp] theorem neg_yPart (a : ShmelkinWreath R X) : (-a).yPart = -a.yPart := rfl

@[simp] theorem neg_tPart (a : ShmelkinWreath R X) : (-a).tPart = -a.tPart := rfl

@[simp] theorem sub_yPart (a b : ShmelkinWreath R X) : (a - b).yPart = a.yPart - b.yPart := rfl

@[simp] theorem sub_tPart (a b : ShmelkinWreath R X) : (a - b).tPart = a.tPart - b.tPart := rfl

@[simp] theorem smul_yPart (r : R) (a : ShmelkinWreath R X) : (r • a).yPart = r • a.yPart := rfl

@[simp] theorem smul_tPart (r : R) (a : ShmelkinWreath R X) : (r • a).tPart = r • a.tPart := rfl

instance : AddCommGroup (ShmelkinWreath R X) where
  add_assoc a b c := by apply ShmelkinWreath.ext <;> simp [add_assoc]
  zero_add a := by apply ShmelkinWreath.ext <;> simp
  add_zero a := by apply ShmelkinWreath.ext <;> simp
  nsmul n a := ⟨n • a.yPart, n • a.tPart⟩
  nsmul_zero a := by apply ShmelkinWreath.ext <;> exact zero_nsmul _
  nsmul_succ n a := by apply ShmelkinWreath.ext <;> exact succ_nsmul _ _
  zsmul z a := ⟨z • a.yPart, z • a.tPart⟩
  zsmul_zero' a := by apply ShmelkinWreath.ext <;> exact zero_zsmul _
  zsmul_succ' n a := by apply ShmelkinWreath.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by apply ShmelkinWreath.ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by apply ShmelkinWreath.ext <;> simp
  add_comm a b := by apply ShmelkinWreath.ext <;> simp [add_comm]
  sub_eq_add_neg a b := by apply ShmelkinWreath.ext <;> simp [sub_eq_add_neg]

instance : Module R (ShmelkinWreath R X) where
  one_smul a := by apply ShmelkinWreath.ext <;> simp
  mul_smul r s a := by apply ShmelkinWreath.ext <;> simp [mul_smul]
  smul_zero r := by apply ShmelkinWreath.ext <;> simp
  smul_add r a b := by apply ShmelkinWreath.ext <;> simp [smul_add]
  add_smul r s a := by apply ShmelkinWreath.ext <;> simp [add_smul]
  zero_smul a := by apply ShmelkinWreath.ext <;> simp

/-- Projection `ShmelkinWreath R X →ₗ[R] (X →₀ R)` onto the `yPart` coordinate. -/
def yPartLinearMap : ShmelkinWreath R X →ₗ[R] (X →₀ R) where
  toFun := ShmelkinWreath.yPart
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection `ShmelkinWreath R X →ₗ[R] (X →₀ MvPolynomial X R)` onto the `tPart` coordinate. -/
def tPartLinearMap : ShmelkinWreath R X →ₗ[R] (X →₀ MvPolynomial X R) where
  toFun := ShmelkinWreath.tPart
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem finset_sum_yPart {ι : Type*} (s : Finset ι) (f : ι → ShmelkinWreath R X) :
    (∑ i ∈ s, f i).yPart = ∑ i ∈ s, (f i).yPart :=
  map_sum yPartLinearMap f s

@[simp] theorem finset_sum_tPart {ι : Type*} (s : Finset ι) (f : ι → ShmelkinWreath R X) :
    (∑ i ∈ s, f i).tPart = ∑ i ∈ s, (f i).tPart :=
  map_sum tPartLinearMap f s

instance : Bracket (ShmelkinWreath R X) (ShmelkinWreath R X) where
  bracket a b :=
    ⟨0, FreeMetabelianLie.finsuppToMvPolynomial R X a.yPart • b.tPart -
      FreeMetabelianLie.finsuppToMvPolynomial R X b.yPart • a.tPart⟩

@[simp] theorem lie_yPart (a b : ShmelkinWreath R X) : ⁅a, b⁆.yPart = 0 := rfl

@[simp] theorem lie_tPart (a b : ShmelkinWreath R X) :
    ⁅a, b⁆.tPart =
      FreeMetabelianLie.finsuppToMvPolynomial R X a.yPart • b.tPart -
        FreeMetabelianLie.finsuppToMvPolynomial R X b.yPart • a.tPart := rfl

instance : LieRing (ShmelkinWreath R X) where
  add_lie a b c := by
    apply ShmelkinWreath.ext
    · simp
    · simp only [lie_tPart, add_yPart, add_tPart, map_add, add_smul, smul_add]
      abel
  lie_add a b c := by
    apply ShmelkinWreath.ext
    · simp
    · simp only [lie_tPart, add_yPart, add_tPart, map_add, add_smul, smul_add]
      abel
  lie_self a := by apply ShmelkinWreath.ext <;> simp
  leibniz_lie a b c := by
    apply ShmelkinWreath.ext
    · simp
    · simp only [lie_tPart, lie_yPart, map_zero, zero_smul, sub_zero, zero_sub, add_tPart,
        smul_sub]
      rw [smul_comm (FreeMetabelianLie.finsuppToMvPolynomial R X b.yPart)
        (FreeMetabelianLie.finsuppToMvPolynomial R X a.yPart) c.tPart,
        smul_comm (FreeMetabelianLie.finsuppToMvPolynomial R X c.yPart)
        (FreeMetabelianLie.finsuppToMvPolynomial R X a.yPart) b.tPart,
        smul_comm (FreeMetabelianLie.finsuppToMvPolynomial R X b.yPart)
        (FreeMetabelianLie.finsuppToMvPolynomial R X c.yPart) a.tPart]
      abel

instance : LieAlgebra R (ShmelkinWreath R X) where
  lie_smul r a b := by
    apply ShmelkinWreath.ext
    · simp
    · simp only [lie_tPart, smul_tPart, smul_yPart, map_smul]
      rw [smul_comm (FreeMetabelianLie.finsuppToMvPolynomial R X a.yPart) r b.tPart,
        smul_assoc r (FreeMetabelianLie.finsuppToMvPolynomial R X b.yPart) a.tPart, ← smul_sub]

instance instIsMetabelian : LieAlgebra.IsMetabelian R (ShmelkinWreath R X) :=
  LieAlgebra.isMetabelian_iff_lie_lie.2 fun a b c d ↦ by
    apply ShmelkinWreath.ext
    · simp
    · simp only [lie_tPart, lie_yPart, map_zero, zero_smul, sub_zero, zero_tPart]

end Instances

section Generators

variable {R X : Type*} [CommRing R]

/-- The `y`-basis element `yₓ` in `ShmelkinWreath R X`. -/
def ofY (x : X) : ShmelkinWreath R X := ⟨Finsupp.single x 1, 0⟩

/-- The `t`-basis element `tₓ` in `ShmelkinWreath R X`. -/
def ofT (x : X) : ShmelkinWreath R X := ⟨0, Finsupp.single x 1⟩

/-- The canonical wreath-product generator `yₓ + tₓ` in `ShmelkinWreath R X`. -/
def gen (x : X) : ShmelkinWreath R X := ofY x + ofT x

@[simp] theorem ofY_yPart (x : X) : (ofY x : ShmelkinWreath R X).yPart = Finsupp.single x 1 := rfl

@[simp] theorem ofY_tPart (x : X) : (ofY x : ShmelkinWreath R X).tPart = 0 := rfl

@[simp] theorem ofT_yPart (x : X) : (ofT x : ShmelkinWreath R X).yPart = 0 := rfl

@[simp] theorem ofT_tPart (x : X) : (ofT x : ShmelkinWreath R X).tPart = Finsupp.single x 1 := rfl

@[simp] theorem gen_yPart (x : X) : (gen x : ShmelkinWreath R X).yPart = Finsupp.single x 1 := by
  simp [gen]

@[simp] theorem gen_tPart (x : X) : (gen x : ShmelkinWreath R X).tPart = Finsupp.single x 1 := by
  simp [gen]

/-- Explicit coordinate formula for `ShmelkinWreath.gen x`. -/
theorem gen_eq (x : X) :
    (gen x : ShmelkinWreath R X) = ⟨Finsupp.single x 1, Finsupp.single x 1⟩ := by
  apply ShmelkinWreath.ext <;> simp

@[simp] theorem lie_ofY_ofY (x y : X) :
    ⁅(ofY x : ShmelkinWreath R X), (ofY y : ShmelkinWreath R X)⁆ = 0 := by
  apply ShmelkinWreath.ext <;> simp

@[simp] theorem lie_ofT_ofT (x y : X) :
    ⁅(ofT x : ShmelkinWreath R X), (ofT y : ShmelkinWreath R X)⁆ = 0 := by
  apply ShmelkinWreath.ext <;> simp

@[simp] theorem lie_ofY_ofT (x y : X) :
    ⁅(ofY x : ShmelkinWreath R X), ofT y⁆ =
      ⟨0, Finsupp.single y (MvPolynomial.X x : MvPolynomial X R)⟩ := by
  apply ShmelkinWreath.ext
  · simp
  · simp [Finsupp.smul_single]

@[simp] theorem lie_ofT_ofY (x y : X) :
    ⁅(ofT x : ShmelkinWreath R X), ofY y⁆ =
      ⟨0, -Finsupp.single x (MvPolynomial.X y : MvPolynomial X R)⟩ := by
  apply ShmelkinWreath.ext
  · simp
  · simp

@[simp] theorem lie_gen_gen (x y : X) :
    ⁅(gen x : ShmelkinWreath R X), gen y⁆ =
      ⟨0, Finsupp.single y (MvPolynomial.X x : MvPolynomial X R) -
        Finsupp.single x (MvPolynomial.X y : MvPolynomial X R)⟩ := by
  apply ShmelkinWreath.ext
  · simp
  · simp [Finsupp.smul_single]

end Generators

end ShmelkinWreath

/-! ### 2. The Shmel'kin homomorphism and metabelian Fox derivatives -/

namespace FreeMetabelianLie

section ShmelkinHomAndFox

variable (R X : Type*) [CommRing R]

/-- Shmel'kin's canonical Lie homomorphism `FreeMetabelianLie R X →ₗ⁅R⁆ ShmelkinWreath R X`,
sending each generator `of R x` to `yₓ + tₓ`. -/
def shmelkinHom : FreeMetabelianLie R X →ₗ⁅R⁆ LieAlgebra.ShmelkinWreath R X :=
  lift R fun x ↦ ⟨Finsupp.single x 1, Finsupp.single x 1⟩

/-- Definitional characterization of `shmelkinHom`. -/
theorem shmelkinHom_def :
    shmelkinHom R X = lift R fun x ↦ ⟨Finsupp.single x 1, Finsupp.single x 1⟩ := rfl

variable {R X}

/-- `shmelkinHom R X` sends each generator `of R x` to `(single x 1, single x 1)`. -/
@[simp] theorem shmelkinHom_of (x : X) :
    shmelkinHom R X (of R x) = ⟨Finsupp.single x 1, Finsupp.single x 1⟩ :=
  lift_of_apply _ x

/-- `shmelkinHom R X` sends each generator `of R x` to `ShmelkinWreath.gen x`. -/
theorem shmelkinHom_of_eq_gen (x : X) :
    shmelkinHom R X (of R x) = LieAlgebra.ShmelkinWreath.gen x := by
  rw [shmelkinHom_of, LieAlgebra.ShmelkinWreath.gen_eq]

/-- The metabelian Fox derivative `∂f/∂x` in `MvPolynomial X R`, defined as the `x`-th
`tPart`-coordinate of `shmelkinHom R X f`. -/
def foxDeriv (x : X) (f : FreeMetabelianLie R X) : MvPolynomial X R :=
  (shmelkinHom R X f).tPart x

/-- Definitional formula for `foxDeriv`. -/
theorem foxDeriv_def (x : X) (f : FreeMetabelianLie R X) :
    foxDeriv x f = (shmelkinHom R X f).tPart x := rfl

/-- The `yPart` of `shmelkinHom R X f` agrees with the abelianization of `f`. -/
theorem shmelkinHom_yPart (f : FreeMetabelianLie R X) :
    (shmelkinHom R X f).yPart =
      abelianizationLinearEquiv R X
        (LieAlgebra.Abelianization.mk R (FreeMetabelianLie R X) f) := by
  let K : LieSubalgebra R (FreeMetabelianLie R X) :=
    { carrier := {g : FreeMetabelianLie R X | (shmelkinHom R X g).yPart =
        abelianizationLinearEquiv R X (LieAlgebra.Abelianization.mk R (FreeMetabelianLie R X) g)}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change (shmelkinHom R X (a + b)).yPart = _
        simp only [map_add, LieAlgebra.ShmelkinWreath.add_yPart]
        rw [ha, hb]
      smul_mem' := fun r {a} ha ↦ by
        change (shmelkinHom R X (r • a)).yPart = _
        simp only [map_smul, LieAlgebra.ShmelkinWreath.smul_yPart]
        rw [ha]
      lie_mem' := fun {a b} _ _ ↦ by
        change (shmelkinHom R X ⁅a, b⁆).yPart = _
        simp [trivial_lie_zero] }
  have hle : LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (Set.range (of R)) ≤ K := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨x, rfl⟩
    change (shmelkinHom R X (of R x)).yPart = _
    simp
  rw [lieSpan_range_of_eq_top] at hle
  exact hle (LieSubalgebra.mem_top f)

@[simp] theorem foxDeriv_of [DecidableEq X] (i j : X) :
    foxDeriv j (of R i) = if i = j then 1 else 0 := by
  simp only [foxDeriv, shmelkinHom_of, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem foxDeriv_of_self (x : X) : foxDeriv x (of R x) = 1 := by
  classical simp [foxDeriv]

theorem foxDeriv_of_ne {i j : X} (h : i ≠ j) : foxDeriv j (of R i) = 0 := by
  classical simp [foxDeriv, h]

@[simp] theorem foxDeriv_zero (j : X) : foxDeriv j (0 : FreeMetabelianLie R X) = 0 := by
  simp [foxDeriv]

@[simp] theorem foxDeriv_add (j : X) (f g : FreeMetabelianLie R X) :
    foxDeriv j (f + g) = foxDeriv j f + foxDeriv j g := by
  simp [foxDeriv]

@[simp] theorem foxDeriv_neg (j : X) (f : FreeMetabelianLie R X) :
    foxDeriv j (-f) = -foxDeriv j f := by
  simp [foxDeriv]

@[simp] theorem foxDeriv_sub (j : X) (f g : FreeMetabelianLie R X) :
    foxDeriv j (f - g) = foxDeriv j f - foxDeriv j g := by
  simp [foxDeriv]

@[simp] theorem foxDeriv_smul (j : X) (r : R) (f : FreeMetabelianLie R X) :
    foxDeriv j (r • f) = r • foxDeriv j f := by
  simp [foxDeriv]

/-- Metabelian Fox derivation law on Lie brackets:
`∂⁅f, g⁆/∂x_j = y(f) · ∂g/∂x_j - y(g) · ∂f/∂x_j`. -/
theorem foxDeriv_lie (j : X) (f g : FreeMetabelianLie R X) :
    foxDeriv j ⁅f, g⁆ =
      finsuppToMvPolynomial R X (shmelkinHom R X f).yPart * foxDeriv j g -
        finsuppToMvPolynomial R X (shmelkinHom R X g).yPart * foxDeriv j f := by
  simp [foxDeriv, smul_eq_mul]

/-- The fundamental identity of metabelian Fox calculus (`Finsupp.sum` form):
`∑ j, (∂f/∂x_j) * y_j = y(f)`. -/
theorem sum_foxDeriv_mul_X (f : FreeMetabelianLie R X) :
    (shmelkinHom R X f).tPart.sum (fun j p ↦ p * MvPolynomial.X j) =
      finsuppToMvPolynomial R X (shmelkinHom R X f).yPart := by
  let evalX : (X →₀ MvPolynomial X R) →ₗ[MvPolynomial X R] MvPolynomial X R :=
    Finsupp.linearCombination (MvPolynomial X R) MvPolynomial.X
  have hevalX : ∀ t : X →₀ MvPolynomial X R,
      evalX t = t.sum (fun j p ↦ p * MvPolynomial.X j) := fun t ↦ by
    simp [evalX, Finsupp.linearCombination_apply, smul_eq_mul]
  let K : LieSubalgebra R (FreeMetabelianLie R X) :=
    { carrier := {g : FreeMetabelianLie R X |
        evalX (shmelkinHom R X g).tPart = finsuppToMvPolynomial R X (shmelkinHom R X g).yPart}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change evalX (shmelkinHom R X (a + b)).tPart = _
        simp only [map_add, LieAlgebra.ShmelkinWreath.add_tPart,
          LieAlgebra.ShmelkinWreath.add_yPart]
        rw [ha, hb]
      smul_mem' := fun r {a} ha ↦ by
        change evalX (shmelkinHom R X (r • a)).tPart = _
        simp only [map_smul, LieAlgebra.ShmelkinWreath.smul_tPart,
          LieAlgebra.ShmelkinWreath.smul_yPart]
        have hsmul : ∀ (r : R) (t : X →₀ MvPolynomial X R), evalX (r • t) = r • evalX t := by
          intro r t; rw [← algebraMap_smul (MvPolynomial X R) r t, evalX.map_smul,
            algebraMap_smul]
        rw [hsmul, ha]
      lie_mem' := fun {a b} ha hb ↦ by
        change evalX (shmelkinHom R X ⁅a, b⁆).tPart =
          finsuppToMvPolynomial R X (shmelkinHom R X ⁅a, b⁆).yPart
        simp only [LieHom.map_lie, LieAlgebra.ShmelkinWreath.lie_tPart,
          LieAlgebra.ShmelkinWreath.lie_yPart, map_zero, map_sub, evalX.map_smul, smul_eq_mul]
        change finsuppToMvPolynomial R X (shmelkinHom R X a).yPart *
            evalX (shmelkinHom R X b).tPart -
          finsuppToMvPolynomial R X (shmelkinHom R X b).yPart *
            evalX (shmelkinHom R X a).tPart = 0
        rw [ha, hb, mul_comm, sub_self] }
  have hle : LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (Set.range (of R)) ≤ K := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨x, rfl⟩
    change evalX (shmelkinHom R X (of R x)).tPart = _
    simp [hevalX]
  rw [lieSpan_range_of_eq_top] at hle
  rw [← hevalX]
  exact hle (LieSubalgebra.mem_top f)

/-- The fundamental identity of metabelian Fox calculus (`Fintype X` form):
`∑ j : X, foxDeriv j f * MvPolynomial.X j = finsuppToMvPolynomial R X (shmelkinHom R X f).yPart`. -/
theorem sum_fintype_foxDeriv_mul_X [Fintype X] (f : FreeMetabelianLie R X) :
    ∑ j : X, foxDeriv j f * MvPolynomial.X j =
      finsuppToMvPolynomial R X (shmelkinHom R X f).yPart := by
  rw [← sum_foxDeriv_mul_X f, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  rfl

/-- `finsuppToMvPolynomial R X : (X →₀ R) →ₗ[R] MvPolynomial X R` is injective for every
commutative ring `R` and type `X`. -/
theorem finsuppToMvPolynomial_injective :
    Function.Injective (finsuppToMvPolynomial R X) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro v hv
  ext x
  have hc := congrArg (fun p : MvPolynomial X R ↦ p.coeff (Finsupp.single x 1)) hv
  rw [AddMonoidAlgebra.coeff_zero] at hc
  have hcoeff : ∀ w : X →₀ R,
      (finsuppToMvPolynomial R X w).coeff (Finsupp.single x 1) = w x := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single y r =>
      simp only [finsuppToMvPolynomial_single, AddMonoidAlgebra.coeff_smul, FunLike.coe_smul,
        Pi.smul_apply, MvPolynomial.coeff_X, smul_eq_mul]
      by_cases hyx : y = x
      · subst hyx
        simp
      · have hne : Finsupp.single y (1 : ℕ) ≠ Finsupp.single x 1 := by
          intro h
          exact hyx ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).1 h)
        rw [ite_eq_right hne.symm, mul_zero, Finsupp.single_eq_of_ne (Ne.symm hyx)]
  rw [hcoeff] at hc
  exact hc

/-- An element `f` lies in the derived ideal `[M, M]` if and only if its Shmel'kin `yPart`
vanishes. -/
theorem mem_derivedSeries_one_iff_yPart_eq_zero (f : FreeMetabelianLie R X) :
    f ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 ↔
      (shmelkinHom R X f).yPart = 0 := by
  rw [shmelkinHom_yPart, LinearEquiv.map_eq_zero_iff,
    LieAlgebra.Abelianization.mk_eq_zero_iff]

/-- An element `f` lies in the derived ideal `[M, M]` if and only if
`∑ j, (∂f/∂x_j) * y_j = 0` (`Finsupp.sum` form). -/
theorem mem_derivedSeries_one_iff_tPart_sum_eq_zero (f : FreeMetabelianLie R X) :
    f ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 ↔
      (shmelkinHom R X f).tPart.sum (fun j p ↦ p * MvPolynomial.X j) = 0 := by
  rw [mem_derivedSeries_one_iff_yPart_eq_zero, sum_foxDeriv_mul_X,
    ← (finsuppToMvPolynomial R X).map_zero,
    (finsuppToMvPolynomial_injective (R := R) (X := X)).eq_iff]

/-- An element `f` lies in the derived ideal `[M, M]` if and only if
`∑ j : X, foxDeriv j f * MvPolynomial.X j = 0` (`Fintype X` form). -/
theorem mem_derivedSeries_one_iff_sum_foxDeriv_mul_X_eq_zero [Fintype X]
    (f : FreeMetabelianLie R X) :
    f ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 ↔
      ∑ j : X, foxDeriv j f * MvPolynomial.X j = 0 := by
  rw [mem_derivedSeries_one_iff_yPart_eq_zero, sum_fintype_foxDeriv_mul_X,
    ← (finsuppToMvPolynomial R X).map_zero,
    (finsuppToMvPolynomial_injective (R := R) (X := X)).eq_iff]

/-- Every element of `[M, M]` satisfies the homogeneous Fox relation
`∑ j, (∂f/∂x_j) * y_j = 0` (`Finsupp.sum` form). -/
theorem sum_foxDeriv_mul_X_of_mem_derivedSeries_one {f : FreeMetabelianLie R X}
    (hf : f ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    (shmelkinHom R X f).tPart.sum (fun j p ↦ p * MvPolynomial.X j) = 0 :=
  (mem_derivedSeries_one_iff_tPart_sum_eq_zero f).1 hf

/-- Every element of `[M, M]` satisfies `∑ j : X, foxDeriv j f * MvPolynomial.X j = 0`. -/
theorem sum_fintype_foxDeriv_mul_X_of_mem_derivedSeries_one [Fintype X]
    {f : FreeMetabelianLie R X}
    (hf : f ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    ∑ j : X, foxDeriv j f * MvPolynomial.X j = 0 :=
  (mem_derivedSeries_one_iff_sum_foxDeriv_mul_X_eq_zero f).1 hf

end ShmelkinHomAndFox

/-! ### 3. Shmel'kin's embedding theorem and exact range -/

section ShmelkinEmbedding

private def adEnd (R X : Type*) [CommRing R] (x : X) :
    Module.End R (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) where
  toFun u := ⟨⁅of R x, (u : FreeMetabelianLie R X)⁆,
    (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1).lie_mem u.property⟩
  map_add' u v := by ext; simp [lie_add]
  map_smul' r u := by ext; simp [lie_smul]

private lemma adEnd_comm (R X : Type*) [CommRing R] (x y : X) :
    Commute (adEnd R X x) (adEnd R X y) := by
  ext u
  change ⁅of R x, ⁅of R y, (u : FreeMetabelianLie R X)⁆⁆ =
    ⁅of R y, ⁅of R x, (u : FreeMetabelianLie R X)⁆⁆
  have hmem : ⁅of R x, of R y⁆ ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial
  have htriv :
      ⁅(⟨⁅of R x, of R y⁆, hmem⟩ : LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1), u⁆ =
        0 :=
    trivial_lie_zero _ _ _ _
  have h0 : ⁅⁅of R x, of R y⁆, (u : FreeMetabelianLie R X)⁆ = 0 :=
    congrArg Subtype.val htriv
  rw [leibniz_lie (of R x) (of R y) (u : FreeMetabelianLie R X), h0, zero_add]

private lemma adEnd_mem_closure_comm {R X : Type*} [CommRing R] {a b :
    Module.End R (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1)}
    (ha : a ∈ Submonoid.closure (Set.range (adEnd R X)))
    (hb : b ∈ Submonoid.closure (Set.range (adEnd R X))) : Commute a b := by
  induction ha using Submonoid.closure_induction generalizing b with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hb using Submonoid.closure_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact adEnd_comm R X i j
    | one => exact Commute.one_right _
    | mul y z _ _ hy hz => exact hy.mul_right hz
  | one => exact Commute.one_left b
  | mul x y _ _ hx hy => exact (hx hb).mul_left (hy hb)

@[ext]
private structure AdSubmonoid (R X : Type*) [CommRing R] where
  val : Module.End R (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1)
  mem : val ∈ Submonoid.closure (Set.range (adEnd R X))

private instance (R X : Type*) [CommRing R] : CommMonoid (AdSubmonoid R X) where
  one := ⟨1, one_mem _⟩
  mul a b := ⟨a.val * b.val, mul_mem a.mem b.mem⟩
  one_mul a := by ext1; exact one_mul a.val
  mul_one a := by ext1; exact mul_one a.val
  mul_assoc a b c := by ext1; exact mul_assoc a.val b.val c.val
  mul_comm a b := by ext1; exact adEnd_mem_closure_comm a.mem b.mem

private def adMonoidHom (R X : Type*) [CommRing R] :
    Multiplicative (X →₀ ℕ) →*
      Module.End R (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :=
  let toEnd : AdSubmonoid R X →*
      Module.End R (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :=
    { toFun := AdSubmonoid.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let toS : Multiplicative (X →₀ ℕ) →* AdSubmonoid R X :=
    { toFun := fun s ↦
        s.toAdd.prod fun x e ↦
          (⟨adEnd R X x, Submonoid.subset_closure ⟨x, rfl⟩⟩ : AdSubmonoid R X) ^ e
      map_one' := by
        change Finsupp.prod (0 : X →₀ ℕ) _ = 1
        simp [Finsupp.prod]
      map_mul' := fun s₁ s₂ ↦ by
        classical
        change Finsupp.prod (s₁.toAdd + s₂.toAdd) _ = _
        exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _) }
  toEnd.comp toS

private def adPolyAct (R X : Type*) [CommRing R] :
    MvPolynomial X R →ₐ[R]
      Module.End R (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :=
  AddMonoidAlgebra.lift R
    (Module.End R (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1))
    (X →₀ ℕ) (adMonoidHom R X)

private lemma adPolyAct_X {R X : Type*} [CommRing R] (x : X)
    (u : LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    (adPolyAct R X (MvPolynomial.X x) u : FreeMetabelianLie R X) =
      ⁅of R x, (u : FreeMetabelianLie R X)⁆ := by
  have h1 : adPolyAct R X (MvPolynomial.X x) = adEnd R X x := by
    change AddMonoidAlgebra.lift R _ (X →₀ ℕ) (adMonoidHom R X)
      (AddMonoidAlgebra.single (Finsupp.single x 1) (1 : R)) = adEnd R X x
    rw [AddMonoidAlgebra.lift_single, one_smul]
    dsimp [adMonoidHom]
    rw [Finsupp.prod_single_index
      (h := fun y e ↦ (⟨adEnd R X y, Submonoid.subset_closure ⟨y, rfl⟩⟩ : AdSubmonoid R X) ^ e)
      (pow_zero _), pow_one]
  rw [h1]
  rfl

private lemma adPolyAct_mul {R X : Type*} [CommRing R] (p q : MvPolynomial X R)
    (u : LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    adPolyAct R X (p * q) u = adPolyAct R X p (adPolyAct R X q u) := by
  rw [map_mul]; rfl

private lemma adPolyAct_C {R X : Type*} [CommRing R] (r : R)
    (u : LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    adPolyAct R X (MvPolynomial.C r) u = r • u := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rfl

private lemma lie_of_adPolyAct {R X : Type*} [CommRing R] (x : X) (p : MvPolynomial X R)
    (u : LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    ⁅of R x, (adPolyAct R X p u : FreeMetabelianLie R X)⁆ =
      (adPolyAct R X (MvPolynomial.X x * p) u : FreeMetabelianLie R X) := by
  rw [adPolyAct_mul, adPolyAct_X]

private lemma shmelkinHom_adPolyAct_tPart {R X : Type*} [CommRing R] (p : MvPolynomial X R)
    (u : LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    (shmelkinHom R X (adPolyAct R X p u : FreeMetabelianLie R X)).tPart =
      p • (shmelkinHom R X (u : FreeMetabelianLie R X)).tPart := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [adPolyAct_C]
    simp only [SetLike.val_smul, map_smul, LieAlgebra.ShmelkinWreath.smul_tPart]
    rw [← algebraMap_smul (MvPolynomial X R) r, MvPolynomial.C_eq_algebraMap]
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, Submodule.coe_add, map_add,
      LieAlgebra.ShmelkinWreath.add_tPart, add_smul, hp, hq]
  | mul_X p x hp =>
    rw [mul_comm, ← lie_of_adPolyAct, LieHom.map_lie, LieAlgebra.ShmelkinWreath.lie_tPart]
    have hy : (shmelkinHom R X (adPolyAct R X p u : FreeMetabelianLie R X)).yPart = 0 :=
      (mem_derivedSeries_one_iff_yPart_eq_zero _).1 (adPolyAct R X p u).property
    rw [hy, map_zero, zero_smul, sub_zero, shmelkinHom_of, finsuppToMvPolynomial_single,
      one_smul, hp, ← mul_smul, mul_comm]

private lemma lie_of_mem_derivedSeries_one {R X : Type*} [CommRing R] (a b : X) :
    ⁅of R a, of R b⁆ ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie trivial trivial

private def reducedBracket {R X : Type*} [CommRing R] (α : X →₀ ℕ) (a b : X) :
    FreeMetabelianLie R X :=
  (adPolyAct R X (MvPolynomial.monomial α 1)
    ⟨⁅of R a, of R b⁆, lie_of_mem_derivedSeries_one a b⟩ :
    LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1)

private lemma reducedBracket_mem {R X : Type*} [CommRing R] (α : X →₀ ℕ) (a b : X) :
    reducedBracket (R := R) α a b ∈
      (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1).toSubmodule :=
  (adPolyAct R X (MvPolynomial.monomial α 1) _).property

private lemma shmelkinHom_reducedBracket_tPart {R X : Type*} [CommRing R]
    (α : X →₀ ℕ) (a b : X) :
    (shmelkinHom R X (reducedBracket (R := R) α a b)).tPart =
      Finsupp.single b (MvPolynomial.monomial (α + Finsupp.single a 1) 1) -
        Finsupp.single a (MvPolynomial.monomial (α + Finsupp.single b 1) 1) := by
  unfold reducedBracket
  rw [shmelkinHom_adPolyAct_tPart]
  have hbr : (shmelkinHom R X ⁅of R a, of R b⁆).tPart =
      Finsupp.single b (MvPolynomial.X a : MvPolynomial X R) -
        Finsupp.single a (MvPolynomial.X b : MvPolynomial X R) := by
    simp [Finsupp.smul_single]
  rw [hbr, smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
    MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

private lemma derivedSeries_one_le_span_reducedBracket {R X : Type*} [CommRing R]
    [LinearOrder X] :
    (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1).toSubmodule ≤
      Submodule.span R {z : FreeMetabelianLie R X |
        ∃ (α : X →₀ ℕ) (a b : X), a < b ∧ (∀ i ∈ α.support, a ≤ i) ∧
          z = reducedBracket (R := R) α a b} := by
  classical
  let B : Set (FreeMetabelianLie R X) :=
    {z | ∃ (α : X →₀ ℕ) (a b : X), a < b ∧ (∀ i ∈ α.support, a ≤ i) ∧
      z = reducedBracket (R := R) α a b}
  let M : Submodule R (FreeMetabelianLie R X) := Submodule.span R B
  have hM_le_D : M ≤ (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1).toSubmodule :=
    Submodule.span_le.2 <| by
      rintro _ ⟨α, a, b, _, _, rfl⟩
      exact reducedBracket_mem α a b
  have hof_bracket_mem : ∀ a b : X, ⁅of R a, of R b⁆ ∈ M := fun a b ↦ by
    rcases lt_trichotomy a b with hab | rfl | hba
    · refine Submodule.subset_span ⟨0, a, b, hab, by simp, ?_⟩
      simp [reducedBracket, MvPolynomial.monomial_zero']
    · simp
    · rw [← neg_neg ⁅of R a, of R b⁆, ← lie_skew]
      refine M.neg_mem (Submodule.subset_span ⟨0, b, a, hba, by simp, ?_⟩)
      simp [reducedBracket, MvPolynomial.monomial_zero']
  have hof_act_mem : ∀ (x : X) {m : FreeMetabelianLie R X}, m ∈ M → ⁅of R x, m⁆ ∈ M := by
    intro x m hm
    induction hm using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨α, a, b, hab, hsupp, rfl⟩ := hz
      by_cases hax : a ≤ x
      · refine Submodule.subset_span ⟨α + Finsupp.single x 1, a, b, hab, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_union.1 (Finsupp.support_add hi) with hiα | hix
          · exact hsupp i hiα
          · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hix)]; exact hax
        · unfold reducedBracket
          rw [lie_of_adPolyAct, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
            add_comm (Finsupp.single x 1) α]
      · have hxa : x < a := lt_of_not_ge hax
        have hxb : x < b := lt_trans hxa hab
        have hjac : ⁅of R x, ⁅of R a, of R b⁆⁆ =
            ⁅of R a, ⁅of R x, of R b⁆⁆ - ⁅of R b, ⁅of R x, of R a⁆⁆ := by
          rw [leibniz_lie, ← lie_skew ⁅of R x, of R a⁆ (of R b)]
          abel
        have hjac_sub :
            adPolyAct R X (MvPolynomial.X x)
                ⟨⁅of R a, of R b⁆, lie_of_mem_derivedSeries_one a b⟩ =
              adPolyAct R X (MvPolynomial.X a)
                  ⟨⁅of R x, of R b⁆, lie_of_mem_derivedSeries_one x b⟩ -
                adPolyAct R X (MvPolynomial.X b)
                  ⟨⁅of R x, of R a⁆, lie_of_mem_derivedSeries_one x a⟩ := by
          ext; simpa [adPolyAct_X] using hjac
        have hact : ⁅of R x, reducedBracket (R := R) α a b⁆ =
            reducedBracket (R := R) (α + Finsupp.single a 1) x b -
              reducedBracket (R := R) (α + Finsupp.single b 1) x a := by
          unfold reducedBracket
          rw [lie_of_adPolyAct, mul_comm (MvPolynomial.X x) (MvPolynomial.monomial α 1),
            adPolyAct_mul, hjac_sub, map_sub, Submodule.coe_sub,
            ← adPolyAct_mul, ← adPolyAct_mul]
          simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hact]
        refine M.sub_mem (Submodule.subset_span ⟨α + Finsupp.single a 1, x, b, hxb, ?_, rfl⟩)
          (Submodule.subset_span ⟨α + Finsupp.single b 1, x, a, hxa, ?_, rfl⟩)
        · intro i hi
          rcases Finset.mem_union.1 (Finsupp.support_add hi) with hiα | hia
          · exact le_trans (le_of_lt hxa) (hsupp i hiα)
          · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hia)]; exact le_of_lt hxa
        · intro i hi
          rcases Finset.mem_union.1 (Finsupp.support_add hi) with hiα | hib
          · exact le_trans (le_of_lt hxa) (hsupp i hiα)
          · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hib)]; exact le_of_lt hxb
    | zero => simp [M.zero_mem]
    | add _ _ _ _ ha hb => rw [lie_add]; exact M.add_mem ha hb
    | smul r _ _ ha => rw [lie_smul]; exact M.smul_mem r ha
  let K : LieSubalgebra R (FreeMetabelianLie R X) :=
    { carrier := {z : FreeMetabelianLie R X | ∀ m ∈ M, ⁅z, m⁆ ∈ M}
      zero_mem' := fun m _ ↦ by simp [M.zero_mem]
      add_mem' := fun {z₁ z₂} hz₁ hz₂ m hm ↦ by
        change ⁅z₁ + z₂, m⁆ ∈ M; rw [add_lie]; exact M.add_mem (hz₁ m hm) (hz₂ m hm)
      smul_mem' := fun r {z} hz m hm ↦ by
        change ⁅r • z, m⁆ ∈ M; rw [smul_lie]; exact M.smul_mem r (hz m hm)
      lie_mem' := fun {z₁ z₂} hz₁ hz₂ m hm ↦ by
        have hid : ⁅⁅z₁, z₂⁆, m⁆ = ⁅z₁, ⁅z₂, m⁆⁆ - ⁅z₂, ⁅z₁, m⁆⁆ := by
          rw [leibniz_lie z₁ z₂ m]; abel
        rw [hid]; exact M.sub_mem (hz₁ _ (hz₂ m hm)) (hz₂ _ (hz₁ m hm)) }
  have hK : LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (Set.range (of R)) ≤ K := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨x, rfl⟩
    exact fun m hm ↦ hof_act_mem x hm
  rw [lieSpan_range_of_eq_top] at hK
  have hz_act : ∀ (z : FreeMetabelianLie R X) {m : FreeMetabelianLie R X}, m ∈ M → ⁅z, m⁆ ∈ M :=
    fun z _ hm ↦ hK (LieSubalgebra.mem_top z) _ hm
  have hspan_of_bracket : ∀ {s₁ s₂ : FreeMetabelianLie R X},
      s₁ ∈ Submodule.span R (Set.range (of R)) →
      s₂ ∈ Submodule.span R (Set.range (of R)) → ⁅s₁, s₂⁆ ∈ M := by
    intro s₁ s₂ hs₁ hs₂
    induction hs₁ using Submodule.span_induction generalizing s₂ with
    | mem _ h =>
      obtain ⟨a, rfl⟩ := h
      induction hs₂ using Submodule.span_induction with
      | mem _ h' => obtain ⟨b, rfl⟩ := h'; exact hof_bracket_mem a b
      | zero => simp [M.zero_mem]
      | add _ _ _ _ ha hb => rw [lie_add]; exact M.add_mem ha hb
      | smul r _ _ ha => rw [lie_smul]; exact M.smul_mem r ha
    | zero => simp [M.zero_mem]
    | add _ _ _ _ ha hb => rw [add_lie]; exact M.add_mem (ha hs₂) (hb hs₂)
    | smul r _ _ ha => rw [smul_lie]; exact M.smul_mem r (ha hs₂)
  let D := LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1
  have hL_bracket : ∀ u v : FreeMetabelianLie R X,
      u ∈ (Submodule.span R (Set.range (of R)) ⊔ M : Submodule R (FreeMetabelianLie R X)) →
      v ∈ (Submodule.span R (Set.range (of R)) ⊔ M : Submodule R (FreeMetabelianLie R X)) →
      ⁅u, v⁆ ∈ M := by
    intro u v hu hv
    rw [Submodule.mem_sup] at hu hv
    obtain ⟨s₁, hs₁, m₁, hm₁, rfl⟩ := hu
    obtain ⟨s₂, hs₂, m₂, hm₂, rfl⟩ := hv
    have hm₁₂ : ⁅m₁, m₂⁆ = 0 :=
      congrArg Subtype.val
        (trivial_lie_zero _ _ (⟨m₁, hM_le_D hm₁⟩ : D) (⟨m₂, hM_le_D hm₂⟩ : D))
    have hid : ⁅s₁ + m₁, s₂ + m₂⁆ = ⁅s₁, s₂⁆ + ⁅s₁, m₂⁆ - ⁅s₂, m₁⁆ + ⁅m₁, m₂⁆ := by
      rw [add_lie, lie_add, lie_add, ← lie_skew m₁ s₂]; abel
    rw [hid, hm₁₂, add_zero]
    exact M.sub_mem (M.add_mem (hspan_of_bracket hs₁ hs₂) (hz_act s₁ hm₂)) (hz_act s₂ hm₁)
  let L₀ : LieSubalgebra R (FreeMetabelianLie R X) :=
    { carrier := (Submodule.span R (Set.range (of R)) ⊔ M : Submodule R (FreeMetabelianLie R X))
      zero_mem' := Submodule.zero_mem _
      add_mem' := Submodule.add_mem _
      smul_mem' := fun r {u} hu ↦ Submodule.smul_mem _ r hu
      lie_mem' := fun {u v} hu hv ↦ Submodule.mem_sup_right (hL_bracket u v hu hv) }
  have hL₀ : LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (Set.range (of R)) ≤ L₀ := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, rfl⟩)
  rw [lieSpan_range_of_eq_top] at hL₀
  rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
    Submodule.span_le]
  rintro _ ⟨a, b, rfl⟩
  exact hL_bracket a b (hL₀ (LieSubalgebra.mem_top a)) (hL₀ (LieSubalgebra.mem_top b))

private lemma tPart_eq_zero_imp_eq_zero_of_mem_derivedSeries_one {R X : Type*} [CommRing R]
    [LinearOrder X] {u : FreeMetabelianLie R X}
    (hu : u ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1)
    (ht : (shmelkinHom R X u).tPart = 0) : u = 0 := by
  classical
  let I : Type _ := {t : (X →₀ ℕ) × X × X // t.2.1 < t.2.2 ∧ ∀ i ∈ t.1.support, t.2.1 ≤ i}
  let v : I → FreeMetabelianLie R X := fun t ↦
    reducedBracket (R := R) t.val.1 t.val.2.1 t.val.2.2
  have hspan : (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1).toSubmodule ≤
      Submodule.span R (Set.range v) := by
    refine le_trans derivedSeries_one_le_span_reducedBracket (Submodule.span_le.2 ?_)
    rintro _ ⟨α, a, b, hab, hsupp, rfl⟩
    exact Submodule.subset_span ⟨⟨(α, a, b), hab, hsupp⟩, rfl⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hspan hu)
  let tMap : FreeMetabelianLie R X →ₗ[R] (X →₀ MvPolynomial X R) :=
    { toFun := fun f ↦ (shmelkinHom R X f).tPart
      map_add' := fun a b ↦ by simp
      map_smul' := fun r a ↦ by simp }
  have hsum : (∑ t ∈ c.support, c t • (shmelkinHom R X (v t)).tPart) = 0 := by
    have h1 := congrArg tMap hc
    rw [Finsupp.sum, map_sum] at h1
    simpa [tMap, ht] using h1
  have hc_zero : ∀ t₀ : I, c t₀ = 0 := by
    intro t₀
    rcases t₀ with ⟨⟨α₀, a₀, b₀⟩, ha₀b₀, hsupp₀⟩
    let m₀ : X →₀ ℕ := α₀ + Finsupp.single a₀ 1
    have hm₀_mem : a₀ ∈ m₀.support := by
      simp [m₀, Finsupp.mem_support_iff]
    have hcoeff_sum := congrArg (fun f : X →₀ MvPolynomial X R ↦ (f b₀).coeff m₀) hsum
    rw [FunLike.coe_sum, Finset.sum_apply, MvPolynomial.coeff_sum, FunLike.coe_zero,
      Pi.zero_apply, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
      at hcoeff_sum
    have hterm : ∀ t : I,
        ((shmelkinHom R X (v t)).tPart b₀).coeff m₀ =
          if t = ⟨(α₀, a₀, b₀), ha₀b₀, hsupp₀⟩ then 1 else 0 := by
      rintro ⟨⟨α, a, b⟩, hab, hsupp⟩
      change ((shmelkinHom R X (reducedBracket (R := R) α a b)).tPart b₀).coeff m₀ = _
      rw [shmelkinHom_reducedBracket_tPart, FunLike.coe_sub, Pi.sub_apply,
        AddMonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply]
      have hneg :
          ((Finsupp.single a (MvPolynomial.monomial (α + Finsupp.single b 1) (1 : R))) b₀).coeff
              m₀ = 0 := by
        by_cases hab₀ : a = b₀
        · subst hab₀
          rw [Finsupp.single_eq_same, MvPolynomial.coeff_monomial]
          split_ifs with heq
          · have hmem : a₀ ∈ (α + Finsupp.single b 1).support := by rw [← heq]; exact hm₀_mem
            have hle : a ≤ a₀ := by
              rcases Finset.mem_union.1 (Finsupp.support_add hmem) with hi | hi
              · exact hsupp a₀ hi
              · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hi)]
                exact le_of_lt hab
            exact absurd (lt_of_lt_of_le ha₀b₀ hle) (lt_irrefl a₀)
          · rfl
        · rw [Finsupp.single_eq_of_ne (Ne.symm hab₀), AddMonoidAlgebra.coeff_zero,
            FunLike.coe_zero, Pi.zero_apply]
      rw [hneg, sub_zero]
      by_cases hbb₀ : b = b₀
      · subst hbb₀
        rw [Finsupp.single_eq_same, MvPolynomial.coeff_monomial]
        have heq_iff : α + Finsupp.single a 1 = m₀ ↔
            (⟨(α, a, b), hab, hsupp⟩ : I) = ⟨(α₀, a₀, b), ha₀b₀, hsupp₀⟩ := by
          constructor
          · intro heq
            have ha₁ : a ≤ a₀ := by
              have hmem : a₀ ∈ (α + Finsupp.single a 1).support := by rw [heq]; exact hm₀_mem
              rcases Finset.mem_union.1 (Finsupp.support_add hmem) with hi | hi
              · exact hsupp a₀ hi
              · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hi)]
            have ha₂ : a₀ ≤ a := by
              have hmem : a ∈ m₀.support := by
                rw [← heq]; simp [Finsupp.mem_support_iff]
              rcases Finset.mem_union.1 (Finsupp.support_add hmem) with hi | hi
              · exact hsupp₀ a hi
              · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hi)]
            have ha_eq : a = a₀ := le_antisymm ha₁ ha₂
            subst ha_eq
            have hα : α = α₀ := add_right_cancel heq
            subst hα
            rfl
          · intro hsub
            cases hsub
            rfl
        exact if_congr (eq_comm.trans heq_iff) rfl rfl
      · rw [Finsupp.single_eq_of_ne (Ne.symm hbb₀), AddMonoidAlgebra.coeff_zero,
          FunLike.coe_zero, Pi.zero_apply, ite_eq_right]
        intro hsub
        exact absurd (congrArg (fun t : I ↦ t.val.2.2) hsub) hbb₀
    simp only [FunLike.coe_smul, Pi.smul_apply, AddMonoidAlgebra.coeff_smul, smul_eq_mul,
      hterm] at hcoeff_sum
    by_cases hmem : ⟨(α₀, a₀, b₀), ha₀b₀, hsupp₀⟩ ∈ c.support
    · rw [Finset.sum_eq_single ⟨(α₀, a₀, b₀), ha₀b₀, hsupp₀⟩
        (fun t _ htne ↦ by simp [htne]) (fun h ↦ absurd hmem h)] at hcoeff_sum
      simpa using hcoeff_sum
    · exact Finsupp.notMem_support_iff.1 hmem
  have hc0 : c = 0 := Finsupp.ext hc_zero
  rw [← hc, hc0, Finsupp.sum_zero_index]

/-- **Shmel'kin's embedding theorem**: `shmelkinHom R X` is injective for every commutative ring
`R` and every generating type `X`. -/
theorem shmelkinHom_injective (R X : Type*) [CommRing R] :
    Function.Injective (shmelkinHom R X) := by
  classical
  obtain ⟨lo, _⟩ := exists_wellFoundedLT X
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hy : (shmelkinHom R X f).yPart = 0 := by rw [hf]; rfl
  have ht : (shmelkinHom R X f).tPart = 0 := by rw [hf]; rfl
  have hmem : f ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 :=
    (mem_derivedSeries_one_iff_yPart_eq_zero f).2 hy
  exact @tPart_eq_zero_imp_eq_zero_of_mem_derivedSeries_one R X _ lo f hmem ht

/-- An element `f : FreeMetabelianLie R X` vanishes if and only if both its `yPart` and all its
metabelian Fox derivatives vanish. -/
theorem foxDeriv_eq_zero_iff {R X : Type*} [CommRing R] (f : FreeMetabelianLie R X) :
    ((∀ j, foxDeriv j f = 0) ∧ (shmelkinHom R X f).yPart = 0) ↔ f = 0 := by
  constructor
  · rintro ⟨ht, hy⟩
    apply shmelkinHom_injective R X
    ext j
    · simp [hy]
    · simp [← foxDeriv_def, ht j]
  · rintro rfl
    simp [foxDeriv]

/-- An element of the derived ideal `[M, M]` vanishes if and only if all of its metabelian Fox
derivatives vanish. -/
theorem foxDeriv_eq_zero_iff_of_mem_derivedSeries_one {R X : Type*} [CommRing R]
    {f : FreeMetabelianLie R X}
    (hf : f ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    (∀ j, foxDeriv j f = 0) ↔ f = 0 := by
  rw [← foxDeriv_eq_zero_iff f, and_iff_left ((mem_derivedSeries_one_iff_yPart_eq_zero f).1 hf)]

private lemma poly_exists_coeff_mul_X {R X : Type*} [CommRing R]
    (s : Finset X) (p : MvPolynomial X R)
    (hp : ∀ α ∈ p.support, ∃ j ∈ s, 1 ≤ α j) :
    ∃ q : X → MvPolynomial X R, p = ∑ j ∈ s, q j * MvPolynomial.X j := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    have hp0 : p = 0 := by
      by_contra hpne
      obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.2 hpne
      obtain ⟨j, hj, _⟩ := hp α hα
      exact Finset.notMem_empty j hj
    exact ⟨0, by simp [hp0]⟩
  | @insert j₀ s' hj₀ ih =>
    let p₁ : MvPolynomial X R :=
      ∑ α ∈ p.support with 1 ≤ α j₀,
        MvPolynomial.monomial (α - Finsupp.single j₀ 1) (p.coeff α)
    have hp₁ : p₁ * MvPolynomial.X j₀ =
        ∑ α ∈ p.support with 1 ≤ α j₀, MvPolynomial.monomial α (p.coeff α) := by
      simp only [p₁, Finset.sum_mul, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hα1 : 1 ≤ α j₀ := (Finset.mem_filter.1 hα).2
      have hadd : α - Finsupp.single j₀ 1 + Finsupp.single j₀ 1 = α := by
        ext k
        by_cases hk : k = j₀
        · subst hk; simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]; omega
        · simp [hk]
      rw [hadd]
    have hp₂_eq : p - p₁ * MvPolynomial.X j₀ =
        ∑ α ∈ p.support with ¬ (1 ≤ α j₀), MvPolynomial.monomial α (p.coeff α) := by
      have has := MvPolynomial.as_sum p
      rw [← Finset.sum_filter_add_sum_filter_not p.support (fun α ↦ 1 ≤ α j₀)] at has
      rw [hp₁]
      exact sub_eq_of_eq_add' has
    have hp₂ : ∀ β ∈ (p - p₁ * MvPolynomial.X j₀).support, ∃ j ∈ s', 1 ≤ β j := by
      intro β hβ
      rw [hp₂_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hβ
      have hmem : β ∈ p.support.filter (fun α ↦ ¬ (1 ≤ α j₀)) := by
        by_contra hnot
        have hzero : (∑ α ∈ p.support with ¬ (1 ≤ α j₀),
            (MvPolynomial.monomial α (p.coeff α)).coeff β) = 0 :=
          Finset.sum_eq_zero fun α hα ↦ by
            rw [MvPolynomial.coeff_monomial, ite_eq_right]
            exact fun heq ↦ hnot (heq ▸ hα)
        exact hβ hzero
      obtain ⟨hβ_supp, hβ_not⟩ := Finset.mem_filter.1 hmem
      obtain ⟨j, hj_ins, hj_le⟩ := hp β hβ_supp
      rcases Finset.mem_insert.1 hj_ins with rfl | hj_s'
      · exact absurd hj_le hβ_not
      · exact ⟨j, hj_s', hj_le⟩
    obtain ⟨q', hq'⟩ := ih (p - p₁ * MvPolynomial.X j₀) hp₂
    refine ⟨fun j ↦ if j = j₀ then p₁ else q' j, ?_⟩
    rw [Finset.sum_insert hj₀]
    dsimp only
    rw [ite_eq_left rfl]
    have hsum_congr : (∑ j ∈ s', (if j = j₀ then p₁ else q' j) * MvPolynomial.X j) =
        ∑ j ∈ s', q' j * MvPolynomial.X j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hj)
      rw [ite_eq_right hne]
    rw [hsum_congr, ← hq', add_sub_cancel]

private lemma koszul_cycle_mem_range_shmelkinHom {R X : Type*} [CommRing R] :
    ∀ (n : ℕ) (t : X →₀ MvPolynomial X R),
      t.support.card ≤ n →
      t.sum (fun j p ↦ p * MvPolynomial.X j) = 0 →
      ∃ u ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1,
        (shmelkinHom R X u).tPart = t := by
  classical
  intro n
  induction n with
  | zero =>
    intro t hn _
    have h0 : t = 0 := by
      rw [Nat.le_zero, Finset.card_eq_zero, Finsupp.support_eq_empty] at hn
      exact hn
    exact ⟨0, Submodule.zero_mem _, by simp [h0]⟩
  | succ n ih =>
    intro t hn ht
    by_cases hcard : t.support.card ≤ n
    · exact ih t hcard ht
    · have hpos : 0 < t.support.card := by omega
      obtain ⟨m, hm⟩ := Finset.card_pos.1 hpos
      let s : Finset X := t.support.erase m
      have hs_card : s.card ≤ n := by
        have hsc : s.card + 1 = t.support.card := Finset.card_erase_add_one hm
        omega
      have hm_not_s : m ∉ s := Finset.notMem_erase m t.support
      have hsum_split : t m * MvPolynomial.X m + ∑ j ∈ s, t j * MvPolynomial.X j = 0 := by
        have h0 : (∑ j ∈ t.support, t j * MvPolynomial.X j) = 0 := ht
        rwa [← Finset.add_sum_erase t.support (fun j ↦ t j * MvPolynomial.X j) hm] at h0
      have hmul_eq : t m * MvPolynomial.X m = - ∑ j ∈ s, t j * MvPolynomial.X j :=
        eq_neg_of_add_eq_zero_left hsum_split
      have hsupp_tm : ∀ α ∈ (t m).support, ∃ j ∈ s, 1 ≤ α j := by
        intro α hα
        rw [MvPolynomial.mem_support_iff] at hα
        have hc : (t m * MvPolynomial.X m).coeff (α + Finsupp.single m 1) ≠ 0 := by
          rwa [MvPolynomial.coeff_mul_X]
        rw [hmul_eq, AddMonoidAlgebra.coeff_neg, FunLike.coe_neg, Pi.neg_apply,
          MvPolynomial.coeff_sum, neg_ne_zero] at hc
        obtain ⟨j, hj_s, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
        rw [MvPolynomial.coeff_mul_X'] at hj_ne
        split_ifs at hj_ne with hj_supp
        · have hj_ne_m : j ≠ m := fun h ↦ hm_not_s (h ▸ hj_s)
          have hne0 : (α + Finsupp.single m 1 : X →₀ ℕ) j ≠ 0 :=
            Finsupp.mem_support_iff.1 hj_supp
          rw [add_apply, Finsupp.single_eq_of_ne hj_ne_m, add_zero] at hne0
          exact ⟨j, hj_s, Nat.pos_of_ne_zero hne0⟩
        · exact absurd rfl hj_ne
      obtain ⟨q, hq⟩ := poly_exists_coeff_mul_X s (t m) hsupp_tm
      let D := LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1
      let u₀ : FreeMetabelianLie R X := ∑ j ∈ s,
        (adPolyAct R X (q j) ⟨⁅of R j, of R m⁆, lie_of_mem_derivedSeries_one j m⟩ :
          FreeMetabelianLie R X)
      have hu₀_mem : u₀ ∈ D :=
        D.sum_mem fun j _ ↦ (adPolyAct R X (q j)
          ⟨⁅of R j, of R m⁆, lie_of_mem_derivedSeries_one j m⟩).property
      have hu₀_tPart : (shmelkinHom R X u₀).tPart =
          ∑ j ∈ s, (q j • Finsupp.single m (MvPolynomial.X j) -
            q j • Finsupp.single j (MvPolynomial.X m)) := by
        simp only [u₀, map_sum, LieAlgebra.ShmelkinWreath.finset_sum_tPart]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [shmelkinHom_adPolyAct_tPart]
        have hbr : (shmelkinHom R X ⁅of R j, of R m⁆).tPart =
            Finsupp.single m (MvPolynomial.X j : MvPolynomial X R) -
              Finsupp.single j (MvPolynomial.X m : MvPolynomial X R) := by
          simp [Finsupp.smul_single]
        rw [hbr, smul_sub]
      let t' : X →₀ MvPolynomial X R := t - (shmelkinHom R X u₀).tPart
      have ht'_supp : t'.support ⊆ s := by
        intro k hk
        by_contra hk_not_s
        rw [Finsupp.mem_support_iff, FunLike.coe_sub, Pi.sub_apply, hu₀_tPart,
          FunLike.coe_sum, Finset.sum_apply] at hk
        by_cases hkm : k = m
        · subst hkm
          have hsum_m : (∑ j ∈ s, ((q j • Finsupp.single k (MvPolynomial.X j) -
              q j • Finsupp.single j (MvPolynomial.X k) : X →₀ MvPolynomial X R) k)) = t k := by
            rw [hq]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjk : j ≠ k := fun h ↦ hk_not_s (h ▸ hj)
            simp [Finsupp.smul_single, Finsupp.single_eq_of_ne hjk.symm, smul_eq_mul]
          rw [hsum_m, sub_self] at hk
          exact hk rfl
        · have hk_not_t : k ∉ t.support := fun h ↦ hk_not_s (Finset.mem_erase.2 ⟨hkm, h⟩)
          have htk : t k = 0 := Finsupp.notMem_support_iff.1 hk_not_t
          have hsum_k : (∑ j ∈ s, ((q j • Finsupp.single m (MvPolynomial.X j) -
              q j • Finsupp.single j (MvPolynomial.X m) : X →₀ MvPolynomial X R) k)) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hjk : j ≠ k := fun h ↦ hk_not_s (h ▸ hj)
              simp [Finsupp.smul_single, Finsupp.single_eq_of_ne hkm,
                Finsupp.single_eq_of_ne hjk.symm]
          rw [htk, hsum_k, sub_zero] at hk
          exact hk rfl
      have ht'_card : t'.support.card ≤ n := le_trans (Finset.card_le_card ht'_supp) hs_card
      have ht'_sum : t'.sum (fun j p ↦ p * MvPolynomial.X j) = 0 := by
        let evalX : (X →₀ MvPolynomial X R) →ₗ[MvPolynomial X R] MvPolynomial X R :=
          Finsupp.linearCombination (MvPolynomial X R) MvPolynomial.X
        have hevalX : ∀ f : X →₀ MvPolynomial X R,
            evalX f = f.sum (fun j p ↦ p * MvPolynomial.X j) := fun f ↦ by
          simp [evalX, Finsupp.linearCombination_apply, smul_eq_mul]
        rw [← hevalX, map_sub, hevalX, hevalX, ht,
          sum_foxDeriv_mul_X_of_mem_derivedSeries_one hu₀_mem, sub_zero]
      obtain ⟨u₁, hu₁_mem, hu₁_tPart⟩ := ih t' ht'_card ht'_sum
      refine ⟨u₀ + u₁, D.add_mem hu₀_mem hu₁_mem, ?_⟩
      simp only [map_add, LieAlgebra.ShmelkinWreath.add_tPart, hu₁_tPart]
      exact add_sub_cancel _ _

/-- Exact range characterization of `shmelkinHom R X`: a wreath-product element
`(yPart, tPart)` lies in the image of `shmelkinHom R X` if and only if
`∑ j, tPart j * X j = finsuppToMvPolynomial R X yPart`. -/
theorem mem_range_shmelkinHom_iff {R X : Type*} [CommRing R]
    (w : LieAlgebra.ShmelkinWreath R X) :
    w ∈ Set.range (shmelkinHom R X) ↔
      w.tPart.sum (fun j p ↦ p * MvPolynomial.X j) =
        finsuppToMvPolynomial R X w.yPart := by
  constructor
  · rintro ⟨f, rfl⟩
    exact sum_foxDeriv_mul_X f
  · intro hw
    let f₀ : FreeMetabelianLie R X := w.yPart.sum fun x r ↦ r • of R x
    let yMap : FreeMetabelianLie R X →ₗ[R] (X →₀ R) :=
      { toFun := fun f ↦ (shmelkinHom R X f).yPart
        map_add' := fun a b ↦ by simp
        map_smul' := fun r a ↦ by simp }
    have hf₀_yPart : (shmelkinHom R X f₀).yPart = w.yPart := by
      change yMap (w.yPart.sum fun x r ↦ r • of R x) = w.yPart
      rw [Finsupp.sum, map_sum]
      have heq : (∑ x ∈ w.yPart.support, yMap (w.yPart x • of R x)) =
          w.yPart.sum (fun x r ↦ Finsupp.single x r) := by
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [yMap, Finsupp.smul_single]
      rw [heq, Finsupp.sum_single]
    let t : X →₀ MvPolynomial X R := w.tPart - (shmelkinHom R X f₀).tPart
    have ht_sum : t.sum (fun j p ↦ p * MvPolynomial.X j) = 0 := by
      let evalX : (X →₀ MvPolynomial X R) →ₗ[MvPolynomial X R] MvPolynomial X R :=
        Finsupp.linearCombination (MvPolynomial X R) MvPolynomial.X
      have hevalX : ∀ f : X →₀ MvPolynomial X R,
          evalX f = f.sum (fun j p ↦ p * MvPolynomial.X j) := fun f ↦ by
        simp [evalX, Finsupp.linearCombination_apply, smul_eq_mul]
      rw [← hevalX, map_sub, hevalX, hevalX, hw, sum_foxDeriv_mul_X f₀, hf₀_yPart, sub_self]
    obtain ⟨u, hu_mem, hu_tPart⟩ :=
      koszul_cycle_mem_range_shmelkinHom t.support.card t le_rfl ht_sum
    have hu_yPart : (shmelkinHom R X u).yPart = 0 :=
      (mem_derivedSeries_one_iff_yPart_eq_zero u).1 hu_mem
    refine ⟨f₀ + u, ?_⟩
    ext j
    · simp [hf₀_yPart, hu_yPart]
    · simp [hu_tPart, t]

/-- Lie-subalgebra range form of `mem_range_shmelkinHom_iff`. -/
theorem mem_shmelkinHom_range_iff {R X : Type*} [CommRing R]
    (w : LieAlgebra.ShmelkinWreath R X) :
    w ∈ (shmelkinHom R X).range ↔
      w.tPart.sum (fun j p ↦ p * MvPolynomial.X j) =
        finsuppToMvPolynomial R X w.yPart :=
  mem_range_shmelkinHom_iff w

/-- Exact range characterization of `shmelkinHom R X` over a finite generating type `X`. -/
theorem mem_range_shmelkinHom_iff_fintype {R X : Type*} [CommRing R] [Fintype X]
    (w : LieAlgebra.ShmelkinWreath R X) :
    w ∈ Set.range (shmelkinHom R X) ↔
      ∑ j : X, w.tPart j * MvPolynomial.X j = finsuppToMvPolynomial R X w.yPart := by
  rw [mem_range_shmelkinHom_iff, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]

end ShmelkinEmbedding

end FreeMetabelianLie

end LieAlgebra

end
