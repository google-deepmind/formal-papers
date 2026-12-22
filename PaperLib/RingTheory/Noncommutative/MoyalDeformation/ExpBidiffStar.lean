module

public import PaperLib.Algebra.QuantizationMomentumMap.FormalStar
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Tactic.FieldSimp

/-!
# Two-Parameter Exponential Bidifferential Star Products and Bayen–Flato Equivalence

Given a commutative `R`-algebra `P` over a `ℚ`-algebra `R` and commuting derivations
`Dx, Dy : Derivation R P P`, this module constructs the two-parameter exponential bidifferential
cochains

`c_{α,β}(m)(a, b) = ∑_{i+j=m} (α^i β^j / (i! j!)) • (Dx^[i] (Dy^[j] a) * Dy^[i] (Dx^[j] b))`

for arbitrary scalar weights `α β : R` (covering Moyal–Weyl at `(i/2, -i/2)`, normal/anti-normal
Wick orderings, and arbitrary `r`-ordered deformation quantizations at `(-i(r-1), -ir)`).

## Main declarations

* `LinearMap.expBidiffCoeffs`: the order-`m` exponential bidifferential cochain map associated with
  commuting derivations `Dx`, `Dy` and weights `α`, `β`.
* `LinearMap.isStarProductCoeffs_expBidiffCoeffs`,
  `LinearMap.isBidifferentialStarProduct_expBidiffCoeffs`: associativity, unitality, and uniform
  bidifferential order `(m, m)` bounds for `expBidiffCoeffs`.
* `FormalStarSeries.starPoissonBracket_expBidiffCoeffs`: identification of the semiclassical
  Poisson bracket as `(α - β) • (Dx a * Dy b - Dy a * Dx b)`.
* `FormalStarSeries.expBidiffCEquiv`: the Bayen–Flato `c`-equivalence `R`-algebra isomorphism
  between `FormalStarSeries (expBidiffCoeffs Dx Dy α β)` and
  `FormalStarSeries (expBidiffCoeffs Dx Dy (α + γ) (β + γ))` induced by `exp(γ Dx Dy)`.
* `FormalStarSeries.mapDeriv`, `FormalStarSeries.mapDeriv_mul`: lifting a derivation commuting with
  star cochains to an `R`-linear Leibniz endomorphism of `FormalStarSeries c`.
* `FormalStarSeries.expBidiffCoeffs_deriv_left`, `FormalStarSeries.expBidiffCoeffs_deriv_right`:
  Leibniz compatibility of `Dx` and `Dy` with `expBidiffCoeffs Dx Dy α β`.
* `FormalStarSeries.starPoissonBracket_expBidiffCoeffs_mvPolynomial`,
  `FormalStarSeries.expBidiffCEquiv_mvPolynomial_nonComm_ne_mul`: polynomial separation witnesses.

## References

* S. Hasibul Hassan Chowdhury, Talal Ahmed Chowdhury, *On a charged spinless point particle
  minimally coupled to a constant magnetic field in a noncommutative plane*, arXiv:2211.07192
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

open scoped Nat

section DividedPowerHelper

private theorem commute_mul_mul {M : Type*} [Monoid M] {a₁ a₂ b₁ b₂ : M}
    (h11 : Commute a₁ b₁) (h12 : Commute a₁ b₂) (h21 : Commute a₂ b₁) (h22 : Commute a₂ b₂) :
    Commute (a₁ * a₂) (b₁ * b₂) :=
  (h11.mul_right h12).mul_left (h21.mul_right h22)

private theorem commute_add_add {E : Type*} [NonUnitalNonAssocSemiring E] {a₁ a₂ b₁ b₂ : E}
    (h11 : Commute a₁ b₁) (h12 : Commute a₁ b₂) (h21 : Commute a₂ b₁) (h22 : Commute a₂ b₂) :
    Commute (a₁ + a₂) (b₁ + b₂) :=
  (h11.add_left h21).add_right (h12.add_left h22)

private theorem swap_four_mul {M : Type*} [Monoid M] {z₁ z₂ w₁ w₂ : M}
    (c11 : Commute z₁ w₁) (c21 : Commute z₂ w₁) (c22 : Commute z₂ w₂) :
    (z₁ * z₂) * (w₁ * w₂) = (w₁ * z₁) * (w₂ * z₂) := by
  calc
    (z₁ * z₂) * (w₁ * w₂) = z₁ * (z₂ * w₁) * w₂ := by simp only [mul_assoc]
    _ = z₁ * (w₁ * z₂) * w₂ := by rw [c21.eq]
    _ = (z₁ * w₁) * (z₂ * w₂) := by simp only [mul_assoc]
    _ = (w₁ * z₁) * (w₂ * z₂) := by rw [c11.eq, c22.eq]

private theorem pow_mul_pow_eq_of_comm {R B : Type*} [Semiring R] [AddCommMonoid B] [Module R B]
    {P₁ P₂ A₁ A₂ : Module.End R B} {x : B}
    (h1 : P₁ x = A₁ x) (h2 : P₂ x = A₂ x)
    (c11 : Commute P₁ A₁) (c12 : Commute P₁ A₂)
    (c22 : Commute P₂ A₂) (cA : Commute A₁ A₂) (k l : ℕ) :
    (P₁ ^ k * P₂ ^ l) x = (A₁ ^ k * A₂ ^ l) x := by
  have hpow : ∀ {P₀ A₀ : Module.End R B} {y : B},
      Commute P₀ A₀ → P₀ y = A₀ y → ∀ m : ℕ, (P₀ ^ m) y = (A₀ ^ m) y := by
    intro P₀ A₀ y hc hy m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ihm,
        ← mul_apply_eq_comp, (hc.pow_right m).eq, mul_apply_eq_comp, hy]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hpow c22 h2 l]
  refine hpow c11 ?_ k
  rw [← mul_apply_eq_comp, (c12.pow_right l).eq, mul_apply_eq_comp, h1,
    ← mul_apply_eq_comp, (cA.pow_right l).symm.eq, mul_apply_eq_comp]

private def divPow {R E : Type*} [CommRing R] [Algebra ℚ R] [Semiring E] [Algebra R E]
    (n : ℕ) (u : E) : E :=
  algebraMap ℚ R (n ! : ℚ)⁻¹ • u ^ n

private theorem divPow_add {R E : Type*} [CommRing R] [Algebra ℚ R] [Semiring E] [Algebra R E]
    {u v : E} (huv : Commute u v) (n : ℕ) :
    divPow (R := R) n (u + v) =
      ∑ ij ∈ antidiagonal n, divPow (R := R) ij.1 u * divPow (R := R) ij.2 v := by
  rw [divPow, huv.add_pow', smul_sum]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [mem_antidiagonal] at hij
  subst n
  rw [divPow, divPow, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul R, smul_smul]
  congr 1
  have hfac : ((ij.1 + ij.2).choose ij.1 * ij.1 ! * ij.2 ! : ℚ) = ((ij.1 + ij.2)! : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right ij.1 ij.2)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hpos : ((ij.1 + ij.2).choose ij.1 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right ij.1 ij.2)).ne'
  have hinv : ((ij.1 + ij.2)! : ℚ)⁻¹ * ((ij.1 + ij.2).choose ij.1 : ℚ) =
      (ij.1 ! : ℚ)⁻¹ * (ij.2 ! : ℚ)⁻¹ := by
    rw [← hfac]
    field_simp
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, hinv, map_mul]

private theorem divPow_mul_divPow_term {R E : Type*} [CommRing R] [Algebra ℚ R]
    [Semiring E] [Algebra R E] (a b : R) {u₁ u₂ : E} (i j : ℕ) :
    divPow (R := R) i (a • u₁) * divPow (R := R) j (b • u₂) =
      (algebraMap ℚ R (((i ! * j ! : ℕ) : ℚ)⁻¹) * a ^ i * b ^ j) • (u₁ ^ i * u₂ ^ j) := by
  rw [divPow, divPow, smul_mul_smul_comm, smul_pow, smul_pow, smul_mul_smul_comm, smul_smul]
  congr 1
  rw [← map_mul, Nat.cast_mul, mul_inv]
  ring

private theorem deriv_iterate_zero {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (D : Derivation R P P) (k : ℕ) : D^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, D.map_zero]

private theorem deriv_iterate_add {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (D : Derivation R P P) (k : ℕ) (a b : P) : D^[k] (a + b) = D^[k] a + D^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, D.map_add]

private theorem deriv_iterate_smul {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (D : Derivation R P P) (k : ℕ) (r : R) (a : P) : D^[k] (r • a) = r • D^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, D.map_smul, Function.iterate_succ_apply']

private theorem deriv_iterate_sum {R P ι : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (D : Derivation R P P) (k : ℕ) (s : Finset ι) (f : ι → P) :
    D^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, D^[k] (f i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [Function.iterate_succ_apply']

private theorem deriv_iterate_comm {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    {Dx Dy : Derivation R P P} (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (i j : ℕ) (x : P) :
    Dx^[i] (Dy^[j] x) = Dy^[j] (Dx^[i] x) := by
  have hD : Commute Dx.toLinearMap Dy.toLinearMap := LinearMap.ext fun a' ↦ hcomm a'
  rw [← Derivation.coeFn_coe Dx, ← Derivation.coeFn_coe Dy, ← pow_apply_eq_iterate,
    ← pow_apply_eq_iterate, ← mul_apply_eq_comp, ((hD.pow_left i).pow_right j).eq,
    mul_apply_eq_comp, pow_apply_eq_iterate, pow_apply_eq_iterate, Derivation.coeFn_coe,
    Derivation.coeFn_coe]

end DividedPowerHelper

namespace LinearMap

section OperatorHelpers

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

private def preArg1 (D : P →ₗ[R] P) : Module.End R (P →ₗ[R] P →ₗ[R] P) where
  toFun T := T.comp D
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def preArg2 (D : P →ₗ[R] P) : Module.End R (P →ₗ[R] P →ₗ[R] P) where
  toFun T := compl₂ T D
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def postRes (D : P →ₗ[R] P) : Module.End R (P →ₗ[R] P →ₗ[R] P) where
  toFun T :=
    { toFun := fun a ↦ D.comp (T a)
      map_add' := fun a₁ a₂ ↦ by ext b; simp
      map_smul' := fun r a ↦ by ext b; simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
private theorem preArg1_apply (D : P →ₗ[R] P) (T : P →ₗ[R] P →ₗ[R] P) (a b : P) :
    preArg1 D T a b = T (D a) b := rfl

@[simp]
private theorem preArg2_apply (D : P →ₗ[R] P) (T : P →ₗ[R] P →ₗ[R] P) (a b : P) :
    preArg2 D T a b = T a (D b) := rfl

@[simp]
private theorem postRes_apply (D : P →ₗ[R] P) (T : P →ₗ[R] P →ₗ[R] P) (a b : P) :
    postRes D T a b = D (T a b) := rfl

private theorem commute_preArg1 {D₁ D₂ : P →ₗ[R] P} (h : Commute D₁ D₂) :
    Commute (preArg1 D₁) (preArg1 D₂) := by
  ext T a b
  have hba : D₂ (D₁ a) = D₁ (D₂ a) := LinearMap.congr_fun h.symm a
  simp [mul_apply_eq_comp, hba]

private theorem commute_preArg2 {D₁ D₂ : P →ₗ[R] P} (h : Commute D₁ D₂) :
    Commute (preArg2 D₁) (preArg2 D₂) := by
  ext T a b
  have hba : D₂ (D₁ b) = D₁ (D₂ b) := LinearMap.congr_fun h.symm b
  simp [mul_apply_eq_comp, hba]

private theorem commute_preArg1_preArg2 (D₁ D₂ : P →ₗ[R] P) :
    Commute (preArg1 D₁) (preArg2 D₂) := by
  ext T a b; simp [mul_apply_eq_comp]

private theorem commute_postRes_preArg1 (D₁ D₂ : P →ₗ[R] P) :
    Commute (postRes D₁) (preArg1 D₂) := by
  ext T a b; simp [mul_apply_eq_comp]

private theorem commute_postRes_preArg2 (D₁ D₂ : P →ₗ[R] P) :
    Commute (postRes D₁) (preArg2 D₂) := by
  ext T a b; simp [mul_apply_eq_comp]

private theorem postRes_mul_eq (D : Derivation R P P) :
    postRes D.toLinearMap (LinearMap.mul R P) =
      (preArg1 D.toLinearMap + preArg2 D.toLinearMap) (LinearMap.mul R P) := by
  ext a b
  simp [D.leibniz, mul_comm (D a) b, add_comm]

private theorem preArg1_pow (D : P →ₗ[R] P) (k : ℕ) (T : P →ₗ[R] P →ₗ[R] P) (a b : P) :
    (preArg1 D ^ k) T a b = T ((D ^ k) a) b := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (preArg1 D) k, pow_succ D k, mul_apply_eq_comp, preArg1_apply, ih,
      mul_apply_eq_comp]

private theorem preArg2_pow (D : P →ₗ[R] P) (k : ℕ) (T : P →ₗ[R] P →ₗ[R] P) (a b : P) :
    (preArg2 D ^ k) T a b = T a ((D ^ k) b) := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (preArg2 D) k, pow_succ D k, mul_apply_eq_comp, preArg2_apply, ih,
      mul_apply_eq_comp]

private theorem postRes_pow (D : P →ₗ[R] P) (k : ℕ) (T : P →ₗ[R] P →ₗ[R] P) (a b : P) :
    (postRes D ^ k) T a b = (D ^ k) (T a b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, postRes_apply, ih, mul_apply_eq_comp]

private def pre3Slot0 (D : P →ₗ[R] P) : Module.End R (P →ₗ[R] P →ₗ[R] P →ₗ[R] P) where
  toFun T := T.comp D
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def pre3Slot1 (D : P →ₗ[R] P) : Module.End R (P →ₗ[R] P →ₗ[R] P →ₗ[R] P) where
  toFun T :=
    { toFun := fun a ↦ (T a).comp D
      map_add' := fun a₁ a₂ ↦ by ext b d; simp
      map_smul' := fun r a ↦ by ext b d; simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def pre3Slot2 (D : P →ₗ[R] P) : Module.End R (P →ₗ[R] P →ₗ[R] P →ₗ[R] P) where
  toFun T :=
    { toFun := fun a ↦ compl₂ (T a) D
      map_add' := fun a₁ a₂ ↦ by ext b d; simp
      map_smul' := fun r a ↦ by ext b d; simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable (R P) in
private def mul₃ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P where
  toFun a :=
    { toFun := fun b ↦
        { toFun := fun d ↦ a * b * d
          map_add' := fun d₁ d₂ ↦ by simp [mul_add]
          map_smul' := fun r d ↦ by simp }
      map_add' := fun b₁ b₂ ↦ by ext d; simp [mul_add, add_mul]
      map_smul' := fun r b ↦ by ext d; simp }
  map_add' a₁ a₂ := by ext b d; simp [add_mul]
  map_smul' r a := by ext b d; simp

@[simp] private theorem mul₃_apply (a b d : P) : mul₃ R P a b d = a * b * d := rfl

@[simp] private theorem pre3Slot0_apply (D : P →ₗ[R] P) (T : P →ₗ[R] P →ₗ[R] P →ₗ[R] P)
    (a b d : P) : pre3Slot0 D T a b d = T (D a) b d := rfl

@[simp] private theorem pre3Slot1_apply (D : P →ₗ[R] P) (T : P →ₗ[R] P →ₗ[R] P →ₗ[R] P)
    (a b d : P) : pre3Slot1 D T a b d = T a (D b) d := rfl

@[simp] private theorem pre3Slot2_apply (D : P →ₗ[R] P) (T : P →ₗ[R] P →ₗ[R] P →ₗ[R] P)
    (a b d : P) : pre3Slot2 D T a b d = T a b (D d) := rfl

private theorem pre3Slot0_pow (D : P →ₗ[R] P) (k : ℕ) (T : P →ₗ[R] P →ₗ[R] P →ₗ[R] P)
    (a b d : P) : (pre3Slot0 D ^ k) T a b d = T ((D ^ k) a) b d := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (pre3Slot0 D) k, pow_succ D k, mul_apply_eq_comp, pre3Slot0_apply, ih,
      mul_apply_eq_comp]

private theorem pre3Slot1_pow (D : P →ₗ[R] P) (k : ℕ) (T : P →ₗ[R] P →ₗ[R] P →ₗ[R] P)
    (a b d : P) : (pre3Slot1 D ^ k) T a b d = T a ((D ^ k) b) d := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (pre3Slot1 D) k, pow_succ D k, mul_apply_eq_comp, pre3Slot1_apply, ih,
      mul_apply_eq_comp]

private theorem pre3Slot2_pow (D : P →ₗ[R] P) (k : ℕ) (T : P →ₗ[R] P →ₗ[R] P →ₗ[R] P)
    (a b d : P) : (pre3Slot2 D ^ k) T a b d = T a b ((D ^ k) d) := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (pre3Slot2 D) k, pow_succ D k, mul_apply_eq_comp, pre3Slot2_apply, ih,
      mul_apply_eq_comp]

private def liftLeftMul : (P →ₗ[R] P →ₗ[R] P) →ₗ[R] (P →ₗ[R] P →ₗ[R] P →ₗ[R] P) where
  toFun S :=
    { toFun := fun a ↦
        { toFun := fun b ↦ Algebra.lsmul R R P (S a b)
          map_add' := fun b₁ b₂ ↦ by ext d; simp
          map_smul' := fun r b ↦ by ext d; simp }
      map_add' := fun a₁ a₂ ↦ by ext b d; simp
      map_smul' := fun r a ↦ by ext b d; simp }
  map_add' S₁ S₂ := by ext a b d; simp
  map_smul' r S := by ext a b d; simp

private def liftRightMul : (P →ₗ[R] P →ₗ[R] P) →ₗ[R] (P →ₗ[R] P →ₗ[R] P →ₗ[R] P) where
  toFun S :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            { toFun := fun d ↦ a * S b d
              map_add' := fun d₁ d₂ ↦ by simp [mul_add]
              map_smul' := fun r d ↦ by simp }
          map_add' := fun b₁ b₂ ↦ by ext d; simp [mul_add]
          map_smul' := fun r b ↦ by ext d; simp }
      map_add' := fun a₁ a₂ ↦ by ext b d; simp [add_mul]
      map_smul' := fun r a ↦ by ext b d; simp }
  map_add' S₁ S₂ := by ext a b d; simp [mul_add]
  map_smul' r S := by ext a b d; simp

@[simp] private theorem liftLeftMul_apply (S : P →ₗ[R] P →ₗ[R] P) (a b d : P) :
    liftLeftMul S a b d = S a b * d := rfl

@[simp] private theorem liftRightMul_apply (S : P →ₗ[R] P →ₗ[R] P) (a b d : P) :
    liftRightMul S a b d = a * S b d := rfl

private theorem commute_pre3_slots {Dx Dy : Derivation R P P}
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) :
    Commute (pre3Slot0 Dx.toLinearMap) (pre3Slot0 Dy.toLinearMap) ∧
    Commute (pre3Slot1 Dx.toLinearMap) (pre3Slot1 Dy.toLinearMap) ∧
    Commute (pre3Slot2 Dx.toLinearMap) (pre3Slot2 Dy.toLinearMap) ∧
    (∀ D₁ D₂ : P →ₗ[R] P, Commute (pre3Slot0 D₁) (pre3Slot1 D₂)) ∧
    (∀ D₁ D₂ : P →ₗ[R] P, Commute (pre3Slot0 D₁) (pre3Slot2 D₂)) ∧
    (∀ D₁ D₂ : P →ₗ[R] P, Commute (pre3Slot1 D₁) (pre3Slot2 D₂)) := by
  refine ⟨?_, ?_, ?_, fun D₁ D₂ ↦ ?_, fun D₁ D₂ ↦ ?_, fun D₁ D₂ ↦ ?_⟩
  · ext T a b d; simp [mul_apply_eq_comp, hcomm]
  · ext T a b d; simp [mul_apply_eq_comp, hcomm]
  · ext T a b d; simp [mul_apply_eq_comp, hcomm]
  · ext T a b d; simp [mul_apply_eq_comp]
  · ext T a b d; simp [mul_apply_eq_comp]
  · ext T a b d; simp [mul_apply_eq_comp]

end OperatorHelpers

section ExpBidiffCoeffs

variable {R P : Type*} [CommRing R] [Algebra ℚ R] [CommRing P] [Algebra R P]

/-- Exponential bidifferential star-product cochain of order `m` associated with derivations
`Dx Dy : Derivation R P P` and scalar weights `α β : R`:
`(a, b) ↦ ∑_{i+j=m} (α^i β^j / (i! j!)) • (Dx^[i] (Dy^[j] a) * Dy^[i] (Dx^[j] b))`. -/
def expBidiffCoeffs (Dx Dy : Derivation R P P) (α β : R) (m : ℕ) :
    P →ₗ[R] P →ₗ[R] P :=
  ∑ ij ∈ antidiagonal m,
    (algebraMap ℚ R (((ij.1 ! * ij.2 ! : ℕ) : ℚ)⁻¹) * α ^ ij.1 * β ^ ij.2) •
      ((compl₂ (LinearMap.mul R P) ((Dy.toLinearMap ^ ij.1) ∘ₗ (Dx.toLinearMap ^ ij.2))).comp
        ((Dx.toLinearMap ^ ij.1) ∘ₗ (Dy.toLinearMap ^ ij.2)))

theorem expBidiffCoeffs_def (Dx Dy : Derivation R P P) (α β : R) (m : ℕ) :
    expBidiffCoeffs Dx Dy α β m =
      ∑ ij ∈ antidiagonal m,
        (algebraMap ℚ R (((ij.1 ! * ij.2 ! : ℕ) : ℚ)⁻¹) * α ^ ij.1 * β ^ ij.2) •
          ((compl₂ (LinearMap.mul R P) ((Dy.toLinearMap ^ ij.1) ∘ₗ (Dx.toLinearMap ^ ij.2))).comp
            ((Dx.toLinearMap ^ ij.1) ∘ₗ (Dy.toLinearMap ^ ij.2))) :=
  (rfl)

@[grind =]
theorem expBidiffCoeffs_apply_apply (Dx Dy : Derivation R P P) (α β : R) (m : ℕ)
    (a b : P) :
    expBidiffCoeffs Dx Dy α β m a b =
      ∑ ij ∈ antidiagonal m,
        (algebraMap ℚ R (((ij.1 ! * ij.2 ! : ℕ) : ℚ)⁻¹) * α ^ ij.1 * β ^ ij.2) •
          ((Dx^[ij.1] (Dy^[ij.2] a)) * (Dy^[ij.1] (Dx^[ij.2] b))) := by
  simp only [expBidiffCoeffs, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.compl₂_apply, LinearMap.mul_apply', pow_apply_eq_iterate, Derivation.coeFn_coe]

@[simp, grind =]
theorem expBidiffCoeffs_zero (Dx Dy : Derivation R P P) (α β : R) :
    expBidiffCoeffs Dx Dy α β 0 = LinearMap.mul R P := by
  ext a b
  simp [expBidiffCoeffs_apply_apply]

@[simp, grind =]
theorem expBidiffCoeffs_one_apply_apply (Dx Dy : Derivation R P P) (α β : R) (a b : P) :
    expBidiffCoeffs Dx Dy α β 1 a b = α • (Dx a * Dy b) + β • (Dy a * Dx b) := by
  have h1 : antidiagonal 1 = {(1, 0), (0, 1)} := by decide
  rw [expBidiffCoeffs_apply_apply, h1, sum_pair (by decide)]
  simp

theorem expBidiffCoeffs_one_left_succ (Dx Dy : Derivation R P P) (α β : R)
    (m : ℕ) (b : P) : expBidiffCoeffs Dx Dy α β (m + 1) 1 b = 0 := by
  rw [expBidiffCoeffs_apply_apply]
  refine sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
  rw [mem_antidiagonal] at hij
  rcases i with _ | i <;> rcases j with _ | j
  · omega
  · simp [Function.iterate_succ_apply]
  · simp [Function.iterate_succ_apply]
  · simp [Function.iterate_succ_apply]

theorem expBidiffCoeffs_one_right_succ (Dx Dy : Derivation R P P) (α β : R)
    (m : ℕ) (a : P) : expBidiffCoeffs Dx Dy α β (m + 1) a 1 = 0 := by
  rw [expBidiffCoeffs_apply_apply]
  refine sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
  rw [mem_antidiagonal] at hij
  rcases i with _ | i <;> rcases j with _ | j
  · omega
  · simp [Function.iterate_succ_apply]
  · simp [Function.iterate_succ_apply]
  · simp [Function.iterate_succ_apply]

private def expGen₂ (Dx Dy : Derivation R P P) (α β : R) :
    Module.End R (P →ₗ[R] P →ₗ[R] P) :=
  α • (preArg1 Dx.toLinearMap * preArg2 Dy.toLinearMap) +
    β • (preArg1 Dy.toLinearMap * preArg2 Dx.toLinearMap)

private theorem expBidiffCoeffs_eq_divPow (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β : R) (m : ℕ) :
    expBidiffCoeffs Dx Dy α β m =
      divPow (R := R) m (expGen₂ Dx Dy α β) (LinearMap.mul R P) := by
  have hD : Commute Dx.toLinearMap Dy.toLinearMap := LinearMap.ext fun a ↦ hcomm a
  have hcommUV : Commute
      (α • (preArg1 Dx.toLinearMap * preArg2 Dy.toLinearMap))
      (β • (preArg1 Dy.toLinearMap * preArg2 Dx.toLinearMap)) :=
    Commute.smul_left (Commute.smul_right
      (commute_mul_mul (commute_preArg1 hD) (commute_preArg1_preArg2 _ _)
        (commute_preArg1_preArg2 _ _).symm (commute_preArg2 hD.symm)) β) α
  rw [expGen₂, divPow_add hcommUV m]
  ext a b
  simp only [LinearMap.sum_apply, expBidiffCoeffs_apply_apply]
  refine sum_congr rfl fun ij _ ↦ ?_
  have hcomm_pow : ∀ i j x, (Dx.toLinearMap ^ i) ((Dy.toLinearMap ^ j) x) =
      (Dy.toLinearMap ^ j) ((Dx.toLinearMap ^ i) x) := fun i j x ↦ by
    rw [← mul_apply_eq_comp, ((hD.pow_left i).pow_right j).eq, mul_apply_eq_comp]
  have hXY : (preArg1 Dx.toLinearMap * preArg2 Dy.toLinearMap) ^ ij.1 =
      preArg1 Dx.toLinearMap ^ ij.1 * preArg2 Dy.toLinearMap ^ ij.1 :=
    (commute_preArg1_preArg2 _ _).mul_pow ij.1
  have hYX : (preArg1 Dy.toLinearMap * preArg2 Dx.toLinearMap) ^ ij.2 =
      preArg1 Dy.toLinearMap ^ ij.2 * preArg2 Dx.toLinearMap ^ ij.2 :=
    (commute_preArg1_preArg2 _ _).mul_pow ij.2
  rw [divPow_mul_divPow_term α β ij.1 ij.2, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, mul_apply_eq_comp, hXY, hYX, mul_apply_eq_comp, mul_apply_eq_comp,
    preArg1_pow, preArg2_pow, preArg1_pow, preArg2_pow, LinearMap.mul_apply',
    ← hcomm_pow ij.1 ij.2 a, hcomm_pow ij.2 ij.1 b]
  simp only [pow_apply_eq_iterate]
  rfl

omit [Algebra ℚ R] in
private theorem commute_postRes_expGen₂ (D Dx Dy : Derivation R P P) (α β : R) :
    Commute (postRes D.toLinearMap) (expGen₂ Dx Dy α β) :=
  Commute.add_right
    (Commute.smul_right ((commute_postRes_preArg1 _ _).mul_right (commute_postRes_preArg2 _ _)) α)
    (Commute.smul_right ((commute_postRes_preArg1 _ _).mul_right (commute_postRes_preArg2 _ _)) β)

omit [Algebra ℚ R] in
private theorem commute_add_preArg_expGen₂ (D Dx Dy : Derivation R P P)
    (hDx : ∀ a : P, D (Dx a) = Dx (D a)) (hDy : ∀ a : P, D (Dy a) = Dy (D a)) (α β : R) :
    Commute (preArg1 D.toLinearMap + preArg2 D.toLinearMap) (expGen₂ Dx Dy α β) := by
  have cDx : Commute D.toLinearMap Dx.toLinearMap := LinearMap.ext fun a ↦ hDx a
  have cDy : Commute D.toLinearMap Dy.toLinearMap := LinearMap.ext fun a ↦ hDy a
  refine Commute.add_right (Commute.smul_right ?_ α) (Commute.smul_right ?_ β)
  · exact Commute.add_left ((commute_preArg1 cDx).mul_right (commute_preArg1_preArg2 _ _))
      ((commute_preArg1_preArg2 _ _).symm.mul_right (commute_preArg2 cDy))
  · exact Commute.add_left ((commute_preArg1 cDy).mul_right (commute_preArg1_preArg2 _ _))
      ((commute_preArg1_preArg2 _ _).symm.mul_right (commute_preArg2 cDx))

private theorem postRes_expBidiffCoeffs {Dx Dy D : Derivation R P P}
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a))
    (hDx : ∀ a : P, D (Dx a) = Dx (D a))
    (hDy : ∀ a : P, D (Dy a) = Dy (D a)) (α β : R) (m : ℕ) :
    postRes D.toLinearMap (expBidiffCoeffs Dx Dy α β m) =
      (preArg1 D.toLinearMap + preArg2 D.toLinearMap) (expBidiffCoeffs Dx Dy α β m) := by
  rw [expBidiffCoeffs_eq_divPow Dx Dy hcomm α β m]
  have hc1 : Commute (postRes D.toLinearMap) (divPow (R := R) m (expGen₂ Dx Dy α β)) :=
    ((commute_postRes_expGen₂ D Dx Dy α β).pow_right m).smul_right _
  have hc2 : Commute (preArg1 D.toLinearMap + preArg2 D.toLinearMap)
      (divPow (R := R) m (expGen₂ Dx Dy α β)) :=
    ((commute_add_preArg_expGen₂ D Dx Dy hDx hDy α β).pow_right m).smul_right _
  rw [← mul_apply_eq_comp, hc1.eq, mul_apply_eq_comp, postRes_mul_eq,
    ← mul_apply_eq_comp, hc2.symm.eq, mul_apply_eq_comp]

private theorem postRes_pow_mul_pow_expBidiffCoeffs (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β : R) (m k l : ℕ) :
    (postRes Dx.toLinearMap ^ k * postRes Dy.toLinearMap ^ l) (expBidiffCoeffs Dx Dy α β m) =
      ((preArg1 Dx.toLinearMap + preArg2 Dx.toLinearMap) ^ k *
        (preArg1 Dy.toLinearMap + preArg2 Dy.toLinearMap) ^ l)
        (expBidiffCoeffs Dx Dy α β m) := by
  have hD : Commute Dx.toLinearMap Dy.toLinearMap := LinearMap.ext fun a ↦ hcomm a
  have hc11 : Commute (postRes Dx.toLinearMap) (preArg1 Dx.toLinearMap + preArg2 Dx.toLinearMap) :=
    (commute_postRes_preArg1 _ _).add_right (commute_postRes_preArg2 _ _)
  have hc12 : Commute (postRes Dx.toLinearMap) (preArg1 Dy.toLinearMap + preArg2 Dy.toLinearMap) :=
    (commute_postRes_preArg1 _ _).add_right (commute_postRes_preArg2 _ _)
  have hc22 : Commute (postRes Dy.toLinearMap) (preArg1 Dy.toLinearMap + preArg2 Dy.toLinearMap) :=
    (commute_postRes_preArg1 _ _).add_right (commute_postRes_preArg2 _ _)
  have hcA : Commute (preArg1 Dx.toLinearMap + preArg2 Dx.toLinearMap)
      (preArg1 Dy.toLinearMap + preArg2 Dy.toLinearMap) :=
    commute_add_add (commute_preArg1 hD) (commute_preArg1_preArg2 _ _)
      (commute_preArg1_preArg2 _ _).symm (commute_preArg2 hD)
  exact pow_mul_pow_eq_of_comm
    (postRes_expBidiffCoeffs hcomm (fun _ ↦ rfl) hcomm α β m)
    (postRes_expBidiffCoeffs hcomm (fun a ↦ (hcomm a).symm) (fun _ ↦ rfl) α β m)
    hc11 hc12 hc22 hcA k l

/-- Every derivation `D` commuting with `Dx` and `Dy` satisfies the Leibniz rule with respect to
every cochain `expBidiffCoeffs Dx Dy α β m`. -/
theorem expBidiffCoeffs_deriv_of_comm {Dx Dy D : Derivation R P P}
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a))
    (hDx : ∀ a : P, D (Dx a) = Dx (D a))
    (hDy : ∀ a : P, D (Dy a) = Dy (D a)) (α β : R) (m : ℕ) (a b : P) :
    D (expBidiffCoeffs Dx Dy α β m a b) =
      expBidiffCoeffs Dx Dy α β m (D a) b + expBidiffCoeffs Dx Dy α β m a (D b) :=
  congrArg (· b)
    (congrFun (congrArg DFunLike.coe (postRes_expBidiffCoeffs hcomm hDx hDy α β m)) a)

private theorem liftLeftMul_expBidiffCoeffs (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β : R) (m : ℕ) :
    liftLeftMul (expBidiffCoeffs Dx Dy α β m) =
      divPow (R := R) m
        (α • (pre3Slot0 Dx.toLinearMap * pre3Slot1 Dy.toLinearMap) +
          β • (pre3Slot0 Dy.toLinearMap * pre3Slot1 Dx.toLinearMap))
        (mul₃ R P) := by
  have hD : Commute Dx.toLinearMap Dy.toLinearMap := LinearMap.ext fun a ↦ hcomm a
  have hcomm_pow : ∀ i j x, (Dx.toLinearMap ^ i) ((Dy.toLinearMap ^ j) x) =
      (Dy.toLinearMap ^ j) ((Dx.toLinearMap ^ i) x) := fun i j x ↦ by
    rw [← mul_apply_eq_comp, ((hD.pow_left i).pow_right j).eq, mul_apply_eq_comp]
  obtain ⟨c0, c1, _, c01, _, _⟩ := commute_pre3_slots (R := R) (P := P) hcomm
  have hcA : Commute (α • (pre3Slot0 Dx.toLinearMap * pre3Slot1 Dy.toLinearMap))
      (β • (pre3Slot0 Dy.toLinearMap * pre3Slot1 Dx.toLinearMap)) :=
    Commute.smul_left (Commute.smul_right
      (commute_mul_mul c0 (c01 _ _) (c01 _ _).symm c1.symm) β) α
  rw [divPow_add hcA m]
  ext a b d
  simp only [liftLeftMul_apply, expBidiffCoeffs_apply_apply, sum_mul, LinearMap.sum_apply]
  refine sum_congr rfl fun ij _ ↦ ?_
  have h1 : (pre3Slot0 Dx.toLinearMap * pre3Slot1 Dy.toLinearMap) ^ ij.1 =
      pre3Slot0 Dx.toLinearMap ^ ij.1 * pre3Slot1 Dy.toLinearMap ^ ij.1 :=
    (c01 _ _).mul_pow ij.1
  have h2 : (pre3Slot0 Dy.toLinearMap * pre3Slot1 Dx.toLinearMap) ^ ij.2 =
      pre3Slot0 Dy.toLinearMap ^ ij.2 * pre3Slot1 Dx.toLinearMap ^ ij.2 :=
    (c01 _ _).mul_pow ij.2
  rw [divPow_mul_divPow_term α β ij.1 ij.2, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, mul_apply_eq_comp, h1, h2, mul_apply_eq_comp,
    mul_apply_eq_comp, pre3Slot0_pow, pre3Slot1_pow, pre3Slot0_pow, pre3Slot1_pow, mul₃_apply,
    Algebra.smul_mul_assoc, ← hcomm_pow ij.1 ij.2 a, hcomm_pow ij.2 ij.1 b]
  simp only [pow_apply_eq_iterate]
  rfl

private theorem liftRightMul_expBidiffCoeffs (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β : R) (m : ℕ) :
    liftRightMul (expBidiffCoeffs Dx Dy α β m) =
      divPow (R := R) m
        (α • (pre3Slot1 Dx.toLinearMap * pre3Slot2 Dy.toLinearMap) +
          β • (pre3Slot1 Dy.toLinearMap * pre3Slot2 Dx.toLinearMap))
        (mul₃ R P) := by
  have hD : Commute Dx.toLinearMap Dy.toLinearMap := LinearMap.ext fun a ↦ hcomm a
  have hcomm_pow : ∀ i j x, (Dx.toLinearMap ^ i) ((Dy.toLinearMap ^ j) x) =
      (Dy.toLinearMap ^ j) ((Dx.toLinearMap ^ i) x) := fun i j x ↦ by
    rw [← mul_apply_eq_comp, ((hD.pow_left i).pow_right j).eq, mul_apply_eq_comp]
  obtain ⟨_, c1, c2, _, _, c12⟩ := commute_pre3_slots (R := R) (P := P) hcomm
  have hcA : Commute (α • (pre3Slot1 Dx.toLinearMap * pre3Slot2 Dy.toLinearMap))
      (β • (pre3Slot1 Dy.toLinearMap * pre3Slot2 Dx.toLinearMap)) :=
    Commute.smul_left (Commute.smul_right
      (commute_mul_mul c1 (c12 _ _) (c12 _ _).symm c2.symm) β) α
  rw [divPow_add hcA m]
  ext a b d
  simp only [liftRightMul_apply, expBidiffCoeffs_apply_apply, mul_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun ij _ ↦ ?_
  have h1 : (pre3Slot1 Dx.toLinearMap * pre3Slot2 Dy.toLinearMap) ^ ij.1 =
      pre3Slot1 Dx.toLinearMap ^ ij.1 * pre3Slot2 Dy.toLinearMap ^ ij.1 :=
    (c12 _ _).mul_pow ij.1
  have h2 : (pre3Slot1 Dy.toLinearMap * pre3Slot2 Dx.toLinearMap) ^ ij.2 =
      pre3Slot1 Dy.toLinearMap ^ ij.2 * pre3Slot2 Dx.toLinearMap ^ ij.2 :=
    (c12 _ _).mul_pow ij.2
  rw [divPow_mul_divPow_term α β ij.1 ij.2, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, mul_apply_eq_comp, h1, h2, mul_apply_eq_comp,
    mul_apply_eq_comp, pre3Slot1_pow, pre3Slot2_pow, pre3Slot1_pow, pre3Slot2_pow, mul₃_apply,
    Algebra.mul_smul_comm, mul_assoc a, ← hcomm_pow ij.1 ij.2 b, hcomm_pow ij.2 ij.1 d]
  simp only [pow_apply_eq_iterate]
  rfl

private theorem leftCompose_eq_divPow (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β : R) (i₁ i₂ : ℕ) :
    (fun a b d ↦ expBidiffCoeffs Dx Dy α β i₁ (expBidiffCoeffs Dx Dy α β i₂ a b) d) =
      fun a b d ↦
        (divPow (R := R) i₁
          (α • ((pre3Slot0 Dx.toLinearMap + pre3Slot1 Dx.toLinearMap) * pre3Slot2 Dy.toLinearMap) +
            β • ((pre3Slot0 Dy.toLinearMap + pre3Slot1 Dy.toLinearMap) * pre3Slot2 Dx.toLinearMap))
          * divPow (R := R) i₂
            (α • (pre3Slot0 Dx.toLinearMap * pre3Slot1 Dy.toLinearMap) +
              β • (pre3Slot0 Dy.toLinearMap * pre3Slot1 Dx.toLinearMap)))
          (mul₃ R P) a b d := by
  obtain ⟨c0, c1, c2, c01, c02, c12⟩ := commute_pre3_slots (R := R) (P := P) hcomm
  have hcX2 : Commute (pre3Slot2 Dx.toLinearMap)
      (pre3Slot0 Dx.toLinearMap + pre3Slot1 Dx.toLinearMap) :=
    (c02 _ _).symm.add_right (c12 _ _).symm
  have hcY2X : Commute (pre3Slot2 Dy.toLinearMap)
      (pre3Slot0 Dx.toLinearMap + pre3Slot1 Dx.toLinearMap) :=
    (c02 _ _).symm.add_right (c12 _ _).symm
  have hcX2Y : Commute (pre3Slot2 Dx.toLinearMap)
      (pre3Slot0 Dy.toLinearMap + pre3Slot1 Dy.toLinearMap) :=
    (c02 _ _).symm.add_right (c12 _ _).symm
  have hcY2Y : Commute (pre3Slot2 Dy.toLinearMap)
      (pre3Slot0 Dy.toLinearMap + pre3Slot1 Dy.toLinearMap) :=
    (c02 _ _).symm.add_right (c12 _ _).symm
  have hcXY : Commute (pre3Slot0 Dx.toLinearMap + pre3Slot1 Dx.toLinearMap)
      (pre3Slot0 Dy.toLinearMap + pre3Slot1 Dy.toLinearMap) :=
    commute_add_add c0 (c01 _ _) (c01 _ _).symm c1
  have hcB : Commute
      (α • ((pre3Slot0 Dx.toLinearMap + pre3Slot1 Dx.toLinearMap) * pre3Slot2 Dy.toLinearMap))
      (β • ((pre3Slot0 Dy.toLinearMap + pre3Slot1 Dy.toLinearMap) * pre3Slot2 Dx.toLinearMap)) :=
    Commute.smul_left (Commute.smul_right
      (commute_mul_mul hcXY hcX2.symm hcY2Y c2.symm) β) α
  rw [mul_apply_eq_comp, ← liftLeftMul_expBidiffCoeffs Dx Dy hcomm α β i₂, divPow_add hcB i₁]
  funext a b d
  rw [expBidiffCoeffs_apply_apply]
  simp only [LinearMap.sum_apply]
  refine sum_congr rfl fun ij _ ↦ ?_
  have hS :
      Dx^[ij.1] (Dy^[ij.2] (expBidiffCoeffs Dx Dy α β i₂ a b)) * Dy^[ij.1] (Dx^[ij.2] d) =
        (((pre3Slot0 Dx.toLinearMap + pre3Slot1 Dx.toLinearMap) ^ ij.1 *
          pre3Slot2 Dy.toLinearMap ^ ij.1) *
          ((pre3Slot0 Dy.toLinearMap + pre3Slot1 Dy.toLinearMap) ^ ij.2 *
            pre3Slot2 Dx.toLinearMap ^ ij.2))
          (liftLeftMul (expBidiffCoeffs Dx Dy α β i₂)) a b d := by
    have hp : (postRes Dx.toLinearMap ^ ij.1 * postRes Dy.toLinearMap ^ ij.2)
        (expBidiffCoeffs Dx Dy α β i₂) a b =
        Dx^[ij.1] (Dy^[ij.2] (expBidiffCoeffs Dx Dy α β i₂ a b)) := by
      rw [mul_apply_eq_comp, postRes_pow, postRes_pow, pow_apply_eq_iterate, pow_apply_eq_iterate]
      rfl
    rw [← hp, postRes_pow_mul_pow_expBidiffCoeffs Dx Dy hcomm α β i₂ ij.1 ij.2]
    have hpowL : ∀ (D : P →ₗ[R] P) k S, liftLeftMul (((preArg1 D + preArg2 D) ^ k) S) =
        ((pre3Slot0 D + pre3Slot1 D) ^ k) (liftLeftMul S) := by
      intro D k
      induction k with
      | zero => intro S; simp
      | succ k ih =>
        intro S
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
        exact LinearMap.ext fun a' ↦ LinearMap.ext fun b' ↦ LinearMap.ext fun d' ↦ by
          simp only [LinearMap.add_apply, liftLeftMul_apply, preArg1_apply, preArg2_apply,
            pre3Slot0_apply, pre3Slot1_apply, add_mul]
    change liftLeftMul (((preArg1 Dx.toLinearMap + preArg2 Dx.toLinearMap) ^ ij.1 *
        (preArg1 Dy.toLinearMap + preArg2 Dy.toLinearMap) ^ ij.2)
        (expBidiffCoeffs Dx Dy α β i₂)) a b (Dy^[ij.1] (Dx^[ij.2] d)) = _
    rw [mul_apply_eq_comp, hpowL Dx.toLinearMap ij.1, hpowL Dy.toLinearMap ij.2]
    have hX2Y2 : ∀ T : P →ₗ[R] P →ₗ[R] P →ₗ[R] P,
        T a b (Dy^[ij.1] (Dx^[ij.2] d)) =
          (pre3Slot2 Dy.toLinearMap ^ ij.1 * pre3Slot2 Dx.toLinearMap ^ ij.2) T a b d :=
      fun T ↦ by
        rw [mul_apply_eq_comp, pre3Slot2_pow, pre3Slot2_pow, pow_apply_eq_iterate,
          pow_apply_eq_iterate, Derivation.coeFn_coe, Derivation.coeFn_coe,
          deriv_iterate_comm hcomm]
    rw [hX2Y2, ← mul_apply_eq_comp, ← mul_apply_eq_comp, mul_assoc]
    rw [swap_four_mul ((hcY2X.pow_left ij.1).pow_right ij.1)
      ((hcX2.pow_left ij.2).pow_right ij.1) ((hcX2Y.pow_left ij.2).pow_right ij.2)]
  rw [divPow_mul_divPow_term α β ij.1 ij.2]
  simp only [LinearMap.smul_apply]
  rw [hcY2X.symm.mul_pow ij.1, hcX2Y.symm.mul_pow ij.2, ← hS]

private theorem rightCompose_eq_divPow (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β : R) (i₁ i₂ : ℕ) :
    (fun a b d ↦ expBidiffCoeffs Dx Dy α β i₁ a (expBidiffCoeffs Dx Dy α β i₂ b d)) =
      fun a b d ↦
        (divPow (R := R) i₁
          (α • (pre3Slot0 Dx.toLinearMap * (pre3Slot1 Dy.toLinearMap + pre3Slot2 Dy.toLinearMap)) +
            β • (pre3Slot0 Dy.toLinearMap * (pre3Slot1 Dx.toLinearMap + pre3Slot2 Dx.toLinearMap)))
          * divPow (R := R) i₂
            (α • (pre3Slot1 Dx.toLinearMap * pre3Slot2 Dy.toLinearMap) +
              β • (pre3Slot1 Dy.toLinearMap * pre3Slot2 Dx.toLinearMap)))
          (mul₃ R P) a b d := by
  obtain ⟨c0, c1, c2, c01, c02, c12⟩ := commute_pre3_slots (R := R) (P := P) hcomm
  have hc0Y : Commute (pre3Slot0 Dy.toLinearMap)
      (pre3Slot1 Dy.toLinearMap + pre3Slot2 Dy.toLinearMap) :=
    (c01 _ _).add_right (c02 _ _)
  have hcX0X : Commute (pre3Slot0 Dx.toLinearMap)
      (pre3Slot1 Dx.toLinearMap + pre3Slot2 Dx.toLinearMap) :=
    (c01 _ _).add_right (c02 _ _)
  have hcX0Y : Commute (pre3Slot0 Dx.toLinearMap)
      (pre3Slot1 Dy.toLinearMap + pre3Slot2 Dy.toLinearMap) :=
    (c01 _ _).add_right (c02 _ _)
  have hcY0X : Commute (pre3Slot0 Dy.toLinearMap)
      (pre3Slot1 Dx.toLinearMap + pre3Slot2 Dx.toLinearMap) :=
    (c01 _ _).add_right (c02 _ _)
  have hcYZ : Commute (pre3Slot1 Dy.toLinearMap + pre3Slot2 Dy.toLinearMap)
      (pre3Slot1 Dx.toLinearMap + pre3Slot2 Dx.toLinearMap) :=
    commute_add_add c1.symm (c12 _ _) (c12 _ _).symm c2.symm
  have hcB : Commute
      (α • (pre3Slot0 Dx.toLinearMap * (pre3Slot1 Dy.toLinearMap + pre3Slot2 Dy.toLinearMap)))
      (β • (pre3Slot0 Dy.toLinearMap * (pre3Slot1 Dx.toLinearMap + pre3Slot2 Dx.toLinearMap))) :=
    Commute.smul_left (Commute.smul_right
      (commute_mul_mul c0 hcX0X hc0Y.symm hcYZ) β) α
  rw [mul_apply_eq_comp, ← liftRightMul_expBidiffCoeffs Dx Dy hcomm α β i₂, divPow_add hcB i₁]
  funext a b d
  rw [expBidiffCoeffs_apply_apply]
  simp only [LinearMap.sum_apply]
  refine sum_congr rfl fun ij _ ↦ ?_
  have hS :
      Dx^[ij.1] (Dy^[ij.2] a) * Dy^[ij.1] (Dx^[ij.2] (expBidiffCoeffs Dx Dy α β i₂ b d)) =
        ((pre3Slot0 Dx.toLinearMap ^ ij.1 *
          (pre3Slot1 Dy.toLinearMap + pre3Slot2 Dy.toLinearMap) ^ ij.1) *
          (pre3Slot0 Dy.toLinearMap ^ ij.2 *
            (pre3Slot1 Dx.toLinearMap + pre3Slot2 Dx.toLinearMap) ^ ij.2))
          (liftRightMul (expBidiffCoeffs Dx Dy α β i₂)) a b d := by
    have hp : (postRes Dy.toLinearMap ^ ij.1 * postRes Dx.toLinearMap ^ ij.2)
        (expBidiffCoeffs Dx Dy α β i₂) b d =
        Dy^[ij.1] (Dx^[ij.2] (expBidiffCoeffs Dx Dy α β i₂ b d)) := by
      rw [mul_apply_eq_comp, postRes_pow, postRes_pow, pow_apply_eq_iterate, pow_apply_eq_iterate]
      rfl
    have hyx : (postRes Dy.toLinearMap ^ ij.1 * postRes Dx.toLinearMap ^ ij.2)
        (expBidiffCoeffs Dx Dy α β i₂) =
        ((preArg1 Dy.toLinearMap + preArg2 Dy.toLinearMap) ^ ij.1 *
          (preArg1 Dx.toLinearMap + preArg2 Dx.toLinearMap) ^ ij.2)
          (expBidiffCoeffs Dx Dy α β i₂) := by
      have hD' : Commute Dy.toLinearMap Dx.toLinearMap := (LinearMap.ext fun a ↦ hcomm a).symm
      exact pow_mul_pow_eq_of_comm
        (postRes_expBidiffCoeffs hcomm (fun a ↦ (hcomm a).symm) (fun _ ↦ rfl) α β i₂)
        (postRes_expBidiffCoeffs hcomm (fun _ ↦ rfl) hcomm α β i₂)
        ((commute_postRes_preArg1 _ _).add_right (commute_postRes_preArg2 _ _))
        ((commute_postRes_preArg1 _ _).add_right (commute_postRes_preArg2 _ _))
        ((commute_postRes_preArg1 _ _).add_right (commute_postRes_preArg2 _ _))
        (commute_add_add (commute_preArg1 hD') (commute_preArg1_preArg2 _ _)
          (commute_preArg1_preArg2 _ _).symm (commute_preArg2 hD'))
        ij.1 ij.2
    rw [← hp, hyx]
    have hpowR : ∀ (D : P →ₗ[R] P) k S, liftRightMul (((preArg1 D + preArg2 D) ^ k) S) =
        ((pre3Slot1 D + pre3Slot2 D) ^ k) (liftRightMul S) := by
      intro D k
      induction k with
      | zero => intro S; simp
      | succ k ih =>
        intro S
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
        exact LinearMap.ext fun a' ↦ LinearMap.ext fun b' ↦ LinearMap.ext fun d' ↦ by
          simp only [LinearMap.add_apply, liftRightMul_apply, preArg1_apply, preArg2_apply,
            pre3Slot1_apply, pre3Slot2_apply, mul_add]
    change liftRightMul (((preArg1 Dy.toLinearMap + preArg2 Dy.toLinearMap) ^ ij.1 *
        (preArg1 Dx.toLinearMap + preArg2 Dx.toLinearMap) ^ ij.2)
        (expBidiffCoeffs Dx Dy α β i₂)) (Dx^[ij.1] (Dy^[ij.2] a)) b d = _
    rw [mul_apply_eq_comp, hpowR Dy.toLinearMap ij.1, hpowR Dx.toLinearMap ij.2]
    have hX0Y0 : ∀ T : P →ₗ[R] P →ₗ[R] P →ₗ[R] P,
        T (Dx^[ij.1] (Dy^[ij.2] a)) b d =
          (pre3Slot0 Dx.toLinearMap ^ ij.1 * pre3Slot0 Dy.toLinearMap ^ ij.2) T a b d :=
      fun T ↦ by
        rw [mul_apply_eq_comp, pre3Slot0_pow, pre3Slot0_pow, pow_apply_eq_iterate,
          pow_apply_eq_iterate, Derivation.coeFn_coe, Derivation.coeFn_coe,
          deriv_iterate_comm hcomm]
    rw [hX0Y0, ← mul_apply_eq_comp, ← mul_apply_eq_comp, mul_assoc]
    rw [swap_four_mul ((hcX0Y.pow_left ij.1).pow_right ij.1)
      ((hc0Y.pow_left ij.2).pow_right ij.1) ((hcY0X.pow_left ij.2).pow_right ij.2)]
    rw [((hcX0Y.symm.pow_left ij.1).pow_right ij.1).eq,
      ((hcY0X.symm.pow_left ij.2).pow_right ij.2).eq]
  rw [divPow_mul_divPow_term α β ij.1 ij.2]
  simp only [LinearMap.smul_apply]
  rw [hcX0Y.mul_pow ij.1, hcY0X.mul_pow ij.2, ← hS]

omit [Algebra ℚ R] in
private theorem commute_exp_left_right (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β : R) :
    Commute
      (α • ((pre3Slot0 Dx.toLinearMap + pre3Slot1 Dx.toLinearMap) * pre3Slot2 Dy.toLinearMap) +
        β • ((pre3Slot0 Dy.toLinearMap + pre3Slot1 Dy.toLinearMap) * pre3Slot2 Dx.toLinearMap))
      (α • (pre3Slot0 Dx.toLinearMap * pre3Slot1 Dy.toLinearMap) +
        β • (pre3Slot0 Dy.toLinearMap * pre3Slot1 Dx.toLinearMap)) ∧
    Commute
      (α • (pre3Slot0 Dx.toLinearMap * (pre3Slot1 Dy.toLinearMap + pre3Slot2 Dy.toLinearMap)) +
        β • (pre3Slot0 Dy.toLinearMap * (pre3Slot1 Dx.toLinearMap + pre3Slot2 Dx.toLinearMap)))
      (α • (pre3Slot1 Dx.toLinearMap * pre3Slot2 Dy.toLinearMap) +
        β • (pre3Slot1 Dy.toLinearMap * pre3Slot2 Dx.toLinearMap)) := by
  obtain ⟨c0, c1, c2, c01, c02, c12⟩ := commute_pre3_slots (R := R) (P := P) hcomm
  refine ⟨commute_add_add ?_ ?_ ?_ ?_, commute_add_add ?_ ?_ ?_ ?_⟩
  · exact Commute.smul_left (Commute.smul_right (commute_mul_mul
      ((Commute.refl _).add_left (c01 _ _).symm) ((c01 _ _).add_left c1)
      (c02 _ _).symm (c12 _ _).symm) α) α
  · exact Commute.smul_left (Commute.smul_right (commute_mul_mul
      (c0.add_left (c01 _ _).symm) ((c01 _ _).add_left (Commute.refl _))
      (c02 _ _).symm (c12 _ _).symm) β) α
  · exact Commute.smul_left (Commute.smul_right (commute_mul_mul
      (c0.symm.add_left (c01 _ _).symm) ((c01 _ _).add_left (Commute.refl _))
      (c02 _ _).symm (c12 _ _).symm) α) β
  · exact Commute.smul_left (Commute.smul_right (commute_mul_mul
      ((Commute.refl _).add_left (c01 _ _).symm) ((c01 _ _).add_left c1.symm)
      (c02 _ _).symm (c12 _ _).symm) β) β
  · exact Commute.smul_left (Commute.smul_right (commute_mul_mul
      (c01 _ _) (c02 _ _) (c1.symm.add_left (c12 _ _).symm)
      ((c12 _ _).add_left (Commute.refl _))) α) α
  · exact Commute.smul_left (Commute.smul_right (commute_mul_mul
      (c01 _ _) (c02 _ _) ((Commute.refl _).add_left (c12 _ _).symm)
      ((c12 _ _).add_left c2.symm)) β) α
  · exact Commute.smul_left (Commute.smul_right (commute_mul_mul
      (c01 _ _) (c02 _ _) ((Commute.refl _).add_left (c12 _ _).symm)
      ((c12 _ _).add_left c2)) α) β
  · exact Commute.smul_left (Commute.smul_right (commute_mul_mul
      (c01 _ _) (c02 _ _) (c1.add_left (c12 _ _).symm)
      ((c12 _ _).add_left (Commute.refl _))) β) β

/-- Exponential bidifferential cochains `expBidiffCoeffs Dx Dy α β` define a normalized
associative formal star product whenever `Dx` and `Dy` commute. -/
theorem isStarProductCoeffs_expBidiffCoeffs (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β : R) :
    IsStarProductCoeffs (expBidiffCoeffs Dx Dy α β) := by
  refine isStarProductCoeffs_iff.mpr ⟨expBidiffCoeffs_zero Dx Dy α β,
    expBidiffCoeffs_one_left_succ Dx Dy α β, expBidiffCoeffs_one_right_succ Dx Dy α β,
    fun n a b d ↦ ?_⟩
  let L₁ : Module.End R (P →ₗ[R] P →ₗ[R] P →ₗ[R] P) :=
    α • ((pre3Slot0 Dx.toLinearMap + pre3Slot1 Dx.toLinearMap) * pre3Slot2 Dy.toLinearMap) +
      β • ((pre3Slot0 Dy.toLinearMap + pre3Slot1 Dy.toLinearMap) * pre3Slot2 Dx.toLinearMap)
  let L₂ : Module.End R (P →ₗ[R] P →ₗ[R] P →ₗ[R] P) :=
    α • (pre3Slot0 Dx.toLinearMap * pre3Slot1 Dy.toLinearMap) +
      β • (pre3Slot0 Dy.toLinearMap * pre3Slot1 Dx.toLinearMap)
  let R₁ : Module.End R (P →ₗ[R] P →ₗ[R] P →ₗ[R] P) :=
    α • (pre3Slot0 Dx.toLinearMap * (pre3Slot1 Dy.toLinearMap + pre3Slot2 Dy.toLinearMap)) +
      β • (pre3Slot0 Dy.toLinearMap * (pre3Slot1 Dx.toLinearMap + pre3Slot2 Dx.toLinearMap))
  let R₂ : Module.End R (P →ₗ[R] P →ₗ[R] P →ₗ[R] P) :=
    α • (pre3Slot1 Dx.toLinearMap * pre3Slot2 Dy.toLinearMap) +
      β • (pre3Slot1 Dy.toLinearMap * pre3Slot2 Dx.toLinearMap)
  have hL12 : L₁ + L₂ = R₁ + R₂ := by
    simp only [L₁, L₂, R₁, R₂, add_mul, mul_add, smul_add]
    abel
  obtain ⟨hcL, hcR⟩ := commute_exp_left_right Dx Dy hcomm α β
  have hLHS : ∑ i ∈ antidiagonal n,
      expBidiffCoeffs Dx Dy α β i.1 (expBidiffCoeffs Dx Dy α β i.2 a b) d =
      divPow (R := R) n (L₁ + L₂) (mul₃ R P) a b d := by
    rw [divPow_add hcL n, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply,
      LinearMap.sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    exact congrFun (congrFun (congrFun (leftCompose_eq_divPow Dx Dy hcomm α β i.1 i.2) a) b) d
  have hRHS : ∑ i ∈ antidiagonal n,
      expBidiffCoeffs Dx Dy α β i.1 a (expBidiffCoeffs Dx Dy α β i.2 b d) =
      divPow (R := R) n (R₁ + R₂) (mul₃ R P) a b d := by
    rw [divPow_add hcR n, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply,
      LinearMap.sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    exact congrFun (congrFun (congrFun (rightCompose_eq_divPow Dx Dy hcomm α β i.1 i.2) a) b) d
  rw [hLHS, hRHS, hL12]

omit [Algebra ℚ R] in
private theorem deriv_pow_mem_differentialOperators (D : Derivation R P P) (k : ℕ) :
    D.toLinearMap ^ k ∈ TauCeti.differentialOperators R P P P k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact (LinearMap.id : P →ₗ[P] P).restrictScalars_mem_differentialOperators_zero
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, Nat.add_comm k 1]
    exact TauCeti.comp_mem_differentialOperators D.mem_differentialOperators_one ih

/-- Each exponential bidifferential cochain `expBidiffCoeffs Dx Dy α β m` has differential order
at most `m` in each argument, so `expBidiffCoeffs Dx Dy α β` is a bidifferential star product. -/
theorem isBidifferentialStarProduct_expBidiffCoeffs (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β : R) :
    IsBidifferentialStarProduct (expBidiffCoeffs Dx Dy α β) := by
  refine isBidifferentialStarProduct_iff.mpr
    ⟨isStarProductCoeffs_expBidiffCoeffs Dx Dy hcomm α β, fun m ↦ ⟨m, m, fun a b ↦ ?_⟩⟩
  have h1 : expBidiffCoeffs Dx Dy α β m a =
      ∑ ij ∈ antidiagonal m,
        (algebraMap ℚ R (((ij.1 ! * ij.2 ! : ℕ) : ℚ)⁻¹) * α ^ ij.1 * β ^ ij.2) •
          ((Dx^[ij.1] (Dy^[ij.2] a)) •
            ((Dy.toLinearMap ^ ij.1) ∘ₗ (Dx.toLinearMap ^ ij.2))) := by
    ext x
    simp [expBidiffCoeffs_apply_apply, pow_apply_eq_iterate]
  have h2 : (expBidiffCoeffs Dx Dy α β m).flip b =
      ∑ ij ∈ antidiagonal m,
        (algebraMap ℚ R (((ij.1 ! * ij.2 ! : ℕ) : ℚ)⁻¹) * α ^ ij.1 * β ^ ij.2) •
          ((Dy^[ij.1] (Dx^[ij.2] b)) •
            ((Dx.toLinearMap ^ ij.1) ∘ₗ (Dy.toLinearMap ^ ij.2))) := by
    ext x
    simp [expBidiffCoeffs_apply_apply, pow_apply_eq_iterate, mul_comm]
  refine ⟨h1 ▸ Submodule.sum_mem _ fun ij hij ↦ Submodule.smul_mem _ _ ?_,
      h2 ▸ Submodule.sum_mem _ fun ij hij ↦ Submodule.smul_mem _ _ ?_⟩
  · refine TauCeti.smul_mem_differentialOperators _ ?_
    rw [← mem_antidiagonal.mp hij]
    exact TauCeti.comp_mem_differentialOperators
      (deriv_pow_mem_differentialOperators Dy ij.1)
      (deriv_pow_mem_differentialOperators Dx ij.2)
  · refine TauCeti.smul_mem_differentialOperators _ ?_
    rw [← mem_antidiagonal.mp hij]
    exact TauCeti.comp_mem_differentialOperators
      (deriv_pow_mem_differentialOperators Dx ij.1)
      (deriv_pow_mem_differentialOperators Dy ij.2)

end ExpBidiffCoeffs

end LinearMap

namespace FormalStarSeries

section ExpBidiffBracketAndEquiv

open LinearMap

variable {R P : Type*} [CommRing R] [Algebra ℚ R] [CommRing P] [Algebra R P]

/-- The semiclassical Poisson bracket of `expBidiffCoeffs Dx Dy α β` equals
`(α - β) • (Dx a * Dy b - Dy a * Dx b)`. -/
theorem starPoissonBracket_expBidiffCoeffs (Dx Dy : Derivation R P P) (α β : R) (a b : P) :
    starPoissonBracket (expBidiffCoeffs Dx Dy α β) a b =
      (α - β) • (Dx a * Dy b - Dy a * Dx b) := by
  simp only [starPoissonBracket_apply, expBidiffCoeffs_one_apply_apply, mul_comm (Dx b) (Dy a),
    mul_comm (Dy b) (Dx a), sub_smul, smul_sub]
  abel

/-- The `R`-linear transition operator `exp(γ Dx Dy)` sending `FormalStarSeries` for weights
`(α, β)` to `FormalStarSeries` for weights `(α', β')`. -/
noncomputable def expBidiffTransition (Dx Dy : Derivation R P P) (α β α' β' γ : R) :
    FormalStarSeries (expBidiffCoeffs Dx Dy α β) →ₗ[R]
      FormalStarSeries (expBidiffCoeffs Dx Dy α' β') where
  toFun f := ⟨PowerSeries.mk fun n ↦
    ∑ km ∈ antidiagonal n,
      (algebraMap ℚ R (km.1 ! : ℚ)⁻¹ * γ ^ km.1) • Dx^[km.1] (Dy^[km.1] (f.coeff km.2))⟩
  map_add' f g := ext_coeff fun n ↦ by
    simp only [coeff_mk, PowerSeries.coeff_mk, coeff_add, deriv_iterate_add, smul_add,
      sum_add_distrib]
  map_smul' r f := ext_coeff fun n ↦ by
    simp only [coeff_mk, PowerSeries.coeff_mk, coeff_smul, deriv_iterate_smul, smul_comm _ r,
      smul_sum, RingHom.id_apply]

@[simp, grind =]
theorem coeff_expBidiffTransition (Dx Dy : Derivation R P P) (α β α' β' γ : R) (n : ℕ)
    (f : FormalStarSeries (expBidiffCoeffs Dx Dy α β)) :
    (expBidiffTransition Dx Dy α β α' β' γ f).coeff n =
      ∑ km ∈ antidiagonal n,
        (algebraMap ℚ R (km.1 ! : ℚ)⁻¹ * γ ^ km.1) • Dx^[km.1] (Dy^[km.1] (f.coeff km.2)) := by
  dsimp only [expBidiffTransition, LinearMap.coe_mk, AddHom.coe_mk]
  exact (coeff_mk n _).trans (PowerSeries.coeff_mk n _)

@[simp]
theorem expBidiffTransition_zero (Dx Dy : Derivation R P P) (α β γ_zero : R)
    (hγ : γ_zero = 0) (f : FormalStarSeries (expBidiffCoeffs Dx Dy α β)) :
    expBidiffTransition Dx Dy α β α β γ_zero f = f := by
  subst hγ
  refine ext_coeff fun n ↦ ?_
  rw [coeff_expBidiffTransition, Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨_ | k, m⟩ hmem hne
    · rw [Finset.mem_antidiagonal, zero_add] at hmem
      exact (hne (Prod.ext rfl hmem)).elim
    · simp
  · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (zero_add n))).elim

theorem expBidiffTransition_algebraMap (Dx Dy : Derivation R P P) (α β α' β' γ : R)
    [Fact (IsStarProductCoeffs (expBidiffCoeffs Dx Dy α β))]
    [Fact (IsStarProductCoeffs (expBidiffCoeffs Dx Dy α' β'))] (r : R) :
    expBidiffTransition Dx Dy α β α' β' γ (algebraMap R _ r) = algebraMap R _ r := by
  refine ext_coeff fun n ↦ ?_
  rw [coeff_expBidiffTransition, Finset.sum_eq_single (0, n)]
  · rcases n with _ | n <;> simp
  · rintro ⟨_ | k, m⟩ hmem hne
    · rw [Finset.mem_antidiagonal, zero_add] at hmem
      exact (hne (Prod.ext rfl hmem)).elim
    · rcases m with _ | m
      · rw [coeff_zero_algebraMap, Function.iterate_succ_apply Dy, Derivation.map_algebraMap,
          deriv_iterate_zero Dy, deriv_iterate_zero Dx, smul_zero]
      · simp
  · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (zero_add n))).elim

/-- Composition of Bayen–Flato transition operators obeys the additive semigroup law
`exp(γ₂ Dx Dy) ∘ exp(γ₁ Dx Dy) = exp((γ₁ + γ₂) Dx Dy)`. -/
theorem expBidiffTransition_comp (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β α' β' α'' β'' γ₁ γ₂ : R)
    (f : FormalStarSeries (expBidiffCoeffs Dx Dy α β)) :
    expBidiffTransition Dx Dy α' β' α'' β'' γ₂
        (expBidiffTransition Dx Dy α β α' β' γ₁ f) =
      expBidiffTransition Dx Dy α β α'' β'' (γ₁ + γ₂) f := by
  let D : Module.End R P := Dx.toLinearMap * Dy.toLinearMap
  have hDcomm : Commute Dx.toLinearMap Dy.toLinearMap := LinearMap.ext fun a ↦ hcomm a
  have hDpow : ∀ k x, (D ^ k) x = Dx^[k] (Dy^[k] x) := fun k x ↦ by
    dsimp only [D]
    rw [hDcomm.mul_pow, mul_apply_eq_comp, pow_apply_eq_iterate, pow_apply_eq_iterate]
    rfl
  refine ext_coeff fun n ↦ ?_
  simp only [coeff_expBidiffTransition, deriv_iterate_sum, deriv_iterate_smul, ← hDpow,
    smul_sum, sum_sigma']
  have hbi :
      (∑ x ∈ (antidiagonal n).sigma fun km ↦ antidiagonal km.2,
        (algebraMap ℚ R (x.1.1 ! : ℚ)⁻¹ * γ₂ ^ x.1.1) •
          ((algebraMap ℚ R (x.2.1 ! : ℚ)⁻¹ * γ₁ ^ x.2.1) •
            (D ^ x.1.1) ((D ^ x.2.1) (f.coeff x.2.2)))) =
      ∑ y ∈ (antidiagonal n).sigma fun pb ↦ antidiagonal pb.1,
        ((algebraMap ℚ R (y.2.1 ! : ℚ)⁻¹ * γ₂ ^ y.2.1) *
          (algebraMap ℚ R (y.2.2 ! : ℚ)⁻¹ * γ₁ ^ y.2.2)) •
          (D ^ y.1.1) (f.coeff y.1.2) :=
    Finset.sum_nbij'
      (fun ⟨⟨k, m⟩, ⟨a, b⟩⟩ ↦ ⟨(k + a, b), (k, a)⟩)
      (fun ⟨⟨p, b⟩, ⟨k, a⟩⟩ ↦ ⟨(k, a + b), (a, b)⟩)
      (fun ⟨⟨k, m⟩, ⟨a, b⟩⟩ hx ↦ by
        simp only [mem_sigma, mem_antidiagonal] at hx ⊢
        exact ⟨by omega, trivial⟩)
      (fun ⟨⟨p, b⟩, ⟨k, a⟩⟩ hy ↦ by
        simp only [mem_sigma, mem_antidiagonal] at hy ⊢
        exact ⟨by omega, trivial⟩)
      (fun ⟨⟨k, m⟩, ⟨a, b⟩⟩ hx ↦ by
        simp only [mem_sigma, mem_antidiagonal] at hx
        exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
      (fun ⟨⟨p, b⟩, ⟨k, a⟩⟩ hy ↦ by
        simp only [mem_sigma, mem_antidiagonal] at hy
        exact Sigma.ext (Prod.ext (by dsimp only; omega) rfl) (heq_of_eq rfl))
      (fun ⟨⟨k, m⟩, ⟨a, b⟩⟩ hx ↦ by
        simp only [mem_sigma, mem_antidiagonal] at hx
        dsimp only
        rw [smul_smul, ← mul_apply_eq_comp, ← pow_add])
  rw [hbi, sum_sigma (antidiagonal n) (fun pb ↦ antidiagonal pb.1)]
  refine sum_congr rfl fun pb _ ↦ ?_
  dsimp only
  rw [← sum_smul]
  have hid :
      (∑ ka ∈ antidiagonal pb.1,
        (algebraMap ℚ R (ka.1 ! : ℚ)⁻¹ * γ₂ ^ ka.1) *
          (algebraMap ℚ R (ka.2 ! : ℚ)⁻¹ * γ₁ ^ ka.2)) =
        algebraMap ℚ R (pb.1 ! : ℚ)⁻¹ * (γ₁ + γ₂) ^ pb.1 := by
    have hdiv := divPow_add (R := R) (Commute.all γ₂ γ₁) pb.1
    change _ = divPow (R := R) pb.1 (γ₁ + γ₂)
    rw [add_comm γ₁ γ₂, hdiv]
    refine sum_congr rfl fun ka _ ↦ ?_
    simp only [divPow, smul_eq_mul]
  rw [hid]

/-- Bayen–Flato isomorphism property: `exp(γ Dx Dy)` is multiplicative from
`FormalStarSeries (expBidiffCoeffs Dx Dy α β)` to
`FormalStarSeries (expBidiffCoeffs Dx Dy (α + γ) (β + γ))`. -/
theorem expBidiffTransition_mul (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β γ : R)
    (f g : FormalStarSeries (expBidiffCoeffs Dx Dy α β)) :
    expBidiffTransition Dx Dy α β (α + γ) (β + γ) γ (f * g) =
      expBidiffTransition Dx Dy α β (α + γ) (β + γ) γ f *
        expBidiffTransition Dx Dy α β (α + γ) (β + γ) γ g := by
  let U₁ : Module.End R (P →ₗ[R] P →ₗ[R] P) := preArg1 Dy.toLinearMap * preArg1 Dx.toLinearMap
  let U₂ : Module.End R (P →ₗ[R] P →ₗ[R] P) := preArg2 Dy.toLinearMap * preArg2 Dx.toLinearMap
  let V : Module.End R (P →ₗ[R] P →ₗ[R] P) :=
    (preArg1 Dx.toLinearMap + preArg2 Dx.toLinearMap) *
      (preArg1 Dy.toLinearMap + preArg2 Dy.toLinearMap)
  have hD : Commute Dx.toLinearMap Dy.toLinearMap := LinearMap.ext fun a ↦ hcomm a
  have hc11 : Commute (preArg1 Dx.toLinearMap) (preArg1 Dy.toLinearMap) := commute_preArg1 hD
  have hc22 : Commute (preArg2 Dx.toLinearMap) (preArg2 Dy.toLinearMap) := commute_preArg2 hD
  have hV_eq : γ • V + expGen₂ Dx Dy α β =
      γ • U₁ + γ • U₂ + expGen₂ Dx Dy (α + γ) (β + γ) := by
    simp only [V, U₁, U₂, expGen₂, add_mul, mul_add, smul_add, add_smul, hc11.eq, hc22.eq,
      (commute_preArg1_preArg2 Dy.toLinearMap Dx.toLinearMap).symm.eq]
    abel
  have hXY : Commute (preArg1 Dx.toLinearMap * preArg2 Dy.toLinearMap)
      (preArg1 Dy.toLinearMap * preArg2 Dx.toLinearMap) :=
    commute_mul_mul hc11 (commute_preArg1_preArg2 _ _)
      (commute_preArg1_preArg2 _ _).symm hc22.symm
  have hcU12 : Commute (γ • U₁) (γ • U₂) :=
    Commute.smul_left (Commute.smul_right (commute_mul_mul
      (commute_preArg1_preArg2 _ _) (commute_preArg1_preArg2 _ _)
      (commute_preArg1_preArg2 _ _) (commute_preArg1_preArg2 _ _)) γ) γ
  have hcU1E : ∀ a' b', Commute U₁ (expGen₂ Dx Dy a' b') := fun a' b' ↦
    Commute.add_right
      (Commute.smul_right (commute_mul_mul
        (commute_preArg1 hD.symm) (commute_preArg1_preArg2 _ _)
        (Commute.refl _) (commute_preArg1_preArg2 _ _)) a')
      (Commute.smul_right (commute_mul_mul
        (Commute.refl _) (commute_preArg1_preArg2 _ _)
        hc11 (commute_preArg1_preArg2 _ _)) b')
  have hcU2E : ∀ a' b', Commute U₂ (expGen₂ Dx Dy a' b') := fun a' b' ↦
    Commute.add_right
      (Commute.smul_right (commute_mul_mul
        (commute_preArg1_preArg2 _ _).symm (Commute.refl _)
        (commute_preArg1_preArg2 _ _).symm hc22) a')
      (Commute.smul_right (commute_mul_mul
        (commute_preArg1_preArg2 _ _).symm hc22.symm
        (commute_preArg1_preArg2 _ _).symm (Commute.refl _)) b')
  have hcUE : Commute (γ • U₁ + γ • U₂) (expGen₂ Dx Dy (α + γ) (β + γ)) :=
    (hcU1E _ _).smul_left γ |>.add_left ((hcU2E _ _).smul_left γ)
  have hcVE : Commute (γ • V) (expGen₂ Dx Dy α β) := by
    have hV' : γ • V = γ • U₁ + γ • U₂ + expGen₂ Dx Dy γ γ := by
      simp only [V, U₁, U₂, expGen₂, add_mul, mul_add, smul_add, hc11.eq, hc22.eq,
        (commute_preArg1_preArg2 Dy.toLinearMap Dx.toLinearMap).symm.eq]
      abel
    rw [hV']
    refine ((hcU1E α β).smul_left γ |>.add_left ((hcU2E α β).smul_left γ)).add_left ?_
    exact commute_add_add (Commute.smul_left (Commute.smul_right (Commute.refl _) α) γ)
      (Commute.smul_left (Commute.smul_right hXY β) γ)
      (Commute.smul_left (Commute.smul_right hXY.symm α) γ)
      (Commute.smul_left (Commute.smul_right (Commute.refl _) β) γ)
  have hU12_apply : ∀ k₁ k₂ T a b, (divPow (R := R) k₁ (γ • U₁) *
      divPow (R := R) k₂ (γ • U₂)) T a b =
      (algebraMap ℚ R (k₁ ! : ℚ)⁻¹ * γ ^ k₁) •
        ((algebraMap ℚ R (k₂ ! : ℚ)⁻¹ * γ ^ k₂) •
          T (Dx^[k₁] (Dy^[k₁] a)) (Dx^[k₂] (Dy^[k₂] b))) := by
    intro k₁ k₂ T a b
    have hp1 : ∀ m (S : P →ₗ[R] P →ₗ[R] P) x y, (U₁ ^ m) S x y = S (Dx^[m] (Dy^[m] x)) y := by
      intro m S x y
      dsimp only [U₁]
      rw [hc11.symm.mul_pow, mul_apply_eq_comp, preArg1_pow, preArg1_pow,
        pow_apply_eq_iterate, pow_apply_eq_iterate]
      rfl
    have hp2 : ∀ m (S : P →ₗ[R] P →ₗ[R] P) x y, (U₂ ^ m) S x y = S x (Dx^[m] (Dy^[m] y)) := by
      intro m S x y
      dsimp only [U₂]
      rw [hc22.symm.mul_pow, mul_apply_eq_comp, preArg2_pow, preArg2_pow,
        pow_apply_eq_iterate, pow_apply_eq_iterate]
      rfl
    simp only [divPow, smul_pow, smul_smul, mul_apply_eq_comp, LinearMap.smul_apply, hp1, hp2]
  refine ext_coeff fun n ↦ ?_
  have hLHS : (expBidiffTransition Dx Dy α β (α + γ) (β + γ) γ (f * g)).coeff n =
      ∑ q ∈ antidiagonal n, ∑ rs ∈ antidiagonal q.2,
        divPow (R := R) q.1 (γ • U₁ + γ • U₂ + expGen₂ Dx Dy (α + γ) (β + γ))
          (LinearMap.mul R P) (f.coeff rs.1) (g.coeff rs.2) := by
    rw [coeff_expBidiffTransition]
    simp only [coeff_mul, deriv_iterate_sum, smul_sum, sum_sigma']
    have hterm : ∀ k i a b,
        (algebraMap ℚ R (k ! : ℚ)⁻¹ * γ ^ k) •
          Dx^[k] (Dy^[k] (expBidiffCoeffs Dx Dy α β i a b)) =
          (divPow (R := R) k (γ • V) * divPow (R := R) i (expGen₂ Dx Dy α β))
            (LinearMap.mul R P) a b := by
      intro k i a b
      rw [mul_apply_eq_comp, ← expBidiffCoeffs_eq_divPow Dx Dy hcomm α β i, divPow, smul_pow,
        smul_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply]
      congr 1
      have hcomm12 : Commute (preArg1 Dx.toLinearMap + preArg2 Dx.toLinearMap)
          (preArg1 Dy.toLinearMap + preArg2 Dy.toLinearMap) :=
        commute_add_add (commute_preArg1 hD) (commute_preArg1_preArg2 _ _)
          (commute_preArg1_preArg2 _ _).symm (commute_preArg2 hD)
      have hp : (postRes Dx.toLinearMap ^ k * postRes Dy.toLinearMap ^ k)
          (expBidiffCoeffs Dx Dy α β i) a b =
          Dx^[k] (Dy^[k] (expBidiffCoeffs Dx Dy α β i a b)) := by
        rw [mul_apply_eq_comp, postRes_pow, postRes_pow, pow_apply_eq_iterate,
          pow_apply_eq_iterate]
        rfl
      rw [← hp, postRes_pow_mul_pow_expBidiffCoeffs Dx Dy hcomm α β i k k,
        ← hcomm12.mul_pow]
    simp_rw [hterm]
    have hbi :
        (∑ x ∈ (antidiagonal n).sigma fun km ↦ (antidiagonal km.2).sigma fun i ↦ antidiagonal i.2,
          (divPow (R := R) x.1.1 (γ • V) * divPow (R := R) x.2.1.1 (expGen₂ Dx Dy α β))
            (LinearMap.mul R P) (f.coeff x.2.2.1) (g.coeff x.2.2.2)) =
        ∑ y ∈ (antidiagonal n).sigma fun q ↦ (antidiagonal q.2).sigma fun _ ↦ antidiagonal q.1,
          (divPow (R := R) y.2.2.1 (γ • V) * divPow (R := R) y.2.2.2 (expGen₂ Dx Dy α β))
            (LinearMap.mul R P) (f.coeff y.2.1.1) (g.coeff y.2.1.2) :=
      Finset.sum_nbij'
        (fun ⟨⟨k, m⟩, ⟨i, l⟩, ⟨r, s⟩⟩ ↦ ⟨(k + i, r + s), (r, s), (k, i)⟩)
        (fun ⟨⟨q1, q2⟩, ⟨r, s⟩, ⟨k, i⟩⟩ ↦ ⟨(k, i + r + s), (i, r + s), (r, s)⟩)
        (fun ⟨⟨k, m⟩, ⟨i, l⟩, ⟨r, s⟩⟩ hx ↦ by
          simp only [mem_sigma, mem_antidiagonal] at hx ⊢
          exact ⟨by omega, trivial, trivial⟩)
        (fun ⟨⟨q1, q2⟩, ⟨r, s⟩, ⟨k, i⟩⟩ hy ↦ by
          simp only [mem_sigma, mem_antidiagonal] at hy ⊢
          exact ⟨by omega, by omega, trivial⟩)
        (fun ⟨⟨k, m⟩, ⟨i, l⟩, ⟨r, s⟩⟩ hx ↦ by
          simp only [mem_sigma, mem_antidiagonal] at hx
          refine Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq ?_)
          exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
        (fun ⟨⟨q1, q2⟩, ⟨r, s⟩, ⟨k, i⟩⟩ hy ↦ by
          simp only [mem_sigma, mem_antidiagonal] at hy
          exact Sigma.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
            (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    rw [hbi, sum_sigma (antidiagonal n)
        (fun q ↦ (antidiagonal q.2).sigma fun _ ↦ antidiagonal q.1),
      sum_sigma (antidiagonal n) (fun q ↦ antidiagonal q.2)]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [sum_sigma (antidiagonal q.2) (fun _ ↦ antidiagonal q.1)]
    refine sum_congr rfl fun rs _ ↦ ?_
    rw [← hV_eq, divPow_add hcVE q.1, LinearMap.sum_apply, LinearMap.sum_apply,
      LinearMap.sum_apply]
  have hRHS : (expBidiffTransition Dx Dy α β (α + γ) (β + γ) γ f *
      expBidiffTransition Dx Dy α β (α + γ) (β + γ) γ g).coeff n =
      ∑ q ∈ antidiagonal n, ∑ rs ∈ antidiagonal q.2,
        divPow (R := R) q.1 (γ • U₁ + γ • U₂ + expGen₂ Dx Dy (α + γ) (β + γ))
          (LinearMap.mul R P) (f.coeff rs.1) (g.coeff rs.2) := by
    have hRHS_step : ∀ (i : ℕ) (u : ℕ × ℕ),
        expBidiffCoeffs Dx Dy (α + γ) (β + γ) i
            ((expBidiffTransition Dx Dy α β (α + γ) (β + γ) γ f).coeff u.1)
            ((expBidiffTransition Dx Dy α β (α + γ) (β + γ) γ g).coeff u.2) =
          ∑ k1r ∈ antidiagonal u.1, ∑ k2s ∈ antidiagonal u.2,
            ((divPow (R := R) k1r.1 (γ • U₁) * divPow (R := R) k2s.1 (γ • U₂)) *
              divPow (R := R) i (expGen₂ Dx Dy (α + γ) (β + γ)))
              (LinearMap.mul R P) (f.coeff k1r.2) (g.coeff k2s.2) := by
      intro i u
      rw [coeff_expBidiffTransition, map_sum, LinearMap.sum_apply]
      refine sum_congr rfl fun k1r _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, coeff_expBidiffTransition, map_sum, smul_sum]
      refine sum_congr rfl fun k2s _ ↦ ?_
      rw [map_smul, mul_apply_eq_comp,
        ← expBidiffCoeffs_eq_divPow Dx Dy hcomm (α + γ) (β + γ) i, hU12_apply]
    rw [coeff_mul]
    simp_rw [hRHS_step, sum_sigma']
    have hbi :
        (∑ x ∈ (antidiagonal n).sigma fun i ↦ (antidiagonal i.2).sigma fun u ↦
            (antidiagonal u.1).sigma fun _ ↦ antidiagonal u.2,
          ((divPow (R := R) x.2.2.1.1 (γ • U₁) * divPow (R := R) x.2.2.2.1 (γ • U₂)) *
            divPow (R := R) x.1.1 (expGen₂ Dx Dy (α + γ) (β + γ)))
            (LinearMap.mul R P) (f.coeff x.2.2.1.2) (g.coeff x.2.2.2.2)) =
        ∑ y ∈ (antidiagonal n).sigma fun q ↦ (antidiagonal q.2).sigma fun _ ↦
            (antidiagonal q.1).sigma fun ki ↦ antidiagonal ki.1,
          ((divPow (R := R) y.2.2.2.1 (γ • U₁) * divPow (R := R) y.2.2.2.2 (γ • U₂)) *
            divPow (R := R) y.2.2.1.2 (expGen₂ Dx Dy (α + γ) (β + γ)))
            (LinearMap.mul R P) (f.coeff y.2.1.1) (g.coeff y.2.1.2) :=
      Finset.sum_nbij'
        (fun ⟨⟨i1, i2⟩, ⟨u1, u2⟩, ⟨k1, r⟩, ⟨k2, s⟩⟩ ↦
          ⟨(k1 + k2 + i1, r + s), (r, s), (k1 + k2, i1), (k1, k2)⟩)
        (fun ⟨⟨q1, q2⟩, ⟨r, s⟩, ⟨k12, i1⟩, ⟨k1, k2⟩⟩ ↦
          ⟨(i1, k12 + r + s), (k1 + r, k2 + s), (k1, r), (k2, s)⟩)
        (fun ⟨⟨i1, i2⟩, ⟨u1, u2⟩, ⟨k1, r⟩, ⟨k2, s⟩⟩ hx ↦ by
          simp only [mem_sigma, mem_antidiagonal] at hx ⊢
          exact ⟨by omega, trivial, trivial, trivial⟩)
        (fun ⟨⟨q1, q2⟩, ⟨r, s⟩, ⟨k12, i1⟩, ⟨k1, k2⟩⟩ hy ↦ by
          simp only [mem_sigma, mem_antidiagonal] at hy ⊢
          exact ⟨by omega, by omega, trivial, trivial⟩)
        (fun ⟨⟨i1, i2⟩, ⟨u1, u2⟩, ⟨k1, r⟩, ⟨k2, s⟩⟩ hx ↦ by
          simp only [mem_sigma, mem_antidiagonal] at hx
          refine Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq ?_)
          exact Sigma.ext (Prod.ext hx.2.2.1 hx.2.2.2) (heq_of_eq rfl))
        (fun ⟨⟨q1, q2⟩, ⟨r, s⟩, ⟨k12, i1⟩, ⟨k1, k2⟩⟩ hy ↦ by
          simp only [mem_sigma, mem_antidiagonal] at hy
          refine Sigma.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
            (heq_of_eq ?_)
          refine Sigma.ext rfl (heq_of_eq ?_)
          exact Sigma.ext (Prod.ext hy.2.2.2 rfl) (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    rw [hbi, sum_sigma (antidiagonal n)
      (fun q ↦ (antidiagonal q.2).sigma fun _ ↦
        (antidiagonal q.1).sigma fun ki ↦ antidiagonal ki.1),
      sum_sigma (antidiagonal n) (fun q ↦ antidiagonal q.2)]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [sum_sigma (antidiagonal q.2) (fun _ ↦ (antidiagonal q.1).sigma fun ki ↦ antidiagonal ki.1)]
    refine sum_congr rfl fun rs _ ↦ ?_
    rw [sum_sigma (antidiagonal q.1) (fun ki ↦ antidiagonal ki.1)]
    have hinner : ∀ ki ∈ antidiagonal q.1,
        (∑ k12 ∈ antidiagonal ki.1,
          ((divPow (R := R) k12.1 (γ • U₁) * divPow (R := R) k12.2 (γ • U₂)) *
            divPow (R := R) ki.2 (expGen₂ Dx Dy (α + γ) (β + γ)))
            (LinearMap.mul R P) (f.coeff rs.1) (g.coeff rs.2)) =
          (divPow (R := R) ki.1 (γ • U₁ + γ • U₂) *
            divPow (R := R) ki.2 (expGen₂ Dx Dy (α + γ) (β + γ)))
            (LinearMap.mul R P) (f.coeff rs.1) (g.coeff rs.2) := by
      intro ki _
      rw [divPow_add hcU12 ki.1, sum_mul, LinearMap.sum_apply, LinearMap.sum_apply,
        LinearMap.sum_apply]
    rw [sum_congr rfl hinner, divPow_add hcUE q.1, LinearMap.sum_apply, LinearMap.sum_apply,
      LinearMap.sum_apply]
  rw [hLHS, hRHS]

/-- Bayen–Flato `c`-equivalence `R`-algebra isomorphism `exp(γ Dx Dy)` between
`FormalStarSeries (expBidiffCoeffs Dx Dy α β)` and
`FormalStarSeries (expBidiffCoeffs Dx Dy (α + γ) (β + γ))`. -/
noncomputable def expBidiffCEquiv (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β γ : R)
    [Fact (IsStarProductCoeffs (expBidiffCoeffs Dx Dy α β))]
    [Fact (IsStarProductCoeffs (expBidiffCoeffs Dx Dy (α + γ) (β + γ)))] :
    FormalStarSeries (expBidiffCoeffs Dx Dy α β) ≃ₐ[R]
      FormalStarSeries (expBidiffCoeffs Dx Dy (α + γ) (β + γ)) where
  toFun := expBidiffTransition Dx Dy α β (α + γ) (β + γ) γ
  invFun := expBidiffTransition Dx Dy (α + γ) (β + γ) α β (-γ)
  left_inv f := by
    rw [expBidiffTransition_comp Dx Dy hcomm _ _ _ _ _ _ γ (-γ) f,
      expBidiffTransition_zero Dx Dy α β (γ + -γ) (add_neg_cancel γ) f]
  right_inv f := by
    rw [expBidiffTransition_comp Dx Dy hcomm _ _ _ _ _ _ (-γ) γ f,
      expBidiffTransition_zero Dx Dy (α + γ) (β + γ) (-γ + γ) (neg_add_cancel γ) f]
  map_mul' := expBidiffTransition_mul Dx Dy hcomm α β γ
  map_add' := (expBidiffTransition Dx Dy α β (α + γ) (β + γ) γ).map_add
  map_smul' := (expBidiffTransition Dx Dy α β (α + γ) (β + γ) γ).map_smul

@[simp, grind =]
theorem expBidiffCEquiv_apply (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β γ : R)
    [Fact (IsStarProductCoeffs (expBidiffCoeffs Dx Dy α β))]
    [Fact (IsStarProductCoeffs (expBidiffCoeffs Dx Dy (α + γ) (β + γ)))]
    (f : FormalStarSeries (expBidiffCoeffs Dx Dy α β)) :
    expBidiffCEquiv Dx Dy hcomm α β γ f = expBidiffTransition Dx Dy α β (α + γ) (β + γ) γ f :=
  (rfl)

@[simp, grind =]
theorem expBidiffCEquiv_symm_apply (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β γ : R)
    [Fact (IsStarProductCoeffs (expBidiffCoeffs Dx Dy α β))]
    [Fact (IsStarProductCoeffs (expBidiffCoeffs Dx Dy (α + γ) (β + γ)))]
    (f : FormalStarSeries (expBidiffCoeffs Dx Dy (α + γ) (β + γ))) :
    (expBidiffCEquiv Dx Dy hcomm α β γ).symm f =
      expBidiffTransition Dx Dy (α + γ) (β + γ) α β (-γ) f :=
  (rfl)

/-- The Bayen–Flato transition operator preserves the central formal parameter `ħ`. -/
@[simp, grind =]
theorem expBidiffTransition_formalParam (Dx Dy : Derivation R P P) (α β α' β' γ : R) :
    expBidiffTransition Dx Dy α β α' β' γ (formalParam (expBidiffCoeffs Dx Dy α β)) =
      formalParam (expBidiffCoeffs Dx Dy α' β') := by
  refine ext_coeff fun n ↦ ?_
  rw [coeff_expBidiffTransition, Finset.sum_eq_single (0, n)]
  · simp [coeff_formalParam]
  · rintro ⟨_ | k, m⟩ hmem hne
    · rw [Finset.mem_antidiagonal, zero_add] at hmem
      exact (hne (Prod.ext rfl hmem)).elim
    · rw [coeff_formalParam]
      split_ifs
      · rw [Function.iterate_succ_apply Dy, Derivation.map_one_eq_zero,
          deriv_iterate_zero Dy, deriv_iterate_zero Dx, smul_zero]
      · simp
  · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (zero_add n))).elim

/-- The Bayen–Flato `c`-equivalence preserves the central formal parameter `ħ`. -/
theorem expBidiffCEquiv_formalParam (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β γ : R)
    [Fact (IsStarProductCoeffs (expBidiffCoeffs Dx Dy α β))]
    [Fact (IsStarProductCoeffs (expBidiffCoeffs Dx Dy (α + γ) (β + γ)))] :
    expBidiffCEquiv Dx Dy hcomm α β γ (formalParam (expBidiffCoeffs Dx Dy α β)) =
      formalParam (expBidiffCoeffs Dx Dy (α + γ) (β + γ)) := by
  rw [expBidiffCEquiv_apply, expBidiffTransition_formalParam]

end ExpBidiffBracketAndEquiv

section DerivLift

open LinearMap

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

variable (c : ℕ → P →ₗ[R] P →ₗ[R] P) in
/-- Lifting an `R`-derivation `D : Derivation R P P` preserving every cochain `c m` coefficientwise
to an `R`-derivation in `TauCeti.derivationLieAlgebra R (FormalStarSeries c)`. -/
noncomputable def mapDeriv [Fact (IsStarProductCoeffs c)] (D : Derivation R P P)
    (hD : ∀ (m : ℕ) (a b : P), D (c m a b) = c m (D a) b + c m a (D b)) :
    TauCeti.derivationLieAlgebra R (FormalStarSeries c) where
  val :=
    { toFun f := ⟨PowerSeries.mk fun n ↦ D (f.coeff n)⟩
      map_add' f g := ext_coeff fun n ↦ by simp
      map_smul' r f := ext_coeff fun n ↦ by simp }
  property := TauCeti.mem_derivationLieAlgebra.mpr fun f g ↦ ext_coeff fun n ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, PowerSeries.coeff_mk, coeff_add,
      coeff_mul, map_sum]
    simp_rw [hD, Finset.sum_add_distrib]

@[simp, grind =]
theorem coeff_mapDeriv {c : ℕ → P →ₗ[R] P →ₗ[R] P} [Fact (IsStarProductCoeffs c)]
    (D : Derivation R P P)
    (hD : ∀ (m : ℕ) (a b : P), D (c m a b) = c m (D a) b + c m a (D b))
    (n : ℕ) (f : FormalStarSeries c) :
    ((mapDeriv c D hD : Module.End R (FormalStarSeries c)) f).coeff n = D (f.coeff n) := by
  dsimp only [mapDeriv, LinearMap.coe_mk, AddHom.coe_mk]
  exact (coeff_mk n _).trans (PowerSeries.coeff_mk n _)

/-- The coefficientwise lift `mapDeriv c D hD` obeys the associative Leibniz rule for the formal
star product on `FormalStarSeries c`. -/
theorem mapDeriv_mul {c : ℕ → P →ₗ[R] P →ₗ[R] P} [Fact (IsStarProductCoeffs c)]
    (D : Derivation R P P)
    (hD : ∀ (m : ℕ) (a b : P), D (c m a b) = c m (D a) b + c m a (D b))
    (f g : FormalStarSeries c) :
    (mapDeriv c D hD : Module.End R (FormalStarSeries c)) (f * g) =
      (mapDeriv c D hD : Module.End R (FormalStarSeries c)) f * g +
        f * (mapDeriv c D hD : Module.End R (FormalStarSeries c)) g :=
  TauCeti.derivationLieAlgebra.leibniz (mapDeriv c D hD) f g

/-- The base derivation `Dx` satisfies the Leibniz rule for every exponential bidifferential
cochain `expBidiffCoeffs Dx Dy α β m`. -/
theorem expBidiffCoeffs_deriv_left [Algebra ℚ R] (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β : R) (m : ℕ) (a b : P) :
    Dx (expBidiffCoeffs Dx Dy α β m a b) =
      expBidiffCoeffs Dx Dy α β m (Dx a) b + expBidiffCoeffs Dx Dy α β m a (Dx b) :=
  expBidiffCoeffs_deriv_of_comm hcomm (fun _ ↦ rfl) hcomm α β m a b

/-- The base derivation `Dy` satisfies the Leibniz rule for every exponential bidifferential
cochain `expBidiffCoeffs Dx Dy α β m`. -/
theorem expBidiffCoeffs_deriv_right [Algebra ℚ R] (Dx Dy : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (α β : R) (m : ℕ) (a b : P) :
    Dy (expBidiffCoeffs Dx Dy α β m a b) =
      expBidiffCoeffs Dx Dy α β m (Dy a) b + expBidiffCoeffs Dx Dy α β m a (Dy b) :=
  expBidiffCoeffs_deriv_of_comm hcomm (fun a ↦ (hcomm a).symm) (fun _ ↦ rfl) α β m a b

/-- Lifting a derivation `D` commuting with `Dx` and `Dy` intertwines the Bayen–Flato transition
operator `expBidiffTransition`. -/
theorem mapDeriv_expBidiffTransition [Algebra ℚ R] (Dx Dy D : Derivation R P P)
    (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a))
    (hDx : ∀ a : P, D (Dx a) = Dx (D a))
    (hDy : ∀ a : P, D (Dy a) = Dy (D a)) (α β α' β' γ : R)
    [Fact (IsStarProductCoeffs (expBidiffCoeffs Dx Dy α β))]
    [Fact (IsStarProductCoeffs (expBidiffCoeffs Dx Dy α' β'))]
    (f : FormalStarSeries (expBidiffCoeffs Dx Dy α β)) :
    (mapDeriv (expBidiffCoeffs Dx Dy α' β') D
        (expBidiffCoeffs_deriv_of_comm hcomm hDx hDy α' β') :
        Module.End R (FormalStarSeries (expBidiffCoeffs Dx Dy α' β')))
      (expBidiffTransition Dx Dy α β α' β' γ f) =
      expBidiffTransition Dx Dy α β α' β' γ
        ((mapDeriv (expBidiffCoeffs Dx Dy α β) D
          (expBidiffCoeffs_deriv_of_comm hcomm hDx hDy α β) :
          Module.End R (FormalStarSeries (expBidiffCoeffs Dx Dy α β))) f) := by
  have hiter : ∀ (D₀ : Derivation R P P), (∀ a, D (D₀ a) = D₀ (D a)) →
      ∀ k a, D (D₀^[k] a) = D₀^[k] (D a) := fun D₀ hD₀ k a ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', hD₀, ih, ← Function.iterate_succ_apply' D₀ k (D a)]
  refine ext_coeff fun n ↦ ?_
  simp only [coeff_mapDeriv, coeff_expBidiffTransition, map_sum, D.map_smul, hiter Dx hDx,
    hiter Dy hDy]

end DerivLift

section MvPolynomialWitnesses

open LinearMap MvPolynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Registered `Fact` instance for `expBidiffCoeffs` of coordinate partial derivatives on
`MvPolynomial σ R`. -/
instance instFactIsStarProductCoeffsPDeriv {σ : Type*} (i j : σ) (α β : R) :
    Fact (IsStarProductCoeffs (expBidiffCoeffs (pderiv (R := R) i) (pderiv j) α β)) :=
  ⟨isStarProductCoeffs_expBidiffCoeffs (pderiv i) (pderiv j) (MvPolynomial.pderiv_comm i j) α β⟩

/-- On `MvPolynomial (Fin 2) R`, the semiclassical Poisson bracket of `expBidiffCoeffs` for the
coordinate partial derivatives evaluates on `(X 0, X 1)` to the scalar polynomial `C (α - β)`. -/
theorem starPoissonBracket_expBidiffCoeffs_mvPolynomial (α β : R) :
    starPoissonBracket (expBidiffCoeffs (pderiv (R := R) (0 : Fin 2)) (pderiv 1) α β)
        (X 0) (X 1) = C (α - β) := by
  rw [starPoissonBracket_expBidiffCoeffs]
  simp [Algebra.smul_def]

/-- When `α ≠ β` and `γ ≠ 0`, `FormalStarSeries (expBidiffCoeffs ...)` is genuinely
noncommutative on `(X 0, X 1)` and `expBidiffCEquiv` maps `constLinear _ (X 0 * X 1)`
away from `constLinear _ (X 0 * X 1)`. -/
theorem expBidiffCEquiv_mvPolynomial_nonComm_ne_mul {α β γ : R}
    (hαβ : α ≠ β) (hγ : γ ≠ 0) :
    let Dx : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) := pderiv 0
    let Dy : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) := pderiv 1
    let c := expBidiffCoeffs Dx Dy α β
    let c' := expBidiffCoeffs Dx Dy (α + γ) (β + γ)
    constLinear c (X 0) * constLinear c (X 1) ≠
      constLinear c (X 1) * constLinear c (X 0) ∧
    expBidiffCEquiv Dx Dy (MvPolynomial.pderiv_comm 0 1) α β γ (constLinear c (X 0 * X 1)) ≠
      constLinear c' (X 0 * X 1) := by
  intro Dx Dy c c'
  refine ⟨fun h ↦ hαβ ?_, fun h ↦ hγ ?_⟩
  · have h1 := congrArg (coeff 1) h
    have hmul : ∀ a b : MvPolynomial (Fin 2) R,
        (constLinear c a * constLinear c b).coeff 1 = c 1 a b := fun a b ↦ by
      have ha1 : antidiagonal 1 = {(1, 0), (0, 1)} := by decide
      rw [coeff_mul, ha1, sum_pair (by decide)]
      simp [ha1]
    rw [hmul, hmul, ← sub_eq_zero, ← starPoissonBracket_apply,
      starPoissonBracket_expBidiffCoeffs_mvPolynomial] at h1
    exact sub_eq_zero.mp (MvPolynomial.C_injective (R := R) (σ := Fin 2)
      (h1.trans (map_zero C).symm))
  · have h1 := congrArg (coeff 1) h
    have ha1 : antidiagonal 1 = {(1, 0), (0, 1)} := by decide
    rw [expBidiffCEquiv_apply, coeff_expBidiffTransition, ha1, sum_pair (by decide)] at h1
    dsimp only [c, c'] at h1
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, pow_one, one_mul,
      Function.iterate_one, coeff_constLinear, Nat.factorial_zero, pow_zero, mul_one,
      Function.iterate_zero, id_eq, one_ne_zero, ↓reduceIte, smul_zero, add_zero] at h1
    have hxy : Dx (Dy (X 0 * X 1)) = 1 := by simp [Dx, Dy]
    rw [hxy, Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq] at h1
    exact MvPolynomial.C_injective (R := R) (σ := Fin 2) (h1.trans (map_zero C).symm)

end MvPolynomialWitnesses

end FormalStarSeries
