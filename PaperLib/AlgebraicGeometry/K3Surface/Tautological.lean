module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.NumberTheory.Divisors

import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# The Beauville–Voisin Tautological Chow Ring, Mukai Chern Characters, and the Yau–Zaslow Formula

Algebraic and enumerative theory of the Beauville–Voisin tautological Chow ring of a K3 surface,
Mukai's Chern-character and Riemann–Roch calculus, and the Yau–Zaslow divisor-sum recursion:

1. **Beauville–Voisin ring (`BeauvilleVoisinRing`)**: graded `R`-algebra on `R ⊕ P ⊕ R` over
   `B : LinearMap.BilinForm R P`, canonical classes `pointClass` and `tangentChernTwo`, `ofDivisor`,
   `degreeTrace`, `tracePairing`, commutativity/symmetry/nondegeneracy criteria, and functoriality.
2. **Chern characters and Hirzebruch–Riemann–Roch**: `lineBundleChern`, `toddClass`,
   `sqrtToddClass`, `toMukaiVector`, `dualInvolution` (`dualInvolutionAlgEquiv`), `eulerChar`, and
   `riemannRochPairing`, proving `(√td_X)^2 = td_X`, exponential multiplication, K3 HRR, and
   Mukai's isometric identity `riemannRochPairing_eq_neg_mukai`.
3. **Yau–Zaslow generating series**: `divisorSumOne`, `yauZaslowRat`, and `yauZaslowCount`, proving
   the logarithmic-derivative recursion, Cauchy convolution, partition comparison at `c = 1`,
   positivity, strict monotonicity, K3 counts `1, 24, 324, 3200, 25650`, and witnesses.

## Main declarations

- `AlgebraicGeometry.BeauvilleVoisinRing`, `pointClass`, `tangentChernTwo`, `ofDivisor`,
  `degreeTrace`, `tracePairing`, `map`, `mul_comm_iff_isSymm`, `commRingOfIsSymm`,
  `isSymm_tracePairing_iff`, `nondegenerate_tracePairing_iff`.
- `lineBundleChern`, `toddClass`, `sqrtToddClass`, `toMukaiVector`, `dualInvolution`,
  `dualInvolutionAlgEquiv`, `eulerChar`, `riemannRochPairing`, `riemannRochPairing_eq_neg_mukai`.
- `AlgebraicGeometry.divisorSumOne`, `AlgebraicGeometry.yauZaslowRat`,
  `AlgebraicGeometry.yauZaslowCount`, `AlgebraicGeometry.mul_yauZaslowRat_succ`,
  `AlgebraicGeometry.yauZaslowRat_pos`, `AlgebraicGeometry.yauZaslowCount_lt_succ`,
  `AlgebraicGeometry.yauZaslowCount_zero`, `AlgebraicGeometry.yauZaslowCount_one`,
  `AlgebraicGeometry.yauZaslowCount_two`, `AlgebraicGeometry.yauZaslowCount_three`,
  `AlgebraicGeometry.yauZaslowCount_four`.

## References

* Zhiyuan Li, Ruxuan Zhang, *Beauville-Voisin filtrations on zero cycles of moduli space of
  stable sheaves on K3 surfaces*, arXiv:2201.00493 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace AlgebraicGeometry

open Finset

/-! ### 1. The Beauville–Voisin tautological Chow ring -/

/-- The Beauville–Voisin tautological ring `BV(B) = R ⊕ P ⊕ R` associated with an `R`-bilinear
form `B : LinearMap.BilinForm R P`, modelling `R · 1 ⊕ P ⊕ R · c_X` in the Chow ring of a K3
surface with intersection pairing `B` on `P`. -/
@[ext]
structure BeauvilleVoisinRing {R P : Type*} [CommSemiring R] [AddCommMonoid P] [Module R P]
    (_B : LinearMap.BilinForm R P) where
  /-- The degree-`0` scalar component in `R`. -/
  deg0 : R
  /-- The degree-`1` divisor component in `P`. -/
  deg1 : P
  /-- The degree-`2` zero-cycle component (coefficient of the canonical point class) in `R`. -/
  deg2 : R

namespace BeauvilleVoisinRing

section Semiring

variable {R P : Type*} [CommSemiring R] [AddCommMonoid P] [Module R P]
  {B : LinearMap.BilinForm R P}
/-- Zero element `(0, 0, 0)` of `BeauvilleVoisinRing B`. -/
instance instZero : Zero (BeauvilleVoisinRing B) := ⟨⟨0, 0, 0⟩⟩

/-- Multiplicative identity `(1, 0, 0)` of `BeauvilleVoisinRing B`. -/
instance instOne : One (BeauvilleVoisinRing B) := ⟨⟨1, 0, 0⟩⟩

/-- Componentwise addition on `BeauvilleVoisinRing B`. -/
instance instAdd : Add (BeauvilleVoisinRing B) :=
  ⟨fun x y ↦ ⟨x.deg0 + y.deg0, x.deg1 + y.deg1, x.deg2 + y.deg2⟩⟩

/-- Componentwise scalar action on `BeauvilleVoisinRing B`. -/
instance instSMul {S : Type*} [SMul S R] [SMul S P] : SMul S (BeauvilleVoisinRing B) :=
  ⟨fun c x ↦ ⟨c • x.deg0, c • x.deg1, c • x.deg2⟩⟩

/-- Graded product `(r₁,D₁,s₁) * (r₂,D₂,s₂) = (r₁ r₂, r₁ D₂ + r₂ D₁, r₁ s₂ + r₂ s₁ + B D₁ D₂)`. -/
instance instMul : Mul (BeauvilleVoisinRing B) :=
  ⟨fun x y ↦ ⟨x.deg0 * y.deg0, x.deg0 • y.deg1 + y.deg0 • x.deg1,
    x.deg0 * y.deg2 + y.deg0 * x.deg2 + B x.deg1 y.deg1⟩⟩

/-- Natural-number cast `n ↦ (n, 0, 0)` into `BeauvilleVoisinRing B`. -/
instance instNatCast : NatCast (BeauvilleVoisinRing B) := ⟨fun n ↦ ⟨n, 0, 0⟩⟩

@[simp, grind =] theorem zero_deg0 : (0 : BeauvilleVoisinRing B).deg0 = 0 := rfl

@[simp, grind =] theorem zero_deg1 : (0 : BeauvilleVoisinRing B).deg1 = 0 := rfl

@[simp, grind =] theorem zero_deg2 : (0 : BeauvilleVoisinRing B).deg2 = 0 := rfl

@[simp, grind =] theorem one_deg0 : (1 : BeauvilleVoisinRing B).deg0 = 1 := rfl

@[simp, grind =] theorem one_deg1 : (1 : BeauvilleVoisinRing B).deg1 = 0 := rfl

@[simp, grind =] theorem one_deg2 : (1 : BeauvilleVoisinRing B).deg2 = 0 := rfl

@[simp, grind =] theorem add_deg0 (a b : BeauvilleVoisinRing B) : (a + b).deg0 = a.deg0 + b.deg0 :=
  rfl

@[simp, grind =] theorem add_deg1 (a b : BeauvilleVoisinRing B) : (a + b).deg1 = a.deg1 + b.deg1 :=
  rfl

@[simp, grind =] theorem add_deg2 (a b : BeauvilleVoisinRing B) : (a + b).deg2 = a.deg2 + b.deg2 :=
  rfl
section SMul
variable {S : Type*} [SMul S R] [SMul S P] (c : S) (x : BeauvilleVoisinRing B)
@[simp, grind =] theorem smul_deg0 : (c • x).deg0 = c • x.deg0 := rfl

@[simp, grind =] theorem smul_deg1 : (c • x).deg1 = c • x.deg1 := rfl

@[simp, grind =] theorem smul_deg2 : (c • x).deg2 = c • x.deg2 := rfl
end SMul
@[simp, grind =] theorem mul_deg0 (x y : BeauvilleVoisinRing B) : (x * y).deg0 = x.deg0 * y.deg0 :=
  rfl

@[simp, grind =] theorem mul_deg1 (x y : BeauvilleVoisinRing B) :
    (x * y).deg1 = x.deg0 • y.deg1 + y.deg0 • x.deg1 := rfl

@[simp, grind =] theorem mul_deg2 (x y : BeauvilleVoisinRing B) :
    (x * y).deg2 = x.deg0 * y.deg2 + y.deg0 * x.deg2 + B x.deg1 y.deg1 := rfl

@[simp, grind =] theorem natCast_deg0 (n : ℕ) : (n : BeauvilleVoisinRing B).deg0 = n := rfl

@[simp, grind =] theorem natCast_deg1 (n : ℕ) : (n : BeauvilleVoisinRing B).deg1 = 0 := rfl

@[simp, grind =] theorem natCast_deg2 (n : ℕ) : (n : BeauvilleVoisinRing B).deg2 = 0 := rfl

@[simp] theorem ofNat_deg0 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : BeauvilleVoisinRing B).deg0 = n :=
  rfl

@[simp] theorem ofNat_deg1 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : BeauvilleVoisinRing B).deg1 = 0 :=
  rfl

@[simp] theorem ofNat_deg2 (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : BeauvilleVoisinRing B).deg2 = 0 :=
  rfl

/-- Componentwise additive commutative monoid structure on `BeauvilleVoisinRing B`. -/
instance instAddCommMonoid : AddCommMonoid (BeauvilleVoisinRing B) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul n x := ⟨n • x.deg0, n • x.deg1, n • x.deg2⟩
  nsmul_zero _ := by ext <;> simp
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  add_comm _ _ := by ext <;> simp [add_comm]

/-- Componentwise module structure on `BeauvilleVoisinRing B`. -/
instance instModule {S : Type*} [Semiring S] [Module S R] [Module S P] :
    Module S (BeauvilleVoisinRing B) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

/-- Associative unital semiring structure on `BeauvilleVoisinRing B`. -/
instance instSemiring : Semiring (BeauvilleVoisinRing B) where
  left_distrib _ _ _ := BeauvilleVoisinRing.ext (by simp [mul_add])
    (by simp only [mul_deg1, add_deg0, add_deg1, smul_add, add_smul]; abel)
    (by simp only [mul_deg2, add_deg0, add_deg1, add_deg2, map_add]; ring)
  right_distrib _ _ _ := BeauvilleVoisinRing.ext (by simp [add_mul])
    (by simp only [mul_deg1, add_deg0, add_deg1, smul_add, add_smul]; abel)
    (by simp only [mul_deg2, add_deg0, add_deg1, add_deg2, map_add, LinearMap.add_apply]; ring)
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc x y z := BeauvilleVoisinRing.ext (by simp [mul_assoc])
    (by simp only [mul_deg1, mul_deg0, smul_add, mul_smul]
        rw [smul_comm z.deg0 x.deg0 y.deg1, smul_comm z.deg0 y.deg0 x.deg1]; abel)
    (by simp only [mul_deg2, mul_deg1, mul_deg0, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul]; ring)
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp

/-- Canonical `R`-algebra structure on `BeauvilleVoisinRing B` with scalar map `r ↦ ⟨r, 0, 0⟩`. -/
instance instAlgebra : Algebra R (BeauvilleVoisinRing B) :=
  Algebra.ofModule
    (fun r x y ↦ BeauvilleVoisinRing.ext (by simp [mul_assoc])
      (by simp only [smul_deg1, mul_deg1, smul_deg0, smul_eq_mul, smul_add, mul_smul]
          rw [smul_comm y.deg0 r x.deg1])
      (by simp only [smul_deg2, mul_deg2, smul_deg0, smul_deg1, smul_eq_mul, map_smul,
            LinearMap.smul_apply]; ring))
    (fun r x y ↦ BeauvilleVoisinRing.ext (by simp [mul_left_comm])
      (by simp only [smul_deg1, mul_deg1, smul_deg0, smul_eq_mul, smul_add, mul_smul]
          rw [smul_comm x.deg0 r y.deg1])
      (by simp only [smul_deg2, mul_deg2, smul_deg0, smul_deg1, smul_eq_mul, map_smul]; ring))

/-- Definitional unfolding of `algebraMap R (BeauvilleVoisinRing B)`. -/
theorem algebraMap_def (r : R) : algebraMap R (BeauvilleVoisinRing B) r = ⟨r, 0, 0⟩ := by
  ext <;> simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =] theorem algebraMap_deg0 (r : R) :
    (algebraMap R (BeauvilleVoisinRing B) r).deg0 = r := by simp [algebraMap_def]

@[simp, grind =] theorem algebraMap_deg1 (r : R) :
    (algebraMap R (BeauvilleVoisinRing B) r).deg1 = 0 := by simp [algebraMap_def]

@[simp, grind =] theorem algebraMap_deg2 (r : R) :
    (algebraMap R (BeauvilleVoisinRing B) r).deg2 = 0 := by simp [algebraMap_def]

/-- `BeauvilleVoisinRing B` is nontrivial whenever the base scalar semiring `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (BeauvilleVoisinRing B) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg deg0 h)⟩⟩

section Definitions

variable (B)
/-- The canonical Beauville–Voisin degree-`1` zero-cycle point class `c_X = ⟨0, 0, 1⟩`. -/
def pointClass : BeauvilleVoisinRing B := ⟨0, 0, 1⟩

/-- Definitional unfolding of `BeauvilleVoisinRing.pointClass`. -/
theorem pointClass_def : pointClass B = ⟨0, 0, 1⟩ := rfl

/-- The second Chern class `c₂(T_X) = ⟨0, 0, 24⟩ = 24 • c_X` of a K3 tangent bundle. -/
def tangentChernTwo : BeauvilleVoisinRing B := ⟨0, 0, 24⟩

/-- Definitional unfolding of `BeauvilleVoisinRing.tangentChernTwo`. -/
theorem tangentChernTwo_def : tangentChernTwo B = ⟨0, 0, 24⟩ := rfl

/-- The `R`-linear divisor embedding `P →ₗ[R] BeauvilleVoisinRing B` sending `D ↦ ⟨0, D, 0⟩`. -/
def ofDivisor : P →ₗ[R] BeauvilleVoisinRing B :=
  ⟨⟨fun D ↦ ⟨0, D, 0⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩

/-- Definitional unfolding of `BeauvilleVoisinRing.ofDivisor`. -/
theorem ofDivisor_def (D : P) : ofDivisor B D = ⟨0, D, 0⟩ := rfl

/-- The degree-`2` integration trace `∫_X : BeauvilleVoisinRing B →ₗ[R] R` (`⟨r, D, s⟩ ↦ s`). -/
def degreeTrace : BeauvilleVoisinRing B →ₗ[R] R :=
  ⟨⟨fun x ↦ x.deg2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- The trace intersection pairing `I_B(x, y) = ∫_X (x * y)` on `BeauvilleVoisinRing B`. -/
def tracePairing : LinearMap.BilinForm R (BeauvilleVoisinRing B) :=
  LinearMap.mk₂ R (fun x y ↦ degreeTrace B (x * y))
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp)

/-- Definitional unfolding of `BeauvilleVoisinRing.tracePairing`. -/
theorem tracePairing_def (x y : BeauvilleVoisinRing B) :
    tracePairing B x y = degreeTrace B (x * y) := rfl

end Definitions

@[simp, grind =] theorem pointClass_deg0 : (pointClass B).deg0 = 0 := rfl

@[simp, grind =] theorem pointClass_deg1 : (pointClass B).deg1 = 0 := rfl

@[simp, grind =] theorem pointClass_deg2 : (pointClass B).deg2 = 1 := rfl

@[simp, grind =] theorem tangentChernTwo_deg0 : (tangentChernTwo B).deg0 = 0 := rfl

@[simp, grind =] theorem tangentChernTwo_deg1 : (tangentChernTwo B).deg1 = 0 := rfl

@[simp, grind =] theorem tangentChernTwo_deg2 : (tangentChernTwo B).deg2 = 24 := rfl

@[simp, grind =] theorem ofDivisor_deg0 (D : P) : (ofDivisor B D).deg0 = 0 := rfl

@[simp, grind =] theorem ofDivisor_deg1 (D : P) : (ofDivisor B D).deg1 = D := rfl

@[simp, grind =] theorem ofDivisor_deg2 (D : P) : (ofDivisor B D).deg2 = 0 := rfl

@[simp, grind =] theorem degreeTrace_apply (x : BeauvilleVoisinRing B) : degreeTrace B x = x.deg2 :=
  rfl

@[simp, grind =] theorem tracePairing_apply (x y : BeauvilleVoisinRing B) :
    tracePairing B x y = x.deg0 * y.deg2 + y.deg0 * x.deg2 + B x.deg1 y.deg1 := rfl

/-- Homogeneous decomposition `x = algebraMap x.deg0 + ofDivisor x.deg1 + x.deg2 • c_X`. -/
theorem eq_algebraMap_add_ofDivisor_add_smul_pointClass (x : BeauvilleVoisinRing B) :
    x = algebraMap R _ x.deg0 + ofDivisor B x.deg1 + x.deg2 • pointClass B := by ext <;> simp

/-- The second tangent Chern class satisfies `c₂(T_X) = 24 • c_X`. -/
@[simp, grind =] theorem tangentChernTwo_eq_smul_pointClass :
    tangentChernTwo B = (24 : ℕ) • pointClass B := by ext <;> simp [nsmul_eq_mul]

/-- Beauville–Voisin divisor intersection relation `ι_div(D₁) * ι_div(D₂) = B(D₁, D₂) • c_X`. -/
@[simp, grind =] theorem ofDivisor_mul_ofDivisor (D₁ D₂ : P) :
    ofDivisor B D₁ * ofDivisor B D₂ = B D₁ D₂ • pointClass B := by ext <;> simp

/-- A divisor class and the canonical point class have zero product (`ι_div(D) * c_X = 0`). -/
@[simp, grind =] theorem ofDivisor_mul_pointClass (D : P) :
    ofDivisor B D * pointClass B = 0 := by ext <;> simp

/-- The canonical point class and a divisor class have zero product (`c_X * ι_div(D) = 0`). -/
@[simp, grind =] theorem pointClass_mul_ofDivisor (D : P) :
    pointClass B * ofDivisor B D = 0 := by ext <;> simp

/-- Two canonical point classes have zero product (`c_X * c_X = 0`). -/
@[simp, grind =] theorem pointClass_mul_pointClass : pointClass B * pointClass B = 0 := by
  ext <;> simp

/-- The square of the canonical point class vanishes (`c_X ^ 2 = 0`). -/
@[simp, grind =] theorem pointClass_sq : (pointClass B) ^ 2 = 0 := by simp [sq]

/-- Every divisor class in `BeauvilleVoisinRing B` has cube zero (`ι_div(D) ^ 3 = 0`). -/
@[simp, grind =] theorem ofDivisor_pow_three (D : P) : (ofDivisor B D) ^ 3 = 0 := by
  rw [pow_succ, sq, ofDivisor_mul_ofDivisor, smul_mul_assoc, pointClass_mul_ofDivisor, smul_zero]

section Functoriality

variable {P₁ P₂ : Type*} [AddCommMonoid P₁] [Module R P₁] [AddCommMonoid P₂] [Module R P₂]
  {B₁ : LinearMap.BilinForm R P₁} {B₂ : LinearMap.BilinForm R P₂}
/-- Functoriality of `BeauvilleVoisinRing` along an intertwining `R`-linear map `f`. -/
def map (f : P₁ →ₗ[R] P₂) (hf : ∀ D D' : P₁, B₂ (f D) (f D') = B₁ D D') :
    BeauvilleVoisinRing B₁ →ₐ[R] BeauvilleVoisinRing B₂ where
  toFun x := ⟨x.deg0, f x.deg1, x.deg2⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [hf]
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  commutes' _ := by ext <;> simp

/-- Definitional unfolding of `BeauvilleVoisinRing.map`. -/
theorem map_def (f : P₁ →ₗ[R] P₂) (hf : ∀ D D' : P₁, B₂ (f D) (f D') = B₁ D D')
    (x : BeauvilleVoisinRing B₁) : map f hf x = ⟨x.deg0, f x.deg1, x.deg2⟩ := rfl

@[simp, grind =] theorem map_deg0 (f : P₁ →ₗ[R] P₂) (hf : ∀ D D' : P₁, B₂ (f D) (f D') = B₁ D D')
    (x : BeauvilleVoisinRing B₁) : (map f hf x).deg0 = x.deg0 := rfl

@[simp, grind =] theorem map_deg1 (f : P₁ →ₗ[R] P₂) (hf : ∀ D D' : P₁, B₂ (f D) (f D') = B₁ D D')
    (x : BeauvilleVoisinRing B₁) : (map f hf x).deg1 = f x.deg1 := rfl

@[simp, grind =] theorem map_deg2 (f : P₁ →ₗ[R] P₂) (hf : ∀ D D' : P₁, B₂ (f D) (f D') = B₁ D D')
    (x : BeauvilleVoisinRing B₁) : (map f hf x).deg2 = x.deg2 := rfl

/-- `BeauvilleVoisinRing.map` preserves the canonical point class `c_X`. -/
@[simp, grind =] theorem map_pointClass (f : P₁ →ₗ[R] P₂)
    (hf : ∀ D D' : P₁, B₂ (f D) (f D') = B₁ D D') :
    map f hf (pointClass B₁) = pointClass B₂ := by ext <;> simp

/-- `BeauvilleVoisinRing.map` preserves the second tangent Chern class `c₂(T_X)`. -/
@[grind =] theorem map_tangentChernTwo (f : P₁ →ₗ[R] P₂)
    (hf : ∀ D D' : P₁, B₂ (f D) (f D') = B₁ D D') :
    map f hf (tangentChernTwo B₁) = tangentChernTwo B₂ := by ext <;> simp

/-- `BeauvilleVoisinRing.map` intertwines the divisor embeddings `ofDivisor`. -/
@[simp, grind =] theorem map_ofDivisor (f : P₁ →ₗ[R] P₂)
    (hf : ∀ D D' : P₁, B₂ (f D) (f D') = B₁ D D') (D : P₁) :
    map f hf (ofDivisor B₁ D) = ofDivisor B₂ (f D) := by ext <;> simp

/-- `BeauvilleVoisinRing.map` preserves the degree-`2` integration trace `∫_X`. -/
@[simp, grind =] theorem degreeTrace_map (f : P₁ →ₗ[R] P₂)
    (hf : ∀ D D' : P₁, B₂ (f D) (f D') = B₁ D D') (x : BeauvilleVoisinRing B₁) :
    degreeTrace B₂ (map f hf x) = degreeTrace B₁ x := rfl

end Functoriality

/-- `BeauvilleVoisinRing.map` sends the identity linear map to `AlgHom.id`. -/
@[simp] theorem map_id :
    map (LinearMap.id : P →ₗ[R] P) (fun _ _ ↦ rfl) = AlgHom.id R (BeauvilleVoisinRing B) := by
  ext <;> rfl

/-- Functoriality of `BeauvilleVoisinRing.map` with respect to composition. -/
theorem map_comp {P₁ P₂ P₃ : Type*} [AddCommMonoid P₁] [Module R P₁] [AddCommMonoid P₂]
    [Module R P₂] [AddCommMonoid P₃] [Module R P₃] {B₁ : LinearMap.BilinForm R P₁}
    {B₂ : LinearMap.BilinForm R P₂} {B₃ : LinearMap.BilinForm R P₃} (g : P₂ →ₗ[R] P₃)
    (hg : ∀ D D' : P₂, B₃ (g D) (g D') = B₂ D D') (f : P₁ →ₗ[R] P₂)
    (hf : ∀ D D' : P₁, B₂ (f D) (f D') = B₁ D D') :
    (map g hg).comp (map f hf) = map (g.comp f) fun D D' ↦ (hg (f D) (f D')).trans (hf D D') := by
  ext <;> rfl

/-- The trace intersection pairing `tracePairing B` is nondegenerate iff `B` is nondegenerate. -/
theorem nondegenerate_tracePairing_iff :
    (tracePairing B).Nondegenerate ↔ B.Nondegenerate := by
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨fun D hD ↦ ?_, fun D hD ↦ ?_⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
  · simpa using congrArg deg1 (hL (ofDivisor B D) fun y ↦ by simp [hD y.deg1])
  · simpa using congrArg deg1 (hR (ofDivisor B D) fun x ↦ by
      change tracePairing B x (ofDivisor B D) = 0; simp [hD x.deg1])
  · have hr : x.deg0 = 0 := by simpa using hx (pointClass B)
    have hs : x.deg2 = 0 := by simpa [hr] using hx 1
    have hD : x.deg1 = 0 := hL x.deg1 fun D' ↦ by simpa [hr, hs] using hx (ofDivisor B D')
    ext <;> simp [hr, hD, hs]
  · have hr : y.deg0 = 0 := by
      have h : tracePairing B (pointClass B) y = 0 := hy (pointClass B); simpa using h
    have hs : y.deg2 = 0 := by
      have h : tracePairing B 1 y = 0 := hy 1; simpa [hr] using h
    have hD : y.deg1 = 0 := hR y.deg1 fun D' ↦ by
      have h : tracePairing B (ofDivisor B D') y = 0 := hy (ofDivisor B D'); simpa [hr, hs] using h
    ext <;> simp [hr, hD, hs]

end Semiring

section Ring

variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  {B : LinearMap.BilinForm R P}
/-- Componentwise negation on `BeauvilleVoisinRing B`. -/
instance instNeg : Neg (BeauvilleVoisinRing B) := ⟨fun x ↦ ⟨-x.deg0, -x.deg1, -x.deg2⟩⟩

/-- Componentwise subtraction on `BeauvilleVoisinRing B`. -/
instance instSub : Sub (BeauvilleVoisinRing B) :=
  ⟨fun x y ↦ ⟨x.deg0 - y.deg0, x.deg1 - y.deg1, x.deg2 - y.deg2⟩⟩

/-- Integer cast `z ↦ (z, 0, 0)` into `BeauvilleVoisinRing B`. -/
instance instIntCast : IntCast (BeauvilleVoisinRing B) := ⟨fun z ↦ ⟨z, 0, 0⟩⟩

@[simp, grind =] theorem neg_deg0 (x : BeauvilleVoisinRing B) : (-x).deg0 = -x.deg0 := rfl

@[simp, grind =] theorem neg_deg1 (x : BeauvilleVoisinRing B) : (-x).deg1 = -x.deg1 := rfl

@[simp, grind =] theorem neg_deg2 (x : BeauvilleVoisinRing B) : (-x).deg2 = -x.deg2 := rfl

@[simp, grind =] theorem sub_deg0 (x y : BeauvilleVoisinRing B) :
    (x - y).deg0 = x.deg0 - y.deg0 := rfl

@[simp, grind =] theorem sub_deg1 (x y : BeauvilleVoisinRing B) :
    (x - y).deg1 = x.deg1 - y.deg1 := rfl

@[simp, grind =] theorem sub_deg2 (x y : BeauvilleVoisinRing B) :
    (x - y).deg2 = x.deg2 - y.deg2 := rfl

@[simp, grind =] theorem intCast_deg0 (z : ℤ) : (z : BeauvilleVoisinRing B).deg0 = z := rfl

@[simp, grind =] theorem intCast_deg1 (z : ℤ) : (z : BeauvilleVoisinRing B).deg1 = 0 := rfl

@[simp, grind =] theorem intCast_deg2 (z : ℤ) : (z : BeauvilleVoisinRing B).deg2 = 0 := rfl

/-- Componentwise additive commutative group structure on `BeauvilleVoisinRing B`. -/
instance instAddCommGroup : AddCommGroup (BeauvilleVoisinRing B) where
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  zsmul n x := ⟨n • x.deg0, n • x.deg1, n • x.deg2⟩
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> simp

/-- Associative unital ring structure on `BeauvilleVoisinRing B`. -/
instance instRing : Ring (BeauvilleVoisinRing B) where
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp [Int.negSucc_eq]

/-- Multiplication in `BeauvilleVoisinRing B` is commutative if and only if `B` is symmetric. -/
theorem mul_comm_iff_isSymm :
    (∀ x y : BeauvilleVoisinRing B, x * y = y * x) ↔ B.IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  refine ⟨fun hcomm D₁ D₂ ↦ ?_, fun hsymm x y ↦ ?_⟩
  · simpa using congrArg deg2 (hcomm (ofDivisor B D₁) (ofDivisor B D₂))
  · exact BeauvilleVoisinRing.ext (mul_comm _ _) (add_comm _ _)
      (by simp only [mul_deg2, hsymm x.deg1 y.deg1]; ring)

/-- Commutative ring structure on `BeauvilleVoisinRing B` induced by symmetry of `B`. -/
@[instance_reducible]
def commRingOfIsSymm (hB : B.IsSymm) : CommRing (BeauvilleVoisinRing B) where
  mul_comm := mul_comm_iff_isSymm.mpr hB

/-- Automatic `CommRing` instance on `BeauvilleVoisinRing B` when `[Fact B.IsSymm]` holds. -/
instance instCommRing [hB : Fact B.IsSymm] : CommRing (BeauvilleVoisinRing B) :=
  commRingOfIsSymm hB.out

/-- The trace intersection pairing `tracePairing B` is symmetric if and only if `B` is symmetric. -/
theorem isSymm_tracePairing_iff : (tracePairing B).IsSymm ↔ B.IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def, LinearMap.BilinForm.isSymm_def]
  refine ⟨fun h D₁ D₂ ↦ by simpa using h (ofDivisor B D₁) (ofDivisor B D₂), fun h x y ↦ ?_⟩
  simp only [tracePairing_apply, h x.deg1 y.deg1]; ring

/-! ### 2. Exponential Chern character, K3 Todd class, and Hirzebruch–Riemann–Roch -/

section ChernMukaiDefs

variable (B)
/-- The line-bundle Chern character `ch(D, k) = 1 + ι_div(D) + k • c_X = ⟨1, D, k⟩`. -/
def lineBundleChern (D : P) (k : R) : BeauvilleVoisinRing B := ⟨1, D, k⟩

/-- Definitional unfolding of `BeauvilleVoisinRing.lineBundleChern`. -/
theorem lineBundleChern_def (D : P) (k : R) : lineBundleChern B D k = ⟨1, D, k⟩ := rfl

/-- The K3 Todd class `td_X = 1 + 2 c_X = ⟨1, 0, 2⟩` in `BeauvilleVoisinRing B`. -/
def toddClass : BeauvilleVoisinRing B := ⟨1, 0, 2⟩

/-- Definitional unfolding of `BeauvilleVoisinRing.toddClass`. -/
theorem toddClass_def : toddClass B = ⟨1, 0, 2⟩ := rfl

/-- The square-root K3 Todd class `√td_X = 1 + c_X = ⟨1, 0, 1⟩` in `BeauvilleVoisinRing B`. -/
def sqrtToddClass : BeauvilleVoisinRing B := ⟨1, 0, 1⟩

/-- Definitional unfolding of `BeauvilleVoisinRing.sqrtToddClass`. -/
theorem sqrtToddClass_def : sqrtToddClass B = ⟨1, 0, 1⟩ := rfl

/-- Mukai vector isomorphism `BV(B) ≃ₗ[R] BV(B)` (`x ↦ x * sqrtToddClass B`). -/
def toMukaiVector : BeauvilleVoisinRing B ≃ₗ[R] BeauvilleVoisinRing B where
  toFun x := x * sqrtToddClass B
  map_add' x y := add_mul x y (sqrtToddClass B)
  map_smul' r x := smul_mul_assoc r x (sqrtToddClass B)
  invFun v := v * ⟨1, 0, -1⟩
  left_inv _ := BeauvilleVoisinRing.ext (by simp [sqrtToddClass]) (by simp [sqrtToddClass]) (by
    simp only [mul_deg2, mul_deg0, mul_deg1, sqrtToddClass, smul_zero, add_zero, map_zero]; ring)
  right_inv _ := BeauvilleVoisinRing.ext (by simp [sqrtToddClass]) (by simp [sqrtToddClass]) (by
    simp only [mul_deg2, mul_deg0, mul_deg1, sqrtToddClass, smul_zero, add_zero, map_zero]; ring)

/-- Definitional unfolding of `BeauvilleVoisinRing.toMukaiVector`. -/
theorem toMukaiVector_def (x : BeauvilleVoisinRing B) :
    toMukaiVector B x = x * sqrtToddClass B := rfl

/-- The dual involution `(r, D, s) ↦ (r, -D, s)` on `BeauvilleVoisinRing B`. -/
def dualInvolution : BeauvilleVoisinRing B ≃ₗ[R] BeauvilleVoisinRing B where
  toFun x := ⟨x.deg0, -x.deg1, x.deg2⟩
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp
  invFun x := ⟨x.deg0, -x.deg1, x.deg2⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp

/-- Definitional unfolding of `BeauvilleVoisinRing.dualInvolution`. -/
theorem dualInvolution_def (x : BeauvilleVoisinRing B) :
    dualInvolution B x = ⟨x.deg0, -x.deg1, x.deg2⟩ := rfl

/-- The Hirzebruch–Riemann–Roch Euler characteristic `χ(x) = ∫_X (x * td_X)`. -/
def eulerChar (x : BeauvilleVoisinRing B) : R := degreeTrace B (x * toddClass B)

/-- Definitional unfolding of `BeauvilleVoisinRing.eulerChar`. -/
theorem eulerChar_def (x : BeauvilleVoisinRing B) :
    eulerChar B x = degreeTrace B (x * toddClass B) := rfl

/-- Mukai's Riemann–Roch Euler pairing `χ(x, y) = ∫_X (x^∨ * y * td_X)`. -/
def riemannRochPairing (x y : BeauvilleVoisinRing B) : R :=
  degreeTrace B (dualInvolution B x * y * toddClass B)

/-- Definitional unfolding of `BeauvilleVoisinRing.riemannRochPairing`. -/
theorem riemannRochPairing_def (x y : BeauvilleVoisinRing B) :
    riemannRochPairing B x y = degreeTrace B (dualInvolution B x * y * toddClass B) := rfl

end ChernMukaiDefs

@[simp, grind =] theorem lineBundleChern_deg0 (D : P) (k : R) : (lineBundleChern B D k).deg0 = 1 :=
  rfl

@[simp, grind =] theorem lineBundleChern_deg1 (D : P) (k : R) : (lineBundleChern B D k).deg1 = D :=
  rfl

@[simp, grind =] theorem lineBundleChern_deg2 (D : P) (k : R) : (lineBundleChern B D k).deg2 = k :=
  rfl

/-- The trivial line-bundle Chern character `ch(0, 0)` equals `1`. -/
@[simp, grind =] theorem lineBundleChern_zero : lineBundleChern B 0 0 = 1 := rfl

@[simp, grind =] theorem toddClass_deg0 : (toddClass B).deg0 = 1 := rfl

@[simp, grind =] theorem toddClass_deg1 : (toddClass B).deg1 = 0 := rfl

@[simp, grind =] theorem toddClass_deg2 : (toddClass B).deg2 = 2 := rfl

@[simp, grind =] theorem sqrtToddClass_deg0 : (sqrtToddClass B).deg0 = 1 := rfl

@[simp, grind =] theorem sqrtToddClass_deg1 : (sqrtToddClass B).deg1 = 0 := rfl

@[simp, grind =] theorem sqrtToddClass_deg2 : (sqrtToddClass B).deg2 = 1 := rfl

/-- Expansion `ch(D, k) = 1 + ι_div(D) + k • c_X` of a line-bundle Chern character. -/
theorem lineBundleChern_eq_one_add_ofDivisor_add_smul_pointClass (D : P) (k : R) :
    lineBundleChern B D k = 1 + ofDivisor B D + k • pointClass B := by ext <;> simp

/-- Expansion `td_X = 1 + 2 • c_X` of the K3 Todd class. -/
theorem toddClass_eq_one_add_two_smul_pointClass :
    toddClass B = 1 + (2 : R) • pointClass B := by ext <;> simp

/-- Expansion `√td_X = 1 + c_X` of the square-root K3 Todd class. -/
theorem sqrtToddClass_eq_one_add_pointClass :
    sqrtToddClass B = 1 + pointClass B := by ext <;> simp

/-- Multiplicative identity `sqrtToddClass B * sqrtToddClass B = toddClass B`. -/
@[simp, grind =] theorem sqrtToddClass_sq :
    sqrtToddClass B * sqrtToddClass B = toddClass B :=
  BeauvilleVoisinRing.ext (by simp) (by simp) (by
    simp only [mul_deg2, sqrtToddClass_deg0, sqrtToddClass_deg1, sqrtToddClass_deg2, map_zero,
      toddClass_deg2]; ring)

/-- Exponential power form `(√td_X)^2 = td_X`. -/
@[simp, grind =] theorem sqrtToddClass_pow_two : (sqrtToddClass B) ^ 2 = toddClass B := by
  rw [sq, sqrtToddClass_sq]

/-- Explicit unit structure on `sqrtToddClass B` with inverse `⟨1, 0, -1⟩`. -/
def sqrtToddClassUnit (B : LinearMap.BilinForm R P) : (BeauvilleVoisinRing B)ˣ :=
  ⟨sqrtToddClass B, ⟨1, 0, -1⟩, by ext <;> simp, by ext <;> simp⟩

@[simp, grind =] theorem val_sqrtToddClassUnit :
    (sqrtToddClassUnit B : BeauvilleVoisinRing B) = sqrtToddClass B := rfl

@[simp, grind =] theorem val_inv_sqrtToddClassUnit :
    (↑(sqrtToddClassUnit B)⁻¹ : BeauvilleVoisinRing B) = ⟨1, 0, -1⟩ := rfl

/-- `sqrtToddClass B` is a unit in `BeauvilleVoisinRing B`. -/
theorem isUnit_sqrtToddClass : IsUnit (sqrtToddClass B) := (sqrtToddClassUnit B).isUnit

/-- Explicit unit structure on `toddClass B` with inverse `⟨1, 0, -2⟩`. -/
def toddClassUnit (B : LinearMap.BilinForm R P) : (BeauvilleVoisinRing B)ˣ :=
  ⟨toddClass B, ⟨1, 0, -2⟩, by ext <;> simp, by ext <;> simp⟩

@[simp, grind =] theorem val_toddClassUnit :
    (toddClassUnit B : BeauvilleVoisinRing B) = toddClass B := rfl

@[simp, grind =] theorem val_inv_toddClassUnit :
    (↑(toddClassUnit B)⁻¹ : BeauvilleVoisinRing B) = ⟨1, 0, -2⟩ := rfl

/-- `toddClass B` is a unit in `BeauvilleVoisinRing B`. -/
theorem isUnit_toddClass : IsUnit (toddClass B) := (toddClassUnit B).isUnit

@[simp, grind =] theorem toMukaiVector_deg0 (x : BeauvilleVoisinRing B) :
    (toMukaiVector B x).deg0 = x.deg0 := by simp [toMukaiVector_def]

@[simp, grind =] theorem toMukaiVector_deg1 (x : BeauvilleVoisinRing B) :
    (toMukaiVector B x).deg1 = x.deg1 := by simp [toMukaiVector_def]

@[simp, grind =] theorem toMukaiVector_deg2 (x : BeauvilleVoisinRing B) :
    (toMukaiVector B x).deg2 = x.deg2 + x.deg0 := by
  simp only [toMukaiVector_def, mul_deg2, sqrtToddClass_deg0, sqrtToddClass_deg1,
    sqrtToddClass_deg2, map_zero]; ring

@[simp, grind =] theorem toMukaiVector_symm_apply (v : BeauvilleVoisinRing B) :
    (toMukaiVector B).symm v = v * ⟨1, 0, -1⟩ := rfl

/-- Degree-`0` component of `(toMukaiVector B).symm v`. -/
@[grind =] theorem toMukaiVector_symm_deg0 (v : BeauvilleVoisinRing B) :
    ((toMukaiVector B).symm v).deg0 = v.deg0 := by simp [toMukaiVector_symm_apply]

/-- Degree-`1` component of `(toMukaiVector B).symm v`. -/
@[grind =] theorem toMukaiVector_symm_deg1 (v : BeauvilleVoisinRing B) :
    ((toMukaiVector B).symm v).deg1 = v.deg1 := by simp [toMukaiVector_symm_apply]

/-- Degree-`2` component of `(toMukaiVector B).symm v`, shifting by `-v.deg0`. -/
@[grind =] theorem toMukaiVector_symm_deg2 (v : BeauvilleVoisinRing B) :
    ((toMukaiVector B).symm v).deg2 = v.deg2 - v.deg0 := by
  simp only [toMukaiVector_symm_apply, mul_deg2, map_zero]; ring

/-- The Mukai vector of `1` is the square-root Todd class `√td_X`. -/
@[simp, grind =] theorem toMukaiVector_one : toMukaiVector B 1 = sqrtToddClass B := by
  simp [toMukaiVector_def]

/-- The Mukai vector of a line-bundle Chern character `ch(D, k)` is `⟨1, D, k + 1⟩`. -/
@[simp, grind =] theorem toMukaiVector_lineBundleChern (D : P) (k : R) :
    toMukaiVector B (lineBundleChern B D k) = ⟨1, D, k + 1⟩ := by ext <;> simp

@[simp, grind =] theorem dualInvolution_deg0 (x : BeauvilleVoisinRing B) :
    (dualInvolution B x).deg0 = x.deg0 := rfl

@[simp, grind =] theorem dualInvolution_deg1 (x : BeauvilleVoisinRing B) :
    (dualInvolution B x).deg1 = -x.deg1 := rfl

@[simp, grind =] theorem dualInvolution_deg2 (x : BeauvilleVoisinRing B) :
    (dualInvolution B x).deg2 = x.deg2 := rfl

/-- The inverse of `dualInvolution B` is itself. -/
@[simp, grind =] theorem dualInvolution_symm : (dualInvolution B).symm = dualInvolution B := rfl

/-- `dualInvolution B` is an involution on `BeauvilleVoisinRing B`. -/
@[simp, grind =] theorem dualInvolution_involutive (x : BeauvilleVoisinRing B) :
    dualInvolution B (dualInvolution B x) = x := by ext <;> simp

/-- `dualInvolution B` fixes the multiplicative identity `1`. -/
@[simp, grind =] theorem dualInvolution_one : dualInvolution B 1 = 1 := by ext <;> simp

/-- `dualInvolution B` sends `ch(D, k)` to `ch(-D, k)`. -/
@[simp, grind =] theorem dualInvolution_lineBundleChern (D : P) (k : R) :
    dualInvolution B (lineBundleChern B D k) = lineBundleChern B (-D) k := rfl

/-- `dualInvolution B` is multiplicative on `BeauvilleVoisinRing B`. -/
@[simp, grind =] theorem dualInvolution_mul (x y : BeauvilleVoisinRing B) :
    dualInvolution B (x * y) = dualInvolution B x * dualInvolution B y := by
  ext <;> simp [neg_add_rev, add_comm]

/-- Self-inverse `R`-algebra equivalence `(r, D, s) ↦ (r, -D, s)` (valid for any bilinear `B`). -/
def dualInvolutionAlgEquiv (B : LinearMap.BilinForm R P) :
    BeauvilleVoisinRing B ≃ₐ[R] BeauvilleVoisinRing B where
  toFun := dualInvolution B
  invFun := dualInvolution B
  left_inv := dualInvolution_involutive
  right_inv := dualInvolution_involutive
  map_mul' := dualInvolution_mul
  map_add' := (dualInvolution B).map_add
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem dualInvolutionAlgEquiv_apply (x : BeauvilleVoisinRing B) :
    dualInvolutionAlgEquiv B x = dualInvolution B x := rfl

@[simp, grind =] theorem dualInvolutionAlgEquiv_symm :
    (dualInvolutionAlgEquiv B).symm = dualInvolutionAlgEquiv B := rfl

/-- Exponential product law `ch(D₁, k₁) * ch(D₂, k₂) = ch(D₁ + D₂, k₁ + k₂ + B(D₁, D₂))`. -/
@[simp, grind =] theorem lineBundleChern_mul (D₁ D₂ : P) (k₁ k₂ : R) :
    lineBundleChern B D₁ k₁ * lineBundleChern B D₂ k₂ =
      lineBundleChern B (D₁ + D₂) (k₁ + k₂ + B D₁ D₂) :=
  BeauvilleVoisinRing.ext (by simp) (by simp [add_comm]) (by
    simp only [mul_deg2, lineBundleChern_deg0, lineBundleChern_deg1, lineBundleChern_deg2]; ring)

/-- When `B D D = 2 * k`, `ch(-D, k)` is the multiplicative inverse of `ch(D, k)`. -/
theorem lineBundleChern_mul_neg {D : P} {k : R} (hD : B D D = 2 * k) :
    lineBundleChern B D k * lineBundleChern B (-D) k = 1 := by
  rw [lineBundleChern_mul, add_neg_cancel, map_neg, hD]
  exact BeauvilleVoisinRing.ext rfl rfl (by simp only [lineBundleChern_deg2, one_deg2]; ring)

/-- Hirzebruch–Riemann–Roch formula on `BeauvilleVoisinRing B`: `χ(x) = 2 * x.deg0 + x.deg2`. -/
@[simp, grind =] theorem eulerChar_apply (x : BeauvilleVoisinRing B) :
    eulerChar B x = 2 * x.deg0 + x.deg2 := by
  simp only [eulerChar_def, degreeTrace_apply, mul_deg2, toddClass_deg0, toddClass_deg1,
    toddClass_deg2, map_zero]; ring

/-- The Euler characteristic of `1 ∈ BV(B)` is `χ(1) = 2`. -/
@[grind =] theorem eulerChar_one : eulerChar B 1 = 2 := by simp

/-- Hirzebruch–Riemann–Roch for a line-bundle Chern character: `χ(ch(D, k)) = k + 2`. -/
@[grind =] theorem eulerChar_lineBundleChern (D : P) (k : R) :
    eulerChar B (lineBundleChern B D k) = k + 2 := by
  simp only [eulerChar_apply, lineBundleChern_deg0, lineBundleChern_deg2]; ring

/-- Mukai's isometric identity `χ(x, y) = -(B(v(x)₁, v(y)₁) - v(x)₀ v(y)₂ - v(x)₂ v(y)₀)`. -/
theorem riemannRochPairing_eq_neg_mukai (x y : BeauvilleVoisinRing B) :
    riemannRochPairing B x y =
      -((B (toMukaiVector B x).deg1 (toMukaiVector B y).deg1) -
        (toMukaiVector B x).deg0 * (toMukaiVector B y).deg2 -
        (toMukaiVector B x).deg2 * (toMukaiVector B y).deg0) := by
  simp only [riemannRochPairing_def, degreeTrace_apply, mul_deg2, mul_deg0, mul_deg1,
    dualInvolution_deg0, dualInvolution_deg1, dualInvolution_deg2, toddClass_deg0,
    toddClass_deg1, toddClass_deg2, toMukaiVector_deg0, toMukaiVector_deg1,
    toMukaiVector_deg2, map_zero, LinearMap.map_neg₂]; ring

/-- Expanded Mukai Euler-form expression `χ(x, y) = v(x)₀ v(y)₂ + v(x)₂ v(y)₀ - B(v(x)₁, v(y)₁)`. -/
theorem riemannRochPairing_eq_mukai_euler (x y : BeauvilleVoisinRing B) :
    riemannRochPairing B x y =
      (toMukaiVector B x).deg0 * (toMukaiVector B y).deg2 +
        (toMukaiVector B x).deg2 * (toMukaiVector B y).deg0 -
        B (toMukaiVector B x).deg1 (toMukaiVector B y).deg1 := by
  rw [riemannRochPairing_eq_neg_mukai]; ring

end Ring

end BeauvilleVoisinRing

/-! ### 3. The Yau–Zaslow generating series and divisor-sum recursion -/

/-- The sum-of-divisors arithmetic function `σ₁(n) = ∑_{d ∣ n} d` on `ℕ`. -/
def divisorSumOne (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- Definitional unfolding of `divisorSumOne`. -/
theorem divisorSumOne_def (n : ℕ) : divisorSumOne n = ∑ d ∈ n.divisors, d := rfl

/-- The divisor sum of `0` is `0`. -/
@[simp, grind =] theorem divisorSumOne_zero : divisorSumOne 0 = 0 := by simp [divisorSumOne]

/-- The divisor sum of `1` is `1`. -/
@[simp, grind =] theorem divisorSumOne_one : divisorSumOne 1 = 1 := by decide

/-- The divisor sum of `2` is `3`. -/
theorem divisorSumOne_two : divisorSumOne 2 = 3 := by decide

/-- The divisor sum of `3` is `4`. -/
theorem divisorSumOne_three : divisorSumOne 3 = 4 := by decide

/-- The divisor sum of `4` is `7`. -/
theorem divisorSumOne_four : divisorSumOne 4 = 7 := by decide

/-- Every nonzero natural number `n` satisfies `n ≤ σ₁(n)`. -/
theorem le_divisorSumOne {n : ℕ} (hn : n ≠ 0) : n ≤ divisorSumOne n :=
  Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self n hn)

/-- Every positive natural number `n` has positive divisor sum `0 < σ₁(n)`. -/
theorem divisorSumOne_pos {n : ℕ} (hn : 0 < n) : 0 < divisorSumOne n :=
  lt_of_lt_of_le hn (le_divisorSumOne hn.ne')

/-- Göttsche–Yau–Zaslow rational sequence `N_c : ℕ → ℚ` of `∏_{m ≥ 1} (1 - q^m)^{-c}`. -/
def yauZaslowRat (c : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      (c / (n + 1 : ℚ)) * (Finset.range (n + 1)).attach.sum fun j ↦
        have : n - j.val < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n j.val)
        (divisorSumOne (j.val + 1) : ℚ) * yauZaslowRat c (n - j.val)

/-- Base value `yauZaslowRat c 0 = 1`. -/
@[simp, grind =] theorem yauZaslowRat_zero (c : ℚ) : yauZaslowRat c 0 = 1 := by rw [yauZaslowRat]

/-- Recursive divisor-sum formula for `yauZaslowRat c (n + 1)` over `Finset.Icc 1 (n + 1)`. -/
theorem yauZaslowRat_succ (c : ℚ) (n : ℕ) :
    yauZaslowRat c (n + 1) = (c / (n + 1 : ℚ)) *
      ∑ k ∈ Icc 1 (n + 1), (divisorSumOne k : ℚ) * yauZaslowRat c (n + 1 - k) := by
  conv_lhs => rw [yauZaslowRat]
  congr 1; rw [Finset.sum_attach (Finset.range (n + 1))
    (fun j ↦ (divisorSumOne (j + 1) : ℚ) * yauZaslowRat c (n - j))]
  exact Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ by rw [mem_range] at hj; rw [mem_Icc]; omega)
    (fun _ _ _ _ _ ↦ by omega)
    (fun k hk ↦ ⟨k - 1, mem_range.mpr (by rw [mem_Icc] at hk; omega),
      by rw [mem_Icc] at hk; omega⟩)
    (fun _ _ ↦ by rw [Nat.succ_sub_succ_eq_sub])

/-- Exact recursion `(n + 1) * N_c(n + 1) = c * ∑_{k=1}^{n+1} σ₁(k) N_c(n + 1 - k)`. -/
theorem mul_yauZaslowRat_succ (c : ℚ) (n : ℕ) :
    (n + 1 : ℚ) * yauZaslowRat c (n + 1) =
      c * ∑ k ∈ Icc 1 (n + 1), (divisorSumOne k : ℚ) * yauZaslowRat c (n + 1 - k) := by
  rw [yauZaslowRat_succ, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]

/-- At parameter `c = 0`, all positive-index Göttsche–Yau–Zaslow coefficients vanish. -/
@[simp, grind =] theorem yauZaslowRat_zero_succ (n : ℕ) : yauZaslowRat 0 (n + 1) = 0 := by
  rw [yauZaslowRat_succ, zero_div, zero_mul]

/-- Closed-form evaluation `N_c(1) = c`. -/
@[simp, grind =] theorem yauZaslowRat_one (c : ℚ) : yauZaslowRat c 1 = c := by
  rw [yauZaslowRat_succ, Finset.Icc_self, Finset.sum_singleton]; simp

/-- Closed-form evaluation `N_c(2) = c * (c + 3) / 2`. -/
theorem yauZaslowRat_two (c : ℚ) : yauZaslowRat c 2 = c * (c + 3) / 2 := by
  rw [yauZaslowRat_succ, show Icc 1 2 = {1, 2} by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    divisorSumOne_one, divisorSumOne_two, Nat.cast_one]; norm_num; ring

/-- Whenever `0 < c`, every Göttsche–Yau–Zaslow coefficient `N_c(n)` is strictly positive. -/
theorem yauZaslowRat_pos {c : ℚ} (hc : 0 < c) : ∀ n : ℕ, 0 < yauZaslowRat c n
  | 0 => by simp
  | n + 1 => by
      rw [yauZaslowRat_succ]
      refine mul_pos (div_pos hc (by positivity))
        (Finset.sum_pos (fun k hk ↦ ?_) ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
      have hk1 : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hk).1
      have _hsub : n + 1 - k < n + 1 := Nat.sub_lt (Nat.succ_pos n) hk1
      exact mul_pos (Nat.cast_pos.mpr (divisorSumOne_pos hk1))
        (yauZaslowRat_pos hc (n + 1 - k))

/-- Whenever `0 ≤ c`, every Göttsche–Yau–Zaslow coefficient `N_c(n)` is nonnegative. -/
theorem yauZaslowRat_nonneg {c : ℚ} (hc : 0 ≤ c) (n : ℕ) : 0 ≤ yauZaslowRat c n := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · rcases n with _ | n <;> simp
  · exact (yauZaslowRat_pos hpos n).le

private lemma sum_range_reflect_mul (A B : ℕ → ℚ) (m : ℕ) :
    ∑ j ∈ range (m + 1), B j * A (m - j) = ∑ i ∈ range (m + 1), A i * B (m - i) :=
  Finset.sum_bij (fun j _ ↦ m - j)
    (fun j hj ↦ by rw [mem_range] at hj ⊢; omega)
    (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [mem_range] at hj₁ hj₂; omega)
    (fun i hi ↦ ⟨m - i, mem_range.mpr (by rw [mem_range] at hi; omega),
      by rw [mem_range] at hi; omega⟩)
    (fun j hj ↦ by rw [mem_range] at hj; rw [show m - (m - j) = j by omega, mul_comm])

private lemma sum_sigma_shift (g : ℕ → ℚ) (c : ℚ) (n : ℕ) :
    ∑ i ∈ range (n + 2), ((i : ℚ) * yauZaslowRat c i) * g (n + 1 - i) =
      c * ∑ k ∈ Icc 1 (n + 1), (divisorSumOne k : ℚ) *
        ∑ i ∈ range (n + 1 - k + 1), yauZaslowRat c i * g (n + 1 - k - i) := by
  rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
  have h1 :
      ∑ j ∈ range (n + 1), (((j + 1 : ℕ) : ℚ) * yauZaslowRat c (j + 1)) * g (n + 1 - (j + 1)) =
      c * ∑ j ∈ range (n + 1), ∑ k ∈ Icc 1 (n + 1),
        if k ≤ j + 1 then (divisorSumOne k : ℚ) * (yauZaslowRat c (j + 1 - k) * g (n - j))
        else (0 : ℚ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [mem_range] at hj
    have hsub : Icc 1 (j + 1) = (Icc 1 (n + 1)).filter (fun k ↦ k ≤ j + 1) := by
      ext k; simp only [mem_Icc, mem_filter]; omega
    rw [show ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 by push_cast; ring, mul_yauZaslowRat_succ c j,
      Nat.succ_sub_succ_eq_sub, mul_assoc, Finset.sum_mul, hsub, Finset.sum_filter
        (fun k ↦ k ≤ j + 1)
        (fun k ↦ ((divisorSumOne k : ℚ) * yauZaslowRat c (j + 1 - k)) * g (n - j))
        (s := Icc 1 (n + 1)), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [h1]; congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mem_Icc] at hk
  rw [Finset.mul_sum, (Finset.sum_filter (fun j ↦ k ≤ j + 1)
    (fun j ↦ (divisorSumOne k : ℚ) * (yauZaslowRat c (j + 1 - k) * g (n - j)))
    (s := range (n + 1))).symm]
  exact Finset.sum_bij (fun j _ ↦ j + 1 - k)
    (fun j hj ↦ by simp only [mem_filter, mem_range] at hj ⊢; omega)
    (fun j₁ hj₁ j₂ hj₂ _ ↦ by simp only [mem_filter, mem_range] at hj₁ hj₂; omega)
    (fun i hi ↦ ⟨i + k - 1, mem_filter.mpr
      ⟨mem_range.mpr (by rw [mem_range] at hi; omega), by omega⟩, by omega⟩)
    (fun j hj ↦ by
      simp only [mem_filter, mem_range] at hj; rw [show n + 1 - k - (j + 1 - k) = n - j by omega])

/-- Cauchy-product convolution identity `N_{a + b}(m) = ∑_{i=0}^m N_a(i) N_b(m - i)`. -/
theorem yauZaslowRat_add (a b : ℚ) :
    ∀ m : ℕ, yauZaslowRat (a + b) m =
      ∑ i ∈ range (m + 1), yauZaslowRat a i * yauZaslowRat b (m - i) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | n; · simp
    refine mul_left_cancel₀ (by positivity : (n + 1 : ℚ) ≠ 0) ?_
    rw [mul_yauZaslowRat_succ]
    have hlhs :
        (a + b) * ∑ k ∈ Icc 1 (n + 1), (divisorSumOne k : ℚ) * yauZaslowRat (a + b) (n + 1 - k) =
          (a + b) * ∑ k ∈ Icc 1 (n + 1), (divisorSumOne k : ℚ) *
            ∑ i ∈ range (n + 1 - k + 1), yauZaslowRat a i * yauZaslowRat b (n + 1 - k - i) := by
      congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [ih (n + 1 - k) (by rw [mem_Icc] at hk; omega)]
    have hrhs :
        (n + 1 : ℚ) * ∑ i ∈ range (n + 2), yauZaslowRat a i * yauZaslowRat b (n + 1 - i) =
          (∑ i ∈ range (n + 2), ((i : ℚ) * yauZaslowRat a i) * yauZaslowRat b (n + 1 - i)) +
            (∑ j ∈ range (n + 2), ((j : ℚ) * yauZaslowRat b j) * yauZaslowRat a (n + 1 - j)) := by
      rw [sum_range_reflect_mul (yauZaslowRat a) (fun j ↦ (j : ℚ) * yauZaslowRat b j) (n + 1),
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [mem_range] at hi; rw [Nat.cast_sub (by omega : i ≤ n + 1)]; push_cast; ring
    rw [hlhs, hrhs, sum_sigma_shift (yauZaslowRat b) a n, sum_sigma_shift (yauZaslowRat a) b n]
    have hcomm :
        ∑ k ∈ Icc 1 (n + 1), (divisorSumOne k : ℚ) *
            ∑ j ∈ range (n + 1 - k + 1), yauZaslowRat b j * yauZaslowRat a (n + 1 - k - j) =
          ∑ k ∈ Icc 1 (n + 1), (divisorSumOne k : ℚ) *
            ∑ i ∈ range (n + 1 - k + 1), yauZaslowRat a i * yauZaslowRat b (n + 1 - k - i) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [sum_range_reflect_mul]
    rw [hcomm, ← add_mul]

private def partitionCountGeEquiv {n d j : ℕ} (hd : 1 ≤ d) (hjn : j * d ≤ n) :
    {p : n.Partition // j ≤ p.parts.count d} ≃ (n - j * d).Partition where
  toFun p :=
    ⟨p.val.parts - Multiset.replicate j d,
      fun hi ↦ p.val.parts_pos (Multiset.subset_of_le (Multiset.sub_le_self _ _) hi), by
        have hs := congrArg Multiset.sum
          (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp p.property))
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.val.parts_sum] at hs; omega⟩
  invFun q :=
    ⟨⟨q.parts + Multiset.replicate j d, fun hi ↦ by
        rcases Multiset.mem_add.mp hi with hq | hr
        · exact q.parts_pos hq
        · rw [(Multiset.mem_replicate.mp hr).2]; omega, by
        rw [Multiset.sum_add, q.parts_sum, Multiset.sum_replicate, smul_eq_mul]; omega⟩,
      by rw [Multiset.count_add, Multiset.count_replicate_self]; omega⟩
  left_inv p := by
    ext1; ext1; exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp p.property)
  right_inv _ := by ext1; exact Multiset.add_sub_cancel_right

private lemma mul_card_partition_succ (n : ℕ) :
    (n + 1) * Fintype.card (Nat.Partition (n + 1)) =
      ∑ k ∈ Icc 1 (n + 1), divisorSumOne k * Fintype.card (Nat.Partition (n + 1 - k)) := by
  have h1 : (n + 1) * Fintype.card (Nat.Partition (n + 1)) =
      ∑ p : Nat.Partition (n + 1), p.parts.sum := by simp [Nat.Partition.parts_sum, mul_comm]
  have h2 : ∀ p : Nat.Partition (n + 1),
      p.parts.sum = ∑ d ∈ Icc 1 (n + 1), p.parts.count d * d := fun p ↦ by
    rw [Finset.sum_multiset_count]
    refine Finset.sum_subset (fun x hx ↦ ?_) (fun x _ hnot ↦ ?_)
    · rw [Multiset.mem_toFinset] at hx
      exact mem_Icc.mpr ⟨p.parts_pos hx, p.parts_sum ▸ Multiset.le_sum_of_mem hx⟩
    · rw [Multiset.mem_toFinset] at hnot; simp [Multiset.count_eq_zero.mpr hnot]
  rw [h1, Finset.sum_congr rfl fun p _ ↦ h2 p, Finset.sum_comm]
  have h3 : ∀ d ∈ Icc 1 (n + 1), (∑ p : Nat.Partition (n + 1), p.parts.count d * d) =
      ∑ j ∈ Icc 1 (n + 1),
        if j * d ≤ n + 1 then d * Fintype.card (Nat.Partition (n + 1 - j * d)) else 0 := by
    intro d hd; rw [mem_Icc] at hd
    have hcs : ∀ p : Nat.Partition (n + 1),
        p.parts.count d * d = ∑ j ∈ Icc 1 (n + 1), if j ≤ p.parts.count d then d else 0 :=
      fun p ↦ by
      have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel
        (Multiset.le_count_iff_replicate_le.mp (le_rfl : p.parts.count d ≤ _)))
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hadd
      have hle_sum : p.parts.count d * d ≤ n + 1 := by omega
      have hc_le : p.parts.count d ≤ n + 1 := by nlinarith
      have hfilt : (Icc 1 (n + 1)).filter (· ≤ p.parts.count d) = Icc 1 (p.parts.count d) := by
        ext j; simp only [mem_filter, mem_Icc]; omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc]; simp
    rw [Finset.sum_congr rfl fun p _ ↦ hcs p, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjd : j * d ≤ n + 1
    · simp only [hjd, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]; congr 1
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ by simp).trans
        (partitionCountGeEquiv hd.1 hjd))
    · simp only [hjd, ↓reduceIte]; refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hnot : ¬ j ≤ p.parts.count d := fun hle ↦ hjd <| by
        have hadd := congrArg Multiset.sum
          (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp hle))
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hadd; omega
      simp [hnot]
  have hanti : ∀ k ∈ Icc 1 (n + 1),
      divisorSumOne k * Fintype.card (Nat.Partition (n + 1 - k)) =
        ∑ d ∈ Icc 1 (n + 1), ∑ j ∈ Icc 1 (n + 1),
          if k = j * d then d * Fintype.card (Nat.Partition (n + 1 - k)) else 0 := by
    intro k hk; rw [mem_Icc] at hk; rw [divisorSumOne_def, Finset.sum_mul]
    have hdiv_eq : (Icc 1 (n + 1)).filter (· ∈ k.divisors) = k.divisors := by
      ext d; simp only [mem_filter, mem_Icc, and_iff_right_iff_imp]
      exact fun hd ↦ ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans hk.2⟩
    rw [← hdiv_eq, Finset.sum_filter]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [mem_Icc] at hd
    by_cases hdiv : d ∈ k.divisors
    · simp only [hdiv, ↓reduceIte]; obtain ⟨j₀, hj₀⟩ := Nat.dvd_of_mem_divisors hdiv
      have hj₀_eq : k = j₀ * d := by linarith
      have hj₀_mem : j₀ ∈ Icc 1 (n + 1) := mem_Icc.mpr
        ⟨by rcases eq_or_ne j₀ 0 with rfl | _; · simp at hj₀_eq; omega
            · omega, by nlinarith⟩
      symm; rw [Finset.sum_eq_single j₀ (fun j _ hjne ↦ ?_) (fun hnot ↦ absurd hj₀_mem hnot)]
      · simp [hj₀_eq]
      · have hne : k ≠ j * d := fun h ↦ hjne (by nlinarith); simp [hne]
    · simp only [hdiv, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : k ≠ j * d := fun heq ↦ hdiv (Nat.mem_divisors.mpr ⟨⟨j, by linarith⟩, by omega⟩)
      simp [hne]
  rw [Finset.sum_congr rfl h3, Finset.sum_congr rfl hanti]
  trans ∑ d ∈ Icc 1 (n + 1), ∑ k ∈ Icc 1 (n + 1), ∑ j ∈ Icc 1 (n + 1),
      if k = j * d then d * Fintype.card (Nat.Partition (n + 1 - k)) else 0
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_Icc] at hd hj
    by_cases hjd : j * d ≤ n + 1
    · simp only [hjd, ↓reduceIte, Finset.sum_ite_eq', mem_Icc.mpr ⟨Nat.mul_pos hj.1 hd.1, hjd⟩]
    · simp only [hjd, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ j * d := fun heq ↦ hjd (heq ▸ (mem_Icc.mp hk).2); simp [hne]
  · exact Finset.sum_comm

private lemma yauZaslowRat_one_param_eq_card_partition :
    ∀ n : ℕ, yauZaslowRat 1 n = Fintype.card (Nat.Partition n) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m; · simp
    refine mul_left_cancel₀ (by positivity : (m + 1 : ℚ) ≠ 0) ?_
    have hnat : (m + 1 : ℚ) * (Fintype.card (Nat.Partition (m + 1)) : ℚ) =
        ∑ k ∈ Icc 1 (m + 1),
          (divisorSumOne k : ℚ) * (Fintype.card (Nat.Partition (m + 1 - k)) : ℚ) := by
      exact_mod_cast mul_card_partition_succ m
    rw [mul_yauZaslowRat_succ, one_mul, hnat]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [ih (m + 1 - k) (by rw [mem_Icc] at hk; omega)]

private lemma yauZaslowRat_one_param_succ_lt (n : ℕ) :
    yauZaslowRat 1 (n + 1) < yauZaslowRat 1 (n + 2) := by
  rw [yauZaslowRat_one_param_eq_card_partition, yauZaslowRat_one_param_eq_card_partition]
  exact_mod_cast (by
    let e := (Nat.Partition.partitionWithPartEquiv (n := n + 2) (a := 1) le_rfl (by omega)).symm
    have hcard : Fintype.card (Nat.Partition (n + 1)) =
        Fintype.card {p : Nat.Partition (n + 2) // 1 ∈ p.parts} := Fintype.card_congr e
    rw [hcard]; refine Fintype.card_subtype_lt (x := Nat.Partition.indiscrete (n + 2)) ?_
    rw [Nat.Partition.indiscrete_parts (by omega), Multiset.mem_singleton]; omega :
    Fintype.card (Nat.Partition (n + 1)) < Fintype.card (Nat.Partition (n + 2)))

private lemma yauZaslowRat_one_param_le_succ : ∀ n : ℕ, yauZaslowRat 1 n ≤ yauZaslowRat 1 (n + 1)
  | 0 => by simp
  | m + 1 => (yauZaslowRat_one_param_succ_lt m).le

/-- Whenever `1 ≤ c`, the sequence `N_c` is nondecreasing (`N_c(n) ≤ N_c(n + 1)`). -/
theorem yauZaslowRat_le_succ_of_one_le {c : ℚ} (hc : 1 ≤ c) (n : ℕ) :
    yauZaslowRat c n ≤ yauZaslowRat c (n + 1) := by
  rw [show c = 1 + (c - 1) by ring, yauZaslowRat_add 1 (c - 1) n,
    yauZaslowRat_add 1 (c - 1) (n + 1),
    Finset.sum_range_succ' (fun i ↦ yauZaslowRat 1 i * yauZaslowRat (c - 1) (n + 1 - i))]
  have h0 : 0 ≤ yauZaslowRat 1 0 * yauZaslowRat (c - 1) (n + 1 - 0) :=
    mul_nonneg (by simp) (yauZaslowRat_nonneg (sub_nonneg.mpr hc) _)
  have hle : ∑ i ∈ range (n + 1), yauZaslowRat 1 i * yauZaslowRat (c - 1) (n - i) ≤
      ∑ i ∈ range (n + 1), yauZaslowRat 1 (i + 1) * yauZaslowRat (c - 1) (n + 1 - (i + 1)) :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [Nat.succ_sub_succ_eq_sub]
      exact mul_le_mul_of_nonneg_right (yauZaslowRat_one_param_le_succ i)
        (yauZaslowRat_nonneg (sub_nonneg.mpr hc) _)
  linarith

/-- Whenever `1 ≤ c`, `N_c(n + 1) < N_c(n + 2)` holds strictly for every `n : ℕ`. -/
theorem yauZaslowRat_succ_lt_succ_of_one_le {c : ℚ} (hc : 1 ≤ c) (n : ℕ) :
    yauZaslowRat c (n + 1) < yauZaslowRat c (n + 2) := by
  rw [show c = 1 + (c - 1) by ring, yauZaslowRat_add 1 (c - 1) (n + 1),
    yauZaslowRat_add 1 (c - 1) (n + 2),
    Finset.sum_range_succ' (fun i ↦ yauZaslowRat 1 i * yauZaslowRat (c - 1) (n + 2 - i))]
  have h0 : 0 ≤ yauZaslowRat 1 0 * yauZaslowRat (c - 1) (n + 2 - 0) :=
    mul_nonneg (by simp) (yauZaslowRat_nonneg (sub_nonneg.mpr hc) _)
  have hlt : ∑ i ∈ range (n + 2), yauZaslowRat 1 i * yauZaslowRat (c - 1) (n + 1 - i) <
      ∑ i ∈ range (n + 2), yauZaslowRat 1 (i + 1) * yauZaslowRat (c - 1) (n + 2 - (i + 1)) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨n + 1, mem_range.mpr (by omega), ?_⟩
    · rw [Nat.succ_sub_succ_eq_sub]
      exact mul_le_mul_of_nonneg_right (yauZaslowRat_one_param_le_succ i)
        (yauZaslowRat_nonneg (sub_nonneg.mpr hc) _)
    · simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, yauZaslowRat_zero, mul_one]
      exact yauZaslowRat_one_param_succ_lt n
  linarith

/-- Whenever `1 < c`, the sequence `N_c` is strictly increasing on all of `ℕ`. -/
theorem yauZaslowRat_lt_succ_of_one_lt {c : ℚ} (hc : 1 < c) :
    ∀ n : ℕ, yauZaslowRat c n < yauZaslowRat c (n + 1)
  | 0 => by simpa using hc
  | m + 1 => yauZaslowRat_succ_lt_succ_of_one_le hc.le m

/-- The Yau–Zaslow K3 rational curve count `N_YZ(g) = N_{24}(g)` at `c = e(X) = 24`. -/
def yauZaslowCount (g : ℕ) : ℚ := yauZaslowRat 24 g

/-- Definitional unfolding of `yauZaslowCount`. -/
theorem yauZaslowCount_def (g : ℕ) : yauZaslowCount g = yauZaslowRat 24 g := rfl

/-- Every Yau–Zaslow K3 rational curve count `N_YZ(g)` is strictly positive. -/
theorem yauZaslowCount_pos (g : ℕ) : 0 < yauZaslowCount g := yauZaslowRat_pos (by norm_num) g

/-- Strict step monotonicity `N_YZ(g) < N_YZ(g + 1)` for the K3 Yau–Zaslow sequence. -/
theorem yauZaslowCount_lt_succ (g : ℕ) : yauZaslowCount g < yauZaslowCount (g + 1) :=
  yauZaslowRat_lt_succ_of_one_lt (by norm_num) g

/-- The K3 Yau–Zaslow sequence `yauZaslowCount` is strictly increasing on `ℕ`. -/
theorem yauZaslowCount_strictMono : StrictMono yauZaslowCount :=
  strictMono_nat_of_lt_succ yauZaslowCount_lt_succ

/-- Genus-`0` Yau–Zaslow count `N_YZ(0) = 1`. -/
@[simp, grind =] theorem yauZaslowCount_zero : yauZaslowCount 0 = 1 := by simp [yauZaslowCount_def]

/-- Genus-`1` Yau–Zaslow count `N_YZ(1) = 24`. -/
@[simp, grind =] theorem yauZaslowCount_one : yauZaslowCount 1 = 24 := by simp [yauZaslowCount_def]

/-- Genus-`2` Yau–Zaslow count `N_YZ(2) = 324`. -/
@[simp, grind =] theorem yauZaslowCount_two : yauZaslowCount 2 = 324 := by
  rw [yauZaslowCount_def, yauZaslowRat_two]; norm_num

/-- Genus-`3` Yau–Zaslow count `N_YZ(3) = 3200`. -/
@[simp, grind =] theorem yauZaslowCount_three : yauZaslowCount 3 = 3200 := by
  have h1 : yauZaslowRat 24 1 = 24 := yauZaslowRat_one 24
  have h2 : yauZaslowRat 24 2 = 324 := yauZaslowCount_two
  rw [yauZaslowCount_def, yauZaslowRat_succ, show Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
    divisorSumOne_one, divisorSumOne_two, divisorSumOne_three, h1, h2]; norm_num

/-- Genus-`4` Yau–Zaslow count `N_YZ(4) = 25650`. -/
@[simp, grind =] theorem yauZaslowCount_four : yauZaslowCount 4 = 25650 := by
  have h1 : yauZaslowRat 24 1 = 24 := yauZaslowRat_one 24
  have h2 : yauZaslowRat 24 2 = 324 := yauZaslowCount_two
  have h3 : yauZaslowRat 24 3 = 3200 := yauZaslowCount_three
  rw [yauZaslowCount_def, yauZaslowRat_succ, show Icc 1 4 = {1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton,
    divisorSumOne_one, divisorSumOne_two, divisorSumOne_three, divisorSumOne_four, h1, h2, h3]
  norm_num

/-! ### 4. Concrete non-vacuity witnesses -/

/-- The even symmetric bilinear form `B_sym(x, y) = 2 * x * y` on `ℤ`. -/
def intEvenSymmForm : LinearMap.BilinForm ℤ ℤ :=
  LinearMap.mk₂ ℤ (fun x y ↦ 2 * x * y)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)

@[simp, grind =] theorem intEvenSymmForm_apply (x y : ℤ) : intEvenSymmForm x y = 2 * x * y := rfl

/-- `intEvenSymmForm` is symmetric on `ℤ`. -/
theorem isSymm_intEvenSymmForm : intEvenSymmForm.IsSymm :=
  ⟨fun x y ↦ by simp [mul_left_comm, mul_comm]⟩

/-- Positive witness: `BeauvilleVoisinRing intEvenSymmForm` is a nontrivial commutative ring. -/
theorem mul_comm_beauvilleVoisinRing_intEvenSymmForm :
    Nontrivial (BeauvilleVoisinRing intEvenSymmForm) ∧
      ∀ x y : BeauvilleVoisinRing intEvenSymmForm, x * y = y * x :=
  ⟨inferInstance, (BeauvilleVoisinRing.commRingOfIsSymm isSymm_intEvenSymmForm).mul_comm⟩

/-- The asymmetric bilinear form `B_asym((x₁, x₂), (y₁, y₂)) = x₁ * y₂` on `ℤ × ℤ`. -/
def intFinTwoAsymmForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun x y ↦ x.1 * y.2)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])

@[simp, grind =] theorem intFinTwoAsymmForm_apply (x y : ℤ × ℤ) :
    intFinTwoAsymmForm x y = x.1 * y.2 := rfl

/-- `intFinTwoAsymmForm` is not symmetric on `ℤ × ℤ`. -/
theorem not_isSymm_intFinTwoAsymmForm : ¬ intFinTwoAsymmForm.IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]; intro h; have h01 := h (1, 0) (0, 1); norm_num at h01

/-- Negative commutativity witness: `BeauvilleVoisinRing intFinTwoAsymmForm` is noncommutative. -/
theorem exists_mul_ne_beauvilleVoisinRing_intFinTwoAsymmForm :
    ∃ x y : BeauvilleVoisinRing intFinTwoAsymmForm, x * y ≠ y * x := by
  have hnc : ¬ ∀ x y : BeauvilleVoisinRing intFinTwoAsymmForm, x * y = y * x :=
    fun h ↦ not_isSymm_intFinTwoAsymmForm (BeauvilleVoisinRing.mul_comm_iff_isSymm.mp h)
  push Not at hnc; exact hnc

/-- Witness at `n = 1`: `N_{24}(1) = 24 > 0` whereas `N_0(1) = 0`. -/
theorem yauZaslowRat_pos_and_zero_witness :
    yauZaslowRat 24 1 = 24 ∧ 0 < yauZaslowRat 24 1 ∧ yauZaslowRat 0 1 = 0 := by
  refine ⟨yauZaslowCount_one, ?_, yauZaslowRat_zero_succ 0⟩
  rw [yauZaslowRat_one]; norm_num

end AlgebraicGeometry
