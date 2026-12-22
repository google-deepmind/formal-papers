module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The Cyclic Cubic Order $\mathbb{Z}[t]/(t^3 - 3t - 1)$ and Siegel's Unit Relation

This module develops the algebraic, analytic, and unit-group infrastructure of the cyclic
totally real cubic order $\mathbb{Z}[t]/(t^3 - 3 t - 1)$ (`NumberTheory.TzanakisCubicInt`),
supporting the Ljunggren–Tzanakis cyclic cubic Thue equation $x^3 - 3 x y^2 - y^3 = 1$:

1. **Parametrized cyclic cubic ring (`NumberTheory.TzanakisCubic`, `tau`, `toZMod`)**:
   Commutative ring structure on `NumberTheory.TzanakisCubic R := R[t]/(t^3 - 3t - 1)` for any
   `[CommRing R]`, its order-$3$ Galois automorphism `tau` ($t \mapsto 2 - t^2$), the modular
   reduction homomorphism `toZMod`, the multiplicative cubic norm `cubicNorm`, and the
   positive-definite quadratic trace form `cubicTrace`.
2. **Unit group classification (`exists_unit_repr_of_cubicNorm_eq_one`)**:
   Using the three real embeddings `sigma1`, `sigma2`, `sigma3`, logarithmic parallelotope
   rounding, and small-trace exhaustion, every norm-$1$ unit has a unique representation
   $t_1^a t_2^b$ (`t_zpow_eq_one_iff`).
3. **Orbit reduction and Siegel's ternary relation (`exists_orbit_even_rep`,
   `t2_mul_yz_eq_one_add_t2_inv`)**:
   Every orbit under $T(x, y) = (-x - y, x)$ contains a square representative $u_0 = X_1^2$ via
   Siegel's identity and sign parity exclusion, yielding $Y^2 + t_2^{-1} Z^2 = 1 + t_2^{-1}$,
   $Y = Z \tau(Z)$, and $Y Z = X_1^{-3}$ with $Y = \tau^2(X_1) X_1^{-1}$,
   $Z = \tau(X_1) X_1^{-1}$.

## Main declarations

- `NumberTheory.TzanakisCubic`, `NumberTheory.TzanakisCubicInt`,
  `NumberTheory.TzanakisCubicZMod`: the cyclic cubic order $R[t]/(t^3 - 3 t - 1)$ and its
  integer / modular specializations.
- `NumberTheory.TzanakisCubic.tau`, `NumberTheory.TzanakisCubic.toZMod`,
  `NumberTheory.TzanakisCubic.cubicNorm`, `NumberTheory.TzanakisCubic.cubicTrace`: the order-$3$
  automorphism $\tau(t) = 2 - t^2$, reduction modulo $n$, cubic norm, and quadratic trace form.
- `NumberTheory.TzanakisCubic.t1Elem`, `NumberTheory.TzanakisCubic.t2Elem`,
  `NumberTheory.TzanakisCubic.t3Elem`, `NumberTheory.TzanakisCubic.t1Unit`,
  `NumberTheory.TzanakisCubic.t2Unit`, `NumberTheory.TzanakisCubic.t3Unit`,
  `NumberTheory.TzanakisCubic.tauUnit`, `NumberTheory.TzanakisCubic.unitOfCubicNormEqOne`:
  fundamental units and Galois unit action.
- `NumberTheory.TzanakisCubic.t1Real`, `NumberTheory.TzanakisCubic.t2Real`,
  `NumberTheory.TzanakisCubic.t3Real`, `NumberTheory.TzanakisCubic.sigma1`,
  `NumberTheory.TzanakisCubic.sigma2`, `NumberTheory.TzanakisCubic.sigma3`: the three real roots
  of $t^3 - 3 t - 1$ and the corresponding real ring embeddings.
- `NumberTheory.TzanakisCubic.t_zpow_eq_one_iff`,
  `NumberTheory.TzanakisCubic.exists_unit_repr_of_cubicNorm_eq_one`: unit group classification
  in $\mathbb{Z}[t]/(t^3 - 3 t - 1)$.
- `NumberTheory.TzanakisCubic.exists_orbit_even_rep`,
  `NumberTheory.TzanakisCubic.t2_mul_yz_eq_one_add_t2_inv`: $T$-orbit square reduction and
  Siegel's quadratic unit relation.

## References

* Jialai She, *Nonexistence of Consecutive Powerful Triplets Around Cubes with Prime-Square
  Factors*, arXiv:2507.16828 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace NumberTheory

/-! ### The cyclic cubic ring `R[t]/(t³ - 3t - 1)` -/

/-- Elements $a_0 + a_1 t + a_2 t^2 \in R[t]/(t^3 - 3 t - 1)$ over a commutative ring $R$. -/
@[ext]
structure TzanakisCubic (R : Type*) where
  /-- Constant coefficient in the basis $(1, t, t^2)$. -/
  a₀ : R
  /-- Coefficient of $t$ in the basis $(1, t, t^2)$. -/
  a₁ : R
  /-- Coefficient of $t^2$ in the basis $(1, t, t^2)$. -/
  a₂ : R
  deriving DecidableEq

/-- The cyclic cubic integer order $\mathbb{Z}[t]/(t^3 - 3 t - 1)$. -/
abbrev TzanakisCubicInt := TzanakisCubic ℤ

/-- The cyclic cubic quotient ring $(\mathbb{Z}/n\mathbb{Z})[t]/(t^3 - 3 t - 1)$. -/
abbrev TzanakisCubicZMod (n : ℕ) := TzanakisCubic (ZMod n)

namespace TzanakisCubic

section TzanakisCubicRing

variable {R : Type*}

/-- Zero element in `NumberTheory.TzanakisCubic R`. -/
instance [Zero R] : Zero (TzanakisCubic R) := ⟨⟨0, 0, 0⟩⟩

/-- Multiplicative identity in `NumberTheory.TzanakisCubic R`. -/
instance [One R] [Zero R] : One (TzanakisCubic R) := ⟨⟨1, 0, 0⟩⟩

/-- Coordinatewise addition in `NumberTheory.TzanakisCubic R`. -/
instance [Add R] : Add (TzanakisCubic R) :=
  ⟨fun x y ↦ ⟨x.a₀ + y.a₀, x.a₁ + y.a₁, x.a₂ + y.a₂⟩⟩

/-- Coordinatewise negation in `NumberTheory.TzanakisCubic R`. -/
instance [Neg R] : Neg (TzanakisCubic R) := ⟨fun x ↦ ⟨-x.a₀, -x.a₁, -x.a₂⟩⟩

/-- Coordinatewise subtraction in `NumberTheory.TzanakisCubic R`. -/
instance [Sub R] : Sub (TzanakisCubic R) :=
  ⟨fun x y ↦ ⟨x.a₀ - y.a₀, x.a₁ - y.a₁, x.a₂ - y.a₂⟩⟩

/-- Multiplication in `NumberTheory.TzanakisCubic R` modulo $t^3 - 3 t - 1$. -/
instance [CommRing R] : Mul (TzanakisCubic R) :=
  ⟨fun x y ↦
    ⟨x.a₀ * y.a₀ + x.a₁ * y.a₂ + x.a₂ * y.a₁,
      x.a₀ * y.a₁ + x.a₁ * y.a₀ + 3 * (x.a₁ * y.a₂ + x.a₂ * y.a₁) + x.a₂ * y.a₂,
      x.a₀ * y.a₂ + x.a₁ * y.a₁ + x.a₂ * y.a₀ + 3 * x.a₂ * y.a₂⟩⟩

/-- Natural number embedding into `NumberTheory.TzanakisCubic R`. -/
instance [NatCast R] [Zero R] : NatCast (TzanakisCubic R) := ⟨fun n ↦ ⟨n, 0, 0⟩⟩

/-- Integer embedding into `NumberTheory.TzanakisCubic R`. -/
instance [IntCast R] [Zero R] : IntCast (TzanakisCubic R) := ⟨fun n ↦ ⟨n, 0, 0⟩⟩

@[simp] lemma tc_a₀_zero [Zero R] : (0 : TzanakisCubic R).a₀ = 0 := rfl

@[simp] lemma tc_a₁_zero [Zero R] : (0 : TzanakisCubic R).a₁ = 0 := rfl

@[simp] lemma tc_a₂_zero [Zero R] : (0 : TzanakisCubic R).a₂ = 0 := rfl

@[simp] lemma tc_a₀_one [One R] [Zero R] : (1 : TzanakisCubic R).a₀ = 1 := rfl

@[simp] lemma tc_a₁_one [One R] [Zero R] : (1 : TzanakisCubic R).a₁ = 0 := rfl

@[simp] lemma tc_a₂_one [One R] [Zero R] : (1 : TzanakisCubic R).a₂ = 0 := rfl

@[simp] lemma tc_a₀_add [Add R] (x y : TzanakisCubic R) : (x + y).a₀ = x.a₀ + y.a₀ := rfl

@[simp] lemma tc_a₁_add [Add R] (x y : TzanakisCubic R) : (x + y).a₁ = x.a₁ + y.a₁ := rfl

@[simp] lemma tc_a₂_add [Add R] (x y : TzanakisCubic R) : (x + y).a₂ = x.a₂ + y.a₂ := rfl

@[simp] lemma tc_a₀_neg [Neg R] (x : TzanakisCubic R) : (-x).a₀ = -x.a₀ := rfl

@[simp] lemma tc_a₁_neg [Neg R] (x : TzanakisCubic R) : (-x).a₁ = -x.a₁ := rfl

@[simp] lemma tc_a₂_neg [Neg R] (x : TzanakisCubic R) : (-x).a₂ = -x.a₂ := rfl

@[simp] lemma tc_a₀_sub [Sub R] (x y : TzanakisCubic R) : (x - y).a₀ = x.a₀ - y.a₀ := rfl

@[simp] lemma tc_a₁_sub [Sub R] (x y : TzanakisCubic R) : (x - y).a₁ = x.a₁ - y.a₁ := rfl

@[simp] lemma tc_a₂_sub [Sub R] (x y : TzanakisCubic R) : (x - y).a₂ = x.a₂ - y.a₂ := rfl

@[simp] lemma tc_a₀_mul [CommRing R] (x y : TzanakisCubic R) :
    (x * y).a₀ = x.a₀ * y.a₀ + x.a₁ * y.a₂ + x.a₂ * y.a₁ := rfl

@[simp] lemma tc_a₁_mul [CommRing R] (x y : TzanakisCubic R) :
    (x * y).a₁ = x.a₀ * y.a₁ + x.a₁ * y.a₀ + 3 * (x.a₁ * y.a₂ + x.a₂ * y.a₁) + x.a₂ * y.a₂ := rfl

@[simp] lemma tc_a₂_mul [CommRing R] (x y : TzanakisCubic R) :
    (x * y).a₂ = x.a₀ * y.a₂ + x.a₁ * y.a₁ + x.a₂ * y.a₀ + 3 * x.a₂ * y.a₂ := rfl

@[simp] lemma tc_a₀_natCast [NatCast R] [Zero R] (n : ℕ) : (n : TzanakisCubic R).a₀ = n := rfl

@[simp] lemma tc_a₁_natCast [NatCast R] [Zero R] (n : ℕ) : (n : TzanakisCubic R).a₁ = 0 := rfl

@[simp] lemma tc_a₂_natCast [NatCast R] [Zero R] (n : ℕ) : (n : TzanakisCubic R).a₂ = 0 := rfl

@[simp] lemma tc_a₀_intCast [IntCast R] [Zero R] (n : ℤ) : (n : TzanakisCubic R).a₀ = n := rfl

@[simp] lemma tc_a₁_intCast [IntCast R] [Zero R] (n : ℤ) : (n : TzanakisCubic R).a₁ = 0 := rfl

@[simp] lemma tc_a₂_intCast [IntCast R] [Zero R] (n : ℤ) : (n : TzanakisCubic R).a₂ = 0 := rfl

/-- Commutative ring instance on `NumberTheory.TzanakisCubic R`. -/
instance [CommRing R] : CommRing (TzanakisCubic R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := fun n x ↦ ⟨(n : R) * x.a₀, (n : R) * x.a₁, (n : R) * x.a₂⟩
  nsmul_zero x := by ext <;> change ((0 : ℕ) : R) * _ = 0 <;> simp
  nsmul_succ n x := by
    ext <;> change ((n + 1 : ℕ) : R) * _ = (n : R) * _ + _ <;> push_cast <;> ring
  zsmul := fun n x ↦ ⟨(n : R) * x.a₀, (n : R) * x.a₁, (n : R) * x.a₂⟩
  zsmul_zero' x := by ext <;> change ((0 : ℤ) : R) * _ = 0 <;> simp
  zsmul_succ' n x := by
    ext <;> change (((n.succ : ℕ) : ℤ) : R) * _ = (((n : ℕ) : ℤ) : R) * _ + _ <;>
      push_cast <;> ring
  zsmul_neg' n x := by
    ext <;> change (Int.negSucc n : R) * _ = -((((n.succ : ℕ) : ℤ) : R) * _) <;>
      rw [Int.negSucc_eq] <;> push_cast <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]
  mul_comm a b := by ext <;> simp <;> ring

@[simp] lemma tc_a₀_ofNat [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : TzanakisCubic R).a₀ = n := rfl

@[simp] lemma tc_a₁_ofNat [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : TzanakisCubic R).a₁ = 0 := rfl

@[simp] lemma tc_a₂_ofNat [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : TzanakisCubic R).a₂ = 0 := rfl

@[simp] lemma tc_a₀_zsmul [CommRing R] (n : ℤ) (x : TzanakisCubic R) :
    (n • x).a₀ = (n : R) * x.a₀ := rfl

@[simp] lemma tc_a₁_zsmul [CommRing R] (n : ℤ) (x : TzanakisCubic R) :
    (n • x).a₁ = (n : R) * x.a₁ := rfl

@[simp] lemma tc_a₂_zsmul [CommRing R] (n : ℤ) (x : TzanakisCubic R) :
    (n • x).a₂ = (n : R) * x.a₂ := rfl

/-- The order-$3$ Galois ring automorphism $\tau : t \mapsto 2 - t^2$ on
`NumberTheory.TzanakisCubic R`. -/
@[expose] def tau [CommRing R] : TzanakisCubic R →+* TzanakisCubic R where
  toFun x := ⟨x.a₀ + 2 * x.a₁ + 4 * x.a₂, x.a₂, -x.a₁ - x.a₂⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

@[simp] lemma tau_a₀ [CommRing R] (x : TzanakisCubic R) :
    (tau x).a₀ = x.a₀ + 2 * x.a₁ + 4 * x.a₂ := rfl

@[simp] lemma tau_a₁ [CommRing R] (x : TzanakisCubic R) : (tau x).a₁ = x.a₂ := rfl

@[simp] lemma tau_a₂ [CommRing R] (x : TzanakisCubic R) : (tau x).a₂ = -x.a₁ - x.a₂ := rfl

/-- Applying `tau` three times recovers the identity on `NumberTheory.TzanakisCubic R`. -/
lemma tau_three [CommRing R] (x : TzanakisCubic R) : tau (tau (tau x)) = x := by
  ext <;> simp <;> ring

end TzanakisCubicRing

/-- Reduction modulo $n$ ring homomorphism from `NumberTheory.TzanakisCubicInt` to
`NumberTheory.TzanakisCubicZMod n`. -/
@[expose] def toZMod (n : ℕ) : TzanakisCubicInt →+* TzanakisCubicZMod n where
  toFun x := ⟨(x.a₀ : ZMod n), (x.a₁ : ZMod n), (x.a₂ : ZMod n)⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp] lemma toZMod_a₀ (n : ℕ) (x : TzanakisCubicInt) : (toZMod n x).a₀ = (x.a₀ : ZMod n) := rfl

@[simp] lemma toZMod_a₁ (n : ℕ) (x : TzanakisCubicInt) : (toZMod n x).a₁ = (x.a₁ : ZMod n) := rfl

@[simp] lemma toZMod_a₂ (n : ℕ) (x : TzanakisCubicInt) : (toZMod n x).a₂ = (x.a₂ : ZMod n) := rfl

/-- Reduction modulo $n$ commutes with `tau`. -/
lemma toZMod_tau (n : ℕ) (x : TzanakisCubicInt) :
    toZMod n (tau x) = tau (toZMod n x) := by
  ext <;> simp

/-- The cubic norm $N_{K/\mathbb{Q}}(x) = x \tau(x) \tau^2(x)$ on
`NumberTheory.TzanakisCubicInt`. -/
@[expose] def cubicNorm (x : TzanakisCubicInt) : ℤ := (x * tau x * tau (tau x)).a₀

lemma cubicNorm_def (x : TzanakisCubicInt) : cubicNorm x = (x * tau x * tau (tau x)).a₀ := rfl

private lemma eq_intCast_of_tau_eq {z : TzanakisCubicInt} (hz : tau z = z) :
    z = (z.a₀ : TzanakisCubicInt) := by
  have h1 := congrArg TzanakisCubic.a₁ hz
  have h2 := congrArg TzanakisCubic.a₂ hz
  simp only [tau_a₁, tau_a₂] at h1 h2
  ext <;> simp <;> omega

/-- The norm product $x \tau(x) \tau^2(x)$ lies in $\mathbb{Z}$ and equals `cubicNorm x`. -/
lemma mul_tau_mul_tau_tau (x : TzanakisCubicInt) :
    x * tau x * tau (tau x) = (cubicNorm x : TzanakisCubicInt) := by
  have hfix : tau (x * tau x * tau (tau x)) = x * tau x * tau (tau x) := by
    simp only [map_mul, tau_three]; ring
  rw [eq_intCast_of_tau_eq hfix]; rfl

private def cubicNormHom : TzanakisCubicInt →* ℤ where
  toFun := cubicNorm
  map_one' := by simp [cubicNorm]
  map_mul' x y := by
    have hmul : (x * y) * tau (x * y) * tau (tau (x * y)) =
        (x * tau x * tau (tau x)) * (y * tau y * tau (tau y)) := by
      simp only [map_mul]; ring
    rw [mul_tau_mul_tau_tau, mul_tau_mul_tau_tau, mul_tau_mul_tau_tau, ← Int.cast_mul] at hmul
    exact congrArg TzanakisCubic.a₀ hmul

/-- Multiplicativity of `cubicNorm`. -/
lemma cubicNorm_mul (x y : TzanakisCubicInt) :
    cubicNorm (x * y) = cubicNorm x * cubicNorm y :=
  cubicNormHom.map_mul x y

/-- Scaling an element of `NumberTheory.TzanakisCubicInt` by $c \in \mathbb{Z}$ multiplies its
cubic norm by $c^3$. -/
lemma cubicNorm_zsmul (c : ℤ) (x : TzanakisCubicInt) :
    cubicNorm (c • x) = c ^ 3 * cubicNorm x := by
  have h : c • x = (c : TzanakisCubicInt) * x := by ext <;> simp
  rw [h, cubicNorm_mul]
  have htau : tau (c : TzanakisCubicInt) = (c : TzanakisCubicInt) := by ext <;> simp
  have hc : cubicNorm (c : TzanakisCubicInt) = c ^ 3 := by
    simp only [cubicNorm, htau, tc_a₀_mul, tc_a₀_intCast, tc_a₁_intCast, tc_a₂_intCast,
      Int.cast_id]; ring
  rw [hc]

/-- Norm of $x - y t \in \mathbb{Z}[t]/(t^3 - 3 t - 1)$ as the Thue form
$x^3 - 3 x y^2 - y^3$. -/
lemma cubicNorm_mk_zero (x y : ℤ) :
    cubicNorm ⟨x, -y, 0⟩ = x ^ 3 - 3 * x * y ^ 2 - y ^ 3 := by
  simp only [cubicNorm, tau, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    tc_a₀_mul, tc_a₁_mul, tc_a₂_mul]
  ring

/-- Invariance of `cubicNorm` under the Galois automorphism `tau`. -/
lemma cubicNorm_tau (x : TzanakisCubicInt) : cubicNorm (tau x) = cubicNorm x := by
  have h : tau x * tau (tau x) * tau (tau (tau x)) = x * tau x * tau (tau x) := by
    rw [tau_three]; ring
  exact congrArg TzanakisCubic.a₀ h

/-- The trace $\mathrm{Tr}_{K/\mathbb{Q}}(x) = 3 x_0 + 6 x_2$ on
`NumberTheory.TzanakisCubicInt`. -/
@[expose] def cubicTrace (x : TzanakisCubicInt) : ℤ := 3 * x.a₀ + 6 * x.a₂

lemma cubicTrace_def (x : TzanakisCubicInt) : cubicTrace x = 3 * x.a₀ + 6 * x.a₂ := rfl

private lemma add_tau_add_tau_tau (x : TzanakisCubicInt) :
    x + tau x + tau (tau x) = (cubicTrace x : TzanakisCubicInt) := by
  ext <;> simp [cubicTrace] <;> ring

/-- Positive-definite quadratic form formula for $\mathrm{Tr}_{K/\mathbb{Q}}(x^2)$. -/
lemma cubicTrace_sq (x : TzanakisCubicInt) :
    cubicTrace (x ^ 2) =
      3 * ((x.a₀ + 2 * x.a₂) ^ 2 + (x.a₁ + x.a₂) ^ 2 + x.a₁ ^ 2 + x.a₂ ^ 2) := by
  simp only [cubicTrace, sq, tc_a₀_mul, tc_a₂_mul]; ring

/-- The generator root $t_1 := t \in \mathbb{Z}[t]/(t^3 - 3 t - 1)$. -/
@[expose] def t1Elem : TzanakisCubicInt := ⟨0, 1, 0⟩

/-- The Galois conjugate root $t_2 := \tau(t_1) = 2 - t^2$. -/
@[expose] def t2Elem : TzanakisCubicInt := tau t1Elem

/-- The Galois conjugate root $t_3 := \tau(t_2) = t^2 - t - 2$. -/
@[expose] def t3Elem : TzanakisCubicInt := tau t2Elem

lemma t1Elem_def : t1Elem = ⟨0, 1, 0⟩ := rfl

lemma t2Elem_def : t2Elem = tau t1Elem := rfl

lemma t3Elem_def : t3Elem = tau t2Elem := rfl

/-- `t1Elem` has cubic norm $1$. -/
lemma cubicNorm_t1Elem : cubicNorm t1Elem = 1 := by
  simpa [t1Elem] using cubicNorm_mk_zero 0 (-1)

/-- `t2Elem` has cubic norm $1$. -/
lemma cubicNorm_t2Elem : cubicNorm t2Elem = 1 := by
  rw [t2Elem, cubicNorm_tau, cubicNorm_t1Elem]

/-- `t3Elem` has cubic norm $1$. -/
lemma cubicNorm_t3Elem : cubicNorm t3Elem = 1 := by
  change cubicNorm (tau t2Elem) = 1; rw [cubicNorm_tau, cubicNorm_t2Elem]

/-- Construct a unit of `NumberTheory.TzanakisCubicInt` from an element of cubic norm $1$. -/
@[expose] def unitOfCubicNormEqOne {x : TzanakisCubicInt} (hx : cubicNorm x = 1) :
    TzanakisCubicIntˣ where
  val := x
  inv := tau x * tau (tau x)
  val_inv := by simpa [hx, mul_assoc] using mul_tau_mul_tau_tau x
  inv_val := by rw [mul_comm]; simpa [hx, mul_assoc] using mul_tau_mul_tau_tau x

/-- The fundamental unit $t_1 \in \mathbb{Z}[t]^\times$. -/
@[expose] def t1Unit : TzanakisCubicIntˣ := unitOfCubicNormEqOne cubicNorm_t1Elem

/-- The fundamental unit $t_2 \in \mathbb{Z}[t]^\times$. -/
@[expose] def t2Unit : TzanakisCubicIntˣ := unitOfCubicNormEqOne cubicNorm_t2Elem

/-- The conjugate unit $t_3 \in \mathbb{Z}[t]^\times$. -/
@[expose] def t3Unit : TzanakisCubicIntˣ := unitOfCubicNormEqOne cubicNorm_t3Elem

lemma t1Unit_val : (t1Unit : TzanakisCubicInt) = t1Elem := rfl

lemma t2Unit_val : (t2Unit : TzanakisCubicInt) = t2Elem := rfl

lemma t3Unit_val : (t3Unit : TzanakisCubicInt) = t3Elem := rfl

/-- The norm identity $t_1 t_2 t_3 = 1$ in `TzanakisCubicIntˣ`. -/
lemma t1Unit_mul_t2Unit_mul_t3Unit : t1Unit * t2Unit * t3Unit = 1 := by ext <;> decide

/-- Galois automorphism `tau` induced on the unit group `TzanakisCubicIntˣ`. -/
@[expose] def tauUnit : TzanakisCubicIntˣ →* TzanakisCubicIntˣ := Units.map tau.toMonoidHom

lemma tauUnit_val (u : TzanakisCubicIntˣ) : (tauUnit u : TzanakisCubicInt) = tau u.val := rfl

/-- `tauUnit` sends `t1Unit` to `t2Unit`. -/
lemma tauUnit_t1Unit : tauUnit t1Unit = t2Unit := by ext <;> decide

/-- `tauUnit` sends `t2Unit` to `t3Unit`. -/
lemma tauUnit_t2Unit : tauUnit t2Unit = t3Unit := by ext <;> decide

/-- `tauUnit` sends `t3Unit` to `t1Unit`. -/
lemma tauUnit_t3Unit : tauUnit t3Unit = t1Unit := by ext <;> decide

/-- Every integer power product $t_1^a t_2^b$ has cubic norm $1$. -/
lemma cubicNorm_tPow (a b : ℤ) :
    cubicNorm (t1Unit ^ a * t2Unit ^ b : TzanakisCubicIntˣ).val = 1 := by
  have hhom : ∀ u : TzanakisCubicIntˣ, cubicNorm u.val = 1 → ∀ k : ℤ,
      cubicNorm (u ^ k : TzanakisCubicIntˣ).val = 1 := by
    intro u hu k
    have hmap : Units.map cubicNormHom u = 1 := by ext; simpa [cubicNormHom] using hu
    exact congrArg (fun z : ℤˣ ↦ z.val)
      (show Units.map cubicNormHom (u ^ k) = 1 from by rw [map_zpow, hmap, one_zpow])
  rw [Units.val_mul, cubicNorm_mul, hhom t1Unit cubicNorm_t1Elem a,
    hhom t2Unit cubicNorm_t2Elem b, mul_one]

/-! ### Real roots and real embeddings -/

private lemma exists_t1Real :
    ∃ r : ℝ, (18793 : ℝ) / 10000 ≤ r ∧ r ≤ 18794 / 10000 ∧ r ^ 3 = 3 * r + 1 := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ 3 - 3 * r)
      (Set.Icc ((18793 : ℝ) / 10000) (18794 / 10000)) :=
    ((continuous_pow 3).sub (continuous_const.mul continuous_id)).continuousOn
  have h1 : (1 : ℝ) ∈ Set.Icc (((18793 : ℝ) / 10000) ^ 3 - 3 * ((18793 : ℝ) / 10000))
      (((18794 : ℝ) / 10000) ^ 3 - 3 * ((18794 : ℝ) / 10000)) := by
    constructor <;> norm_num
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc
    (by norm_num : (18793 : ℝ) / 10000 ≤ 18794 / 10000) hcont h1
  exact ⟨r, hr_mem.1, hr_mem.2, by linarith⟩

/-- The positive real root $t_1 = 2 \cos(\pi / 9) \in [1.8793, 1.8794]$ of $t^3 - 3 t - 1 = 0$. -/
noncomputable def t1Real : ℝ := Classical.choose exists_t1Real

/-- Lower bound $1.8793 \le t_1$. -/
lemma t1Real_lo : (18793 : ℝ) / 10000 ≤ t1Real := (Classical.choose_spec exists_t1Real).1

/-- Upper bound $t_1 \le 1.8794$. -/
lemma t1Real_hi : t1Real ≤ 18794 / 10000 := (Classical.choose_spec exists_t1Real).2.1

/-- Defining cubic equation $t_1^3 = 3 t_1 + 1$. -/
lemma t1Real_cube : t1Real ^ 3 = 3 * t1Real + 1 := (Classical.choose_spec exists_t1Real).2.2

/-- The second real root $t_2 = 2 - t_1^2$. -/
noncomputable def t2Real : ℝ := 2 - t1Real ^ 2

/-- The third real root $t_3 = t_1^2 - t_1 - 2$. -/
noncomputable def t3Real : ℝ := t1Real ^ 2 - t1Real - 2

lemma t2Real_def : t2Real = 2 - t1Real ^ 2 := by rfl

lemma t3Real_def : t3Real = t1Real ^ 2 - t1Real - 2 := by rfl

/-- Interval enclosure $-1.533 \le t_2 \le -1.531$. -/
lemma t2Real_bounds : (-1533 : ℝ) / 1000 ≤ t2Real ∧ t2Real ≤ -1531 / 1000 := by
  have hlo := t1Real_lo; have hhi := t1Real_hi
  dsimp [t2Real]; constructor <;> nlinarith

/-- Interval enclosure $-0.348 \le t_3 \le -0.347$. -/
lemma t3Real_bounds : (-348 : ℝ) / 1000 ≤ t3Real ∧ t3Real ≤ -347 / 1000 := by
  have hlo := t1Real_lo; have hhi := t1Real_hi
  dsimp [t3Real]; constructor <;> nlinarith

/-- First real embedding $\sigma_1 : \mathbb{Z}[t]/(t^3 - 3 t - 1) \to \mathbb{R}$ sending
$t \mapsto t_1$. -/
noncomputable def sigma1 : TzanakisCubicInt →+* ℝ where
  toFun x := (x.a₀ : ℝ) + (x.a₁ : ℝ) * t1Real + (x.a₂ : ℝ) * t1Real ^ 2
  map_one' := by simp
  map_mul' x y := by
    simp only [tc_a₀_mul, tc_a₁_mul, tc_a₂_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -((x.a₁ : ℝ) * (y.a₂ : ℝ) + (x.a₂ : ℝ) * (y.a₁ : ℝ) +
      (x.a₂ : ℝ) * (y.a₂ : ℝ) * t1Real) * t1Real_cube
  map_zero' := by simp
  map_add' x y := by simp only [tc_a₀_add, tc_a₁_add, tc_a₂_add, Int.cast_add]; ring

/-- Second real embedding $\sigma_2 := \sigma_1 \circ \tau$ sending $t \mapsto t_2$. -/
noncomputable def sigma2 : TzanakisCubicInt →+* ℝ := sigma1.comp tau

/-- Third real embedding $\sigma_3 := \sigma_1 \circ \tau^2$ sending $t \mapsto t_3$. -/
noncomputable def sigma3 : TzanakisCubicInt →+* ℝ := sigma1.comp (tau.comp tau)

lemma sigma1_apply (x : TzanakisCubicInt) :
    sigma1 x = (x.a₀ : ℝ) + (x.a₁ : ℝ) * t1Real + (x.a₂ : ℝ) * t1Real ^ 2 := by rfl

lemma sigma1_t1Elem : sigma1 t1Elem = t1Real := by simp [sigma1, t1Elem]

lemma sigma1_t2Elem : sigma1 t2Elem = t2Real := by
  simp [sigma1, t2Elem, t1Elem, t2Real]; ring

lemma sigma1_t3Elem : sigma1 t3Elem = t3Real := by
  simp [sigma1, t3Elem, t2Elem, t1Elem, t3Real]; ring

lemma sigma2_t1Elem : sigma2 t1Elem = t2Real := by
  simpa [sigma2, t2Elem] using sigma1_t2Elem

lemma sigma3_t1Elem : sigma3 t1Elem = t3Real := by
  simpa [sigma3, t3Elem, t2Elem] using sigma1_t3Elem

lemma sigma2_t2Elem : sigma2 t2Elem = t3Real := by
  simpa [sigma2, t3Elem, t2Elem] using sigma1_t3Elem

lemma sigma3_t2Elem : sigma3 t2Elem = t1Real := by
  have h : tau (tau t2Elem) = t1Elem := tau_three t1Elem
  simpa [sigma3, h] using sigma1_t1Elem

lemma sigma2_apply (x : TzanakisCubicInt) :
    sigma2 x = (x.a₀ : ℝ) + (x.a₁ : ℝ) * t2Real + (x.a₂ : ℝ) * t2Real ^ 2 := by
  simp only [sigma2, RingHom.coe_comp, Function.comp_apply, sigma1, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, tau_a₀, tau_a₁, tau_a₂, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_neg, Int.cast_ofNat, t2Real]
  linear_combination -(x.a₂ : ℝ) * t1Real * t1Real_cube

lemma sigma3_apply (x : TzanakisCubicInt) :
    sigma3 x = (x.a₀ : ℝ) + (x.a₁ : ℝ) * t3Real + (x.a₂ : ℝ) * t3Real ^ 2 := by
  simp only [sigma3, RingHom.coe_comp, Function.comp_apply, sigma1, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, tau_a₀, tau_a₁, tau_a₂, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_neg, Int.cast_ofNat, t3Real]
  linear_combination (x.a₂ : ℝ) * (2 - t1Real) * t1Real_cube

/-- Sum of squares of the three real embeddings equals the integer trace of the square. -/
lemma sigma_sq_sum_eq_trace_sq (x : TzanakisCubicInt) :
    sigma1 x ^ 2 + sigma2 x ^ 2 + sigma3 x ^ 2 = (cubicTrace (x ^ 2) : ℝ) := by
  have h := congrArg sigma1 (add_tau_add_tau_tau (x ^ 2))
  simp only [map_add, map_pow, map_intCast] at h; exact h

/-- Product of the three real embeddings equals the cubic norm. -/
lemma sigma_prod_eq_norm (x : TzanakisCubicInt) :
    sigma1 x * sigma2 x * sigma3 x = (cubicNorm x : ℝ) := by
  have h := congrArg sigma1 (mul_tau_mul_tau_tau x)
  simp only [map_mul, map_intCast] at h; exact h

private lemma ringHom_units_zpow {A B : Type*} [Semiring A] [DivisionRing B]
    (φ : A →+* B) (u : Aˣ) (k : ℤ) : φ ((u ^ k : Aˣ).val) = (φ u.val) ^ k := by
  have hu : (Units.map φ.toMonoidHom u : Bˣ).val = φ u.val := rfl
  rw [← hu, ← Units.val_zpow_eq_zpow_val, ← map_zpow (Units.map φ.toMonoidHom) u k]; rfl

/-! ### Step 1: Fundamental units `⟨-1, t₁, t₂⟩` -/

private lemma solve_two_by_two_round {A₁₁ A₁₂ A₂₁ A₂₂ b₁ b₂ : ℝ}
    (hdet : A₁₁ * A₂₂ - A₁₂ * A₂₁ ≠ 0) :
    ∃ m n : ℤ, ∃ r₁ r₂ : ℝ, |r₁| ≤ 1 / 2 ∧ |r₂| ≤ 1 / 2 ∧
      b₁ + (m : ℝ) * A₁₁ + (n : ℝ) * A₁₂ = r₁ * A₁₁ + r₂ * A₁₂ ∧
      b₂ + (m : ℝ) * A₂₁ + (n : ℝ) * A₂₂ = r₁ * A₂₁ + r₂ * A₂₂ := by
  let D : ℝ := A₁₁ * A₂₂ - A₁₂ * A₂₁
  let α : ℝ := ((-b₁) * A₂₂ - (-b₂) * A₁₂) / D
  let β : ℝ := (A₁₁ * (-b₂) - A₂₁ * (-b₁)) / D
  let m : ℤ := ⌊α + 1 / 2⌋; let n : ℤ := ⌊β + 1 / 2⌋
  have hD : D ≠ 0 := hdet
  have hα : α * D = (-b₁) * A₂₂ - (-b₂) * A₁₂ := div_mul_cancel₀ _ hD
  have hβ : β * D = A₁₁ * (-b₂) - A₂₁ * (-b₁) := div_mul_cancel₀ _ hD
  refine ⟨m, n, (m : ℝ) - α, (n : ℝ) - β, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    exact ⟨by linarith [Int.lt_floor_add_one (α + 1 / 2)], by linarith [Int.floor_le (α + 1 / 2)]⟩
  · rw [abs_le]
    exact ⟨by linarith [Int.lt_floor_add_one (β + 1 / 2)], by linarith [Int.floor_le (β + 1 / 2)]⟩
  · apply sub_eq_zero.mp (mul_right_cancel₀ hD _)
    have hlhs : (b₁ + (m : ℝ) * A₁₁ + (n : ℝ) * A₁₂ -
        (((m : ℝ) - α) * A₁₁ + ((n : ℝ) - β) * A₁₂)) * D =
        b₁ * D + (α * D) * A₁₁ + (β * D) * A₁₂ := by ring
    rw [hlhs, hα, hβ, zero_mul]; dsimp [D]; ring
  · apply sub_eq_zero.mp (mul_right_cancel₀ hD _)
    have hlhs : (b₂ + (m : ℝ) * A₂₁ + (n : ℝ) * A₂₂ -
        (((m : ℝ) - α) * A₂₁ + ((n : ℝ) - β) * A₂₂)) * D =
        b₂ * D + (α * D) * A₂₁ + (β * D) * A₂₂ := by ring
    rw [hlhs, hα, hβ, zero_mul]; dsimp [D]; ring

private lemma two_by_two_eq_zero_of_det_ne_zero {A₁₁ A₁₂ A₂₁ A₂₂ x y : ℝ}
    (hdet : A₁₁ * A₂₂ - A₁₂ * A₂₁ ≠ 0)
    (h1 : x * A₁₁ + y * A₁₂ = 0) (h2 : x * A₂₁ + y * A₂₂ = 0) : x = 0 ∧ y = 0 := by
  have hx : (A₁₁ * A₂₂ - A₁₂ * A₂₁) * x = 0 := by linear_combination A₂₂ * h1 - A₁₂ * h2
  have hy : (A₁₁ * A₂₂ - A₁₂ * A₂₁) * y = 0 := by linear_combination -A₂₁ * h1 + A₁₁ * h2
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

private lemma log_abs_t_bounds :
    0 < Real.log |t1Real| ∧ 0 < Real.log |t2Real| ∧ Real.log |t3Real| < 0 ∧
      Real.log |t1Real| + Real.log |t2Real| + Real.log |t3Real| = 0 := by
  have ht1_gt : 1 < |t1Real| := lt_abs.mpr (Or.inl (by linarith [t1Real_lo]))
  have ht2_gt : 1 < |t2Real| := lt_abs.mpr (Or.inr (by linarith [t2Real_bounds.2]))
  have ht3_pos : 0 < |t3Real| := abs_pos.mpr (by linarith [t3Real_bounds.2])
  have ht3_lt : |t3Real| < 1 :=
    abs_lt.mpr ⟨by linarith [t3Real_bounds.1], by linarith [t3Real_bounds.2]⟩
  have hprod : |t1Real| * |t2Real| * |t3Real| = 1 := by
    have h := sigma_prod_eq_norm t1Elem
    rw [sigma1_t1Elem, sigma2_t1Elem, sigma3_t1Elem, cubicNorm_t1Elem, Int.cast_one] at h
    rw [← abs_mul, ← abs_mul, h, abs_one]
  have hsum : Real.log |t1Real| + Real.log |t2Real| + Real.log |t3Real| = 0 := by
    have h1 : t1Real ≠ 0 := by linarith [t1Real_lo]
    have h2 : t2Real ≠ 0 := by linarith [t2Real_bounds.2]
    have h3 : t3Real ≠ 0 := by linarith [t3Real_bounds.2]
    rw [← Real.log_mul (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2),
      ← Real.log_mul (mul_ne_zero (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2))
        (abs_ne_zero.mpr h3), hprod, Real.log_one]
  exact ⟨Real.log_pos ht1_gt, Real.log_pos ht2_gt, Real.log_neg ht3_pos ht3_lt, hsum⟩

/-- Independence of the fundamental unit powers: $t_1^a t_2^b = 1 \iff a = 0 \wedge b = 0$. -/
lemma t_zpow_eq_one_iff {a b : ℤ} :
    t1Unit ^ a * t2Unit ^ b = 1 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have hval : (t1Unit ^ a * t2Unit ^ b : TzanakisCubicIntˣ).val = 1 := by rw [h]; rfl
  have hs1 := congrArg sigma1 hval
  have hs2 := congrArg sigma2 hval
  rw [Units.val_mul, map_mul, map_one, ringHom_units_zpow, ringHom_units_zpow,
    t1Unit_val, t2Unit_val, sigma1_t1Elem, sigma1_t2Elem] at hs1
  rw [Units.val_mul, map_mul, map_one, ringHom_units_zpow, ringHom_units_zpow,
    t1Unit_val, t2Unit_val, sigma2_t1Elem, sigma2_t2Elem] at hs2
  have ha1 : |t1Real| ^ a * |t2Real| ^ b = 1 := by
    rw [← abs_zpow, ← abs_zpow, ← abs_mul, hs1, abs_one]
  have ha2 : |t2Real| ^ a * |t3Real| ^ b = 1 := by
    rw [← abs_zpow, ← abs_zpow, ← abs_mul, hs2, abs_one]
  have hl1 := congrArg Real.log ha1
  have hl2 := congrArg Real.log ha2
  have ht1 : t1Real ≠ 0 := by linarith [t1Real_lo]
  have ht2 : t2Real ≠ 0 := by linarith [t2Real_bounds.2]
  have ht3 : t3Real ≠ 0 := by linarith [t3Real_bounds.2]
  rw [Real.log_mul (zpow_ne_zero _ (abs_ne_zero.mpr ht1)) (zpow_ne_zero _ (abs_ne_zero.mpr ht2)),
    Real.log_zpow, Real.log_zpow, Real.log_one] at hl1
  rw [Real.log_mul (zpow_ne_zero _ (abs_ne_zero.mpr ht2)) (zpow_ne_zero _ (abs_ne_zero.mpr ht3)),
    Real.log_zpow, Real.log_zpow, Real.log_one] at hl2
  obtain ⟨hL1, hL2, hL3, _⟩ := log_abs_t_bounds
  have hdet :
      Real.log |t1Real| * Real.log |t3Real| - Real.log |t2Real| * Real.log |t2Real| ≠ 0 := by
    nlinarith [sq_nonneg (Real.log |t2Real|)]
  obtain ⟨ha0, hb0⟩ := two_by_two_eq_zero_of_det_ne_zero hdet hl1 hl2
  exact ⟨Int.cast_eq_zero.mp ha0, Int.cast_eq_zero.mp hb0⟩

private lemma sq_le_of_two_mul_log_abs_le {x M : ℝ} (hx : x ≠ 0) (hM : 0 < M)
    (hlog : 2 * Real.log |x| ≤ Real.log M) : x ^ 2 ≤ M := by
  have hlog2 : Real.log (x ^ 2) ≤ Real.log M := by
    rwa [← sq_abs x, Real.log_pow, Nat.cast_ofNat]
  exact (Real.log_le_log_iff (sq_pos_of_ne_zero hx) hM).mp hlog2

private lemma sigma_ne_zero_of_norm_pm_one {x : TzanakisCubicInt}
    (hx : cubicNorm x = 1 ∨ cubicNorm x = -1) :
    sigma1 x ≠ 0 ∧ sigma2 x ≠ 0 ∧ sigma3 x ≠ 0 := by
  have hp := sigma_prod_eq_norm x
  have hne : sigma1 x * sigma2 x * sigma3 x ≠ 0 := by
    rcases hx with h | h <;> rw [h] at hp <;> intro h0 <;> rw [h0] at hp <;> norm_num at hp
  exact ⟨fun h ↦ hne (by rw [h, zero_mul, zero_mul]),
    fun h ↦ hne (by rw [h, mul_zero, zero_mul]), fun h ↦ hne (by rw [h, mul_zero])⟩

private def sumSq4 (b₀ b₁ b₂ : ℤ) : ℤ := b₀ ^ 2 + (b₁ + b₂) ^ 2 + b₁ ^ 2 + b₂ ^ 2

private def toInt5 (i : Fin 5) : ℤ := (i : ℤ) - 2

private def smallUnitCands : List TzanakisCubicInt :=
  [⟨-3, 0, 1⟩, ⟨-2, -1, 1⟩, ⟨-2, 0, 1⟩, ⟨-1, -1, 0⟩, ⟨-1, -1, 1⟩, ⟨-1, 0, 0⟩, ⟨0, -1, 0⟩,
   ⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨1, 1, -1⟩, ⟨1, 1, 0⟩, ⟨2, 0, -1⟩, ⟨2, 1, -1⟩, ⟨3, 0, -1⟩]

private lemma smallUnitCands_exhaustive :
    ∀ i j k : Fin 5,
      let b₀ := toInt5 i; let b₁ := toInt5 j; let b₂ := toInt5 k
      let x : TzanakisCubicInt := ⟨b₀ - 2 * b₂, b₁, b₂⟩
      sumSq4 b₀ b₁ b₂ ≤ 4 → (cubicNorm x = 1 ∨ cubicNorm x = -1) → x ∈ smallUnitCands := by
  decide

private lemma mem_smallUnitCands_repr {x : TzanakisCubicInt} (hx : x ∈ smallUnitCands) :
    ∃ (s a b : ℤ), (s = 1 ∨ s = -1) ∧
      x = s • (t1Unit ^ a * t2Unit ^ b : TzanakisCubicIntˣ).val := by
  have hmem : ∀ w ∈ smallUnitCands,
      w = (1 : ℤ) • (t1Unit ^ (0 : ℤ) * t2Unit ^ (0 : ℤ) : TzanakisCubicIntˣ).val ∨
      w = (-1 : ℤ) • (t1Unit ^ (0 : ℤ) * t2Unit ^ (0 : ℤ) : TzanakisCubicIntˣ).val ∨
      w = (1 : ℤ) • (t1Unit ^ (1 : ℤ) * t2Unit ^ (0 : ℤ) : TzanakisCubicIntˣ).val ∨
      w = (-1 : ℤ) • (t1Unit ^ (1 : ℤ) * t2Unit ^ (0 : ℤ) : TzanakisCubicIntˣ).val ∨
      w = (1 : ℤ) • (t1Unit ^ (0 : ℤ) * t2Unit ^ (1 : ℤ) : TzanakisCubicIntˣ).val ∨
      w = (-1 : ℤ) • (t1Unit ^ (0 : ℤ) * t2Unit ^ (1 : ℤ) : TzanakisCubicIntˣ).val ∨
      w = (1 : ℤ) • (t1Unit ^ (-1 : ℤ) * t2Unit ^ (-1 : ℤ) : TzanakisCubicIntˣ).val ∨
      w = (-1 : ℤ) • (t1Unit ^ (-1 : ℤ) * t2Unit ^ (-1 : ℤ) : TzanakisCubicIntˣ).val ∨
      w = (1 : ℤ) • (t1Unit ^ (-1 : ℤ) * t2Unit ^ (0 : ℤ) : TzanakisCubicIntˣ).val ∨
      w = (-1 : ℤ) • (t1Unit ^ (-1 : ℤ) * t2Unit ^ (0 : ℤ) : TzanakisCubicIntˣ).val ∨
      w = (1 : ℤ) • (t1Unit ^ (0 : ℤ) * t2Unit ^ (-1 : ℤ) : TzanakisCubicIntˣ).val ∨
      w = (-1 : ℤ) • (t1Unit ^ (0 : ℤ) * t2Unit ^ (-1 : ℤ) : TzanakisCubicIntˣ).val ∨
      w = (1 : ℤ) • (t1Unit ^ (1 : ℤ) * t2Unit ^ (1 : ℤ) : TzanakisCubicIntˣ).val ∨
      w = (-1 : ℤ) • (t1Unit ^ (1 : ℤ) * t2Unit ^ (1 : ℤ) : TzanakisCubicIntˣ).val := by
    decide
  rcases hmem x hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨1, 0, 0, Or.inl rfl, h⟩
  · exact ⟨-1, 0, 0, Or.inr rfl, h⟩
  · exact ⟨1, 1, 0, Or.inl rfl, h⟩
  · exact ⟨-1, 1, 0, Or.inr rfl, h⟩
  · exact ⟨1, 0, 1, Or.inl rfl, h⟩
  · exact ⟨-1, 0, 1, Or.inr rfl, h⟩
  · exact ⟨1, -1, -1, Or.inl rfl, h⟩
  · exact ⟨-1, -1, -1, Or.inr rfl, h⟩
  · exact ⟨1, -1, 0, Or.inl rfl, h⟩
  · exact ⟨-1, -1, 0, Or.inr rfl, h⟩
  · exact ⟨1, 0, -1, Or.inl rfl, h⟩
  · exact ⟨-1, 0, -1, Or.inr rfl, h⟩
  · exact ⟨1, 1, 1, Or.inl rfl, h⟩
  · exact ⟨-1, 1, 1, Or.inr rfl, h⟩

/-- **Unit group classification of $\mathbb{Z}[t]/(t^3 - 3 t - 1)$**: every element of cubic
norm $1$ is uniquely of the form $t_1^a t_2^b$ with $a, b \in \mathbb{Z}$. -/
theorem exists_unit_repr_of_cubicNorm_eq_one {u : TzanakisCubicInt} (hu : cubicNorm u = 1) :
    ∃ a b : ℤ, u = (t1Unit ^ a * t2Unit ^ b : TzanakisCubicIntˣ).val := by
  obtain ⟨hL1, hL2, hL3, hLsum⟩ := log_abs_t_bounds
  have hdet :
      Real.log |t1Real| * Real.log |t3Real| - Real.log |t2Real| * Real.log |t2Real| ≠ 0 := by
    nlinarith [sq_nonneg (Real.log |t2Real|)]
  obtain ⟨hs1_ne, hs2_ne, _⟩ := sigma_ne_zero_of_norm_pm_one (Or.inl hu)
  obtain ⟨m, n, r₁, r₂, hr₁, hr₂, heq1, heq2⟩ :=
    solve_two_by_two_round (b₁ := Real.log |sigma1 u|) (b₂ := Real.log |sigma2 u|) hdet
  let v : TzanakisCubicInt := u * (t1Unit ^ m * t2Unit ^ n : TzanakisCubicIntˣ).val
  have hv_norm : cubicNorm v = 1 := by
    have ht := cubicNorm_tPow m n
    rw [Units.val_mul] at ht
    dsimp [v]; rw [cubicNorm_mul, ht, mul_one]; exact hu
  have ht1_ne : t1Real ≠ 0 := by linarith [t1Real_lo]
  have ht2_ne : t2Real ≠ 0 := by linarith [t2Real_bounds.2]
  have ht3_ne : t3Real ≠ 0 := by linarith [t3Real_bounds.2]
  have log_mul_tPow : ∀ (σ : TzanakisCubicInt →+* ℝ) (y₁ y₂ : ℝ),
      σ t1Elem = y₁ → σ t2Elem = y₂ → σ u ≠ 0 → y₁ ≠ 0 → y₂ ≠ 0 →
      Real.log |σ v| = Real.log |σ u| + (m : ℝ) * Real.log |y₁| + (n : ℝ) * Real.log |y₂| := by
    intro σ y₁ y₂ hy1 hy2 hsu hy1_ne hy2_ne
    have habs : |σ v| = |σ u| * |y₁| ^ m * |y₂| ^ n := by
      dsimp [v]
      rw [map_mul, map_mul, ringHom_units_zpow, ringHom_units_zpow,
        t1Unit_val, t2Unit_val, hy1, hy2, abs_mul, abs_mul, abs_zpow, abs_zpow]; ring
    rw [habs, Real.log_mul (mul_ne_zero (abs_ne_zero.mpr hsu)
      (zpow_ne_zero _ (abs_ne_zero.mpr hy1_ne))) (zpow_ne_zero _ (abs_ne_zero.mpr hy2_ne)),
      Real.log_mul (abs_ne_zero.mpr hsu) (zpow_ne_zero _ (abs_ne_zero.mpr hy1_ne)),
      Real.log_zpow, Real.log_zpow]
  have hlog_v1 : Real.log |sigma1 v| = r₁ * Real.log |t1Real| + r₂ * Real.log |t2Real| := by
    rw [log_mul_tPow sigma1 t1Real t2Real sigma1_t1Elem sigma1_t2Elem hs1_ne ht1_ne ht2_ne]
    exact heq1
  have hlog_v2 : Real.log |sigma2 v| = r₁ * Real.log |t2Real| + r₂ * Real.log |t3Real| := by
    rw [log_mul_tPow sigma2 t2Real t3Real sigma2_t1Elem sigma2_t2Elem hs2_ne ht2_ne ht3_ne]
    exact heq2
  obtain ⟨hv1_ne, hv2_ne, hv3_ne⟩ := sigma_ne_zero_of_norm_pm_one (Or.inl hv_norm)
  have hlog_v3 : Real.log |sigma3 v| = r₁ * Real.log |t3Real| + r₂ * Real.log |t1Real| := by
    have hprod_v : |sigma1 v| * |sigma2 v| * |sigma3 v| = 1 := by
      have hp := sigma_prod_eq_norm v
      rw [hv_norm, Int.cast_one] at hp
      rw [← abs_mul, ← abs_mul, hp, abs_one]
    have hlog_sum : Real.log |sigma1 v| + Real.log |sigma2 v| + Real.log |sigma3 v| = 0 := by
      rw [← Real.log_mul (abs_ne_zero.mpr hv1_ne) (abs_ne_zero.mpr hv2_ne),
        ← Real.log_mul (mul_ne_zero (abs_ne_zero.mpr hv1_ne) (abs_ne_zero.mpr hv2_ne))
          (abs_ne_zero.mpr hv3_ne), hprod_v, Real.log_one]
    linear_combination hlog_sum - hlog_v1 - hlog_v2 - (r₁ + r₂) * hLsum
  have hr1_le := (abs_le.mp hr₁).2; have hr1_ge := (abs_le.mp hr₁).1
  have hr2_le := (abs_le.mp hr₂).2; have hr2_ge := (abs_le.mp hr₂).1
  have hv1_sq : sigma1 v ^ 2 ≤ |t1Real| * |t2Real| := by
    apply sq_le_of_two_mul_log_abs_le hv1_ne (mul_pos (abs_pos.mpr ht1_ne) (abs_pos.mpr ht2_ne))
    rw [Real.log_mul (abs_ne_zero.mpr ht1_ne) (abs_ne_zero.mpr ht2_ne), hlog_v1]; nlinarith
  have hv2_sq : sigma2 v ^ 2 ≤ |t2Real| / |t3Real| := by
    apply sq_le_of_two_mul_log_abs_le hv2_ne (div_pos (abs_pos.mpr ht2_ne) (abs_pos.mpr ht3_ne))
    rw [Real.log_div (abs_ne_zero.mpr ht2_ne) (abs_ne_zero.mpr ht3_ne), hlog_v2]; nlinarith
  have hv3_sq : sigma3 v ^ 2 ≤ |t1Real| / |t3Real| := by
    apply sq_le_of_two_mul_log_abs_le hv3_ne (div_pos (abs_pos.mpr ht1_ne) (abs_pos.mpr ht3_ne))
    rw [Real.log_div (abs_ne_zero.mpr ht1_ne) (abs_ne_zero.mpr ht3_ne), hlog_v3]; nlinarith
  have ht1_abs : |t1Real| ≤ 18794 / 10000 := by
    rw [abs_of_nonneg (by linarith [t1Real_lo])]; exact t1Real_hi
  have ht2_abs : |t2Real| ≤ 1533 / 1000 := by
    rw [abs_of_nonpos (by linarith [t2Real_bounds.2])]; linarith [t2Real_bounds.1]
  have ht3_abs : 347 / 1000 ≤ |t3Real| := by
    rw [abs_of_nonpos (by linarith [t3Real_bounds.2])]; linarith [t3Real_bounds.2]
  have htr_lt : (cubicTrace (v ^ 2) : ℝ) < 15 := by
    rw [← sigma_sq_sum_eq_trace_sq v]
    have hb1 : |t1Real| * |t2Real| ≤ (18794 / 10000 : ℝ) * (1533 / 1000) := by
      nlinarith [abs_nonneg t1Real, abs_nonneg t2Real]
    have hb2 : |t2Real| / |t3Real| ≤ (1533 / 1000 : ℝ) / (347 / 1000) := by
      rw [div_le_div_iff₀ (abs_pos.mpr ht3_ne) (by norm_num)]; nlinarith [abs_nonneg t2Real]
    have hb3 : |t1Real| / |t3Real| ≤ (18794 / 10000 : ℝ) / (347 / 1000) := by
      rw [div_le_div_iff₀ (abs_pos.mpr ht3_ne) (by norm_num)]; nlinarith [abs_nonneg t1Real]
    linarith
  have htr_int : cubicTrace (v ^ 2) < 15 := by exact_mod_cast htr_lt
  rw [cubicTrace_sq] at htr_int
  set b₀ : ℤ := v.a₀ + 2 * v.a₂
  have hsum4 : sumSq4 b₀ v.a₁ v.a₂ ≤ 4 := by dsimp [sumSq4]; omega
  have hb0_abs : -2 ≤ b₀ ∧ b₀ ≤ 2 := by
    dsimp [sumSq4] at hsum4
    constructor <;> nlinarith [sq_nonneg (v.a₁ + v.a₂), sq_nonneg v.a₁, sq_nonneg v.a₂]
  have ha1_abs : -2 ≤ v.a₁ ∧ v.a₁ ≤ 2 := by
    dsimp [sumSq4] at hsum4
    constructor <;> nlinarith [sq_nonneg b₀, sq_nonneg (v.a₁ + v.a₂), sq_nonneg v.a₂]
  have ha2_abs : -2 ≤ v.a₂ ∧ v.a₂ ≤ 2 := by
    dsimp [sumSq4] at hsum4
    constructor <;> nlinarith [sq_nonneg b₀, sq_nonneg (v.a₁ + v.a₂), sq_nonneg v.a₁]
  have hto5 : ∀ z : ℤ, -2 ≤ z → z ≤ 2 → ∃ i : Fin 5, toInt5 i = z := fun z hz1 hz2 ↦
    ⟨⟨(z + 2).toNat, by omega⟩, (by simp only [toInt5]; omega)⟩
  obtain ⟨i, hi⟩ := hto5 b₀ hb0_abs.1 hb0_abs.2
  obtain ⟨j, hj⟩ := hto5 v.a₁ ha1_abs.1 ha1_abs.2
  obtain ⟨k, hk⟩ := hto5 v.a₂ ha2_abs.1 ha2_abs.2
  have hv_eq : v = ⟨toInt5 i - 2 * toInt5 k, toInt5 j, toInt5 k⟩ := by
    rw [hi, hj, hk]
    ext
    · dsimp [b₀]; ring
    · rfl
    · rfl
  have hv_mem : v ∈ smallUnitCands := by
    rw [hv_eq]
    exact smallUnitCands_exhaustive i j k
      (by rw [hi, hj, hk]; exact hsum4) (Or.inl (by rw [← hv_eq]; exact hv_norm))
  obtain ⟨s, p, q, hs, hvpq⟩ := mem_smallUnitCands_repr hv_mem
  have hs3 : s ^ 3 = 1 := by
    have := congrArg cubicNorm hvpq
    rw [hv_norm, cubicNorm_zsmul, cubicNorm_tPow, mul_one] at this; exact this.symm
  have hs1 : s = 1 := by
    rcases hs with rfl | rfl
    · rfl
    · norm_num at hs3
  subst hs1
  rw [one_smul] at hvpq
  refine ⟨p - m, q - n, ?_⟩
  have hinv : (t1Unit ^ m * t2Unit ^ n : TzanakisCubicIntˣ).val *
      ((t1Unit ^ m * t2Unit ^ n)⁻¹ : TzanakisCubicIntˣ).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hu_eq : u = v * ((t1Unit ^ m * t2Unit ^ n)⁻¹ : TzanakisCubicIntˣ).val := by
    dsimp [v]; rw [← Units.val_mul, mul_assoc, hinv, mul_one]
  rw [hu_eq, hvpq, ← Units.val_mul]
  congr 1; rw [mul_inv, zpow_sub, zpow_sub]; ac_rfl

/-! ### Step 2: `T`-orbit reduction, Siegel relation, and parity exclusion -/

private lemma t_orbit_identity (x y : ℤ) :
    (⟨-x - y, -x, 0⟩ : TzanakisCubicInt) = t1Elem * t2Elem * tau (tau ⟨x, -y, 0⟩) := by
  ext <;> simp [t1Elem, t2Elem] <;> ring

private lemma siegel_identity (x y : ℤ) :
    (t1Unit⁻¹ : TzanakisCubicIntˣ).val * ⟨x, -y, 0⟩ + tau ⟨x, -y, 0⟩ +
      t2Elem * tau (tau ⟨x, -y, 0⟩) = 0 := by
  have ht1_inv : (t1Unit⁻¹ : TzanakisCubicIntˣ).val = ⟨-3, 0, 1⟩ := by ext <;> decide
  rw [ht1_inv]; ext <;> simp [t2Elem, t1Elem] <;> ring

private lemma zpow_neg_of_odd {r : ℝ} (hr : r < 0) {k : ℤ} (hk : Odd k) : r ^ k < 0 := by
  rcases hk with ⟨c, rfl⟩
  rw [zpow_add₀ hr.ne, zpow_one, show 2 * c = c * 2 by ring, zpow_mul]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (zpow_ne_zero c hr.ne)) hr

private lemma zpow_pos_of_even {r : ℝ} (hr : r ≠ 0) {k : ℤ} (hk : Even k) : 0 < r ^ k := by
  rcases hk with ⟨c, rfl⟩
  rw [show c + c = c * 2 by ring, zpow_mul]
  exact sq_pos_of_ne_zero (zpow_ne_zero c hr)

private lemma not_even_odd_of_sol {x y a b : ℤ}
    (hu : (⟨x, -y, 0⟩ : TzanakisCubicInt) = (t1Unit ^ a * t2Unit ^ b : TzanakisCubicIntˣ).val)
    (ha : Even a) (hb : Odd b) : False := by
  have hs := congrArg sigma1 (siegel_identity x y)
  simp only [map_add, map_mul, map_zero, hu, Units.val_mul] at hs
  have ht1_inv : sigma1 (t1Unit⁻¹ : TzanakisCubicIntˣ).val = t1Real⁻¹ := by
    have h1 := congrArg sigma1 (show (t1Unit⁻¹ : TzanakisCubicIntˣ).val * t1Elem = 1 from
      by rw [← t1Unit_val, ← Units.val_mul, inv_mul_cancel, Units.val_one])
    rw [map_mul, map_one, sigma1_t1Elem] at h1; exact eq_inv_of_mul_eq_one_left h1
  have ht1_pos : 0 < t1Real := by linarith [t1Real_lo]
  have ht2_neg : t2Real < 0 := by linarith [t2Real_bounds.2]
  have ht3_neg : t3Real < 0 := by linarith [t3Real_bounds.2]
  have h1 : sigma1 (t1Unit⁻¹ : TzanakisCubicIntˣ).val *
      (sigma1 (t1Unit ^ a : TzanakisCubicIntˣ).val *
        sigma1 (t2Unit ^ b : TzanakisCubicIntˣ).val) < 0 := by
    rw [ht1_inv, ringHom_units_zpow, ringHom_units_zpow, t1Unit_val, t2Unit_val,
      sigma1_t1Elem, sigma1_t2Elem]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr ht1_pos)
      (mul_neg_of_pos_of_neg (zpow_pos ht1_pos a) (zpow_neg_of_odd ht2_neg hb))
  have h2 : sigma1 (tau (t1Unit ^ a : TzanakisCubicIntˣ).val) *
      sigma1 (tau (t2Unit ^ b : TzanakisCubicIntˣ).val) < 0 := by
    change sigma2 (t1Unit ^ a : TzanakisCubicIntˣ).val *
      sigma2 (t2Unit ^ b : TzanakisCubicIntˣ).val < 0
    rw [ringHom_units_zpow, ringHom_units_zpow, t1Unit_val, t2Unit_val,
      sigma2_t1Elem, sigma2_t2Elem]
    exact mul_neg_of_pos_of_neg (zpow_pos_of_even ht2_neg.ne ha) (zpow_neg_of_odd ht3_neg hb)
  have h3 : sigma1 t2Elem * (sigma1 (tau (tau (t1Unit ^ a : TzanakisCubicIntˣ).val)) *
      sigma1 (tau (tau (t2Unit ^ b : TzanakisCubicIntˣ).val))) < 0 := by
    change sigma1 t2Elem * (sigma3 (t1Unit ^ a : TzanakisCubicIntˣ).val *
      sigma3 (t2Unit ^ b : TzanakisCubicIntˣ).val) < 0
    rw [sigma1_t2Elem, ringHom_units_zpow, ringHom_units_zpow, t1Unit_val, t2Unit_val,
      sigma3_t1Elem, sigma3_t2Elem]
    exact mul_neg_of_neg_of_pos ht2_neg
      (mul_pos (zpow_pos_of_even ht3_neg.ne ha) (zpow_pos ht1_pos b))
  linarith

/-- **$T$-orbit square reduction**: every integer solution $(x, y)$ of $x^3 - 3 x y^2 - y^3 = 1$
lies in the $T$-orbit of a pair $(x_0, y_0)$ with $x_0 - y_0 t_1 = X_1^2$ for some unit
$X_1 = t_1^c t_2^d \in \mathbb{Z}[t]^\times$. -/
theorem exists_orbit_even_rep {x y : ℤ} (h : x ^ 3 - 3 * x * y ^ 2 - y ^ 3 = 1) :
    ∃ x₀ y₀ c d : ℤ,
      ((x = x₀ ∧ y = y₀) ∨ (x = y₀ ∧ y = -x₀ - y₀) ∨ (x = -x₀ - y₀ ∧ y = x₀)) ∧
      (⟨x₀, -y₀, 0⟩ : TzanakisCubicInt) =
        ((t1Unit ^ c * t2Unit ^ d : TzanakisCubicIntˣ) ^ 2).val := by
  have hnorm : cubicNorm ⟨x, -y, 0⟩ = 1 := by rw [cubicNorm_mk_zero]; exact h
  obtain ⟨a, b, hab⟩ := exists_unit_repr_of_cubicNorm_eq_one hnorm
  have hstep : ∀ u₁ u₂ p q : ℤ,
      (⟨u₁, -u₂, 0⟩ : TzanakisCubicInt) = (t1Unit ^ p * t2Unit ^ q : TzanakisCubicIntˣ).val →
      (⟨-u₁ - u₂, -u₁, 0⟩ : TzanakisCubicInt) =
        (t1Unit ^ (1 - p + q) * t2Unit ^ (1 - p) : TzanakisCubicIntˣ).val := by
    intro u₁ u₂ p q hu
    have htau2 : ∀ w : TzanakisCubicIntˣ, tau (tau w.val) = (tauUnit (tauUnit w)).val := fun _ ↦ rfl
    have ht3 : t3Unit = t1Unit⁻¹ * t2Unit⁻¹ := by
      have hm := t1Unit_mul_t2Unit_mul_t3Unit
      calc t3Unit = (t1Unit * t2Unit)⁻¹ * ((t1Unit * t2Unit) * t3Unit) := by group
        _ = (t1Unit * t2Unit)⁻¹ * 1 := by rw [hm]
        _ = t1Unit⁻¹ * t2Unit⁻¹ := by rw [mul_inv, mul_one, mul_comm]
    rw [t_orbit_identity, hu, htau2 (t1Unit ^ p * t2Unit ^ q)]
    simp only [map_mul, map_zpow, tauUnit_t1Unit, tauUnit_t2Unit, tauUnit_t3Unit]
    rw [ht3]
    simp only [← t1Unit_val, ← t2Unit_val, ← Units.val_mul]
    congr 1; simp only [mul_zpow, inv_zpow, zpow_sub, zpow_add, zpow_one]; ac_rfl
  have hsq_eq : ∀ c d : ℤ,
      t1Unit ^ (c + c) * t2Unit ^ (d + d) = (t1Unit ^ c * t2Unit ^ d) ^ 2 := fun c d ↦ by
    rw [mul_pow, show c + c = c * 2 by ring, show d + d = d * 2 by ring,
      zpow_mul, zpow_mul, zpow_two, zpow_two, ← sq, ← sq]
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
  · rcases ha with ⟨c, rfl⟩; rcases hb with ⟨d, rfl⟩
    exact ⟨x, y, c, d, Or.inl ⟨rfl, rfl⟩, by rw [hab, hsq_eq]⟩
  · exact False.elim (not_even_odd_of_sol hab ha hb)
  · have h1 := hstep x y a b hab
    have h1a : Even (1 - a + b) := by
      rcases ha with ⟨k, rfl⟩; rcases hb with ⟨l, rfl⟩; exact ⟨-k + l, by ring⟩
    have h1b : Even (1 - a) := by rcases ha with ⟨k, rfl⟩; exact ⟨-k, by ring⟩
    rcases h1a with ⟨c, hc⟩; rcases h1b with ⟨d, hd⟩
    exact ⟨-x - y, x, c, d, Or.inr (Or.inl ⟨by ring, by ring⟩), by rw [h1, hc, hd, hsq_eq]⟩
  · have h1 := hstep x y a b hab
    have h2 := hstep (-x - y) x (1 - a + b) (1 - a) h1
    have h2' : (⟨y, -(-x - y), 0⟩ : TzanakisCubicInt) =
        (t1Unit ^ (1 - (1 - a + b) + (1 - a)) * t2Unit ^ (1 - (1 - a + b)) :
          TzanakisCubicIntˣ).val := by
      simpa [show -(-x - y) - x = y by ring] using h2
    have h2a : Even (1 - (1 - a + b) + (1 - a)) := by
      rcases hb with ⟨l, rfl⟩; exact ⟨-l, by ring⟩
    have h2b : Even (1 - (1 - a + b)) := by
      rcases ha with ⟨k, rfl⟩; rcases hb with ⟨l, rfl⟩; exact ⟨k - l, by ring⟩
    rcases h2a with ⟨c, hc⟩; rcases h2b with ⟨d, hd⟩
    exact ⟨y, -x - y, c, d, Or.inr (Or.inr ⟨by ring, by ring⟩), by rw [h2', hc, hd, hsq_eq]⟩

/-- **Siegel's quadratic unit relation**: if $X_1^2 = x_0 - y_0 t_1$ and $N(X_1) = 1$, then
$Y := \tau^2(X_1) X_1^{-1}$ and $Z := \tau(X_1) X_1^{-1}$ satisfy
$Y^2 + t_2^{-1} Z^2 = 1 + t_2^{-1}$, $Y = Z \tau(Z)$, and $Y Z = X_1^{-3}$. -/
theorem t2_mul_yz_eq_one_add_t2_inv {x₀ y₀ : ℤ} (X₁ : TzanakisCubicIntˣ)
    (hX₁ : (X₁.val) ^ 2 = ⟨x₀, -y₀, 0⟩) (hnorm : cubicNorm X₁.val = 1) :
    let Y := tauUnit (tauUnit X₁) * X₁⁻¹
    let Z := tauUnit X₁ * X₁⁻¹
    Y.val ^ 2 + (t2Unit⁻¹ : TzanakisCubicIntˣ).val * Z.val ^ 2 =
      1 + (t2Unit⁻¹ : TzanakisCubicIntˣ).val ∧
    Y = Z * tauUnit Z ∧
    Y * Z = X₁⁻¹ ^ 3 := by
  intro Y Z
  have hinvX : X₁.val * (X₁⁻¹ : TzanakisCubicIntˣ).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h1 : Y.val ^ 2 + (t2Unit⁻¹ : TzanakisCubicIntˣ).val * Z.val ^ 2 =
      1 + (t2Unit⁻¹ : TzanakisCubicIntˣ).val := by
    have hs := siegel_identity x₀ y₀
    rw [← hX₁] at hs
    have hs' := congrArg
      (fun w ↦ (t2Unit⁻¹ : TzanakisCubicIntˣ).val * (X₁⁻¹ : TzanakisCubicIntˣ).val ^ 2 * w) hs
    simp only [mul_zero, mul_add] at hs'
    have ht3 : t3Unit = t2Unit⁻¹ * t1Unit⁻¹ := by
      have hm := t1Unit_mul_t2Unit_mul_t3Unit
      calc t3Unit = (t1Unit * t2Unit)⁻¹ * ((t1Unit * t2Unit) * t3Unit) := by group
        _ = t2Unit⁻¹ * t1Unit⁻¹ := by rw [hm]; group
    have hA : (t2Unit⁻¹ : TzanakisCubicIntˣ).val * (X₁⁻¹ : TzanakisCubicIntˣ).val ^ 2 *
        ((t1Unit⁻¹ : TzanakisCubicIntˣ).val * X₁.val ^ 2) = (t3Unit : TzanakisCubicIntˣ).val := by
      rw [ht3, Units.val_mul]
      linear_combination (t2Unit⁻¹ : TzanakisCubicIntˣ).val * (t1Unit⁻¹ : TzanakisCubicIntˣ).val *
        ((X₁⁻¹ : TzanakisCubicIntˣ).val * X₁.val + 1) * hinvX
    have hB : (t2Unit⁻¹ : TzanakisCubicIntˣ).val * (X₁⁻¹ : TzanakisCubicIntˣ).val ^ 2 *
        tau (X₁.val ^ 2) = (t2Unit⁻¹ : TzanakisCubicIntˣ).val * Z.val ^ 2 := by
      have hz : Z.val = tau X₁.val * (X₁⁻¹ : TzanakisCubicIntˣ).val := rfl
      rw [hz, map_pow]; ring
    have hC : (t2Unit⁻¹ : TzanakisCubicIntˣ).val * (X₁⁻¹ : TzanakisCubicIntˣ).val ^ 2 *
        (t2Elem * tau (tau (X₁.val ^ 2))) = Y.val ^ 2 := by
      have hy : Y.val = tau (tau X₁.val) * (X₁⁻¹ : TzanakisCubicIntˣ).val := rfl
      have ht2i : (t2Unit⁻¹ : TzanakisCubicIntˣ).val * t2Elem = 1 := by
        rw [← t2Unit_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hy, map_pow, map_pow]
      linear_combination (tau (tau X₁.val) * (X₁⁻¹ : TzanakisCubicIntˣ).val) ^ 2 * ht2i
    have hadd : (1 : TzanakisCubicInt) + (t2Unit⁻¹ : TzanakisCubicIntˣ).val =
        -(t3Unit : TzanakisCubicIntˣ).val := by ext <;> decide
    rw [hA, hB, hC] at hs'
    linear_combination hs' - hadd
  refine ⟨h1, ?_, ?_⟩
  · apply Units.ext
    dsimp [Y, Z]
    simp only [Units.val_mul, map_mul, map_inv]
    have hinv_t : (tauUnit X₁).val * ((tauUnit X₁)⁻¹ : TzanakisCubicIntˣ).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    linear_combination -(tauUnit (tauUnit X₁)).val * (X₁⁻¹ : TzanakisCubicIntˣ).val * hinv_t
  · apply Units.ext
    dsimp [Y, Z]
    have hm := mul_tau_mul_tau_tau X₁.val
    rw [hnorm, Int.cast_one] at hm
    change tau (tau X₁.val) * (X₁⁻¹ : TzanakisCubicIntˣ).val *
        (tau X₁.val * (X₁⁻¹ : TzanakisCubicIntˣ).val) = (X₁⁻¹ : TzanakisCubicIntˣ).val ^ 3
    linear_combination (X₁⁻¹ : TzanakisCubicIntˣ).val ^ 3 * hm -
      tau (tau X₁.val) * tau X₁.val * (X₁⁻¹ : TzanakisCubicIntˣ).val ^ 2 * hinvX

end TzanakisCubic

end NumberTheory
