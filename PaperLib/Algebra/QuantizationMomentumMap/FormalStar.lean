module

public import PaperLib.Algebra.QuantizationMomentumMap.SemiclassicalLimit
public import PaperLib.RingTheory.DifferentialOperator.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal Star Products and Saturated Deformation Subalgebras

Given a commutative `R`-algebra `P` and `R`-bilinear cochains `c : ℕ → P →ₗ[R] P →ₗ[R] P`, `c`
defines a normalized associative formal star product on `FormalStarSeries c` (wrapping Mathlib's
`PowerSeries P`) whenever `c 0 = LinearMap.mul R P`, higher cochains `c (m + 1)` vanish on `1`,
and Gerstenhaber's associativity identities hold at every order `n`.

This module develops:
- normalized star-product cochains (`LinearMap.IsStarProductCoeffs`) and bidifferential star
  products (`LinearMap.IsBidifferentialStarProduct`) relative to `TauCeti.differentialOperators`;
- the nominal wrapper `FormalStarSeries c` over `PowerSeries P` with diamond-free `Ring`,
  `Algebra R`, `Algebra R[X]`, and `IsScalarTower R R[X]` instances, central regular parameter
  `FormalStarSeries.formalParam c`, `R`-linear constant-series inclusion `constLinear c`, and
  specialization `FormalStarSeries.evalZero c`;
- verification that `evalZero c` is a central-regular quantization whose semiclassical bracket is
  `FormalStarSeries.starPoissonBracket c` (`c 1 - (c 1).flip`), plus invertibility of
  `formalParam c - algebraMap R _ r` for units `r : R`;
- `ħ`-saturation (`FormalStarSeries.IsParamSaturated`) for `R[X]`-subalgebras containing constant
  series, proving `S ⧸ ħ S ≃ₐ[R] P` (and `IsCentralRegularQuantization` / `ker = ħ S`)
  **iff** `S` is `ħ`-saturated, together with the non-unit proper-subalgebra criterion;
- `[Nontrivial R]` witnesses: the classical commutative bidifferential star product, a normalized
  non-bidifferential star product on `ℕ → R`, and the non-saturated subdiagonal subalgebra
  `FormalStarSeries.subdiagSubalgebra R`.

## Main declarations

- `LinearMap.IsStarProductCoeffs`, `LinearMap.IsBidifferentialStarProduct`: normalized associative
  and bidifferential star-product cochain predicates.
- `FormalStarSeries`: nominal wrapper around `PowerSeries P` carrying the star-product `Ring`,
  `Algebra R`, and `Algebra R[X]` instances under `[Fact (LinearMap.IsStarProductCoeffs c)]`.
- `FormalStarSeries.formalParam`, `FormalStarSeries.constLinear`, `FormalStarSeries.evalZero`,
  `FormalStarSeries.starPoissonBracket`: parameter, constant-series map, `ħ = 0` specialization,
  and skew-symmetrized first-order bracket.
- `FormalStarSeries.isCentralRegularQuantization_evalZero`,
  `FormalStarSeries.isUnit_sub_param_of_isUnit`: semiclassical limit and scalar-shift units.
- `FormalStarSeries.IsParamSaturated`, `FormalStarSeries.restrictEvalZero`,
  `FormalStarSeries.ker_restrictEvalZero_eq_asIdeal_iff`,
  `FormalStarSeries.isCentralRegularQuantization_restrictEvalZero_iff`,
  `FormalStarSeries.quotLiftEvalZero_bijective_iff`,
  `FormalStarSeries.quotEquivOfIsParamSaturated`, `FormalStarSeries.ne_top_of_not_isUnit_sub_param`:
  `ħ`-saturation equivalence and proper-subalgebra criterion for `R[X]`-subalgebras.
- `LinearMap.classicalStarCoeffs`, `LinearMap.projectionStarCoeffs`,
  `FormalStarSeries.subdiagSubalgebra`: positive and separating `[Nontrivial R]` witnesses.
-/

public section

namespace LinearMap

section StarProductCoeffs

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- A sequence `c : ℕ → P →ₗ[R] P →ₗ[R] P` of `R`-bilinear maps on a commutative `R`-algebra
`P` forms **normalized star-product cochains** if `c 0 = LinearMap.mul R P`, every higher
cochain `c (m + 1)` vanishes when either input is `1`, and Gerstenhaber's associativity
identity holds at every order `n`. -/
def IsStarProductCoeffs (c : ℕ → P →ₗ[R] P →ₗ[R] P) : Prop :=
  c 0 = LinearMap.mul R P ∧ (∀ m a, c (m + 1) 1 a = 0) ∧ (∀ m a, c (m + 1) a 1 = 0) ∧
    ∀ n a b d, ∑ i ∈ Finset.antidiagonal n, c i.1 (c i.2 a b) d =
      ∑ i ∈ Finset.antidiagonal n, c i.1 a (c i.2 b d)

/-- Definitional unfolding of `LinearMap.IsStarProductCoeffs`. -/
theorem isStarProductCoeffs_def (c : ℕ → P →ₗ[R] P →ₗ[R] P) :
    IsStarProductCoeffs c =
      (c 0 = LinearMap.mul R P ∧ (∀ m a, c (m + 1) 1 a = 0) ∧ (∀ m a, c (m + 1) a 1 = 0) ∧
        ∀ n a b d, ∑ i ∈ Finset.antidiagonal n, c i.1 (c i.2 a b) d =
          ∑ i ∈ Finset.antidiagonal n, c i.1 a (c i.2 b d)) :=
  (rfl)

/-- Equivalence characterizing `LinearMap.IsStarProductCoeffs`. -/
@[grind =]
theorem isStarProductCoeffs_iff {c : ℕ → P →ₗ[R] P →ₗ[R] P} :
    IsStarProductCoeffs c ↔
      c 0 = LinearMap.mul R P ∧ (∀ m a, c (m + 1) 1 a = 0) ∧ (∀ m a, c (m + 1) a 1 = 0) ∧
        ∀ n a b d, ∑ i ∈ Finset.antidiagonal n, c i.1 (c i.2 a b) d =
          ∑ i ∈ Finset.antidiagonal n, c i.1 a (c i.2 b d) :=
  Iff.rfl

namespace IsStarProductCoeffs

/-- Zeroth cochain equality `c 0 = LinearMap.mul R P`. -/
theorem coeff_zero {c : ℕ → P →ₗ[R] P →ₗ[R] P} (hc : IsStarProductCoeffs c) :
    c 0 = LinearMap.mul R P := hc.1

/-- Pointwise evaluation `c 0 a b = a * b` at order `0`. -/
theorem coeff_zero_apply {c : ℕ → P →ₗ[R] P →ₗ[R] P} (hc : IsStarProductCoeffs c)
    (a b : P) : c 0 a b = a * b := by rw [hc.coeff_zero, LinearMap.mul_apply']

/-- Normalized vanishing `c (m + 1) 1 a = 0` on the left unit. -/
theorem one_left_succ {c : ℕ → P →ₗ[R] P →ₗ[R] P} (hc : IsStarProductCoeffs c)
    (m : ℕ) (a : P) : c (m + 1) 1 a = 0 := hc.2.1 m a

/-- Normalized vanishing `c (m + 1) a 1 = 0` on the right unit. -/
theorem one_right_succ {c : ℕ → P →ₗ[R] P →ₗ[R] P} (hc : IsStarProductCoeffs c)
    (m : ℕ) (a : P) : c (m + 1) a 1 = 0 := hc.2.2.1 m a

/-- Gerstenhaber's associativity identity at order `n`. -/
theorem assoc {c : ℕ → P →ₗ[R] P →ₗ[R] P} (hc : IsStarProductCoeffs c)
    (n : ℕ) (a b d : P) :
    ∑ i ∈ Finset.antidiagonal n, c i.1 (c i.2 a b) d =
      ∑ i ∈ Finset.antidiagonal n, c i.1 a (c i.2 b d) := hc.2.2.2 n a b d

/-- Vanishing of `c (m + 1)` on `algebraMap R P r` in the left argument. -/
theorem algebraMap_left_succ {c : ℕ → P →ₗ[R] P →ₗ[R] P} (hc : IsStarProductCoeffs c)
    (m : ℕ) (r : R) (a : P) : c (m + 1) (algebraMap R P r) a = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, hc.one_left_succ, smul_zero]

/-- Vanishing of `c (m + 1)` on `algebraMap R P r` in the right argument. -/
theorem algebraMap_right_succ {c : ℕ → P →ₗ[R] P →ₗ[R] P} (hc : IsStarProductCoeffs c)
    (m : ℕ) (a : P) (r : R) : c (m + 1) a (algebraMap R P r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hc.one_right_succ, smul_zero]

/-- Any higher normalized star-product cochain `c (m + 1)` whose partial maps `c (m + 1) a`
all have Grothendieck differential order `0` vanishes identically. -/
theorem eq_zero_of_succ_mem_differentialOperators_zero {c : ℕ → P →ₗ[R] P →ₗ[R] P}
    (hc : IsStarProductCoeffs c) {m : ℕ}
    (hord : ∀ a : P, c (m + 1) a ∈ TauCeti.differentialOperators R P P P 0) (a b : P) :
    c (m + 1) a b = 0 := by
  rw [DifferentialOperator.apply_eq_smul_one_of_mem_zero (hord a) b, hc.one_right_succ, smul_zero]

end IsStarProductCoeffs

/-- A sequence `c : ℕ → P →ₗ[R] P →ₗ[R] P` defines a **bidifferential star product** if it
satisfies `IsStarProductCoeffs c` and for each order `m` there exist differential orders `k, l`
bounding `c m a` and `(c m).flip b` uniformly across all `a, b : P`. -/
def IsBidifferentialStarProduct (c : ℕ → P →ₗ[R] P →ₗ[R] P) : Prop :=
  IsStarProductCoeffs c ∧ ∀ m : ℕ, ∃ k l : ℕ, ∀ a b : P,
    c m a ∈ TauCeti.differentialOperators R P P P k ∧
      (c m).flip b ∈ TauCeti.differentialOperators R P P P l

/-- Definitional unfolding of `LinearMap.IsBidifferentialStarProduct`. -/
theorem isBidifferentialStarProduct_def (c : ℕ → P →ₗ[R] P →ₗ[R] P) :
    IsBidifferentialStarProduct c =
      (IsStarProductCoeffs c ∧ ∀ m : ℕ, ∃ k l : ℕ, ∀ a b : P,
        c m a ∈ TauCeti.differentialOperators R P P P k ∧
          (c m).flip b ∈ TauCeti.differentialOperators R P P P l) :=
  (rfl)

/-- Equivalence characterizing `LinearMap.IsBidifferentialStarProduct`. -/
@[grind =]
theorem isBidifferentialStarProduct_iff {c : ℕ → P →ₗ[R] P →ₗ[R] P} :
    IsBidifferentialStarProduct c ↔
      IsStarProductCoeffs c ∧ ∀ m : ℕ, ∃ k l : ℕ, ∀ a b : P,
        c m a ∈ TauCeti.differentialOperators R P P P k ∧
          (c m).flip b ∈ TauCeti.differentialOperators R P P P l :=
  Iff.rfl

/-- Underlying `IsStarProductCoeffs` property of a bidifferential star product. -/
theorem IsBidifferentialStarProduct.isStarProductCoeffs {c : ℕ → P →ₗ[R] P →ₗ[R] P}
    (hc : IsBidifferentialStarProduct c) : IsStarProductCoeffs c := hc.1

/-- Uniform differential-order bounds at order `m` for a bidifferential star product. -/
theorem IsBidifferentialStarProduct.bidifferential {c : ℕ → P →ₗ[R] P →ₗ[R] P}
    (hc : IsBidifferentialStarProduct c) (m : ℕ) :
    ∃ k l : ℕ, ∀ a b : P, c m a ∈ TauCeti.differentialOperators R P P P k ∧
      (c m).flip b ∈ TauCeti.differentialOperators R P P P l := hc.2 m

end StarProductCoeffs

end LinearMap

/-- The formal star-product deformation algebra associated with cochains
`c : ℕ → P →ₗ[R] P →ₗ[R] P` on a commutative `R`-algebra `P`, wrapping `PowerSeries P` as a
nominal structure to prevent typeclass diamonds. -/
@[ext]
structure FormalStarSeries {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (c : ℕ → P →ₗ[R] P →ₗ[R] P) where
  /-- The underlying formal power series with coefficients in `P`. -/
  toPowerSeries : PowerSeries P

namespace FormalStarSeries

open scoped Polynomial

section AdditiveAndModule

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
  {c : ℕ → P →ₗ[R] P →ₗ[R] P}

/-- The `n`-th coefficient `fₙ : P` of a formal star series `f = ∑ fₙ ħⁿ`. -/
noncomputable def coeff (n : ℕ) (f : FormalStarSeries c) : P :=
  PowerSeries.coeff n f.toPowerSeries

/-- Definitional unfolding of `FormalStarSeries.coeff`. -/
theorem coeff_def (n : ℕ) (f : FormalStarSeries c) :
    f.coeff n = PowerSeries.coeff n f.toPowerSeries := (rfl)

@[simp, grind =]
theorem coeff_mk (n : ℕ) (φ : PowerSeries P) :
    ({ toPowerSeries := φ } : FormalStarSeries c).coeff n = PowerSeries.coeff n φ := (rfl)

/-- Two formal star series are equal if and only if all of their coefficients agree. -/
theorem ext_coeff {f g : FormalStarSeries c} (h : ∀ n : ℕ, f.coeff n = g.coeff n) : f = g :=
  FormalStarSeries.ext (PowerSeries.ext h)

@[simp]
theorem toPowerSeries_inj {f g : FormalStarSeries c} :
    f.toPowerSeries = g.toPowerSeries ↔ f = g :=
  ⟨fun h ↦ FormalStarSeries.ext h, congrArg toPowerSeries⟩

/-- Nontriviality of `FormalStarSeries c` inherited from `[Nontrivial P]`. -/
instance instNontrivial [Nontrivial P] : Nontrivial (FormalStarSeries c) :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by
    have h0 := congrArg (fun f : FormalStarSeries c ↦ PowerSeries.coeff 0 f.toPowerSeries) h
    simp at h0⟩⟩

/-- Additive abelian group structure on `FormalStarSeries c` inherited from `PowerSeries P`. -/
noncomputable instance instAddCommGroup : AddCommGroup (FormalStarSeries c) where
  zero := ⟨0⟩
  add f g := ⟨f.toPowerSeries + g.toPowerSeries⟩
  neg f := ⟨-f.toPowerSeries⟩
  sub f g := ⟨f.toPowerSeries - g.toPowerSeries⟩
  nsmul n f := ⟨n • f.toPowerSeries⟩
  zsmul z f := ⟨z • f.toPowerSeries⟩
  add_assoc _ _ _ := FormalStarSeries.ext (add_assoc _ _ _)
  zero_add _ := FormalStarSeries.ext (zero_add _)
  add_zero _ := FormalStarSeries.ext (add_zero _)
  neg_add_cancel _ := FormalStarSeries.ext (neg_add_cancel _)
  add_comm _ _ := FormalStarSeries.ext (add_comm _ _)
  sub_eq_add_neg _ _ := FormalStarSeries.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := FormalStarSeries.ext (zero_nsmul _)
  nsmul_succ _ _ := FormalStarSeries.ext (succ_nsmul _ _)
  zsmul_zero' _ := FormalStarSeries.ext (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' n f := FormalStarSeries.ext (SubNegMonoid.zsmul_succ' n f.toPowerSeries)
  zsmul_neg' n f := FormalStarSeries.ext (SubNegMonoid.zsmul_neg' n f.toPowerSeries)

@[simp, grind =] theorem toPowerSeries_zero : (0 : FormalStarSeries c).toPowerSeries = 0 := (rfl)

@[simp, grind =] theorem toPowerSeries_add (f g : FormalStarSeries c) :
    (f + g).toPowerSeries = f.toPowerSeries + g.toPowerSeries := (rfl)

@[simp, grind =] theorem toPowerSeries_neg (f : FormalStarSeries c) :
    (-f).toPowerSeries = -f.toPowerSeries := (rfl)

@[simp, grind =] theorem toPowerSeries_sub (f g : FormalStarSeries c) :
    (f - g).toPowerSeries = f.toPowerSeries - g.toPowerSeries := (rfl)

@[simp, grind =] theorem coeff_zero_val (n : ℕ) : (0 : FormalStarSeries c).coeff n = 0 :=
  map_zero (PowerSeries.coeff n)

@[simp, grind =] theorem coeff_add (n : ℕ) (f g : FormalStarSeries c) :
    (f + g).coeff n = f.coeff n + g.coeff n :=
  map_add (PowerSeries.coeff n) f.toPowerSeries g.toPowerSeries

@[simp, grind =] theorem coeff_neg (n : ℕ) (f : FormalStarSeries c) :
    (-f).coeff n = -f.coeff n := map_neg (PowerSeries.coeff n) f.toPowerSeries

@[simp, grind =] theorem coeff_sub (n : ℕ) (f g : FormalStarSeries c) :
    (f - g).coeff n = f.coeff n - g.coeff n :=
  map_sub (PowerSeries.coeff n) f.toPowerSeries g.toPowerSeries

/-- `R`-module structure on `FormalStarSeries c` inherited coefficientwise from `PowerSeries P`. -/
noncomputable instance instModule : Module R (FormalStarSeries c) where
  smul r f := ⟨r • f.toPowerSeries⟩
  one_smul _ := FormalStarSeries.ext (one_smul R _)
  mul_smul _ _ _ := FormalStarSeries.ext (mul_smul _ _ _)
  smul_zero _ := FormalStarSeries.ext (smul_zero _)
  smul_add _ _ _ := FormalStarSeries.ext (smul_add _ _ _)
  add_smul _ _ _ := FormalStarSeries.ext (add_smul _ _ _)
  zero_smul _ := FormalStarSeries.ext (zero_smul R _)

@[simp, grind =] theorem toPowerSeries_smul (r : R) (f : FormalStarSeries c) :
    (r • f).toPowerSeries = r • f.toPowerSeries := (rfl)

@[simp, grind =] theorem coeff_smul (n : ℕ) (r : R) (f : FormalStarSeries c) :
    (r • f).coeff n = r • f.coeff n := (rfl)

variable (c) in
/-- Canonical `R`-linear isomorphism identifying `FormalStarSeries c` with `PowerSeries P`. -/
noncomputable def toPowerSeriesEquiv : FormalStarSeries c ≃ₗ[R] PowerSeries P where
  toFun := toPowerSeries
  invFun := mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem toPowerSeriesEquiv_apply (f : FormalStarSeries c) :
    toPowerSeriesEquiv c f = f.toPowerSeries := (rfl)

@[simp, grind =] theorem toPowerSeriesEquiv_symm_apply (φ : PowerSeries P) :
    (toPowerSeriesEquiv c).symm φ = ⟨φ⟩ := (rfl)

variable (c) in
/-- The central formal deformation parameter `ħ` in `FormalStarSeries c`, whose underlying
power series is `PowerSeries.X`. -/
noncomputable def formalParam : FormalStarSeries c := ⟨PowerSeries.X⟩

@[simp, grind =] theorem toPowerSeries_formalParam :
    (formalParam c).toPowerSeries = PowerSeries.X := (rfl)

/-- The `n`-th coefficient of `formalParam c` is `1` at `n = 1` and `0` otherwise. -/
theorem coeff_formalParam (n : ℕ) : (formalParam c).coeff n = if n = 1 then 1 else 0 :=
  PowerSeries.coeff_X n

@[simp, grind =] theorem coeff_zero_formalParam : (formalParam c).coeff 0 = 0 :=
  PowerSeries.coeff_zero_X

@[simp, grind =] theorem coeff_one_formalParam : (formalParam c).coeff 1 = 1 :=
  PowerSeries.coeff_one_X

variable (c) in
/-- The `R`-linear constant-series inclusion `P →ₗ[R] FormalStarSeries c`. Note that this map
is in general not a ring homomorphism when higher cochains `c (m + 1)` are nonzero. -/
noncomputable def constLinear : P →ₗ[R] FormalStarSeries c where
  toFun a := ⟨PowerSeries.C a⟩
  map_add' a b := FormalStarSeries.ext (map_add PowerSeries.C a b)
  map_smul' r a := FormalStarSeries.ext <| by ext n; simp [PowerSeries.coeff_C]

@[simp, grind =] theorem toPowerSeries_constLinear (a : P) :
    (constLinear c a).toPowerSeries = PowerSeries.C a := (rfl)

/-- The `n`-th coefficient of `constLinear c a` is `a` at `n = 0` and `0` otherwise. -/
theorem coeff_constLinear (n : ℕ) (a : P) :
    (constLinear c a).coeff n = if n = 0 then a else 0 := PowerSeries.coeff_C n a

@[simp, grind =] theorem coeff_zero_constLinear (a : P) :
    (constLinear c a).coeff 0 = a := PowerSeries.coeff_zero_C a

@[simp, grind =] theorem coeff_succ_constLinear (n : ℕ) (a : P) :
    (constLinear c a).coeff (n + 1) = 0 := PowerSeries.coeff_succ_C

/-- The constant-series inclusion `constLinear c` is injective. -/
theorem constLinear_injective : Function.Injective (constLinear c) :=
  fun _ _ h ↦ PowerSeries.C_injective (congrArg toPowerSeries h)

variable (c) in
/-- The first-order skew-symmetrized star-product bracket `{a, b}_⋆ = c 1 a b - c 1 b a`
on `P`. -/
def starPoissonBracket : P →ₗ[R] P →ₗ[R] P := c 1 - (c 1).flip

@[simp, grind =]
theorem starPoissonBracket_apply (a b : P) : starPoissonBracket c a b = c 1 a b - c 1 b a := (rfl)

end AdditiveAndModule

section RingAndAlgebra

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
  {c : ℕ → P →ₗ[R] P →ₗ[R] P}

/-- Multiplicative identity `1 = ⟨1⟩` in `FormalStarSeries c`. -/
noncomputable instance instOne : One (FormalStarSeries c) := ⟨⟨1⟩⟩

@[simp, grind =] theorem toPowerSeries_one : (1 : FormalStarSeries c).toPowerSeries = 1 := (rfl)

/-- The `n`-th coefficient of `1 : FormalStarSeries c` is `1` at `n = 0` and `0` otherwise. -/
theorem coeff_one (n : ℕ) : (1 : FormalStarSeries c).coeff n = if n = 0 then 1 else 0 :=
  PowerSeries.coeff_one n

@[simp, grind =] theorem coeff_zero_one : (1 : FormalStarSeries c).coeff 0 = 1 :=
  PowerSeries.coeff_zero_one

@[simp, grind =] theorem coeff_succ_one (n : ℕ) : (1 : FormalStarSeries c).coeff (n + 1) = 0 := by
  simp [coeff_one]

/-- Formal star-product multiplication `(f * g)_n = ∑_{i+a+b=n} c i (f_a) (g_b)`. -/
noncomputable instance instMul : Mul (FormalStarSeries c) :=
  ⟨fun f g ↦ ⟨PowerSeries.mk fun n ↦
    ∑ i ∈ Finset.antidiagonal n, ∑ j ∈ Finset.antidiagonal i.2,
      c i.1 (f.coeff j.1) (g.coeff j.2)⟩⟩

/-- Coefficient formula for the formal star product `f * g`. -/
theorem coeff_mul (n : ℕ) (f g : FormalStarSeries c) :
    (f * g).coeff n =
      ∑ i ∈ Finset.antidiagonal n, ∑ j ∈ Finset.antidiagonal i.2,
        c i.1 (f.coeff j.1) (g.coeff j.2) := by
  change PowerSeries.coeff n (PowerSeries.mk fun k ↦
    ∑ i ∈ Finset.antidiagonal k, ∑ j ∈ Finset.antidiagonal i.2,
      c i.1 (f.coeff j.1) (g.coeff j.2)) = _
  exact PowerSeries.coeff_mk n _

private theorem zero_mul_aux (f : FormalStarSeries c) : 0 * f = 0 :=
  ext_coeff fun n ↦ by simp [coeff_mul]

private theorem mul_zero_aux (f : FormalStarSeries c) : f * 0 = 0 :=
  ext_coeff fun n ↦ by simp [coeff_mul]

private theorem left_distrib_aux (f g h : FormalStarSeries c) : f * (g + h) = f * g + f * h :=
  ext_coeff fun n ↦ by simp [coeff_mul, Finset.sum_add_distrib]

private theorem right_distrib_aux (f g h : FormalStarSeries c) : (f + g) * h = f * h + g * h :=
  ext_coeff fun n ↦ by simp [coeff_mul, Finset.sum_add_distrib]

section WithFact

variable [Fact (LinearMap.IsStarProductCoeffs c)]

private theorem one_mul_aux (f : FormalStarSeries c) : 1 * f = f :=
  ext_coeff fun n ↦ by
    have hc : LinearMap.IsStarProductCoeffs c := Fact.out
    rw [coeff_mul, Finset.sum_eq_single (0, n)]
    · rw [Finset.sum_eq_single (0, n)]
      · simp [hc.coeff_zero_apply]
      · rintro ⟨_ | a, b⟩ hab hne
        · rw [Finset.mem_antidiagonal, zero_add] at hab
          exact (hne (Prod.ext rfl hab)).elim
        · simp
      · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (zero_add n))).elim
    · rintro ⟨_ | m, i2⟩ hmem hne
      · rw [Finset.mem_antidiagonal, zero_add] at hmem
        exact (hne (Prod.ext rfl hmem)).elim
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        rcases j with ⟨_ | a, b⟩
        · simpa using hc.one_left_succ m (f.coeff b)
        · simp
    · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (zero_add n))).elim

private theorem mul_one_aux (f : FormalStarSeries c) : f * 1 = f :=
  ext_coeff fun n ↦ by
    have hc : LinearMap.IsStarProductCoeffs c := Fact.out
    rw [coeff_mul, Finset.sum_eq_single (0, n)]
    · rw [Finset.sum_eq_single (n, 0)]
      · simp [hc.coeff_zero_apply]
      · rintro ⟨a, _ | b⟩ hab hne
        · rw [Finset.mem_antidiagonal, add_zero] at hab
          exact (hne (Prod.ext hab rfl)).elim
        · simp
      · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (add_zero n))).elim
    · rintro ⟨_ | m, i2⟩ hmem hne
      · rw [Finset.mem_antidiagonal, zero_add] at hmem
        exact (hne (Prod.ext rfl hmem)).elim
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        rcases j with ⟨a, _ | b⟩
        · simpa using hc.one_right_succ m (f.coeff a)
        · simp
    · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (zero_add n))).elim

private theorem mul_assoc_aux (f g h : FormalStarSeries c) : f * g * h = f * (g * h) :=
  ext_coeff fun n ↦ by
    have hc : LinearMap.IsStarProductCoeffs c := Fact.out
    simp only [coeff_mul, map_sum, LinearMap.sum_apply, Finset.sum_sigma']
    let S3 := (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.range (n + 1)) ×ˢ
      Finset.range (n + 1)).filter fun t ↦ t.1.1.1 + t.1.1.2 + t.1.2 + t.2 = n
    let S := S3.sigma fun t ↦ Finset.antidiagonal t.1.1.1
    have hL :
        (∑ x ∈ (Finset.antidiagonal n).sigma fun a ↦
            (Finset.antidiagonal a.2).sigma fun b ↦
              (Finset.antidiagonal b.1).sigma fun d ↦ Finset.antidiagonal d.2,
          c x.1.1 (c x.2.2.1.1 (f.coeff x.2.2.2.1) (g.coeff x.2.2.2.2)) (h.coeff x.2.1.2))
        = ∑ t ∈ S, c t.2.1 (c t.2.2 (f.coeff t.1.1.1.2) (g.coeff t.1.1.2)) (h.coeff t.1.2) :=
      Finset.sum_nbij'
        (fun ⟨i, j, p, q⟩ ↦ ⟨(((i.1 + p.1, q.1), q.2), j.2), (i.1, p.1)⟩)
        (fun ⟨(((k, a), b), e), w⟩ ↦ ⟨(w.1, w.2 + a + b + e),
          (w.2 + a + b, e), (w.2, a + b), (a, b)⟩)
        (fun ⟨⟨i1, i2⟩, ⟨j1, j2⟩, ⟨p1, p2⟩, ⟨q1, q2⟩⟩ ha ↦ by
          simp only [S, S3, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range, Finset.mem_antidiagonal] at ha ⊢
          exact ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, trivial⟩)
        (fun ⟨(((k, a), b), e), ⟨w1, w2⟩⟩ hb ↦ by
          simp only [S, S3, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range, Finset.mem_antidiagonal] at hb ⊢
          exact ⟨by omega, trivial, by omega, trivial⟩)
        (fun ⟨⟨i1, i2⟩, ⟨j1, j2⟩, ⟨p1, p2⟩, ⟨q1, q2⟩⟩ ha ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ha
          refine Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq ?_)
          refine Sigma.ext (Prod.ext (by dsimp only; omega) rfl) (heq_of_eq ?_)
          exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
        (fun ⟨(((k, a), b), e), ⟨w1, w2⟩⟩ hb ↦ by
          simp only [S, S3, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range, Finset.mem_antidiagonal] at hb
          exact Sigma.ext (Prod.ext (Prod.ext (Prod.ext hb.2 rfl) rfl) rfl) (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    have hR :
        (∑ x ∈ (Finset.antidiagonal n).sigma fun a ↦
            (Finset.antidiagonal a.2).sigma fun b ↦
              (Finset.antidiagonal b.2).sigma fun d ↦ Finset.antidiagonal d.2,
          c x.1.1 (f.coeff x.2.1.1) (c x.2.2.1.1 (g.coeff x.2.2.2.1) (h.coeff x.2.2.2.2)))
        = ∑ t ∈ S, c t.2.1 (f.coeff t.1.1.1.2) (c t.2.2 (g.coeff t.1.1.2) (h.coeff t.1.2)) :=
      Finset.sum_nbij'
        (fun ⟨i, j, p, q⟩ ↦ ⟨(((i.1 + p.1, j.1), q.1), q.2), (i.1, p.1)⟩)
        (fun ⟨(((k, a), b), e), w⟩ ↦ ⟨(w.1, a + w.2 + b + e),
          (a, w.2 + b + e), (w.2, b + e), (b, e)⟩)
        (fun ⟨⟨i1, i2⟩, ⟨j1, j2⟩, ⟨p1, p2⟩, ⟨q1, q2⟩⟩ ha ↦ by
          simp only [S, S3, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range, Finset.mem_antidiagonal] at ha ⊢
          exact ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, trivial⟩)
        (fun ⟨(((k, a), b), e), ⟨w1, w2⟩⟩ hb ↦ by
          simp only [S, S3, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range, Finset.mem_antidiagonal] at hb ⊢
          exact ⟨by omega, by omega, by omega, trivial⟩)
        (fun ⟨⟨i1, i2⟩, ⟨j1, j2⟩, ⟨p1, p2⟩, ⟨q1, q2⟩⟩ ha ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ha
          refine Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq ?_)
          refine Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq ?_)
          exact Sigma.ext (Prod.ext rfl (by dsimp only; omega)) (heq_of_eq rfl))
        (fun ⟨(((k, a), b), e), ⟨w1, w2⟩⟩ hb ↦ by
          simp only [S, S3, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range, Finset.mem_antidiagonal] at hb
          exact Sigma.ext (Prod.ext (Prod.ext (Prod.ext hb.2 rfl) rfl) rfl) (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    rw [hL, hR]
    dsimp only [S]
    rw [Finset.sum_sigma S3 (fun t ↦ Finset.antidiagonal t.1.1.1)
          (fun x ↦ c x.2.1 (c x.2.2 (f.coeff x.1.1.1.2) (g.coeff x.1.1.2)) (h.coeff x.1.2)),
      Finset.sum_sigma S3 (fun t ↦ Finset.antidiagonal t.1.1.1)
          (fun x ↦ c x.2.1 (f.coeff x.1.1.1.2) (c x.2.2 (g.coeff x.1.1.2) (h.coeff x.1.2)))]
    exact Finset.sum_congr rfl fun t _ ↦
      hc.assoc t.1.1.1 (f.coeff t.1.1.2) (g.coeff t.1.2) (h.coeff t.2)

/-- Associative unital star-product `Ring` structure on `FormalStarSeries c`. -/
noncomputable instance instRing : Ring (FormalStarSeries c) where
  __ := (inferInstance : AddCommGroup (FormalStarSeries c))
  __ := (inferInstance : One (FormalStarSeries c))
  __ := (inferInstance : Mul (FormalStarSeries c))
  one_mul := by exact one_mul_aux
  mul_one := by exact mul_one_aux
  mul_assoc := by exact mul_assoc_aux
  zero_mul := by exact zero_mul_aux
  mul_zero := by exact mul_zero_aux
  left_distrib := by exact left_distrib_aux
  right_distrib := by exact right_distrib_aux

@[simp, grind =]
theorem coeff_zero_mul (f g : FormalStarSeries c) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  have hc : LinearMap.IsStarProductCoeffs c := Fact.out
  simp [coeff_mul, hc.coeff_zero_apply]

/-- If `c (m + 1) (f.coeff a) b = 0` for all `m, a, b`, left star-multiplication by `f` agrees
with ordinary `PowerSeries P` multiplication. -/
theorem mul_eq_powerSeries_mul_of_left {f : FormalStarSeries c}
    (hf : ∀ (m a : ℕ) (b : P), c (m + 1) (f.coeff a) b = 0) (g : FormalStarSeries c) :
    f * g = ⟨f.toPowerSeries * g.toPowerSeries⟩ :=
  ext_coeff fun n ↦ by
    have hc : LinearMap.IsStarProductCoeffs c := Fact.out
    rw [coeff_mul, coeff_mk, Finset.sum_eq_single (0, n)]
    · simp [PowerSeries.coeff_mul, coeff_def, hc.coeff_zero_apply]
    · rintro ⟨_ | m, i2⟩ hi hne
      · rw [Finset.mem_antidiagonal, zero_add] at hi
        exact (hne (Prod.ext rfl hi)).elim
      · exact Finset.sum_eq_zero fun j _ ↦ hf m j.1 (g.coeff j.2)
    · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (zero_add n))).elim

/-- If `c (m + 1) a (g.coeff b) = 0` for all `m, a, b`, right star-multiplication by `g` agrees
with ordinary `PowerSeries P` multiplication. -/
theorem mul_eq_powerSeries_mul_of_right {g : FormalStarSeries c}
    (hg : ∀ (m : ℕ) (a : P) (b : ℕ), c (m + 1) a (g.coeff b) = 0) (f : FormalStarSeries c) :
    f * g = ⟨f.toPowerSeries * g.toPowerSeries⟩ :=
  ext_coeff fun n ↦ by
    have hc : LinearMap.IsStarProductCoeffs c := Fact.out
    rw [coeff_mul, coeff_mk, Finset.sum_eq_single (0, n)]
    · simp [PowerSeries.coeff_mul, coeff_def, hc.coeff_zero_apply]
    · rintro ⟨_ | m, i2⟩ hi hne
      · rw [Finset.mem_antidiagonal, zero_add] at hi
        exact (hne (Prod.ext rfl hi)).elim
      · exact Finset.sum_eq_zero fun j _ ↦ hg m (f.coeff j.1) j.2
    · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (zero_add n))).elim

private theorem constLinear_algebraMap_mul (r : R) (f : FormalStarSeries c) :
    constLinear c (algebraMap R P r) * f = r • f := by
  have hc : LinearMap.IsStarProductCoeffs c := Fact.out
  rw [mul_eq_powerSeries_mul_of_left fun m a b ↦ by
    rcases a with _ | a
    · simpa using hc.algebraMap_left_succ m r b
    · simp]
  exact FormalStarSeries.ext <| by
    rw [toPowerSeries_constLinear, toPowerSeries_smul, ← algebraMap_smul P r f.toPowerSeries,
      PowerSeries.smul_eq_C_mul]

private theorem mul_constLinear_algebraMap (f : FormalStarSeries c) (r : R) :
    f * constLinear c (algebraMap R P r) = r • f := by
  have hc : LinearMap.IsStarProductCoeffs c := Fact.out
  rw [mul_eq_powerSeries_mul_of_right fun m a b ↦ by
    rcases b with _ | b
    · simpa using hc.algebraMap_right_succ m a r
    · simp]
  exact FormalStarSeries.ext <| by
    rw [toPowerSeries_constLinear, toPowerSeries_smul, mul_comm,
      ← algebraMap_smul P r f.toPowerSeries, PowerSeries.smul_eq_C_mul]

/-- Unital `R`-algebra structure on `FormalStarSeries c` sending `r : R` to the constant series
`constLinear c (algebraMap R P r)`. -/
noncomputable instance instAlgebra : Algebra R (FormalStarSeries c) where
  __ := (inferInstance : Module R (FormalStarSeries c))
  algebraMap :=
    { toFun r := constLinear c (algebraMap R P r)
      map_one' := FormalStarSeries.ext (by simp)
      map_mul' r₁ r₂ := by
        rw [constLinear_algebraMap_mul]
        exact ext_coeff fun n ↦ by rcases n with _ | n <;> simp [Algebra.smul_def, map_mul]
      map_zero' := FormalStarSeries.ext (by simp)
      map_add' r₁ r₂ := FormalStarSeries.ext (by simp [map_add]) }
  commutes' r f := by
    dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [constLinear_algebraMap_mul, mul_constLinear_algebraMap]
  smul_def' r f := by exact (constLinear_algebraMap_mul r f).symm

@[simp, grind =] theorem toPowerSeries_algebraMap (r : R) :
    (algebraMap R (FormalStarSeries c) r).toPowerSeries = PowerSeries.C (algebraMap R P r) :=
  (rfl)

@[simp, grind =] theorem coeff_zero_algebraMap (r : R) :
    (algebraMap R (FormalStarSeries c) r).coeff 0 = algebraMap R P r :=
  coeff_zero_constLinear (algebraMap R P r)

@[simp, grind =] theorem coeff_succ_algebraMap (n : ℕ) (r : R) :
    (algebraMap R (FormalStarSeries c) r).coeff (n + 1) = 0 :=
  coeff_succ_constLinear n (algebraMap R P r)

private theorem algebraMap_mul_eq (r : R) (f : FormalStarSeries c) :
    algebraMap R (FormalStarSeries c) r * f =
      ⟨PowerSeries.C (algebraMap R P r) * f.toPowerSeries⟩ :=
  FormalStarSeries.ext <| by
    rw [← Algebra.smul_def, toPowerSeries_smul, ← algebraMap_smul P r f.toPowerSeries,
      PowerSeries.smul_eq_C_mul]

private theorem mul_algebraMap_eq (f : FormalStarSeries c) (r : R) :
    f * algebraMap R (FormalStarSeries c) r =
      ⟨f.toPowerSeries * PowerSeries.C (algebraMap R P r)⟩ :=
  FormalStarSeries.ext <| by
    rw [← Algebra.commutes, ← Algebra.smul_def, toPowerSeries_smul,
      ← algebraMap_smul P r f.toPowerSeries, PowerSeries.smul_eq_C_mul, mul_comm]

/-- Left multiplication by `formalParam c` agrees with multiplication by `PowerSeries.X`. -/
theorem formalParam_mul_eq (f : FormalStarSeries c) :
    formalParam c * f = ⟨PowerSeries.X * f.toPowerSeries⟩ := by
  have hc : LinearMap.IsStarProductCoeffs c := Fact.out
  exact mul_eq_powerSeries_mul_of_left (fun m a b ↦ by
    rw [coeff_formalParam]
    split_ifs
    · exact hc.one_left_succ m b
    · simp) f

/-- Right multiplication by `formalParam c` agrees with multiplication by `PowerSeries.X`. -/
theorem mul_formalParam_eq (f : FormalStarSeries c) :
    f * formalParam c = ⟨f.toPowerSeries * PowerSeries.X⟩ := by
  have hc : LinearMap.IsStarProductCoeffs c := Fact.out
  exact mul_eq_powerSeries_mul_of_right (fun m a b ↦ by
    rw [coeff_formalParam]
    split_ifs
    · exact hc.one_right_succ m a
    · simp) f

/-- Multiplication by `formalParam c` commutes with every formal star series. -/
theorem formalParam_mul_comm (f : FormalStarSeries c) :
    formalParam c * f = f * formalParam c := by
  rw [formalParam_mul_eq, mul_formalParam_eq, PowerSeries.X_mul]

/-- The deformation parameter `formalParam c` lies in the center of `FormalStarSeries c`. -/
theorem formalParam_mem_center : formalParam c ∈ Subalgebra.center R (FormalStarSeries c) :=
  Subalgebra.mem_center_iff.mpr fun f ↦ (formalParam_mul_comm f).symm

/-- Left multiplication by `formalParam c` is injective on `FormalStarSeries c`. -/
theorem formalParam_mul_injective :
    Function.Injective (fun f : FormalStarSeries c ↦ formalParam c * f) := fun _ _ h ↦
  FormalStarSeries.ext <| PowerSeries.X_mul_injective <| by
    simpa only [formalParam_mul_eq, toPowerSeries_inj] using congrArg toPowerSeries h

@[grind =] theorem coeff_zero_formalParam_mul (f : FormalStarSeries c) :
    (formalParam c * f).coeff 0 = 0 := by
  rw [formalParam_mul_eq, coeff_mk, PowerSeries.coeff_zero_X_mul]

@[simp, grind =] theorem coeff_succ_formalParam_mul (n : ℕ) (f : FormalStarSeries c) :
    (formalParam c * f).coeff (n + 1) = f.coeff n := by
  rw [formalParam_mul_eq, coeff_mk, PowerSeries.coeff_succ_X_mul, coeff_def]

/-- Polynomial evaluation at `formalParam c` commutes with every element of `FormalStarSeries c`. -/
theorem commutes_aeval_formalParam (p : R[X]) (f : FormalStarSeries c) :
    Polynomial.aeval (formalParam c) p * f = f * Polynomial.aeval (formalParam c) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial]
    have hc : Commute (formalParam c ^ n) f :=
      (Commute.pow_right (formalParam_mul_comm f).symm n).symm
    rw [mul_assoc, hc.eq, ← mul_assoc, Algebra.commutes r, mul_assoc]

/-- Canonical `R[X]`-algebra structure on `FormalStarSeries c` sending `Polynomial.X` to
`formalParam c`. -/
noncomputable instance instAlgebraPolynomial : Algebra R[X] (FormalStarSeries c) :=
  RingHom.toAlgebra' (Polynomial.aeval (formalParam c)).toRingHom commutes_aeval_formalParam

/-- Scalar compatibility tower `R → R[X] → FormalStarSeries c`. -/
noncomputable instance instIsScalarTowerPolynomial :
    IsScalarTower R R[X] (FormalStarSeries c) :=
  IsScalarTower.of_algebraMap_eq' <| by ext r; simp [RingHom.algebraMap_toAlgebra']

@[simp, grind =] theorem algebraMap_polynomial_X :
    algebraMap R[X] (FormalStarSeries c) Polynomial.X = formalParam c :=
  Polynomial.aeval_X (formalParam c)

@[simp, grind =] theorem algebraMap_polynomial_C (r : R) :
    algebraMap R[X] (FormalStarSeries c) (Polynomial.C r) = algebraMap R (FormalStarSeries c) r :=
  Polynomial.aeval_C (formalParam c) r

@[simp, grind =]
theorem coeff_algebraMap_polynomial (n : ℕ) (p : R[X]) :
    (algebraMap R[X] (FormalStarSeries c) p).coeff n = algebraMap R P (p.coeff n) := by
  have hts : (algebraMap R[X] (FormalStarSeries c) p).toPowerSeries =
      PowerSeries.map (algebraMap R P) p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, Polynomial.coe_add] at hp hq ⊢
      rw [toPowerSeries_add, hp, hq]
    | monomial k r =>
      have hpow : ∀ m : ℕ,
          (formalParam c ^ m).toPowerSeries = (PowerSeries.X : PowerSeries P) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', formalParam_mul_eq, ih, pow_succ']
      change (Polynomial.aeval (formalParam c) (Polynomial.monomial k r)).toPowerSeries =
        PowerSeries.map (algebraMap R P) (Polynomial.monomial k r)
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def, toPowerSeries_smul, hpow k,
        ← algebraMap_smul P r, PowerSeries.smul_eq_C_mul]
      ext m
      simp only [PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_map, Polynomial.coeff_coe,
        Polynomial.coeff_monomial]
      by_cases hmk : k = m <;> simp [hmk, eq_comm]
  rw [coeff_def, hts, PowerSeries.coeff_map, Polynomial.coeff_coe]

variable (c) in
/-- Constant-term specialization `evalZero c : FormalStarSeries c →ₐ[R] P`, sending
`∑ fₙ ħⁿ` to its `ħ^0` coefficient `f₀`. -/
noncomputable def evalZero : FormalStarSeries c →ₐ[R] P where
  toFun f := f.coeff 0
  map_one' := coeff_zero_one
  map_mul' f g := coeff_zero_mul f g
  map_zero' := coeff_zero_val 0
  map_add' f g := coeff_add 0 f g
  commutes' r := coeff_zero_algebraMap r

@[simp, grind =] theorem evalZero_apply (f : FormalStarSeries c) : evalZero c f = f.coeff 0 := (rfl)

/-- Evaluating `evalZero c` on a constant series `constLinear c a` returns `a`. -/
theorem evalZero_constLinear (a : P) : evalZero c (constLinear c a) = a := by
  simp

/-- Evaluating `evalZero c` on the formal parameter `formalParam c` returns `0`. -/
theorem evalZero_formalParam : evalZero c (formalParam c) = 0 := by
  simp

/-- Constant-term specialization `evalZero c` is surjective. -/
theorem evalZero_surjective : Function.Surjective (evalZero c) :=
  fun a ↦ ⟨constLinear c a, evalZero_constLinear a⟩

/-- The kernel of `evalZero c : FormalStarSeries c →ₐ[R] P` is the principal ideal generated by
`formalParam c`. -/
theorem ker_evalZero :
    RingHom.ker (evalZero c : FormalStarSeries c →+* P) = Ideal.span {formalParam c} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton']
  refine ⟨fun hf ↦ ⟨⟨PowerSeries.mk fun n ↦ f.coeff (n + 1)⟩, ?_⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  · refine ext_coeff fun n ↦ ?_
    rw [← formalParam_mul_comm]
    rcases n with _ | n
    · simpa [evalZero_apply] using hf.symm
    · simp
  · rw [← hg, RingHom.coe_coe, map_mul, evalZero_formalParam, mul_zero]

variable (c) in
/-- Constant-term specialization `evalZero c` is a central-regular quantization of `P` with
deformation parameter `formalParam c`. -/
theorem isCentralRegularQuantization_evalZero :
    (evalZero c).IsCentralRegularQuantization (formalParam c) :=
  AlgHom.isCentralRegularQuantization_iff.mpr
    ⟨formalParam_mem_center, formalParam_mul_injective, evalZero_surjective, ker_evalZero⟩

/-- The skew-symmetrized first-order bracket `starPoissonBracket c` coincides with the
Dirac-Poisson semiclassical bracket of `evalZero c`. -/
theorem starPoissonBracket_eq_semiclassicalPoissonBracket :
    starPoissonBracket c =
      (isCentralRegularQuantization_evalZero c).semiclassicalPoissonBracket := by
  have h1mul (x y : FormalStarSeries c) : (x * y).coeff 1 =
      x.coeff 0 * y.coeff 1 + x.coeff 1 * y.coeff 0 + c 1 (x.coeff 0) (y.coeff 0) := by
    have hc : LinearMap.IsStarProductCoeffs c := Fact.out
    have h0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
    simp [coeff_mul, h0, h1, hc.coeff_zero_apply]
  rw [AlgHom.IsCentralRegularQuantization.eq_semiclassicalPoissonBracket_iff]
  intro f g
  have hcoeff := congrArg (coeff 1)
    ((isCentralRegularQuantization_evalZero c).mul_commutatorDiv f g)
  rw [coeff_succ_formalParam_mul 0, coeff_sub, h1mul, h1mul] at hcoeff
  rw [evalZero_apply, evalZero_apply, evalZero_apply, hcoeff, starPoissonBracket_apply]
  ring

/-- For normalized star-product cochains `c`, `starPoissonBracket c` is an algebraic Poisson
bracket on `P`. -/
theorem isPoissonBracket_starPoissonBracket : (starPoissonBracket c).IsPoissonBracket := by
  rw [starPoissonBracket_eq_semiclassicalPoissonBracket]
  exact (isCentralRegularQuantization_evalZero c).isPoissonBracket_semiclassicalPoissonBracket

/-- For every unit `r : R`, the shifted parameter `formalParam c - algebraMap R _ r` is
invertible in `FormalStarSeries c`. -/
theorem isUnit_sub_param_of_isUnit {r : R} (hr : IsUnit r) :
    IsUnit (formalParam c - algebraMap R (FormalStarSeries c) r) := by
  let φ : PowerSeries P := PowerSeries.X - PowerSeries.C (algebraMap R P r)
  have hconst : IsUnit (PowerSeries.constantCoeff φ) := by
    have hcoeff : PowerSeries.constantCoeff φ = -algebraMap R P r := by simp [φ]
    rw [hcoeff]
    exact (hr.map (algebraMap R P)).neg
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr hconst
  let v : FormalStarSeries c := ⟨(↑u⁻¹ : PowerSeries P)⟩
  have hleft : (formalParam c - algebraMap R (FormalStarSeries c) r) * v = 1 := by
    rw [sub_mul, formalParam_mul_eq, algebraMap_mul_eq, ← toPowerSeries_inj, toPowerSeries_sub,
      toPowerSeries_one, ← sub_mul]
    exact (congrArg (· * (↑u⁻¹ : PowerSeries P)) hu.symm).trans u.mul_inv
  have hright : v * (formalParam c - algebraMap R (FormalStarSeries c) r) = 1 := by
    rw [mul_sub, mul_formalParam_eq, mul_algebraMap_eq, ← toPowerSeries_inj, toPowerSeries_sub,
      toPowerSeries_one, ← mul_sub]
    exact (congrArg ((↑u⁻¹ : PowerSeries P) * ·) hu.symm).trans u.inv_mul
  exact ⟨⟨formalParam c - algebraMap R (FormalStarSeries c) r, v, hleft, hright⟩, rfl⟩

end WithFact

end RingAndAlgebra

section ParamSaturation

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
  {c : ℕ → P →ₗ[R] P →ₗ[R] P} [Fact (LinearMap.IsStarProductCoeffs c)]

/-- Every `R[X]`-subalgebra `S ≤ FormalStarSeries c` contains `formalParam c`. -/
theorem formalParam_mem (S : Subalgebra R[X] (FormalStarSeries c)) : formalParam c ∈ S := by
  simpa only [algebraMap_polynomial_X] using S.algebraMap_mem (Polynomial.X : R[X])

/-- The deformation parameter `formalParam c` viewed as an element of `S`. -/
noncomputable def paramElt (S : Subalgebra R[X] (FormalStarSeries c)) : S :=
  ⟨formalParam c, formalParam_mem S⟩

@[simp, grind =] theorem coe_paramElt (S : Subalgebra R[X] (FormalStarSeries c)) :
    (paramElt S : FormalStarSeries c) = formalParam c := (rfl)

/-- The parameter `paramElt S` lies in the center of `S`. -/
theorem paramElt_mem_center (S : Subalgebra R[X] (FormalStarSeries c)) :
    paramElt S ∈ Subalgebra.center R S :=
  Subalgebra.mem_center_iff.mpr fun x ↦ Subtype.ext (formalParam_mul_comm x.val).symm

/-- Left multiplication by `paramElt S` is injective on `S`. -/
theorem paramElt_mul_injective (S : Subalgebra R[X] (FormalStarSeries c)) :
    Function.Injective (fun x : S ↦ paramElt S * x) := fun _ _ h ↦
  Subtype.ext (formalParam_mul_injective (congrArg Subtype.val h))

/-- Membership in the two-sided ideal generated by `paramElt S` equals `paramElt S * S`. -/
theorem mem_twoSidedIdeal_span_paramElt_iff (S : Subalgebra R[X] (FormalStarSeries c)) {x : S} :
    x ∈ TwoSidedIdeal.span {paramElt S} ↔ ∃ y : S, x = paramElt S * y := by
  let I : TwoSidedIdeal S := TwoSidedIdeal.mk' {x : S | ∃ y : S, x = paramElt S * y}
    ⟨0, (mul_zero _).symm⟩
    (fun ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ ↦ ⟨y₁ + y₂, by rw [h₁, h₂, mul_add]⟩)
    (fun ⟨y, h⟩ ↦ ⟨-y, by rw [h, ← mul_neg]⟩)
    (fun {a x'} ⟨y, h⟩ ↦ ⟨a * y, Subtype.ext <| by
      simp only [Subalgebra.coe_mul, coe_paramElt, congrArg Subtype.val h]
      rw [← mul_assoc, ← formalParam_mul_comm a.val, mul_assoc]⟩)
    (fun {x' b} ⟨y, h⟩ ↦ ⟨y * b, by rw [h, mul_assoc]⟩)
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have hxI : x ∈ I := TwoSidedIdeal.mem_span_iff.mp hx I fun z hz ↦ by
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact ⟨1, by rw [sub_zero, mul_one]⟩
    simpa [I, TwoSidedIdeal.mem_mk'] using hxI
  · rw [hy]
    exact (TwoSidedIdeal.span {paramElt S}).mul_mem_right _ _
      (TwoSidedIdeal.subset_span (Set.mem_singleton _))

/-- Underlying one-sided ideal of `TwoSidedIdeal.span {paramElt S}` coincides with
`Ideal.span {paramElt S}`. -/
theorem twoSidedIdeal_span_paramElt_asIdeal (S : Subalgebra R[X] (FormalStarSeries c)) :
    (TwoSidedIdeal.span {paramElt S}).asIdeal = Ideal.span {paramElt S} := by
  ext x
  rw [TwoSidedIdeal.mem_asIdeal, mem_twoSidedIdeal_span_paramElt_iff, Ideal.mem_span_singleton']
  constructor <;> rintro ⟨y, hy⟩ <;> refine ⟨y, Subtype.ext ?_⟩ <;>
    simpa only [Subalgebra.coe_mul, coe_paramElt, formalParam_mul_comm y.val] using
      (congrArg Subtype.val hy).symm

/-- An `R[X]`-subalgebra `S ≤ FormalStarSeries c` is **`ħ`-saturated** if whenever
`formalParam c * f` lies in `S` for a series `f : FormalStarSeries c`, `f` already lies in `S`. -/
def IsParamSaturated (S : Subalgebra R[X] (FormalStarSeries c)) : Prop :=
  ∀ f : FormalStarSeries c, formalParam c * f ∈ S → f ∈ S

/-- Definitional unfolding of `FormalStarSeries.IsParamSaturated`. -/
theorem isParamSaturated_def (S : Subalgebra R[X] (FormalStarSeries c)) :
    IsParamSaturated S =
      ∀ f : FormalStarSeries c, formalParam c * f ∈ S → f ∈ S := (rfl)

/-- Equivalence characterizing `FormalStarSeries.IsParamSaturated`. -/
@[grind =]
theorem isParamSaturated_iff {S : Subalgebra R[X] (FormalStarSeries c)} :
    IsParamSaturated S ↔
      ∀ f : FormalStarSeries c, formalParam c * f ∈ S → f ∈ S := Iff.rfl

/-- The full subalgebra `⊤` is always `ħ`-saturated. -/
theorem isParamSaturated_top : IsParamSaturated (⊤ : Subalgebra R[X] (FormalStarSeries c)) :=
  fun _ _ ↦ trivial

/-- Restriction of constant-term evaluation `evalZero c` to an `R[X]`-subalgebra
`S ≤ FormalStarSeries c`. -/
noncomputable def restrictEvalZero (S : Subalgebra R[X] (FormalStarSeries c)) : S →ₐ[R] P :=
  (evalZero c).comp (S.val.restrictScalars R)

@[simp, grind =] theorem restrictEvalZero_apply (S : Subalgebra R[X] (FormalStarSeries c))
    (x : S) : restrictEvalZero S x = (x : FormalStarSeries c).coeff 0 := (rfl)

/-- If `S` contains all constant series `constLinear c a`, `restrictEvalZero S` is surjective. -/
theorem restrictEvalZero_surjective {S : Subalgebra R[X] (FormalStarSeries c)}
    (hconst : Set.range (constLinear c) ⊆ S) : Function.Surjective (restrictEvalZero S) :=
  fun a ↦ ⟨⟨constLinear c a, hconst ⟨a, rfl⟩⟩, evalZero_constLinear (c := c) a⟩

/-- Kernel characterization of `ħ`-saturation: `ker (restrictEvalZero S) = ħ S` holds if and
only if `S` is `ħ`-saturated. -/
theorem ker_restrictEvalZero_eq_asIdeal_iff (S : Subalgebra R[X] (FormalStarSeries c)) :
    RingHom.ker (restrictEvalZero S : S →+* P) = (TwoSidedIdeal.span {paramElt S}).asIdeal ↔
      IsParamSaturated S := by
  refine ⟨fun hker f hf ↦ ?_, fun hsat ↦ ?_⟩
  · have hmem : (⟨formalParam c * f, hf⟩ : S) ∈
        RingHom.ker (restrictEvalZero S : S →+* P) := by
      rw [RingHom.mem_ker, RingHom.coe_coe, restrictEvalZero_apply, coeff_zero_formalParam_mul]
    rw [hker, TwoSidedIdeal.mem_asIdeal, mem_twoSidedIdeal_span_paramElt_iff] at hmem
    obtain ⟨y, hy⟩ := hmem
    rw [formalParam_mul_injective (congrArg Subtype.val hy)]
    exact y.property
  · ext x
    rw [RingHom.mem_ker, RingHom.coe_coe, restrictEvalZero_apply, TwoSidedIdeal.mem_asIdeal,
      mem_twoSidedIdeal_span_paramElt_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hker0 : x.val ∈ RingHom.ker (evalZero c : FormalStarSeries c →+* P) := by
        simpa [RingHom.mem_ker, evalZero_apply] using hx
      rw [ker_evalZero, Ideal.mem_span_singleton'] at hker0
      obtain ⟨g, hg⟩ := hker0
      rw [← formalParam_mul_comm] at hg
      exact ⟨⟨g, hsat g (hg.symm ▸ x.property)⟩, Subtype.ext hg.symm⟩
    · rw [hy, Subalgebra.coe_mul, coe_paramElt, coeff_zero_formalParam_mul]

/-- If `S` contains all constant series `constLinear c a`, then `restrictEvalZero S` is a
central-regular quantization with parameter `paramElt S` if and only if `S` is `ħ`-saturated. -/
theorem isCentralRegularQuantization_restrictEvalZero_iff
    {S : Subalgebra R[X] (FormalStarSeries c)} (hconst : Set.range (constLinear c) ⊆ S) :
    (restrictEvalZero S).IsCentralRegularQuantization (paramElt S) ↔ IsParamSaturated S := by
  refine ⟨fun hπ ↦ (ker_restrictEvalZero_eq_asIdeal_iff S).mp
      (hπ.ker_eq.trans (twoSidedIdeal_span_paramElt_asIdeal S).symm), fun hsat ↦ ?_⟩
  refine AlgHom.isCentralRegularQuantization_iff.mpr
    ⟨paramElt_mem_center S, paramElt_mul_injective S, restrictEvalZero_surjective hconst, ?_⟩
  exact ((ker_restrictEvalZero_eq_asIdeal_iff S).mpr hsat).trans
    (twoSidedIdeal_span_paramElt_asIdeal S)

/-- Canonical `R`-algebra homomorphism `S ⧸ ħ S →ₐ[R] P` descending `restrictEvalZero S`. -/
noncomputable def quotLiftEvalZero (S : Subalgebra R[X] (FormalStarSeries c)) :
    (S ⧸ TwoSidedIdeal.span {paramElt S}) →ₐ[R] P :=
  Ideal.Quotient.liftₐ (TwoSidedIdeal.span {paramElt S}).asIdeal (restrictEvalZero S)
    fun x hx ↦ by
      rw [TwoSidedIdeal.mem_asIdeal, mem_twoSidedIdeal_span_paramElt_iff] at hx
      obtain ⟨y, rfl⟩ := hx; simp

@[simp, grind =]
theorem quotLiftEvalZero_mk (S : Subalgebra R[X] (FormalStarSeries c)) (x : S) :
    quotLiftEvalZero S (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {paramElt S}) x) =
      (x : FormalStarSeries c).coeff 0 := by
  rw [← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]
  rfl

/-- Surjectivity of `quotLiftEvalZero S` when `S` contains all constant series. -/
theorem quotLiftEvalZero_surjective {S : Subalgebra R[X] (FormalStarSeries c)}
    (hconst : Set.range (constLinear c) ⊆ S) : Function.Surjective (quotLiftEvalZero S) :=
  fun a ↦
    let ⟨x, hx⟩ := restrictEvalZero_surjective hconst a
    ⟨TwoSidedIdeal.Quotient.mk _ x, (quotLiftEvalZero_mk S x).trans hx⟩

/-- Injectivity of `quotLiftEvalZero S` holds if and only if `S` is `ħ`-saturated. -/
theorem quotLiftEvalZero_injective_iff (S : Subalgebra R[X] (FormalStarSeries c)) :
    Function.Injective (quotLiftEvalZero S) ↔ IsParamSaturated S := by
  rw [injective_iff_map_eq_zero, TwoSidedIdeal.Quotient.forall,
    ← ker_restrictEvalZero_eq_asIdeal_iff]
  refine ⟨fun hinj ↦ ?_, fun hker a ha ↦ ?_⟩
  · ext a
    rw [RingHom.mem_ker, RingHom.coe_coe, TwoSidedIdeal.mem_asIdeal,
      ← TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    refine ⟨fun ha ↦ hinj a ?_, fun ha ↦ ?_⟩
    · rw [quotLiftEvalZero_mk]; exact ha
    · have h0 := congrArg (quotLiftEvalZero S) ha
      rw [quotLiftEvalZero_mk, map_zero] at h0
      exact h0
  · rw [quotLiftEvalZero_mk] at ha
    have hmem : a ∈ (TwoSidedIdeal.span {paramElt S}).asIdeal := by
      rw [← hker, RingHom.mem_ker, RingHom.coe_coe]; exact ha
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mp hmem)

/-- Saturation biconditional: for any `R[X]`-subalgebra `S ≤ FormalStarSeries c` containing all
constant series `constLinear c a`, `quotLiftEvalZero S : S ⧸ ħ S →ₐ[R] P` is bijective if and
only if `S` is `ħ`-saturated. -/
theorem quotLiftEvalZero_bijective_iff {S : Subalgebra R[X] (FormalStarSeries c)}
    (hconst : Set.range (constLinear c) ⊆ S) :
    Function.Bijective (quotLiftEvalZero S) ↔ IsParamSaturated S :=
  ⟨fun h ↦ (quotLiftEvalZero_injective_iff S).mp h.1,
    fun h ↦ ⟨(quotLiftEvalZero_injective_iff S).mpr h, quotLiftEvalZero_surjective hconst⟩⟩

/-- Canonical `R`-algebra isomorphism `S ⧸ ħ S ≃ₐ[R] P` for an `ħ`-saturated `R[X]`-subalgebra
`S ≤ FormalStarSeries c` containing all constant series. -/
noncomputable def quotEquivOfIsParamSaturated {S : Subalgebra R[X] (FormalStarSeries c)}
    (hconst : Set.range (constLinear c) ⊆ S) (hsat : IsParamSaturated S) :
    (S ⧸ TwoSidedIdeal.span {paramElt S}) ≃ₐ[R] P :=
  AlgEquiv.ofBijective (quotLiftEvalZero S) ((quotLiftEvalZero_bijective_iff hconst).mpr hsat)

@[simp, grind =]
theorem quotEquivOfIsParamSaturated_mk {S : Subalgebra R[X] (FormalStarSeries c)}
    (hconst : Set.range (constLinear c) ⊆ S) (hsat : IsParamSaturated S) (x : S) :
    quotEquivOfIsParamSaturated hconst hsat
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {paramElt S}) x) =
      (x : FormalStarSeries c).coeff 0 :=
  quotLiftEvalZero_mk S x

@[simp, grind =]
theorem quotEquivOfIsParamSaturated_symm_apply {S : Subalgebra R[X] (FormalStarSeries c)}
    (hconst : Set.range (constLinear c) ⊆ S) (hsat : IsParamSaturated S) (a : P) :
    (quotEquivOfIsParamSaturated hconst hsat).symm a =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {paramElt S})
        ⟨constLinear c a, hconst ⟨a, rfl⟩⟩ :=
  (quotEquivOfIsParamSaturated hconst hsat).symm_apply_eq.mpr <| by
    rw [quotEquivOfIsParamSaturated_mk, coeff_zero_constLinear]

/-- For an `ħ`-saturated `R[X]`-subalgebra `S` containing constant series, the Dirac-Poisson
semiclassical bracket of `restrictEvalZero S` recovers `starPoissonBracket c`. -/
theorem semiclassicalPoissonBracket_restrictEvalZero_eq
    {S : Subalgebra R[X] (FormalStarSeries c)}
    (hconst : Set.range (constLinear c) ⊆ S) (hsat : IsParamSaturated S) :
    ((isCentralRegularQuantization_restrictEvalZero_iff hconst).mpr
        hsat).semiclassicalPoissonBracket =
      starPoissonBracket c := by
  let hπ := (isCentralRegularQuantization_restrictEvalZero_iff hconst).mpr hsat
  symm
  rw [AlgHom.IsCentralRegularQuantization.eq_semiclassicalPoissonBracket_iff]
  intro x y
  have hx' : formalParam c * (hπ.commutatorDiv x y : FormalStarSeries c) =
      (x : FormalStarSeries c) * (y : FormalStarSeries c) -
        (y : FormalStarSeries c) * (x : FormalStarSeries c) :=
    congrArg Subtype.val (hπ.mul_commutatorDiv x y)
  have hdiv : (hπ.commutatorDiv x y : FormalStarSeries c) =
      (isCentralRegularQuantization_evalZero c).commutatorDiv x.val y.val :=
    (isCentralRegularQuantization_evalZero c).eq_commutatorDiv_iff.mpr hx'
  change starPoissonBracket c (evalZero c x.val) (evalZero c y.val) =
    evalZero c (hπ.commutatorDiv x y : FormalStarSeries c)
  rw [hdiv, starPoissonBracket_eq_semiclassicalPoissonBracket,
    (isCentralRegularQuantization_evalZero c).semiclassicalPoissonBracket_mk]

/-- If `r : R` is a unit and `paramElt S - algebraMap R S r` fails to be a unit in `S`, then
`S` is a proper subalgebra of `FormalStarSeries c`. -/
theorem ne_top_of_not_isUnit_sub_param {S : Subalgebra R[X] (FormalStarSeries c)} {r : R}
    (hr : IsUnit r) (hnot : ¬ IsUnit (paramElt S - algebraMap R S r)) : S ≠ ⊤ := by
  intro htop
  obtain ⟨u, hu⟩ := isUnit_sub_param_of_isUnit (c := c) hr
  have huS : (u : FormalStarSeries c) ∈ S := htop.symm ▸ trivial
  have hinvS : ((↑u⁻¹ : FormalStarSeries c)) ∈ S := htop.symm ▸ trivial
  let uS : Sˣ :=
    ⟨⟨u, huS⟩, ⟨↑u⁻¹, hinvS⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩
  exact hnot ⟨uS, Subtype.ext <| by
    simpa only [uS, Subalgebra.coe_sub, coe_paramElt, Subalgebra.coe_algebraMap] using hu⟩

end ParamSaturation

end FormalStarSeries

namespace LinearMap

section Witnesses

/-- The trivial (undeformed) star-product cochains on `P`: `c 0 = LinearMap.mul R P` and
`c (m + 1) = 0`. -/
def classicalStarCoeffs (R P : Type*) [CommRing R] [CommRing P] [Algebra R P] :
    ℕ → P →ₗ[R] P →ₗ[R] P
  | 0 => LinearMap.mul R P
  | _ + 1 => 0

@[simp, grind =] theorem classicalStarCoeffs_zero (R P : Type*) [CommRing R] [CommRing P]
    [Algebra R P] : classicalStarCoeffs R P 0 = LinearMap.mul R P := (rfl)

@[simp, grind =] theorem classicalStarCoeffs_succ (R P : Type*) [CommRing R] [CommRing P]
    [Algebra R P] (m : ℕ) : classicalStarCoeffs R P (m + 1) = 0 := (rfl)

/-- The undeformed cochains `classicalStarCoeffs R P` satisfy `IsStarProductCoeffs`. -/
theorem isStarProductCoeffs_classicalStarCoeffs (R P : Type*)
    [CommRing R] [CommRing P] [Algebra R P] :
    IsStarProductCoeffs (classicalStarCoeffs R P) := by
  refine ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun n a b d ↦ ?_⟩
  cases n with
  | zero => simp [mul_assoc]
  | succ m =>
    have hzero : ∀ F : ℕ → ℕ → P, (∀ i1 i2, i1 + i2 = m + 1 → F i1 i2 = 0) →
        ∑ i ∈ Finset.antidiagonal (m + 1), F i.1 i.2 = 0 := fun F hF ↦
      Finset.sum_eq_zero fun i hi ↦ hF i.1 i.2 (Finset.mem_antidiagonal.mp hi)
    rw [hzero (fun i1 i2 ↦ classicalStarCoeffs R P i1 (classicalStarCoeffs R P i2 a b) d)
        (fun i1 i2 h ↦ by rcases i1 with _ | i1 <;> simp_all),
      hzero (fun i1 i2 ↦ classicalStarCoeffs R P i1 a (classicalStarCoeffs R P i2 b d))
        (fun i1 i2 h ↦ by rcases i1 with _ | i1 <;> simp_all)]

/-- Registered `Fact` instance for `classicalStarCoeffs R P`. -/
instance instFactIsStarProductCoeffsClassical (R P : Type*) [CommRing R] [CommRing P]
    [Algebra R P] : Fact (IsStarProductCoeffs (classicalStarCoeffs R P)) :=
  ⟨isStarProductCoeffs_classicalStarCoeffs R P⟩

/-- The undeformed cochains `classicalStarCoeffs R P` define a bidifferential star product of
order `(0, 0)`. -/
theorem isBidifferentialStarProduct_classicalStarCoeffs (R P : Type*)
    [CommRing R] [CommRing P] [Algebra R P] :
    IsBidifferentialStarProduct (classicalStarCoeffs R P) := by
  refine ⟨isStarProductCoeffs_classicalStarCoeffs R P, fun m ↦ ⟨0, 0, fun a b ↦ ?_⟩⟩
  cases m with
  | zero =>
    rw [classicalStarCoeffs_zero, TauCeti.mem_differentialOperators_zero_iff,
      TauCeti.mem_differentialOperators_zero_iff]
    exact ⟨fun x y ↦ by simp [mul_left_comm], fun x y ↦ by simp [mul_left_comm]⟩
  | succ m =>
    rw [classicalStarCoeffs_succ]
    exact ⟨zero_mem _, TauCeti.mem_differentialOperators_zero_iff.mpr fun x y ↦ by simp⟩

/-- Negative witness over `[Nontrivial R]`: `fun _ ↦ LinearMap.mul R R` fails
`IsStarProductCoeffs`. -/
theorem not_isStarProductCoeffs_const_mul (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsStarProductCoeffs (fun _ : ℕ ↦ LinearMap.mul R R) := fun h ↦ by
  have h0 := h.one_left_succ 0 1
  simp at h0

/-- Negative witness over `[Nontrivial R]`: `fun _ ↦ LinearMap.mul R R` is not a
bidifferential star product. -/
theorem not_isBidifferentialStarProduct_const_mul (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsBidifferentialStarProduct (fun _ : ℕ ↦ LinearMap.mul R R) :=
  fun h ↦ not_isStarProductCoeffs_const_mul R h.isStarProductCoeffs

section NonBidifferentialWitness

/-- A normalized star-product cochain sequence on `ℕ → R` whose first-order cochain is not a
differential operator of finite order. -/
def projectionStarCoeffs (R : Type*) [CommRing R] :
    ℕ → (ℕ → R) →ₗ[R] (ℕ → R) →ₗ[R] (ℕ → R)
  | 0 => LinearMap.mul R (ℕ → R)
  | 1 => LinearMap.mk₂ R (fun a b k ↦ (a 0 - a k) * (b 0 - b k))
      (fun a₁ a₂ b ↦ by ext k; simp; ring)
      (fun r a b ↦ by ext k; simp; ring)
      (fun a b₁ b₂ ↦ by ext k; simp; ring)
      (fun r a b ↦ by ext k; simp; ring)
  | _ + 2 => 0

@[simp, grind =] theorem projectionStarCoeffs_zero (R : Type*) [CommRing R] :
    projectionStarCoeffs R 0 = LinearMap.mul R (ℕ → R) := (rfl)

@[simp, grind =] theorem projectionStarCoeffs_one_apply (R : Type*) [CommRing R]
    (a b : ℕ → R) (k : ℕ) :
    projectionStarCoeffs R 1 a b k = (a 0 - a k) * (b 0 - b k) := (rfl)

@[simp, grind =] theorem projectionStarCoeffs_succ_succ (R : Type*) [CommRing R] (m : ℕ) :
    projectionStarCoeffs R (m + 2) = 0 := (rfl)

/-- Over any commutative ring `R`, `projectionStarCoeffs R` satisfies `IsStarProductCoeffs`. -/
theorem isStarProductCoeffs_projectionStarCoeffs (R : Type*) [CommRing R] :
    IsStarProductCoeffs (projectionStarCoeffs R) := by
  refine ⟨rfl, fun m a ↦ ?_, fun m a ↦ ?_, fun n a b d ↦ ?_⟩
  · cases m <;> ext k <;> simp
  · cases m <;> ext k <;> simp
  · rcases n with _ | _ | _ | m
    · simp [mul_assoc]
    · have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
      rw [h1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      ext k; simp; ring
    · have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
      rw [h2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      ext k; simp; ring
    · have hz : ∀ i ∈ Finset.antidiagonal (m + 3),
          (∀ x y : ℕ → R,
            projectionStarCoeffs R i.1 (projectionStarCoeffs R i.2 x y) d = 0) :=
        fun ⟨i1, i2⟩ hi x y ↦ by
          rw [Finset.mem_antidiagonal] at hi
          rcases i1 with _ | _ | i1 <;> rcases i2 with _ | _ | i2 <;> simp_all
      have hz' : ∀ i ∈ Finset.antidiagonal (m + 3),
          projectionStarCoeffs R i.1 a (projectionStarCoeffs R i.2 b d) = 0 :=
        fun ⟨i1, i2⟩ hi ↦ by
          rw [Finset.mem_antidiagonal] at hi
          rcases i1 with _ | _ | i1 <;> rcases i2 with _ | _ | i2 <;> simp_all
      rw [Finset.sum_eq_zero fun i hi ↦ hz i hi a b, Finset.sum_eq_zero hz']

/-- Over any `[Nontrivial R]`, `projectionStarCoeffs R` fails `IsBidifferentialStarProduct`
even though it satisfies `IsStarProductCoeffs`. -/
theorem not_isBidifferentialStarProduct_projectionStarCoeffs (R : Type*)
    [CommRing R] [Nontrivial R] : ¬ IsBidifferentialStarProduct (projectionStarCoeffs R) := by
  intro h
  obtain ⟨k, _, hk⟩ := h.bidifferential 1
  let f : ℕ → R := fun m ↦ if m = 0 then 0 else 1
  have hvan : (TauCeti.smulCommutator R f ^ (k + 1)) (projectionStarCoeffs R 1 f) = 0 :=
    TauCeti.smulCommutator_pow_eq_zero (hk f 1).1 (Nat.lt_succ_self k) f
  let P0 : (ℕ → R) →ₗ[R] (ℕ → R) :=
    { toFun := fun b _ ↦ b 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let E : (ℕ → R) →ₗ[R] (ℕ → R) := LinearMap.mul R (ℕ → R) f ∘ₗ P0
  have hE (b : ℕ → R) (m : ℕ) : E b m = f m * b 0 := rfl
  have hstep1 : TauCeti.smulCommutator R f (projectionStarCoeffs R 1 f) = E := by
    ext b m
    rw [TauCeti.smulCommutator_apply_apply, hE]
    simp only [Pi.sub_apply, smul_eq_mul, projectionStarCoeffs_one_apply, f]
    by_cases hm : m = 0 <;> simp [hm]
  have hstepE : TauCeti.smulCommutator R f E = -E := by
    ext b m
    rw [TauCeti.smulCommutator_apply_apply, LinearMap.neg_apply, Pi.neg_apply, Pi.sub_apply,
      smul_eq_mul, smul_eq_mul, Pi.mul_apply, hE, hE, Pi.mul_apply]
    simp only [f]
    by_cases hm : m = 0 <;> simp [hm]
  have hpow : ∀ n : ℕ,
      (TauCeti.smulCommutator R f ^ (n + 1)) (projectionStarCoeffs R 1 f) = (-1 : R) ^ n • E := by
    intro n
    induction n with
    | zero => simpa using hstep1
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hstepE, smul_neg, ← neg_smul,
        pow_succ', neg_one_mul]
  have heval := congrArg (fun T : (ℕ → R) →ₗ[R] (ℕ → R) ↦ T 1 1) hvan
  rw [hpow k] at heval
  simp only [LinearMap.smul_apply, Pi.smul_apply, hE, Pi.one_apply, mul_one,
    LinearMap.zero_apply, Pi.zero_apply, smul_eq_mul, f, one_ne_zero, ↓reduceIte] at heval
  exact (isUnit_neg_one.pow k).ne_zero heval

end NonBidifferentialWitness

end Witnesses

end LinearMap

namespace FormalStarSeries

section SubdiagWitness

open scoped Polynomial

variable (R : Type*) [CommRing R]

/-- On `P = ℕ → R` with the undeformed classical product, the `R[X]`-subalgebra of formal
series `f = p + r` with `p ∈ P[ħ]` polynomial and `r` supported strictly below the diagonal for
`n ≥ 1` (`rₙ(m) = 0` for all `1 ≤ n ≤ m`). -/
noncomputable def subdiagSubalgebra :
    Subalgebra R[X] (FormalStarSeries (LinearMap.classicalStarCoeffs R (ℕ → R))) where
  carrier := { f | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, n ≤ m → f.coeff n m = 0 }
  mul_mem' := by
    intro f g ⟨Nf, hf⟩ ⟨Ng, hg⟩
    refine ⟨Nf + Ng, fun n hn m hm ↦ ?_⟩
    rw [coeff_mul]
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases i with ⟨_ | i1, i2⟩
    · rw [Finset.mem_antidiagonal, zero_add] at hi; subst hi
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_antidiagonal] at hj
      rcases le_or_gt Nf j.1 with hfj | hfj
      · simp [hf j.1 hfj m (by omega)]
      · simp [hg j.2 (by omega) m (by omega)]
    · simp
  add_mem' := fun ⟨Nf, hf⟩ ⟨Ng, hg⟩ ↦ ⟨max Nf Ng, fun n hn m hm ↦ by
    simp [hf n ((le_max_left Nf Ng).trans hn) m hm,
      hg n ((le_max_right Nf Ng).trans hn) m hm]⟩
  algebraMap_mem' p := ⟨p.natDegree + 1, fun n hn m _ ↦ by
    rw [coeff_algebraMap_polynomial, Polynomial.coeff_eq_zero_of_natDegree_lt hn, map_zero]; rfl⟩

/-- Membership criterion for `FormalStarSeries.subdiagSubalgebra R`. -/
theorem mem_subdiagSubalgebra_iff
    {f : FormalStarSeries (LinearMap.classicalStarCoeffs R (ℕ → R))} :
    f ∈ subdiagSubalgebra R ↔
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, n ≤ m → f.coeff n m = 0 := Iff.rfl

/-- Polynomial-plus-subdiagonal decomposition characterizing `subdiagSubalgebra R`. -/
theorem mem_subdiagSubalgebra_iff_exists_polynomial_add
    {f : FormalStarSeries (LinearMap.classicalStarCoeffs R (ℕ → R))} :
    f ∈ subdiagSubalgebra R ↔
      ∃ (p : Polynomial (ℕ → R))
        (r : FormalStarSeries (LinearMap.classicalStarCoeffs R (ℕ → R))),
        (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, n ≤ m → r.coeff n m = 0) ∧
          f = ⟨(p : PowerSeries (ℕ → R))⟩ + r := by
  rw [mem_subdiagSubalgebra_iff]
  refine ⟨fun ⟨N, hN⟩ ↦ ?_, fun ⟨p, r, hr, hfr⟩ ↦ ?_⟩
  · refine ⟨∑ i ∈ Finset.range N, Polynomial.monomial i (f.coeff i),
      ⟨PowerSeries.mk fun n ↦ if n < N then 0 else f.coeff n⟩, fun n hn m hm ↦ ?_,
      ext_coeff fun n ↦ ?_⟩
    · simp only [coeff_mk, PowerSeries.coeff_mk]
      split_ifs with hlt
      · rfl
      · exact hN n (Nat.le_of_not_lt hlt) m hm
    · simp only [coeff_add, coeff_mk, Polynomial.coeff_coe, PowerSeries.coeff_mk]
      rw [← Polynomial.lcoeff_apply (R := ℕ → R) n, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq,
        Finset.mem_range]
      split_ifs <;> simp
  · refine ⟨p.natDegree + 1, fun n hn m hm ↦ ?_⟩
    rw [hfr, coeff_add, coeff_mk, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_add]
    exact hr n (by omega) m hm

/-- Every constant series lies in `subdiagSubalgebra R`. -/
theorem range_constLinear_subset_subdiag :
    Set.range (constLinear (LinearMap.classicalStarCoeffs R (ℕ → R))) ⊆
      subdiagSubalgebra R := by
  rintro _ ⟨a, rfl⟩
  refine (mem_subdiagSubalgebra_iff R).mpr ⟨1, fun n hn m _ ↦ ?_⟩
  rcases n with _ | n
  · omega
  · simp

private noncomputable def diagOnes :
    FormalStarSeries (LinearMap.classicalStarCoeffs R (ℕ → R)) :=
  ⟨PowerSeries.mk fun n m ↦ if m = n then (1 : R) else 0⟩

private theorem formalParam_mul_diagOnes_mem_subdiag :
    formalParam (LinearMap.classicalStarCoeffs R (ℕ → R)) * diagOnes R ∈
      subdiagSubalgebra R := by
  rw [mem_subdiagSubalgebra_iff]
  refine ⟨1, fun n hn m hm ↦ ?_⟩
  rcases n with _ | k
  · omega
  · rw [coeff_succ_formalParam_mul]
    have hne : m ≠ k := by omega
    simp [diagOnes, hne]

section NontrivialSubdiag

variable [Nontrivial R]

private theorem diagOnes_notMem_subdiag : diagOnes R ∉ subdiagSubalgebra R := by
  rw [mem_subdiagSubalgebra_iff]; rintro ⟨N, hN⟩
  have h := hN N le_rfl N le_rfl; simp [diagOnes] at h

/-- Over any `[Nontrivial R]`, `subdiagSubalgebra R` contains `Set.range constLinear` and `R[X]`,
yet fails `IsParamSaturated`. -/
theorem not_isParamSaturated_subdiagSubalgebra : ¬ IsParamSaturated (subdiagSubalgebra R) :=
  fun hsat ↦
    diagOnes_notMem_subdiag R (hsat (diagOnes R) (formalParam_mul_diagOnes_mem_subdiag R))

/-- Explicit kernel separation on `subdiagSubalgebra R`: there exists `f ∈ subdiagSubalgebra R`
with `evalZero _ f = 0` that is not `formalParam _ * h` for any `h ∈ subdiagSubalgebra R`. -/
theorem exists_mem_ker_not_exists_param_mul_subdiag :
    ∃ f ∈ subdiagSubalgebra R, evalZero (LinearMap.classicalStarCoeffs R (ℕ → R)) f = 0 ∧
      ¬ ∃ h ∈ subdiagSubalgebra R,
        f = formalParam (LinearMap.classicalStarCoeffs R (ℕ → R)) * h := by
  refine ⟨formalParam _ * diagOnes R, formalParam_mul_diagOnes_mem_subdiag R,
    coeff_zero_formalParam_mul (diagOnes R), fun ⟨h, hhS, hfh⟩ ↦ ?_⟩
  have heq : diagOnes R = h := formalParam_mul_injective hfh
  exact diagOnes_notMem_subdiag R (heq ▸ hhS)

/-- Over any `[Nontrivial R]`, `paramElt (subdiagSubalgebra R) - 1` is not a unit in
`subdiagSubalgebra R`, witnessing `ne_top_of_not_isUnit_sub_param`. -/
theorem not_isUnit_sub_param_one_subdiag :
    ¬ IsUnit (paramElt (subdiagSubalgebra R) - algebraMap R (subdiagSubalgebra R) 1) := by
  rintro ⟨u, hu⟩
  have hmul : (formalParam (LinearMap.classicalStarCoeffs R (ℕ → R)) -
      algebraMap R (FormalStarSeries (LinearMap.classicalStarCoeffs R (ℕ → R))) 1) *
      (u⁻¹.val : FormalStarSeries (LinearMap.classicalStarCoeffs R (ℕ → R))) = 1 := by
    simpa only [hu, Subalgebra.coe_mul, Subalgebra.coe_sub, coe_paramElt,
      Subalgebra.coe_algebraMap, Subalgebra.coe_one] using congrArg Subtype.val u.mul_inv
  let v : FormalStarSeries (LinearMap.classicalStarCoeffs R (ℕ → R)) := (u⁻¹.val : _)
  have hv_eq : ∀ n : ℕ, v.coeff n = -1 := fun n ↦ by
    induction n with
    | zero =>
      have h0 := congrArg (coeff 0) hmul
      rw [sub_mul, coeff_sub, coeff_zero_formalParam_mul, map_one, one_mul, zero_sub,
        coeff_zero_one] at h0
      exact neg_eq_iff_eq_neg.mp h0
    | succ k ih =>
      have hk := congrArg (coeff (k + 1)) hmul
      rw [sub_mul, coeff_sub, coeff_succ_formalParam_mul, map_one, one_mul, coeff_succ_one,
        sub_eq_zero] at hk
      rw [← hk, ih]
  obtain ⟨N, hN⟩ := (mem_subdiagSubalgebra_iff R).mp u⁻¹.val.property
  have h0 := hN N le_rfl N le_rfl
  rw [hv_eq N] at h0
  exact one_ne_zero (neg_eq_zero.mp h0)

/-- Over any `[Nontrivial R]`, `subdiagSubalgebra R` is a proper subalgebra of
`FormalStarSeries (LinearMap.classicalStarCoeffs R (ℕ → R))`. -/
theorem subdiagSubalgebra_ne_top : subdiagSubalgebra R ≠ ⊤ :=
  ne_top_of_not_isUnit_sub_param isUnit_one (not_isUnit_sub_param_one_subdiag R)

end NontrivialSubdiag

end SubdiagWitness

end FormalStarSeries

end
