module

public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import TauCeti.RingTheory.DividedPowerAlgebra.BaseChange
public import TauCeti.RingTheory.DividedPowerAlgebra.Representability

/-!
# Universal Divided Squares, Homogeneous Polynomial Laws, and Characteristic-Free Base Change

Over a commutative ring `R` in which `2` is not invertible, a quadratic map `Q : QuadraticMap R M N`
is not determined by its polar bilinear map `Q.polarBilin`, and scalar extension formulas involving
`⅟(2 : R) • Q.polarBilin` are unavailable. Roby's divided power algebra `DividedPowerAlgebra R M`
resolves both phenomena: its degree-`2` homogeneous piece
`Γ^2_R(M) = DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := M) 2` carries the universal
divided-square quadratic map `x ↦ dp R 2 x`, representing all quadratic maps out of `M` and
identifying them with degree-`2` homogeneous polynomial laws and with characteristic-free scalar
extensions.

## Main declarations

* `DividedPowerAlgebra.dp_one_add`, `DividedPowerAlgebra.dp_one_smul`,
  `DividedPowerAlgebra.dp_two_smul`, `DividedPowerAlgebra.dp_one_sq`,
  `DividedPowerAlgebra.dp_two_add`, `DividedPowerAlgebra.dp_one_mul_dp_one_eq_sub`: degree-`1` and
  degree-`2` divided-power identities in `DividedPowerAlgebra R M`.
* `DividedPowerAlgebra.dividedSquareCrossBilin`, `QuadraticMap.universalDividedSquare`,
  `QuadraticMap.evalUniversalDividedSquare`: the symmetric cross pairing
  `β_M : M →ₗ[R] M →ₗ[R] Γ^2_R(M)`, universal divided-square quadratic map `M → Γ^2_R(M)`, and
  `S`-linear evaluation `(Γ^2_R(M) →ₗ[R] N) →ₗ[S] QuadraticMap R M N`.
* `QuadraticMap.span_range_universalDividedSquare_eq_top`,
  `DividedPowerAlgebra.homogeneousSubmodule_two_ext`: spanning of `Γ^2_R(M)` by pure divided squares
  over any commutative ring `R` and linear-map extensionality.
* `QuadraticMap.liftDividedSquare`, `QuadraticMap.universalDividedSquareEquiv`: unique `R`-linear
  divided-square lift `Γ^2_R(M) →ₗ[R] N` (via the square-zero algebra `R × (M × N)`) and universal
  `S`-linear isomorphism `(Γ^2_R(M) →ₗ[R] N) ≃ₗ[S] QuadraticMap R M N`, natural in `M` and `N`.
* `QuadraticMap.toHomogeneousPolynomialLaw`, `QuadraticMap.toPolynomialLaw`,
  `QuadraticMap.homogeneousPolynomialLawTwoEquiv`: `R`-linear equivalence
  `PolynomialLaw.homogeneousSubmodule R M N 2 ≃ₗ[R] QuadraticMap R M N` via ground evaluation.
* `QuadraticMap.charTwoHyperbolicForm`, `QuadraticMap.exists_liftDividedSquare_charTwo_separation`:
  characteristic-`2` separation witness `Q(x) = x 0 * x 1` on `Fin 2 → ZMod 2`.
* `QuadraticMap.extendScalars`, `QuadraticMap.extendScalarsEquiv`,
  `QuadraticMap.charFreeBaseChange`, `QuadraticForm.charFreeBaseChange`,
  `QuadraticForm.charFreeBaseChange_eq_baseChange`: characteristic-free lifted scalar extension and
  vector- and scalar-valued base change along any commutative `R`-algebra `A`, agreeing with
  `QuadraticForm.baseChange` when `[Invertible (2 : R)]`.
-/

public section

noncomputable section

open scoped TensorProduct
open LinearMap (BilinMap)
open TensorProduct

namespace DividedPowerAlgebra

section CommSemiring

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- In degree `1`, `dp R 1 (x + y) = dp R 1 x + dp R 1 y`. -/
@[simp, grind =] theorem dp_one_add (x y : M) : dp R 1 (x + y) = dp R 1 x + dp R 1 y := by
  simpa [embed_def] using map_add (embed R M) x y

/-- In degree `1`, the divided-power scalar relation gives `dp R 1 (r • x) = r • dp R 1 x`. -/
@[simp, grind =] theorem dp_one_smul (r : R) (x : M) : dp R 1 (r • x) = r • dp R 1 x := by
  rw [dp_smul, pow_one]

/-- The degree-`1` divided power of `0` vanishes. -/
@[simp, grind =] theorem dp_one_zero : dp R 1 (0 : M) = 0 := dp_null_of_ne_zero one_ne_zero

/-- The degree-`2` divided power of `0` vanishes. -/
@[simp, grind =] theorem dp_two_zero : dp R 2 (0 : M) = 0 := dp_null_of_ne_zero (by decide)

/-- In degree `2`, the divided-power scalar relation gives `dp R 2 (r • x) = (r ^ 2) • dp R 2 x`. -/
theorem dp_two_smul (r : R) (x : M) : dp R 2 (r • x) = (r ^ 2) • dp R 2 x := dp_smul

/-- Squaring a degree-`1` divided power gives `dp R 1 x ^ 2 = 2 • dp R 2 x`. -/
theorem dp_one_sq (x : M) : dp R 1 x ^ 2 = 2 • dp R 2 x := by rw [_root_.sq, dp_mul]; rfl

/-- In degree `2`, `dp R 2 (x + y) = dp R 2 x + dp R 2 y + dp R 1 x * dp R 1 y`. -/
theorem dp_two_add (x y : M) :
    dp R 2 (x + y) = dp R 2 x + dp R 2 y + dp R 1 x * dp R 1 y := by
  rw [dp_add, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    dp_zero, dp_zero, one_mul, mul_one]
  abel

/-- A product `dp R 1 x * dp R 1 y` of degree-`1` divided powers lies in `Γ^2_R(M)`. -/
theorem dp_one_mul_dp_one_mem_homogeneousSubmodule (x y : M) :
    dp R 1 x * dp R 1 y ∈ homogeneousSubmodule (R := R) (M := M) 2 :=
  mul_mem_homogeneousSubmodule (dp_mem_homogeneousSubmodule 1 x) (dp_mem_homogeneousSubmodule 1 y)

variable (R M) in
/-- The divided-square cross pairing `β_M : M →ₗ[R] M →ₗ[R] Γ^2_R(M)` sending `(x, y)` to
`dp R 1 x * dp R 1 y` in the degree-`2` homogeneous piece of `DividedPowerAlgebra R M`. -/
def dividedSquareCrossBilin : BilinMap R M (homogeneousSubmodule (R := R) (M := M) 2) :=
  LinearMap.mk₂ R
    (fun x y ↦ ⟨dp R 1 x * dp R 1 y, dp_one_mul_dp_one_mem_homogeneousSubmodule x y⟩)
    (fun _ _ _ ↦ Subtype.ext <| by simp [add_mul]) (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp [mul_add]) (fun _ _ _ ↦ Subtype.ext <| by simp)

/-- Evaluating `dividedSquareCrossBilin R M` on `(x, y)` yields `dp R 1 x * dp R 1 y` in
`Γ^2_R(M)`. -/
@[simp, grind =] theorem dividedSquareCrossBilin_apply (x y : M) :
    dividedSquareCrossBilin R M x y =
      ⟨dp R 1 x * dp R 1 y, dp_one_mul_dp_one_mem_homogeneousSubmodule x y⟩ := (rfl)

/-- Coercing `dividedSquareCrossBilin R M x y` to `DividedPowerAlgebra R M` yields
`dp R 1 x * dp R 1 y`. -/
@[grind =] theorem coe_dividedSquareCrossBilin_apply (x y : M) :
    (dividedSquareCrossBilin R M x y : DividedPowerAlgebra R M) = dp R 1 x * dp R 1 y := (rfl)

/-- The divided-square cross pairing is symmetric: `β_M(x, y) = β_M(y, x)`. -/
theorem dividedSquareCrossBilin_comm (x y : M) :
    dividedSquareCrossBilin R M x y = dividedSquareCrossBilin R M y x :=
  Subtype.ext (mul_comm (dp R 1 x) (dp R 1 y))

/-- Flipping the arguments of `dividedSquareCrossBilin R M` leaves it unchanged. -/
@[simp, grind =] theorem flip_dividedSquareCrossBilin :
    (dividedSquareCrossBilin R M).flip = dividedSquareCrossBilin R M :=
  LinearMap.ext₂ fun x y ↦ dividedSquareCrossBilin_comm y x

/-- On the diagonal, `dividedSquareCrossBilin R M x x = 2 • ⟨dp R 2 x, _⟩`. -/
theorem dividedSquareCrossBilin_self (x : M) :
    dividedSquareCrossBilin R M x x = 2 • ⟨dp R 2 x, dp_mem_homogeneousSubmodule 2 x⟩ := by
  ext; rw [coe_dividedSquareCrossBilin_apply, Submodule.coe_smul_of_tower, ← _root_.sq, dp_one_sq]

/-- Applying `mapHomogeneousSubmodule f 2` to `dp R 1 x * dp R 1 y` yields
`dp R 1 (f x) * dp R 1 (f y)`. -/
@[simp, grind =] theorem mapHomogeneousSubmodule_dp_one_mul_dp_one (f : M →ₗ[R] N) (x y : M) :
    mapHomogeneousSubmodule f 2
        ⟨dp R 1 x * dp R 1 y, dp_one_mul_dp_one_mem_homogeneousSubmodule x y⟩ =
      ⟨dp R 1 (f x) * dp R 1 (f y), dp_one_mul_dp_one_mem_homogeneousSubmodule (f x) (f y)⟩ := by
  ext; simp

/-- Naturality of `dividedSquareCrossBilin` under an `R`-linear map `f : M →ₗ[R] N`. -/
@[grind =] theorem mapHomogeneousSubmodule_dividedSquareCrossBilin (f : M →ₗ[R] N) (x y : M) :
    mapHomogeneousSubmodule f 2 (dividedSquareCrossBilin R M x y) =
      dividedSquareCrossBilin R N (f x) (f y) := by simp

end CommSemiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- In degree `1`, `dp R 1 (-x) = -dp R 1 x`. -/
@[simp, grind =] theorem dp_one_neg (x : M) : dp R 1 (-x) = -dp R 1 x := by
  simpa [embed_def] using map_neg (embed R M) x

/-- In degree `1`, `dp R 1 (x - y) = dp R 1 x - dp R 1 y`. -/
@[simp, grind =] theorem dp_one_sub (x y : M) : dp R 1 (x - y) = dp R 1 x - dp R 1 y := by
  simpa [embed_def] using map_sub (embed R M) x y

/-- Over a commutative ring, `dp R 1 x * dp R 1 y = dp R 2 (x + y) - dp R 2 x - dp R 2 y`. -/
theorem dp_one_mul_dp_one_eq_sub (x y : M) :
    dp R 1 x * dp R 1 y = dp R 2 (x + y) - dp R 2 x - dp R 2 y := by rw [dp_two_add]; abel

end CommRing

end DividedPowerAlgebra

namespace QuadraticMap

open DividedPowerAlgebra

section CommSemiring

variable {R M N S : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [Semiring S] [Module S N]
  [SMulCommClass S R N] [SMulCommClass R S N]

variable (R M) in
/-- The universal divided-square quadratic map `M → Γ^2_R(M)` sending `x` to
`⟨dp R 2 x, dp_mem_homogeneousSubmodule 2 x⟩`, with companion bilinear map
`DividedPowerAlgebra.dividedSquareCrossBilin R M`. -/
def universalDividedSquare : QuadraticMap R M (homogeneousSubmodule (R := R) (M := M) 2) where
  toFun x := ⟨dp R 2 x, dp_mem_homogeneousSubmodule 2 x⟩
  toFun_smul r x := Subtype.ext <| by
    change dp R 2 (r • x) = (r * r) • dp R 2 x; rw [← _root_.sq, dp_two_smul]
  exists_companion' := ⟨dividedSquareCrossBilin R M, fun x y ↦ Subtype.ext (dp_two_add x y)⟩

/-- Evaluating `universalDividedSquare R M` on `x` yields `⟨dp R 2 x, _⟩` in `Γ^2_R(M)`. -/
@[simp, grind =] theorem universalDividedSquare_apply (x : M) :
    universalDividedSquare R M x = ⟨dp R 2 x, dp_mem_homogeneousSubmodule 2 x⟩ := (rfl)

/-- Coercing `universalDividedSquare R M x` to `DividedPowerAlgebra R M` yields `dp R 2 x`. -/
@[grind =] theorem coe_universalDividedSquare_apply (x : M) :
    (universalDividedSquare R M x : DividedPowerAlgebra R M) = dp R 2 x := (rfl)

/-- Companion expansion for `QuadraticMap.universalDividedSquare`. -/
theorem universalDividedSquare_add (x y : M) :
    universalDividedSquare R M (x + y) =
      universalDividedSquare R M x + universalDividedSquare R M y +
        dividedSquareCrossBilin R M x y := Subtype.ext (dp_two_add x y)

/-- Naturality of `universalDividedSquare` under an `R`-linear map `f : M →ₗ[R] N`. -/
@[simp, grind =] theorem mapHomogeneousSubmodule_comp_universalDividedSquare (f : M →ₗ[R] N) :
    (mapHomogeneousSubmodule f 2).compQuadraticMap (universalDividedSquare R M) =
      (universalDividedSquare R N).comp f := by ext x; simp

variable (R M N S) in
/-- The universal quadratic evaluation map
`Φ_{M, N} : (Γ^2_R(M) →ₗ[R] N) →ₗ[S] QuadraticMap R M N` sending `ℓ` to
`ℓ.compQuadraticMap (universalDividedSquare R M)`. -/
def evalUniversalDividedSquare :
    (homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] N) →ₗ[S] QuadraticMap R M N where
  toFun ℓ := ℓ.compQuadraticMap (universalDividedSquare R M)
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- Definitional formula for `QuadraticMap.evalUniversalDividedSquare`. -/
theorem evalUniversalDividedSquare_def (ℓ : homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] N) :
    evalUniversalDividedSquare R M N S ℓ = ℓ.compQuadraticMap (universalDividedSquare R M) := (rfl)

/-- Evaluating `evalUniversalDividedSquare R M N S ℓ` on `x` yields `ℓ ⟨dp R 2 x, _⟩`. -/
@[simp, grind =] theorem evalUniversalDividedSquare_apply
    (ℓ : homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] N) (x : M) :
    evalUniversalDividedSquare R M N S ℓ x = ℓ ⟨dp R 2 x, dp_mem_homogeneousSubmodule 2 x⟩ := (rfl)

end CommSemiring

section CommRing

variable {R M N S : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Semiring S] [Module S N]
  [SMulCommClass S R N] [SMulCommClass R S N]

/-- Over a commutative ring, the polar form of `universalDividedSquare R M` on `(x, y)` equals
`dividedSquareCrossBilin R M x y`. -/
@[simp, grind =] theorem polar_universalDividedSquare (x y : M) :
    polar (universalDividedSquare R M) x y = dividedSquareCrossBilin R M x y :=
  Subtype.ext <| by
    simp only [polar, Submodule.coe_sub, coe_universalDividedSquare_apply,
      coe_dividedSquareCrossBilin_apply, dp_two_add]
    abel

/-- Over a commutative ring, the polar bilinear map of `universalDividedSquare R M` equals
`dividedSquareCrossBilin R M`. -/
@[simp, grind =] theorem polarBilin_universalDividedSquare :
    polarBilin (N := homogeneousSubmodule (R := R) (M := M) 2) (universalDividedSquare R M) =
      dividedSquareCrossBilin R M :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ polar_universalDividedSquare x y

/-- Polarization decomposition of `dividedSquareCrossBilin R M x y` in `Γ^2_R(M)`. -/
theorem dividedSquareCrossBilin_eq_sub (x y : M) :
    dividedSquareCrossBilin R M x y =
      universalDividedSquare R M (x + y) - universalDividedSquare R M x -
        universalDividedSquare R M y := (polar_universalDividedSquare x y).symm

/-- Every cross term `dividedSquareCrossBilin R M x y` lies in the `R`-span of pure divided
squares. -/
theorem dividedSquareCrossBilin_mem_span_range_universalDividedSquare (x y : M) :
    dividedSquareCrossBilin R M x y ∈
      Submodule.span R (Set.range (universalDividedSquare R M)) := by
  have heq : dividedSquareCrossBilin R M x y =
      universalDividedSquare R M (x + y) + (-1 : R) • universalDividedSquare R M x +
        (-1 : R) • universalDividedSquare R M y := by
    ext
    change dp R 1 x * dp R 1 y = dp R 2 (x + y) + (-1 : R) • dp R 2 x + (-1 : R) • dp R 2 y
    rw [dp_two_add, neg_one_smul, neg_one_smul]; abel
  rw [heq]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.subset_span ⟨x + y, rfl⟩)
      (Submodule.smul_mem _ (-1 : R) (Submodule.subset_span ⟨x, rfl⟩)))
    (Submodule.smul_mem _ (-1 : R) (Submodule.subset_span ⟨y, rfl⟩))

private theorem prod_dp_eq_one_of_sum_eq_zero :
    ∀ (l : List (ℕ × M)), (l.map Prod.fst).sum = 0 → (l.map fun nm ↦ dp R nm.1 nm.2).prod = 1
  | [], _ => rfl
  | (_, _) :: l, hl => by
      simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hl
      simp [hl.1, dp_zero, prod_dp_eq_one_of_sum_eq_zero l hl.2]

private theorem exists_prod_dp_eq_dp_one_of_sum_eq_one :
    ∀ (l : List (ℕ × M)), (l.map Prod.fst).sum = 1 →
      ∃ y : M, (l.map fun nm ↦ dp R nm.1 nm.2).prod = dp R 1 y
  | [], hl => by cases hl
  | (0, _) :: l, hl => by
      simp only [List.map_cons, List.sum_cons, zero_add] at hl
      obtain ⟨y, hy⟩ := exists_prod_dp_eq_dp_one_of_sum_eq_one l hl
      exact ⟨y, by simp [dp_zero, hy]⟩
  | (1, x) :: l, hl => by
      simp only [List.map_cons, List.sum_cons] at hl
      exact ⟨x, by simp [prod_dp_eq_one_of_sum_eq_zero l (by omega)]⟩
  | (_ + 2, _) :: l, hl => by simp only [List.map_cons, List.sum_cons] at hl; omega

private theorem prod_dp_mem_span_dp_two :
    ∀ (l : List (ℕ × M)), (l.map Prod.fst).sum = 2 →
      (l.map fun nm ↦ dp R nm.1 nm.2).prod ∈ Submodule.span R (Set.range fun x : M ↦ dp R 2 x)
  | [], hl => by cases hl
  | (0, _) :: l, hl => by
      simp only [List.map_cons, List.sum_cons, zero_add] at hl
      simpa [dp_zero] using prod_dp_mem_span_dp_two l hl
  | (1, x) :: l, hl => by
      simp only [List.map_cons, List.sum_cons] at hl
      obtain ⟨y, hy⟩ := exists_prod_dp_eq_dp_one_of_sum_eq_one (R := R) l (by omega)
      simp only [List.map_cons, List.prod_cons, hy, dp_one_mul_dp_one_eq_sub]
      exact Submodule.sub_mem _
        (Submodule.sub_mem _ (Submodule.subset_span ⟨x + y, rfl⟩) (Submodule.subset_span ⟨x, rfl⟩))
        (Submodule.subset_span ⟨y, rfl⟩)
  | (2, x) :: l, hl => by
      simp only [List.map_cons, List.sum_cons] at hl
      simp only [List.map_cons, List.prod_cons, prod_dp_eq_one_of_sum_eq_zero l (by omega), mul_one]
      exact Submodule.subset_span ⟨x, rfl⟩
  | (_ + 3, _) :: l, hl => by simp only [List.map_cons, List.sum_cons] at hl; omega

/-- Over a commutative ring `R`, `Γ^2_R(M)` is spanned as an `R`-submodule of
`DividedPowerAlgebra R M` by `{dp R 2 x : x ∈ M}`. -/
theorem _root_.DividedPowerAlgebra.homogeneousSubmodule_two_eq_span_dp :
    homogeneousSubmodule (R := R) (M := M) 2 =
      Submodule.span R (Set.range fun x : M ↦ dp R 2 x) :=
  le_antisymm (homogeneousSubmodule_le_iff.mpr prod_dp_mem_span_dp_two)
    (Submodule.span_le.mpr fun _ ⟨x, hx⟩ ↦ hx ▸ dp_mem_homogeneousSubmodule 2 x)

/-- Over a commutative ring `R`, `Set.range (universalDividedSquare R M)` spans `Γ^2_R(M)`. -/
theorem span_range_universalDividedSquare_eq_top :
    Submodule.span R (Set.range (universalDividedSquare R M)) = ⊤ := by
  apply Submodule.map_injective_of_injective
    (homogeneousSubmodule (R := R) (M := M) 2).injective_subtype
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
  exact homogeneousSubmodule_two_eq_span_dp.symm

/-- Two `R`-linear maps `ℓ₁, ℓ₂ : Γ^2_R(M) →ₗ[R] N` are equal if they agree on all pure divided
squares `universalDividedSquare R M x`. -/
theorem _root_.DividedPowerAlgebra.homogeneousSubmodule_two_ext
    {ℓ₁ ℓ₂ : homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] N}
    (h : ∀ x : M, ℓ₁ (universalDividedSquare R M x) = ℓ₂ (universalDividedSquare R M x)) :
    ℓ₁ = ℓ₂ := by
  ext z
  have hz : z ∈ Submodule.span R (Set.range (universalDividedSquare R M)) := by
    rw [span_range_universalDividedSquare_eq_top]; trivial
  induction hz using Submodule.span_induction with
  | mem _ hw => obtain ⟨x, rfl⟩ := hw; exact h x
  | zero => simp
  | add _ _ _ _ hu hv => simp [hu, hv]
  | smul _ _ _ hu => simp [hu]

/-- Two `R`-linear maps `ℓ₁, ℓ₂ : Γ^2_R(M) →ₗ[R] N` are equal if and only if they agree on all
`universalDividedSquare R M x`. -/
theorem _root_.DividedPowerAlgebra.homogeneousSubmodule_two_ext_iff
    {ℓ₁ ℓ₂ : homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] N} :
    ℓ₁ = ℓ₂ ↔
      ∀ x : M, ℓ₁ (universalDividedSquare R M x) = ℓ₂ (universalDividedSquare R M x) :=
  ⟨fun h x ↦ by rw [h], homogeneousSubmodule_two_ext⟩

/-- `evalUniversalDividedSquare R M N S` is injective over any commutative ring `R`. -/
theorem evalUniversalDividedSquare_injective :
    Function.Injective (evalUniversalDividedSquare R M N S) :=
  fun _ _ h ↦ homogeneousSubmodule_two_ext (QuadraticMap.congr_fun h)

end CommRing

section QuadAlg

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The square-zero commutative `R`-algebra `R × (M × N)` attached to `Q : QuadraticMap R M N`. -/
private structure QuadAlg (Q : QuadraticMap R M N) where
  val : R × (M × N)

namespace QuadAlg

variable {Q : QuadraticMap R M N}

@[ext] private theorem ext {x y : QuadAlg Q} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance instZeroQuadAlg : Zero (QuadAlg Q) := ⟨⟨0⟩⟩

private instance instOneQuadAlg : One (QuadAlg Q) := ⟨⟨(1, 0, 0)⟩⟩

private instance instAddQuadAlg : Add (QuadAlg Q) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private instance instNegQuadAlg : Neg (QuadAlg Q) := ⟨fun x ↦ ⟨-x.val⟩⟩

private instance instSubQuadAlg : Sub (QuadAlg Q) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private instance instSMulQuadAlg {A : Type*} [SMul A R] [SMul A M] [SMul A N] :
    SMul A (QuadAlg Q) :=
  ⟨fun a x ↦ ⟨a • x.val⟩⟩

private instance instMulQuadAlg : Mul (QuadAlg Q) :=
  ⟨fun x y ↦ ⟨(x.val.1 * y.val.1, x.val.1 • y.val.2.1 + y.val.1 • x.val.2.1,
    x.val.1 • y.val.2.2 + y.val.1 • x.val.2.2 + polar Q x.val.2.1 y.val.2.1)⟩⟩

private instance instNatCastQuadAlg : NatCast (QuadAlg Q) := ⟨fun n ↦ ⟨((n : R), (0 : M), (0 : N))⟩⟩

private instance instIntCastQuadAlg : IntCast (QuadAlg Q) := ⟨fun n ↦ ⟨((n : R), (0 : M), (0 : N))⟩⟩

@[simp] private theorem val_zero : (0 : QuadAlg Q).val = 0 := rfl

@[simp] private theorem val_one : (1 : QuadAlg Q).val = (1, 0, 0) := rfl

@[simp] private theorem val_add (x y : QuadAlg Q) : (x + y).val = x.val + y.val := rfl

@[simp] private theorem val_neg (x : QuadAlg Q) : (-x).val = -x.val := rfl

@[simp] private theorem val_smul {A : Type*} [SMul A R] [SMul A M] [SMul A N]
    (a : A) (x : QuadAlg Q) : (a • x).val = a • x.val := rfl

@[simp] private theorem val_mul (x y : QuadAlg Q) :
    (x * y).val = (x.val.1 * y.val.1, x.val.1 • y.val.2.1 + y.val.1 • x.val.2.1,
      x.val.1 • y.val.2.2 + y.val.1 • x.val.2.2 + polar Q x.val.2.1 y.val.2.1) := rfl

@[simp] private theorem val_natCast (n : ℕ) :
    (n : QuadAlg Q).val = ((n : R), (0 : M), (0 : N)) := rfl

@[simp] private theorem val_intCast (n : ℤ) :
    (n : QuadAlg Q).val = ((n : R), (0 : M), (0 : N)) := rfl

private theorem val_injective : Function.Injective (QuadAlg.val (Q := Q)) := fun _ _ ↦ ext

private instance instAddCommGroupQuadAlg : AddCommGroup (QuadAlg Q) :=
  val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance instModuleQuadAlg : Module R (QuadAlg Q) :=
  Function.Injective.module R ⟨⟨QuadAlg.val, rfl⟩, fun _ _ ↦ rfl⟩ val_injective fun _ _ ↦ rfl

private instance instCommRingQuadAlg : CommRing (QuadAlg Q) where
  __ := (inferInstance : AddCommGroup (QuadAlg Q))
  left_distrib x y z := ext <| Prod.ext (mul_add x.val.1 y.val.1 z.val.1) <| Prod.ext
    (by simp [smul_add, add_smul]; abel) (by simp [smul_add, add_smul, polar_add_right]; abel)
  right_distrib x y z := ext <| Prod.ext (add_mul x.val.1 y.val.1 z.val.1) <| Prod.ext
    (by simp [smul_add, add_smul]; abel) (by simp [smul_add, add_smul, polar_add_left]; abel)
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc x y z := ext <| Prod.ext (mul_assoc x.val.1 y.val.1 z.val.1) <| Prod.ext
    (by simp [smul_add, smul_smul, mul_comm z.val.1]; abel)
    (by simp [smul_add, smul_smul, polar_add_left, polar_add_right,
      polar_smul_left, polar_smul_right, mul_comm z.val.1]; abel)
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm x y := ext <| Prod.ext (mul_comm x.val.1 y.val.1) <| Prod.ext (by simp [add_comm])
    (by simp [polar_comm Q x.val.2.1 y.val.2.1]; abel)
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp [Int.negSucc_eq]

private instance instAlgebraQuadAlg : Algebra R (QuadAlg Q) :=
  Algebra.ofModule
    (fun r x y ↦ ext <| Prod.ext (mul_assoc r x.val.1 y.val.1) <| Prod.ext
      (by simp [smul_add, smul_smul, mul_comm]; abel)
      (by simp [smul_add, smul_smul, polar_comm Q y.val.2.1 x.val.2.1, mul_comm]; abel))
    (fun r x y ↦ ext <| Prod.ext (mul_left_comm x.val.1 r y.val.1) <| Prod.ext
      (by simp [smul_add, smul_smul, mul_comm]) (by simp [smul_add, smul_smul, mul_comm]))

variable (Q)

private def psiFun : ℕ × M → QuadAlg Q
  | (0, _) => ⟨(1, 0, 0)⟩
  | (1, m) => ⟨(0, m, 0)⟩
  | (2, m) => ⟨(0, 0, Q m)⟩
  | (_ + 3, _) => ⟨(0, 0, 0)⟩

private theorem psiFun_zero (m : M) : psiFun Q (0, m) = 1 := rfl

private theorem psiFun_smul (n : ℕ) (r : R) (m : M) :
    psiFun Q (n, r • m) = r ^ n • psiFun Q (n, m) := by
  rcases n with _ | _ | _ | n <;> ext <;> simp [psiFun, _root_.sq, QuadraticMap.map_smul]

private theorem psiFun_mul (m p : ℕ) (x : M) :
    psiFun Q (m, x) * psiFun Q (p, x) = (m + p).choose m • psiFun Q (m + p, x) := by
  rcases m with _ | _ | _ | m <;> rcases p with _ | _ | _ | p
  · ext <;> simp [psiFun]
  · ext <;> simp [psiFun]
  · ext <;> simp [psiFun]
  · ext <;> simp [psiFun]
  · ext <;> simp [psiFun]
  · refine ext <| Prod.ext (by simp [psiFun]) <| Prod.ext (by simp [psiFun]) ?_
    rw [show Nat.choose (1 + 1) 1 = 2 by decide]
    change (0 : R) • (0 : N) + (0 : R) • (0 : N) + polar Q x x = (2 : ℕ) • Q x
    rw [zero_smul, add_zero, zero_add, polar_self]
  all_goals ext <;> simp [psiFun, Nat.choose_self]

private theorem psiFun_add (n : ℕ) (u v : M) :
    psiFun Q (n, u + v) =
      ∑ kl ∈ Finset.antidiagonal n, psiFun Q (kl.1, u) * psiFun Q (kl.2, v) := by
  rcases n with _ | _ | _ | n
  · rw [show Finset.antidiagonal 0 = {(0, 0)} from rfl, Finset.sum_singleton]; ext <;> simp [psiFun]
  · rw [show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ext <;> simp [psiFun, add_comm]
  · rw [show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    refine ext <| Prod.ext (by simp [psiFun]) <| Prod.ext (by simp [psiFun]) ?_
    simp only [psiFun, val_add, val_mul, Prod.snd_add, one_smul, zero_smul, add_zero, zero_add,
      polar_zero_right, QuadraticMap.map_add Q u v]; abel
  · rw [show psiFun Q (n + 3, u + v) = 0 from rfl]
    symm; refine Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
    have hij' : i + j = n + 3 := Finset.mem_antidiagonal.mp hij
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j
    all_goals first | omega | (ext <;> simp [psiFun])

private def liftAlgHom : DividedPowerAlgebra R M →ₐ[R] QuadAlg Q :=
  DividedPowerAlgebra.lift' (psiFun_zero Q) (psiFun_smul Q) (psiFun_mul Q) (psiFun_add Q)

private def trdLinearMap : QuadAlg Q →ₗ[R] N where
  toFun x := x.val.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end QuadAlg

end QuadAlg

section UniversalRepresentability

variable {R M N P S : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  [Semiring S] [Module S N] [SMulCommClass S R N] [SMulCommClass R S N]

/-- For any `R`-quadratic map `Q : QuadraticMap R M N` over a commutative ring `R`,
`Q.liftDividedSquare : Γ^2_R(M) →ₗ[R] N` is the unique `R`-linear map satisfying
`Q.liftDividedSquare (universalDividedSquare R M x) = Q x` for all `x ∈ M`. -/
def liftDividedSquare (Q : QuadraticMap R M N) :
    homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] N :=
  (QuadAlg.trdLinearMap Q).comp
    ((QuadAlg.liftAlgHom Q).toLinearMap.comp (homogeneousSubmodule (R := R) (M := M) 2).subtype)

/-- Evaluating `Q.liftDividedSquare` on `universalDividedSquare R M x` recovers `Q x`. -/
@[grind =] theorem liftDividedSquare_universalDividedSquare (Q : QuadraticMap R M N) (x : M) :
    Q.liftDividedSquare (universalDividedSquare R M x) = Q x := by
  simp [liftDividedSquare, QuadAlg.trdLinearMap, QuadAlg.liftAlgHom, QuadAlg.psiFun]

/-- Evaluating `Q.liftDividedSquare` on `⟨dp R 2 x, _⟩` recovers `Q x`. -/
@[simp, grind =] theorem liftDividedSquare_dp (Q : QuadraticMap R M N) (x : M) :
    Q.liftDividedSquare ⟨dp R 2 x, dp_mem_homogeneousSubmodule 2 x⟩ = Q x :=
  liftDividedSquare_universalDividedSquare Q x

/-- Evaluating `Q.liftDividedSquare` on `dividedSquareCrossBilin R M x y` recovers
`polar Q x y`. -/
@[grind =] theorem liftDividedSquare_dividedSquareCrossBilin (Q : QuadraticMap R M N) (x y : M) :
    Q.liftDividedSquare (dividedSquareCrossBilin R M x y) = polar Q x y := by
  have h1 := Q.liftDividedSquare.map_sub
    (universalDividedSquare R M (x + y) - universalDividedSquare R M x)
    (universalDividedSquare R M y)
  have h2 := Q.liftDividedSquare.map_sub
    (universalDividedSquare R M (x + y)) (universalDividedSquare R M x)
  rw [dividedSquareCrossBilin_eq_sub, h1, h2,
    liftDividedSquare_universalDividedSquare, liftDividedSquare_universalDividedSquare,
    liftDividedSquare_universalDividedSquare, polar]

/-- Evaluating `Q.liftDividedSquare` on `⟨dp R 1 x * dp R 1 y, _⟩` yields `polar Q x y`. -/
@[simp, grind =] theorem liftDividedSquare_dp_one_mul_dp_one (Q : QuadraticMap R M N) (x y : M) :
    Q.liftDividedSquare ⟨dp R 1 x * dp R 1 y, dp_one_mul_dp_one_mem_homogeneousSubmodule x y⟩ =
      polar Q x y := liftDividedSquare_dividedSquareCrossBilin Q x y

/-- Composing `Q.liftDividedSquare` with `universalDividedSquare R M` recovers `Q`. -/
@[simp, grind =] theorem compQuadraticMap_liftDividedSquare (Q : QuadraticMap R M N) :
    Q.liftDividedSquare.compQuadraticMap (universalDividedSquare R M) = Q :=
  ext (liftDividedSquare_universalDividedSquare Q)

/-- Evaluating `evalUniversalDividedSquare R M N S` on `Q.liftDividedSquare` recovers `Q`. -/
@[simp, grind =] theorem evalUniversalDividedSquare_liftDividedSquare (Q : QuadraticMap R M N) :
    evalUniversalDividedSquare R M N S Q.liftDividedSquare = Q :=
  compQuadraticMap_liftDividedSquare Q

/-- Lifting `ℓ.compQuadraticMap (universalDividedSquare R M)` along `liftDividedSquare` recovers
`ℓ`. -/
@[simp, grind =] theorem liftDividedSquare_compQuadraticMap_universalDividedSquare
    (ℓ : homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] N) :
    (ℓ.compQuadraticMap (universalDividedSquare R M)).liftDividedSquare = ℓ :=
  homogeneousSubmodule_two_ext (liftDividedSquare_universalDividedSquare _)

/-- Lifting `evalUniversalDividedSquare R M N S ℓ` along `liftDividedSquare` recovers `ℓ`. -/
@[simp, grind =] theorem liftDividedSquare_evalUniversalDividedSquare
    (ℓ : homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] N) :
    (evalUniversalDividedSquare R M N S ℓ).liftDividedSquare = ℓ :=
  liftDividedSquare_compQuadraticMap_universalDividedSquare ℓ

/-- Uniqueness characterization of `Q.liftDividedSquare`. -/
theorem eq_liftDividedSquare_iff
    {ℓ : homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] N} {Q : QuadraticMap R M N} :
    ℓ = Q.liftDividedSquare ↔ ∀ x : M, ℓ (universalDividedSquare R M x) = Q x := by
  rw [homogeneousSubmodule_two_ext_iff]; simp

/-- Existence and uniqueness of the divided-square lift `Γ^2_R(M) →ₗ[R] N` of `Q`. -/
theorem existsUnique_liftDividedSquare (Q : QuadraticMap R M N) :
    ∃! ℓ : homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] N,
      ∀ x : M, ℓ (universalDividedSquare R M x) = Q x :=
  ⟨Q.liftDividedSquare, liftDividedSquare_universalDividedSquare Q,
    fun _ h ↦ eq_liftDividedSquare_iff.mpr h⟩

/-- The divided-square lift of `universalDividedSquare R M` itself is the identity map on
`Γ^2_R(M)`. -/
@[simp, grind =] theorem liftDividedSquare_universalDividedSquare_self :
    liftDividedSquare (N := homogeneousSubmodule (R := R) (M := M) 2)
        (universalDividedSquare R M) = LinearMap.id :=
  homogeneousSubmodule_two_ext (N := homogeneousSubmodule (R := R) (M := M) 2)
    (liftDividedSquare_universalDividedSquare _)

/-- The divided-square lift of the zero quadratic map is the zero linear map. -/
@[simp, grind =] theorem liftDividedSquare_zero : (0 : QuadraticMap R M N).liftDividedSquare = 0 :=
  homogeneousSubmodule_two_ext fun _ ↦ by simp

/-- `QuadraticMap.liftDividedSquare` preserves addition of quadratic maps. -/
@[simp, grind =] theorem liftDividedSquare_add (Q₁ Q₂ : QuadraticMap R M N) :
    (Q₁ + Q₂).liftDividedSquare = Q₁.liftDividedSquare + Q₂.liftDividedSquare :=
  homogeneousSubmodule_two_ext fun _ ↦ by simp

/-- `QuadraticMap.liftDividedSquare` commutes with negation of quadratic maps. -/
@[simp, grind =] theorem liftDividedSquare_neg (Q : QuadraticMap R M N) :
    (-Q).liftDividedSquare = -Q.liftDividedSquare :=
  homogeneousSubmodule_two_ext fun _ ↦ by simp

/-- `QuadraticMap.liftDividedSquare` commutes with subtraction of quadratic maps. -/
@[simp, grind =] theorem liftDividedSquare_sub (Q₁ Q₂ : QuadraticMap R M N) :
    (Q₁ - Q₂).liftDividedSquare = Q₁.liftDividedSquare - Q₂.liftDividedSquare :=
  homogeneousSubmodule_two_ext fun _ ↦ by simp

/-- `QuadraticMap.liftDividedSquare` commutes with scalar multiplication by `S`. -/
@[simp, grind =] theorem liftDividedSquare_smul (s : S) (Q : QuadraticMap R M N) :
    (s • Q).liftDividedSquare = s • Q.liftDividedSquare :=
  homogeneousSubmodule_two_ext fun _ ↦ by simp

/-- Naturality of `liftDividedSquare` in the source module `M`. -/
@[simp, grind =] theorem liftDividedSquare_comp (Q : QuadraticMap R N P) (f : M →ₗ[R] N) :
    (Q.comp f).liftDividedSquare = Q.liftDividedSquare.comp (mapHomogeneousSubmodule f 2) :=
  homogeneousSubmodule_two_ext fun _ ↦ by simp

/-- Naturality of `liftDividedSquare` in the target module `N`. -/
@[simp, grind =]
theorem liftDividedSquare_compQuadraticMap (g : N →ₗ[R] P) (Q : QuadraticMap R M N) :
    (g.compQuadraticMap Q).liftDividedSquare = g.comp Q.liftDividedSquare :=
  homogeneousSubmodule_two_ext fun _ ↦ by simp

variable (R M N S) in
/-- **Universal property of `Γ^2_R(M)`**: precomposition with `universalDividedSquare R M` is an
`S`-linear isomorphism `(Γ^2_R(M) →ₗ[R] N) ≃ₗ[S] QuadraticMap R M N` with inverse
`QuadraticMap.liftDividedSquare`. -/
def universalDividedSquareEquiv :
    (homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] N) ≃ₗ[S] QuadraticMap R M N where
  toLinearMap := evalUniversalDividedSquare R M N S
  invFun := liftDividedSquare
  left_inv := liftDividedSquare_evalUniversalDividedSquare
  right_inv := evalUniversalDividedSquare_liftDividedSquare

/-- Definitional formula for `QuadraticMap.universalDividedSquareEquiv`. -/
theorem universalDividedSquareEquiv_def (ℓ : homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] N) :
    universalDividedSquareEquiv R M N S ℓ = ℓ.compQuadraticMap (universalDividedSquare R M) := (rfl)

/-- Evaluating `universalDividedSquareEquiv R M N S ℓ` on `x` yields `ℓ ⟨dp R 2 x, _⟩`. -/
@[simp, grind =] theorem universalDividedSquareEquiv_apply
    (ℓ : homogeneousSubmodule (R := R) (M := M) 2 →ₗ[R] N) (x : M) :
    universalDividedSquareEquiv R M N S ℓ x =
      ℓ ⟨dp R 2 x, dp_mem_homogeneousSubmodule 2 x⟩ := (rfl)

/-- The inverse of `universalDividedSquareEquiv R M N S` sends `Q` to `Q.liftDividedSquare`. -/
@[simp, grind =] theorem universalDividedSquareEquiv_symm_apply (Q : QuadraticMap R M N) :
    (universalDividedSquareEquiv R M N S).symm Q = Q.liftDividedSquare := (rfl)

end UniversalRepresentability

section PolynomialLaws

universe u

variable {R : Type u} [CommRing R]
variable {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Every `R`-quadratic map `Q : QuadraticMap R M N` canonically determines a degree-`2`
homogeneous polynomial law `Q.toHomogeneousPolynomialLaw`, obtained by composing
`Q.liftDividedSquare` with `DividedPowerAlgebra.gamma R M 2`. -/
def toHomogeneousPolynomialLaw (Q : QuadraticMap R M N) :
    PolynomialLaw.homogeneousSubmodule R M N 2 :=
  DividedPowerAlgebra.homogeneousLawEquiv R M N 2 Q.liftDividedSquare

/-- Definitional formula for `QuadraticMap.toHomogeneousPolynomialLaw`. -/
theorem toHomogeneousPolynomialLaw_def (Q : QuadraticMap R M N) :
    Q.toHomogeneousPolynomialLaw =
      DividedPowerAlgebra.homogeneousLawEquiv R M N 2 Q.liftDividedSquare := (rfl)

/-- The polynomial law `M →ₚₗ[R] N` attached to `Q : QuadraticMap R M N`. -/
def toPolynomialLaw (Q : QuadraticMap R M N) : M →ₚₗ[R] N := Q.toHomogeneousPolynomialLaw.val

/-- Explicit formula for `QuadraticMap.toPolynomialLaw`. -/
theorem toPolynomialLaw_def (Q : QuadraticMap R M N) :
    Q.toPolynomialLaw =
      Q.liftDividedSquare.toPolynomialLaw.comp (DividedPowerAlgebra.gamma R M 2) := by
  rw [toPolynomialLaw, toHomogeneousPolynomialLaw_def,
    DividedPowerAlgebra.homogeneousLawEquiv_apply, DividedPowerAlgebra.coe_homogeneousLawMap_apply]

/-- Coercing `Q.toHomogeneousPolynomialLaw` to a polynomial law yields `Q.toPolynomialLaw`. -/
@[simp, grind =] theorem coe_toHomogeneousPolynomialLaw (Q : QuadraticMap R M N) :
    (Q.toHomogeneousPolynomialLaw : M →ₚₗ[R] N) = Q.toPolynomialLaw := (rfl)

/-- `Q.toPolynomialLaw` is homogeneous of degree `2`. -/
theorem isHomogeneousOfDegree_toPolynomialLaw (Q : QuadraticMap R M N) :
    Q.toPolynomialLaw.IsHomogeneousOfDegree 2 :=
  PolynomialLaw.mem_homogeneousSubmodule.mp Q.toHomogeneousPolynomialLaw.property

/-- Component formula for `Q.toPolynomialLaw` over any commutative `R`-algebra `A`. -/
theorem toPolynomialLaw_toFun (Q : QuadraticMap R M N) (A : Type*) [CommSemiring A] [Algebra R A]
    (z : A ⊗[R] M) :
    Q.toPolynomialLaw.toFun A z =
      Q.liftDividedSquare.baseChange A ((DividedPowerAlgebra.gamma R M 2).toFun A z) := by
  rw [← coe_toHomogeneousPolynomialLaw, toHomogeneousPolynomialLaw_def,
    DividedPowerAlgebra.homogeneousLawEquiv_apply, DividedPowerAlgebra.homogeneousLawMap_toFun]

/-- On pure tensors `a ⊗ₜ x` over any commutative `R`-algebra `A`, `Q.toPolynomialLaw` evaluates to
`(a ^ 2) ⊗ₜ Q x`. -/
@[simp, grind =]
theorem toPolynomialLaw_toFun_tmul (Q : QuadraticMap R M N) {A : Type*} [CommSemiring A]
    [Algebra R A] (a : A) (x : M) :
    Q.toPolynomialLaw.toFun A (a ⊗ₜ[R] x) = (a ^ 2) ⊗ₜ[R] Q x := by
  rw [toPolynomialLaw_toFun, DividedPowerAlgebra.gamma_toFun_tmul, LinearMap.baseChange_tmul,
    liftDividedSquare_dp]

/-- On pure tensors in the same universe `A : Type u`, `(Q.toPolynomialLaw).toFun' A (a ⊗ₜ x)`
evaluates to `(a ^ 2) ⊗ₜ Q x`. -/
theorem toPolynomialLaw_toFun'_tmul (Q : QuadraticMap R M N) {A : Type u} [CommSemiring A]
    [Algebra R A] (a : A) (x : M) :
    Q.toPolynomialLaw.toFun' A (a ⊗ₜ[R] x) = (a ^ 2) ⊗ₜ[R] Q x := by
  rw [PolynomialLaw.toFun'_eq_toFun, toPolynomialLaw_toFun_tmul]

/-- The ground evaluation map of `Q.toPolynomialLaw` coincides with `Q`. -/
@[simp, grind =]
theorem ground_toPolynomialLaw (Q : QuadraticMap R M N) : Q.toPolynomialLaw.ground = ⇑Q := by
  funext x; simp [toPolynomialLaw_def]

variable (R M N) in
/-- **Equivalence with degree-`2` homogeneous polynomial laws**: ground evaluation `F ↦ F_R`
defines an `R`-linear isomorphism
`PolynomialLaw.homogeneousSubmodule R M N 2 ≃ₗ[R] QuadraticMap R M N`, with inverse
`QuadraticMap.toHomogeneousPolynomialLaw`. -/
def homogeneousPolynomialLawTwoEquiv :
    PolynomialLaw.homogeneousSubmodule R M N 2 ≃ₗ[R] QuadraticMap R M N :=
  (DividedPowerAlgebra.homogeneousLawEquiv R M N 2).symm.trans
    (universalDividedSquareEquiv R M N R)

/-- Definitional formula for `QuadraticMap.homogeneousPolynomialLawTwoEquiv`. -/
theorem homogeneousPolynomialLawTwoEquiv_def :
    homogeneousPolynomialLawTwoEquiv R M N =
      (DividedPowerAlgebra.homogeneousLawEquiv R M N 2).symm.trans
        (universalDividedSquareEquiv R M N R) := (rfl)

/-- Applying `homogeneousPolynomialLawTwoEquiv R M N` to `F` evaluates its ground map `F_R`. -/
@[grind =] theorem homogeneousPolynomialLawTwoEquiv_apply
    (F : PolynomialLaw.homogeneousSubmodule R M N 2) (x : M) :
    homogeneousPolynomialLawTwoEquiv R M N F x = (F : M →ₚₗ[R] N).ground x := by
  rw [homogeneousPolynomialLawTwoEquiv_def, LinearEquiv.trans_apply,
    universalDividedSquareEquiv_apply, DividedPowerAlgebra.homogeneousLawEquiv_symm_apply_dp]

/-- As a function `M → N`, `homogeneousPolynomialLawTwoEquiv R M N F` equals the ground map of
`F`. -/
@[simp, grind =] theorem coe_homogeneousPolynomialLawTwoEquiv_apply
    (F : PolynomialLaw.homogeneousSubmodule R M N 2) :
    ⇑(homogeneousPolynomialLawTwoEquiv R M N F) = (F : M →ₚₗ[R] N).ground :=
  funext (homogeneousPolynomialLawTwoEquiv_apply F)

/-- The inverse of `homogeneousPolynomialLawTwoEquiv R M N` sends `Q` to
`Q.toHomogeneousPolynomialLaw`. -/
@[simp, grind =] theorem homogeneousPolynomialLawTwoEquiv_symm_apply (Q : QuadraticMap R M N) :
    (homogeneousPolynomialLawTwoEquiv R M N).symm Q = Q.toHomogeneousPolynomialLaw := (rfl)

/-- Two degree-`2` homogeneous polynomial laws over a commutative ring `R` are equal if their
ground maps agree. -/
theorem _root_.PolynomialLaw.homogeneousSubmodule_two_ext_ground
    {F₁ F₂ : PolynomialLaw.homogeneousSubmodule R M N 2}
    (h : ∀ x : M, (F₁ : M →ₚₗ[R] N).ground x = (F₂ : M →ₚₗ[R] N).ground x) : F₁ = F₂ :=
  (homogeneousPolynomialLawTwoEquiv R M N).injective <| ext fun x ↦ by simpa using h x

/-- The polynomial law attached to the zero quadratic map is zero. -/
@[simp, grind =] theorem toPolynomialLaw_zero : (0 : QuadraticMap R M N).toPolynomialLaw = 0 :=
  congrArg Subtype.val (homogeneousPolynomialLawTwoEquiv R M N).symm.map_zero

/-- `QuadraticMap.toPolynomialLaw` preserves addition of quadratic maps. -/
@[simp, grind =] theorem toPolynomialLaw_add (Q₁ Q₂ : QuadraticMap R M N) :
    (Q₁ + Q₂).toPolynomialLaw = Q₁.toPolynomialLaw + Q₂.toPolynomialLaw :=
  congrArg Subtype.val ((homogeneousPolynomialLawTwoEquiv R M N).symm.map_add Q₁ Q₂)

/-- `QuadraticMap.toPolynomialLaw` commutes with scalar multiplication by `R`. -/
@[simp, grind =] theorem toPolynomialLaw_smul (r : R) (Q : QuadraticMap R M N) :
    (r • Q).toPolynomialLaw = r • Q.toPolynomialLaw :=
  congrArg Subtype.val ((homogeneousPolynomialLawTwoEquiv R M N).symm.map_smul r Q)

/-- Naturality of `QuadraticMap.toPolynomialLaw` under precomposition with an `R`-linear map. -/
@[simp, grind =] theorem toPolynomialLaw_comp (Q : QuadraticMap R N P) (f : M →ₗ[R] N) :
    (Q.comp f).toPolynomialLaw = Q.toPolynomialLaw.comp f.toPolynomialLaw := by
  simpa only [DividedPowerAlgebra.coe_homogeneousLawMap_apply, ← toPolynomialLaw_def,
    ← liftDividedSquare_comp] using
    DividedPowerAlgebra.homogeneousLawMap_comp_mapHomogeneousSubmodule 2 f Q.liftDividedSquare

/-- Naturality of `QuadraticMap.toPolynomialLaw` under postcomposition with an `R`-linear map. -/
@[simp, grind =] theorem toPolynomialLaw_compQuadraticMap (g : N →ₗ[R] P) (Q : QuadraticMap R M N) :
    (g.compQuadraticMap Q).toPolynomialLaw = g.toPolynomialLaw.comp Q.toPolynomialLaw := by
  simpa only [DividedPowerAlgebra.coe_homogeneousLawMap_apply, ← toPolynomialLaw_def,
    ← liftDividedSquare_compQuadraticMap] using
    DividedPowerAlgebra.homogeneousLawMap_comp 2 Q.liftDividedSquare g

end PolynomialLaws

section CharTwoSeparationWitness

/-- The characteristic-`2` hyperbolic plane quadratic form `Q(x) = x 0 * x 1` on
`Fin 2 → ZMod 2`. -/
def charTwoHyperbolicForm : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) :=
  QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) (1 : Fin 2)

/-- Definitional formula for `QuadraticMap.charTwoHyperbolicForm`. -/
theorem charTwoHyperbolicForm_def :
    charTwoHyperbolicForm =
      QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) (1 : Fin 2) := (rfl)

/-- Evaluating `charTwoHyperbolicForm` on `x : Fin 2 → ZMod 2` yields `x 0 * x 1`. -/
@[simp, grind =]
theorem charTwoHyperbolicForm_apply (x : Fin 2 → ZMod 2) : charTwoHyperbolicForm x = x 0 * x 1 :=
  (rfl)

/-- `charTwoHyperbolicForm` vanishes on `![1, 0]`. -/
@[grind =] theorem charTwoHyperbolicForm_apply_e0 : charTwoHyperbolicForm ![1, 0] = 0 := by simp

/-- `charTwoHyperbolicForm` vanishes on `![0, 1]`. -/
@[grind =] theorem charTwoHyperbolicForm_apply_e1 : charTwoHyperbolicForm ![0, 1] = 0 := by simp

/-- `charTwoHyperbolicForm` evaluates to `1` on `![1, 1]`. -/
@[grind =] theorem charTwoHyperbolicForm_apply_ones : charTwoHyperbolicForm ![1, 1] = 1 := by simp

/-- `charTwoHyperbolicForm` is nonzero. -/
theorem charTwoHyperbolicForm_ne_zero : charTwoHyperbolicForm ≠ 0 := fun h ↦ by
  have h1 := QuadraticMap.congr_fun h ![1, 1]; simp at h1

/-- The polar form of `charTwoHyperbolicForm` evaluates to `1` on `(![1, 0], ![0, 1])`. -/
@[simp, grind =]
theorem polar_charTwoHyperbolicForm_e0_e1 : polar charTwoHyperbolicForm ![1, 0] ![0, 1] = 1 := by
  have hsum : (![1, 0] + ![0, 1] : Fin 2 → ZMod 2) = ![1, 1] := by ext i; fin_cases i <;> decide
  simp [polar, hsum]

/-- `charTwoHyperbolicForm.liftDividedSquare` vanishes on `γ_2(![1, 0])`. -/
@[grind =] theorem liftDividedSquare_charTwoHyperbolicForm_e0 :
    charTwoHyperbolicForm.liftDividedSquare
      (universalDividedSquare (ZMod 2) (Fin 2 → ZMod 2) ![1, 0]) = 0 := by simp

/-- `charTwoHyperbolicForm.liftDividedSquare` vanishes on `γ_2(![0, 1])`. -/
@[grind =] theorem liftDividedSquare_charTwoHyperbolicForm_e1 :
    charTwoHyperbolicForm.liftDividedSquare
      (universalDividedSquare (ZMod 2) (Fin 2 → ZMod 2) ![0, 1]) = 0 := by simp

/-- `charTwoHyperbolicForm.liftDividedSquare` maps `γ_1(![1, 0]) γ_1(![0, 1])` to `1`. -/
theorem liftDividedSquare_charTwoHyperbolicForm_cross_e0_e1 :
    charTwoHyperbolicForm.liftDividedSquare
      (dividedSquareCrossBilin (ZMod 2) (Fin 2 → ZMod 2) ![1, 0] ![0, 1]) = 1 := by simp

/-- Characteristic-`2` separation witness: on `M = Fin 2 → ZMod 2`, `Q(x) = x 0 * x 1` is nonzero,
vanishes on `![1, 0]` and `![0, 1]`, has polar `1` on `(![1, 0], ![0, 1])`, and induces a linear
functional `Q.liftDividedSquare` vanishing on `γ_2(![1, 0])` and `γ_2(![0, 1])` while sending
`γ_1(![1, 0]) γ_1(![0, 1])` to `1 ≠ 0`. -/
theorem exists_liftDividedSquare_charTwo_separation :
    ∃ Q : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2),
      Q ≠ 0 ∧ Q ![1, 0] = 0 ∧ Q ![0, 1] = 0 ∧ polar Q ![1, 0] ![0, 1] = 1 ∧
      Q.liftDividedSquare (universalDividedSquare (ZMod 2) (Fin 2 → ZMod 2) ![1, 0]) = 0 ∧
      Q.liftDividedSquare (universalDividedSquare (ZMod 2) (Fin 2 → ZMod 2) ![0, 1]) = 0 ∧
      Q.liftDividedSquare (dividedSquareCrossBilin (ZMod 2) (Fin 2 → ZMod 2) ![1, 0] ![0, 1]) =
        1 ∧
      Q.liftDividedSquare (dividedSquareCrossBilin (ZMod 2) (Fin 2 → ZMod 2) ![1, 0] ![0, 1]) ≠
        0 :=
  ⟨charTwoHyperbolicForm, charTwoHyperbolicForm_ne_zero, charTwoHyperbolicForm_apply_e0,
    charTwoHyperbolicForm_apply_e1, polar_charTwoHyperbolicForm_e0_e1,
    liftDividedSquare_charTwoHyperbolicForm_e0, liftDividedSquare_charTwoHyperbolicForm_e1,
    liftDividedSquare_charTwoHyperbolicForm_cross_e0_e1, by simp⟩

end CharTwoSeparationWitness

section CharFreeBaseChange

variable {R A M N N' P : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
  [AddCommGroup P] [Module A P] [Module R P] [IsScalarTower R A P]

variable (R A M P) in
/-- Restriction of `Q' : QuadraticMap A (A ⊗[R] M) P` along `x ↦ 1 ⊗ₜ x`, bundled as an `A`-linear
map `QuadraticMap A (A ⊗[R] M) P →ₗ[A] QuadraticMap R M P`. -/
def restrictPureTensorLinearMap : QuadraticMap A (A ⊗[R] M) P →ₗ[A] QuadraticMap R M P where
  toFun Q' := (Q'.restrictScalars (S := R)).comp (TensorProduct.mk R A M 1)
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- Definitional formula for `QuadraticMap.restrictPureTensorLinearMap`. -/
theorem restrictPureTensorLinearMap_def (Q' : QuadraticMap A (A ⊗[R] M) P) :
    restrictPureTensorLinearMap R A M P Q' =
      (Q'.restrictScalars (S := R)).comp (TensorProduct.mk R A M 1) := (rfl)

/-- Evaluating `restrictPureTensorLinearMap R A M P Q'` on `x` yields `Q' (1 ⊗ₜ[R] x)`. -/
@[simp, grind =]
theorem restrictPureTensorLinearMap_apply (Q' : QuadraticMap A (A ⊗[R] M) P) (x : M) :
    restrictPureTensorLinearMap R A M P Q' x = Q' (1 ⊗ₜ[R] x) := (rfl)

private def liftExtendScalarsLinearMap (Q : QuadraticMap R M P) :
    homogeneousSubmodule (R := A) (M := A ⊗[R] M) 2 →ₗ[A] P :=
  (AlgebraTensorModule.lift
    { toFun := fun a ↦ a • Q.liftDividedSquare
      map_add' := fun a b ↦ by ext z; exact add_smul a b (Q.liftDividedSquare z)
      map_smul' := fun a b ↦ by ext z; exact mul_smul a b (Q.liftDividedSquare z) }).comp
    (DividedPowerAlgebra.baseChangeHomogeneousEquiv R M A 2).symm.toLinearMap

variable (A) in
/-- **Universal lifted scalar extension into `A`-modules**: every `R`-quadratic map
`Q : QuadraticMap R M P` into an `A`-module `P` extends uniquely to an `A`-quadratic map
`Q.extendScalars A : QuadraticMap A (A ⊗[R] M) P` satisfying
`(Q.extendScalars A) (a ⊗ₜ x) = (a ^ 2) • Q x`, without inverting `2`. -/
def extendScalars (Q : QuadraticMap R M P) : QuadraticMap A (A ⊗[R] M) P :=
  (liftExtendScalarsLinearMap (A := A) Q).compQuadraticMap (universalDividedSquare A (A ⊗[R] M))

/-- Explicit formula for `QuadraticMap.extendScalars` via `Q.liftDividedSquare` and
`DividedPowerAlgebra.baseChangeHomogeneousEquiv`. -/
theorem extendScalars_def (Q : QuadraticMap R M P) :
    Q.extendScalars A =
      ((AlgebraTensorModule.lift
          { toFun := fun a : A ↦ a • Q.liftDividedSquare
            map_add' := fun a b ↦ by ext z; exact add_smul a b (Q.liftDividedSquare z)
            map_smul' := fun a b ↦ by ext z; exact mul_smul a b (Q.liftDividedSquare z) }).comp
        (DividedPowerAlgebra.baseChangeHomogeneousEquiv R M A 2).symm.toLinearMap).compQuadraticMap
        (universalDividedSquare A (A ⊗[R] M)) := by rfl

/-- Evaluating `Q.extendScalars A` on a pure tensor `a ⊗ₜ[R] x` yields `(a ^ 2) • Q x`. -/
@[simp, grind =] theorem extendScalars_tmul (Q : QuadraticMap R M P) (a : A) (x : M) :
    Q.extendScalars A (a ⊗ₜ[R] x) = (a ^ 2) • Q x := by
  simp [extendScalars, liftExtendScalarsLinearMap]

/-- On unit pure tensors `1 ⊗ₜ x`, `Q.extendScalars A` evaluates to `Q x`. -/
@[grind =] theorem extendScalars_one_tmul (Q : QuadraticMap R M P) (x : M) :
    Q.extendScalars A ((1 : A) ⊗ₜ[R] x) = Q x := by simp

/-- Polarization of `Q.extendScalars A` on pure tensors `(a ⊗ₜ x, b ⊗ₜ y)` equals
`(a * b) • polar Q x y`. -/
@[simp, grind =] theorem polar_extendScalars_tmul (Q : QuadraticMap R M P) (a b : A) (x y : M) :
    polar (Q.extendScalars A) (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) = (a * b) • polar Q x y := by
  have hpol : polar (Q.extendScalars A) (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) =
      liftExtendScalarsLinearMap (A := A) Q
        (dividedSquareCrossBilin A (A ⊗[R] M) (a ⊗ₜ[R] x) (b ⊗ₜ[R] y)) := by
    change polar ((liftExtendScalarsLinearMap (A := A) Q) ∘
      universalDividedSquare A (A ⊗[R] M)) (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) = _
    rw [polar_comp, polar_universalDividedSquare]
  have hcross :
      (DividedPowerAlgebra.baseChangeHomogeneousEquiv R M A 2).symm
          (dividedSquareCrossBilin A (A ⊗[R] M) (a ⊗ₜ[R] x) (b ⊗ₜ[R] y)) =
        (a * b) ⊗ₜ[R] dividedSquareCrossBilin R M x y := by
    rw [LinearEquiv.symm_apply_eq]; ext
    rw [DividedPowerAlgebra.coe_baseChangeHomogeneousEquiv_apply, LinearMap.baseChange_tmul,
      Submodule.subtype_apply, DividedPowerAlgebra.baseChangeEquiv_tmul,
      coe_dividedSquareCrossBilin_apply, coe_dividedSquareCrossBilin_apply, map_mul,
      DividedPowerAlgebra.map_apply_dp, DividedPowerAlgebra.map_apply_dp, mk_apply, mk_apply]
    have ha : dp A 1 (a ⊗ₜ[R] x) = a • dp A 1 ((1 : A) ⊗ₜ[R] x) := by
      rw [show a ⊗ₜ[R] x = a • ((1 : A) ⊗ₜ[R] x) by rw [smul_tmul', smul_eq_mul, mul_one],
        DividedPowerAlgebra.dp_one_smul]
    have hb : dp A 1 (b ⊗ₜ[R] y) = b • dp A 1 ((1 : A) ⊗ₜ[R] y) := by
      rw [show b ⊗ₜ[R] y = b • ((1 : A) ⊗ₜ[R] y) by rw [smul_tmul', smul_eq_mul, mul_one],
        DividedPowerAlgebra.dp_one_smul]
    rw [ha, hb, smul_mul_smul_comm]
  rw [hpol, liftExtendScalarsLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcross,
    AlgebraTensorModule.lift_tmul]
  exact (LinearMap.smul_apply (a * b) Q.liftDividedSquare (dividedSquareCrossBilin R M x y)).trans
    (congrArg ((a * b) • ·) (liftDividedSquare_dividedSquareCrossBilin Q x y))

/-- Restricting `Q.extendScalars A` along `x ↦ 1 ⊗ₜ[R] x` recovers `Q`. -/
@[simp, grind =] theorem restrictPureTensorLinearMap_extendScalars (Q : QuadraticMap R M P) :
    restrictPureTensorLinearMap R A M P (Q.extendScalars A) = Q := by ext x; simp

/-- Extending the restriction of `Q'` along `x ↦ 1 ⊗ₜ[R] x` recovers `Q'`. -/
@[simp, grind =]
theorem extendScalars_restrictPureTensorLinearMap (Q' : QuadraticMap A (A ⊗[R] M) P) :
    (restrictPureTensorLinearMap R A M P Q').extendScalars A = Q' :=
  _root_.baseChange_ext fun _ ↦ by simp

/-- Uniqueness characterization of `Q.extendScalars A` by unit pure tensors. -/
theorem eq_extendScalars_iff {Q' : QuadraticMap A (A ⊗[R] M) P} {Q : QuadraticMap R M P} :
    Q' = Q.extendScalars A ↔ ∀ x : M, Q' ((1 : A) ⊗ₜ[R] x) = Q x :=
  ⟨fun h x ↦ by simp [h], fun h ↦ _root_.baseChange_ext fun x ↦ by simp [h x]⟩

variable (R A M P) in
/-- **Universal lifted scalar extension isomorphism**: restriction along `x ↦ 1 ⊗ₜ x` is an
`A`-linear isomorphism `QuadraticMap A (A ⊗[R] M) P ≃ₗ[A] QuadraticMap R M P`, with inverse
`QuadraticMap.extendScalars A`, valid over arbitrary commutative rings without inverting `2`. -/
def extendScalarsEquiv : QuadraticMap A (A ⊗[R] M) P ≃ₗ[A] QuadraticMap R M P where
  toLinearMap := restrictPureTensorLinearMap R A M P
  invFun := extendScalars A
  left_inv := extendScalars_restrictPureTensorLinearMap
  right_inv := restrictPureTensorLinearMap_extendScalars

/-- Definitional formula for `QuadraticMap.extendScalarsEquiv`. -/
theorem extendScalarsEquiv_def (Q' : QuadraticMap A (A ⊗[R] M) P) :
    extendScalarsEquiv R A M P Q' =
      (Q'.restrictScalars (S := R)).comp (TensorProduct.mk R A M 1) := (rfl)

/-- Evaluating `extendScalarsEquiv R A M P Q'` on `x` yields `Q' (1 ⊗ₜ[R] x)`. -/
@[simp, grind =] theorem extendScalarsEquiv_apply (Q' : QuadraticMap A (A ⊗[R] M) P) (x : M) :
    extendScalarsEquiv R A M P Q' x = Q' ((1 : A) ⊗ₜ[R] x) := (rfl)

/-- The inverse of `extendScalarsEquiv R A M P` sends `Q` to `Q.extendScalars A`. -/
@[simp, grind =] theorem extendScalarsEquiv_symm_apply (Q : QuadraticMap R M P) :
    (extendScalarsEquiv R A M P).symm Q = Q.extendScalars A := (rfl)

variable (A) in
/-- **Characteristic-free scalar extension of vector-valued quadratic maps**: every `R`-quadratic
map `Q : QuadraticMap R M N` extends uniquely to an `A`-quadratic map
`Q.charFreeBaseChange A : QuadraticMap A (A ⊗[R] M) (A ⊗[R] N)` satisfying
`Q.charFreeBaseChange A (a ⊗ₜ x) = (a ^ 2) ⊗ₜ Q x`, valid over arbitrary commutative rings `R`. -/
def charFreeBaseChange (Q : QuadraticMap R M N) : QuadraticMap A (A ⊗[R] M) (A ⊗[R] N) :=
  ((TensorProduct.mk R A N 1).compQuadraticMap Q).extendScalars A

/-- Definitional formula for `QuadraticMap.charFreeBaseChange`. -/
theorem charFreeBaseChange_def (Q : QuadraticMap R M N) :
    Q.charFreeBaseChange A = ((TensorProduct.mk R A N 1).compQuadraticMap Q).extendScalars A :=
  (rfl)

/-- Evaluating `Q.charFreeBaseChange A` on a pure tensor `a ⊗ₜ[R] x` yields `(a ^ 2) ⊗ₜ[R] Q x`. -/
@[simp, grind =] theorem charFreeBaseChange_tmul (Q : QuadraticMap R M N) (a : A) (x : M) :
    Q.charFreeBaseChange A (a ⊗ₜ[R] x) = (a ^ 2) ⊗ₜ[R] Q x := by
  rw [charFreeBaseChange_def, extendScalars_tmul, LinearMap.compQuadraticMap_apply, mk_apply,
    smul_tmul', smul_eq_mul, mul_one]

/-- On unit pure tensors `1 ⊗ₜ x`, `Q.charFreeBaseChange A` evaluates to `1 ⊗ₜ Q x`. -/
@[grind =] theorem charFreeBaseChange_one_tmul (Q : QuadraticMap R M N) (x : M) :
    Q.charFreeBaseChange A ((1 : A) ⊗ₜ[R] x) = (1 : A) ⊗ₜ[R] Q x := by simp

/-- Polarization of `Q.charFreeBaseChange A` on pure tensors `(a ⊗ₜ x, b ⊗ₜ y)` equals
`(a * b) ⊗ₜ polar Q x y`. -/
@[simp, grind =]
theorem polar_charFreeBaseChange_tmul (Q : QuadraticMap R M N) (a b : A) (x y : M) :
    polar (Q.charFreeBaseChange A) (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) = (a * b) ⊗ₜ[R] polar Q x y := by
  rw [charFreeBaseChange_def, polar_extendScalars_tmul]
  have hcomp : polar ((TensorProduct.mk R A N 1).compQuadraticMap Q) x y =
      (1 : A) ⊗ₜ[R] polar Q x y := by
    change polar ((TensorProduct.mk R A N 1) ∘ Q) x y = _; rw [polar_comp, mk_apply]
  rw [hcomp, smul_tmul', smul_eq_mul, mul_one]

/-- The polar bilinear map of `Q.charFreeBaseChange A` is `LinearMap.BilinMap.baseChange A`. -/
theorem polarBilin_charFreeBaseChange (Q : QuadraticMap R M N) :
    (Q.charFreeBaseChange A).polarBilin = LinearMap.BilinMap.baseChange A Q.polarBilin := by
  apply TensorProduct.AlgebraTensorModule.ext; intro a x
  apply TensorProduct.AlgebraTensorModule.ext; intro b y
  simp [LinearMap.BilinMap.baseChange_tmul]

/-- Uniqueness characterization of `Q.charFreeBaseChange A` on unit pure tensors. -/
theorem eq_charFreeBaseChange_iff
    {Q' : QuadraticMap A (A ⊗[R] M) (A ⊗[R] N)} {Q : QuadraticMap R M N} :
    Q' = Q.charFreeBaseChange A ↔ ∀ x : M, Q' ((1 : A) ⊗ₜ[R] x) = (1 : A) ⊗ₜ[R] Q x :=
  eq_extendScalars_iff

/-- Existence and uniqueness of `Q.charFreeBaseChange A` characterized by pure-tensor values. -/
theorem existsUnique_charFreeBaseChange (Q : QuadraticMap R M N) :
    ∃! Q' : QuadraticMap A (A ⊗[R] M) (A ⊗[R] N),
      ∀ a : A, ∀ x : M, Q' (a ⊗ₜ[R] x) = (a ^ 2) ⊗ₜ[R] Q x :=
  ⟨Q.charFreeBaseChange A, Q.charFreeBaseChange_tmul, fun _ hQ' ↦
    eq_charFreeBaseChange_iff.mpr fun x ↦ by simpa using hQ' 1 x⟩

/-- Characteristic-free base change maps the zero quadratic map to zero. -/
@[simp, grind =]
theorem charFreeBaseChange_zero : (0 : QuadraticMap R M N).charFreeBaseChange A = 0 :=
  _root_.baseChange_ext fun _ ↦ by simp

/-- Characteristic-free base change preserves addition of quadratic maps. -/
@[simp, grind =] theorem charFreeBaseChange_add (Q₁ Q₂ : QuadraticMap R M N) :
    (Q₁ + Q₂).charFreeBaseChange A = Q₁.charFreeBaseChange A + Q₂.charFreeBaseChange A :=
  _root_.baseChange_ext fun _ ↦ by simp [tmul_add]

/-- Characteristic-free base change commutes with scalar multiplication by `R`. -/
@[simp, grind =] theorem charFreeBaseChange_smul (r : R) (Q : QuadraticMap R M N) :
    (r • Q).charFreeBaseChange A = r • Q.charFreeBaseChange A :=
  _root_.baseChange_ext fun _ ↦ by simp [tmul_smul]

/-- Naturality of `charFreeBaseChange` in the source module `M`. -/
@[simp, grind =] theorem charFreeBaseChange_comp {M' : Type*} [AddCommGroup M'] [Module R M']
    (Q : QuadraticMap R M N) (f : M' →ₗ[R] M) :
    (Q.comp f).charFreeBaseChange A = (Q.charFreeBaseChange A).comp (f.baseChange A) :=
  _root_.baseChange_ext fun _ ↦ by simp

/-- Naturality of `charFreeBaseChange` in the target module `N`. -/
@[simp, grind =]
theorem charFreeBaseChange_compQuadraticMap (g : N →ₗ[R] N') (Q : QuadraticMap R M N) :
    (g.compQuadraticMap Q).charFreeBaseChange A =
      (g.baseChange A).compQuadraticMap (Q.charFreeBaseChange A) :=
  _root_.baseChange_ext fun _ ↦ by simp

end CharFreeBaseChange

end QuadraticMap

namespace QuadraticForm

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

variable (A) in
/-- Characteristic-free scalar extension of a scalar-valued quadratic form `Q : QuadraticForm R M`
to `QuadraticForm A (A ⊗[R] M)` along a commutative `R`-algebra `A`, defined without inverting `2`
by identifying `A ⊗[R] R ≃ₗ[A] A` via `AlgebraTensorModule.rid R A A`. -/
def charFreeBaseChange (Q : QuadraticForm R M) : QuadraticForm A (A ⊗[R] M) :=
  (AlgebraTensorModule.rid R A A).toLinearMap.compQuadraticMap
    (QuadraticMap.charFreeBaseChange A Q)

/-- Definitional formula for `QuadraticForm.charFreeBaseChange`. -/
theorem charFreeBaseChange_def (Q : QuadraticForm R M) :
    QuadraticForm.charFreeBaseChange A Q =
      (AlgebraTensorModule.rid R A A).toLinearMap.compQuadraticMap
        (QuadraticMap.charFreeBaseChange A Q) := (rfl)

/-- Evaluating `QuadraticForm.charFreeBaseChange A Q` on `a ⊗ₜ[R] x` yields `Q x • (a ^ 2)`. -/
@[simp, grind =] theorem charFreeBaseChange_tmul (Q : QuadraticForm R M) (a : A) (x : M) :
    QuadraticForm.charFreeBaseChange A Q (a ⊗ₜ[R] x) = Q x • (a ^ 2) := by
  rw [charFreeBaseChange_def, LinearMap.compQuadraticMap_apply,
    QuadraticMap.charFreeBaseChange_tmul, LinearEquiv.coe_toLinearMap,
    AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm]

/-- On unit pure tensors `1 ⊗ₜ x`, `QuadraticForm.charFreeBaseChange A Q` evaluates to
`algebraMap R A (Q x)`. -/
@[grind =] theorem charFreeBaseChange_one_tmul (Q : QuadraticForm R M) (x : M) :
    QuadraticForm.charFreeBaseChange A Q ((1 : A) ⊗ₜ[R] x) = algebraMap R A (Q x) := by
  simp [Algebra.smul_def]

/-- Polarization of `QuadraticForm.charFreeBaseChange A Q` on `(a ⊗ₜ[R] x, b ⊗ₜ[R] y)` yields
`polar Q x y • (a * b)`. -/
@[simp, grind =] theorem polar_charFreeBaseChange_tmul (Q : QuadraticForm R M) (a b : A) (x y : M) :
    QuadraticMap.polar (QuadraticForm.charFreeBaseChange A Q) (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) =
      QuadraticMap.polar Q x y • (a * b) := by
  rw [charFreeBaseChange_def]
  change QuadraticMap.polar
    ((AlgebraTensorModule.rid R A A).toLinearMap ∘ QuadraticMap.charFreeBaseChange A Q)
    (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) = _
  rw [QuadraticMap.polar_comp, QuadraticMap.polar_charFreeBaseChange_tmul]
  simp [Algebra.smul_def, mul_comm]

/-- When `2` is invertible in `R` (`[Invertible (2 : R)]`), characteristic-free base change
`QuadraticForm.charFreeBaseChange A Q` coincides with `QuadraticForm.baseChange A Q`. -/
theorem charFreeBaseChange_eq_baseChange [Invertible (2 : R)] (Q : QuadraticForm R M) :
    QuadraticForm.charFreeBaseChange A Q = Q.baseChange A :=
  _root_.baseChange_ext fun _ ↦ by simp [QuadraticForm.baseChange_tmul, Algebra.smul_def]

/-- Non-vacuity witness for characteristic-free base change in characteristic `2`: extending
`charTwoHyperbolicForm` on `Fin 2 → ZMod 2` along `MvPolynomial (Fin 2) (ZMod 2)` yields a nonzero
quadratic form evaluating to `X 0 * X 1` on `X 0 ⊗ₜ ![1, 0] + X 1 ⊗ₜ ![0, 1]`. -/
theorem charFreeBaseChange_charTwoHyperbolicForm_ne_zero :
    QuadraticForm.charFreeBaseChange (MvPolynomial (Fin 2) (ZMod 2))
      QuadraticMap.charTwoHyperbolicForm ≠ 0 := by
  let P := MvPolynomial (Fin 2) (ZMod 2)
  let Q := QuadraticMap.charTwoHyperbolicForm
  intro h
  have hval := QuadraticMap.congr_fun h
    ((MvPolynomial.X 0 : P) ⊗ₜ[ZMod 2] ![1, 0] + (MvPolynomial.X 1 : P) ⊗ₜ[ZMod 2] ![0, 1])
  rw [QuadraticMap.map_add (QuadraticForm.charFreeBaseChange P Q),
    charFreeBaseChange_tmul, charFreeBaseChange_tmul, polar_charFreeBaseChange_tmul,
    QuadraticMap.charTwoHyperbolicForm_apply_e0, QuadraticMap.charTwoHyperbolicForm_apply_e1,
    QuadraticMap.polar_charTwoHyperbolicForm_e0_e1, zero_smul, zero_smul, one_smul, zero_add,
    zero_add, zero_apply] at hval
  have heval := congrArg (MvPolynomial.aeval (fun _ : Fin 2 ↦ (1 : ZMod 2))) hval
  simp only [map_mul, MvPolynomial.aeval_X, mul_one, map_zero] at heval
  exact one_ne_zero heval

end QuadraticForm
