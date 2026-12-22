module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Rat.Floor
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Basic

/-!
# Rational and Real Weil Divisors, Boundaries, and Rounding Calculus

We develop $\mathbb{Q}$- and $\mathbb{R}$-Weil divisors on arbitrary point types and on schemes
(`CodimensionOnePoint X`), together with canonical order-reflecting embeddings
$\mathrm{Div}(P) \hookrightarrow \mathrm{Div}_{\mathbb{Q}}(P) \hookrightarrow
\mathrm{Div}_{\mathbb{R}}(P)$, coefficientwise floor, round-up, fractional-part, and
reduced-part operations, boundary/subboundary/reduced predicates, and concrete non-degenerate
witnesses on $\mathbb{N}$.

## Main declarations

- `TauCeti.AlgebraicGeometry.RatWeilDivisor`, `TauCeti.AlgebraicGeometry.RealWeilDivisor`,
  `TauCeti.AlgebraicGeometry.SchemeRatWeilDivisor`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor`: $\mathbb{Q}$- and $\mathbb{R}$-Weil divisors.
- `TauCeti.AlgebraicGeometry.WeilDivisor.toRatWeilDivisor`,
  `TauCeti.AlgebraicGeometry.RatWeilDivisor.toRealWeilDivisor`,
  `TauCeti.AlgebraicGeometry.WeilDivisor.toRealWeilDivisor`: canonical embeddings with injectivity
  and order reflection (`toRatWeilDivisor_le_iff`, `toRealWeilDivisor_le_iff`).
- `TauCeti.AlgebraicGeometry.WeilDivisor.reducedPart`,
  `TauCeti.AlgebraicGeometry.RatWeilDivisor.floor`,
  `TauCeti.AlgebraicGeometry.RatWeilDivisor.roundUp`,
  `TauCeti.AlgebraicGeometry.RatWeilDivisor.fract`: rounding and reduced-part calculus
  (`roundUp_neg`, `floor_neg`, `floor_add_toRatWeilDivisor`, `roundUp_add_toRatWeilDivisor`,
  `toRatWeilDivisor_floor_add_fract`, `isBoundary_fract`, `floor_mono`, `roundUp_mono`,
  `reducedPart_idem`).
- `TauCeti.AlgebraicGeometry.RatWeilDivisor.IsBoundary`,
  `TauCeti.AlgebraicGeometry.RatWeilDivisor.IsSubboundary`,
  `TauCeti.AlgebraicGeometry.RatWeilDivisor.IsReducedDivisor`,
  `TauCeti.AlgebraicGeometry.RealWeilDivisor.IsBoundary`,
  `TauCeti.AlgebraicGeometry.RealWeilDivisor.IsSubboundary`,
  `TauCeti.AlgebraicGeometry.RealWeilDivisor.IsReducedDivisor`: boundary, subboundary, and reduced
  divisor predicates.
- `TauCeti.AlgebraicGeometry.natHalfSpike`: concrete non-degenerate witness on $\mathbb{N}$.
-/

public section

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- A $\mathbb{Q}$-Weil divisor on a point type $P$ is a formal sum $P \to_0 \mathbb{Q}$. -/
abbrev RatWeilDivisor (P : Type*) : Type _ := P →₀ ℚ

/-- An $\mathbb{R}$-Weil divisor on a point type $P$ is a formal sum $P \to_0 \mathbb{R}$. -/
abbrev RealWeilDivisor (P : Type*) : Type _ := P →₀ ℝ

/-- A $\mathbb{Q}$-Weil divisor on $X$ is a $\mathbb{Q}$-Weil divisor on `CodimensionOnePoint X`. -/
abbrev SchemeRatWeilDivisor (X : Scheme.{u}) : Type u := RatWeilDivisor (CodimensionOnePoint X)

/-- An $\mathbb{R}$-Weil divisor on $X$ is an $\mathbb{R}$-Weil divisor on
`CodimensionOnePoint X`. -/
abbrev SchemeRealWeilDivisor (X : Scheme.{u}) : Type u := RealWeilDivisor (CodimensionOnePoint X)

namespace WeilDivisor

variable {P : Type*}

/-- Canonical additive embedding $\mathrm{Div}(P) \to \mathrm{Div}_{\mathbb{Q}}(P)$ casting integer
multiplicities to $\mathbb{Q}$. -/
noncomputable def toRatWeilDivisor : WeilDivisor P →+ RatWeilDivisor P :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)

/-- Definitional unfolding of `toRatWeilDivisor`. -/
lemma toRatWeilDivisor_def :
    (toRatWeilDivisor : WeilDivisor P →+ RatWeilDivisor P) =
      Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ) := by rfl

/-- Coefficientwise evaluation of `WeilDivisor.toRatWeilDivisor`. -/
@[simp, grind =]
lemma toRatWeilDivisor_apply (D : WeilDivisor P) (x : P) :
    toRatWeilDivisor D x = (D x : ℚ) := by
  rw [toRatWeilDivisor, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply,
    Int.coe_castAddHom]

/-- Action of `WeilDivisor.toRatWeilDivisor` on a single-point divisor `Finsupp.single x n`. -/
@[simp, grind =]
lemma toRatWeilDivisor_single (x : P) (n : ℤ) :
    toRatWeilDivisor (Finsupp.single x n) = Finsupp.single x (n : ℚ) :=
  Finsupp.mapRange_single (hf := map_zero _)

/-- Image of a prime point divisor `ofPoint x` under `WeilDivisor.toRatWeilDivisor`. -/
@[simp, grind =]
lemma toRatWeilDivisor_ofPoint (x : P) :
    toRatWeilDivisor (ofPoint x) = Finsupp.single x (1 : ℚ) := by
  apply Finsupp.ext; intro y
  rw [toRatWeilDivisor_apply]
  by_cases hy : y = x
  · subst hy
    change ((coeff (ofPoint y) y : ℤ) : ℚ) = Finsupp.single y (1 : ℚ) y
    rw [coeff_ofPoint_self, Finsupp.single_eq_same, Int.cast_one]
  · change ((coeff (ofPoint x) y : ℤ) : ℚ) = Finsupp.single x (1 : ℚ) y
    rw [coeff_ofPoint_of_ne hy, Finsupp.single_eq_of_ne hy, Int.cast_zero]

/-- Injectivity of `WeilDivisor.toRatWeilDivisor`. -/
theorem toRatWeilDivisor_injective :
    Function.Injective (toRatWeilDivisor : WeilDivisor P → RatWeilDivisor P) := by
  intro D₁ D₂ h; apply Finsupp.ext; intro x
  have hx := DFunLike.congr_fun h x
  rw [toRatWeilDivisor_apply, toRatWeilDivisor_apply] at hx
  exact Int.cast_injective hx

/-- Monotonicity of `WeilDivisor.toRatWeilDivisor`. -/
theorem toRatWeilDivisor_mono :
    Monotone (toRatWeilDivisor : WeilDivisor P → RatWeilDivisor P) := by
  intro D₁ D₂ h x; rw [toRatWeilDivisor_apply, toRatWeilDivisor_apply]
  exact Int.cast_mono (h x)

/-- Order-reflection and monotonicity of `WeilDivisor.toRatWeilDivisor`. -/
@[simp, grind =]
theorem toRatWeilDivisor_le_iff {D₁ D₂ : WeilDivisor P} :
    toRatWeilDivisor D₁ ≤ toRatWeilDivisor D₂ ↔ D₁ ≤ D₂ := by
  refine ⟨fun h x ↦ ?_, fun h ↦ toRatWeilDivisor_mono h⟩
  have hx := h x
  rw [toRatWeilDivisor_apply, toRatWeilDivisor_apply] at hx
  exact Int.cast_le.mp hx

/-- The reduced part $D_{\mathrm{red}} = \sum_{x \in \mathrm{supp}(D)} [x]$ of a Weil divisor. -/
noncomputable def reducedPart (D : WeilDivisor P) : WeilDivisor P :=
  D.mapRange (fun n : ℤ ↦ if n = 0 then (0 : ℤ) else 1) (ite_eq_left rfl)

/-- Definitional unfolding of `reducedPart`. -/
lemma reducedPart_def (D : WeilDivisor P) :
    reducedPart D = D.mapRange (fun n : ℤ ↦ if n = 0 then (0 : ℤ) else 1) (ite_eq_left rfl) := by
  rfl

/-- Coefficientwise evaluation of `WeilDivisor.reducedPart`. -/
@[simp, grind =]
lemma reducedPart_apply (D : WeilDivisor P) (x : P) :
    reducedPart D x = if D x = 0 then 0 else 1 := Finsupp.mapRange_apply

/-- Taking the reduced part preserves the support of an integral Weil divisor. -/
@[simp, grind =]
lemma support_reducedPart (D : WeilDivisor P) : (reducedPart D).support = D.support := by
  ext x; simp [Finsupp.mem_support_iff]

/-- The reduced part of the zero Weil divisor is `0`. -/
@[simp, grind =]
lemma reducedPart_zero : reducedPart (0 : WeilDivisor P) = 0 := Finsupp.mapRange_zero

/-- The reduced part of `-D` equals the reduced part of `D`. -/
@[simp, grind =]
lemma reducedPart_neg (D : WeilDivisor P) : reducedPart (-D) = reducedPart D := by
  apply Finsupp.ext; intro x
  rw [reducedPart_apply, reducedPart_apply]
  by_cases hx : D x = 0 <;> simp [hx]

/-- Idempotence of `WeilDivisor.reducedPart`. -/
@[simp, grind =]
theorem reducedPart_idem (D : WeilDivisor P) : reducedPart (reducedPart D) = reducedPart D := by
  apply Finsupp.ext; intro x
  rw [reducedPart_apply, reducedPart_apply]
  by_cases hx : D x = 0 <;> simp [hx]

end WeilDivisor

namespace RatWeilDivisor

variable {P : Type*}

/-- Canonical $\mathbb{Q}$-linear embedding
$\mathrm{Div}_{\mathbb{Q}}(P) \to \mathrm{Div}_{\mathbb{R}}(P)$. -/
noncomputable def toRealWeilDivisor : RatWeilDivisor P →ₗ[ℚ] RealWeilDivisor P :=
  Finsupp.mapRange.linearMap (Algebra.linearMap ℚ ℝ)

/-- Definitional unfolding of `toRealWeilDivisor`. -/
lemma toRealWeilDivisor_def :
    (toRealWeilDivisor : RatWeilDivisor P →ₗ[ℚ] RealWeilDivisor P) =
      Finsupp.mapRange.linearMap (Algebra.linearMap ℚ ℝ) := by rfl

/-- Coefficientwise evaluation of `RatWeilDivisor.toRealWeilDivisor`. -/
@[simp, grind =]
lemma toRealWeilDivisor_apply (D : RatWeilDivisor P) (x : P) :
    toRealWeilDivisor D x = (D x : ℝ) := by
  rw [toRealWeilDivisor, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
    Algebra.linearMap_apply]
  rfl

/-- Action of `RatWeilDivisor.toRealWeilDivisor` on a single-point divisor `Finsupp.single x q`. -/
@[simp, grind =]
lemma toRealWeilDivisor_single (x : P) (q : ℚ) :
    toRealWeilDivisor (Finsupp.single x q) = Finsupp.single x (q : ℝ) :=
  Finsupp.mapRange_single (hf := map_zero _)

/-- Injectivity of `RatWeilDivisor.toRealWeilDivisor`. -/
theorem toRealWeilDivisor_injective :
    Function.Injective (toRealWeilDivisor : RatWeilDivisor P → RealWeilDivisor P) := by
  intro D₁ D₂ h; apply Finsupp.ext; intro x
  have hx := DFunLike.congr_fun h x
  rw [toRealWeilDivisor_apply, toRealWeilDivisor_apply] at hx
  exact Rat.cast_injective hx

/-- Monotonicity of `RatWeilDivisor.toRealWeilDivisor`. -/
theorem toRealWeilDivisor_mono :
    Monotone (toRealWeilDivisor : RatWeilDivisor P → RealWeilDivisor P) := by
  intro D₁ D₂ h x; rw [toRealWeilDivisor_apply, toRealWeilDivisor_apply]
  exact Rat.cast_mono (h x)

/-- Order-reflection and monotonicity of `RatWeilDivisor.toRealWeilDivisor`. -/
@[simp, grind =]
theorem toRealWeilDivisor_le_iff {D₁ D₂ : RatWeilDivisor P} :
    toRealWeilDivisor D₁ ≤ toRealWeilDivisor D₂ ↔ D₁ ≤ D₂ := by
  refine ⟨fun h x ↦ ?_, fun h ↦ toRealWeilDivisor_mono h⟩
  have hx := h x
  rw [toRealWeilDivisor_apply, toRealWeilDivisor_apply] at hx
  exact Rat.cast_le.mp hx

/-- Coefficientwise floor $\lfloor D \rfloor$ of a $\mathbb{Q}$-Weil divisor. -/
noncomputable def floor (D : RatWeilDivisor P) : WeilDivisor P :=
  D.mapRange Int.floor Int.floor_zero

/-- Definitional unfolding of `floor`. -/
lemma floor_def (D : RatWeilDivisor P) : floor D = D.mapRange Int.floor Int.floor_zero := by rfl

/-- Coefficientwise evaluation of `RatWeilDivisor.floor`. -/
@[simp, grind =]
lemma floor_apply (D : RatWeilDivisor P) (x : P) : floor D x = ⌊D x⌋ := Finsupp.mapRange_apply

/-- Action of `RatWeilDivisor.floor` on a single-point divisor `Finsupp.single x q`. -/
@[simp, grind =]
lemma floor_single (x : P) (q : ℚ) : floor (Finsupp.single x q) = Finsupp.single x ⌊q⌋ :=
  Finsupp.mapRange_single (hf := Int.floor_zero)

/-- The floor of the zero $\mathbb{Q}$-Weil divisor is `0`. -/
@[simp, grind =]
lemma floor_zero : floor (0 : RatWeilDivisor P) = 0 := Finsupp.mapRange_zero

/-- Coefficientwise round-up (ceiling) $\lceil D \rceil$ of a $\mathbb{Q}$-Weil divisor. -/
noncomputable def roundUp (D : RatWeilDivisor P) : WeilDivisor P :=
  D.mapRange Int.ceil Int.ceil_zero

/-- Definitional unfolding of `roundUp`. -/
lemma roundUp_def (D : RatWeilDivisor P) : roundUp D = D.mapRange Int.ceil Int.ceil_zero := by rfl

/-- Coefficientwise evaluation of `RatWeilDivisor.roundUp`. -/
@[simp, grind =]
lemma roundUp_apply (D : RatWeilDivisor P) (x : P) : roundUp D x = ⌈D x⌉ := Finsupp.mapRange_apply

/-- Action of `RatWeilDivisor.roundUp` on a single-point divisor `Finsupp.single x q`. -/
@[simp, grind =]
lemma roundUp_single (x : P) (q : ℚ) : roundUp (Finsupp.single x q) = Finsupp.single x ⌈q⌉ :=
  Finsupp.mapRange_single (hf := Int.ceil_zero)

/-- The round-up of the zero $\mathbb{Q}$-Weil divisor is `0`. -/
@[simp, grind =]
lemma roundUp_zero : roundUp (0 : RatWeilDivisor P) = 0 := Finsupp.mapRange_zero

/-- Coefficientwise fractional part $\{D\} = D - \lfloor D \rfloor$ of a
$\mathbb{Q}$-Weil divisor. -/
noncomputable def fract (D : RatWeilDivisor P) : RatWeilDivisor P :=
  D.mapRange Int.fract Int.fract_zero

/-- Definitional unfolding of `fract`. -/
lemma fract_def (D : RatWeilDivisor P) : fract D = D.mapRange Int.fract Int.fract_zero := by rfl

/-- Coefficientwise evaluation of `RatWeilDivisor.fract`. -/
@[simp, grind =]
lemma fract_apply (D : RatWeilDivisor P) (x : P) :
    fract D x = Int.fract (D x) := Finsupp.mapRange_apply

/-- Action of `RatWeilDivisor.fract` on a single-point divisor `Finsupp.single x q`. -/
@[simp, grind =]
lemma fract_single (x : P) (q : ℚ) :
    fract (Finsupp.single x q) = Finsupp.single x (Int.fract q) :=
  Finsupp.mapRange_single (hf := Int.fract_zero)

/-- The fractional part of the zero $\mathbb{Q}$-Weil divisor is `0`. -/
@[simp, grind =]
lemma fract_zero : fract (0 : RatWeilDivisor P) = 0 := Finsupp.mapRange_zero

/-- A $\mathbb{Q}$-Weil divisor $D$ is a *boundary* when $0 \le D(x) \le 1$ for all $x$. -/
def IsBoundary (D : RatWeilDivisor P) : Prop := ∀ x, 0 ≤ D x ∧ D x ≤ 1

/-- Pointwise characterization of `RatWeilDivisor.IsBoundary`. -/
@[simp, grind =]
lemma isBoundary_iff {D : RatWeilDivisor P} : D.IsBoundary ↔ ∀ x, 0 ≤ D x ∧ D x ≤ 1 := Iff.rfl

/-- A $\mathbb{Q}$-Weil divisor $D$ is a *subboundary* when $D(x) \le 1$ for all $x$. -/
def IsSubboundary (D : RatWeilDivisor P) : Prop := ∀ x, D x ≤ 1

/-- Pointwise characterization of `RatWeilDivisor.IsSubboundary`. -/
@[simp, grind =]
lemma isSubboundary_iff {D : RatWeilDivisor P} : D.IsSubboundary ↔ ∀ x, D x ≤ 1 := Iff.rfl

/-- A $\mathbb{Q}$-Weil divisor $D$ is *reduced* when $D(x) \in \{0, 1\}$ for all $x$. -/
def IsReducedDivisor (D : RatWeilDivisor P) : Prop := ∀ x, D x = 0 ∨ D x = 1

/-- Pointwise characterization of `RatWeilDivisor.IsReducedDivisor`. -/
@[simp, grind =]
lemma isReducedDivisor_iff {D : RatWeilDivisor P} :
    D.IsReducedDivisor ↔ ∀ x, D x = 0 ∨ D x = 1 := Iff.rfl

/-- Every boundary $\mathbb{Q}$-Weil divisor is a subboundary. -/
lemma IsBoundary.isSubboundary {D : RatWeilDivisor P} (hD : D.IsBoundary) :
    D.IsSubboundary := fun x ↦ (hD x).2

/-- Every boundary $\mathbb{Q}$-Weil divisor is effective ($0 \le D$). -/
lemma IsBoundary.nonneg {D : RatWeilDivisor P} (hD : D.IsBoundary) : 0 ≤ D := fun x ↦ (hD x).1

/-- Every reduced $\mathbb{Q}$-Weil divisor is a boundary. -/
lemma IsReducedDivisor.isBoundary {D : RatWeilDivisor P} (hD : D.IsReducedDivisor) :
    D.IsBoundary := fun x ↦ by rcases hD x with hx | hx <;> simp [hx]

/-- **Duality between round-up and floor under negation:**
$\lceil -D \rceil = -\lfloor D \rfloor$. -/
@[simp, grind =]
theorem roundUp_neg (D : RatWeilDivisor P) : roundUp (-D) = -floor D :=
  Finsupp.ext fun x ↦ by rw [roundUp_apply, FunLike.coe_neg, Pi.neg_apply, Int.ceil_neg]; rfl

/-- **Duality between floor and round-up under negation:**
$\lfloor -D \rfloor = -\lceil D \rceil$. -/
@[simp, grind =]
theorem floor_neg (D : RatWeilDivisor P) : floor (-D) = -roundUp D :=
  Finsupp.ext fun x ↦ by rw [floor_apply, FunLike.coe_neg, Pi.neg_apply, Int.floor_neg]; rfl

/-- The floor of an integral Weil divisor embedded in $\mathrm{Div}_{\mathbb{Q}}(P)$ is itself. -/
@[simp, grind =]
theorem floor_toRatWeilDivisor (E : WeilDivisor P) :
    floor (WeilDivisor.toRatWeilDivisor E) = E :=
  Finsupp.ext fun x ↦ by rw [floor_apply, WeilDivisor.toRatWeilDivisor_apply, Int.floor_intCast]

/-- The round-up of an integral Weil divisor embedded in $\mathrm{Div}_{\mathbb{Q}}(P)$ is
itself. -/
@[simp, grind =]
theorem roundUp_toRatWeilDivisor (E : WeilDivisor P) :
    roundUp (WeilDivisor.toRatWeilDivisor E) = E :=
  Finsupp.ext fun x ↦ by rw [roundUp_apply, WeilDivisor.toRatWeilDivisor_apply, Int.ceil_intCast]

/-- The fractional part of an integral Weil divisor embedded in $\mathrm{Div}_{\mathbb{Q}}(P)$ is
`0`. -/
@[simp, grind =]
theorem fract_toRatWeilDivisor (E : WeilDivisor P) :
    fract (WeilDivisor.toRatWeilDivisor E) = 0 :=
  Finsupp.ext fun x ↦ by
    rw [fract_apply, WeilDivisor.toRatWeilDivisor_apply, Int.fract_intCast, FunLike.coe_zero,
      Pi.zero_apply]

/-- **Translation of floor by an integral Weil divisor:**
$\lfloor D + E \rfloor = \lfloor D \rfloor + E$. -/
@[simp, grind =]
theorem floor_add_toRatWeilDivisor (D : RatWeilDivisor P) (E : WeilDivisor P) :
    floor (D + WeilDivisor.toRatWeilDivisor E) = floor D + E :=
  Finsupp.ext fun x ↦ by
    rw [floor_apply, FunLike.coe_add, Pi.add_apply, WeilDivisor.toRatWeilDivisor_apply,
      Int.floor_add_intCast, FunLike.coe_add, Pi.add_apply, floor_apply]

/-- **Translation of round-up by an integral Weil divisor:**
$\lceil D + E \rceil = \lceil D \rceil + E$. -/
@[simp, grind =]
theorem roundUp_add_toRatWeilDivisor (D : RatWeilDivisor P) (E : WeilDivisor P) :
    roundUp (D + WeilDivisor.toRatWeilDivisor E) = roundUp D + E :=
  Finsupp.ext fun x ↦ by
    rw [roundUp_apply, FunLike.coe_add, Pi.add_apply, WeilDivisor.toRatWeilDivisor_apply,
      Int.ceil_add_intCast, FunLike.coe_add, Pi.add_apply, roundUp_apply]

/-- Translating a $\mathbb{Q}$-Weil divisor by an integral Weil divisor leaves its fractional part
unchanged. -/
@[simp, grind =]
theorem fract_add_toRatWeilDivisor (D : RatWeilDivisor P) (E : WeilDivisor P) :
    fract (D + WeilDivisor.toRatWeilDivisor E) = fract D :=
  Finsupp.ext fun x ↦ by
    rw [fract_apply, FunLike.coe_add, Pi.add_apply, WeilDivisor.toRatWeilDivisor_apply,
      Int.fract_add_intCast, fract_apply]

/-- **Canonical floor-fractional decomposition:** $\lfloor D \rfloor + \{D\} = D$. -/
@[simp, grind =]
theorem toRatWeilDivisor_floor_add_fract (D : RatWeilDivisor P) :
    WeilDivisor.toRatWeilDivisor (floor D) + fract D = D :=
  Finsupp.ext fun x ↦ by
    rw [FunLike.coe_add, Pi.add_apply, WeilDivisor.toRatWeilDivisor_apply, floor_apply,
      fract_apply, Int.floor_add_fract]

/-- The fractional part $\{D\}$ of any $\mathbb{Q}$-Weil divisor is a boundary. -/
theorem isBoundary_fract (D : RatWeilDivisor P) : (fract D).IsBoundary := fun x ↦ by
  rw [fract_apply]
  exact ⟨Int.fract_nonneg (D x), (Int.fract_lt_one (D x)).le⟩

/-- Lower approximation $\lfloor D \rfloor \le D$. -/
theorem toRatWeilDivisor_floor_le (D : RatWeilDivisor P) :
    WeilDivisor.toRatWeilDivisor (floor D) ≤ D := fun x ↦ by
  rw [WeilDivisor.toRatWeilDivisor_apply, floor_apply]; exact Int.floor_le (D x)

/-- Upper approximation $D \le \lceil D \rceil$. -/
theorem le_toRatWeilDivisor_roundUp (D : RatWeilDivisor P) :
    D ≤ WeilDivisor.toRatWeilDivisor (roundUp D) := fun x ↦ by
  rw [WeilDivisor.toRatWeilDivisor_apply, roundUp_apply]; exact Int.le_ceil (D x)

/-- Monotonicity of `RatWeilDivisor.floor`. -/
theorem floor_mono : Monotone (floor : RatWeilDivisor P → WeilDivisor P) := fun _ _ h x ↦ by
  rw [floor_apply, floor_apply]; exact Int.floor_mono (h x)

/-- Monotonicity of `RatWeilDivisor.roundUp`. -/
theorem roundUp_mono : Monotone (roundUp : RatWeilDivisor P → WeilDivisor P) := fun _ _ h x ↦ by
  rw [roundUp_apply, roundUp_apply]; exact Int.ceil_mono (h x)

end RatWeilDivisor

/-- Composite embedding $\mathrm{Div}(P) \to \mathrm{Div}_{\mathbb{R}}(P)$. -/
noncomputable def WeilDivisor.toRealWeilDivisor {P : Type*} :
    WeilDivisor P →+ RealWeilDivisor P :=
  RatWeilDivisor.toRealWeilDivisor.toAddMonoidHom.comp WeilDivisor.toRatWeilDivisor

/-- Definitional unfolding of `toRealWeilDivisor`. -/
lemma WeilDivisor.toRealWeilDivisor_def {P : Type*} :
    (WeilDivisor.toRealWeilDivisor : WeilDivisor P →+ RealWeilDivisor P) =
      RatWeilDivisor.toRealWeilDivisor.toAddMonoidHom.comp WeilDivisor.toRatWeilDivisor := by rfl

/-- Coefficientwise evaluation of `WeilDivisor.toRealWeilDivisor`. -/
@[simp, grind =]
lemma WeilDivisor.toRealWeilDivisor_apply {P : Type*} (D : WeilDivisor P) (x : P) :
    WeilDivisor.toRealWeilDivisor D x = (D x : ℝ) := by simp [WeilDivisor.toRealWeilDivisor_def]

/-- The reduced part of any integral Weil divisor embeds as a reduced $\mathbb{Q}$-Weil divisor. -/
theorem WeilDivisor.isReducedDivisor_toRatWeilDivisor_reducedPart {P : Type*}
    (D : WeilDivisor P) :
    RatWeilDivisor.IsReducedDivisor (WeilDivisor.toRatWeilDivisor (WeilDivisor.reducedPart D)) :=
  fun x ↦ by
    rw [WeilDivisor.toRatWeilDivisor_apply, WeilDivisor.reducedPart_apply]
    by_cases hx : D x = 0 <;> simp [hx]

namespace RealWeilDivisor

variable {P : Type*}

/-- An $\mathbb{R}$-Weil divisor $D$ is a *boundary* when $0 \le D(x) \le 1$ for all $x$. -/
def IsBoundary (D : RealWeilDivisor P) : Prop := ∀ x, 0 ≤ D x ∧ D x ≤ 1

/-- Pointwise characterization of `RealWeilDivisor.IsBoundary`. -/
@[simp, grind =]
lemma isBoundary_iff {D : RealWeilDivisor P} : D.IsBoundary ↔ ∀ x, 0 ≤ D x ∧ D x ≤ 1 := Iff.rfl

/-- An $\mathbb{R}$-Weil divisor $D$ is a *subboundary* when $D(x) \le 1$ for all $x$. -/
def IsSubboundary (D : RealWeilDivisor P) : Prop := ∀ x, D x ≤ 1

/-- Pointwise characterization of `RealWeilDivisor.IsSubboundary`. -/
@[simp, grind =]
lemma isSubboundary_iff {D : RealWeilDivisor P} : D.IsSubboundary ↔ ∀ x, D x ≤ 1 := Iff.rfl

/-- An $\mathbb{R}$-Weil divisor $D$ is *reduced* when $D(x) \in \{0, 1\}$ for all $x$. -/
def IsReducedDivisor (D : RealWeilDivisor P) : Prop := ∀ x, D x = 0 ∨ D x = 1

/-- Pointwise characterization of `RealWeilDivisor.IsReducedDivisor`. -/
@[simp, grind =]
lemma isReducedDivisor_iff {D : RealWeilDivisor P} :
    D.IsReducedDivisor ↔ ∀ x, D x = 0 ∨ D x = 1 := Iff.rfl

/-- A $\mathbb{Q}$-Weil divisor embeds into a real boundary iff it is a rational boundary. -/
@[grind =]
lemma isBoundary_toRealWeilDivisor_iff {D : RatWeilDivisor P} :
    (RatWeilDivisor.toRealWeilDivisor D).IsBoundary ↔ D.IsBoundary := by
  refine forall_congr' fun x ↦ ?_
  rw [RatWeilDivisor.toRealWeilDivisor_apply, Rat.cast_nonneg]
  exact and_congr_right' (by exact_mod_cast Iff.rfl)

/-- A $\mathbb{Q}$-Weil divisor embeds into a real subboundary iff it is a rational subboundary. -/
@[grind =]
lemma isSubboundary_toRealWeilDivisor_iff {D : RatWeilDivisor P} :
    (RatWeilDivisor.toRealWeilDivisor D).IsSubboundary ↔ D.IsSubboundary := by
  refine forall_congr' fun x ↦ ?_
  rw [RatWeilDivisor.toRealWeilDivisor_apply]
  exact_mod_cast Iff.rfl

/-- A $\mathbb{Q}$-Weil divisor embeds into a real reduced divisor iff it is a rational reduced
divisor. -/
@[grind =]
lemma isReducedDivisor_toRealWeilDivisor_iff {D : RatWeilDivisor P} :
    (RatWeilDivisor.toRealWeilDivisor D).IsReducedDivisor ↔ D.IsReducedDivisor := by
  refine forall_congr' fun x ↦ ?_
  rw [RatWeilDivisor.toRealWeilDivisor_apply, Rat.cast_eq_zero]
  exact or_congr_right (by exact_mod_cast Iff.rfl)

end RealWeilDivisor

section Witnesses

/-- Non-degenerate $\mathbb{Q}$-Weil divisor $\frac{1}{2}[0]$ on $\mathbb{N}$. -/
noncomputable def natHalfSpike : RatWeilDivisor ℕ := Finsupp.single 0 (1 / 2 : ℚ)

/-- Definitional unfolding of `natHalfSpike`. -/
lemma natHalfSpike_def : natHalfSpike = Finsupp.single 0 (1 / 2 : ℚ) := by rfl

/-- Positive witness for `RatWeilDivisor.IsBoundary` on $\mathbb{N}$. -/
theorem isBoundary_natHalfSpike : RatWeilDivisor.IsBoundary natHalfSpike := fun n ↦ by
  rw [natHalfSpike_def, Finsupp.single_apply]; split_ifs <;> norm_num

/-- Negative witness for `RatWeilDivisor.IsReducedDivisor` on $\mathbb{N}$. -/
theorem not_isReducedDivisor_natHalfSpike : ¬ RatWeilDivisor.IsReducedDivisor natHalfSpike :=
  fun h ↦ by have h0 := h 0; rw [natHalfSpike_def, Finsupp.single_eq_same] at h0; norm_num at h0

/-- Positive witness for `RatWeilDivisor.IsReducedDivisor` on $\mathbb{N}$. -/
theorem isReducedDivisor_single_one :
    RatWeilDivisor.IsReducedDivisor (Finsupp.single (0 : ℕ) (1 : ℚ)) :=
  fun n ↦ by rw [Finsupp.single_apply]; split_ifs <;> simp

/-- Negative witness for `RatWeilDivisor.IsSubboundary` on $\mathbb{N}$. -/
theorem not_isSubboundary_two_smul_single :
    ¬ RatWeilDivisor.IsSubboundary (Finsupp.single (0 : ℕ) (2 : ℚ)) :=
  fun h ↦ by have h0 := h 0; rw [Finsupp.single_eq_same] at h0; norm_num at h0

/-- Concrete floor witness on $\mathbb{N}$: $\lfloor \frac{1}{2}[0] \rfloor = 0$. -/
theorem floor_natHalfSpike_eq_zero : natHalfSpike.floor = 0 := by
  apply Finsupp.ext; intro n
  rw [natHalfSpike_def, RatWeilDivisor.floor_single, Finsupp.single_apply, FunLike.coe_zero,
    Pi.zero_apply]
  split_ifs <;> norm_num

/-- Concrete round-up witness on $\mathbb{N}$: $\lceil \frac{1}{2}[0] \rceil = [0]$. -/
theorem roundUp_natHalfSpike_eq_ofPoint : natHalfSpike.roundUp = WeilDivisor.ofPoint 0 := by
  apply Finsupp.ext; intro n
  rw [natHalfSpike_def, RatWeilDivisor.roundUp_single]
  have hceil : (⌈(1 / 2 : ℚ)⌉ : ℤ) = 1 := by norm_num
  rw [hceil]
  by_cases hn : n = 0
  · subst hn
    exact (Finsupp.single_eq_same).trans (WeilDivisor.coeff_ofPoint_self 0).symm
  · exact (Finsupp.single_eq_of_ne hn).trans (WeilDivisor.coeff_ofPoint_of_ne hn).symm

end Witnesses

end

end TauCeti.AlgebraicGeometry
