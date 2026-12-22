module

public import PaperLib.AlgebraicGeometry.EllipticCurve.SemistableSzpiro

import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Conductor
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Radical.Ideal

/-!
# Oesterlé's Two-Isogeny of the Frey Curve and Semistable Szpiro Bounds

For elements $U$ and $V$ of a commutative ring $R$, the Frey–Hellegouarch curve
`TauCeti.freyCurve (-U) (-V)` has affine equation $y^2 = x^3 + (U - V) x^2 - U V x$ and order-$2$
origin point $(0, 0)$. Its degree-$2$ Vélu quotient by $\langle (0, 0) \rangle$ is the Weierstrass
curve `WeierstrassCurve.freyTwoIsogenyCurve U V` given by
$$Y^2 = X^3 - 2 (U - V) X^2 + (U + V)^2 X,$$
with rational quotient map $(x, y) \mapsto \bigl((y / x)^2,\, y (x^2 + U V) / x^2\bigr)$ and
invariants $c_4 = 16 (U^2 - 14 U V + V^2)$, $\Delta = -256 U V (U + V)^4$.

When $U = 4\alpha + 1$ and $V = 16\beta$ are coprime, the admissible change of variables
$X = 4 x' + U$, $Y = 8 y' + 4 x'$ transforms `WeierstrassCurve.freyTwoIsogenyCurve U V` into the
integral Weierstrass equation `WeierstrassCurve.freyTwoIsogenyModel α β`, whose invariants
$c_4 = U^2 - 14 U V + V^2$ and $\Delta = -U \beta (U + V)^4$ generate the unit ideal. Over
$\mathbb{Z}$, this model is therefore globally minimal and semistable at every prime, with minimal
discriminant norm $|U \beta (U + V)^4|$ and conductor norm bounded by $\mathrm{rad}(|U V (U + V)|)$.

Following Oesterlé (*Nouvelles approches du « théorème » de Fermat*, Séminaire Bourbaki 694,
Astérisque 161–162 (1988), 165–186, §§I.2–I.3) and Vélu (*Isogénies entre courbes elliptiques*, C.
R. Acad. Sci. Paris Sér. A–B 273 (1971), A238–A241; Silverman, *The Arithmetic of Elliptic Curves*,
III.4.5), we combine a two-step squaring parity reduction with
`WeierstrassCurve.SemistableSzpiroConjecture` to prove both of Oesterlé's conditional $abc$
exponents directly:
* exponent $3 / 2$ via `TauCeti.freyCurve`, and
* exponent $6 / 5$ via the degree-$2$ quotient model `WeierstrassCurve.freyTwoIsogenyModel`.

## Main declarations

* `WeierstrassCurve.freyTwoIsogenyCurve`, `WeierstrassCurve.freyTwoIsogenyModel`: the Vélu
  degree-$2$ quotient curve $Y^2 = X^3 - 2(U - V) X^2 + (U + V)^2 X$ and its integral minimal model
  at $2$ when $U = 4\alpha + 1$, $V = 16\beta$.
* `WeierstrassCurve.freyCurve_equation_zero`,
  `WeierstrassCurve.freyTwoIsogenyCurve_equation_of_freyCurve`: the kernel generator $(0, 0)$ on
  `TauCeti.freyCurve (-U) (-V)` and the explicit degree-$2$ quotient formula on affine coordinates.
* `WeierstrassCurve.smul_freyTwoIsogenyCurve_eq_freyTwoIsogenyModel`,
  `WeierstrassCurve.isCoprime_freyTwoIsogenyModel_Δ_c₄`,
  `WeierstrassCurve.isElliptic_baseChange_freyTwoIsogenyModel`,
  `WeierstrassCurve.isGlobalMinimal_baseChange_freyTwoIsogenyModel`,
  `WeierstrassCurve.isSemistable_baseChange_freyTwoIsogenyModel`,
  `WeierstrassCurve.absNorm_minimalDiscriminantIdeal_freyTwoIsogenyModel`,
  `WeierstrassCurve.absNorm_algorithmicConductor_freyTwoIsogenyModel_le`: global minimality,
  semistability, minimal discriminant norm, and conductor bound for `freyTwoIsogenyModel`.
* `WeierstrassCurve.SemistableSzpiroConjecture.abcConjectureWithExponent_three_halves`: the
  semistable Szpiro conjecture implies `TauCeti.AbcConjectureWithExponent (3 / 2)` directly via
  `TauCeti.freyCurve`.
* `WeierstrassCurve.SemistableSzpiroConjecture.abcConjectureWithExponent_six_fifths`: the
  semistable Szpiro conjecture implies `TauCeti.AbcConjectureWithExponent (6 / 5)` via
  `WeierstrassCurve.freyTwoIsogenyModel`.
* `WeierstrassCurve.instIsEllipticFreyTwoIsogenyModelZeroOne`,
  `WeierstrassCurve.isSemistable_freyTwoIsogenyModel_zero_one`,
  `WeierstrassCurve.absNorm_minimalDiscriminantIdeal_freyTwoIsogenyModel_zero_one`,
  `WeierstrassCurve.absNorm_algorithmicConductor_freyTwoIsogenyModel_zero_one`: concrete
  non-vacuity witness at $(\alpha, \beta) = (0, 1)$ with $|\Delta_{\min}| = 83521$ and $N_E = 17$.

## References

* R. Laniewski, K. Müller, *Weak Hall's conjecture, approximation gains, and continued
  fractions*, arXiv:2609.35252 (2026) (source licensed under CC0 1.0).
-/

public section

open UniqueFactorizationMonoid IsDedekindDomain TauCeti

namespace WeierstrassCurve

/-! ### Part 1: Degree-2 Vélu quotient of the Frey curve and integral model at `2` -/

section CommRing

variable {R : Type*} [CommRing R]

/-- **The Vélu degree-$2$ quotient of the Frey curve**: for $U, V \in R$, the Weierstrass curve
$Y^2 = X^3 - 2 (U - V) X^2 + (U + V)^2 X$ obtained as the quotient of
`TauCeti.freyCurve (-U) (-V)` ($y^2 = x^3 + (U - V) x^2 - U V x$) by its order-$2$ point $(0, 0)$.
-/
def freyTwoIsogenyCurve (U V : R) : WeierstrassCurve R :=
  ⟨0, -2 * (U - V), 0, (U + V) ^ 2, 0⟩

/-- Definitional unfolding of `WeierstrassCurve.freyTwoIsogenyCurve`. -/
theorem freyTwoIsogenyCurve_def (U V : R) :
    freyTwoIsogenyCurve U V = ⟨0, -2 * (U - V), 0, (U + V) ^ 2, 0⟩ := (rfl)

@[simp] theorem freyTwoIsogenyCurve_a₁ (U V : R) : (freyTwoIsogenyCurve U V).a₁ = 0 := (rfl)

@[simp]
theorem freyTwoIsogenyCurve_a₂ (U V : R) : (freyTwoIsogenyCurve U V).a₂ = -2 * (U - V) := (rfl)

@[simp] theorem freyTwoIsogenyCurve_a₃ (U V : R) : (freyTwoIsogenyCurve U V).a₃ = 0 := (rfl)

@[simp]
theorem freyTwoIsogenyCurve_a₄ (U V : R) : (freyTwoIsogenyCurve U V).a₄ = (U + V) ^ 2 := (rfl)

@[simp] theorem freyTwoIsogenyCurve_a₆ (U V : R) : (freyTwoIsogenyCurve U V).a₆ = 0 := (rfl)

/-- The invariant $c_4$ of `WeierstrassCurve.freyTwoIsogenyCurve U V` is
$16 (U^2 - 14 U V + V^2)$. -/
@[simp]
theorem freyTwoIsogenyCurve_c₄ (U V : R) :
    (freyTwoIsogenyCurve U V).c₄ = 16 * (U ^ 2 - 14 * U * V + V ^ 2) := by
  simp [c₄, b₂, b₄]
  ring

/-- The discriminant $\Delta$ of `WeierstrassCurve.freyTwoIsogenyCurve U V` is
$-256 U V (U + V)^4$. -/
@[simp]
theorem freyTwoIsogenyCurve_Δ (U V : R) :
    (freyTwoIsogenyCurve U V).Δ = -256 * U * V * (U + V) ^ 4 := by
  simp [Δ, b₂, b₄, b₆, b₈]
  ring

/-- Base change of `WeierstrassCurve.freyTwoIsogenyCurve` along a ring homomorphism. -/
@[simp]
theorem map_freyTwoIsogenyCurve {S : Type*} [CommRing S] (f : R →+* S) (U V : R) :
    (freyTwoIsogenyCurve U V).map f = freyTwoIsogenyCurve (f U) (f V) := by
  ext <;> simp [map_ofNat]

/-- The affine origin $(0, 0)$ lies on `TauCeti.freyCurve (-U) (-V)` and generates the order-$2$
kernel of the Vélu quotient map to `WeierstrassCurve.freyTwoIsogenyCurve U V`. -/
theorem freyCurve_equation_zero (U V : R) :
    (freyCurve (-U) (-V)).toAffine.Equation 0 0 := by
  rw [Affine.equation_iff]
  simp

/-- **Integral minimal model at $2$ of the Frey $2$-isogeny curve**: when $U = 4\alpha + 1$ and
$V = 16\beta$, the Weierstrass curve
$y^2 + x y = x^3 + (\alpha + 8\beta) x^2 + \beta (6 (4\alpha + 1) + 16\beta) x
+ (4\alpha + 1)\beta (4\alpha + 1 + 4\beta)$
obtained from `WeierstrassCurve.freyTwoIsogenyCurve U V` via $X = 4 x + U$, $Y = 8 y + 4 x$. -/
def freyTwoIsogenyModel (α β : R) : WeierstrassCurve R :=
  ⟨1, α + 8 * β, 0, β * (6 * (4 * α + 1) + 16 * β), (4 * α + 1) * β * (4 * α + 1 + 4 * β)⟩

/-- Definitional unfolding of `WeierstrassCurve.freyTwoIsogenyModel`. -/
theorem freyTwoIsogenyModel_def (α β : R) :
    freyTwoIsogenyModel α β =
      ⟨1, α + 8 * β, 0, β * (6 * (4 * α + 1) + 16 * β),
        (4 * α + 1) * β * (4 * α + 1 + 4 * β)⟩ := (rfl)

@[simp] theorem freyTwoIsogenyModel_a₁ (α β : R) : (freyTwoIsogenyModel α β).a₁ = 1 := (rfl)

@[simp]
theorem freyTwoIsogenyModel_a₂ (α β : R) : (freyTwoIsogenyModel α β).a₂ = α + 8 * β := (rfl)

@[simp] theorem freyTwoIsogenyModel_a₃ (α β : R) : (freyTwoIsogenyModel α β).a₃ = 0 := (rfl)

@[simp]
theorem freyTwoIsogenyModel_a₄ (α β : R) :
    (freyTwoIsogenyModel α β).a₄ = β * (6 * (4 * α + 1) + 16 * β) := (rfl)

@[simp]
theorem freyTwoIsogenyModel_a₆ (α β : R) :
    (freyTwoIsogenyModel α β).a₆ = (4 * α + 1) * β * (4 * α + 1 + 4 * β) := (rfl)

/-- The invariant $c_4$ of `WeierstrassCurve.freyTwoIsogenyModel α β` is
$U^2 - 14 U V + V^2$ with $U = 4\alpha + 1$ and $V = 16\beta$. -/
@[simp]
theorem freyTwoIsogenyModel_c₄ (α β : R) :
    (freyTwoIsogenyModel α β).c₄ =
      (4 * α + 1) ^ 2 - 14 * (4 * α + 1) * (16 * β) + (16 * β) ^ 2 := by
  simp [c₄, b₂, b₄]
  ring

/-- The discriminant $\Delta$ of `WeierstrassCurve.freyTwoIsogenyModel α β` is
$-(4\alpha + 1)\beta(4\alpha + 1 + 16\beta)^4$. -/
@[simp]
theorem freyTwoIsogenyModel_Δ (α β : R) :
    (freyTwoIsogenyModel α β).Δ = -((4 * α + 1) * β * (4 * α + 1 + 16 * β) ^ 4) := by
  simp [Δ, b₂, b₄, b₆, b₈]
  ring

/-- Base change of `WeierstrassCurve.freyTwoIsogenyModel` along a ring homomorphism. -/
@[simp]
theorem map_freyTwoIsogenyModel {S : Type*} [CommRing S] (f : R →+* S) (α β : R) :
    (freyTwoIsogenyModel α β).map f = freyTwoIsogenyModel (f α) (f β) := by
  ext <;> simp [map_ofNat]

/-- **Coprimality of $\Delta$ and $c_4$ for `WeierstrassCurve.freyTwoIsogenyModel`**: whenever
$4\alpha + 1$ and $16\beta$ are coprime in $R$, the invariants $\Delta$ and $c_4$ of
`freyTwoIsogenyModel α β` are coprime in $R$. -/
theorem isCoprime_freyTwoIsogenyModel_Δ_c₄ {α β : R} (h : IsCoprime (4 * α + 1) (16 * β)) :
    IsCoprime (freyTwoIsogenyModel α β).Δ (freyTwoIsogenyModel α β).c₄ := by
  set U : R := 4 * α + 1
  set V : R := 16 * β
  set C₄ : R := U ^ 2 - 14 * U * V + V ^ 2
  rw [freyTwoIsogenyModel_Δ, freyTwoIsogenyModel_c₄,
    show (4 * α + 1) ^ 2 - 14 * (4 * α + 1) * (16 * β) + (16 * β) ^ 2 = C₄ from rfl,
    show -((4 * α + 1) * β * (4 * α + 1 + 16 * β) ^ 4) = -(U * β * (U + V) ^ 4) from rfl,
    IsCoprime.neg_left_iff]
  have hUC₄ : IsCoprime U C₄ := by
    rw [show C₄ = V ^ 2 + U * (U - 14 * V) by simp [C₄]; ring]
    exact h.pow_right.add_mul_left_right (U - 14 * V)
  have hβU : IsCoprime β U :=
    (show IsCoprime U (16 * β) from h).of_mul_right_right.symm
  have hβC₄ : IsCoprime β C₄ := by
    rw [show C₄ = U ^ 2 + β * (256 * β - 224 * U) by simp [C₄, V]; ring]
    exact hβU.pow_right.add_mul_left_right (256 * β - 224 * U)
  have hUV2 : IsCoprime (U + V) (2 : R) :=
    ⟨1, -2 * (α + 4 * β), by simp [U, V]; ring⟩
  have hUV16 : IsCoprime (U + V) (-16 : R) := by
    rw [IsCoprime.neg_right_iff, show (16 : R) = 2 ^ 4 by norm_num]
    exact hUV2.pow_right
  have hUVU : IsCoprime (U + V) U := by
    simpa [add_comm] using h.symm.add_mul_right_left 1
  have hUVV : IsCoprime (U + V) V := by
    simpa using h.add_mul_right_left 1
  have hUVC₄ : IsCoprime (U + V) C₄ := by
    rw [show C₄ = -16 * U * V + (U + V) * (U + V) by simp [C₄]; ring]
    exact ((hUV16.mul_right hUVU).mul_right hUVV).add_mul_left_right (U + V)
  exact (hUC₄.mul_left hβC₄).mul_left hUVC₄.pow_left

end CommRing

section Field

variable {F : Type*} [Field F]

/-- **Explicit Vélu degree-$2$ quotient map on affine coordinates**: over any field $F$, every
affine point $(x, y)$ on `TauCeti.freyCurve (-U) (-V)` with $x \ne 0$ maps via
$(x, y) \mapsto \bigl((y / x)^2,\, y (x^2 + U V) / x^2\bigr)$ to an affine point on
`WeierstrassCurve.freyTwoIsogenyCurve U V`. -/
theorem freyTwoIsogenyCurve_equation_of_freyCurve {U V x y : F} (hx : x ≠ 0)
    (heq : (freyCurve (-U) (-V)).toAffine.Equation x y) :
    (freyTwoIsogenyCurve U V).toAffine.Equation ((y / x) ^ 2) (y * (x ^ 2 + U * V) / x ^ 2) := by
  rw [Affine.equation_iff] at heq ⊢
  simp only [freyCurve_a₁, freyCurve_a₂, freyCurve_a₃, freyCurve_a₄, freyCurve_a₆,
    freyTwoIsogenyCurve_a₁, freyTwoIsogenyCurve_a₂, freyTwoIsogenyCurve_a₃,
    freyTwoIsogenyCurve_a₄, freyTwoIsogenyCurve_a₆] at heq ⊢
  have hy : y ^ 2 = x ^ 3 + (U - V) * x ^ 2 - U * V * x := by linear_combination heq
  rw [div_pow, div_pow, mul_pow, hy]
  field_simp
  ring

/-- **Admissible coordinate change at $2$**: over any field $F$ with $2 \ne 0$, the substitution
$X = 4 x' + (4\alpha + 1)$, $Y = 8 y' + 4 x'$ carries
`WeierstrassCurve.freyTwoIsogenyCurve (4 * α + 1) (16 * β)` to
`WeierstrassCurve.freyTwoIsogenyModel α β`. -/
theorem smul_freyTwoIsogenyCurve_eq_freyTwoIsogenyModel (h2 : (2 : F) ≠ 0) (α β : F) :
    (⟨Units.mk0 2 h2, 4 * α + 1, 1, 0⟩ : VariableChange F) •
        freyTwoIsogenyCurve (4 * α + 1) (16 * β) =
      freyTwoIsogenyModel α β := by
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆] <;> field_simp <;> ring

end Field

section DedekindAndInt

/-- Over $\mathbb{Q}$, the base change of `WeierstrassCurve.freyTwoIsogenyModel α β`
($\alpha, \beta \in \mathbb{Z}$) is elliptic whenever
$(4\alpha + 1)\beta(4\alpha + 1 + 16\beta) \ne 0$. -/
theorem isElliptic_baseChange_freyTwoIsogenyModel {α β : ℤ}
    (h : (4 * α + 1) * β * (4 * α + 1 + 16 * β) ≠ 0) :
    ((freyTwoIsogenyModel α β).baseChange ℚ).IsElliptic := by
  rw [isElliptic_iff, baseChange, map_Δ, freyTwoIsogenyModel_Δ, algebraMap_int_eq, eq_intCast,
    isUnit_iff_ne_zero, ne_eq, Int.cast_eq_zero, neg_eq_zero]
  have h1 : (4 * α + 1) * β ≠ 0 := left_ne_zero_of_mul h
  have h2 : 4 * α + 1 + 16 * β ≠ 0 := right_ne_zero_of_mul h
  exact mul_ne_zero h1 (pow_ne_zero 4 h2)

/-- Over a Dedekind domain $O$ with fraction field $F$, `WeierstrassCurve.freyTwoIsogenyModel α β`
is globally minimal when $4\alpha + 1$ and $16\beta$ are coprime and its base change to $F$ is
elliptic. -/
theorem isGlobalMinimal_baseChange_freyTwoIsogenyModel {O : Type*} [CommRing O]
    [IsDedekindDomain O] {F : Type*} [Field F] [Algebra O F] [IsFractionRing O F] {α β : O}
    [((freyTwoIsogenyModel α β).baseChange F).IsElliptic] (h : IsCoprime (4 * α + 1) (16 * β)) :
    IsGlobalMinimal O ((freyTwoIsogenyModel α β).baseChange F) :=
  isGlobalMinimal_baseChange_of_isCoprime _ (isCoprime_freyTwoIsogenyModel_Δ_c₄ h)

/-- Over a Dedekind domain $O$ with fraction field $F$, `WeierstrassCurve.freyTwoIsogenyModel α β`
is semistable when $4\alpha + 1$ and $16\beta$ are coprime and its base change to $F$ is elliptic.
-/
theorem isSemistable_baseChange_freyTwoIsogenyModel {O : Type*} [CommRing O]
    [IsDedekindDomain O] {F : Type*} [Field F] [Algebra O F] [IsFractionRing O F] {α β : O}
    [((freyTwoIsogenyModel α β).baseChange F).IsElliptic] (h : IsCoprime (4 * α + 1) (16 * β)) :
    IsSemistable O ((freyTwoIsogenyModel α β).baseChange F) :=
  isSemistable_baseChange_of_isCoprime _ (isCoprime_freyTwoIsogenyModel_Δ_c₄ h)

/-- **Minimal discriminant norm of `WeierstrassCurve.freyTwoIsogenyModel` over $\mathbb{Z}$**: for
$\alpha, \beta \in \mathbb{Z}$ with $4\alpha + 1$ and $16\beta$ coprime and elliptic base change to
$\mathbb{Q}$, $|\Delta_{\min}| = |(4\alpha + 1)\beta(4\alpha + 1 + 16\beta)^4|$. -/
theorem absNorm_minimalDiscriminantIdeal_freyTwoIsogenyModel {α β : ℤ}
    [((freyTwoIsogenyModel α β).baseChange ℚ).IsElliptic] (h : IsCoprime (4 * α + 1) (16 * β)) :
    Ideal.absNorm (minimalDiscriminantIdeal ℤ ((freyTwoIsogenyModel α β).baseChange ℚ)) =
      ((4 * α + 1) * β * (4 * α + 1 + 16 * β) ^ 4).natAbs := by
  have hmin : minimalDiscriminantIdeal ℤ ((freyTwoIsogenyModel α β).baseChange ℚ) =
      Ideal.span {(freyTwoIsogenyModel α β).Δ} :=
    minimalDiscriminantIdeal_eq_span_of_isGlobalMinimal
      (isGlobalMinimal_baseChange_freyTwoIsogenyModel h)
      (by rw [baseChange, map_Δ, algebraMap_int_eq, eq_intCast])
  rw [hmin, Int.absNorm_span_singleton, freyTwoIsogenyModel_Δ, Int.natAbs_neg]

/-- **Conductor norm bound for `WeierstrassCurve.freyTwoIsogenyModel` over $\mathbb{Z}$**: for
$\alpha, \beta \in \mathbb{Z}$ with $4\alpha + 1$ and $16\beta$ coprime and elliptic base change to
$\mathbb{Q}$, $N_E \le \mathrm{rad}\bigl(|(4\alpha + 1)(16\beta)(4\alpha + 1 + 16\beta)|\bigr)$. -/
theorem absNorm_algorithmicConductor_freyTwoIsogenyModel_le {α β : ℤ}
    [((freyTwoIsogenyModel α β).baseChange ℚ).IsElliptic]
    (h : IsCoprime (4 * α + 1) (16 * β)) :
    Ideal.absNorm (algorithmicConductor ℤ ((freyTwoIsogenyModel α β).baseChange ℚ)) ≤
      radical ((4 * α + 1) * (16 * β) * (4 * α + 1 + 16 * β)).natAbs := by
  rw [absNorm_algorithmicConductor_eq_radical (isSemistable_baseChange_freyTwoIsogenyModel h),
    absNorm_minimalDiscriminantIdeal_freyTwoIsogenyModel h]
  have hΔ0 : (freyTwoIsogenyModel α β).Δ ≠ 0 := by
    have hU := ((freyTwoIsogenyModel α β).baseChange ℚ).isUnit_Δ.ne_zero
    rw [baseChange, map_Δ, algebraMap_int_eq, eq_intCast, ne_eq, Int.cast_eq_zero] at hU
    exact hU
  rw [freyTwoIsogenyModel_Δ, neg_ne_zero] at hΔ0
  have hM0 : ((4 * α + 1) * (16 * β) * (4 * α + 1 + 16 * β)).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    intro h0
    apply hΔ0
    have h1 : (4 * α + 1) * β = 0 ∨ 4 * α + 1 + 16 * β = 0 := by
      rcases mul_eq_zero.1 h0 with hab | hc
      · rcases mul_eq_zero.1 hab with ha | hb
        · exact Or.inl (by rw [ha, zero_mul])
        · have hb' : β = 0 := by omega
          exact Or.inl (by rw [hb', mul_zero])
      · exact Or.inr hc
    rcases h1 with h1 | h1
    · rw [h1, zero_mul]
    · rw [h1, zero_pow (by norm_num), mul_zero]
  set M := ((4 * α + 1) * (16 * β) * (4 * α + 1 + 16 * β)).natAbs
  have hdvd : (4 * α + 1) * β * (4 * α + 1 + 16 * β) ^ 4 ∣
      ((4 * α + 1) * (16 * β) * (4 * α + 1 + 16 * β)) ^ 4 :=
    ⟨16 ^ 4 * (4 * α + 1) ^ 3 * β ^ 3, by ring⟩
  refine Nat.le_of_dvd (Nat.radical_pos M) ?_
  rw [← radical_pow M (by norm_num : 4 ≠ 0)]
  refine radical_dvd_radical ?_ (pow_ne_zero 4 hM0)
  simpa [M, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hdvd

end DedekindAndInt

/-! ### Part 2: Two-step parity-raising reduction and Oesterlé's $abc$ exponents -/

/-- Signed permutation of a positive coprime triple $a + b = c$ placing the unique even entry in
the middle while keeping $c \le 2 w$ and $c \le 2 |u v|$. -/
private theorem exists_signed_even_triple {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (habc : a + b = c) :
    ∃ u v w : ℤ, u + v = w ∧ IsCoprime u v ∧ Odd u ∧ 2 ∣ v ∧
      1 ≤ |u| ∧ 2 ≤ |v| ∧ 1 ≤ w ∧
      (c : ℤ) ≤ 2 * w ∧ (c : ℤ) ≤ 2 * |u * v| ∧ |u| ≤ c ∧ |v| ≤ c ∧ w ≤ c ∧
      (u * v * w).natAbs = a * b * c := by
  have hab_int : IsCoprime (a : ℤ) (b : ℤ) := hab.isCoprime
  have habs (n : ℕ) : |(n : ℤ)| = (n : ℤ) := abs_of_nonneg (Nat.cast_nonneg n)
  have habs_neg (n : ℕ) : |-(n : ℤ)| = (n : ℤ) := by rw [abs_neg, habs]
  have hodd_of_coprime {x y : ℤ} (hxy : IsCoprime x y) (hy : 2 ∣ y) : Odd x := by
    refine Int.not_even_iff_odd.1 fun hx ↦ ?_
    exact absurd (Int.isUnit_iff.1 (hxy.isUnit_of_dvd' (even_iff_two_dvd.1 hx) hy)) (by decide)
  by_cases hb2 : (2 : ℤ) ∣ (b : ℤ)
  · refine ⟨a, b, c, by exact_mod_cast habc, hab_int, hodd_of_coprime hab_int hb2, hb2, ?_⟩
    have hb_ge2 : 2 ≤ b := Nat.le_of_dvd hb (by exact_mod_cast hb2)
    simp only [abs_mul, habs]
    refine ⟨by omega, by omega, by omega, by omega, by nlinarith, by omega, by omega, by omega, ?_⟩
    rw [← Nat.cast_mul, ← Nat.cast_mul, Int.natAbs_natCast]
  by_cases ha2 : (2 : ℤ) ∣ (a : ℤ)
  · refine ⟨b, a, c, by omega, hab_int.symm, hodd_of_coprime hab_int.symm ha2, ha2, ?_⟩
    have ha_ge2 : 2 ≤ a := Nat.le_of_dvd ha (by exact_mod_cast ha2)
    simp only [abs_mul, habs]
    refine ⟨by omega, by omega, by omega, by omega, by nlinarith, by omega, by omega, by omega, ?_⟩
    rw [show (b : ℤ) * a * c = (a : ℤ) * b * c by ring, ← Nat.cast_mul, ← Nat.cast_mul,
      Int.natAbs_natCast]
  have ha_odd : Odd (a : ℤ) := Int.not_even_iff_odd.1 (even_iff_two_dvd.not.2 ha2)
  have hb_odd : Odd (b : ℤ) := Int.not_even_iff_odd.1 (even_iff_two_dvd.not.2 hb2)
  have hc2 : (2 : ℤ) ∣ (c : ℤ) := by
    rw [show (c : ℤ) = a + b by exact_mod_cast habc.symm]
    exact even_iff_two_dvd.1 (ha_odd.add_odd hb_odd)
  by_cases hle : a ≤ b
  · have hcop : IsCoprime (-(a : ℤ)) (c : ℤ) := by
      rw [IsCoprime.neg_left_iff, show (c : ℤ) = b + a * 1 by omega]
      exact hab_int.add_mul_left_right 1
    refine ⟨-a, c, b, by omega, hcop, ha_odd.neg, hc2, ?_⟩
    simp only [abs_mul, habs, habs_neg]
    refine ⟨by omega, by omega, by omega, by omega, by nlinarith, by omega, by omega, by omega, ?_⟩
    rw [show -(a : ℤ) * c * b = -((a : ℤ) * b * c) by ring, Int.natAbs_neg, ← Nat.cast_mul,
      ← Nat.cast_mul, Int.natAbs_natCast]
  · have hcop : IsCoprime (-(b : ℤ)) (c : ℤ) := by
      rw [IsCoprime.neg_left_iff, show (c : ℤ) = a + b * 1 by omega]
      exact hab_int.symm.add_mul_left_right 1
    refine ⟨-b, c, a, by omega, hcop, hb_odd.neg, hc2, ?_⟩
    simp only [abs_mul, habs, habs_neg]
    refine ⟨by omega, by omega, by omega, by omega, by nlinarith, by omega, by omega, by omega, ?_⟩
    rw [show -(b : ℤ) * c * a = -((a : ℤ) * b * c) by ring, Int.natAbs_neg, ← Nat.cast_mul,
      ← Nat.cast_mul, Int.natAbs_natCast]

/-- One step of the squaring identity $(x - y)^2 + 4 x y = (x + y)^2$ preserves coprimality when
$x$ is odd and $y$ is even. -/
private theorem isCoprime_sq_sub_four_mul {x y : ℤ} (hxy : IsCoprime x y) (hx : Odd x)
    (hy : 2 ∣ y) : IsCoprime ((x - y) ^ 2) (4 * x * y) := by
  have hdiff_odd : Odd (x - y) := hx.sub_even (even_iff_two_dvd.2 hy)
  obtain ⟨k, hk⟩ := hdiff_odd
  have h2 : IsCoprime (x - y) (2 : ℤ) := ⟨1, -k, by rw [hk]; ring⟩
  have h4 : IsCoprime (x - y) (4 : ℤ) := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact h2.pow_right
  have hx' : IsCoprime (x - y) x := by
    rw [show x - y = -y + 1 * x by ring]
    exact hxy.symm.neg_left.add_mul_right_left 1
  have hy' : IsCoprime (x - y) y := by
    rw [show x - y = x + -1 * y by ring]
    exact hxy.add_mul_right_left (-1)
  exact ((h4.mul_right hx').mul_right hy').pow_left

/-- **Two-step parity-raising package** (Oesterlé): from positive coprime $a + b = c$, produces
$u, v, w, d_1, d_2, \alpha \in \mathbb{Z}$ with $4\alpha + 1 = d_2^2$, $\beta = (u - v)^2 u v$,
$32 \mid 16\beta$, $\gcd(4\alpha + 1, 16\beta) = 1$, $(4\alpha + 1) + 16\beta = w^4$, archimedean
bounds, and $\mathrm{rad}(|u_2 v_2 w_2|) \le |d_2| \, |d_1| \, \mathrm{rad}(a b c)$. -/
private theorem exists_two_step_parity_raising {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (habc : a + b = c) :
    ∃ u v w d₁ d₂ α : ℤ,
      let β : ℤ := (u - v) ^ 2 * u * v
      let u₂ : ℤ := 4 * α + 1
      let v₂ : ℤ := 16 * β
      let w₂ : ℤ := w ^ 4
      d₁ = u - v ∧ u₂ = d₂ ^ 2 ∧ u₂ + v₂ = w₂ ∧ IsCoprime u₂ v₂ ∧ 32 ∣ v₂ ∧
      1 ≤ |d₁| ∧ |d₁| ≤ 2 * (c : ℤ) ∧ 1 ≤ |d₂| ∧ |d₂| ≤ 8 * (c : ℤ) ^ 2 ∧
      1 ≤ w ∧ (c : ℤ) ≤ 2 * w ∧ (c : ℤ) ≤ 2 * |u * v| ∧ u₂ * β * w₂ ≠ 0 ∧
      radical (u₂ * v₂ * w₂).natAbs ≤ d₂.natAbs * d₁.natAbs * radical (a * b * c) := by
  obtain ⟨u, v, w, huw, huv, hu_odd, hv2, hu1, hv_ge2, hw1, hcw, hcuv, huc, hvc, -, huvw⟩ :=
    exists_signed_even_triple ha hb hab habc
  set d₁ : ℤ := u - v
  set u₁ : ℤ := d₁ ^ 2
  set v₁ : ℤ := 4 * u * v
  set d₂ : ℤ := u₁ - v₁
  set u₂ : ℤ := d₂ ^ 2
  set β : ℤ := d₁ ^ 2 * u * v
  set v₂ : ℤ := 16 * β
  set w₂ : ℤ := w ^ 4
  have hd₁_odd : Odd d₁ := hu_odd.sub_even (even_iff_two_dvd.2 hv2)
  have hd₁0 : d₁ ≠ 0 := by obtain ⟨k₁, hk₁⟩ := hd₁_odd; omega
  have hd₁_abs1 : 1 ≤ |d₁| := Int.one_le_abs hd₁0
  have hd₁_le : |d₁| ≤ 2 * (c : ℤ) := by have := abs_sub u v; linarith
  have hu₁_odd : Odd u₁ := hd₁_odd.pow
  have hu₁v₁_cop : IsCoprime u₁ v₁ := isCoprime_sq_sub_four_mul huv hu_odd hv2
  obtain ⟨v₀, hv₀⟩ := hv2
  have hv₁_even : (2 : ℤ) ∣ v₁ := ⟨2 * u * v, by simp only [v₁]; ring⟩
  have hd₂_odd : Odd d₂ := hu₁_odd.sub_even (even_iff_two_dvd.2 hv₁_even)
  obtain ⟨k, hk⟩ := hd₂_odd
  have hd₂0 : d₂ ≠ 0 := by omega
  have hd₂_abs1 : 1 ≤ |d₂| := Int.one_le_abs hd₂0
  set α : ℤ := k * (k + 1)
  have hu₂_eq : 4 * α + 1 = u₂ := by simp only [u₂, α, hk]; ring
  have hv₂_eq : v₂ = 4 * u₁ * v₁ := by simp only [v₂, β, u₁, v₁]; ring
  have hu₁_le : u₁ ≤ 4 * (c : ℤ) ^ 2 := by
    calc u₁ = |d₁| ^ 2 := (sq_abs d₁).symm
      _ ≤ (2 * (c : ℤ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg d₁) hd₁_le 2
      _ = 4 * (c : ℤ) ^ 2 := by ring
  have hv₁_le : |v₁| ≤ 4 * (c : ℤ) ^ 2 := by
    have huv_le : |u| * |v| ≤ (c : ℤ) * (c : ℤ) :=
      mul_le_mul huc hvc (abs_nonneg _) (Nat.cast_nonneg c)
    calc |v₁| = 4 * (|u| * |v|) := by simp only [v₁, abs_mul, mul_assoc]; norm_num
      _ ≤ 4 * ((c : ℤ) * (c : ℤ)) := by linarith
      _ = 4 * (c : ℤ) ^ 2 := by ring
  have hd₂_le : |d₂| ≤ 8 * (c : ℤ) ^ 2 := by
    have htri := abs_sub u₁ v₁
    have hu₁_abs : |u₁| = u₁ := abs_of_nonneg (sq_nonneg d₁)
    linarith
  have hsum : (4 * α + 1) + v₂ = w₂ := by
    rw [hu₂_eq, hv₂_eq]; simp only [u₂, d₂, u₁, v₁, d₁, w₂, ← huw]; ring
  have hcop₂ : IsCoprime (4 * α + 1) v₂ := by
    rw [hu₂_eq, hv₂_eq]
    exact isCoprime_sq_sub_four_mul hu₁v₁_cop hu₁_odd hv₁_even
  have h32 : (32 : ℤ) ∣ v₂ := ⟨d₁ ^ 2 * u * v₀, by simp only [v₂, β, hv₀]; ring⟩
  have hne : (4 * α + 1) * β * w₂ ≠ 0 := by
    rw [hu₂_eq]
    have hu0 : u ≠ 0 := abs_pos.1 (by linarith)
    have hv0 : v ≠ 0 := abs_pos.1 (by linarith)
    have hw0 : w ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd₂0)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd₁0) hu0) hv0)) (pow_ne_zero 4 hw0)
  have hrad : radical ((4 * α + 1) * v₂ * w₂).natAbs ≤
      d₂.natAbs * d₁.natAbs * radical (a * b * c) := by
    rw [hu₂_eq]
    have hdvd_int : u₂ * v₂ * w₂ ∣ (d₂ * d₁ * (u * v * w)) ^ 5 :=
      ⟨d₂ ^ 3 * d₁ ^ 3 * u ^ 4 * v₀ ^ 4 * w, by simp only [u₂, v₂, β, w₂, hv₀]; ring⟩
    have hdvd_nat : (u₂ * v₂ * w₂).natAbs ∣ (d₂.natAbs * d₁.natAbs * (a * b * c)) ^ 5 := by
      have h1 := Int.natAbs_dvd_natAbs.2 hdvd_int
      rwa [Int.natAbs_pow, Int.natAbs_mul (d₂ * d₁), Int.natAbs_mul d₂ d₁, huvw] at h1
    set M : ℕ := d₂.natAbs * d₁.natAbs * (a * b * c)
    have hd₂_nat : 0 < d₂.natAbs := Int.natAbs_pos.2 hd₂0
    have hd₁_nat : 0 < d₁.natAbs := Int.natAbs_pos.2 hd₁0
    have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) (by omega)
    have hM_pos : 0 < M := mul_pos (mul_pos hd₂_nat hd₁_nat) habc_pos
    have hrad_M : radical (u₂ * v₂ * w₂).natAbs ∣ radical M := by
      rw [← radical_pow M (by norm_num : 5 ≠ 0)]
      exact radical_dvd_radical hdvd_nat (pow_ne_zero 5 hM_pos.ne')
    have hrad_split : radical M ∣ d₂.natAbs * d₁.natAbs * radical (a * b * c) :=
      radical_mul_dvd.trans (mul_dvd_mul
        (radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self radical_dvd_self)) dvd_rfl)
    exact Nat.le_of_dvd (mul_pos (mul_pos hd₂_nat hd₁_nat) (Nat.radical_pos _))
      (hrad_M.trans hrad_split)
  exact ⟨u, v, w, d₁, d₂, α, rfl, hu₂_eq, hsum, hcop₂, h32, hd₁_abs1, hd₁_le, hd₂_abs1, hd₂_le,
    hw1, hcw, hcuv, hne, hrad⟩

/-- Real-exponent cancellation and root extraction for Oesterlé's Szpiro-to-$abc$ bounds. -/
private theorem natCast_le_of_archimedean_szpiro {c R_nat : ℕ} {d₁ d₂ uv w : ℤ} {p q m : ℕ}
    {C δ s κ ε : ℝ} (hc : 0 < c) (hR : 0 < R_nat)
    (hd₁1 : 1 ≤ |d₁|) (hd₁c : |d₁| ≤ 2 * (c : ℤ))
    (hd₂1 : 1 ≤ |d₂|) (hd₂c : |d₂| ≤ 8 * (c : ℤ) ^ 2)
    (hcw : (c : ℤ) ≤ 2 * w) (hcuv : (c : ℤ) ≤ 2 * |uv|)
    (hp : p ≤ 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 < C)
    (hs_eq : s = (q + m : ℝ) - (18 - 3 * (p : ℝ) + 3 * δ)) (hs_pos : 0 < s)
    (hexp : (6 + δ) / s ≤ κ + ε)
    (hSz : |(d₂ : ℝ)| ^ p * |(d₁ : ℝ)| ^ p * |(uv : ℝ)| ^ q * (w : ℝ) ^ m ≤
      C * (|(d₂ : ℝ)| * |(d₁ : ℝ)| * (R_nat : ℝ)) ^ (6 + δ)) :
    (c : ℝ) ≤ (2 ^ (q + m) * 16 ^ (7 - p) * C) ^ s⁻¹ * (R_nat : ℝ) ^ (κ + ε) := by
  have hcr_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.2 hc
  have hR1 : (1 : ℝ) ≤ (R_nat : ℝ) := Nat.one_le_cast.2 hR
  have hR0 : (0 : ℝ) ≤ (R_nat : ℝ) := by linarith
  have hX₁_pos : (0 : ℝ) < |(d₁ : ℝ)| := by
    have h1 := (Int.cast_le (R := ℝ)).2 hd₁1
    simp only [Int.cast_one, Int.cast_abs] at h1
    linarith
  have hX₂_pos : (0 : ℝ) < |(d₂ : ℝ)| := by
    have h1 := (Int.cast_le (R := ℝ)).2 hd₂1
    simp only [Int.cast_one, Int.cast_abs] at h1
    linarith
  have hX₁_ub : |(d₁ : ℝ)| ≤ 2 * (c : ℝ) := by
    simpa [Int.cast_abs] using (Int.cast_le (R := ℝ)).2 hd₁c
  have hX₂_ub : |(d₂ : ℝ)| ≤ 8 * (c : ℝ) ^ 2 := by
    simpa [Int.cast_abs] using (Int.cast_le (R := ℝ)).2 hd₂c
  have hcW : (c : ℝ) / 2 ≤ (w : ℝ) := by
    have h1 := (Int.cast_le (R := ℝ)).2 hcw
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h1
    linarith
  have hcP : (c : ℝ) / 2 ≤ |(uv : ℝ)| := by
    have h1 := (Int.cast_le (R := ℝ)).2 hcuv
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_abs, Int.cast_natCast] at h1
    linarith
  set e : ℝ := 6 - (p : ℝ) + δ
  have hp_real : (p : ℝ) ≤ 4 := Nat.cast_le.2 hp
  have he0 : 0 ≤ e := by simp only [e]; linarith
  have he_ub : e ≤ ((7 - p : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : p ≤ 7)]
    simp only [e, Nat.cast_ofNat]
    linarith
  have hcancel : |(uv : ℝ)| ^ q * (w : ℝ) ^ m ≤
      C * (|(d₂ : ℝ)| * |(d₁ : ℝ)|) ^ e * (R_nat : ℝ) ^ (6 + δ) := by
    have hsplit : (|(d₂ : ℝ)| * |(d₁ : ℝ)| * (R_nat : ℝ)) ^ (6 + δ) =
        (|(d₂ : ℝ)| ^ p * |(d₁ : ℝ)| ^ p) *
          ((|(d₂ : ℝ)| * |(d₁ : ℝ)|) ^ e * (R_nat : ℝ) ^ (6 + δ)) := by
      rw [Real.mul_rpow (mul_nonneg hX₂_pos.le hX₁_pos.le) hR0,
        show (6 + δ : ℝ) = (p : ℝ) + e by simp only [e]; ring,
        Real.rpow_add (mul_pos hX₂_pos hX₁_pos), Real.rpow_natCast, mul_pow]
      ring
    rw [hsplit] at hSz
    have hpos_p : 0 < |(d₂ : ℝ)| ^ p * |(d₁ : ℝ)| ^ p := by positivity
    have hSz' : (|(uv : ℝ)| ^ q * (w : ℝ) ^ m) * (|(d₂ : ℝ)| ^ p * |(d₁ : ℝ)| ^ p) ≤
        (C * (|(d₂ : ℝ)| * |(d₁ : ℝ)|) ^ e * (R_nat : ℝ) ^ (6 + δ)) *
          (|(d₂ : ℝ)| ^ p * |(d₁ : ℝ)| ^ p) := by linarith
    exact le_of_mul_le_mul_right hSz' hpos_p
  have hprod_ub : (|(d₂ : ℝ)| * |(d₁ : ℝ)|) ^ e ≤ 16 ^ (7 - p) * (c : ℝ) ^ (3 * e) := by
    have hmul_ub : |(d₂ : ℝ)| * |(d₁ : ℝ)| ≤ 16 * (c : ℝ) ^ 3 := by
      calc |(d₂ : ℝ)| * |(d₁ : ℝ)| ≤ (8 * (c : ℝ) ^ 2) * (2 * (c : ℝ)) :=
            mul_le_mul hX₂_ub hX₁_ub hX₁_pos.le (by positivity)
        _ = 16 * (c : ℝ) ^ 3 := by ring
    calc (|(d₂ : ℝ)| * |(d₁ : ℝ)|) ^ e ≤ (16 * (c : ℝ) ^ (3 : ℕ)) ^ e :=
          Real.rpow_le_rpow (by positivity) hmul_ub he0
      _ = (16 : ℝ) ^ e * ((c : ℝ) ^ (3 : ℕ)) ^ e := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ (16 : ℝ) ^ ((7 - p : ℕ) : ℝ) * (c : ℝ) ^ (3 * e) := by
          rw [← Real.rpow_natCast (c : ℝ) 3, ← Real.rpow_mul hcr_pos.le, Nat.cast_ofNat]
          gcongr
          norm_num
      _ = 16 ^ (7 - p) * (c : ℝ) ^ (3 * e) := by rw [Real.rpow_natCast]
  have hlhs : (c : ℝ) ^ (q + m) / 2 ^ (q + m) ≤ |(uv : ℝ)| ^ q * (w : ℝ) ^ m := by
    have h1 : ((c : ℝ) / 2) ^ q ≤ |(uv : ℝ)| ^ q := pow_le_pow_left₀ (by positivity) hcP q
    have h2 : ((c : ℝ) / 2) ^ m ≤ (w : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hcW m
    calc (c : ℝ) ^ (q + m) / 2 ^ (q + m) = ((c : ℝ) / 2) ^ (q + m) := (div_pow _ _ _).symm
      _ = ((c : ℝ) / 2) ^ q * ((c : ℝ) / 2) ^ m := pow_add _ q m
      _ ≤ |(uv : ℝ)| ^ q * (w : ℝ) ^ m := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hrhs : C * (|(d₂ : ℝ)| * |(d₁ : ℝ)|) ^ e * (R_nat : ℝ) ^ (6 + δ) ≤
      16 ^ (7 - p) * C * (c : ℝ) ^ (3 * e) * (R_nat : ℝ) ^ (6 + δ) := by
    calc C * (|(d₂ : ℝ)| * |(d₁ : ℝ)|) ^ e * (R_nat : ℝ) ^ (6 + δ)
        ≤ C * (16 ^ (7 - p) * (c : ℝ) ^ (3 * e)) * (R_nat : ℝ) ^ (6 + δ) := by gcongr
      _ = 16 ^ (7 - p) * C * (c : ℝ) ^ (3 * e) * (R_nat : ℝ) ^ (6 + δ) := by ring
  set K : ℝ := 2 ^ (q + m) * 16 ^ (7 - p) * C
  have hK0 : 0 ≤ K := by positivity
  have hcs_mul : (c : ℝ) ^ (s + 3 * e) ≤ K * (c : ℝ) ^ (3 * e) * (R_nat : ℝ) ^ (6 + δ) := by
    have hqm : s + 3 * e = ((q + m : ℕ) : ℝ) := by
      rw [hs_eq, Nat.cast_add]; simp only [e]; ring
    rw [hqm, Real.rpow_natCast]
    have hcomb := hlhs.trans (hcancel.trans hrhs)
    have h2pos : (0 : ℝ) < 2 ^ (q + m) := by positivity
    have hmul := (div_le_iff₀ h2pos).1 hcomb
    calc (c : ℝ) ^ (q + m)
        ≤ 16 ^ (7 - p) * C * (c : ℝ) ^ (3 * e) * (R_nat : ℝ) ^ (6 + δ) * 2 ^ (q + m) := hmul
      _ = K * (c : ℝ) ^ (3 * e) * (R_nat : ℝ) ^ (6 + δ) := by simp only [K]; ring
  have hcs : (c : ℝ) ^ s ≤ K * (R_nat : ℝ) ^ (6 + δ) := by
    rw [Real.rpow_add hcr_pos s (3 * e)] at hcs_mul
    have hct : 0 < (c : ℝ) ^ (3 * e) := Real.rpow_pos_of_pos hcr_pos (3 * e)
    have hcs' : (c : ℝ) ^ s * (c : ℝ) ^ (3 * e) ≤
        (K * (R_nat : ℝ) ^ (6 + δ)) * (c : ℝ) ^ (3 * e) := by linarith
    exact le_of_mul_le_mul_right hcs' hct
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hcr_pos.le s) hcs (inv_nonneg.2 hs_pos.le)
  rw [← Real.rpow_mul hcr_pos.le, mul_inv_cancel₀ hs_pos.ne', Real.rpow_one,
    Real.mul_rpow hK0 (Real.rpow_nonneg hR0 _), ← Real.rpow_mul hR0, ← div_eq_mul_inv] at hroot
  exact hroot.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 hexp)
    (Real.rpow_nonneg hK0 _))

/-- **Oesterlé's $3 / 2$ exponent from the semistable Szpiro conjecture** (Oesterlé 1988, §I.2,
Proposition 1 and remark): applying `WeierstrassCurve.SemistableSzpiroConjecture` directly to the
Frey–Hellegouarch curve `TauCeti.freyCurve` yields `TauCeti.AbcConjectureWithExponent (3 / 2)`. -/
theorem SemistableSzpiroConjecture.abcConjectureWithExponent_three_halves
    (h : SemistableSzpiroConjecture) : AbcConjectureWithExponent (3 / 2) := by
  refine (abcConjectureWithExponent_iff_nat _).2 fun ε hε ↦ ?_
  set δ : ℝ := min 1 (8 * ε / (11 + 6 * ε))
  have hδ_pos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_rat : δ ≤ 8 * ε / (11 + 6 * ε) := min_le_right _ _
  set s : ℝ := 4 - 3 * δ
  have hs_pos : 0 < s := by simp only [s]; linarith
  have hexp : (6 + δ) / s ≤ 3 / 2 + ε := by
    rw [div_le_iff₀ hs_pos]
    have hmul : δ * (11 + 6 * ε) ≤ 8 * ε := (le_div_iff₀ (by positivity)).1 hδ_rat
    simp only [s]
    linarith
  obtain ⟨C₀, hC₀⟩ := semistableSzpiroConjecture_iff.1 h δ hδ_pos
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(2 ^ (2 + 8) * 16 ^ (7 - 4) * C) ^ s⁻¹, fun a b c ha hb hab habc ↦ ?_⟩
  obtain ⟨u, v, w, d₁, d₂, α, h_d₁, hu₂_sq, hsum, hcop, h32, hd₁1, hd₁c, hd₂1, hd₂c, hw1, hcw,
    hcuv, hne, hrad⟩ := exists_two_step_parity_raising ha hb hab habc
  set β : ℤ := (u - v) ^ 2 * u * v
  set u₂ : ℤ := 4 * α + 1
  set v₂ : ℤ := 16 * β
  set w₂ : ℤ := w ^ 4
  set A : ℤ := -u₂
  set B : ℤ := -v₂
  have hA4 : (4 : ℤ) ∣ A + 1 := ⟨-α, by simp only [A, u₂]; ring⟩
  have hB32 : (32 : ℤ) ∣ B := dvd_neg.2 h32
  have hB16 : (16 : ℤ) ∣ B := (Dvd.intro 2 (by norm_num)).trans hB32
  have hAB : IsCoprime A B := hcop.neg_left.neg_right
  have hAB_sum : A + B = -w₂ := by simp only [A, B, ← hsum]; ring
  have hAB_prod_ne : A * B * (A + B) ≠ 0 := by
    rw [hAB_sum, show A * B * -w₂ = -(16 * (u₂ * β * w₂)) by simp only [A, B, v₂]; ring]
    exact neg_ne_zero.2 (mul_ne_zero (by norm_num) hne)
  have hEll : ((freyCurve A B).baseChange ℚ).IsElliptic :=
    isElliptic_baseChange_freyCurve hAB_prod_ne
  have hSem : IsSemistable ℤ ((freyCurve A B).baseChange ℚ) :=
    isSemistable_freyCurve (F := ℚ) hA4 hB16 hAB
  set uv : ℤ := u * v
  set d : ℤ := (d₂ ^ 2 * d₁ ^ 2 * uv * w ^ 4) ^ 2
  have hd_eq : (2 : ℤ) ^ 8 * d = A ^ 2 * B ^ 2 * (A + B) ^ 2 := by
    rw [hAB_sum]; simp only [d, uv, A, B, v₂, β, w₂, hu₂_sq, ← h_d₁]; ring
  have hΔ_ideal := minimalDiscriminantIdeal_freyCurve (F := ℚ) hA4 hB16 hAB hd_eq
  have hN_ideal := algorithmicConductor_freyCurve (F := ℚ) hA4 hB32 hAB
  have hN_le : Ideal.absNorm (algorithmicConductor ℤ ((freyCurve A B).baseChange ℚ)) ≤
      d₂.natAbs * d₁.natAbs * radical (a * b * c) := by
    rw [hN_ideal, hAB_sum, show A * B * -w₂ = -(u₂ * v₂ * w₂) by simp only [A, B]; ring,
      Ideal.span_singleton_neg, radical_span_singleton, Int.absNorm_span_singleton,
      ← Int.radical_natAbs_eq_radical, Int.natAbs_natCast]
    exact hrad
  have hW0 : (0 : ℝ) ≤ (w : ℝ) := by
    have h1 := (Int.cast_le (R := ℝ)).2 hw1
    simp only [Int.cast_one] at h1
    linarith
  have hΔ_real : (Ideal.absNorm (minimalDiscriminantIdeal ℤ ((freyCurve A B).baseChange ℚ)) : ℝ) =
      |(d₂ : ℝ)| ^ 4 * |(d₁ : ℝ)| ^ 4 * |(uv : ℝ)| ^ 2 * (w : ℝ) ^ 8 := by
    rw [hΔ_ideal, Int.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
    simp only [d, Int.cast_pow, Int.cast_mul, abs_pow, abs_mul, abs_of_nonneg hW0]
    ring
  have hN_real : (Ideal.absNorm (algorithmicConductor ℤ ((freyCurve A B).baseChange ℚ)) : ℝ) ≤
      |(d₂ : ℝ)| * |(d₁ : ℝ)| * ((radical (a * b * c) : ℕ) : ℝ) := by
    have h1 := Nat.cast_le (α := ℝ).2 hN_le
    simpa [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs] using h1
  have hSz : |(d₂ : ℝ)| ^ 4 * |(d₁ : ℝ)| ^ 4 * |(uv : ℝ)| ^ 2 * (w : ℝ) ^ 8 ≤
      C * (|(d₂ : ℝ)| * |(d₁ : ℝ)| * ((radical (a * b * c) : ℕ) : ℝ)) ^ (6 + δ) := by
    rw [← hΔ_real]
    calc (Ideal.absNorm (minimalDiscriminantIdeal ℤ ((freyCurve A B).baseChange ℚ)) : ℝ)
        ≤ C₀ * (Ideal.absNorm (algorithmicConductor ℤ ((freyCurve A B).baseChange ℚ)) : ℝ) ^
            (6 + δ) := hC₀ _ hSem
      _ ≤ C * (Ideal.absNorm (algorithmicConductor ℤ ((freyCurve A B).baseChange ℚ)) : ℝ) ^
            (6 + δ) := by gcongr; exact le_max_left _ _
      _ ≤ C * (|(d₂ : ℝ)| * |(d₁ : ℝ)| * ((radical (a * b * c) : ℕ) : ℝ)) ^ (6 + δ) := by gcongr
  exact natCast_le_of_archimedean_szpiro (p := 4) (q := 2) (m := 8) (by omega)
    (Nat.radical_pos _) hd₁1 hd₁c hd₂1 hd₂c hcw hcuv (by norm_num) hδ_pos hδ1
    hC_pos (by simp only [s]; norm_num; ring) hs_pos hexp hSz

/-- **Oesterlé's $6 / 5$ exponent from the semistable Szpiro conjecture** (Oesterlé 1988, §I.3):
applying `WeierstrassCurve.SemistableSzpiroConjecture` to the degree-$2$ quotient minimal model
`WeierstrassCurve.freyTwoIsogenyModel` yields `TauCeti.AbcConjectureWithExponent (6 / 5)`. -/
theorem SemistableSzpiroConjecture.abcConjectureWithExponent_six_fifths
    (h : SemistableSzpiroConjecture) : AbcConjectureWithExponent (6 / 5) := by
  refine (abcConjectureWithExponent_iff_nat _).2 fun ε hε ↦ ?_
  set δ : ℝ := min 1 (25 * ε / (23 + 15 * ε))
  have hδ_pos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_rat : δ ≤ 25 * ε / (23 + 15 * ε) := min_le_right _ _
  set s : ℝ := 5 - 3 * δ
  have hs_pos : 0 < s := by simp only [s]; linarith
  have hexp : (6 + δ) / s ≤ 6 / 5 + ε := by
    rw [div_le_iff₀ hs_pos]
    have hmul : δ * (23 + 15 * ε) ≤ 25 * ε := (le_div_iff₀ (by positivity)).1 hδ_rat
    simp only [s]
    linarith
  obtain ⟨C₀, hC₀⟩ := semistableSzpiroConjecture_iff.1 h δ hδ_pos
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(2 ^ (1 + 16) * 16 ^ (7 - 2) * C) ^ s⁻¹, fun a b c ha hb hab habc ↦ ?_⟩
  obtain ⟨u, v, w, d₁, d₂, α, h_d₁, hu₂_sq, hsum, hcop, -, hd₁1, hd₁c, hd₂1, hd₂c, hw1, hcw,
    hcuv, hne, hrad⟩ := exists_two_step_parity_raising ha hb hab habc
  set uv : ℤ := u * v
  set β : ℤ := (u - v) ^ 2 * u * v
  have hsum' : 4 * α + 1 + 16 * β = w ^ 4 := hsum
  have hne' : (4 * α + 1) * β * (4 * α + 1 + 16 * β) ≠ 0 := by rwa [hsum']
  have hEll : ((freyTwoIsogenyModel α β).baseChange ℚ).IsElliptic :=
    isElliptic_baseChange_freyTwoIsogenyModel hne'
  have hSem : IsSemistable ℤ ((freyTwoIsogenyModel α β).baseChange ℚ) :=
    isSemistable_baseChange_freyTwoIsogenyModel hcop
  have hN_le : Ideal.absNorm (algorithmicConductor ℤ ((freyTwoIsogenyModel α β).baseChange ℚ)) ≤
      d₂.natAbs * d₁.natAbs * radical (a * b * c) := by
    refine (absNorm_algorithmicConductor_freyTwoIsogenyModel_le hcop).trans ?_
    rwa [hsum']
  have hW0 : (0 : ℝ) ≤ (w : ℝ) := by
    have h1 := (Int.cast_le (R := ℝ)).2 hw1
    simp only [Int.cast_one] at h1
    linarith
  have hΔ_real :
      (Ideal.absNorm
          (minimalDiscriminantIdeal ℤ ((freyTwoIsogenyModel α β).baseChange ℚ)) : ℝ) =
        |(d₂ : ℝ)| ^ 2 * |(d₁ : ℝ)| ^ 2 * |(uv : ℝ)| ^ 1 * (w : ℝ) ^ 16 := by
    rw [absNorm_minimalDiscriminantIdeal_freyTwoIsogenyModel hcop, hsum', hu₂_sq,
      show β = d₁ ^ 2 * uv by simp only [β, uv, h_d₁]; ring, Nat.cast_natAbs, Int.cast_abs]
    simp only [Int.cast_mul, Int.cast_pow, abs_mul, abs_pow, abs_of_nonneg hW0]
    ring
  have hN_real :
      (Ideal.absNorm (algorithmicConductor ℤ ((freyTwoIsogenyModel α β).baseChange ℚ)) : ℝ) ≤
        |(d₂ : ℝ)| * |(d₁ : ℝ)| * ((radical (a * b * c) : ℕ) : ℝ) := by
    have h1 := Nat.cast_le (α := ℝ).2 hN_le
    simpa [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs] using h1
  have hSz : |(d₂ : ℝ)| ^ 2 * |(d₁ : ℝ)| ^ 2 * |(uv : ℝ)| ^ 1 * (w : ℝ) ^ 16 ≤
      C * (|(d₂ : ℝ)| * |(d₁ : ℝ)| * ((radical (a * b * c) : ℕ) : ℝ)) ^ (6 + δ) := by
    rw [← hΔ_real]
    calc (Ideal.absNorm
            (minimalDiscriminantIdeal ℤ ((freyTwoIsogenyModel α β).baseChange ℚ)) : ℝ)
        ≤ C₀ * (Ideal.absNorm
            (algorithmicConductor ℤ ((freyTwoIsogenyModel α β).baseChange ℚ)) : ℝ) ^ (6 + δ) :=
          hC₀ _ hSem
      _ ≤ C * (Ideal.absNorm
            (algorithmicConductor ℤ ((freyTwoIsogenyModel α β).baseChange ℚ)) : ℝ) ^ (6 + δ) := by
          gcongr; exact le_max_left _ _
      _ ≤ C * (|(d₂ : ℝ)| * |(d₁ : ℝ)| * ((radical (a * b * c) : ℕ) : ℝ)) ^ (6 + δ) := by gcongr
  exact natCast_le_of_archimedean_szpiro (p := 2) (q := 1) (m := 16) (by omega)
    (Nat.radical_pos _) hd₁1 hd₁c hd₂1 hd₂c hcw hcuv (by norm_num) hδ_pos hδ1
    hC_pos (by simp only [s]; norm_num; ring) hs_pos hexp hSz

/-! ### Part 3: Concrete non-vacuity witness at `(α, β) = (0, 1)` -/

private theorem isCoprime_zero_one : IsCoprime (4 * (0 : ℤ) + 1) (16 * (1 : ℤ)) :=
  ⟨1, 0, by norm_num⟩

/-- Concrete witness: `WeierstrassCurve.freyTwoIsogenyModel 0 1` ($y^2 + x y = x^3 + 8 x^2 + 22 x +
5$) is elliptic over $\mathbb{Q}$. -/
instance instIsEllipticFreyTwoIsogenyModelZeroOne :
    ((freyTwoIsogenyModel (0 : ℤ) 1).baseChange ℚ).IsElliptic :=
  isElliptic_baseChange_freyTwoIsogenyModel (by norm_num)

/-- Concrete witness: for $(\alpha, \beta) = (0, 1)$ ($U = 1$, $V = 16$), the integral model
`WeierstrassCurve.freyTwoIsogenyModel 0 1` ($y^2 + x y = x^3 + 8 x^2 + 22 x + 5$) is semistable
over $\mathbb{Z}$. -/
theorem isSemistable_freyTwoIsogenyModel_zero_one :
    IsSemistable ℤ ((freyTwoIsogenyModel (0 : ℤ) 1).baseChange ℚ) :=
  isSemistable_baseChange_freyTwoIsogenyModel isCoprime_zero_one

/-- Concrete witness: `WeierstrassCurve.freyTwoIsogenyModel 0 1` has minimal discriminant norm
$17^4 = 83521$. -/
theorem absNorm_minimalDiscriminantIdeal_freyTwoIsogenyModel_zero_one :
    Ideal.absNorm (minimalDiscriminantIdeal ℤ ((freyTwoIsogenyModel (0 : ℤ) 1).baseChange ℚ)) =
      83521 := by
  rw [absNorm_minimalDiscriminantIdeal_freyTwoIsogenyModel isCoprime_zero_one]
  norm_num

/-- Concrete witness: `WeierstrassCurve.freyTwoIsogenyModel 0 1` has algorithmic conductor norm
$17$. -/
theorem absNorm_algorithmicConductor_freyTwoIsogenyModel_zero_one :
    Ideal.absNorm (algorithmicConductor ℤ ((freyTwoIsogenyModel (0 : ℤ) 1).baseChange ℚ)) =
      17 := by
  rw [absNorm_algorithmicConductor_eq_radical isSemistable_freyTwoIsogenyModel_zero_one,
    absNorm_minimalDiscriminantIdeal_freyTwoIsogenyModel_zero_one,
    show (83521 : ℕ) = 17 ^ 4 by norm_num, radical_pow 17 (by norm_num : 4 ≠ 0)]
  have h17 : Nat.Prime 17 := by decide
  rw [radical_of_prime h17.prime, normalize_eq]

end WeierstrassCurve

end
