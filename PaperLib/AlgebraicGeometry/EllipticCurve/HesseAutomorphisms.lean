module

public import PaperLib.AlgebraicGeometry.EllipticCurve.Hessian
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Projective Automorphisms, $j$-Invariant Equivalence, and 3-Torsion of the Hesse Pencil

Extends `PaperLib.AlgebraicGeometry.EllipticCurve.Hessian` (`HesseCurve`) with smoothness and
$j$-invariant projective equivalence, Frium's unified projective addition and 3-torsion flexes,
abstract affine and collinearity-preserving automorphism groups ($T \rtimes G$), and explicit
$\mathrm{GL}_3(K)$ / $\mathrm{PGL}_3(K)$ generators of orders $2, 6, 4$.

## Main declarations

- `HesseCurve.IsSmoothParam`, `HesseCurve.isElliptic_iff_isSmoothParam`, `HesseCurve.jNum`,
  `HesseCurve.jDen`, `HesseCurve.jInvariant`, `HesseCurve.hesseWeierstrass_j_eq_jInvariant`,
  `HesseCurve.jInvariant_zero`, `HesseCurve.jInvariant_eq_1728_of_sq_eq_three`,
  `HesseCurve.jInvariant_eq_zero_iff`, `HesseCurve.jInvariant_eq_1728_iff`,
  `HesseCurve.scaleCoord`, `HesseCurve.fourierCoord`, `HesseCurve.fourierParam`,
  `HesseCurve.jInvariant_eq_iff`, `HesseCurve.projLocus`,
  `HesseCurve.exists_linearEquiv_projLocus_of_jInvariant_eq`
- `HesseCurve.friumAdd`, `HesseCurve.cubicForm_friumAdd`, `HesseCurve.HomogEquation.friumAdd`,
  `HesseCurve.chordTangentAdd`, `HesseCurve.torsionFlexVec`, `HesseCurve.torsionFlexPoint`,
  `HesseCurve.prod_coords_eq_zero_iff_exists_torsionFlexVec`, `HesseCurve.baseFlexZModEquiv`
- `HesseCurve.pointedAutSubgroup`, `HesseCurve.translationEquiv`,
  `HesseCurve.translationSubgroup`, `HesseCurve.addAutToPerm`, `HesseCurve.affineAutSubgroup`,
  `HesseCurve.affineAutSemidirectMulEquiv`, `HesseCurve.IsCollinearTriple`,
  `HesseCurve.collinearAutSubgroup`, `HesseCurve.addEquivOfCollinearEquiv`,
  `HesseCurve.translationEquiv_mul_addAutToPerm_mem_collinearAutSubgroup_iff`,
  `HesseCurve.pointedAutOrder`
- `HesseCurve.tauGenEquiv`, `HesseCurve.tauZeroEquiv`, `HesseCurve.tau1728Equiv`,
  `HesseCurve.pglOfLinearEquiv`, `HesseCurve.orderOf_mapEquiv_tauGenEquiv`,
  `HesseCurve.orderOf_mapEquiv_tauZeroEquiv`, `HesseCurve.orderOf_mapEquiv_tau1728Equiv`,
  `HesseCurve.torsionAutGen`, `HesseCurve.torsionAutZero`, `HesseCurve.torsionAut1728`
-/

public section

namespace HesseCurve

/-! ### 1. Smoothness, $j$-Invariant, Symmetries, and Projective Equivalence -/

section SmoothAndJCommRing

variable {R : Type*} [CommRing R]

/-- Any root of $\zeta^2 + \zeta + 1 = 0$ in a commutative ring satisfies $\zeta^3 = 1$. -/
theorem pow_three_eq_one_of_sq_add_self_add_one {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = 1 := by
  linear_combination (ζ - 1) * hζ

private theorem pow_three_fin_eq_one {ζ : R} (hζ : ζ ^ 3 = 1) (a : Fin 3) :
    (ζ ^ a.val) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]

private theorem cube_eq_cube_iff_of_isDomain [IsDomain R] {ζ x y : R} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    x ^ 3 = y ^ 3 ↔ ∃ a : Fin 3, x = ζ ^ a.val * y := by
  constructor
  · intro h
    have hfac : (x - y) * (x - ζ * y) * (x - ζ ^ 2 * y) = 0 := by grobner
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact ⟨0, by simpa using sub_eq_zero.mp h1⟩
      · exact ⟨1, by simpa using sub_eq_zero.mp h2⟩
    · exact ⟨2, by simpa using sub_eq_zero.mp h3⟩
  · rintro ⟨a, rfl⟩
    rw [mul_pow, pow_three_fin_eq_one (pow_three_eq_one_of_sq_add_self_add_one hζ) a, one_mul]

/-- Smoothness parameter predicate for a Hesse cubic: $\mu^3 \ne 1$. -/
def IsSmoothParam (μ : R) : Prop := μ ^ 3 ≠ 1

@[simp, grind =] theorem isSmoothParam_iff (μ : R) : IsSmoothParam μ ↔ μ ^ 3 ≠ 1 := by rfl

/-- Numerator $27\mu^3(\mu^3 + 8)^3$ of the Hesse $j$-invariant. -/
def jNum (μ : R) : R := 27 * μ ^ 3 * (μ ^ 3 + 8) ^ 3

theorem jNum_def (μ : R) : jNum μ = 27 * μ ^ 3 * (μ ^ 3 + 8) ^ 3 := by rfl

/-- Denominator $(\mu^3 - 1)^3$ of the Hesse $j$-invariant. -/
def jDen (μ : R) : R := (μ ^ 3 - 1) ^ 3

theorem jDen_def (μ : R) : jDen μ = (μ ^ 3 - 1) ^ 3 := by rfl

/-- Polynomial identity $j_{\mathrm{num}}(\mu) - 1728\,j_{\mathrm{den}}(\mu) =
27(\mu^6 - 20\mu^3 - 8)^2$. -/
theorem jNum_sub_1728_mul_jDen (μ : R) :
    jNum μ - 1728 * jDen μ = 27 * (μ ^ 6 - 20 * μ ^ 3 - 8) ^ 2 := by rw [jNum_def, jDen_def]; ring

/-- Diagonal scaling $(x, y, z) \mapsto (x, y, u z)$ on $R^3$. -/
def scaleCoord (u : R) (P : R × R × R) : R × R × R := (P.1, P.2.1, u * P.2.2)

theorem scaleCoord_def (u : R) (P : R × R × R) : scaleCoord u P = (P.1, P.2.1, u * P.2.2) := by rfl

@[simp, grind =] theorem scaleCoord_fst (u : R) (P : R × R × R) : (scaleCoord u P).1 = P.1 := by rfl

@[simp, grind =] theorem scaleCoord_snd_fst (u : R) (P : R × R × R) :
    (scaleCoord u P).2.1 = P.2.1 := by rfl

@[simp, grind =] theorem scaleCoord_snd_snd (u : R) (P : R × R × R) :
    (scaleCoord u P).2.2 = u * P.2.2 := by rfl

/-- When $u^3 = 1$, scaling the third coordinate by $u$ transforms $F_\mu$ into $F_{u\mu}$. -/
theorem cubicForm_scaleCoord {u : R} (hu : u ^ 3 = 1) (μ : R) (P : R × R × R) :
    (HesseCurve.mk μ).cubicForm (scaleCoord u P).1 (scaleCoord u P).2.1 (scaleCoord u P).2.2 =
      (HesseCurve.mk (u * μ)).cubicForm P.1 P.2.1 P.2.2 := by
  simp only [cubicForm_def, scaleCoord_fst, scaleCoord_snd_fst, scaleCoord_snd_snd]
  linear_combination P.2.2 ^ 3 * hu

/-- Discrete Fourier coordinate change
$(x, y, z) \mapsto (x + y + z,\; x + \zeta y + \zeta^2 z,\; x + \zeta^2 y + \zeta z)$ on $R^3$. -/
def fourierCoord (ζ : R) (P : R × R × R) : R × R × R :=
  (P.1 + P.2.1 + P.2.2, P.1 + ζ * P.2.1 + ζ ^ 2 * P.2.2, P.1 + ζ ^ 2 * P.2.1 + ζ * P.2.2)

theorem fourierCoord_def (ζ : R) (P : R × R × R) :
    fourierCoord ζ P = (P.1 + P.2.1 + P.2.2, P.1 + ζ * P.2.1 + ζ ^ 2 * P.2.2,
      P.1 + ζ ^ 2 * P.2.1 + ζ * P.2.2) := by rfl

@[simp, grind =] theorem fourierCoord_fst (ζ : R) (P : R × R × R) :
    (fourierCoord ζ P).1 = P.1 + P.2.1 + P.2.2 := by rfl

@[simp, grind =] theorem fourierCoord_snd_fst (ζ : R) (P : R × R × R) :
    (fourierCoord ζ P).2.1 = P.1 + ζ * P.2.1 + ζ ^ 2 * P.2.2 := by rfl

@[simp, grind =] theorem fourierCoord_snd_snd (ζ : R) (P : R × R × R) :
    (fourierCoord ζ P).2.2 = P.1 + ζ ^ 2 * P.2.1 + ζ * P.2.2 := by rfl

/-- Universal Fourier cubic identity: when $\zeta^2 + \zeta + 1 = 0$,
$F_\mu(\mathrm{fourierCoord}_\zeta(x, y, z)) = 3(1 - \mu)(x^3 + y^3 + z^3) + 9(\mu + 2)xyz$. -/
theorem cubicForm_fourierCoord {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) (μ : R) (P : R × R × R) :
    (HesseCurve.mk μ).cubicForm (fourierCoord ζ P).1 (fourierCoord ζ P).2.1
        (fourierCoord ζ P).2.2 =
      3 * (1 - μ) * (P.1 ^ 3 + P.2.1 ^ 3 + P.2.2 ^ 3) + 9 * (μ + 2) * P.1 * P.2.1 * P.2.2 := by
  simp only [cubicForm_def, fourierCoord_fst, fourierCoord_snd_fst, fourierCoord_snd_snd]; grobner

/-- Degree-12 cross-difference factorization of `jNum` and `jDen` when $\zeta^2 + \zeta + 1 = 0$. -/
theorem jNum_mul_jDen_sub_jNum_mul_jDen {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) (μ₁ μ : R) :
    jNum μ₁ * jDen μ - jNum μ * jDen μ₁ =
      27 * (μ₁ ^ 3 - μ ^ 3) * ((μ - 1) ^ 3 * μ₁ ^ 3 - (μ + 2) ^ 3) *
        ((ζ * μ - 1) ^ 3 * μ₁ ^ 3 - (ζ * μ + 2) ^ 3) *
        ((ζ ^ 2 * μ - 1) ^ 3 * μ₁ ^ 3 - (ζ ^ 2 * μ + 2) ^ 3) := by
  rw [jNum_def, jNum_def, jDen_def, jDen_def]; grobner

end SmoothAndJCommRing

section SmoothAndJField

variable {K : Type*} [Field K]

/-- Over a field `K` with `3 ≠ 0`, `H.IsElliptic` holds iff `IsSmoothParam H.μ`. -/
theorem isElliptic_iff_isSmoothParam (h3 : (3 : K) ≠ 0) (H : HesseCurve K) :
    H.IsElliptic ↔ IsSmoothParam H.μ := by
  rw [isElliptic_iff, isSmoothParam_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero, sub_ne_zero]
  exact and_iff_right h3

/-- The $j$-invariant $j(E_\mu) = 27\mu^3(\mu^3 + 8)^3 / (\mu^3 - 1)^3$ over a field `K`. -/
def jInvariant (μ : K) : K := jNum μ / jDen μ

theorem jInvariant_def (μ : K) : jInvariant μ = jNum μ / jDen μ := by rfl

/-- `HesseCurve.jInvariant μ` agrees with `(WeierstrassCurve.hesseWeierstrass μ).j`. -/
theorem hesseWeierstrass_j_eq_jInvariant (μ : K)
    [(WeierstrassCurve.hesseWeierstrass μ).IsElliptic] :
    (WeierstrassCurve.hesseWeierstrass μ).j = jInvariant μ := by
  rw [WeierstrassCurve.hesseWeierstrass_j μ, jInvariant_def, jNum_def, jDen_def]

@[simp] theorem jInvariant_zero : jInvariant (0 : K) = 0 := by
  simp [jInvariant_def, jNum_def, jDen_def]

/-- Whenever `3 ≠ 0` and $s^2 = 3$, the parameter $\mu = 1 + s$ is smooth. -/
theorem isSmoothParam_one_add_of_sq_eq_three (h3 : (3 : K) ≠ 0) {s : K} (hs : s ^ 2 = 3) :
    IsSmoothParam (1 + s) := by
  rw [isSmoothParam_iff]; intro h
  have h1 : 3 * (3 + 2 * s) = 0 := by grobner
  have h2 : (3 + 2 * s) * (3 - 2 * s) = -3 := by linear_combination -4 * hs
  have h3s : 3 + 2 * s = 0 := (mul_eq_zero.mp h1).resolve_left h3
  rw [h3s, zero_mul] at h2; exact h3 (neg_eq_zero.mp h2.symm)

/-- Whenever `3 ≠ 0` and $s^2 = 3$, the Hesse curve at $\mu = 1 + s$ has $j$-invariant $1728$. -/
theorem jInvariant_eq_1728_of_sq_eq_three (h3 : (3 : K) ≠ 0) {s : K} (hs : s ^ 2 = 3) :
    jInvariant (1 + s) = 1728 := by
  have hden : jDen (1 + s) ≠ 0 :=
    pow_ne_zero 3 (sub_ne_zero.mpr (isSmoothParam_one_add_of_sq_eq_three h3 hs))
  rw [jInvariant_def, div_eq_iff hden, ← sub_eq_zero, jNum_sub_1728_mul_jDen]; grobner

/-- Over a field with `3 ≠ 0`, a smooth parameter satisfies $j(\mu) = 0$ iff
$\mu = 0$ or $\mu^3 + 8 = 0$. -/
theorem jInvariant_eq_zero_iff (h3 : (3 : K) ≠ 0) {μ : K} (hμ : IsSmoothParam μ) :
    jInvariant μ = 0 ↔ μ = 0 ∨ μ ^ 3 + 8 = 0 := by
  have hden : jDen μ ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr hμ)
  have h27 : (27 : K) ≠ 0 := by rw [show (27 : K) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
  rw [jInvariant_def, div_eq_zero_iff]
  simp only [hden, or_false, jNum_def, mul_eq_zero, h27, false_or, pow_eq_zero_iff three_ne_zero]

/-- Over a field with `3 ≠ 0`, a smooth parameter satisfies $j(\mu) = 1728$ iff
$\mu^6 - 20\mu^3 - 8 = 0$. -/
theorem jInvariant_eq_1728_iff (h3 : (3 : K) ≠ 0) {μ : K} (hμ : IsSmoothParam μ) :
    jInvariant μ = 1728 ↔ μ ^ 6 - 20 * μ ^ 3 - 8 = 0 := by
  have hden : jDen μ ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr hμ)
  have h27 : (27 : K) ≠ 0 := by rw [show (27 : K) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
  rw [jInvariant_def, div_eq_iff hden, ← sub_eq_zero, jNum_sub_1728_mul_jDen, mul_eq_zero]
  simp [h27]

/-- Multiplying $\mu$ by any cube root of unity leaves `jInvariant` unchanged. -/
theorem jInvariant_mul_of_cube_eq_one {u : K} (hu : u ^ 3 = 1) (μ : K) :
    jInvariant (u * μ) = jInvariant μ := by
  simp [jInvariant_def, jNum_def, jDen_def, mul_pow, hu]

/-- The involutive Fourier reparametrization $\mu \mapsto (\mu + 2) / (\mu - 1)$. -/
def fourierParam (μ : K) : K := (μ + 2) / (μ - 1)

theorem fourierParam_def (μ : K) : fourierParam μ = (μ + 2) / (μ - 1) := by rfl

/-- Over a field with $\mu \ne 1$ and $\zeta^2 + \zeta + 1 = 0$, the Fourier change scales
$F_\mu$ to $-3(\mu - 1)\,F_{(\mu+2)/(\mu-1)}$. -/
theorem cubicForm_fourierCoord_field {ζ μ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) (hμ : μ ≠ 1)
    (P : K × K × K) :
    (HesseCurve.mk μ).cubicForm (fourierCoord ζ P).1 (fourierCoord ζ P).2.1
        (fourierCoord ζ P).2.2 =
      -3 * (μ - 1) * (HesseCurve.mk (fourierParam μ)).cubicForm P.1 P.2.1 P.2.2 := by
  rw [cubicForm_fourierCoord hζ μ P, cubicForm_def, fourierParam_def]
  have hμ1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ
  field_simp; ring

/-- Whenever `3 ≠ 0` and $\mu$ is smooth, `fourierParam μ` is smooth. -/
theorem isSmoothParam_fourierParam (h3 : (3 : K) ≠ 0) {μ : K} (hμ : IsSmoothParam μ) :
    IsSmoothParam (fourierParam μ) := by
  rw [isSmoothParam_iff] at hμ ⊢
  have hμ1 : μ - 1 ≠ 0 := fun h ↦ hμ (by linear_combination (μ ^ 2 + μ + 1) * h)
  have hμ2 : μ ^ 2 + μ + 1 ≠ 0 := fun h ↦ hμ (by linear_combination (μ - 1) * h)
  rw [fourierParam_def, div_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero 3 hμ1)]
  intro h
  have h9 : (9 : K) * (μ ^ 2 + μ + 1) = 0 := by linear_combination h
  have h9ne : (9 : K) ≠ 0 := by rw [show (9 : K) = 3 ^ 2 by norm_num]; exact pow_ne_zero 2 h3
  exact hμ2 ((mul_eq_zero.mp h9).resolve_left h9ne)

/-- The Fourier reparametrization preserves `jInvariant` for smooth parameters when `3 ≠ 0`. -/
theorem jInvariant_fourierParam (h3 : (3 : K) ≠ 0) {μ : K} (hμ : IsSmoothParam μ) :
    jInvariant (fourierParam μ) = jInvariant μ := by
  have hμ1 : μ - 1 ≠ 0 := fun h ↦ hμ (by linear_combination (μ ^ 2 + μ + 1) * h)
  have hμ3 : μ ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr hμ
  have hν : fourierParam μ ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr (isSmoothParam_fourierParam h3 hμ)
  rw [jInvariant_def, jInvariant_def, jNum_def, jNum_def, jDen_def, jDen_def,
    div_eq_div_iff (pow_ne_zero 3 hν) (pow_ne_zero 3 hμ3), fourierParam_def]
  field_simp; ring

/-- **Twelve-branch classification of equal Hesse $j$-invariants** over a field with `3 ≠ 0` and
$\zeta^2 + \zeta + 1 = 0$. -/
theorem jInvariant_eq_iff (h3 : (3 : K) ≠ 0) {ζ μ₁ μ : K} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hμ₁ : IsSmoothParam μ₁) (hμ : IsSmoothParam μ) :
    jInvariant μ₁ = jInvariant μ ↔
      (∃ a : Fin 3, μ₁ = ζ ^ a.val * μ) ∨
        (∃ a b : Fin 3, μ₁ = ζ ^ b.val * fourierParam (ζ ^ a.val * μ)) := by
  have hζ3 := pow_three_eq_one_of_sq_add_self_add_one hζ
  constructor
  · intro hj
    have hd₁ : jDen μ₁ ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr hμ₁)
    have hd : jDen μ ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr hμ)
    have hdiff : jNum μ₁ * jDen μ - jNum μ * jDen μ₁ = 0 := by
      rw [jInvariant_def, jInvariant_def, div_eq_div_iff hd₁ hd] at hj; exact sub_eq_zero.mpr hj
    rw [jNum_mul_jDen_sub_jNum_mul_jDen hζ μ₁ μ] at hdiff
    have h27 : (27 : K) ≠ 0 := by rw [show (27 : K) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
    have hbr : ∀ a : Fin 3, (ζ ^ a.val * μ - 1) ^ 3 * μ₁ ^ 3 - (ζ ^ a.val * μ + 2) ^ 3 = 0 →
        ∃ b : Fin 3, μ₁ = ζ ^ b.val * fourierParam (ζ ^ a.val * μ) := fun a ha ↦ by
      have ha1 : ζ ^ a.val * μ - 1 ≠ 0 := fun h1 ↦ hμ <| by
        have hc : (ζ ^ a.val * μ) ^ 3 = 1 := by
          linear_combination ((ζ ^ a.val * μ) ^ 2 + ζ ^ a.val * μ + 1) * h1
        rwa [mul_pow, pow_three_fin_eq_one hζ3 a, one_mul] at hc
      exact (cube_eq_cube_iff_of_isDomain hζ).mp <| by
        rw [fourierParam_def, div_pow, eq_div_iff (pow_ne_zero 3 ha1), mul_comm]
        exact sub_eq_zero.mp ha
    rcases mul_eq_zero.mp hdiff with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3'
      · rcases mul_eq_zero.mp h12 with h01 | h2'
        · exact Or.inl ((cube_eq_cube_iff_of_isDomain hζ).mp
            (sub_eq_zero.mp ((mul_eq_zero.mp h01).resolve_left h27)))
        · exact Or.inr ⟨0, hbr 0 (by simpa using h2')⟩
      · exact Or.inr ⟨1, hbr 1 (by simpa using h3')⟩
    · exact Or.inr ⟨2, hbr 2 (by simpa using h4)⟩
  · rintro (⟨a, rfl⟩ | ⟨a, b, rfl⟩)
    · exact jInvariant_mul_of_cube_eq_one (pow_three_fin_eq_one hζ3 a) μ
    · have hsm : IsSmoothParam (ζ ^ a.val * μ) := by
        rw [isSmoothParam_iff, mul_pow, pow_three_fin_eq_one hζ3 a, one_mul]; exact hμ
      rw [jInvariant_mul_of_cube_eq_one (pow_three_fin_eq_one hζ3 b),
        jInvariant_fourierParam h3 hsm,
        jInvariant_mul_of_cube_eq_one (pow_three_fin_eq_one hζ3 a)]

/-- The projective locus of a Hesse curve `H` in $\mathbb{P}^2(K)$. -/
def projLocus (H : HesseCurve K) : Set (Projectivization K (Fin 3 → K)) :=
  {p | ∀ (v : Fin 3 → K) (hv : v ≠ 0), Projectivization.mk K v hv = p →
    H.HomogEquation (v 0) (v 1) (v 2)}

theorem projLocus_def (H : HesseCurve K) :
    H.projLocus = {p | ∀ (v : Fin 3 → K) (hv : v ≠ 0), Projectivization.mk K v hv = p →
      H.HomogEquation (v 0) (v 1) (v 2)} := by rfl

@[simp, grind =] theorem mk_mem_projLocus_iff (H : HesseCurve K) (v : Fin 3 → K) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ H.projLocus ↔ H.HomogEquation (v 0) (v 1) (v 2) := by
  refine ⟨fun hp ↦ hp v hv rfl, fun hH w hw hmk ↦ ?_⟩
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K w v hw hv).mp hmk
  rw [← hu]; simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using hH.smul (u : K)

private theorem image_projLocus_of_equiv {H₁ H₂ : HesseCurve K}
    (e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K))
    (he : ∀ v : Fin 3 → K,
      H₂.HomogEquation (e v 0) (e v 1) (e v 2) ↔ H₁.HomogEquation (v 0) (v 1) (v 2)) :
    Projectivization.mapEquiv e '' H₁.projLocus = H₂.projLocus := by
  ext p; induction p using Projectivization.ind with | h w hw =>
  rw [Set.mem_image, mk_mem_projLocus_iff]
  refine ⟨?_, fun hwH ↦ ?_⟩
  · rintro ⟨q, hq, hmap⟩; induction q using Projectivization.ind with | h v hv =>
    rw [mk_mem_projLocus_iff] at hq; rw [Projectivization.mapEquiv_mk] at hmap
    have hmem : Projectivization.mk K (e v) (map_zero e ▸ e.injective.ne hv) ∈ H₂.projLocus := by
      rw [mk_mem_projLocus_iff, he]; exact hq
    rwa [hmap, mk_mem_projLocus_iff] at hmem
  · refine ⟨Projectivization.mk K (e.symm w) (by simpa using e.symm.injective.ne hw), ?_, ?_⟩
    · rw [mk_mem_projLocus_iff, ← he]; simpa using hwH
    · rw [Projectivization.mapEquiv_mk]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨1, by simp⟩

/-- Invertible diagonal scaling equivalence `(x, y, z) ↦ (x, y, u * z)` on `Fin 3 → K`. -/
def scaleLinearEquiv {u : K} (hu : u ≠ 0) : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) where
  toFun v := ![v 0, v 1, u * v 2]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_left_comm]
  invFun v := ![v 0, v 1, u⁻¹ * v 2]
  left_inv v := by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hu]
  right_inv v := by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hu]

@[simp, grind =] theorem scaleLinearEquiv_apply {u : K} (hu : u ≠ 0) (v : Fin 3 → K) :
    scaleLinearEquiv hu v = ![v 0, v 1, u * v 2] := by rfl

@[simp] theorem scaleLinearEquiv_symm_apply {u : K} (hu : u ≠ 0) (v : Fin 3 → K) :
    (scaleLinearEquiv hu).symm v = ![v 0, v 1, u⁻¹ * v 2] := by rfl

/-- When $u^3 = 1$, `scaleLinearEquiv` maps `projLocus ⟨u * μ⟩` onto `projLocus ⟨μ⟩`. -/
theorem image_projLocus_scaleLinearEquiv {u : K} (hu : u ^ 3 = 1) (μ : K) :
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
    Projectivization.mapEquiv (scaleLinearEquiv hu0) '' (HesseCurve.mk (u * μ)).projLocus =
      (HesseCurve.mk μ).projLocus := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  refine image_projLocus_of_equiv (scaleLinearEquiv hu0) fun v ↦ ?_
  rw [homogEquation_iff_cubicForm_eq_zero, homogEquation_iff_cubicForm_eq_zero]
  simpa [scaleCoord_def, scaleLinearEquiv_apply] using
    congrArg (· = 0) (cubicForm_scaleCoord hu μ (v 0, v 1, v 2))

/-- Invertible discrete Fourier linear equivalence on `Fin 3 → K` when `3 ≠ 0` and
$\zeta^2 + \zeta + 1 = 0$. -/
def fourierLinearEquiv (h3 : (3 : K) ≠ 0) {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) where
  toFun v := ![v 0 + v 1 + v 2, v 0 + ζ * v 1 + ζ ^ 2 * v 2, v 0 + ζ ^ 2 * v 1 + ζ * v 2]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring
  invFun v := ![3⁻¹ * (v 0 + v 1 + v 2), 3⁻¹ * (v 0 + ζ ^ 2 * v 1 + ζ * v 2),
    3⁻¹ * (v 0 + ζ * v 1 + ζ ^ 2 * v 2)]
  left_inv v := by
    ext i; fin_cases i <;> simp <;> field_simp [h3] <;> grobner
  right_inv v := by
    ext i; fin_cases i <;> simp <;> field_simp [h3] <;> grobner

@[simp, grind =] theorem fourierLinearEquiv_apply (h3 : (3 : K) ≠ 0) {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (v : Fin 3 → K) :
    fourierLinearEquiv h3 hζ v =
      ![v 0 + v 1 + v 2, v 0 + ζ * v 1 + ζ ^ 2 * v 2, v 0 + ζ ^ 2 * v 1 + ζ * v 2] := by rfl

@[simp] theorem fourierLinearEquiv_symm_apply (h3 : (3 : K) ≠ 0) {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (v : Fin 3 → K) :
    (fourierLinearEquiv h3 hζ).symm v =
      ![3⁻¹ * (v 0 + v 1 + v 2), 3⁻¹ * (v 0 + ζ ^ 2 * v 1 + ζ * v 2),
        3⁻¹ * (v 0 + ζ * v 1 + ζ ^ 2 * v 2)] := by rfl

/-- When `3 ≠ 0`, $\zeta^2 + \zeta + 1 = 0$, and $\mu \ne 1$, `fourierLinearEquiv` maps
`projLocus ⟨fourierParam μ⟩` onto `projLocus ⟨μ⟩`. -/
theorem image_projLocus_fourierLinearEquiv (h3 : (3 : K) ≠ 0) {ζ μ : K} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hμ : μ ≠ 1) :
    Projectivization.mapEquiv (fourierLinearEquiv h3 hζ) ''
        (HesseCurve.mk (fourierParam μ)).projLocus =
      (HesseCurve.mk μ).projLocus := by
  refine image_projLocus_of_equiv (fourierLinearEquiv h3 hζ) fun v ↦ ?_
  rw [homogEquation_iff_cubicForm_eq_zero, homogEquation_iff_cubicForm_eq_zero]
  have hid : (HesseCurve.mk μ).cubicForm (fourierLinearEquiv h3 hζ v 0)
      (fourierLinearEquiv h3 hζ v 1) (fourierLinearEquiv h3 hζ v 2) =
      -3 * (μ - 1) * (HesseCurve.mk (fourierParam μ)).cubicForm (v 0) (v 1) (v 2) :=
    cubicForm_fourierCoord_field hζ hμ (v 0, v 1, v 2)
  have hcoeff : (-3 : K) * (μ - 1) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h3) (sub_ne_zero.mpr hμ)
  rw [hid]; exact mul_eq_zero_iff_left hcoeff

/-- **Projective equivalence of Hesse curves with equal $j$-invariant**: over a field with
`3 ≠ 0` and $\zeta^2 + \zeta + 1 = 0$, smooth parameters with equal $j$-invariant define
projectively equivalent loci in $\mathbb{P}^2(K)$. -/
theorem exists_linearEquiv_projLocus_of_jInvariant_eq (h3 : (3 : K) ≠ 0) {ζ μ₁ μ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hμ₁ : IsSmoothParam μ₁) (hμ : IsSmoothParam μ)
    (hj : jInvariant μ₁ = jInvariant μ) :
    ∃ ψ : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K),
      Projectivization.mapEquiv ψ '' (HesseCurve.mk μ₁).projLocus =
        (HesseCurve.mk μ).projLocus := by
  have hζ3 := pow_three_eq_one_of_sq_add_self_add_one hζ
  rcases (jInvariant_eq_iff h3 hζ hμ₁ hμ).mp hj with ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · have ha := pow_three_fin_eq_one hζ3 a
    have ha0 : ζ ^ a.val ≠ 0 := fun h ↦ zero_ne_one (by rw [← ha, h, zero_pow three_ne_zero])
    exact ⟨scaleLinearEquiv ha0, image_projLocus_scaleLinearEquiv ha μ⟩
  · have ha := pow_three_fin_eq_one hζ3 a; have hb := pow_three_fin_eq_one hζ3 b
    have ha0 : ζ ^ a.val ≠ 0 := fun h ↦ zero_ne_one (by rw [← ha, h, zero_pow three_ne_zero])
    have hb0 : ζ ^ b.val ≠ 0 := fun h ↦ zero_ne_one (by rw [← hb, h, zero_pow three_ne_zero])
    have haμ : ζ ^ a.val * μ ≠ 1 := fun h ↦ hμ <| by
      have hc : (ζ ^ a.val * μ) ^ 3 = 1 := by rw [h, one_pow]
      rwa [mul_pow, ha, one_mul] at hc
    refine ⟨(scaleLinearEquiv hb0).trans
      ((fourierLinearEquiv h3 hζ).trans (scaleLinearEquiv ha0)), ?_⟩
    rw [Projectivization.mapEquiv_trans, Projectivization.mapEquiv_trans,
      Equiv.coe_trans, Set.image_comp, Equiv.coe_trans, Set.image_comp,
      image_projLocus_scaleLinearEquiv hb, image_projLocus_fourierLinearEquiv h3 hζ haμ,
      image_projLocus_scaleLinearEquiv ha]

end SmoothAndJField

/-! ### 2. Frium Projective Addition and 3-Torsion Flexes -/

section FriumAddition

variable {R : Type*} [CommRing R]

/-- **Frium's off-diagonal projective addition formula** on $R^3$:
$(a c \beta^2 - b^2 \alpha \gamma,\; b c \alpha^2 - a^2 \beta \gamma,\;
a b \gamma^2 - c^2 \alpha \beta)$. -/
def friumAdd (P Q : R × R × R) : R × R × R :=
  (P.1 * P.2.2 * Q.2.1 ^ 2 - P.2.1 ^ 2 * Q.1 * Q.2.2,
    P.2.1 * P.2.2 * Q.1 ^ 2 - P.1 ^ 2 * Q.2.1 * Q.2.2,
    P.1 * P.2.1 * Q.2.2 ^ 2 - P.2.2 ^ 2 * Q.1 * Q.2.1)

theorem friumAdd_def (P Q : R × R × R) :
    friumAdd P Q = (P.1 * P.2.2 * Q.2.1 ^ 2 - P.2.1 ^ 2 * Q.1 * Q.2.2,
      P.2.1 * P.2.2 * Q.1 ^ 2 - P.1 ^ 2 * Q.2.1 * Q.2.2,
      P.1 * P.2.1 * Q.2.2 ^ 2 - P.2.2 ^ 2 * Q.1 * Q.2.1) := by rfl

@[simp, grind =] theorem friumAdd_fst (P Q : R × R × R) :
    (friumAdd P Q).1 = P.1 * P.2.2 * Q.2.1 ^ 2 - P.2.1 ^ 2 * Q.1 * Q.2.2 := by rfl

@[simp, grind =] theorem friumAdd_snd_fst (P Q : R × R × R) :
    (friumAdd P Q).2.1 = P.2.1 * P.2.2 * Q.1 ^ 2 - P.1 ^ 2 * Q.2.1 * Q.2.2 := by rfl

@[simp, grind =] theorem friumAdd_snd_snd (P Q : R × R × R) :
    (friumAdd P Q).2.2 = P.1 * P.2.1 * Q.2.2 ^ 2 - P.2.2 ^ 2 * Q.1 * Q.2.1 := by rfl

/-- Frium's addition formula is the coordinatewise negation of `HesseCurve.hesseAdd`. -/
theorem friumAdd_eq_neg_hesseAdd (P Q : R × R × R) : friumAdd P Q = -hesseAdd P Q := by
  ext <;> simp <;> ring

@[simp] theorem friumAdd_self (P : R × R × R) : friumAdd P P = (0, 0, 0) := by
  rw [friumAdd_eq_neg_hesseAdd, hesseAdd_self]; ext <;> simp

theorem friumAdd_comm_neg (P Q : R × R × R) : friumAdd Q P = -friumAdd P Q := by
  ext <;> simp <;> ring

/-- Universal polynomial closure of `friumAdd` on `HesseCurve.HomogEquation`. -/
theorem HomogEquation.friumAdd {H : HesseCurve R} {P Q : R × R × R}
    (hP : H.HomogEquation P.1 P.2.1 P.2.2) (hQ : H.HomogEquation Q.1 Q.2.1 Q.2.2) :
    H.HomogEquation (HesseCurve.friumAdd P Q).1 (HesseCurve.friumAdd P Q).2.1
      (HesseCurve.friumAdd P Q).2.2 := by
  simpa only [friumAdd_eq_neg_hesseAdd, Prod.fst_neg, Prod.snd_neg] using (hP.hesseAdd hQ).neg

/-- Polynomial syzygy closure of `friumAdd` on `HesseCurve.cubicForm`. -/
theorem cubicForm_friumAdd {H : HesseCurve R} {P Q : R × R × R}
    (hP : H.cubicForm P.1 P.2.1 P.2.2 = 0) (hQ : H.cubicForm Q.1 Q.2.1 Q.2.2 = 0) :
    H.cubicForm (friumAdd P Q).1 (friumAdd P Q).2.1 (friumAdd P Q).2.2 = 0 :=
  (homogEquation_iff_cubicForm_eq_zero _ _ _ _).mp
    (((homogEquation_iff_cubicForm_eq_zero _ _ _ _).mpr hP).friumAdd
      ((homogEquation_iff_cubicForm_eq_zero _ _ _ _).mpr hQ))

@[simp] theorem friumAdd_originTriple_right (P : R × R × R) :
    friumAdd P originTriple = (P.2.2 * P.1, P.2.2 * P.2.1, P.2.2 ^ 2) := by ext <;> simp <;> ring

@[simp] theorem friumAdd_originTriple_left (P : R × R × R) :
    friumAdd originTriple P = (-P.2.2 * P.1, -P.2.2 * P.2.1, -P.2.2 ^ 2) := by ext <;> simp <;> ring

@[simp] theorem friumAdd_swapCoords_right (P : R × R × R) :
    friumAdd P (swapCoords P) =
      (P.2.2 * (P.1 ^ 3 - P.2.1 ^ 3), -(P.2.2 * (P.1 ^ 3 - P.2.1 ^ 3)), 0) := by
  ext <;> simp <;> ring

/-- Unified Frium chord-and-tangent addition law on $R^3$: `hesseDbl` on the diagonal and
`friumAdd` off the diagonal. -/
def chordTangentAdd [DecidableEq R] (P Q : R × R × R) : R × R × R :=
  if P = Q then hesseDbl P else friumAdd P Q

theorem chordTangentAdd_def [DecidableEq R] (P Q : R × R × R) :
    chordTangentAdd P Q = if P = Q then hesseDbl P else friumAdd P Q := by rfl

@[simp] theorem chordTangentAdd_self [DecidableEq R] (P : R × R × R) :
    chordTangentAdd P P = hesseDbl P := by simp [chordTangentAdd_def]

theorem chordTangentAdd_of_ne [DecidableEq R] {P Q : R × R × R} (h : P ≠ Q) :
    chordTangentAdd P Q = friumAdd P Q := by simp [chordTangentAdd_def, h]

/-- Universal closure of `chordTangentAdd` on `HesseCurve.HomogEquation`. -/
theorem HomogEquation.chordTangentAdd [DecidableEq R] {H : HesseCurve R} {P Q : R × R × R}
    (hP : H.HomogEquation P.1 P.2.1 P.2.2) (hQ : H.HomogEquation Q.1 Q.2.1 Q.2.2) :
    H.HomogEquation (HesseCurve.chordTangentAdd P Q).1 (HesseCurve.chordTangentAdd P Q).2.1
      (HesseCurve.chordTangentAdd P Q).2.2 := by
  by_cases h : P = Q
  · subst h; rw [chordTangentAdd_self]; exact hP.hesseDbl
  · rw [chordTangentAdd_of_ne h]; exact hP.friumAdd hQ

end FriumAddition

section TorsionFlexes

/-- Explicit $(\mathbb{Z}/3\mathbb{Z})^2$-indexed homogeneous coordinate representatives for the
nine 3-torsion inflection points of the Hesse pencil. -/
def torsionFlexVec {R : Type*} [CommRing R] (ζ : R) (q : ZMod 3 × ZMod 3) : Fin 3 → R :=
  let w : R := if q.1 = 0 then 1 else if q.1 = 1 then ζ else ζ ^ 2
  if q.2 = 0 then ![1, -w, 0] else if q.2 = 1 then ![0, 1, -w] else ![-w, 0, 1]

@[simp, grind =] theorem torsionFlexVec_zero_snd {R : Type*} [CommRing R] (ζ : R) (x : ZMod 3) :
    torsionFlexVec ζ (x, 0) = ![1, -(if x = 0 then 1 else if x = 1 then ζ else ζ ^ 2), 0] := by
  simp [torsionFlexVec]

@[simp, grind =] theorem torsionFlexVec_one_snd {R : Type*} [CommRing R] (ζ : R) (x : ZMod 3) :
    torsionFlexVec ζ (x, 1) = ![0, 1, -(if x = 0 then 1 else if x = 1 then ζ else ζ ^ 2)] := by
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  simp [torsionFlexVec, h10]

@[simp, grind =] theorem torsionFlexVec_two_snd {R : Type*} [CommRing R] (ζ : R) (x : ZMod 3) :
    torsionFlexVec ζ (x, 2) = ![-(if x = 0 then 1 else if x = 1 then ζ else ζ ^ 2), 0, 1] := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp [torsionFlexVec, h20, h21]

private theorem zmod3_cases {P : ZMod 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : ZMod 3) :
    P x := by
  fin_cases x
  · exact h0
  · exact h1
  · exact h2

private theorem zmod3_10 : (1 : ZMod 3) ≠ 0 := by decide

private theorem zmod3_20 : (2 : ZMod 3) ≠ 0 := by decide

private theorem zmod3_02 : (0 : ZMod 3) ≠ 2 := by decide

private theorem zmod3_21_ne : (2 : ZMod 3) ≠ 1 := by decide

private theorem zmod3_12_ne : (1 : ZMod 3) ≠ 2 := by decide

/-- Every 3-torsion flex vector `torsionFlexVec ζ q` is nonzero over a nontrivial ring. -/
theorem torsionFlexVec_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (ζ : R)
    (q : ZMod 3 × ZMod 3) : torsionFlexVec ζ q ≠ 0 := by
  rcases q with ⟨x, y⟩; induction y using zmod3_cases <;> intro h
  · exact (one_ne_zero : (1 : R) ≠ 0) (by simpa using congrFun h 0)
  · exact (one_ne_zero : (1 : R) ≠ 0) (by simpa using congrFun h 1)
  · exact (one_ne_zero : (1 : R) ≠ 0) (by simpa using congrFun h 2)

/-- Whenever $\zeta^3 = 1$, every `torsionFlexVec ζ q` lies on every curve in the Hesse pencil. -/
theorem homogEquation_torsionFlexVec {R : Type*} [CommRing R] (μ : R) {ζ : R} (hζ : ζ ^ 3 = 1)
    (q : ZMod 3 × ZMod 3) :
    (HesseCurve.mk μ).HomogEquation (torsionFlexVec ζ q 0) (torsionFlexVec ζ q 1)
      (torsionFlexVec ζ q 2) := by
  rcases q with ⟨x, y⟩
  have hw : (if x = 0 then (1 : R) else if x = 1 then ζ else ζ ^ 2) ^ 3 = 1 := by
    induction x using zmod3_cases
    · simp
    · simpa [zmod3_10] using hζ
    · simp only [zmod3_20, zmod3_21_ne, ↓reduceIte]
      rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  induction y using zmod3_cases
  · exact homogEquation_one_neg_zero_of_pow_three_eq_one μ hw
  · exact homogEquation_zero_one_neg_of_pow_three_eq_one μ hw
  · exact homogEquation_neg_zero_one_of_pow_three_eq_one μ hw

/-- Projective 3-torsion flex point `[torsionFlexVec ζ q]` in $\mathbb{P}^2(K)$. -/
def torsionFlexPoint {K : Type*} [Field K] (ζ : K) (q : ZMod 3 × ZMod 3) :
    Projectivization K (Fin 3 → K) :=
  Projectivization.mk K (torsionFlexVec ζ q) (torsionFlexVec_ne_zero ζ q)

theorem torsionFlexPoint_def {K : Type*} [Field K] (ζ : K) (q : ZMod 3 × ZMod 3) :
    torsionFlexPoint ζ q =
      Projectivization.mk K (torsionFlexVec ζ q) (torsionFlexVec_ne_zero ζ q) := by rfl

/-- **Characterization of the 9 Hesse 3-torsion flexes**: over a field `K` with
$\zeta^2 + \zeta + 1 = 0$, a nonzero solution `p : Fin 3 → K` of `H.HomogEquation` satisfies
`p 0 * p 1 * p 2 = 0` iff `p` is a nonzero scalar multiple of `torsionFlexVec ζ q`. -/
theorem prod_coords_eq_zero_iff_exists_torsionFlexVec {K : Type*} [Field K] {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) {H : HesseCurve K} {p : Fin 3 → K} (hp : p ≠ 0)
    (hH : H.HomogEquation (p 0) (p 1) (p 2)) :
    p 0 * p 1 * p 2 = 0 ↔ ∃ (q : ZMod 3 × ZMod 3) (u : K), u ≠ 0 ∧ p = u • torsionFlexVec ζ q := by
  constructor
  · intro hprod
    have hsum : p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3 = 0 := by
      rw [homogEquation_iff] at hH; linear_combination hH + 3 * H.μ * hprod
    have hpair : ∀ {a b : K}, a ^ 3 + b ^ 3 = 0 →
        ∃ r : ZMod 3, b = a * -(if r = 0 then (1 : K) else if r = 1 then ζ else ζ ^ 2) :=
      fun {a b} hab ↦ by
        obtain ⟨r, hr⟩ := (cube_eq_cube_iff_of_isDomain hζ).mp
          (show b ^ 3 = (-a) ^ 3 by linear_combination hab)
        fin_cases r
        · exact ⟨0, by simpa using hr⟩
        · refine ⟨1, ?_⟩
          have hr' : b = ζ * -a := by simpa using hr
          simp only [zmod3_10, ↓reduceIte]; linear_combination hr'
        · refine ⟨2, ?_⟩
          have hr' : b = ζ ^ 2 * -a := by simpa using hr
          simp only [zmod3_20, zmod3_21_ne, ↓reduceIte]; linear_combination hr'
    rcases mul_eq_zero.mp hprod with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · have h1ne : p 1 ≠ 0 := fun h1 ↦ hp <| by
          ext k; fin_cases k
          · exact h0
          · exact h1
          · change p 2 = 0
            exact eq_zero_of_pow_eq_zero (n := 3)
              (by linear_combination hsum - p 0 ^ 2 * h0 - p 1 ^ 2 * h1)
        obtain ⟨r, hr⟩ := hpair
          (show p 1 ^ 3 + p 2 ^ 3 = 0 by linear_combination hsum - p 0 ^ 2 * h0)
        refine ⟨(r, 1), p 1, h1ne, ?_⟩; ext k; fin_cases k <;> simp [h0, hr]
      · have h2ne : p 2 ≠ 0 := fun h2 ↦ hp <| by
          ext k; fin_cases k
          · change p 0 = 0
            exact eq_zero_of_pow_eq_zero (n := 3)
              (by linear_combination hsum - p 1 ^ 2 * h1 - p 2 ^ 2 * h2)
          · exact h1
          · exact h2
        obtain ⟨r, hr⟩ := hpair
          (show p 2 ^ 3 + p 0 ^ 3 = 0 by linear_combination hsum - p 1 ^ 2 * h1)
        refine ⟨(r, 2), p 2, h2ne, ?_⟩; ext k; fin_cases k <;> simp [h1, hr]
    · have h0ne : p 0 ≠ 0 := fun h0 ↦ hp <| by
        ext k; fin_cases k
        · exact h0
        · change p 1 = 0
          exact eq_zero_of_pow_eq_zero (n := 3)
            (by linear_combination hsum - p 0 ^ 2 * h0 - p 2 ^ 2 * h2)
        · exact h2
      obtain ⟨r, hr⟩ := hpair
        (show p 0 ^ 3 + p 1 ^ 3 = 0 by linear_combination hsum - p 2 ^ 2 * h2)
      refine ⟨(r, 0), p 0, h0ne, ?_⟩; ext k; fin_cases k <;> simp [h2, hr]
  · rintro ⟨⟨x, y⟩, u, _, rfl⟩
    induction y using zmod3_cases <;> simp

/-- Explicit bijection `Fin 9 ≃ ZMod 3 × ZMod 3` identifying the nine Hesse base-locus flex
indices with $(\mathbb{Z}/3\mathbb{Z})^2$. -/
def baseFlexZModEquiv : Fin 9 ≃ ZMod 3 × ZMod 3 where
  toFun i :=
    let p := (finProdFinEquiv (m := 3) (n := 3)).symm i
    ((p.2.val : ZMod 3), (p.1.val : ZMod 3))
  invFun xy := finProdFinEquiv (⟨xy.2.val, xy.2.val_lt⟩, ⟨xy.1.val, xy.1.val_lt⟩)
  left_inv i := by fin_cases i <;> decide
  right_inv xy := by rcases xy with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide

theorem baseFlexZModEquiv_def (i : Fin 9) :
    baseFlexZModEquiv i =
      ((((finProdFinEquiv (m := 3) (n := 3)).symm i).2.val : ZMod 3),
        (((finProdFinEquiv (m := 3) (n := 3)).symm i).1.val : ZMod 3)) := by rfl

@[simp] theorem baseFlexZModEquiv_zero : baseFlexZModEquiv 0 = (0, 0) := by decide

@[simp] theorem baseFlexZModEquiv_symm_zero : baseFlexZModEquiv.symm (0, 0) = 0 := by decide

end TorsionFlexes

/-! ### 3. Affine Automorphisms $T \rtimes G$ and Collinearity-Preserving Automorphisms -/

section PointedAut

/-- Subgroup of `Equiv.Perm E` fixing a distinguished basepoint `o : E`. -/
def pointedAutSubgroup (E : Type*) (o : E) : Subgroup (Equiv.Perm E) where
  carrier := {f | f o = o}
  one_mem' := rfl
  mul_mem' {f g} hf hg := by change f (g o) = o; rw [hg, hf]
  inv_mem' {f} hf := by change f.symm o = o; exact f.symm_apply_eq.mpr hf.symm

@[simp, grind =] theorem mem_pointedAutSubgroup_iff {E : Type*} {o : E} {f : Equiv.Perm E} :
    f ∈ pointedAutSubgroup E o ↔ f o = o := Iff.rfl

end PointedAut

section TranslationsAndSubgroups

/-- Left translation permutation $\sigma_p(q) = p + q$ on an additive commutative group `E`. -/
def translationEquiv {E : Type*} [AddCommGroup E] (p : E) : Equiv.Perm E := Equiv.addLeft p

theorem translationEquiv_def {E : Type*} [AddCommGroup E] (p : E) :
    translationEquiv p = Equiv.addLeft p := by rfl

@[simp, grind =] theorem translationEquiv_apply {E : Type*} [AddCommGroup E] (p q : E) :
    translationEquiv p q = p + q := by rfl

@[simp] theorem translationEquiv_symm {E : Type*} [AddCommGroup E] (p : E) :
    (translationEquiv p).symm = translationEquiv (-p) := by ext q; simp [translationEquiv]

@[simp] theorem translationEquiv_zero {E : Type*} [AddCommGroup E] :
    translationEquiv (0 : E) = 1 := by ext q; simp

@[simp] theorem translationEquiv_add {E : Type*} [AddCommGroup E] (p q : E) :
    translationEquiv (p + q) = translationEquiv p * translationEquiv q := by
  ext r; simp [Equiv.Perm.mul_apply, add_assoc]

/-- The map `p ↦ translationEquiv p` is injective. -/
theorem translationEquiv_injective {E : Type*} [AddCommGroup E] :
    Function.Injective (translationEquiv (E := E)) := fun _ _ h ↦ by
  simpa using DFunLike.congr_fun h 0

/-- Subgroup of translations `T = {σ_p | p ∈ E}` inside `Equiv.Perm E`. -/
def translationSubgroup (E : Type*) [AddCommGroup E] : Subgroup (Equiv.Perm E) where
  carrier := {f | ∃ p : E, translationEquiv p = f}
  one_mem' := ⟨0, translationEquiv_zero⟩
  mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, translationEquiv_add p q⟩
  inv_mem' := by rintro _ ⟨p, rfl⟩; exact ⟨-p, by ext q; simp [Equiv.Perm.inv_def]⟩

@[simp, grind =] theorem mem_translationSubgroup_iff {E : Type*} [AddCommGroup E]
    {f : Equiv.Perm E} : f ∈ translationSubgroup E ↔ ∃ p : E, translationEquiv p = f := Iff.rfl

/-- Group isomorphism `Multiplicative E ≃* translationSubgroup E` sending `ofAdd p` to `σ_p`. -/
def translationMulEquiv (E : Type*) [AddCommGroup E] :
    Multiplicative E ≃* translationSubgroup E where
  toFun x := ⟨translationEquiv (Multiplicative.toAdd x), ⟨Multiplicative.toAdd x, rfl⟩⟩
  invFun f := Multiplicative.ofAdd (f.val 0)
  left_inv x := by simp
  right_inv f := by rcases f with ⟨f, p, rfl⟩; ext q; simp
  map_mul' x y := by ext q; simp

@[simp, grind =] theorem translationMulEquiv_apply {E : Type*} [AddCommGroup E]
    (x : Multiplicative E) :
    (translationMulEquiv E x : Equiv.Perm E) = translationEquiv (Multiplicative.toAdd x) := by rfl

/-- Collinearity predicate on an additive commutative group `E`: $p + q + r = 0$. -/
def IsCollinearTriple {E : Type*} [AddCommGroup E] (p q r : E) : Prop := p + q + r = 0

@[simp, grind =] theorem isCollinearTriple_iff {E : Type*} [AddCommGroup E] (p q r : E) :
    IsCollinearTriple p q r ↔ p + q + r = 0 := by rfl

/-- Subgroup of collinearity-preserving permutations of `E`. -/
def collinearAutSubgroup (E : Type*) [AddCommGroup E] : Subgroup (Equiv.Perm E) where
  carrier := {f | ∀ p q r : E, IsCollinearTriple p q r → IsCollinearTriple (f p) (f q) (f r)}
  one_mem' _ _ _ h := h
  mul_mem' hf hg _ _ _ h := hf _ _ _ (hg _ _ _ h)
  inv_mem' {f} hf p' q' r' h' := by
    rw [isCollinearTriple_iff] at h' ⊢
    have hfc := hf (f.symm p') (f.symm q') (-(f.symm p' + f.symm q')) (by simp)
    rw [isCollinearTriple_iff, f.apply_symm_apply, f.apply_symm_apply] at hfc
    have hfr : f (-(f.symm p' + f.symm q')) = r' := add_left_cancel (hfc.trans h'.symm)
    have hsymm : f.symm r' = -(f.symm p' + f.symm q') := by rw [← hfr, f.symm_apply_apply]
    change f.symm p' + f.symm q' + f.symm r' = 0; rw [hsymm]; abel

@[simp, grind =] theorem mem_collinearAutSubgroup_iff {E : Type*} [AddCommGroup E]
    {f : Equiv.Perm E} :
    f ∈ collinearAutSubgroup E ↔
      ∀ p q r : E, IsCollinearTriple p q r → IsCollinearTriple (f p) (f q) (f r) := Iff.rfl

end TranslationsAndSubgroups

section AffineAndCollinearAut

variable {E : Type*} [AddCommGroup E]

/-- Underlying permutation in `Equiv.Perm E` of an additive automorphism `τ : AddAut E`. -/
def addAutToPerm (τ : AddAut E) : Equiv.Perm E := τ.toEquiv

theorem addAutToPerm_def (τ : AddAut E) : addAutToPerm τ = τ.toEquiv := by rfl

@[simp, grind =] theorem addAutToPerm_apply (τ : AddAut E) (x : E) :
    addAutToPerm τ x = τ x := by rfl

@[simp] theorem addAutToPerm_zero : addAutToPerm (0 : AddAut E) = 1 := by ext x; rfl

@[simp] theorem addAutToPerm_add (τ σ : AddAut E) :
    addAutToPerm (τ + σ) = addAutToPerm τ * addAutToPerm σ := by ext x; rfl

@[simp] theorem addAutToPerm_neg (τ : AddAut E) :
    addAutToPerm (-τ) = (addAutToPerm τ)⁻¹ := by ext x; rfl

/-- `addAutToPerm : AddAut E → Equiv.Perm E` is injective. -/
theorem addAutToPerm_injective : Function.Injective (addAutToPerm (E := E)) :=
  fun _ _ h ↦ AddEquiv.ext fun x ↦ DFunLike.congr_fun h x

/-- Every additive automorphism fixes `0`, hence belongs to `pointedAutSubgroup E 0`. -/
theorem addAutToPerm_mem_pointedAutSubgroup (τ : AddAut E) :
    addAutToPerm τ ∈ pointedAutSubgroup E 0 := map_zero τ

/-- Conjugation action of `AddAut E` on translations:
$\tau \sigma_p \tau^{-1} = \sigma_{\tau(p)}$. -/
theorem addAutToPerm_conj_translationEquiv (τ : AddAut E) (p : E) :
    addAutToPerm τ * translationEquiv p * (addAutToPerm τ)⁻¹ = translationEquiv (τ p) := by
  ext x; change τ (p + τ.symm x) = τ p + x; simp

/-- Subgroup of affine automorphisms `T · G = {σ_p ∘ τ | p ∈ E, τ ∈ G}` in `Equiv.Perm E`. -/
def affineAutSubgroup (G : AddSubgroup (AddAut E)) : Subgroup (Equiv.Perm E) where
  carrier := {f | ∃ (p : E) (τ : AddAut E), τ ∈ G ∧ f = translationEquiv p * addAutToPerm τ}
  one_mem' := ⟨0, 0, G.zero_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨p, τ, hτ, rfl⟩ ⟨q, σ, hσ, rfl⟩
    refine ⟨p + τ q, τ + σ, G.add_mem hτ hσ, ?_⟩; ext x; simp
  inv_mem' := by
    rintro _ ⟨p, τ, hτ, rfl⟩
    refine ⟨τ.symm (-p), -τ, G.neg_mem hτ, ?_⟩
    rw [mul_inv_rev, ← addAutToPerm_neg]; ext x
    change τ.symm (-p + x) = τ.symm (-p) + τ.symm x; exact map_add τ.symm (-p) x

@[simp, grind =] theorem mem_affineAutSubgroup_iff {G : AddSubgroup (AddAut E)}
    {f : Equiv.Perm E} :
    f ∈ affineAutSubgroup G ↔
      ∃ (p : E) (τ : AddAut E), τ ∈ G ∧ f = translationEquiv p * addAutToPerm τ := Iff.rfl

/-- An element of `affineAutSubgroup G` fixes `0` iff it lies in the image of `G`. -/
theorem mem_affineAutSubgroup_and_pointedAutSubgroup_iff {G : AddSubgroup (AddAut E)}
    {f : Equiv.Perm E} :
    f ∈ affineAutSubgroup G ∧ f ∈ pointedAutSubgroup E 0 ↔ ∃ τ ∈ G, f = addAutToPerm τ := by
  refine ⟨?_, fun ⟨τ, hτ, h⟩ ↦ ⟨⟨0, τ, hτ, by simp [h]⟩, h ▸ addAutToPerm_mem_pointedAutSubgroup τ⟩⟩
  rintro ⟨⟨p, τ, hτ, rfl⟩, h0⟩
  have hp : p = 0 := by simpa [Equiv.Perm.mul_apply] using h0
  subst hp; exact ⟨τ, hτ, by simp⟩

/-- Action homomorphism `Multiplicative G →* MulAut (Multiplicative E)`. -/
def affineActionHom (G : AddSubgroup (AddAut E)) :
    Multiplicative G →* MulAut (Multiplicative E) where
  toFun τ := AddEquiv.toMultiplicative (Multiplicative.toAdd τ).val
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem affineActionHom_apply (G : AddSubgroup (AddAut E))
    (τ : Multiplicative G) (x : Multiplicative E) :
    affineActionHom G τ x =
      Multiplicative.ofAdd ((Multiplicative.toAdd τ).val (Multiplicative.toAdd x)) := by rfl

/-- **Semidirect product isomorphism** identifying `affineAutSubgroup G` with $T \rtimes G$. -/
def affineAutSemidirectMulEquiv (G : AddSubgroup (AddAut E)) :
    Multiplicative E ⋊[affineActionHom G] Multiplicative G ≃* affineAutSubgroup G where
  toFun x :=
    ⟨translationEquiv (Multiplicative.toAdd x.left) *
        addAutToPerm (Multiplicative.toAdd x.right).val,
      ⟨Multiplicative.toAdd x.left, (Multiplicative.toAdd x.right).val,
        (Multiplicative.toAdd x.right).property, rfl⟩⟩
  invFun f :=
    let τ : AddAut E :=
      { toFun := fun x ↦ f.val x - f.val 0
        invFun := fun y ↦ f.val.symm (f.val 0 + y)
        left_inv := fun x ↦ by simp [add_sub_cancel]
        right_inv := fun y ↦ by simp [add_sub_cancel_left]
        map_add' := fun x y ↦ by
          rcases f.property with ⟨p, σ, _, hf⟩; simp [hf, Equiv.Perm.mul_apply] }
    have hτG : τ ∈ G := by
      rcases f.property with ⟨p, σ, hσ, hf⟩
      have heq : τ = σ := by ext x; simp [τ, hf, Equiv.Perm.mul_apply]
      rwa [heq]
    ⟨Multiplicative.ofAdd (f.val 0), Multiplicative.ofAdd ⟨τ, hτG⟩⟩
  left_inv x := by
    rcases x with ⟨a, b⟩
    apply SemidirectProduct.ext
    · simp [Equiv.Perm.mul_apply]
    · apply Multiplicative.toAdd.injective; apply Subtype.ext; ext y; simp [Equiv.Perm.mul_apply]
  right_inv f := by rcases f with ⟨f, p, σ, hσ, rfl⟩; ext x; simp [Equiv.Perm.mul_apply]
  map_mul' x y := by ext z; simp

@[simp, grind =] theorem affineAutSemidirectMulEquiv_apply (G : AddSubgroup (AddAut E))
    (x : Multiplicative E ⋊[affineActionHom G] Multiplicative G) :
    (affineAutSemidirectMulEquiv G x : Equiv.Perm E) =
      translationEquiv (Multiplicative.toAdd x.left) *
        addAutToPerm (Multiplicative.toAdd x.right).val := by rfl

/-- A permutation belongs to `collinearAutSubgroup E` iff it preserves and reflects
`IsCollinearTriple`. -/
theorem mem_collinearAutSubgroup_iff_forall_iff {f : Equiv.Perm E} :
    f ∈ collinearAutSubgroup E ↔
      ∀ p q r : E, IsCollinearTriple p q r ↔ IsCollinearTriple (f p) (f q) (f r) := by
  refine ⟨fun hf p q r ↦ ⟨hf p q r, fun h ↦ ?_⟩, fun hf p q r h ↦ (hf p q r).mp h⟩
  simpa using (collinearAutSubgroup E).inv_mem hf (f p) (f q) (f r) h

/-- **Collinearity-preserving basepoint-fixing permutations are group automorphisms**: any
`f ∈ collinearAutSubgroup E` with `f 0 = 0` is an `AddAut E`. -/
def addEquivOfCollinearEquiv {f : Equiv.Perm E} (hf : f ∈ collinearAutSubgroup E) (h0 : f 0 = 0) :
    AddAut E where
  toEquiv := f
  map_add' p q := by
    have hneg : ∀ x : E, f (-x) = -f x := fun x ↦ by
      have hx := hf x (-x) 0 (by simp)
      rw [isCollinearTriple_iff, h0, add_zero] at hx
      exact eq_neg_of_add_eq_zero_right hx
    have hpq := hf p q (-(p + q)) (by rw [isCollinearTriple_iff]; abel)
    rw [isCollinearTriple_iff, hneg (p + q)] at hpq
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hpq)).symm

@[simp, grind =] theorem addEquivOfCollinearEquiv_apply {f : Equiv.Perm E}
    (hf : f ∈ collinearAutSubgroup E) (h0 : f 0 = 0) (x : E) :
    addEquivOfCollinearEquiv hf h0 x = f x := by rfl

/-- Every additive automorphism preserves collinear triples. -/
theorem addAutToPerm_mem_collinearAutSubgroup (τ : AddAut E) :
    addAutToPerm τ ∈ collinearAutSubgroup E := fun p q r h ↦ by
  rw [isCollinearTriple_iff] at h ⊢; change τ p + τ q + τ r = 0
  rw [← map_add, ← map_add, h, map_zero]

/-- **3-torsion translation criterion**: `σ_p ∘ τ` preserves collinearity iff `3 • p = 0`. -/
theorem translationEquiv_mul_addAutToPerm_mem_collinearAutSubgroup_iff (p : E) (τ : AddAut E) :
    translationEquiv p * addAutToPerm τ ∈ collinearAutSubgroup E ↔ 3 • p = 0 := by
  constructor
  · intro hf
    have h0 := hf 0 0 0 (by simp)
    rw [isCollinearTriple_iff] at h0
    simp only [Equiv.Perm.mul_apply, addAutToPerm_apply, map_zero, translationEquiv_apply,
      add_zero] at h0
    rw [three_nsmul, ← add_assoc]; exact h0
  · intro hp x y z hxyz
    rw [isCollinearTriple_iff] at hxyz ⊢
    simp only [Equiv.Perm.mul_apply, addAutToPerm_apply, translationEquiv_apply]
    have hsum : (p + τ x) + (p + τ y) + (p + τ z) = 3 • p + τ (x + y + z) := by
      simp only [three_nsmul, map_add]; abel
    rw [hsum, hp, hxyz, map_zero, add_zero]

/-- Complete classification of `collinearAutSubgroup E`: a permutation preserves collinearity iff
it equals `σ_p ∘ τ` with `3 • p = 0` and `τ : AddAut E`. -/
theorem mem_collinearAutSubgroup_iff_exists_torsion (f : Equiv.Perm E) :
    f ∈ collinearAutSubgroup E ↔
      ∃ (p : E) (τ : AddAut E), 3 • p = 0 ∧ f = translationEquiv p * addAutToPerm τ := by
  constructor
  · intro hf
    set p := f 0
    have hp : 3 • p = 0 := by
      have h0 := hf 0 0 0 (by simp)
      rw [isCollinearTriple_iff] at h0; rw [three_nsmul, ← add_assoc]; exact h0
    have htrans : translationEquiv (-p) ∈ collinearAutSubgroup E := by
      simpa using (translationEquiv_mul_addAutToPerm_mem_collinearAutSubgroup_iff (-p) 0).mpr
        (by rw [smul_neg, hp, neg_zero])
    set g : Equiv.Perm E := translationEquiv (-p) * f
    have hg : g ∈ collinearAutSubgroup E := (collinearAutSubgroup E).mul_mem htrans hf
    have hg0 : g 0 = 0 := by simp [g, p, Equiv.Perm.mul_apply]
    refine ⟨p, addEquivOfCollinearEquiv hg hg0, hp, ?_⟩; ext x; simp [g]
  · rintro ⟨p, τ, hp, rfl⟩
    exact (translationEquiv_mul_addAutToPerm_mem_collinearAutSubgroup_iff p τ).mpr hp

end AffineAndCollinearAut

section PointedAutOrder

variable {R : Type*} [Ring R] [DecidableEq R]

/-- Classical order $|\mathrm{Aut}_k(E, o)|$ in characteristic $\ne 2, 3$: $6$ if $j = 0$, $4$ if
$j = 1728 \ne 0$, and $2$ otherwise. -/
def pointedAutOrder (j : R) : ℕ := if j = 0 then 6 else if j = 1728 then 4 else 2

theorem pointedAutOrder_def (j : R) :
    pointedAutOrder j = if j = 0 then 6 else if j = 1728 then 4 else 2 := by rfl

@[simp] theorem pointedAutOrder_zero : pointedAutOrder (0 : R) = 6 := by simp [pointedAutOrder_def]

theorem pointedAutOrder_1728 (h1728 : (1728 : R) ≠ 0) : pointedAutOrder (1728 : R) = 4 := by
  simp [pointedAutOrder_def, h1728]

theorem pointedAutOrder_of_ne {j : R} (h0 : j ≠ 0) (h1728 : j ≠ 1728) :
    pointedAutOrder j = 2 := by simp [pointedAutOrder_def, h0, h1728]

theorem pointedAutOrder_pos (j : R) : 0 < pointedAutOrder j := by
  rw [pointedAutOrder_def]; split_ifs <;> decide

theorem pointedAutOrder_dvd_twelve (j : R) : pointedAutOrder j ∣ 12 := by
  rw [pointedAutOrder_def]; split_ifs <;> decide

end PointedAutOrder

/-! ### 4. Explicit Hesse Pointed Automorphism Generators of Orders 2, 6, 4 -/

section Generators

private theorem mk_eq_mk_of_smul {K : Type*} [Field K] {v w : Fin 3 → K} {hv : v ≠ 0} {hw : w ≠ 0}
    {c : K} (hc : c ≠ 0) (h : c • w = v) :
    Projectivization.mk K v hv = Projectivization.mk K w hw :=
  (Projectivization.mk_eq_mk_iff K v w hv hw).mpr ⟨Units.mk0 c hc, by simpa using h⟩

private theorem orderOf_eq_four_of {G : Type*} [Group G] {g : G} (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) :
    orderOf g = 4 := by
  have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases hn : orderOf g
  · exact absurd (by simpa [hn] using pow_orderOf_eq_one g : g = 1) (fun h1 ↦ h2 (by simp [h1]))
  · exact absurd (by simpa [hn] using pow_orderOf_eq_one g) h2
  · omega
  · rfl

private theorem orderOf_eq_six_of {G : Type*} [Group G] {g : G} (h6 : g ^ 6 = 1) (h2 : g ^ 2 ≠ 1)
    (h3 : g ^ 3 ≠ 1) : orderOf g = 6 := by
  have hdvd : orderOf g ∣ 6 := orderOf_dvd_of_pow_eq_one h6
  have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf g ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases hn : orderOf g
  · exact absurd (by simpa [hn] using pow_orderOf_eq_one g : g = 1) (fun h1 ↦ h2 (by simp [h1]))
  · exact absurd (by simpa [hn] using pow_orderOf_eq_one g) h2
  · exact absurd (by simpa [hn] using pow_orderOf_eq_one g) h3
  · omega
  · omega
  · rfl

/-- General order-2 Hesse pointed automorphism $\tau_{\mathrm{gen}}(a, b, c) = (b, a, c)$. -/
def tauGenEquiv {R : Type*} [Semiring R] : (Fin 3 → R) ≃ₗ[R] (Fin 3 → R) where
  toFun v := ![v 1, v 0, v 2]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun v := ![v 1, v 0, v 2]
  left_inv _ := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem tauGenEquiv_apply {R : Type*} [Semiring R] (v : Fin 3 → R) :
    tauGenEquiv v = ![v 1, v 0, v 2] := by rfl

@[simp] theorem tauGenEquiv_symm {R : Type*} [Semiring R] :
    (tauGenEquiv (R := R)).symm = tauGenEquiv := by rfl

/-- `tauGenEquiv` preserves `H.cubicForm` identically for every Hesse curve `H`. -/
theorem cubicForm_tauGenEquiv {R : Type*} [CommRing R] (H : HesseCurve R) (v : Fin 3 → R) :
    H.cubicForm (tauGenEquiv v 0) (tauGenEquiv v 1) (tauGenEquiv v 2) =
      H.cubicForm (v 0) (v 1) (v 2) := H.cubicForm_swap_fst_snd (v 0) (v 1) (v 2)

/-- `tauGenEquiv` preserves `H.projLocus` for every Hesse curve `H` over a field. -/
theorem image_projLocus_tauGenEquiv {K : Type*} [Field K] (H : HesseCurve K) :
    Projectivization.mapEquiv tauGenEquiv '' H.projLocus = H.projLocus :=
  image_projLocus_of_equiv tauGenEquiv fun v ↦ by
    rw [homogEquation_iff_cubicForm_eq_zero, homogEquation_iff_cubicForm_eq_zero,
      cubicForm_tauGenEquiv]

/-- `tauGenEquiv` fixes the base-locus origin flex `[1 : -1 : 0]`. -/
theorem mapEquiv_tauGenEquiv_origin {K : Type*} [Field K] (ζ : K) :
    Projectivization.mapEquiv tauGenEquiv (torsionFlexPoint ζ (0, 0)) =
      torsionFlexPoint ζ (0, 0) := by
  rw [torsionFlexPoint_def, Projectivization.mapEquiv_mk]
  exact mk_eq_mk_of_smul (c := (-1 : K)) (neg_ne_zero.mpr one_ne_zero)
    (by ext i; fin_cases i <;> simp)

/-- The projective equivalence induced by `tauGenEquiv` has exact order `2`. -/
theorem orderOf_mapEquiv_tauGenEquiv {K : Type*} [Field K] :
    orderOf (Projectivization.mapEquiv (tauGenEquiv (R := K))) = 2 := by
  refine orderOf_eq_prime ?_ ?_
  · rw [sq]; ext p; induction p using Projectivization.ind with | h v hv =>
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Projectivization.mapEquiv_mk]
    exact mk_eq_mk_of_smul (c := (1 : K)) one_ne_zero (by ext i; fin_cases i <;> simp)
  · intro h
    have hv : (![1, 0, 0] : Fin 3 → K) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hpt := DFunLike.congr_fun h (Projectivization.mk K ![1, 0, 0] hv)
    rw [Projectivization.mapEquiv_mk, Equiv.Perm.one_apply] at hpt
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hpt
    exact u.ne_zero (by simpa [Units.smul_def] using congrFun hu 0)

/-- Order-6 Hesse pointed automorphism $\tau_0(a, b, c) = (b, a, \zeta c)$ at $\mu = 0$
($j = 0$). -/
def tauZeroEquiv {R : Type*} [CommRing R] {ζ : R} (hζ : ζ ^ 3 = 1) :
    (Fin 3 → R) ≃ₗ[R] (Fin 3 → R) where
  toFun v := ![v 1, v 0, ζ * v 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm]
  invFun v := ![v 1, v 0, ζ ^ 2 * v 2]
  left_inv v := by ext i; fin_cases i <;> simp; linear_combination v 2 * hζ
  right_inv v := by ext i; fin_cases i <;> simp; linear_combination v 2 * hζ

@[simp, grind =] theorem tauZeroEquiv_apply {R : Type*} [CommRing R] {ζ : R} (hζ : ζ ^ 3 = 1)
    (v : Fin 3 → R) : tauZeroEquiv hζ v = ![v 1, v 0, ζ * v 2] := by rfl

@[simp] theorem tauZeroEquiv_symm_apply {R : Type*} [CommRing R] {ζ : R} (hζ : ζ ^ 3 = 1)
    (v : Fin 3 → R) : (tauZeroEquiv hζ).symm v = ![v 1, v 0, ζ ^ 2 * v 2] := by rfl

/-- `tauZeroEquiv` preserves `(HesseCurve.mk 0).cubicForm` identically. -/
theorem cubicForm_tauZeroEquiv {R : Type*} [CommRing R] {ζ : R} (hζ : ζ ^ 3 = 1) (v : Fin 3 → R) :
    (HesseCurve.mk 0).cubicForm (tauZeroEquiv hζ v 0) (tauZeroEquiv hζ v 1) (tauZeroEquiv hζ v 2) =
      (HesseCurve.mk 0).cubicForm (v 0) (v 1) (v 2) := by
  simp only [cubicForm_def, tauZeroEquiv_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linear_combination v 2 ^ 3 * hζ

/-- `tauZeroEquiv` preserves `(HesseCurve.mk 0).projLocus`. -/
theorem image_projLocus_tauZeroEquiv {K : Type*} [Field K] {ζ : K} (hζ : ζ ^ 3 = 1) :
    Projectivization.mapEquiv (tauZeroEquiv hζ) '' (HesseCurve.mk 0).projLocus =
      (HesseCurve.mk 0).projLocus :=
  image_projLocus_of_equiv (tauZeroEquiv hζ) fun v ↦ by
    rw [homogEquation_iff_cubicForm_eq_zero, homogEquation_iff_cubicForm_eq_zero,
      cubicForm_tauZeroEquiv]

/-- `tauZeroEquiv` fixes the base-locus origin flex `[1 : -1 : 0]`. -/
theorem mapEquiv_tauZeroEquiv_origin {K : Type*} [Field K] {ζ : K} (hζ : ζ ^ 3 = 1) :
    Projectivization.mapEquiv (tauZeroEquiv hζ) (torsionFlexPoint ζ (0, 0)) =
      torsionFlexPoint ζ (0, 0) := by
  rw [torsionFlexPoint_def, Projectivization.mapEquiv_mk]
  exact mk_eq_mk_of_smul (c := (-1 : K)) (neg_ne_zero.mpr one_ne_zero)
    (by ext i; fin_cases i <;> simp)

/-- When `3 ≠ 0` and $\zeta^2 + \zeta + 1 = 0$, `tauZeroEquiv` has projective order `6`. -/
theorem orderOf_mapEquiv_tauZeroEquiv {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    orderOf (Projectivization.mapEquiv
      (tauZeroEquiv (pow_three_eq_one_of_sq_add_self_add_one hζ))) = 6 := by
  have hζ3 := pow_three_eq_one_of_sq_add_self_add_one hζ
  set g := Projectivization.mapEquiv (tauZeroEquiv hζ3)
  have hg3 : g ^ 3 = Projectivization.mapEquiv tauGenEquiv := by
    rw [pow_succ, sq]; ext p; induction p using Projectivization.ind with | h v hv =>
    simp only [Equiv.Perm.mul_apply, g, Projectivization.mapEquiv_mk]
    exact mk_eq_mk_of_smul (c := (1 : K)) one_ne_zero
      (by ext i; fin_cases i <;> simp; linear_combination -v 2 * hζ3)
  refine orderOf_eq_six_of ?_ ?_ ?_
  · rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hg3, ← orderOf_mapEquiv_tauGenEquiv (K := K)]
    exact pow_orderOf_eq_one _
  · intro h
    have hv : (![1, 0, 1] : Fin 3 → K) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hpt := DFunLike.congr_fun h (Projectivization.mk K ![1, 0, 1] hv)
    rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Projectivization.mapEquiv_mk,
      Projectivization.mapEquiv_mk] at hpt
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hpt
    have h0 := congrFun hu 0; have h2' := congrFun hu 2
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, tauZeroEquiv_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_one] at h0 h2'
    exact (three_roots_pairwise_ne h3 hζ).2.2 (by rw [← h0, h2', sq])
  · rw [hg3]; intro h
    have := orderOf_mapEquiv_tauGenEquiv (K := K); rw [h, orderOf_one] at this; omega

/-- Order-4 (in $\mathrm{PGL}_3(K)$) Hesse pointed automorphism
$\tau_{1728}(a, b, c) = (\zeta^2 a + \zeta b + c,\; \zeta a + \zeta^2 b + c,\; a + b + c)$
at $\mu = 1 + s$ ($s^2 = 3$, $j = 1728$). -/
def tau1728Equiv {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) where
  toFun v := ![ζ ^ 2 * v 0 + ζ * v 1 + v 2, ζ * v 0 + ζ ^ 2 * v 1 + v 2, v 0 + v 1 + v 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
  invFun v := ![3⁻¹ * (ζ * v 0 + ζ ^ 2 * v 1 + v 2), 3⁻¹ * (ζ ^ 2 * v 0 + ζ * v 1 + v 2),
    3⁻¹ * (v 0 + v 1 + v 2)]
  left_inv v := by
    ext i; fin_cases i <;> simp <;> field_simp [h3] <;> grobner
  right_inv v := by
    ext i; fin_cases i <;> simp <;> field_simp [h3] <;> grobner

@[simp, grind =] theorem tau1728Equiv_apply {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (v : Fin 3 → K) :
    tau1728Equiv h3 hζ v =
      ![ζ ^ 2 * v 0 + ζ * v 1 + v 2, ζ * v 0 + ζ ^ 2 * v 1 + v 2, v 0 + v 1 + v 2] := by rfl

@[simp] theorem tau1728Equiv_symm_apply {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (v : Fin 3 → K) :
    (tau1728Equiv h3 hζ).symm v =
      ![3⁻¹ * (ζ * v 0 + ζ ^ 2 * v 1 + v 2), 3⁻¹ * (ζ ^ 2 * v 0 + ζ * v 1 + v 2),
        3⁻¹ * (v 0 + v 1 + v 2)] := by rfl

/-- When $s^2 = 3$ and $\zeta^2 + \zeta + 1 = 0$, `tau1728Equiv` scales $F_{1+s}$ by $-3s$. -/
theorem cubicForm_tau1728Equiv {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ζ s : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hs : s ^ 2 = 3) (v : Fin 3 → K) :
    (HesseCurve.mk (1 + s)).cubicForm (tau1728Equiv h3 hζ v 0) (tau1728Equiv h3 hζ v 1)
        (tau1728Equiv h3 hζ v 2) =
      -3 * s * (HesseCurve.mk (1 + s)).cubicForm (v 0) (v 1) (v 2) := by
  simp only [cubicForm_def, tau1728Equiv_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; grobner

/-- When `3 ≠ 0`, $\zeta^2 + \zeta + 1 = 0$, and $s^2 = 3$, `tau1728Equiv` preserves
`(HesseCurve.mk (1 + s)).projLocus`. -/
theorem image_projLocus_tau1728Equiv {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ζ s : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hs : s ^ 2 = 3) :
    Projectivization.mapEquiv (tau1728Equiv h3 hζ) '' (HesseCurve.mk (1 + s)).projLocus =
      (HesseCurve.mk (1 + s)).projLocus := by
  have hs0 : s ≠ 0 := fun h ↦ h3 (by rw [← hs, h]; ring)
  have hcoeff : (-3 : K) * s ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h3) hs0
  refine image_projLocus_of_equiv (tau1728Equiv h3 hζ) fun v ↦ ?_
  rw [homogEquation_iff_cubicForm_eq_zero, homogEquation_iff_cubicForm_eq_zero,
    cubicForm_tau1728Equiv h3 hζ hs]
  exact mul_eq_zero_iff_left hcoeff

/-- `tau1728Equiv` fixes the base-locus origin flex `[1 : -1 : 0]`. -/
theorem mapEquiv_tau1728Equiv_origin {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Projectivization.mapEquiv (tau1728Equiv h3 hζ) (torsionFlexPoint ζ (0, 0)) =
      torsionFlexPoint ζ (0, 0) := by
  rw [torsionFlexPoint_def, Projectivization.mapEquiv_mk]
  have hne : ζ ^ 2 - ζ ≠ 0 := sub_ne_zero.mpr (three_roots_pairwise_ne h3 hζ).2.1.symm
  exact mk_eq_mk_of_smul hne (by ext i; fin_cases i <;> simp <;> ring)

/-- Applying `tau1728Equiv` twice equals scalar multiplication by `3` composed with
`tauGenEquiv`. -/
theorem tau1728Equiv_sq {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (v : Fin 3 → K) :
    tau1728Equiv h3 hζ (tau1728Equiv h3 hζ v) = (3 : K) • tauGenEquiv v := by
  ext i; fin_cases i <;> simp <;> grobner

/-- The projective equivalence induced by `tau1728Equiv` has exact order `4`. -/
theorem orderOf_mapEquiv_tau1728Equiv {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    orderOf (Projectivization.mapEquiv (tau1728Equiv h3 hζ)) = 4 := by
  set g := Projectivization.mapEquiv (tau1728Equiv h3 hζ)
  have hg2 : g ^ 2 = Projectivization.mapEquiv tauGenEquiv := by
    rw [sq]; ext p; induction p using Projectivization.ind with | h v hv =>
    simp only [Equiv.Perm.mul_apply, g, Projectivization.mapEquiv_mk]
    exact mk_eq_mk_of_smul h3 (tau1728Equiv_sq h3 hζ v).symm
  refine orderOf_eq_four_of ?_ ?_
  · rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hg2, ← orderOf_mapEquiv_tauGenEquiv (K := K)]
    exact pow_orderOf_eq_one _
  · rw [hg2]; intro h
    have := orderOf_mapEquiv_tauGenEquiv (K := K); rw [h, orderOf_one] at this; omega

/-- Projective general linear group class in $\mathrm{PGL}_3(K)$ for `e : (Fin 3 → K) ≃ₗ[K] _`. -/
def pglOfLinearEquiv {K : Type*} [Field K] (e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) :
    LinearMap.ProjGenLinGroup K (Fin 3 → K) :=
  LinearMap.ProjGenLinGroup.mk K (Fin 3 → K)
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin 3 → K)).symm e)

theorem pglOfLinearEquiv_def {K : Type*} [Field K] (e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) :
    pglOfLinearEquiv e = LinearMap.ProjGenLinGroup.mk K (Fin 3 → K)
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin 3 → K)).symm e) := by rfl

@[simp, grind =] theorem pglOfLinearEquiv_smul {K : Type*} [Field K]
    (e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) (p : Projectivization K (Fin 3 → K)) :
    pglOfLinearEquiv e • p = Projectivization.mapEquiv e p := by
  rw [pglOfLinearEquiv_def, Projectivization.projGenLinGroup_mk_smul,
    Projectivization.generalLinearGroup_smul_def, Projectivization.mapEquiv_apply]; rfl

/-- By faithfulness of $\mathrm{PGL}_3(K)$ on $\mathbb{P}^2(K)$, the group order of
`pglOfLinearEquiv e` equals `orderOf (Projectivization.mapEquiv e)`. -/
theorem orderOf_pglOfLinearEquiv {K : Type*} [Field K] (e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) :
    orderOf (pglOfLinearEquiv e) = orderOf (Projectivization.mapEquiv e) := by
  have hinj : Function.Injective (MulAction.toPermHom (LinearMap.ProjGenLinGroup K (Fin 3 → K))
      (Projectivization K (Fin 3 → K))) := fun _ _ h ↦ eq_of_smul_eq_smul (DFunLike.congr_fun h)
  rw [← orderOf_injective _ hinj (pglOfLinearEquiv e)]
  have heq : MulAction.toPermHom (LinearMap.ProjGenLinGroup K (Fin 3 → K))
      (Projectivization K (Fin 3 → K)) (pglOfLinearEquiv e) = Projectivization.mapEquiv e := by
    ext p; exact pglOfLinearEquiv_smul e p
  rw [heq]

theorem orderOf_pglOfLinearEquiv_tauGenEquiv {K : Type*} [Field K] :
    orderOf (pglOfLinearEquiv (tauGenEquiv (R := K))) = 2 := by
  rw [orderOf_pglOfLinearEquiv, orderOf_mapEquiv_tauGenEquiv]

theorem orderOf_pglOfLinearEquiv_tauZeroEquiv {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    orderOf (pglOfLinearEquiv
      (tauZeroEquiv (pow_three_eq_one_of_sq_add_self_add_one hζ))) = 6 := by
  rw [orderOf_pglOfLinearEquiv, orderOf_mapEquiv_tauZeroEquiv h3 hζ]

theorem orderOf_pglOfLinearEquiv_tau1728Equiv {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    orderOf (pglOfLinearEquiv (tau1728Equiv h3 hζ)) = 4 := by
  rw [orderOf_pglOfLinearEquiv, orderOf_mapEquiv_tau1728Equiv h3 hζ]

end Generators

/-! ### 5. Induced 3-Torsion Automorphisms on $(\mathbb{Z}/3\mathbb{Z})^2$ and Witnesses -/

section TorsionActions

/-- Induced order-2 negation automorphism $(x, y) \mapsto (-x, -y)$ on
$(\mathbb{Z}/3\mathbb{Z})^2$. -/
def torsionAutGen : AddAut (ZMod 3 × ZMod 3) where
  toFun p := (-p.1, -p.2); invFun p := (-p.1, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [add_comm]

@[simp, grind =] theorem torsionAutGen_apply (p : ZMod 3 × ZMod 3) :
    torsionAutGen p = (-p.1, -p.2) := by rfl

/-- `torsionAutGen` has exact order `2`. -/
theorem addOrderOf_torsionAutGen : addOrderOf torsionAutGen = 2 := by
  refine addOrderOf_eq_prime (by rw [two_nsmul]; ext p <;> simp) fun h ↦ ?_
  have := DFunLike.congr_fun h (1, 0); revert this; decide

/-- Induced order-6 automorphism $(x, y) \mapsto (-x - y, -y)$ on $(\mathbb{Z}/3\mathbb{Z})^2$. -/
def torsionAutZero : AddAut (ZMod 3 × ZMod 3) where
  toFun p := (-p.1 - p.2, -p.2); invFun p := (-p.1 + p.2, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp <;> ring

@[simp, grind =] theorem torsionAutZero_apply (p : ZMod 3 × ZMod 3) :
    torsionAutZero p = (-p.1 - p.2, -p.2) := by rfl

/-- `torsionAutZero` has exact order `6`. -/
theorem addOrderOf_torsionAutZero : addOrderOf torsionAutZero = 6 := by
  have h6 : 6 • torsionAutZero = 0 := by
    have h6' : torsionAutZero + torsionAutZero + torsionAutZero +
        torsionAutZero + torsionAutZero + torsionAutZero = 0 := by
      ext ⟨x, y⟩ <;> fin_cases x <;> fin_cases y <;> decide
    simpa [succ_nsmul, zero_nsmul, zero_add] using h6'
  have hdvd : addOrderOf torsionAutZero ∣ 6 := addOrderOf_dvd_of_nsmul_eq_zero h6
  have h2ne : 2 • torsionAutZero ≠ 0 := fun h ↦ by
    have := DFunLike.congr_fun h (0, 1); revert this; decide
  have h3ne : 3 • torsionAutZero ≠ 0 := fun h ↦ by
    have := DFunLike.congr_fun h (1, 0); revert this; decide
  have hpos : 0 < addOrderOf torsionAutZero := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : addOrderOf torsionAutZero ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases hn : addOrderOf torsionAutZero
  · exact absurd (by simpa [hn] using addOrderOf_nsmul_eq_zero torsionAutZero :
      torsionAutZero = 0) (fun h0 ↦ h2ne (by simp [h0]))
  · exact absurd (by simpa [hn] using addOrderOf_nsmul_eq_zero torsionAutZero) h2ne
  · exact absurd (by simpa [hn] using addOrderOf_nsmul_eq_zero torsionAutZero) h3ne
  · omega
  · omega
  · rfl

/-- Induced order-4 automorphism $(x, y) \mapsto (-y, x)$ on $(\mathbb{Z}/3\mathbb{Z})^2$. -/
def torsionAut1728 : AddAut (ZMod 3 × ZMod 3) where
  toFun p := (-p.2, p.1); invFun p := (p.2, -p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [add_comm]

@[simp, grind =] theorem torsionAut1728_apply (p : ZMod 3 × ZMod 3) :
    torsionAut1728 p = (-p.2, p.1) := by rfl

/-- `torsionAut1728` has exact order `4`. -/
theorem addOrderOf_torsionAut1728 : addOrderOf torsionAut1728 = 4 := by
  have h4 : 4 • torsionAut1728 = 0 := by
    have h4' : torsionAut1728 + torsionAut1728 + torsionAut1728 + torsionAut1728 = 0 := by
      ext ⟨x, y⟩ <;> fin_cases x <;> fin_cases y <;> decide
    simpa [succ_nsmul, zero_nsmul, zero_add] using h4'
  have hdvd : addOrderOf torsionAut1728 ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero h4
  have h2ne : 2 • torsionAut1728 ≠ 0 := fun h ↦ by
    have := DFunLike.congr_fun h (1, 0); revert this; decide
  have hpos : 0 < addOrderOf torsionAut1728 := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : addOrderOf torsionAut1728 ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases hn : addOrderOf torsionAut1728
  · exact absurd (by simpa [hn] using addOrderOf_nsmul_eq_zero torsionAut1728 :
      torsionAut1728 = 0) (fun h0 ↦ h2ne (by simp [h0]))
  · exact absurd (by simpa [hn] using addOrderOf_nsmul_eq_zero torsionAut1728) h2ne
  · omega
  · rfl

private theorem zmod3_n1 : (-1 : ZMod 3) = 2 := by decide

private theorem zmod3_n2 : (-2 : ZMod 3) = 1 := by decide

private theorem zmod3_12 : (1 : ZMod 3) - 2 = 2 := by decide

private theorem zmod3_21 : (2 : ZMod 3) - 1 = 1 := by decide

/-- Compatibility of `tauGenEquiv` with `torsionAutGen` on all nine Hesse 3-torsion flexes. -/
theorem mapEquiv_tauGenEquiv_torsionFlexPoint {K : Type*} [Field K] {ζ : K} (hζ : ζ ^ 3 = 1)
    (q : ZMod 3 × ZMod 3) :
    Projectivization.mapEquiv tauGenEquiv (torsionFlexPoint ζ q) =
      torsionFlexPoint ζ (torsionAutGen q) := by
  have hζ0 : ζ ≠ 0 := fun h ↦ zero_ne_one (by rw [← hζ, h, zero_pow three_ne_zero])
  rcases q with ⟨x, y⟩
  rw [torsionFlexPoint_def, torsionFlexPoint_def, Projectivization.mapEquiv_mk]
  have hc : -(if x = 0 then (1 : K) else if x = 1 then ζ else ζ ^ 2) ≠ 0 := by
    split_ifs <;> exact neg_ne_zero.mpr (by first | exact one_ne_zero | exact hζ0 |
      exact pow_ne_zero 2 hζ0)
  refine mk_eq_mk_of_smul hc ?_
  have h12 : ζ * ζ ^ 2 = 1 := by linear_combination hζ
  have h21 : ζ ^ 2 * ζ = 1 := by linear_combination hζ
  induction x using zmod3_cases <;> induction y using zmod3_cases <;>
    (ext k; fin_cases k <;> simp [zmod3_n1, zmod3_n2, zmod3_20, zmod3_21_ne, h12, h21])

/-- Compatibility of `tauZeroEquiv` with `torsionAutZero` on all nine Hesse 3-torsion flexes. -/
theorem mapEquiv_tauZeroEquiv_torsionFlexPoint {K : Type*} [Field K] {ζ : K} (hζ : ζ ^ 3 = 1)
    (q : ZMod 3 × ZMod 3) :
    Projectivization.mapEquiv (tauZeroEquiv hζ) (torsionFlexPoint ζ q) =
      torsionFlexPoint ζ (torsionAutZero q) := by
  have hζ0 : ζ ≠ 0 := fun h ↦ zero_ne_one (by rw [← hζ, h, zero_pow three_ne_zero])
  rcases q with ⟨x, y⟩
  rw [torsionFlexPoint_def, torsionFlexPoint_def, Projectivization.mapEquiv_mk]
  let w : K := if x = 0 then 1 else if x = 1 then ζ else ζ ^ 2
  have hw0 : w ≠ 0 := by
    dsimp [w]; split_ifs <;> first | exact one_ne_zero | exact hζ0 | exact pow_ne_zero 2 hζ0
  have hc : (if y = 1 then -(ζ * w) else -w) ≠ 0 := by
    split_ifs <;> exact neg_ne_zero.mpr (by first | exact mul_ne_zero hζ0 hw0 | exact hw0)
  refine mk_eq_mk_of_smul hc ?_
  dsimp [w]
  have h12 : ζ * ζ ^ 2 = 1 := by linear_combination hζ
  have h21 : ζ ^ 2 * ζ = 1 := by linear_combination hζ
  have h111 : ζ * ζ * ζ = 1 := by linear_combination hζ
  have h22 : ζ ^ 2 * ζ ^ 2 = ζ := by linear_combination ζ * hζ
  induction x using zmod3_cases <;> induction y using zmod3_cases <;>
    (ext k; fin_cases k <;>
      simp [zmod3_n1, zmod3_n2, zmod3_12, zmod3_21, zmod3_20, zmod3_21_ne, h12, h21, h111, h22])

/-- Compatibility of `tau1728Equiv` with `torsionAut1728` on all nine Hesse 3-torsion flexes. -/
theorem mapEquiv_tau1728Equiv_torsionFlexPoint {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (q : ZMod 3 × ZMod 3) :
    Projectivization.mapEquiv (tau1728Equiv h3 hζ) (torsionFlexPoint ζ q) =
      torsionFlexPoint ζ (torsionAut1728 q) := by
  obtain ⟨h1ζ, hζ2, h1ζ2⟩ := three_roots_pairwise_ne h3 hζ
  rcases q with ⟨x, y⟩
  rw [torsionFlexPoint_def, torsionFlexPoint_def, Projectivization.mapEquiv_mk]
  have hc : (if x = 2 ∨ y = 2 then 1 - ζ ^ 2 else if x = y then ζ ^ 2 - ζ else ζ - 1) ≠ 0 := by
    split_ifs
    · exact sub_ne_zero.mpr h1ζ2
    · exact sub_ne_zero.mpr hζ2.symm
    · exact sub_ne_zero.mpr h1ζ.symm
  refine mk_eq_mk_of_smul hc ?_
  induction x using zmod3_cases <;> induction y using zmod3_cases <;>
    (ext k; fin_cases k <;>
      simp [zmod3_n1, zmod3_n2, zmod3_20, zmod3_02, zmod3_21_ne, zmod3_12_ne] <;> grobner)

end TorsionActions

section SeparationWitnesses

/-- Separation witness over $\mathbb{Q}$: smooth ($\mu = 0$) and singular ($\mu = 1$) Hesse
parameters both exist. -/
theorem exists_isSmoothParam_and_not_isSmoothParam_rat :
    (∃ μ : ℚ, IsSmoothParam μ) ∧ (∃ μ : ℚ, ¬ IsSmoothParam μ) :=
  ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩

/-- Separation witness over $\mathbb{Z}$: collinear and non-collinear triples both exist, and
nonzero translations fail to preserve collinearity. -/
theorem exists_collinear_and_not_collinear_int :
    (∃ p q r : ℤ, IsCollinearTriple p q r) ∧ (∃ p q r : ℤ, ¬ IsCollinearTriple p q r) ∧
      translationEquiv (1 : ℤ) ∉ collinearAutSubgroup ℤ := by
  refine ⟨⟨1, -1, 0, by norm_num⟩, ⟨1, 0, 0, by norm_num⟩, fun h ↦ ?_⟩
  have h3 := (translationEquiv_mul_addAutToPerm_mem_collinearAutSubgroup_iff (1 : ℤ) 0).mp
    (by simpa using h)
  norm_num at h3

/-- Active finite-field witness (realized by $\mathbb{F}_{13}$ with $\zeta = 3$, $s = 4$) showing
all three Hesse automorphism regimes simultaneously: $3 \ne 0$, $\zeta^2 + \zeta + 1 = 0$,
$s^2 = 3$, $\mu = 1 + s$ smooth with $j(\mu) = 1728$, and projective generators of exact orders
$2, 6, 4$. -/
theorem exists_field_hesse_automorphism_witness :
    ∃ (K : Type) (_ : Field K) (ζ s : K) (h3 : (3 : K) ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0),
      s ^ 2 = 3 ∧ IsSmoothParam (1 + s) ∧ jInvariant (1 + s) = 1728 ∧
        orderOf (Projectivization.mapEquiv (tauGenEquiv (R := K))) = 2 ∧
        orderOf (Projectivization.mapEquiv
          (tauZeroEquiv (pow_three_eq_one_of_sq_add_self_add_one hζ))) = 6 ∧
        orderOf (Projectivization.mapEquiv (tau1728Equiv h3 hζ)) = 4 := by
  have h3 : (3 : ZMod 13) ≠ 0 := by decide
  have hζ : (3 : ZMod 13) ^ 2 + 3 + 1 = 0 := by decide
  have hs : (4 : ZMod 13) ^ 2 = 3 := by decide
  have hfact : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact ⟨ZMod 13, ZMod.instField 13, 3, 4, h3, hζ, hs,
    isSmoothParam_one_add_of_sq_eq_three h3 hs,
    jInvariant_eq_1728_of_sq_eq_three h3 hs,
    orderOf_mapEquiv_tauGenEquiv,
    orderOf_mapEquiv_tauZeroEquiv h3 hζ,
    orderOf_mapEquiv_tau1728Equiv h3 hζ⟩

end SeparationWitnesses

end HesseCurve

end
