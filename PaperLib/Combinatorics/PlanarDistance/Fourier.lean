module

public import PaperLib.Combinatorics.PlanarDistance.Circle
public import PaperLib.NumberTheory.Kloosterman.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Planar Discrete Fourier Analysis, Circle Gauss–Kloosterman Identities, and Distance Incidences

This module develops normalized planar discrete Fourier analysis on `F × F`, establishes the exact
Gauss–Kloosterman evaluation and Weil oscillation bound for the Fourier transform of finite-field
circles, and derives the Iosevich–Rudnev / Shparlinski bipartite planar distance incidence bound.

## Main declarations

- **Set indicators and normalized planar discrete Fourier transform** (`CommRing` with `Fintype`):
  - `PlanarDistance.setIndicator`, `PlanarDistance.planarFourier`: complex-valued indicator
    functions of finite planar subsets and the normalized discrete Fourier transform
    `(q ^ 2)⁻¹ * ∑ x, f x * e (-planarDot x m)`, with linearity, zero-frequency evaluations,
    translation, conjugation, and `setIndicator_planarCircle`.
  - `PlanarDistance.sum_addChar_planarDot_eq_ite`, `PlanarDistance.planarFourier_inversion`,
    `PlanarDistance.sum_planarFourier_mul_conj`, `PlanarDistance.sum_norm_planarFourier_sq`,
    `PlanarDistance.sum_norm_planarFourier_setIndicator_sq`: planar character orthogonality,
    Fourier inversion, and Plancherel / Parseval identities for primitive additive characters.
- **Quadratic Gauss sums and circle Fourier transform** (finite fields of odd characteristic):
  - `PlanarDistance.sum_addChar_mul_sq_eq_gaussSum`,
    `PlanarDistance.sum_addChar_mul_sq_add_mul_eq_gaussSum`: exact evaluation of quadratic
    exponential sums with and without linear phase via the quadratic Gauss sum.
  - `PlanarDistance.planarFourier_planarCircleIndicator_eq_gaussSum_sum`,
    `PlanarDistance.planarFourier_planarCircleIndicator_eq_kloostermanSum`:
    Hart–Iosevich–Koh–Rudnev / Koh–Sun exact circle Fourier formula expressing the non-principal
    part via a squared quadratic Gauss sum and a Kloosterman sum.
  - `PlanarDistance.norm_planarFourier_planarCircleIndicator_sub_main_le_div`,
    `PlanarDistance.norm_planarFourier_planarCircleIndicator_sub_main_le`,
    `PlanarDistance.norm_planarFourier_planarCircleIndicator_le`,
    `PlanarDistance.norm_planarFourier_planarCircleIndicator_le_rpow`: uniform `2 * q ^ (-3/2)`
    oscillation bounds for nonzero quadratic radius across all frequencies (including `m = 0`),
    derived from Weil's Kloosterman bound (`AddChar.norm_kloostermanSum_le_two_mul_sqrt_card`) and
    `TauCeti.norm_gaussSum`.
- **Planar distance incidence bound and witnesses**:
  - `PlanarDistance.planarDistCount_eq_fourier_sum`,
    `PlanarDistance.planarDistCount_sub_eq_fourier_sum`,
    `PlanarDistance.abs_planarDistCount_sub_le`: Fourier representation of bipartite distance
    counts and the Iosevich–Rudnev / Shparlinski discrepancy estimate
    `|planarDistCount t U V - |U||V|/q| ≤ 2 √q √(|U||V|)` for `t ≠ 0`.
  - `PlanarDistance.planarFourier_planarCircleIndicator_zero_zmod_three`,
    `PlanarDistance.planarDistCount_univ_zmod_three`,
    `PlanarDistance.lt_norm_planarFourier_planarCircleIndicator_zero_zmod_thirteen`: concrete
    `ZMod 3` evaluations and a `ZMod 13` sharpness witness showing `j ≠ 0` cannot be omitted from
    the circle Fourier oscillation bound.

## References

* Thang Pham, *Parallelograms and the VC-dimension of the distance sets*, arXiv:2304.09375
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PlanarDistance

/-! ### Complex-valued indicator functions on `F × F` -/

section SetIndicator

variable {F : Type*} [DecidableEq F]

/-- The complex-valued indicator function of a finite planar point set `A : Finset (F × F)`. -/
def setIndicator (A : Finset (F × F)) (x : F × F) : ℂ :=
  if x ∈ A then 1 else 0

theorem setIndicator_def (A : Finset (F × F)) :
    setIndicator A = fun x ↦ if x ∈ A then 1 else 0 := rfl

@[simp, grind =]
theorem setIndicator_apply (A : Finset (F × F)) (x : F × F) :
    setIndicator A x = if x ∈ A then 1 else 0 := rfl

/-- `setIndicator A x = 1` if and only if `x ∈ A`. -/
theorem setIndicator_eq_one_iff {A : Finset (F × F)} {x : F × F} :
    setIndicator A x = 1 ↔ x ∈ A := by
  simp [setIndicator_apply]

/-- `setIndicator A x = 0` if and only if `x ∉ A`. -/
theorem setIndicator_eq_zero_iff {A : Finset (F × F)} {x : F × F} :
    setIndicator A x = 0 ↔ x ∉ A := by
  simp [setIndicator_apply]

/-- Complex conjugation fixes the real-valued indicator `setIndicator A x`. -/
theorem star_setIndicator (A : Finset (F × F)) (x : F × F) :
    star (setIndicator A x) = setIndicator A x := by
  by_cases hx : x ∈ A <;> simp [setIndicator_apply, hx]

/-- The squared norm of `setIndicator A x` is the real `0`/`1` indicator of `x ∈ A`. -/
theorem norm_setIndicator_sq (A : Finset (F × F)) (x : F × F) :
    ‖setIndicator A x‖ ^ 2 = if x ∈ A then 1 else 0 := by
  by_cases hx : x ∈ A <;> simp [setIndicator_apply, hx]

/-- Summing `setIndicator A` over `F × F` yields the cardinality of `A`. -/
theorem sum_setIndicator_eq_card [Fintype F] (A : Finset (F × F)) :
    ∑ x : F × F, setIndicator A x = (A.card : ℂ) := by
  simp [setIndicator_apply]

/-- Summing `‖setIndicator A x‖ ^ 2` over `F × F` yields the cardinality of `A`. -/
theorem sum_norm_setIndicator_sq_eq_card [Fintype F] (A : Finset (F × F)) :
    ∑ x : F × F, ‖setIndicator A x‖ ^ 2 = (A.card : ℝ) := by
  simp_rw [norm_setIndicator_sq]
  simp

/-- The indicator of the finite circle `planarCircle t` coincides with `planarCircleIndicator t`. -/
theorem setIndicator_planarCircle [CommSemiring F] [Fintype F] (t : F) :
    setIndicator (planarCircle t) = planarCircleIndicator t := by
  ext x
  simp [setIndicator_apply, mem_planarCircle_iff, planarCircleIndicator_eq_ite]

end SetIndicator

/-! ### Normalized planar discrete Fourier transform, inversion, and Plancherel -/

section PlanarFourier

variable {F : Type*} [CommRing F] [Fintype F]

/-- The normalized planar discrete Fourier transform of `f : F × F → ℂ` with respect to an
additive character `e : AddChar F ℂ`, defined by
`planarFourier e f m = (|F| ^ 2)⁻¹ * ∑ x : F × F, f x * e (-planarDot x m)`. -/
noncomputable def planarFourier (e : AddChar F ℂ) (f : F × F → ℂ) (m : F × F) : ℂ :=
  ((Fintype.card F : ℂ) ^ 2)⁻¹ * ∑ x : F × F, f x * e (-planarDot x m)

theorem planarFourier_def (e : AddChar F ℂ) (f : F × F → ℂ) (m : F × F) :
    planarFourier e f m =
      ((Fintype.card F : ℂ) ^ 2)⁻¹ * ∑ x : F × F, f x * e (-planarDot x m) := rfl

@[simp]
theorem planarFourier_zero (e : AddChar F ℂ) (m : F × F) :
    planarFourier e 0 m = 0 := by
  simp [planarFourier_def]

/-- Additivity of the normalized planar Fourier transform. -/
theorem planarFourier_add (e : AddChar F ℂ) (f g : F × F → ℂ) (m : F × F) :
    planarFourier e (f + g) m = planarFourier e f m + planarFourier e g m := by
  simp only [planarFourier_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Subtraction linearity of the normalized planar Fourier transform. -/
theorem planarFourier_sub (e : AddChar F ℂ) (f g : F × F → ℂ) (m : F × F) :
    planarFourier e (f - g) m = planarFourier e f m - planarFourier e g m := by
  simp only [planarFourier_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of the normalized planar Fourier transform. -/
theorem planarFourier_smul (e : AddChar F ℂ) (c : ℂ) (f : F × F → ℂ) (m : F × F) :
    planarFourier e (c • f) m = c * planarFourier e f m := by
  simp only [planarFourier_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Evaluation of `planarFourier e f` at frequency `0`. -/
theorem planarFourier_apply_zero (e : AddChar F ℂ) (f : F × F → ℂ) :
    planarFourier e f 0 = ((Fintype.card F : ℂ) ^ 2)⁻¹ * ∑ x : F × F, f x := by
  simp [planarFourier_def, planarDot_zero_right]

/-- At frequency `0`, the planar Fourier transform of `setIndicator A` equals `|A| / |F| ^ 2`. -/
theorem planarFourier_setIndicator_zero [DecidableEq F] (e : AddChar F ℂ) (A : Finset (F × F)) :
    planarFourier e (setIndicator A) 0 = (A.card : ℂ) / (Fintype.card F : ℂ) ^ 2 := by
  rw [planarFourier_apply_zero, sum_setIndicator_eq_card, div_eq_inv_mul]

/-- At frequency `0`, the planar Fourier transform of `planarCircleIndicator t` equals
`|planarCircle t| / |F| ^ 2`. -/
theorem planarFourier_planarCircleIndicator_zero [DecidableEq F] (e : AddChar F ℂ) (t : F) :
    planarFourier e (planarCircleIndicator t) 0 =
      ((planarCircle t).card : ℂ) / (Fintype.card F : ℂ) ^ 2 := by
  rw [planarFourier_apply_zero, sum_planarCircleIndicator_eq_card, div_eq_inv_mul]

/-- Translation in physical space modulates `planarFourier` by `e (-planarDot a m)`. -/
theorem planarFourier_translate (e : AddChar F ℂ) (f : F × F → ℂ) (a m : F × F) :
    planarFourier e (fun x ↦ f (x - a)) m = e (-planarDot a m) * planarFourier e f m := by
  simp only [planarFourier_def]
  have hre : ∑ x : F × F, f (x - a) * e (-planarDot x m) =
      ∑ y : F × F, f y * e (-planarDot (y + a) m) := by
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun x ↦ ?_
    simp
  rw [hre]
  have hterm (y : F × F) :
      f y * e (-planarDot (y + a) m) = e (-planarDot a m) * (f y * e (-planarDot y m)) := by
    rw [planarDot_add_left, neg_add, e.map_add_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Complex conjugation reflects frequency in `planarFourier`:
`star (planarFourier e f m) = planarFourier e (fun x ↦ star (f x)) (-m)`. -/
theorem star_planarFourier (e : AddChar F ℂ) (f : F × F → ℂ) (m : F × F) :
    star (planarFourier e f m) = planarFourier e (fun x ↦ star (f x)) (-m) := by
  simp only [planarFourier_def, star_mul, star_inv₀, star_pow, star_natCast, star_sum]
  rw [mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hconj : star (e (-planarDot x m)) = e (-planarDot x (-m)) := by
    change starRingEnd ℂ (e (-planarDot x m)) = _
    rw [← AddChar.map_neg_eq_conj, neg_neg, planarDot_neg_right, neg_neg]
  rw [mul_comm, hconj]

/-- For any finite subset `A`, `star (planarFourier e (setIndicator A) m)` equals
`planarFourier e (setIndicator A) (-m)`. -/
theorem star_planarFourier_setIndicator [DecidableEq F] (e : AddChar F ℂ)
    (A : Finset (F × F)) (m : F × F) :
    star (planarFourier e (setIndicator A) m) = planarFourier e (setIndicator A) (-m) := by
  rw [star_planarFourier]
  simp only [star_setIndicator]

/-- **Planar character orthogonality**: for a primitive additive character `e : AddChar F ℂ`,
`∑ x : F × F, e (planarDot x m) = |F| ^ 2` when `m = 0` and `0` otherwise. -/
theorem sum_addChar_planarDot_eq_ite [DecidableEq F] {e : AddChar F ℂ} (he : e.IsPrimitive)
    (m : F × F) :
    ∑ x : F × F, e (planarDot x m) = if m = 0 then (Fintype.card F : ℂ) ^ 2 else 0 := by
  have hfac : ∑ x : F × F, e (planarDot x m) =
      (∑ a : F, e (a * m.1)) * (∑ b : F, e (b * m.2)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [planarDot_apply, e.map_add_eq_mul]
  rw [hfac, AddChar.sum_mulShift m.1 he, AddChar.sum_mulShift m.2 he]
  by_cases h1 : m.1 = 0 <;> by_cases h2 : m.2 = 0
  · have hm : m = 0 := Prod.ext h1 h2
    simp [hm, sq]
  · have hm : m ≠ 0 := fun h ↦ h2 (congrArg Prod.snd h)
    simp [h1, h2, hm]
  · have hm : m ≠ 0 := fun h ↦ h1 (congrArg Prod.fst h)
    simp [h1, h2, hm]
  · have hm : m ≠ 0 := fun h ↦ h1 (congrArg Prod.fst h)
    simp [h1, h2, hm]

/-- **Planar discrete Fourier inversion**: for a primitive additive character `e : AddChar F ℂ`,
every function `f : F × F → ℂ` is recovered from `planarFourier e f` via
`∑ m : F × F, e (planarDot m x) * planarFourier e f m = f x`. -/
theorem planarFourier_inversion {e : AddChar F ℂ} (he : e.IsPrimitive)
    (f : F × F → ℂ) (x : F × F) :
    ∑ m : F × F, e (planarDot m x) * planarFourier e f m = f x := by
  classical
  have hq : ((Fintype.card F : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp only [planarFourier_def]
  calc ∑ m : F × F, e (planarDot m x) *
          (((Fintype.card F : ℂ) ^ 2)⁻¹ * ∑ y : F × F, f y * e (-planarDot y m))
      = ((Fintype.card F : ℂ) ^ 2)⁻¹ *
          ∑ m : F × F, ∑ y : F × F, f y * e (planarDot m (x - y)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [planarDot_sub_right, sub_eq_add_neg, e.map_add_eq_mul, planarDot_comm y m]
        ring
    _ = ((Fintype.card F : ℂ) ^ 2)⁻¹ *
          ∑ y : F × F, f y * ∑ m : F × F, e (planarDot m (x - y)) := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ((Fintype.card F : ℂ) ^ 2)⁻¹ *
          ∑ y : F × F, f y * (if x - y = 0 then (Fintype.card F : ℂ) ^ 2 else 0) := by
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sum_addChar_planarDot_eq_ite he (x - y)]
    _ = ((Fintype.card F : ℂ) ^ 2)⁻¹ * (f x * (Fintype.card F : ℂ) ^ 2) := by
        congr 1
        simp [sub_eq_zero]
    _ = f x := by
        rw [mul_comm (f x), ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- **Planar Plancherel identity**: for a primitive additive character `e : AddChar F ℂ` and
functions `f, g : F × F → ℂ`,
`∑ m, planarFourier e f m * star (planarFourier e g m) = (|F| ^ 2)⁻¹ * ∑ x, f x * star (g x)`. -/
theorem sum_planarFourier_mul_conj {e : AddChar F ℂ} (he : e.IsPrimitive)
    (f g : F × F → ℂ) :
    ∑ m : F × F, planarFourier e f m * star (planarFourier e g m) =
      ((Fintype.card F : ℂ) ^ 2)⁻¹ * ∑ x : F × F, f x * star (g x) := by
  have hstar (m : F × F) :
      star (planarFourier e g m) =
        ((Fintype.card F : ℂ) ^ 2)⁻¹ * ∑ x : F × F, star (g x) * e (planarDot m x) := by
    rw [star_planarFourier, planarFourier_def]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [planarDot_neg_right, neg_neg, planarDot_comm]
  simp_rw [hstar]
  calc ∑ m : F × F, planarFourier e f m *
          (((Fintype.card F : ℂ) ^ 2)⁻¹ * ∑ x : F × F, star (g x) * e (planarDot m x))
      = ((Fintype.card F : ℂ) ^ 2)⁻¹ *
          ∑ m : F × F, ∑ x : F × F,
            star (g x) * (e (planarDot m x) * planarFourier e f m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = ((Fintype.card F : ℂ) ^ 2)⁻¹ *
          ∑ x : F × F, star (g x) * ∑ m : F × F, e (planarDot m x) * planarFourier e f m := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ((Fintype.card F : ℂ) ^ 2)⁻¹ * ∑ x : F × F, f x * star (g x) := by
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [planarFourier_inversion he f x, mul_comm]

/-- **Planar Parseval identity**: for a primitive additive character `e : AddChar F ℂ`,
`∑ m : F × F, ‖planarFourier e f m‖ ^ 2 = (|F| ^ 2)⁻¹ * ∑ x : F × F, ‖f x‖ ^ 2`. -/
theorem sum_norm_planarFourier_sq {e : AddChar F ℂ} (he : e.IsPrimitive) (f : F × F → ℂ) :
    ∑ m : F × F, ‖planarFourier e f m‖ ^ 2 =
      ((Fintype.card F : ℝ) ^ 2)⁻¹ * ∑ x : F × F, ‖f x‖ ^ 2 := by
  have hpl := sum_planarFourier_mul_conj he f f
  have hnorm (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj']
  simp_rw [hnorm] at hpl
  apply Complex.ofReal_injective
  push_cast
  exact hpl

/-- **Planar Parseval identity for set indicators**: for a primitive additive character
`e : AddChar F ℂ` and finite subset `A : Finset (F × F)`,
`∑ m : F × F, ‖planarFourier e (setIndicator A) m‖ ^ 2 = |A| / |F| ^ 2`. -/
theorem sum_norm_planarFourier_setIndicator_sq [DecidableEq F] {e : AddChar F ℂ}
    (he : e.IsPrimitive) (A : Finset (F × F)) :
    ∑ m : F × F, ‖planarFourier e (setIndicator A) m‖ ^ 2 =
      (A.card : ℝ) / (Fintype.card F : ℝ) ^ 2 := by
  rw [sum_norm_planarFourier_sq he (setIndicator A), sum_norm_setIndicator_sq_eq_card,
    div_eq_inv_mul]

end PlanarFourier

/-! ### Quadratic Gauss sums and exact circle Fourier identity -/

section CircleFourier

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over a finite field of odd characteristic, the quadratic exponential sum `∑ x, e (a * x ^ 2)`
for `a ≠ 0` equals `χ(a) * gaussSum χ e`, where `χ` is the complex quadratic character. -/
theorem sum_addChar_mul_sq_eq_gaussSum (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {a : F} (ha : a ≠ 0) :
    ∑ x : F, e (a * x ^ 2) =
      ((quadraticChar F a : ℤ) : ℂ) *
        gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e := by
  rw [TauCeti.sum_comp_mul_sq hF ha e]
  have hterm (u : F) :
      (1 + quadraticChar F (a * u)) • e u =
        e u + ((quadraticChar F a : ℤ) : ℂ) *
          (((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) u * e u) := by
    rw [add_smul, one_smul, zsmul_eq_mul, map_mul, Int.cast_mul, mul_assoc]
    rfl
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [AddChar.sum_eq_zero_of_ne_one he.ne_one, zero_add]
  rfl

/-- Completed-square quadratic exponential sum over a finite field of odd characteristic:
for `a ≠ 0` and any `b : F`,
`∑ x, e (a * x ^ 2 + b * x) = e (-b ^ 2 / (4 * a)) * χ(a) * gaussSum χ e`. -/
theorem sum_addChar_mul_sq_add_mul_eq_gaussSum (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {a : F} (ha : a ≠ 0) (b : F) :
    ∑ x : F, e (a * x ^ 2 + b * x) =
      e (-b ^ 2 / (4 * a)) * ((quadraticChar F a : ℤ) : ℂ) *
        gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hcs (x : F) :
      a * x ^ 2 + b * x = -b ^ 2 / (4 * a) + a * (x + b / (2 * a)) ^ 2 := by
    field_simp [ha, h2, h4]
    ring
  have hshift :
      ∑ x : F, e (a * (x + b / (2 * a)) ^ 2) = ∑ y : F, e (a * y ^ 2) :=
    Fintype.sum_equiv (Equiv.addRight (b / (2 * a))) _ _ fun _ ↦ rfl
  calc ∑ x : F, e (a * x ^ 2 + b * x)
      = ∑ x : F, e (-b ^ 2 / (4 * a)) * e (a * (x + b / (2 * a)) ^ 2) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hcs x, e.map_add_eq_mul]
    _ = e (-b ^ 2 / (4 * a)) * ∑ x : F, e (a * (x + b / (2 * a)) ^ 2) := by
        rw [Finset.mul_sum]
    _ = e (-b ^ 2 / (4 * a)) * ∑ y : F, e (a * y ^ 2) := by
        rw [hshift]
    _ = e (-b ^ 2 / (4 * a)) * ((quadraticChar F a : ℤ) : ℂ) *
          gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e := by
        rw [sum_addChar_mul_sq_eq_gaussSum hF he ha, mul_assoc]

/-- **Exact circle Fourier formula (sum over `F \ {0}`)**: over a finite field of odd
characteristic with primitive additive character `e : AddChar F ℂ`, for every `j : F` and
`m : F × F`, `planarFourier e (planarCircleIndicator j) m` equals
`(if m = 0 then q⁻¹ else 0) + q⁻³ * G ^ 2 * ∑ r ≠ 0, e (j * r + planarNormSq m / (4 * r))`. -/
theorem planarFourier_planarCircleIndicator_eq_gaussSum_sum (hF : ringChar F ≠ 2)
    {e : AddChar F ℂ} (he : e.IsPrimitive) (j : F) (m : F × F) :
    planarFourier e (planarCircleIndicator j) m =
      (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) +
        ((Fintype.card F : ℂ) ^ 3)⁻¹ *
          (gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e) ^ 2 *
          ∑ r ∈ Finset.univ.erase (0 : F), e (j * r + planarNormSq m / (4 * r)) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hind (x : F × F) :
      planarCircleIndicator j x =
        (Fintype.card F : ℂ)⁻¹ * ∑ r : F, e (r * (j - planarNormSq x)) := by
    rw [AddChar.sum_mulShift (j - planarNormSq x) he, planarCircleIndicator_eq_ite]
    by_cases hx : planarNormSq x = j
    · simp [hx]
    · have hne : j - planarNormSq x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      simp [hx, hne]
  have hstep1 :
      planarFourier e (planarCircleIndicator j) m =
        ((Fintype.card F : ℂ) ^ 3)⁻¹ *
          ∑ r : F, e (j * r) * ∑ x : F × F, e (-(r * planarNormSq x) - planarDot x m) := by
    rw [planarFourier_def]
    calc ((Fintype.card F : ℂ) ^ 2)⁻¹ *
            ∑ x : F × F, planarCircleIndicator j x * e (-planarDot x m)
        = ((Fintype.card F : ℂ) ^ 3)⁻¹ *
            ∑ x : F × F, ∑ r : F, e (j * r) * e (-(r * planarNormSq x) - planarDot x m) := by
          have hpow : ((Fintype.card F : ℂ) ^ 3)⁻¹ =
              ((Fintype.card F : ℂ) ^ 2)⁻¹ * (Fintype.card F : ℂ)⁻¹ := by
            rw [pow_succ, mul_inv]
          rw [hpow, mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hind x, mul_assoc]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← e.map_add_eq_mul, ← e.map_add_eq_mul]
          congr 1
          ring
      _ = ((Fintype.card F : ℂ) ^ 3)⁻¹ *
            ∑ r : F, e (j * r) * ∑ x : F × F, e (-(r * planarNormSq x) - planarDot x m) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
  rw [hstep1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), mul_add]
  congr 1
  · have hzero :
        ∑ x : F × F, e (-(0 * planarNormSq x) - planarDot x m) =
          if m = 0 then (Fintype.card F : ℂ) ^ 2 else 0 := by
      have hrewrite :
          ∑ x : F × F, e (-(0 * planarNormSq x) - planarDot x m) =
            ∑ x : F × F, e (planarDot x (-m)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [planarDot_neg_right]
      rw [hrewrite, sum_addChar_planarDot_eq_ite he (-m)]
      simp
    rw [mul_zero, e.map_zero_eq_one, one_mul, hzero]
    split_ifs
    · field_simp [hq]
    · simp
  · rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
    have hnr0 : -r ≠ 0 := neg_ne_zero.mpr hr0
    have hprod :
        ∑ x : F × F, e (-(r * planarNormSq x) - planarDot x m) =
          (∑ x₁ : F, e ((-r) * x₁ ^ 2 + (-m.1) * x₁)) *
            (∑ x₂ : F, e ((-r) * x₂ ^ 2 + (-m.2) * x₂)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [← e.map_add_eq_mul, planarNormSq_apply, planarDot_apply]
      congr 1
      ring
    rw [hprod, sum_addChar_mul_sq_add_mul_eq_gaussSum hF he hnr0 (-m.1),
      sum_addChar_mul_sq_add_mul_eq_gaussSum hF he hnr0 (-m.2)]
    have hchi_sq : (((quadraticChar F (-r) : ℤ) : ℂ) ^ 2) = 1 := by
      rw [← Int.cast_pow, ← map_pow, quadraticChar_sq_one' hnr0, Int.cast_one]
    have hphase :
        e (-(-m.1) ^ 2 / (4 * -r)) * e (-(-m.2) ^ 2 / (4 * -r)) =
          e (planarNormSq m / (4 * r)) := by
      rw [← e.map_add_eq_mul, planarNormSq_def]
      congr 1
      field_simp [hr0, h4]
    set G := gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e
    calc e (j * r) *
            (e (-(-m.1) ^ 2 / (4 * -r)) * ((quadraticChar F (-r) : ℤ) : ℂ) * G *
              (e (-(-m.2) ^ 2 / (4 * -r)) * ((quadraticChar F (-r) : ℤ) : ℂ) * G))
        = G ^ 2 * (((quadraticChar F (-r) : ℤ) : ℂ) ^ 2) *
            (e (j * r) * (e (-(-m.1) ^ 2 / (4 * -r)) * e (-(-m.2) ^ 2 / (4 * -r)))) := by
          ring
      _ = G ^ 2 * e (j * r + planarNormSq m / (4 * r)) := by
          rw [hchi_sq, hphase, mul_one, ← e.map_add_eq_mul]

/-- **Exact circle Fourier identity (Kloosterman form)**: over a finite field of odd characteristic
with primitive additive character `e : AddChar F ℂ`, for every `j : F` and `m : F × F`,
`planarFourier e (planarCircleIndicator j) m` equals
`(if m = 0 then q⁻¹ else 0) + q⁻³ * G ^ 2 * AddChar.kloostermanSum e j (planarNormSq m / 4)`. -/
theorem planarFourier_planarCircleIndicator_eq_kloostermanSum (hF : ringChar F ≠ 2)
    {e : AddChar F ℂ} (he : e.IsPrimitive) (j : F) (m : F × F) :
    planarFourier e (planarCircleIndicator j) m =
      (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) +
        ((Fintype.card F : ℂ) ^ 3)⁻¹ *
          (gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e) ^ 2 *
          AddChar.kloostermanSum e j (planarNormSq m / 4) := by
  rw [planarFourier_planarCircleIndicator_eq_gaussSum_sum hF he j m, AddChar.kloostermanSum_def]
  congr 1
  congr 1
  have hbij :
      ∑ r ∈ Finset.univ.erase (0 : F), e (j * r + planarNormSq m / (4 * r)) =
        ∑ r : {x : F // x ≠ 0}, e (j * (r : F) + planarNormSq m / (4 * (r : F))) :=
    Finset.sum_subtype (Finset.univ.erase (0 : F)) (p := (· ≠ 0)) (fun x ↦ by simp)
      (fun r ↦ e (j * r + planarNormSq m / (4 * r)))
  rw [hbij]
  refine (Fintype.sum_equiv unitsEquivNeZero
    (fun u : Fˣ ↦ e (j * (u : F) + planarNormSq m / 4 * ↑u⁻¹))
    (fun r : {x : F // x ≠ 0} ↦ e (j * (r : F) + planarNormSq m / (4 * (r : F))))
    fun u ↦ ?_).symm
  congr 1
  change j * (u : F) + planarNormSq m / 4 * ↑u⁻¹ = j * (u : F) + planarNormSq m / (4 * (u : F))
  rw [Units.val_inv_eq_inv_val, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]

/-- Auxiliary evaluation of the squared norm of the complex quadratic Gauss sum. -/
private lemma norm_quadGaussSum_sq (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) :
    ‖gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e‖ ^ 2 =
      (Fintype.card F : ℝ) := by
  have hχ_ne : (quadraticChar F).ringHomComp (Int.castRingHom ℂ) ≠ 1 := by
    intro h1
    apply quadraticChar_ne_one hF
    ext x
    have hx := DFunLike.congr_fun h1 (x : F)
    simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom, MulChar.one_apply_coe] at hx ⊢
    exact_mod_cast hx
  rw [TauCeti.norm_gaussSum hχ_ne he, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **Circle Fourier oscillation bound (fraction form, all frequencies including `m = 0`)**:
for a finite field of odd characteristic, primitive `e : AddChar F ℂ`, nonzero quadratic radius
`j ≠ 0`, and every frequency `m : F × F`, the deviation of
`planarFourier e (planarCircleIndicator j) m` from `if m = 0 then |F|⁻¹ else 0` is at most
`2 / (|F| * √|F|)`. -/
theorem norm_planarFourier_planarCircleIndicator_sub_main_le_div (hF : ringChar F ≠ 2)
    {e : AddChar F ℂ} (he : e.IsPrimitive) {j : F} (hj : j ≠ 0) (m : F × F) :
    ‖planarFourier e (planarCircleIndicator j) m -
        (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0)‖ ≤
      2 / ((Fintype.card F : ℝ) * Real.sqrt (Fintype.card F)) := by
  rw [planarFourier_planarCircleIndicator_eq_kloostermanSum hF he j m, add_sub_cancel_left]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hK := AddChar.norm_kloostermanSum_le_two_mul_sqrt_card he.ne_one
    (a := j) (b := planarNormSq m / 4) (Or.inl hj)
  have hG := norm_quadGaussSum_sq hF he
  calc ‖((Fintype.card F : ℂ) ^ 3)⁻¹ *
          (gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e) ^ 2 *
          AddChar.kloostermanSum e j (planarNormSq m / 4)‖
      = (q ^ 3)⁻¹ * q * ‖AddChar.kloostermanSum e j (planarNormSq m / 4)‖ := by
        rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_pow, hG]
    _ ≤ (q ^ 3)⁻¹ * q * (2 * Real.sqrt q) := by
        exact mul_le_mul_of_nonneg_left hK (by positivity)
    _ = 2 / (q * Real.sqrt q) := by
        have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_pos.le
        field_simp [hq_pos.ne', hsq_pos.ne']
        nlinarith [hsq]

/-- **Circle Fourier oscillation bound (`rpow` form, all frequencies including `m = 0`)**:
for a finite field of odd characteristic, primitive `e : AddChar F ℂ`, nonzero quadratic radius
`j ≠ 0`, and every frequency `m : F × F`, the deviation of
`planarFourier e (planarCircleIndicator j) m` from `if m = 0 then |F|⁻¹ else 0` is at most
`2 * |F| ^ (-3 / 2)`. -/
theorem norm_planarFourier_planarCircleIndicator_sub_main_le (hF : ringChar F ≠ 2)
    {e : AddChar F ℂ} (he : e.IsPrimitive) {j : F} (hj : j ≠ 0) (m : F × F) :
    ‖planarFourier e (planarCircleIndicator j) m -
        (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0)‖ ≤
      2 * (Fintype.card F : ℝ) ^ (-(3 : ℝ) / 2) := by
  have h := norm_planarFourier_planarCircleIndicator_sub_main_le_div hF he hj m
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hrpow : 2 / (q * Real.sqrt q) = 2 * q ^ (-(3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hq_pos.le (by norm_num),
      show (1 : ℝ) + 1 / 2 = (3 : ℝ) / 2 by norm_num, div_eq_mul_inv,
      ← Real.rpow_neg hq_pos.le, neg_div]
  rwa [hrpow] at h

/-- **Circle Fourier decay at nonzero frequencies (fraction form)**: for a finite field of odd
characteristic, primitive `e : AddChar F ℂ`, nonzero radius `j ≠ 0`, and nonzero frequency
`m ≠ 0`, `‖planarFourier e (planarCircleIndicator j) m‖ ≤ 2 / (|F| * √|F|)`. -/
theorem norm_planarFourier_planarCircleIndicator_le (hF : ringChar F ≠ 2)
    {e : AddChar F ℂ} (he : e.IsPrimitive) {j : F} (hj : j ≠ 0) {m : F × F} (hm : m ≠ 0) :
    ‖planarFourier e (planarCircleIndicator j) m‖ ≤
      2 / ((Fintype.card F : ℝ) * Real.sqrt (Fintype.card F)) := by
  simpa [hm] using norm_planarFourier_planarCircleIndicator_sub_main_le_div hF he hj m

/-- **Circle Fourier decay at nonzero frequencies (`rpow` form)**: for a finite field of odd
characteristic, primitive `e : AddChar F ℂ`, nonzero radius `j ≠ 0`, and nonzero frequency
`m ≠ 0`, `‖planarFourier e (planarCircleIndicator j) m‖ ≤ 2 * |F| ^ (-3 / 2)`. -/
theorem norm_planarFourier_planarCircleIndicator_le_rpow (hF : ringChar F ≠ 2)
    {e : AddChar F ℂ} (he : e.IsPrimitive) {j : F} (hj : j ≠ 0) {m : F × F} (hm : m ≠ 0) :
    ‖planarFourier e (planarCircleIndicator j) m‖ ≤
      2 * (Fintype.card F : ℝ) ^ (-(3 : ℝ) / 2) := by
  simpa [hm] using norm_planarFourier_planarCircleIndicator_sub_main_le hF he hj m

end CircleFourier

/-! ### Planar distance incidence bound -/

section DistanceIncidence

/-- **Fourier expansion of bipartite planar distance counts**: for any finite commutative ring `F`,
primitive additive character `e : AddChar F ℂ`, quadratic distance `t : F`, and finite point sets
`U, V : Finset (F × F)`, `planarDistCount t U V` equals `|F| ^ 4` times the sum of
`planarFourier e (setIndicator U) (-m) * planarFourier e (setIndicator V) m *`
`planarFourier e (planarCircleIndicator t) m`. -/
theorem planarDistCount_eq_fourier_sum {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) (t : F) (U V : Finset (F × F)) :
    (planarDistCount t U V : ℂ) =
      (Fintype.card F : ℂ) ^ 4 *
        ∑ m : F × F,
          planarFourier e (setIndicator U) (-m) *
            planarFourier e (setIndicator V) m *
            planarFourier e (planarCircleIndicator t) m := by
  have hq : ((Fintype.card F : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsum_ind :
      (planarDistCount t U V : ℂ) =
        ∑ x : F × F, ∑ y : F × F,
          setIndicator U x * setIndicator V y * planarCircleIndicator t (x - y) := by
    rw [← sum_planarCircleIndicator_sub_eq_planarDistCount]
    calc ∑ x ∈ U, ∑ y ∈ V, planarCircleIndicator t (x - y)
        = ∑ x : F × F, if x ∈ U then ∑ y ∈ V, planarCircleIndicator t (x - y) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ x : F × F, ∑ y : F × F,
            setIndicator U x * setIndicator V y * planarCircleIndicator t (x - y) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x ∈ U
          · simp only [hx, ↓reduceIte, setIndicator_apply, one_mul, ite_mul, zero_mul]
            rw [Finset.sum_ite_mem, Finset.univ_inter]
          · simp [hx, setIndicator_apply]
  have hinv (x y : F × F) :
      planarCircleIndicator t (x - y) =
        ∑ m : F × F, e (planarDot m (x - y)) * planarFourier e (planarCircleIndicator t) m :=
    (planarFourier_inversion he (planarCircleIndicator t) (x - y)).symm
  have hfour (A : Finset (F × F)) (m : F × F) :
      ∑ x : F × F, setIndicator A x * e (-planarDot x m) =
        (Fintype.card F : ℂ) ^ 2 * planarFourier e (setIndicator A) m := by
    rw [planarFourier_def, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  rw [hsum_ind]
  calc ∑ x : F × F, ∑ y : F × F,
          setIndicator U x * setIndicator V y * planarCircleIndicator t (x - y)
      = ∑ x : F × F, ∑ y : F × F, ∑ m : F × F,
          (setIndicator U x * e (-planarDot x (-m))) *
            (setIndicator V y * e (-planarDot y m)) *
            planarFourier e (planarCircleIndicator t) m := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hinv x y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [planarDot_sub_right, sub_eq_add_neg, e.map_add_eq_mul, planarDot_neg_right, neg_neg,
          planarDot_comm x m, planarDot_comm y m]
        ring
    _ = ∑ m : F × F,
          (∑ x : F × F, setIndicator U x * e (-planarDot x (-m))) *
            (∑ y : F × F, setIndicator V y * e (-planarDot y m)) *
            planarFourier e (planarCircleIndicator t) m := by
        have hswap :
            ∑ x : F × F, ∑ y : F × F, ∑ m : F × F,
                (setIndicator U x * e (-planarDot x (-m))) *
                  (setIndicator V y * e (-planarDot y m)) *
                  planarFourier e (planarCircleIndicator t) m =
              ∑ m : F × F, ∑ x : F × F, ∑ y : F × F,
                (setIndicator U x * e (-planarDot x (-m))) *
                  (setIndicator V y * e (-planarDot y m)) *
                  planarFourier e (planarCircleIndicator t) m := by
          conv_lhs =>
            enter [2, x]
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hswap]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]
    _ = (Fintype.card F : ℂ) ^ 4 *
          ∑ m : F × F,
            planarFourier e (setIndicator U) (-m) *
              planarFourier e (setIndicator V) m *
              planarFourier e (planarCircleIndicator t) m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hfour U (-m), hfour V m]
        ring

/-- **Fourier discrepancy identity for planar distance counts**: subtracting the expected main term
`|U| * |V| / |F|` isolates the non-principal circle Fourier oscillation across all frequencies. -/
theorem planarDistCount_sub_eq_fourier_sum {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) (t : F) (U V : Finset (F × F)) :
    (planarDistCount t U V : ℂ) - (U.card : ℂ) * (V.card : ℂ) / (Fintype.card F : ℂ) =
      (Fintype.card F : ℂ) ^ 4 *
        ∑ m : F × F,
          planarFourier e (setIndicator U) (-m) *
            planarFourier e (setIndicator V) m *
            (planarFourier e (planarCircleIndicator t) m -
              if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [planarDistCount_eq_fourier_sum he t U V]
  have hmain :
      (Fintype.card F : ℂ) ^ 4 *
          ∑ m : F × F,
            planarFourier e (setIndicator U) (-m) *
              planarFourier e (setIndicator V) m *
              (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) =
        (U.card : ℂ) * (V.card : ℂ) / (Fintype.card F : ℂ) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_zero,
      planarFourier_setIndicator_zero]
    field_simp [hq]
  rw [← hmain, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- **Iosevich–Rudnev / Shparlinski planar distance incidence bound**: over any finite field `F` of
odd characteristic, for every nonzero quadratic distance `t ≠ 0` and finite planar subsets
`U, V : Finset (F × F)`,
`|planarDistCount t U V - |U| * |V| / |F|| ≤ 2 * √|F| * √(|U| * |V|)`. -/
theorem abs_planarDistCount_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) (U V : Finset (F × F)) :
    |(planarDistCount t U V : ℝ) - (U.card : ℝ) * (V.card : ℝ) / (Fintype.card F : ℝ)| ≤
      2 * Real.sqrt (Fintype.card F : ℝ) * Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) := by
  let e : AddChar F ℂ := AddChar.FiniteField.stdAddChar F
  have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hdisc := planarDistCount_sub_eq_fourier_sum he t U V
  have hcast :
      |(planarDistCount t U V : ℝ) - (U.card : ℝ) * (V.card : ℝ) / q| =
        ‖(planarDistCount t U V : ℂ) -
            (U.card : ℂ) * (V.card : ℂ) / (Fintype.card F : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    push_cast
    rfl
  rw [hcast, hdisc, norm_mul, norm_pow, Complex.norm_natCast]
  have hsum_le :
      ‖∑ m : F × F,
          planarFourier e (setIndicator U) (-m) *
            planarFourier e (setIndicator V) m *
            (planarFourier e (planarCircleIndicator t) m -
              if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0)‖ ≤
        (2 / (q * Real.sqrt q)) *
          ∑ m : F × F,
            ‖planarFourier e (setIndicator U) (-m)‖ *
              ‖planarFourier e (setIndicator V) m‖ := by
    calc ‖∑ m : F × F,
            planarFourier e (setIndicator U) (-m) *
              planarFourier e (setIndicator V) m *
              (planarFourier e (planarCircleIndicator t) m -
                if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0)‖
        ≤ ∑ m : F × F,
            ‖planarFourier e (setIndicator U) (-m)‖ *
              ‖planarFourier e (setIndicator V) m‖ *
              ‖planarFourier e (planarCircleIndicator t) m -
                if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0‖ := by
          refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [norm_mul, norm_mul]
      _ ≤ ∑ m : F × F,
            ‖planarFourier e (setIndicator U) (-m)‖ *
              ‖planarFourier e (setIndicator V) m‖ *
              (2 / (q * Real.sqrt q)) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (norm_planarFourier_planarCircleIndicator_sub_main_le_div hF he ht m) (by positivity)
      _ = (2 / (q * Real.sqrt q)) *
            ∑ m : F × F,
              ‖planarFourier e (setIndicator U) (-m)‖ *
                ‖planarFourier e (setIndicator V) m‖ := by
          rw [← Finset.sum_mul, mul_comm]
  have hU_pl :
      ∑ m : F × F, ‖planarFourier e (setIndicator U) (-m)‖ ^ 2 = (U.card : ℝ) / q ^ 2 := by
    have hre :
        ∑ m : F × F, ‖planarFourier e (setIndicator U) (-m)‖ ^ 2 =
          ∑ m : F × F, ‖planarFourier e (setIndicator U) m‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.neg (F × F)) _ _ fun _ ↦ rfl
    rw [hre, sum_norm_planarFourier_setIndicator_sq he U]
  have hV_pl :
      ∑ m : F × F, ‖planarFourier e (setIndicator V) m‖ ^ 2 = (V.card : ℝ) / q ^ 2 :=
    sum_norm_planarFourier_setIndicator_sq he V
  have hcs :
      ∑ m : F × F,
          ‖planarFourier e (setIndicator U) (-m)‖ * ‖planarFourier e (setIndicator V) m‖ ≤
        Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) / q ^ 2 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun m : F × F ↦ ‖planarFourier e (setIndicator U) (-m)‖)
      (fun m : F × F ↦ ‖planarFourier e (setIndicator V) m‖)
    rw [hU_pl, hV_pl] at hsq
    have hle := Real.le_sqrt_of_sq_le hsq
    have hrhs :
        Real.sqrt (((U.card : ℝ) / q ^ 2) * ((V.card : ℝ) / q ^ 2)) =
          Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) / q ^ 2 := by
      rw [div_mul_div_comm, ← sq (q ^ 2), Real.sqrt_div (by positivity),
        Real.sqrt_sq (by positivity)]
    rwa [hrhs] at hle
  calc q ^ 4 *
        ‖∑ m : F × F,
            planarFourier e (setIndicator U) (-m) *
              planarFourier e (setIndicator V) m *
              (planarFourier e (planarCircleIndicator t) m -
                if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0)‖
      ≤ q ^ 4 * ((2 / (q * Real.sqrt q)) *
          ∑ m : F × F,
            ‖planarFourier e (setIndicator U) (-m)‖ *
              ‖planarFourier e (setIndicator V) m‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ q ^ 4 * ((2 / (q * Real.sqrt q)) *
          (Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) / q ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity)) (by positivity)
    _ = 2 * Real.sqrt q * Real.sqrt ((U.card : ℝ) * (V.card : ℝ)) := by
        field_simp [hq_pos.ne', hsq_pos.ne']
        rw [Real.sq_sqrt hq_pos.le]

end DistanceIncidence

/-! ### Concrete witnesses on `ZMod 3` and `ZMod 13` -/

section Witnesses

/-- Over `ZMod 3`, the zero-frequency Fourier coefficient of the unit circle indicator is
`4 / 9`. -/
theorem planarFourier_planarCircleIndicator_zero_zmod_three (e : AddChar (ZMod 3) ℂ) :
    planarFourier e (planarCircleIndicator (1 : ZMod 3)) 0 = 4 / 9 := by
  rw [planarFourier_planarCircleIndicator_zero, card_planarCircle_one_zmod_three, ZMod.card]
  norm_num

/-- Over `ZMod 3`, the full plane `Finset.univ` has `36` ordered pairs at quadratic distance `1`. -/
theorem planarDistCount_univ_zmod_three :
    planarDistCount (1 : ZMod 3) Finset.univ Finset.univ = 36 := by
  decide

/-- Sharpness witness showing the `j ≠ 0` hypothesis in
`norm_planarFourier_planarCircleIndicator_sub_main_le_div` cannot be omitted: over `ZMod 13` (where
`-1 = 5 ^ 2` is a square), the zero-frequency discrepancy of `planarCircleIndicator 0` is
`12 / 169`, which strictly exceeds `2 / (13 * √13)`. -/
theorem lt_norm_planarFourier_planarCircleIndicator_zero_zmod_thirteen (e : AddChar (ZMod 13) ℂ) :
    2 / ((Fintype.card (ZMod 13) : ℝ) * Real.sqrt (Fintype.card (ZMod 13))) <
      ‖planarFourier e (planarCircleIndicator (0 : ZMod 13)) 0 -
        (Fintype.card (ZMod 13) : ℂ)⁻¹‖ := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hchar : ringChar (ZMod 13) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    norm_num
  have hsq : IsSquare (-1 : ZMod 13) := ⟨5, by decide⟩
  have hcard : (planarCircle (0 : ZMod 13)).card = 25 := by
    rw [card_planarCircle_zero_of_isSquare_neg_one hchar hsq, ZMod.card]
  rw [planarFourier_planarCircleIndicator_zero, hcard, ZMod.card]
  simp only [Nat.cast_ofNat]
  have hdiff : ((25 : ℂ) / (13 : ℂ) ^ 2 - (13 : ℂ)⁻¹) = ((12 / 169 : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [hdiff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsqrt_pos : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)]

end Witnesses

end PlanarDistance
