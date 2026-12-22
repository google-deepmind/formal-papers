module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Tactic.LinearCombination

/-!
# Projective Rational Slopes, Slope Distance, and the $\mathrm{GL}_2(\mathbb{Z})$ Möbius Action

Coprime homogeneous coordinates $(N(\alpha), D(\alpha))$ on
$\mathbb{P}^1(\mathbb{Q}) = \mathbb{Q} \cup \{\infty\}$ (`WithTop ℚ`), integral, half-integral,
and proper rational slope predicates, projective slope negation and inversion, projective slope
distance $\Delta(\alpha, \beta)$, the distance-preserving $\mathrm{GL}_2(\mathbb{Z})$ Möbius
action, and finite-distance normalization to $(\infty, \mathfrak{h}(p, d))$. All results are
proved using standard Lean axioms.

## Main definitions

- `PaperLib.KnotTheory.slopeNum`, `PaperLib.KnotTheory.slopeDen`:
  canonical coprime homogeneous numerator and denominator on $\mathbb{Q} \cup \{\infty\}$.
- `PaperLib.KnotTheory.homogeneousSlope`:
  homogeneous slope map $\mathfrak{h}(p, q) \in \mathbb{Q} \cup \{\infty\}$.
- `PaperLib.KnotTheory.IsIntegralSlope`, `PaperLib.KnotTheory.IsHalfIntegralSlope`,
  `PaperLib.KnotTheory.IsProperRationalSlope`:
  classification predicates for integral, half-integral, and proper rational projective slopes.
- `PaperLib.KnotTheory.slopeNeg`, `PaperLib.KnotTheory.slopeInv`:
  projective slope negation and inversion involutions on $\mathbb{Q} \cup \{\infty\}$.
- `PaperLib.KnotTheory.slopeDist`:
  projective slope distance $\Delta(\alpha, \beta) = |N(\alpha) D(\beta) - N(\beta) D(\alpha)|$.
- `PaperLib.KnotTheory.instSMulGL2WithTopRat`, `PaperLib.KnotTheory.instMulActionGL2WithTopRat`,
  `PaperLib.KnotTheory.gl2SlopeAction`:
  the left $\mathrm{GL}_2(\mathbb{Z})$ Möbius action on $\mathbb{Q} \cup \{\infty\}$.

## Main results

- `PaperLib.KnotTheory.gcd_slopeNum_slopeDen`:
  coprimality of canonical homogeneous coordinates $(N(\alpha), D(\alpha))$.
- `PaperLib.KnotTheory.homogeneousSlope_slopeNum_slopeDen`:
  reconstruction $\mathfrak{h}(N(\alpha), D(\alpha)) = \alpha$.
- `PaperLib.KnotTheory.homogeneousSlope_eq_iff`:
  uniqueness up to simultaneous sign of coprime homogeneous coordinates.
- `PaperLib.KnotTheory.slopeDist_eq_zero`:
  vanishing of projective slope distance iff slopes coincide.
- `PaperLib.KnotTheory.slopeDist_homogeneousSlope`:
  determinant formula for projective slope distance on coprime integer pairs.
- `PaperLib.KnotTheory.slopeDist_smul`:
  invariance of projective slope distance under the $\mathrm{GL}_2(\mathbb{Z})$ Möbius action.
- `PaperLib.KnotTheory.exists_gl2_smul_top_and_homogeneousSlope`:
  finite-distance normalization of any distinct slope pair $(\alpha, \beta)$ to
  $(\infty, \mathfrak{h}(p, d))$ with $0 \le p < d$ and $\gcd(p, d) = 1$.

## References

- J. H. Conway, *An enumeration of knots and links, and some of their algebraic properties*,
  in *Computational Problems in Abstract Algebra*, Pergamon Press, 1970, pp. 329–358.
  DOI: 10.1016/b978-0-08-012975-4.50034-5.
- I. K. Darcy and D. W. Sumners, *Rational tangle distances on knots and links*,
  Math. Proc. Cambridge Philos. Soc. **128** (2000), no. 3, 497–510.
  DOI: 10.1017/s0305004199004375.
- L. H. Kauffman and S. Lambropoulou, *On the classification of rational tangles*,
  Adv. in Appl. Math. **33** (2004), no. 2, 199–237.
  DOI: 10.1016/j.aam.2003.06.002.
- D. Rolfsen, *Knots and Links*, Mathematics Lecture Series, vol. 7, Publish or Perish, 1976.
  ISBN: 0-914098-16-0.
* Masaaki Suzuki, Anh T. Tran, *Genera and crossing numbers of $2$-bridge knots*,
  arXiv:2204.09238 (2022) (source licensed under CC BY 4.0).

## Tags

knot theory, rational tangle, projective slope, slope distance, Möbius action, general linear group
-/

public section

namespace PaperLib.KnotTheory
open scoped MatrixGroups

section HomogeneousSlopes

/-- Canonical homogeneous numerator $N(\alpha) \in \mathbb{Z}$ on $\mathbb{Q} \cup \{\infty\}$. -/
@[expose] def slopeNum : WithTop ℚ → ℤ | ⊤ => 1 | (q : ℚ) => q.num

lemma slopeNum_def (α : WithTop ℚ) : slopeNum α = match α with | ⊤ => 1 | (q : ℚ) => q.num := rfl

@[simp, grind =] lemma slopeNum_top : slopeNum ⊤ = 1 := rfl

@[simp, grind =] lemma slopeNum_coe (q : ℚ) : slopeNum (q : WithTop ℚ) = q.num := rfl

@[simp, grind =] lemma slopeNum_zero : slopeNum 0 = 0 := rfl

/-- Canonical homogeneous denominator $D(\alpha) \in \mathbb{N}$ on $\mathbb{Q} \cup \{\infty\}$. -/
@[expose] def slopeDen : WithTop ℚ → ℕ | ⊤ => 0 | (q : ℚ) => q.den

lemma slopeDen_def (α : WithTop ℚ) : slopeDen α = match α with | ⊤ => 0 | (q : ℚ) => q.den := rfl

@[simp, grind =] lemma slopeDen_top : slopeDen ⊤ = 0 := rfl

@[simp, grind =] lemma slopeDen_coe (q : ℚ) : slopeDen (q : WithTop ℚ) = q.den := rfl

@[simp, grind =] lemma slopeDen_zero : slopeDen 0 = 1 := rfl

/-- Homogeneous slope $\mathfrak{h}(p, q) \in \mathbb{Q} \cup \{\infty\}$. -/
@[expose] def homogeneousSlope (p q : ℤ) : WithTop ℚ :=
  if q = 0 then ⊤ else (((p : ℚ) / (q : ℚ) : ℚ) : WithTop ℚ)

lemma homogeneousSlope_def (p q : ℤ) :
    homogeneousSlope p q = if q = 0 then ⊤ else (((p : ℚ) / (q : ℚ) : ℚ) : WithTop ℚ) := rfl

@[simp, grind =] lemma homogeneousSlope_zero_right (p : ℤ) : homogeneousSlope p 0 = ⊤ := rfl

lemma homogeneousSlope_of_ne_zero {q : ℤ} (hq : q ≠ 0) (p : ℤ) :
    homogeneousSlope p q = (((p : ℚ) / (q : ℚ) : ℚ) : WithTop ℚ) := by simp [homogeneousSlope, hq]

@[simp, grind =] lemma homogeneousSlope_one_right (p : ℤ) :
    homogeneousSlope p 1 = ((p : ℚ) : WithTop ℚ) := by simp [homogeneousSlope]

@[simp, grind =] lemma homogeneousSlope_neg_neg (p q : ℤ) :
    homogeneousSlope (-p) (-q) = homogeneousSlope p q := by
  by_cases hq : q = 0 <;> simp [homogeneousSlope, hq, neg_div_neg_eq]

/-- A projective slope $\alpha$ is integral if $D(\alpha) = 1$. -/
def IsIntegralSlope (α : WithTop ℚ) : Prop := slopeDen α = 1

lemma isIntegralSlope_def (α : WithTop ℚ) : IsIntegralSlope α = (slopeDen α = 1) := by
  rw [IsIntegralSlope]

@[simp, grind =] lemma isIntegralSlope_iff (α : WithTop ℚ) :
    IsIntegralSlope α ↔ slopeDen α = 1 := Iff.rfl

/-- A projective slope is integral if and only if it is the cast of an integer. -/
theorem isIntegralSlope_iff_exists_int (α : WithTop ℚ) :
    IsIntegralSlope α ↔ ∃ n : ℤ, α = ((n : ℚ) : WithTop ℚ) := by
  induction α using WithTop.recTopCoe with
  | top => simp
  | coe q => exact ⟨fun h ↦ ⟨q.num, congrArg WithTop.some ((Rat.den_eq_one_iff q).mp h).symm⟩,
      fun ⟨n, hn⟩ ↦ by simp [hn]⟩

/-- Concrete positive witness: every integer defines an integral projective slope. -/
theorem isIntegralSlope_intCast (n : ℤ) : IsIntegralSlope ((n : ℚ) : WithTop ℚ) := by simp

/-- Concrete negative witness: $\infty$ is not an integral slope. -/
theorem not_isIntegralSlope_top : ¬ IsIntegralSlope ⊤ := by simp

/-- A projective slope $\alpha$ is half-integral if $D(\alpha) = 2$. -/
def IsHalfIntegralSlope (α : WithTop ℚ) : Prop := slopeDen α = 2

lemma isHalfIntegralSlope_def (α : WithTop ℚ) : IsHalfIntegralSlope α = (slopeDen α = 2) := by
  rw [IsHalfIntegralSlope]

@[simp, grind =] lemma isHalfIntegralSlope_iff (α : WithTop ℚ) :
    IsHalfIntegralSlope α ↔ slopeDen α = 2 := Iff.rfl

/-- Concrete positive witness: $1/2$ is a half-integral slope. -/
theorem isHalfIntegralSlope_one_half : IsHalfIntegralSlope ((1 / 2 : ℚ) : WithTop ℚ) := by
  rw [isHalfIntegralSlope_iff, slopeDen_coe]; norm_num

/-- Concrete negative witness: $0$ is not a half-integral slope. -/
theorem not_isHalfIntegralSlope_zero : ¬ IsHalfIntegralSlope 0 := by simp

/-- A projective slope $\alpha$ is proper rational if $D(\alpha) > 1$. -/
def IsProperRationalSlope (α : WithTop ℚ) : Prop := 1 < slopeDen α

lemma isProperRationalSlope_def (α : WithTop ℚ) :
    IsProperRationalSlope α = (1 < slopeDen α) := by
  rw [IsProperRationalSlope]

@[simp, grind =] lemma isProperRationalSlope_iff (α : WithTop ℚ) :
    IsProperRationalSlope α ↔ 1 < slopeDen α := Iff.rfl

/-- Every half-integral slope is proper rational. -/
theorem IsHalfIntegralSlope.isProperRationalSlope {α : WithTop ℚ} (h : IsHalfIntegralSlope α) :
    IsProperRationalSlope α := by rw [isProperRationalSlope_iff]; have : slopeDen α = 2 := h; omega

/-- Concrete positive witness: $1/2$ is a proper rational slope. -/
theorem isProperRationalSlope_one_half : IsProperRationalSlope ((1 / 2 : ℚ) : WithTop ℚ) :=
  isHalfIntegralSlope_one_half.isProperRationalSlope

/-- Concrete negative witness: $\infty$ is not a proper rational slope. -/
theorem not_isProperRationalSlope_top : ¬ IsProperRationalSlope ⊤ := by simp

private lemma gcd_eq_one_of_bezout {p q u v : ℤ} (h : u * p + v * q = 1) : Int.gcd p q = 1 :=
  Nat.eq_one_of_dvd_one <| by
    simpa [h] using Int.natAbs_dvd_natAbs.mpr (dvd_add
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left p q) u)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right p q) v))

private lemma bezout_swap {p q : ℤ} (h : Int.gcd p q = 1) : p.gcdA q * p + p.gcdB q * q = 1 := by
  have hab : p * p.gcdA q + q * p.gcdB q = 1 := by simpa [h] using (Int.gcd_eq_gcd_ab p q).symm
  linear_combination hab

/-- Canonical homogeneous coordinates $(N(\alpha), D(\alpha))$ are coprime. -/
@[simp, grind =] theorem gcd_slopeNum_slopeDen (α : WithTop ℚ) :
    Int.gcd (slopeNum α) (slopeDen α) = 1 := by
  induction α using WithTop.recTopCoe with | top => rfl | coe q => exact q.reduced

/-- Homogeneous reconstruction $\mathfrak{h}(N(\alpha), D(\alpha)) = \alpha$. -/
@[simp, grind =] theorem homogeneousSlope_slopeNum_slopeDen (α : WithTop ℚ) :
    homogeneousSlope (slopeNum α) (slopeDen α) = α := by
  induction α using WithTop.recTopCoe with
  | top => rfl
  | coe q => simpa [homogeneousSlope, Nat.cast_ne_zero.mpr q.den_nz] using
      congrArg WithTop.some q.num_div_den

private lemma dvd_of_coprime_mul_eq {a b c d : ℤ} (hcop : Int.gcd a b = 1) (hmul : a * d = c * b) :
    a ∣ c := by
  have hb := bezout_swap hcop
  exact ⟨c * a.gcdA b + d * a.gcdB b, by linear_combination -c * hb - a.gcdB b * hmul⟩

/-- Coprime uniqueness: $\mathfrak{h}(p_1, q_1) = \mathfrak{h}(p_2, q_2) \iff (p_1, q_1) =
\pm(p_2, q_2)$ for coprime integer pairs. -/
theorem homogeneousSlope_eq_iff {p₁ q₁ p₂ q₂ : ℤ} (h₁ : Int.gcd p₁ q₁ = 1)
    (h₂ : Int.gcd p₂ q₂ = 1) :
    homogeneousSlope p₁ q₁ = homogeneousSlope p₂ q₂ ↔
      (p₁ = p₂ ∧ q₁ = q₂) ∨ (p₁ = -p₂ ∧ q₁ = -q₂) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  by_cases hq₁ : q₁ = 0
  · subst hq₁; have hq₂ : q₂ = 0 := by by_contra hne; simp [homogeneousSlope, hne] at heq
    subst hq₂; have hp₁ : p₁.natAbs = 1 := by simpa using h₁
    have hp₂ : p₂.natAbs = 1 := by simpa using h₂
    omega
  · have hq₂ : q₂ ≠ 0 := fun h0 ↦ by simp [homogeneousSlope, hq₁, h0] at heq
    rw [homogeneousSlope_of_ne_zero hq₁, homogeneousSlope_of_ne_zero hq₂, WithTop.coe_inj,
      div_eq_div_iff (Int.cast_ne_zero.mpr hq₁) (Int.cast_ne_zero.mpr hq₂)] at heq
    have hmul : p₁ * q₂ = p₂ * q₁ := by exact_mod_cast heq
    have hmul' : q₁ * p₂ = q₂ * p₁ := by linear_combination -hmul
    have h₁' : Int.gcd q₁ p₁ = 1 := by rwa [Int.gcd_comm]
    have h₂' : Int.gcd q₂ p₂ = 1 := by rwa [Int.gcd_comm]
    have hp := Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr (dvd_of_coprime_mul_eq h₁ hmul))
      (Int.natAbs_dvd_natAbs.mpr (dvd_of_coprime_mul_eq h₂ hmul.symm))
    have hq := Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr (dvd_of_coprime_mul_eq h₁' hmul'))
      (Int.natAbs_dvd_natAbs.mpr (dvd_of_coprime_mul_eq h₂' hmul'.symm))
    rcases Int.natAbs_eq_natAbs_iff.mp hp with rfl | rfl <;>
      rcases Int.natAbs_eq_natAbs_iff.mp hq with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · by_cases hp0 : p₁ = 0
      · exact Or.inr ⟨by omega, rfl⟩
      · exact absurd (mul_left_cancel₀ hp0 hmul) (by omega)
    · by_cases hp0 : p₂ = 0
      · exact Or.inl ⟨by omega, rfl⟩
      · exact absurd (mul_right_cancel₀ hq₂ hmul) (by omega)
    · exact Or.inr ⟨rfl, rfl⟩

private lemma slopeNum_slopeDen_of_coprime {p q : ℤ} (h : Int.gcd p q = 1) :
    (slopeNum (homogeneousSlope p q) = p ∧ (slopeDen (homogeneousSlope p q) : ℤ) = q) ∨
      (slopeNum (homogeneousSlope p q) = -p ∧ (slopeDen (homogeneousSlope p q) : ℤ) = -q) :=
  (homogeneousSlope_eq_iff (gcd_slopeNum_slopeDen _) h).mp (homogeneousSlope_slopeNum_slopeDen _)

/-- Projective slope negation fixing $\infty$ and negating finite rationals. -/
@[expose] def slopeNeg : WithTop ℚ → WithTop ℚ | ⊤ => ⊤ | (q : ℚ) => ((-q : ℚ) : WithTop ℚ)

lemma slopeNeg_def (α : WithTop ℚ) :
    slopeNeg α = match α with | ⊤ => ⊤ | (q : ℚ) => ((-q : ℚ) : WithTop ℚ) := rfl

@[simp, grind =] lemma slopeNeg_top : slopeNeg ⊤ = ⊤ := rfl

@[simp, grind =] lemma slopeNeg_coe (q : ℚ) :
    slopeNeg (q : WithTop ℚ) = ((-q : ℚ) : WithTop ℚ) := rfl

@[simp, grind =] lemma slopeNeg_zero : slopeNeg 0 = 0 := by
  change slopeNeg ((0 : ℚ) : WithTop ℚ) = ((0 : ℚ) : WithTop ℚ); rw [slopeNeg_coe, neg_zero]

@[simp, grind =] lemma slopeNeg_slopeNeg (α : WithTop ℚ) : slopeNeg (slopeNeg α) = α := by
  induction α using WithTop.recTopCoe with
  | top => rfl | coe q => rw [slopeNeg_coe, slopeNeg_coe, neg_neg]

/-- Projective slope inversion $\iota$ swapping $\infty \leftrightarrow 0$ and inverting
$\mathbb{Q}^\times$. -/
@[expose] def slopeInv : WithTop ℚ → WithTop ℚ
  | ⊤ => 0 | (q : ℚ) => if q = 0 then ⊤ else ((q⁻¹ : ℚ) : WithTop ℚ)

lemma slopeInv_def (α : WithTop ℚ) : slopeInv α =
    match α with | ⊤ => 0 | (q : ℚ) => if q = 0 then ⊤ else ((q⁻¹ : ℚ) : WithTop ℚ) := rfl

@[simp, grind =] lemma slopeInv_top : slopeInv ⊤ = 0 := rfl

@[simp, grind =] lemma slopeInv_zero : slopeInv 0 = ⊤ := rfl

@[simp, grind =] lemma slopeInv_coe_of_ne_zero {q : ℚ} (hq : q ≠ 0) :
    slopeInv (q : WithTop ℚ) = ((q⁻¹ : ℚ) : WithTop ℚ) := by simp [slopeInv, hq]

@[simp, grind =] lemma slopeInv_slopeInv (α : WithTop ℚ) : slopeInv (slopeInv α) = α := by
  induction α using WithTop.recTopCoe with
  | top => rfl
  | coe q =>
    by_cases hq : q = 0
    · subst hq; rfl
    · simp [hq, inv_ne_zero hq]

@[simp, grind =] lemma slopeInv_eq_top_iff {α : WithTop ℚ} : slopeInv α = ⊤ ↔ α = 0 :=
  ⟨fun h ↦ by simpa [h] using (slopeInv_slopeInv α).symm, fun h ↦ h ▸ rfl⟩

/-- Projective slope inversion commutes with projective slope negation. -/
lemma slopeInv_slopeNeg (α : WithTop ℚ) :
    slopeInv (slopeNeg α) = slopeNeg (slopeInv α) := by
  induction α using WithTop.recTopCoe with
  | top => exact slopeNeg_zero.symm
  | coe q =>
    by_cases hq : q = 0
    · subst hq; rw [slopeNeg_coe, neg_zero]; rfl
    · rw [slopeNeg_coe, slopeInv_coe_of_ne_zero (neg_ne_zero.mpr hq),
        slopeInv_coe_of_ne_zero hq, slopeNeg_coe, inv_neg]

/-- Projective slope distance $\Delta(\alpha, \beta)$. -/
@[expose] def slopeDist (α β : WithTop ℚ) : ℕ :=
  (slopeNum α * slopeDen β - slopeNum β * slopeDen α).natAbs

lemma slopeDist_def (α β : WithTop ℚ) :
    slopeDist α β = (slopeNum α * slopeDen β - slopeNum β * slopeDen α).natAbs := rfl

lemma slopeDist_comm (α β : WithTop ℚ) : slopeDist α β = slopeDist β α := by
  rw [slopeDist_def, slopeDist_def, ← Int.natAbs_neg]; congr 1; ring

@[simp, grind =] lemma slopeDist_self (α : WithTop ℚ) : slopeDist α α = 0 := by simp [slopeDist]

@[simp, grind =] lemma slopeDist_top_right (α : WithTop ℚ) : slopeDist α ⊤ = slopeDen α := by
  simp [slopeDist]

@[simp, grind =] lemma slopeDist_top_left (α : WithTop ℚ) : slopeDist ⊤ α = slopeDen α := by
  simp [slopeDist]

/-- Projective slope distance vanishes if and only if the two slopes coincide. -/
@[simp, grind =] theorem slopeDist_eq_zero {α β : WithTop ℚ} : slopeDist α β = 0 ↔ α = β := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ slopeDist_self α⟩
  rw [slopeDist_def, Int.natAbs_eq_zero, sub_eq_zero] at h
  have hden0 : ∀ γ δ : WithTop ℚ, slopeNum γ * (slopeDen δ : ℤ) = slopeNum δ * (slopeDen γ : ℤ) →
      slopeDen γ = 0 → slopeDen δ = 0 := fun γ δ heq hγ ↦ by
    have hnum : (slopeNum γ).natAbs = 1 := by simpa [hγ] using gcd_slopeNum_slopeDen γ
    rcases mul_eq_zero.mp (by simpa [hγ] using heq : slopeNum γ * (slopeDen δ : ℤ) = 0) with _ | hd
    · omega
    · exact Nat.cast_eq_zero.mp hd
  rw [← homogeneousSlope_slopeNum_slopeDen α, ← homogeneousSlope_slopeNum_slopeDen β]
  by_cases hα : slopeDen α = 0
  · simp [hα, hden0 α β h hα]
  · have hβ : slopeDen β ≠ 0 := fun hβ ↦ hα (hden0 β α h.symm hβ)
    rw [homogeneousSlope_of_ne_zero (Nat.cast_ne_zero.mpr hα),
      homogeneousSlope_of_ne_zero (Nat.cast_ne_zero.mpr hβ), WithTop.coe_inj,
      div_eq_div_iff (Nat.cast_ne_zero.mpr hα) (Nat.cast_ne_zero.mpr hβ)]
    exact_mod_cast h

/-- Determinant formula for projective slope distance on coprime integer pairs. -/
theorem slopeDist_homogeneousSlope {p₁ q₁ p₂ q₂ : ℤ} (h₁ : Int.gcd p₁ q₁ = 1)
    (h₂ : Int.gcd p₂ q₂ = 1) :
    slopeDist (homogeneousSlope p₁ q₁) (homogeneousSlope p₂ q₂) =
      (p₁ * q₂ - p₂ * q₁).natAbs := by
  rw [slopeDist_def]
  rcases slopeNum_slopeDen_of_coprime h₁ with ⟨hn₁, hd₁⟩ | ⟨hn₁, hd₁⟩ <;>
    rcases slopeNum_slopeDen_of_coprime h₂ with ⟨hn₂, hd₂⟩ | ⟨hn₂, hd₂⟩ <;>
    rw [hn₁, hd₁, hn₂, hd₂]
  · rw [← Int.natAbs_neg]; congr 1; ring
  · rw [← Int.natAbs_neg]; congr 1; ring
  · congr 1; ring

private lemma gl2_det_cases (g : GL (Fin 2) ℤ) : g.val.det = 1 ∨ g.val.det = -1 := by
  have : (g.val.det).natAbs = 1 :=
    Int.natAbs_of_isUnit ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit)
  omega

private lemma gl2_det_sq (g : GL (Fin 2) ℤ) : g.val.det * g.val.det = 1 := by
  rcases gl2_det_cases g with h | h <;> simp [h]

private def mkGL2 (a b c d : ℤ) (h : (a * d - b * c).natAbs = 1) : GL (Fin 2) ℤ := by
  let δ : ℤ := a * d - b * c
  have hδ : δ * δ = 1 := by
    have hc : δ = 1 ∨ δ = -1 := by omega
    rcases hc with h1 | h1 <;> simp [h1]
  refine ⟨Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d),
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then δ * d else -δ * b)
      else (if j = 0 then -δ * c else δ * a), ?_, ?_⟩ <;>
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;>
      first | linear_combination hδ | ring

private lemma gl2Act_coprime (g : GL (Fin 2) ℤ) {p q : ℤ} (hpq : Int.gcd p q = 1) :
    Int.gcd (g.val 0 0 * p + g.val 0 1 * q) (g.val 1 0 * p + g.val 1 1 * q) = 1 := by
  have hbez := bezout_swap hpq; have hdet := (Matrix.det_fin_two g.val).symm
  have hsq := gl2_det_sq g
  exact gcd_eq_one_of_bezout (u := g.val.det * (p.gcdA q * g.val 1 1 - p.gcdB q * g.val 1 0))
    (v := g.val.det * (-p.gcdA q * g.val 0 1 + p.gcdB q * g.val 0 0)) (by
      linear_combination (p.gcdA q * p + p.gcdB q * q) * g.val.det * hdet +
        (p.gcdA q * p + p.gcdB q * q) * hsq + hbez)

/-- Möbius scalar action of $\mathrm{GL}_2(\mathbb{Z})$ on $\mathbb{Q} \cup \{\infty\}$. -/
scoped instance instSMulGL2WithTopRat : SMul (GL (Fin 2) ℤ) (WithTop ℚ) where
  smul g α := homogeneousSlope (g.val 0 0 * slopeNum α + g.val 0 1 * slopeDen α)
    (g.val 1 0 * slopeNum α + g.val 1 1 * slopeDen α)

lemma gl2_smul_def (g : GL (Fin 2) ℤ) (α : WithTop ℚ) :
    g • α = homogeneousSlope (g.val 0 0 * slopeNum α + g.val 0 1 * slopeDen α)
      (g.val 1 0 * slopeNum α + g.val 1 1 * slopeDen α) := rfl

/-- Evaluation of the $\mathrm{GL}_2(\mathbb{Z})$ Möbius action on any coprime homogeneous pair. -/
theorem gl2_smul_homogeneousSlope (g : GL (Fin 2) ℤ) {p q : ℤ} (hpq : Int.gcd p q = 1) :
    g • homogeneousSlope p q =
      homogeneousSlope (g.val 0 0 * p + g.val 0 1 * q) (g.val 1 0 * p + g.val 1 1 * q) := by
  rw [gl2_smul_def]
  rcases slopeNum_slopeDen_of_coprime hpq with ⟨hn, hd⟩ | ⟨hn, hd⟩ <;> rw [hn, hd]
  rw [← homogeneousSlope_neg_neg (g.val 0 0 * p + g.val 0 1 * q) (g.val 1 0 * p + g.val 1 1 * q)]
  congr 1 <;> ring

/-- Left `MulAction` of $\mathrm{GL}_2(\mathbb{Z})$ on $\mathbb{Q} \cup \{\infty\}$. -/
scoped instance instMulActionGL2WithTopRat : MulAction (GL (Fin 2) ℤ) (WithTop ℚ) where
  one_smul α := by simp [gl2_smul_def]
  mul_smul g₁ g₂ α := by
    rw [gl2_smul_def g₂ α,
      gl2_smul_homogeneousSlope g₁ (gl2Act_coprime g₂ (gcd_slopeNum_slopeDen α)),
      gl2_smul_def (g₁ * g₂) α, Units.val_mul]
    congr 1 <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Group homomorphism $\mathrm{GL}_2(\mathbb{Z}) \to \mathrm{Perm}(\mathbb{Q} \cup \{\infty\})$
induced by the Möbius action. -/
@[expose] def gl2SlopeAction : GL (Fin 2) ℤ →* Equiv.Perm (WithTop ℚ) :=
  MulAction.toPermHom (GL (Fin 2) ℤ) (WithTop ℚ)

@[simp, grind =] lemma gl2SlopeAction_apply (g : GL (Fin 2) ℤ) (α : WithTop ℚ) :
    gl2SlopeAction g α = g • α := rfl

lemma gl2SlopeAction_def (g : GL (Fin 2) ℤ) (α : WithTop ℚ) :
    gl2SlopeAction g α = homogeneousSlope (g.val 0 0 * slopeNum α + g.val 0 1 * slopeDen α)
      (g.val 1 0 * slopeNum α + g.val 1 1 * slopeDen α) := rfl

@[simp, grind =] lemma gl2_smul_top (g : GL (Fin 2) ℤ) :
    g • (⊤ : WithTop ℚ) = homogeneousSlope (g.val 0 0) (g.val 1 0) := by simp [gl2_smul_def]

/-- The Möbius action of $\mathrm{GL}_2(\mathbb{Z})$ preserves projective slope distance. -/
@[simp, grind =] theorem slopeDist_smul (g : GL (Fin 2) ℤ) (α β : WithTop ℚ) :
    slopeDist (g • α) (g • β) = slopeDist α β := by
  rw [gl2_smul_def, gl2_smul_def, slopeDist_homogeneousSlope
    (gl2Act_coprime g (gcd_slopeNum_slopeDen α)) (gl2Act_coprime g (gcd_slopeNum_slopeDen β)),
    slopeDist_def]
  have hdet_mul : (g.val 0 0 * slopeNum α + g.val 0 1 * slopeDen α) *
        (g.val 1 0 * slopeNum β + g.val 1 1 * slopeDen β) -
      (g.val 0 0 * slopeNum β + g.val 0 1 * slopeDen β) *
        (g.val 1 0 * slopeNum α + g.val 1 1 * slopeDen α) =
      g.val.det * (slopeNum α * slopeDen β - slopeNum β * slopeDen α) := by
    rw [Matrix.det_fin_two]; ring
  rw [hdet_mul, Int.natAbs_mul,
    Int.natAbs_of_isUnit ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit), one_mul]

private def bezoutGL2 (u v p q : ℤ) (h : u * p + v * q = 1) : GL (Fin 2) ℤ :=
  mkGL2 u v (-q) p (by
    have hd : u * p - v * (-q) = 1 := by linear_combination h
    rw [hd]; rfl)

private lemma bezoutGL2_smul_eq_top {u v p q : ℤ} (h : u * p + v * q = 1) :
    bezoutGL2 u v p q h • homogeneousSlope p q = ⊤ := by
  rw [gl2_smul_homogeneousSlope _ (gcd_eq_one_of_bezout h)]
  change homogeneousSlope (u * p + v * q) (-q * p + p * q) = ⊤
  have h0 : -q * p + p * q = 0 := by ring
  rw [h, h0, homogeneousSlope_zero_right]

/-- Finite-distance normalization sending $(\alpha, \beta)$ with $d = \Delta(\alpha, \beta) \ge 1$
to $(\infty, \mathfrak{h}(p, d))$ with $0 \le p < d$ and $\gcd(p, d) = 1$. -/
theorem exists_gl2_smul_top_and_homogeneousSlope {α β : WithTop ℚ} (hαβ : α ≠ β) :
    ∃ (h : GL (Fin 2) ℤ) (p : ℤ), 0 ≤ p ∧ p < slopeDist α β ∧ Int.gcd p (slopeDist α β) = 1 ∧
      h • α = ⊤ ∧ h • β = homogeneousSlope p (slopeDist α β) := by
  set d : ℕ := slopeDist α β
  have hd_pos : (0 : ℤ) < (d : ℤ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt slopeDist_eq_zero.mp hαβ))
  have hbez := bezout_swap (gcd_slopeNum_slopeDen α)
  let g₀ := bezoutGL2 _ _ (slopeNum α) (slopeDen α) hbez
  have hg₀α : g₀ • α = ⊤ := by
    simpa [g₀, homogeneousSlope_slopeNum_slopeDen] using bezoutGL2_smul_eq_top hbez
  have hden₁ : slopeDen (g₀ • β) = d := by
    rw [← slopeDist_top_left (g₀ • β), ← hg₀α, slopeDist_smul]
  let r := slopeNum (g₀ • β)
  have hcop₁ : Int.gcd r d = 1 := by simpa [r, hden₁] using gcd_slopeNum_slopeDen (g₀ • β)
  have hbez₁ := bezout_swap hcop₁
  let p := r % (d : ℤ); let k := -(r / (d : ℤ))
  have hrk : r + k * (d : ℤ) = p := by
    have hdiv := Int.emod_add_mul_ediv r (d : ℤ); dsimp [p, k]; linear_combination hdiv.symm
  have hp_cop : Int.gcd p d = 1 := gcd_eq_one_of_bezout (u := r.gcdA d)
    (v := r.gcdB d - k * r.gcdA d) (by linear_combination -r.gcdA d * hrk + hbez₁)
  let tk := mkGL2 1 k 0 1 (by simp)
  refine ⟨tk * g₀, p, Int.emod_nonneg r (ne_of_gt hd_pos), Int.emod_lt_of_pos r hd_pos, hp_cop,
    by rw [mul_smul, hg₀α, gl2_smul_top]; rfl, ?_⟩
  have hβ₁ : g₀ • β = homogeneousSlope r d := by
    simpa [r, hden₁] using (homogeneousSlope_slopeNum_slopeDen (g₀ • β)).symm
  rw [mul_smul, hβ₁, gl2_smul_homogeneousSlope tk hcop₁]
  change homogeneousSlope (1 * r + k * (d : ℤ)) (0 * r + 1 * (d : ℤ)) = homogeneousSlope p d
  congr 1; · linear_combination hrk
  · ring

end HomogeneousSlopes

end PaperLib.KnotTheory
