module

public import PaperLib.Analysis.CStarAlgebra.UnitaryComponent
public import Mathlib.Analysis.CStarAlgebra.Projection

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.CStarAlgebra.Exponential

/-!
# Projection Perturbation, Kaplansky Orthogonalization, and Near-Projection Stability

In a unital complex $C^*$-algebra $A$, two $*$-projections within norm distance strictly less than
$1$ are intertwined by an explicit polar unitary lying in the identity path component
$\mathcal{U}_0(A)$ of $\mathcal{U}(A)$. Together with Kaplansky's orthogonalization of idempotents
and spectral-gap stability of near-projections, these perturbation theorems form the analytic engine
of operator $K$-theory.

## Main declarations

- `CStarAlgebra.closeProjIntertwiner`, `IsStarProjection.closeProjUnitary`,
  `IsStarProjection.closeProjPath`: intertwiner $z = q p + (1 - q)(1 - p)$, polar unitary
  $u = z (z^* z)^{-1/2} \in \mathcal{U}_0(A)$ with $u p u^* = q$ and $\|u - 1\| < \sqrt{2} < 2$,
  and continuous exponential projection path joining close $*$-projections (`‖p - q‖ < 1`).
- `CStarAlgebra.kaplanskyWeight`, `CStarAlgebra.kaplanskyWeightUnit`,
  `CStarAlgebra.kaplanskyOrthogonalize`, `IsIdempotentElem.kaplanskyPath`: Kaplansky's weight
  $w = 1 + (e - e^*)^*(e - e^*) \ge 1$, orthogonalized $*$-projection $\omega(e) = e e^* w^{-1}$,
  and affine idempotent homotopy $(1 - t)e + t\omega(e)$.
- `CStarAlgebra.nearProjection`: spectral-gap projection $\mathbf{1}_{(1/2, \infty)}(a)$ for a
  self-adjoint near-projection (`‖a ^ 2 - a‖ < 1 / 4`) satisfying $\|p - a\| \le 2\|a^2 - a\|$.
- `CStarAlgebra.obliqueIdempotentFinTwo`, `CStarAlgebra.rankOneProjLeftFinTwo`,
  `CStarAlgebra.rankOneProjAvgFinTwo`: `[Nontrivial]` separation and perturbation witnesses in
  $M_2(\mathbb{C})$.

## References

* Huanyin Chen, Marjan Sheibani, *Pseudo core invertibility in Banach *-algebras and its
  applications*, arXiv:2209.10124 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped CStarAlgebra

/-! ### Close Projections and Polar Unitary Homotopy -/

namespace CStarAlgebra

section IntertwinerAlgebraic
variable {A : Type*} [Ring A]

/-- Algebraic intertwiner $z = q p + (1 - q)(1 - p)$ associated with $p, q \in A$. -/
def closeProjIntertwiner (p q : A) : A := q * p + (1 - q) * (1 - p)

/-- Definitional unfolding of `CStarAlgebra.closeProjIntertwiner`. -/
lemma closeProjIntertwiner_def (p q : A) : closeProjIntertwiner p q = q * p + (1 - q) * (1 - p) :=
  rfl

/-- Expanded ring identity $q p + (1 - q)(1 - p) = 1 - p - q + 2 q p$. -/
lemma closeProjIntertwiner_eq_expanded (p q : A) :
    closeProjIntertwiner p q = 1 - p - q + 2 * (q * p) := by
  rw [closeProjIntertwiner_def]; noncomm_ring

/-- Complex-scalar form $q p + (1 - q)(1 - p) = 1 - p - q + 2 \cdot (q p)$. -/
lemma closeProjIntertwiner_eq_smul [Algebra ℂ A] (p q : A) :
    closeProjIntertwiner p q = 1 - p - q + (2 : ℂ) • (q * p) := by
  rw [closeProjIntertwiner_eq_expanded, two_smul, two_mul]

/-- For an idempotent $p \in A$, the self-intertwiner $p^2 + (1 - p)^2$ equals $1$. -/
@[simp, grind =]
lemma closeProjIntertwiner_self {p : A} (hp : IsIdempotentElem p) :
    closeProjIntertwiner p p = 1 := by
  rw [closeProjIntertwiner_def, hp.eq, hp.one_sub.eq]; abel

/-- For idempotents $p, q \in A$, the intertwiner $z = q p + (1 - q)(1 - p)$ satisfies $q z = z p$.
-/
theorem mul_closeProjIntertwiner {p q : A} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    q * closeProjIntertwiner p q = closeProjIntertwiner p q * p := by
  rw [closeProjIntertwiner_def]
  have h1 : q * (q * p + (1 - q) * (1 - p)) = (q * q) * p + (q * (1 - q)) * (1 - p) := by
    noncomm_ring
  have h2 : (q * p + (1 - q) * (1 - p)) * p = q * (p * p) + (1 - q) * ((1 - p) * p) := by
    noncomm_ring
  rw [h1, h2, hq.eq, hq.mul_one_sub_self, zero_mul, add_zero, hp.eq, hp.one_sub_mul_self,
    mul_zero, add_zero]

private lemma commute_one_sub_sq_sub {p q : A} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) : Commute p (1 - (p - q) ^ 2) := by
  rw [commute_iff_eq]
  have h1 : p * (1 - (p - q) ^ 2) = p - (p * p) * p - p * (q * q) + (p * p) * q + p * q * p := by
    noncomm_ring
  have h2 : (1 - (p - q) ^ 2) * p = p - p * (p * p) - (q * q) * p + q * (p * p) + p * q * p := by
    noncomm_ring
  rw [h1, h2, hp.eq, hq.eq, hp.eq]; abel

end IntertwinerAlgebraic
section IntertwinerStarRing
variable {A : Type*} [Ring A] [StarRing A]

/-- For self-adjoint elements $p, q \in A$, taking the adjoint swaps the arguments of
`CStarAlgebra.closeProjIntertwiner`. -/
@[simp, grind =]
lemma star_closeProjIntertwiner {p q : A} (hp : IsSelfAdjoint p) (hq : IsSelfAdjoint q) :
    star (closeProjIntertwiner p q) = closeProjIntertwiner q p := by
  simp [closeProjIntertwiner_def, hp.star_eq, hq.star_eq]

/-- For $*$-projections $p, q \in A$, $z = q p + (1 - q)(1 - p)$ satisfies $z^* z = 1 - (p - q)^2$.
-/
theorem star_closeProjIntertwiner_mul_self {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    star (closeProjIntertwiner p q) * closeProjIntertwiner p q = 1 - (p - q) ^ 2 := by
  rw [star_closeProjIntertwiner hp.isSelfAdjoint hq.isSelfAdjoint, closeProjIntertwiner_def,
    closeProjIntertwiner_def]
  have h1 : (p * q + (1 - p) * (1 - q)) * (q * p + (1 - q) * (1 - p)) =
      p * (q * q) * p + p * (q * (1 - q)) * (1 - p) +
      (1 - p) * ((1 - q) * q) * p + ((1 - p) - (1 - p) * q) * (1 - p) +
      (1 - p) * ((1 - q) * (1 - q) - (1 - q)) * (1 - p) := by noncomm_ring
  rw [h1, hq.isIdempotentElem.eq, hq.mul_one_sub_self, hq.one_sub_mul_self,
    hq.one_sub.isIdempotentElem.eq, sub_self]
  have h2 : p * q * p + p * 0 * (1 - p) + (1 - p) * 0 * p +
      ((1 - p) - (1 - p) * q) * (1 - p) + (1 - p) * 0 * (1 - p) =
      (1 - p) * (1 - p) + p * q * p - (1 - p) * q * (1 - p) := by noncomm_ring
  rw [h2, hp.one_sub.isIdempotentElem.eq]
  have h3 : 1 - p + p * q * p - (1 - p) * q * (1 - p) = 1 - (p + q - p * q - q * p) := by
    noncomm_ring
  have h4 : (p - q) ^ 2 = p * p + q * q - p * q - q * p := by noncomm_ring
  rw [h3, h4, hp.isIdempotentElem.eq, hq.isIdempotentElem.eq]

/-- For $*$-projections $p, q \in A$, $z = q p + (1 - q)(1 - p)$ satisfies $z z^* = 1 - (p - q)^2$.
-/
theorem closeProjIntertwiner_mul_star_self {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    closeProjIntertwiner p q * star (closeProjIntertwiner p q) = 1 - (p - q) ^ 2 := by
  have h := star_closeProjIntertwiner_mul_self hq hp
  rw [star_closeProjIntertwiner hq.isSelfAdjoint hp.isSelfAdjoint,
    ← star_closeProjIntertwiner hp.isSelfAdjoint hq.isSelfAdjoint] at h
  have hsub : (q - p) ^ 2 = (p - q) ^ 2 := by noncomm_ring
  rwa [hsub] at h

/-- For $*$-projections $p, q \in A$, the intertwiner $z = q p + (1 - q)(1 - p)$ is normal. -/
theorem isStarNormal_closeProjIntertwiner {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    IsStarNormal (closeProjIntertwiner p q) :=
  ⟨by rw [Commute, SemiconjBy, star_closeProjIntertwiner_mul_self hp hq,
        closeProjIntertwiner_mul_star_self hp hq]⟩

end IntertwinerStarRing
section IntertwinerCStar
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- If $p, q \in A$ are $*$-projections with $\|p - q\| < 1$, then $1 - (p - q)^2$ is strictly
positive in $A$. -/
theorem isStrictlyPositive_one_sub_sq_sub {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) :
    IsStrictlyPositive (1 - (p - q) ^ 2) := by
  nontriviality A
  have hsa : IsSelfAdjoint (1 - (p - q) ^ 2) :=
    .sub (.one A) ((hp.isSelfAdjoint.sub hq.isSelfAdjoint).pow 2)
  rw [CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos]
  refine ⟨hsa, fun x hx ↦ ?_⟩
  have hnorm_sq : ‖(p - q) ^ 2‖ < 1 := by
    calc ‖(p - q) ^ 2‖ ≤ ‖p - q‖ ^ 2 := norm_pow_le (p - q) 2
      _ < 1 ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (p - q)]) hpq
      _ = 1 := one_pow 2
  have hx' : 1 - x ∈ spectrum ℝ ((p - q) ^ 2) := by
    rw [spectrum.mem_iff] at hx ⊢
    intro hu; apply hx
    have heq : algebraMap ℝ A x - (1 - (p - q) ^ 2) =
        -(algebraMap ℝ A (1 - x) - (p - q) ^ 2) := by rw [map_sub, map_one]; abel
    exact heq ▸ hu.neg
  have hyn : ‖1 - x‖ ≤ ‖(p - q) ^ 2‖ := spectrum.norm_le_norm_of_mem hx'
  rw [Real.norm_eq_abs] at hyn
  linarith [le_abs_self (1 - x)]

private lemma commute_closeProjIntertwiner_rpow {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    Commute (closeProjIntertwiner p q) ((1 - (p - q) ^ 2) ^ (-(1 / 2 : ℝ))) := by
  set s : A := 1 - (p - q) ^ 2
  set h0 : A := s ^ (-(1 / 2 : ℝ))
  have hps : Commute p s := commute_one_sub_sq_sub hp.isIdempotentElem hq.isIdempotentElem
  have hqs : Commute q s := by
    have hsub : (q - p) ^ 2 = (p - q) ^ 2 := by noncomm_ring
    change Commute q (1 - (p - q) ^ 2)
    exact hsub ▸ commute_one_sub_sq_sub hq.isIdempotentElem hp.isIdempotentElem
  have hp_h0 : Commute p h0 := (hps.symm.cfc_nnreal (fun x ↦ x ^ (-(1 / 2 : ℝ)))).symm
  have hq_h0 : Commute q h0 := (hqs.symm.cfc_nnreal (fun x ↦ x ^ (-(1 / 2 : ℝ)))).symm
  exact (hq_h0.mul_left hp_h0).add_left
    (((Commute.one_left h0).sub_left hq_h0).mul_left ((Commute.one_left h0).sub_left hp_h0))

/-- For $*$-projections $p, q \in A$ with $\|p - q\| < 1$, the polar product
$z (1 - (p - q)^2)^{-1/2}$ is unitary in $A$. -/
theorem polar_closeProjIntertwiner_mem_unitary {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) :
    closeProjIntertwiner p q * (1 - (p - q) ^ 2) ^ (-(1 / 2 : ℝ)) ∈ unitary A := by
  set s : A := 1 - (p - q) ^ 2
  set h0 : A := s ^ (-(1 / 2 : ℝ))
  have hs_pos : IsStrictlyPositive s := isStrictlyPositive_one_sub_sq_sub hp hq hpq
  have hs_nonneg : 0 ≤ s := hs_pos.nonneg
  have hh0_sa : IsSelfAdjoint h0 := (CFC.rpow_nonneg (a := s) (y := -(1 / 2 : ℝ))).isSelfAdjoint
  have hz_h0 : Commute (closeProjIntertwiner p q) h0 := commute_closeProjIntertwiner_rpow hp hq
  have hh0_s_h0 : h0 * s * h0 = 1 := by
    have hs1 : s = s ^ (1 : ℝ) := (CFC.rpow_one s hs_nonneg).symm
    calc h0 * s * h0 = s ^ (-(1 / 2 : ℝ)) * s ^ (1 : ℝ) * s ^ (-(1 / 2 : ℝ)) := by nth_rw 1 [hs1]
      _ = s ^ (-(1 / 2 : ℝ) + 1) * s ^ (-(1 / 2 : ℝ)) := by rw [← CFC.rpow_add hs_pos.isUnit]
      _ = s ^ (-(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ)) := by rw [← CFC.rpow_add hs_pos.isUnit]
      _ = s ^ (0 : ℝ) := by norm_num
      _ = 1 := CFC.rpow_zero s hs_nonneg
  have hh0_sq_s : h0 * h0 * s = 1 := by
    have hh0_2 : h0 * h0 = s ^ (-1 : ℝ) := by
      calc s ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))
          = s ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) := (CFC.rpow_add hs_pos.isUnit).symm
        _ = s ^ (-1 : ℝ) := by norm_num
    calc h0 * h0 * s = s ^ (-1 : ℝ) * s ^ (1 : ℝ) := by
          rw [hh0_2]; exact congr_arg (s ^ (-1 : ℝ) * ·) (CFC.rpow_one s hs_nonneg).symm
      _ = s ^ ((-1 : ℝ) + 1) := (CFC.rpow_add hs_pos.isUnit).symm
      _ = s ^ (0 : ℝ) := by norm_num
      _ = 1 := CFC.rpow_zero s hs_nonneg
  rw [Unitary.mem_iff]
  refine ⟨?_, ?_⟩
  · rw [star_mul, hh0_sa.star_eq, mul_assoc, ← mul_assoc (star (closeProjIntertwiner p q)),
      star_closeProjIntertwiner_mul_self hp hq, ← mul_assoc, hh0_s_h0]
  · calc closeProjIntertwiner p q * h0 * star (closeProjIntertwiner p q * h0)
        = (h0 * closeProjIntertwiner p q) * (h0 * star (closeProjIntertwiner p q)) := by
            rw [star_mul, hh0_sa.star_eq, hz_h0.eq]
      _ = h0 * ((closeProjIntertwiner p q * h0) * star (closeProjIntertwiner p q)) := by
            simp only [mul_assoc]
      _ = h0 * ((h0 * closeProjIntertwiner p q) * star (closeProjIntertwiner p q)) := by
            rw [hz_h0.eq]
      _ = h0 * h0 * s := by
            rw [mul_assoc h0 (closeProjIntertwiner p q),
              closeProjIntertwiner_mul_star_self hp hq, mul_assoc]
      _ = 1 := hh0_sq_s

/-- If $p, q \in A$ are $*$-projections with $\|p - q\| < 1$, then $z = q p + (1 - q)(1 - p)$ is
invertible in $A$. -/
theorem isUnit_closeProjIntertwiner {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) :
    IsUnit (closeProjIntertwiner p q) := by
  obtain ⟨u, hu⟩ := (isStrictlyPositive_one_sub_sq_sub hp hq hpq).isUnit
  have h1 : closeProjIntertwiner p q * (star (closeProjIntertwiner p q) * ↑u⁻¹) = 1 := by
    rw [← mul_assoc, closeProjIntertwiner_mul_star_self hp hq, ← hu, u.mul_inv]
  have h2 : (↑u⁻¹ * star (closeProjIntertwiner p q)) * closeProjIntertwiner p q = 1 := by
    rw [mul_assoc, star_closeProjIntertwiner_mul_self hp hq, ← hu, u.inv_mul]
  have heq : ↑u⁻¹ * star (closeProjIntertwiner p q) = star (closeProjIntertwiner p q) * ↑u⁻¹ := by
    calc ↑u⁻¹ * star (closeProjIntertwiner p q)
        = (↑u⁻¹ * star (closeProjIntertwiner p q)) *
            (closeProjIntertwiner p q * (star (closeProjIntertwiner p q) * ↑u⁻¹)) := by
              rw [h1, mul_one]
      _ = ((↑u⁻¹ * star (closeProjIntertwiner p q)) * closeProjIntertwiner p q) *
            (star (closeProjIntertwiner p q) * ↑u⁻¹) := by simp only [mul_assoc]
      _ = star (closeProjIntertwiner p q) * ↑u⁻¹ := by rw [h2, one_mul]
  exact ⟨⟨closeProjIntertwiner p q, star (closeProjIntertwiner p q) * ↑u⁻¹, h1, heq ▸ h2⟩, rfl⟩
end IntertwinerCStar
end CStarAlgebra

namespace IsStarProjection

section UnitaryConj
variable {A : Type*} [Ring A] [StarRing A]

/-- Unitary conjugation $u r u^*$ preserves $*$-projections in any $*$-ring. -/
theorem unitary_conj {r : A} (hr : IsStarProjection r) (u : unitary A) :
    IsStarProjection ((u : A) * r * star (u : A)) where
  isIdempotentElem := by
    change ((u : A) * r * star (u : A)) * ((u : A) * r * star (u : A)) = (u : A) * r * star (u : A)
    calc (u : A) * r * star (u : A) * ((u : A) * r * star (u : A))
        = (u : A) * r * (star (u : A) * (u : A)) * r * star (u : A) := by simp only [mul_assoc]
      _ = (u : A) * (r * r) * star (u : A) := by
          rw [Unitary.coe_star_mul_self, mul_one, mul_assoc (u : A) r r]
      _ = (u : A) * r * star (u : A) := by rw [hr.isIdempotentElem.eq]
  isSelfAdjoint := by
    rw [IsSelfAdjoint, star_mul, star_mul, star_star, hr.isSelfAdjoint.star_eq, mul_assoc]

end UnitaryConj
section CloseProjUnitary
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Given $*$-projections $p, q \in A$ with $\|p - q\| < 1$, the polar unitary
$u = z (1 - (p - q)^2)^{-1/2} \in \mathcal{U}(A)$ of $z = q p + (1 - q)(1 - p)$ conjugates $p$ to
$q$ within distance $\sqrt{2}$ of $1$. -/
noncomputable def closeProjUnitary {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) : unitary A :=
  ⟨CStarAlgebra.closeProjIntertwiner p q * (1 - (p - q) ^ 2) ^ (-(1 / 2 : ℝ)),
    CStarAlgebra.polar_closeProjIntertwiner_mem_unitary hp hq hpq⟩

/-- Definitional unfolding of `IsStarProjection.closeProjUnitary`. -/
lemma closeProjUnitary_def {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) :
    hp.closeProjUnitary hq hpq =
      ⟨CStarAlgebra.closeProjIntertwiner p q * (1 - (p - q) ^ 2) ^ (-(1 / 2 : ℝ)),
        CStarAlgebra.polar_closeProjIntertwiner_mem_unitary hp hq hpq⟩ := rfl

/-- Underlying element $z (1 - (p - q)^2)^{-1/2} \in A$ of `closeProjUnitary`. -/
@[grind =]
lemma coe_closeProjUnitary {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) :
    (hp.closeProjUnitary hq hpq : A) =
      CStarAlgebra.closeProjIntertwiner p q * (1 - (p - q) ^ 2) ^ (-(1 / 2 : ℝ)) := rfl

/-- The polar unitary $u = z(z^* z)^{-1/2}$ intertwines $p$ and $q$: $u p = q u$. -/
theorem closeProjUnitary_mul {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) :
    (hp.closeProjUnitary hq hpq : A) * p = q * (hp.closeProjUnitary hq hpq : A) := by
  rw [coe_closeProjUnitary]
  have hps : Commute p (1 - (p - q) ^ 2) :=
    CStarAlgebra.commute_one_sub_sq_sub hp.isIdempotentElem hq.isIdempotentElem
  have hp_h0 : Commute p ((1 - (p - q) ^ 2) ^ (-(1 / 2 : ℝ))) :=
    (hps.symm.cfc_nnreal (fun x ↦ x ^ (-(1 / 2 : ℝ)))).symm
  rw [mul_assoc, hp_h0.symm.eq, ← mul_assoc,
    ← CStarAlgebra.mul_closeProjIntertwiner hp.isIdempotentElem hq.isIdempotentElem, mul_assoc]

/-- The polar unitary $u = z(z^* z)^{-1/2}$ conjugates $p$ to $q$: $u p u^* = q$. -/
@[simp, grind =]
theorem closeProjUnitary_conj {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) :
    (hp.closeProjUnitary hq hpq : A) * p * star (hp.closeProjUnitary hq hpq : A) = q := by
  rw [hp.closeProjUnitary_mul hq hpq, mul_assoc, (hp.closeProjUnitary hq hpq).property.2, mul_one]

/-- Norm bound $\|u - 1\| < \sqrt{2}$ for the polar unitary of $*$-projections within distance $1$.
-/
theorem norm_closeProjUnitary_sub_one_lt_sqrt_two {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) :
    ‖(hp.closeProjUnitary hq hpq : A) - 1‖ < Real.sqrt 2 := by
  nontriviality A
  set s : A := 1 - (p - q) ^ 2
  set h0 : A := s ^ (-(1 / 2 : ℝ))
  set u : A := (hp.closeProjUnitary hq hpq : A)
  have hs_pos : IsStrictlyPositive s := CStarAlgebra.isStrictlyPositive_one_sub_sq_sub hp hq hpq
  have hs_nonneg : 0 ≤ s := hs_pos.nonneg
  have hs_sa : IsSelfAdjoint s := hs_pos.isSelfAdjoint
  have hs_le_one : s ≤ 1 := by
    have hsq_nonneg : 0 ≤ (p - q) ^ 2 := by
      rw [sq]; nth_rw 1 [← (hp.isSelfAdjoint.sub hq.isSelfAdjoint).star_eq]
      exact star_mul_self_nonneg (p - q)
    exact sub_le_self 1 hsq_nonneg
  have hh0_sa : IsSelfAdjoint h0 := (CFC.rpow_nonneg (a := s) (y := -(1 / 2 : ℝ))).isSelfAdjoint
  have hzs_h0 : Commute (star (CStarAlgebra.closeProjIntertwiner p q)) h0 := by
    have h := (CStarAlgebra.commute_closeProjIntertwiner_rpow hp hq).star_star
    rwa [hh0_sa.star_eq] at h
  have hsum : CStarAlgebra.closeProjIntertwiner p q +
      star (CStarAlgebra.closeProjIntertwiner p q) = (2 : ℝ) • s := by
    rw [CStarAlgebra.star_closeProjIntertwiner hp.isSelfAdjoint hq.isSelfAdjoint,
      CStarAlgebra.closeProjIntertwiner_def, CStarAlgebra.closeProjIntertwiner_def, two_smul]
    have hsq : (p - q) ^ 2 = p * p + q * q - p * q - q * p := by noncomm_ring
    change q * p + (1 - q) * (1 - p) + (p * q + (1 - p) * (1 - q)) =
      (1 - (p - q) ^ 2) + (1 - (p - q) ^ 2)
    rw [hsq, hp.isIdempotentElem.eq, hq.isIdempotentElem.eq]; noncomm_ring
  have hs_h0 : s * h0 = s ^ (1 / 2 : ℝ) := by
    have hs1 : s = s ^ (1 : ℝ) := (CFC.rpow_one s hs_nonneg).symm
    calc s * h0 = s ^ (1 : ℝ) * s ^ (-(1 / 2 : ℝ)) := by nth_rw 1 [hs1]
      _ = s ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (CFC.rpow_add hs_pos.isUnit).symm
      _ = s ^ (1 / 2 : ℝ) := by norm_num
  have hu_sub_sq : star (u - 1) * (u - 1) = (2 : ℝ) • (1 - s ^ (1 / 2 : ℝ)) := by
    have hu_sum : u + star u = (2 : ℝ) • (s * h0) := by
      change CStarAlgebra.closeProjIntertwiner p q * h0 +
        star (CStarAlgebra.closeProjIntertwiner p q * h0) = (2 : ℝ) • (s * h0)
      rw [star_mul, hh0_sa.star_eq, ← hzs_h0.eq, ← add_mul, hsum, smul_mul_assoc]
    have hu1 : star u * u = 1 := (hp.closeProjUnitary hq hpq).property.1
    calc star (u - 1) * (u - 1)
        = star u * u + 1 - (u + star u) := by rw [star_sub, star_one]; noncomm_ring
      _ = (2 : ℝ) • (1 : A) - (2 : ℝ) • (s ^ (1 / 2 : ℝ)) := by
          rw [hu1, hu_sum, hs_h0, two_smul ℝ (1 : A)]
      _ = (2 : ℝ) • (1 - s ^ (1 / 2 : ℝ)) := (smul_sub (2 : ℝ) 1 _).symm
  have hnorm_one_sub_lt : ‖1 - s ^ (1 / 2 : ℝ)‖ < 1 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (spectrum ℝ s) :=
      ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ .inr (by norm_num)
    have hcfc : 1 - s ^ (1 / 2 : ℝ) = cfc (fun t : ℝ ↦ 1 - t ^ (1 / 2 : ℝ)) s := by
      rw [CFC.rpow_eq_cfc_real (ha := hs_nonneg), ← cfc_const_one ℝ s hs_sa,
        ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) s continuousOn_const hcont]
    rw [hcfc]
    obtain ⟨⟨x, hx_mem, hx_eq⟩, _⟩ :=
      IsGreatest.norm_cfc (fun t : ℝ ↦ 1 - t ^ (1 / 2 : ℝ)) s
        (continuousOn_const.sub hcont) hs_sa
    rw [← hx_eq]; dsimp only; rw [Real.norm_eq_abs]
    have hx_pos : 0 < x :=
      (CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mp hs_pos).2 x hx_mem
    have hx_le : x ≤ 1 := by
      have h1 : ‖s‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg s hs_nonneg).mpr hs_le_one
      have h2 : ‖x‖ ≤ ‖s‖ := spectrum.norm_le_norm_of_mem hx_mem
      rw [Real.norm_eq_abs, abs_of_pos hx_pos] at h2; exact h2.trans h1
    rw [← Real.sqrt_eq_rpow]
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hsqrt_le : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx_le
    rw [abs_of_nonneg (by linarith)]; linarith
  have hnorm_sq_lt : ‖u - 1‖ ^ 2 < 2 := by
    rw [sq, ← CStarRing.norm_star_mul_self, hu_sub_sq, norm_smul, Real.norm_ofNat]; linarith
  exact (Real.lt_sqrt (norm_nonneg _)).mpr hnorm_sq_lt

/-- The polar unitary $u = z(z^* z)^{-1/2}$ lies inside the open ball of radius $2$ around $1$. -/
theorem norm_closeProjUnitary_sub_one_lt_two {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) :
    ‖(hp.closeProjUnitary hq hpq : A) - 1‖ < 2 := by
  have hsqrt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  exact (hp.norm_closeProjUnitary_sub_one_lt_sqrt_two hq hpq).trans hsqrt

/-- The polar unitary $u = z(z^* z)^{-1/2}$ equals $\exp(i \arg(u))$. -/
@[simp, grind =]
theorem expUnitary_argSelfAdjoint_closeProjUnitary {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) :
    selfAdjoint.expUnitary (Unitary.argSelfAdjoint (hp.closeProjUnitary hq hpq)) =
      hp.closeProjUnitary hq hpq :=
  expUnitary_argSelfAdjoint (hp.norm_closeProjUnitary_sub_one_lt_two hq hpq)

/-- The polar unitary $u = z(z^* z)^{-1/2}$ belongs to the path component of $1$ in
$\mathcal{U}(A)$. -/
theorem closeProjUnitary_mem_pathComponent {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) :
    hp.closeProjUnitary hq hpq ∈ pathComponent (1 : unitary A) := by
  rw [← hp.expUnitary_argSelfAdjoint_closeProjUnitary hq hpq]
  exact selfAdjoint.joined_one_expUnitary _

/-- Continuous path $t \mapsto \exp(i t h) p \exp(-i t h)$ in the space of $*$-projections of $A$
joining $p$ to $q$ when $\|p - q\| < 1$, where $h = \arg(u) \in A_{\mathrm{sa}}$. -/
noncomputable def closeProjPath {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) :
    Path (⟨p, hp⟩ : {r : A // IsStarProjection r}) ⟨q, hq⟩ where
  toFun t :=
    let h := Unitary.argSelfAdjoint (hp.closeProjUnitary hq hpq)
    let u_t := selfAdjoint.expUnitary ((t : ℝ) • h)
    ⟨(u_t : A) * p * star (u_t : A), hp.unitary_conj u_t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hu : Continuous fun t : unitInterval ↦
        (selfAdjoint.expUnitary
          ((t : ℝ) • Unitary.argSelfAdjoint (hp.closeProjUnitary hq hpq)) : A) :=
      continuous_subtypeVal.comp
        (selfAdjoint.continuous_expUnitary.comp (continuous_subtypeVal.smul continuous_const))
    exact (hu.mul continuous_const).mul hu.star
  source' := by ext; simp
  target' := by
    apply Subtype.ext
    change (selfAdjoint.expUnitary
        ((1 : ℝ) • Unitary.argSelfAdjoint (hp.closeProjUnitary hq hpq)) : A) * p *
      star (selfAdjoint.expUnitary
        ((1 : ℝ) • Unitary.argSelfAdjoint (hp.closeProjUnitary hq hpq)) : A) = q
    rw [one_smul, hp.expUnitary_argSelfAdjoint_closeProjUnitary hq hpq,
      hp.closeProjUnitary_conj hq hpq]

/-- Evaluation formula for the underlying element of `IsStarProjection.closeProjPath` at
$t \in [0, 1]$. -/
@[simp, grind =]
lemma coe_closeProjPath_apply {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) (t : unitInterval) :
    ((hp.closeProjPath hq hpq t : {r : A // IsStarProjection r}) : A) =
      (selfAdjoint.expUnitary
          ((t : ℝ) • Unitary.argSelfAdjoint (hp.closeProjUnitary hq hpq)) : A) * p *
        star (selfAdjoint.expUnitary
          ((t : ℝ) • Unitary.argSelfAdjoint (hp.closeProjUnitary hq hpq)) : A) := rfl

/-- Exponential-conjugation form $\exp(i t h) p \exp(-i t h)$ of `closeProjPath`. -/
theorem coe_closeProjPath_apply_eq_exp_neg {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) (t : unitInterval) :
    ((hp.closeProjPath hq hpq t : {r : A // IsStarProjection r}) : A) =
      (selfAdjoint.expUnitary
          ((t : ℝ) • Unitary.argSelfAdjoint (hp.closeProjUnitary hq hpq)) : A) * p *
        (selfAdjoint.expUnitary
          (-((t : ℝ) • Unitary.argSelfAdjoint (hp.closeProjUnitary hq hpq))) : A) := by
  rw [coe_closeProjPath_apply, ← Unitary.coe_star, selfAdjoint.star_expUnitary]
end CloseProjUnitary
end IsStarProjection

/-! ### Kaplansky Orthogonalization of Idempotents and Stability of Near-Projections -/

namespace CStarAlgebra

section KaplanskyAlgebraic
variable {A : Type*} [Ring A] [StarRing A]

/-- Kaplansky's weight element $w = 1 + (e - e^*)^*(e - e^*)$ associated with $e \in A$. -/
def kaplanskyWeight (e : A) : A := 1 + star (e - star e) * (e - star e)

/-- Definitional unfolding of `CStarAlgebra.kaplanskyWeight`. -/
lemma kaplanskyWeight_def (e : A) : kaplanskyWeight e = 1 + star (e - star e) * (e - star e) := rfl

/-- Kaplansky's weight $w = 1 + (e - e^*)^*(e - e^*)$ is self-adjoint for every $e \in A$. -/
@[simp]
theorem isSelfAdjoint_kaplanskyWeight (e : A) : IsSelfAdjoint (kaplanskyWeight e) :=
  .add (.one A) (.star_mul_self (e - star e))

/-- For a self-adjoint element $e \in A$, Kaplansky's weight $1 + (e - e^*)^*(e - e^*)$ equals
$1$. -/
@[simp, grind =]
lemma kaplanskyWeight_of_isSelfAdjoint {e : A} (he : IsSelfAdjoint e) :
    kaplanskyWeight e = 1 := by simp [kaplanskyWeight_def, he.star_eq]

/-- Every idempotent $e \in A$ commutes with its Kaplansky weight $w = 1 + (e - e^*)^*(e - e^*)$. -/
theorem commute_kaplanskyWeight {e : A} (he : IsIdempotentElem e) :
    Commute e (kaplanskyWeight e) := by
  rw [commute_iff_eq, kaplanskyWeight_def]; simp only [star_sub, star_star]
  have h1 : e * (1 + (star e - e) * (e - star e)) =
      e + e * star e * e - e * (star e * star e) - (e * e) * e + (e * e) * star e := by
    noncomm_ring
  have h2 : (1 + (star e - e) * (e - star e)) * e =
      e + star e * (e * e) - (star e * star e) * e - e * (e * e) + e * star e * e := by
    noncomm_ring
  rw [h1, h2, he.eq, he.star.eq, he.eq]; abel

/-- The adjoint $e^*$ of every idempotent $e \in A$ commutes with $w = 1 + (e - e^*)^*(e - e^*)$. -/
theorem commute_star_kaplanskyWeight {e : A} (he : IsIdempotentElem e) :
    Commute (star e) (kaplanskyWeight e) := by
  have h := (commute_kaplanskyWeight he).star_star
  rwa [(isSelfAdjoint_kaplanskyWeight e).star_eq] at h

private lemma mul_star_mul_eq_kaplanskyWeight_mul {e : A} (he : IsIdempotentElem e) :
    e * star e * e = kaplanskyWeight e * e := by
  rw [kaplanskyWeight_def]; simp only [star_sub, star_star]
  have h2 : (1 + (star e - e) * (e - star e)) * e =
      e + star e * (e * e) - (star e * star e) * e - e * (e * e) + e * star e * e := by
    noncomm_ring
  rw [h2, he.eq, he.star.eq, he.eq]; abel

end KaplanskyAlgebraic
section KaplanskyCStar
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Kaplansky's weight satisfies $1 \le w$ in the spectral order of $A$. -/
theorem one_le_kaplanskyWeight (e : A) : 1 ≤ kaplanskyWeight e :=
  le_add_of_nonneg_right (star_mul_self_nonneg (e - star e))

/-- Kaplansky's weight is positive ($0 \le w$) in $A$. -/
theorem kaplanskyWeight_nonneg (e : A) : 0 ≤ kaplanskyWeight e :=
  zero_le_one.trans (one_le_kaplanskyWeight e)

/-- Kaplansky's weight $w \ge 1$ is strictly positive in $A$. -/
theorem isStrictlyPositive_kaplanskyWeight (e : A) : IsStrictlyPositive (kaplanskyWeight e) :=
  (IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩).of_le (one_le_kaplanskyWeight e)

/-- Kaplansky's weight $w = 1 + (e - e^*)^*(e - e^*)$ is invertible in $A$. -/
theorem isUnit_kaplanskyWeight (e : A) : IsUnit (kaplanskyWeight e) :=
  (isStrictlyPositive_kaplanskyWeight e).isUnit

/-- Kaplansky's weight $w = 1 + (e - e^*)^*(e - e^*)$ bundled as a unit of $A$. -/
noncomputable def kaplanskyWeightUnit (e : A) : Aˣ := (isUnit_kaplanskyWeight e).unit

/-- Definitional unfolding of `CStarAlgebra.kaplanskyWeightUnit`. -/
lemma kaplanskyWeightUnit_def (e : A) : kaplanskyWeightUnit e = (isUnit_kaplanskyWeight e).unit :=
  rfl

/-- Coercion of `CStarAlgebra.kaplanskyWeightUnit e` to $A$ equals `kaplanskyWeight e`. -/
@[simp, grind =]
lemma coe_kaplanskyWeightUnit (e : A) :
    (kaplanskyWeightUnit e : A) = kaplanskyWeight e := IsUnit.unit_spec _

/-- For a self-adjoint element $e \in A$, `CStarAlgebra.kaplanskyWeightUnit e` equals $1$. -/
@[simp, grind =]
lemma kaplanskyWeightUnit_of_isSelfAdjoint {e : A} (he : IsSelfAdjoint e) :
    kaplanskyWeightUnit e = 1 := by ext; simp [he]

private lemma isSelfAdjoint_inv_kaplanskyWeightUnit (e : A) :
    IsSelfAdjoint (↑(kaplanskyWeightUnit e)⁻¹ : A) := by
  rw [← Ring.inverse_unit, coe_kaplanskyWeightUnit]
  exact (isSelfAdjoint_kaplanskyWeight e).ringInverse

/-- Every idempotent $e \in A$ commutes with $w^{-1}$. -/
theorem commute_inv_kaplanskyWeightUnit {e : A} (he : IsIdempotentElem e) :
    Commute e (↑(kaplanskyWeightUnit e)⁻¹ : A) :=
  ((coe_kaplanskyWeightUnit e).symm ▸ commute_kaplanskyWeight he).units_inv_right

/-- The adjoint $e^*$ of every idempotent $e \in A$ commutes with $w^{-1}$. -/
theorem commute_star_inv_kaplanskyWeightUnit {e : A} (he : IsIdempotentElem e) :
    Commute (star e) (↑(kaplanskyWeightUnit e)⁻¹ : A) :=
  ((coe_kaplanskyWeightUnit e).symm ▸ commute_star_kaplanskyWeight he).units_inv_right

/-- Kaplansky's orthogonalization $\omega(e) = e e^* w^{-1}$ turning an idempotent $e \in A$ into a
$*$-projection with the same range as $e$. -/
noncomputable def kaplanskyOrthogonalize (e : A) : A :=
  e * star e * ↑(kaplanskyWeightUnit e)⁻¹

/-- Definitional unfolding of `CStarAlgebra.kaplanskyOrthogonalize`. -/
lemma kaplanskyOrthogonalize_def (e : A) :
    kaplanskyOrthogonalize e = e * star e * ↑(kaplanskyWeightUnit e)⁻¹ := rfl

/-- Left absorption $\omega(e) e = e$ for any idempotent $e \in A$. -/
@[simp, grind =]
theorem kaplanskyOrthogonalize_mul_self {e : A} (he : IsIdempotentElem e) :
    kaplanskyOrthogonalize e * e = e := by
  rw [kaplanskyOrthogonalize_def]
  set u := kaplanskyWeightUnit e
  have hcomm := commute_inv_kaplanskyWeightUnit he
  rw [mul_assoc (e * star e), hcomm.symm.eq, ← mul_assoc, mul_star_mul_eq_kaplanskyWeight_mul he,
    ← coe_kaplanskyWeightUnit, mul_assoc, hcomm.eq, ← mul_assoc, u.mul_inv, one_mul]

/-- Right absorption $e \omega(e) = \omega(e)$ for any idempotent $e \in A$. -/
@[simp, grind =]
theorem mul_kaplanskyOrthogonalize {e : A} (he : IsIdempotentElem e) :
    e * kaplanskyOrthogonalize e = kaplanskyOrthogonalize e := by
  rw [kaplanskyOrthogonalize_def, ← mul_assoc, ← mul_assoc, he.eq]

/-- Kaplansky's orthogonalization $\omega(e) = e e^* w^{-1}$ of an idempotent $e \in A$ is a
$*$-projection. -/
theorem isStarProjection_kaplanskyOrthogonalize {e : A} (he : IsIdempotentElem e) :
    IsStarProjection (kaplanskyOrthogonalize e) where
  isSelfAdjoint := by
    rw [kaplanskyOrthogonalize_def, IsSelfAdjoint, star_mul, star_mul, star_star,
      (isSelfAdjoint_inv_kaplanskyWeightUnit e).star_eq]
    exact ((commute_inv_kaplanskyWeightUnit he).mul_left
      (commute_star_inv_kaplanskyWeightUnit he)).symm.eq
  isIdempotentElem := by
    change kaplanskyOrthogonalize e * kaplanskyOrthogonalize e = kaplanskyOrthogonalize e
    nth_rw 2 [kaplanskyOrthogonalize_def]
    calc kaplanskyOrthogonalize e * (e * star e * ↑(kaplanskyWeightUnit e)⁻¹)
        = (kaplanskyOrthogonalize e * e) * (star e * ↑(kaplanskyWeightUnit e)⁻¹) := by
            simp only [mul_assoc]
      _ = kaplanskyOrthogonalize e := by
          rw [kaplanskyOrthogonalize_mul_self he, ← mul_assoc, kaplanskyOrthogonalize_def]

/-- Kaplansky's orthogonalization fixes every $*$-projection: $\omega(e) = e$. -/
@[simp, grind =]
theorem kaplanskyOrthogonalize_eq_self {e : A} (he : IsStarProjection e) :
    kaplanskyOrthogonalize e = e := by
  rw [kaplanskyOrthogonalize_def, kaplanskyWeightUnit_of_isSelfAdjoint he.isSelfAdjoint,
    inv_one, Units.val_one, mul_one, he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq]

end KaplanskyCStar
section NearProjection
variable {A : Type*} [CStarAlgebra A]

/-- Spectral-gap projector $\mathbf{1}_{(1/2, \infty)}(a)$ associated with a self-adjoint
near-projection $a \in A$. -/
noncomputable def nearProjection (a : A) : A :=
  cfc ((Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ)) a

/-- Definitional unfolding of `CStarAlgebra.nearProjection`. -/
lemma nearProjection_def (a : A) :
    nearProjection a = cfc ((Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ)) a := rfl

private lemma abs_sq_sub_le_norm_of_mem_spectrum {a : A} (ha : IsSelfAdjoint a)
    {t : ℝ} (ht : t ∈ spectrum ℝ a) : |t ^ 2 - t| ≤ ‖a ^ 2 - a‖ := by
  have hpoly : a ^ 2 - a = cfc (fun x : ℝ ↦ x ^ 2 - x) a := by
    rw [cfc_sub (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ x) a (continuousOn_id.pow 2) continuousOn_id,
      cfc_pow_id (R := ℝ) a 2 ha, cfc_id' ℝ a ha]
  rw [← Real.norm_eq_abs, hpoly]
  exact norm_apply_le_norm_cfc (fun x : ℝ ↦ x ^ 2 - x) a ht
    ((continuousOn_id.pow 2).sub continuousOn_id) ha

/-- If $a \in A_{\mathrm{sa}}$ satisfies $\|a^2 - a\| < 1/4$, then
$1/2 \notin \sigma_{\mathbb{R}}(a)$. -/
theorem one_half_notMem_spectrum_of_norm_sq_sub_lt {a : A}
    (ha : IsSelfAdjoint a) (ha_near : ‖a ^ 2 - a‖ < 1 / 4) :
    (1 / 2 : ℝ) ∉ spectrum ℝ a := fun hmem ↦ by
  have h1 := abs_sq_sub_le_norm_of_mem_spectrum ha hmem
  have h2 : |(1 / 2 : ℝ) ^ 2 - 1 / 2| = 1 / 4 := by norm_num
  linarith

/-- For every $a \in A$, `CStarAlgebra.nearProjection a` is a $*$-projection. -/
@[simp]
theorem isStarProjection_nearProjection (a : A) : IsStarProjection (nearProjection a) :=
  TauCeti.isStarProjection_cfc_indicator a (Set.Ioi (1 / 2 : ℝ))

/-- For every $a \in A$, `CStarAlgebra.nearProjection a` commutes with $a$. -/
theorem commute_nearProjection (a : A) : Commute (nearProjection a) a :=
  Commute.cfc_real (Commute.refl a) _

/-- Quantitative stability of near-projections: if $a \in A_{\mathrm{sa}}$ satisfies
$\|a^2 - a\| < 1/4$, then $p = \mathbf{1}_{(1/2, \infty)}(a)$ satisfies
$\|p - a\| \le 2 \|a^2 - a\|$. -/
theorem norm_nearProjection_sub_le {a : A}
    (ha : IsSelfAdjoint a) (ha_near : ‖a ^ 2 - a‖ < 1 / 4) :
    ‖nearProjection a - a‖ ≤ 2 * ‖a ^ 2 - a‖ := by
  have hnotMem := one_half_notMem_spectrum_of_norm_sq_sub_lt ha ha_near
  have hcont_ind : ContinuousOn ((Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ)) (spectrum ℝ a) := by
    classical
    rw [← Set.piecewise_eq_indicator]
    refine ContinuousOn.piecewise (fun x hx ↦ ?_) continuousOn_const continuousOn_const
    have hx2 : x = 1 / 2 := by
      have hfr : frontier (Set.Ioi (1 / 2 : ℝ)) = {1 / 2} := frontier_Ioi
      exact Set.mem_singleton_iff.mp (hfr ▸ hx.2)
    exact absurd (hx2 ▸ hx.1) hnotMem
  rw [nearProjection_def]; nth_rw 2 [← cfc_id' ℝ a ha]
  rw [← cfc_sub ((Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ)) (fun x : ℝ ↦ x) a
    hcont_ind continuousOn_id]
  refine norm_cfc_le (by positivity) fun t ht ↦ ?_
  have ht_ne : t ≠ 1 / 2 := fun heq ↦ hnotMem (heq ▸ ht)
  have hgap := abs_sq_sub_le_norm_of_mem_spectrum ha ht
  rw [Real.norm_eq_abs]
  rcases lt_or_gt_of_ne ht_ne with hlt | hgt
  · rw [Set.indicator_of_notMem (not_lt.mpr hlt.le), zero_sub, abs_neg]
    have h1mt : 0 < 1 - t := by linarith
    have hprod : |t| * (1 - t) = |t ^ 2 - t| := by
      calc |t| * (1 - t) = |t| * |1 - t| := by rw [abs_of_pos h1mt]
        _ = |t * (1 - t)| := (abs_mul t (1 - t)).symm
        _ = |-(t ^ 2 - t)| := by congr 1; ring
        _ = |t ^ 2 - t| := abs_neg _
    nlinarith [abs_nonneg t]
  · rw [Set.indicator_of_mem hgt, Pi.one_apply]
    have ht_pos : 0 < t := by linarith
    have hprod : |1 - t| * t = |t ^ 2 - t| := by
      calc |1 - t| * t = |1 - t| * |t| := by rw [abs_of_pos ht_pos]
        _ = |(1 - t) * t| := (abs_mul (1 - t) t).symm
        _ = |-(t ^ 2 - t)| := by congr 1; ring
        _ = |t ^ 2 - t| := abs_neg _
    nlinarith [abs_nonneg (1 - t)]

/-- If $a \in A_{\mathrm{sa}}$ satisfies $\|a^2 - a\| < 1/4$, then $\|p - a\| < 1/2$. -/
theorem norm_nearProjection_sub_lt_one_half {a : A}
    (ha : IsSelfAdjoint a) (ha_near : ‖a ^ 2 - a‖ < 1 / 4) :
    ‖nearProjection a - a‖ < 1 / 2 :=
  (norm_nearProjection_sub_le ha ha_near).trans_lt (by linarith)
end NearProjection
end CStarAlgebra

namespace IsIdempotentElem

section KaplanskyPath
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every affine combination $(1 - t)e + t \omega(e)$ ($t \in \mathbb{R}$) between an idempotent
$e \in A$ and its Kaplansky orthogonalization $\omega(e)$ is idempotent. -/
theorem affine_kaplanskyOrthogonalize {e : A} (he : IsIdempotentElem e) (t : ℝ) :
    IsIdempotentElem (((1 - t : ℝ) : ℂ) • e + (t : ℂ) • CStarAlgebra.kaplanskyOrthogonalize e) := by
  set p := CStarAlgebra.kaplanskyOrthogonalize e
  have hp : IsIdempotentElem p :=
    (CStarAlgebra.isStarProjection_kaplanskyOrthogonalize he).isIdempotentElem
  have hpe : p * e = e := CStarAlgebra.kaplanskyOrthogonalize_mul_self he
  have hep : e * p = p := CStarAlgebra.mul_kaplanskyOrthogonalize he
  rw [IsIdempotentElem]
  calc (((1 - t : ℝ) : ℂ) • e + (t : ℂ) • p) * (((1 - t : ℝ) : ℂ) • e + (t : ℂ) • p)
      = (((1 - t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ)) • (e * e) +
        (((1 - t : ℝ) : ℂ) * (t : ℂ)) • (e * p) +
        ((t : ℂ) * ((1 - t : ℝ) : ℂ)) • (p * e) +
        ((t : ℂ) * (t : ℂ)) • (p * p) := by
          simp only [add_mul, mul_add, smul_mul_smul_comm]; abel
    _ = (((1 - t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ) + (t : ℂ) * ((1 - t : ℝ) : ℂ)) • e +
        (((1 - t : ℝ) : ℂ) * (t : ℂ) + (t : ℂ) * (t : ℂ)) • p := by
          rw [he.eq, hp.eq, hep, hpe, add_smul, add_smul]; abel
    _ = ((1 - t : ℝ) : ℂ) • e + (t : ℂ) • p := by
          have hc1 : ((1 - t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ) + (t : ℂ) * ((1 - t : ℝ) : ℂ) =
              ((1 - t : ℝ) : ℂ) := by push_cast; ring
          have hc2 : ((1 - t : ℝ) : ℂ) * (t : ℂ) + (t : ℂ) * (t : ℂ) = (t : ℂ) := by
            push_cast; ring
          rw [hc1, hc2]

/-- Continuous affine path $t \mapsto (1 - t)e + t \omega(e)$ ($t \in [0, 1]$) in the space of
idempotents of $A$ joining $e$ to $\omega(e)$. -/
noncomputable def kaplanskyPath {e : A} (he : IsIdempotentElem e) :
    Path (⟨e, he⟩ : {f : A // IsIdempotentElem f})
      ⟨CStarAlgebra.kaplanskyOrthogonalize e,
        (CStarAlgebra.isStarProjection_kaplanskyOrthogonalize he).isIdempotentElem⟩ where
  toFun t := ⟨((1 - (t : ℝ) : ℝ) : ℂ) • e + ((t : ℝ) : ℂ) • CStarAlgebra.kaplanskyOrthogonalize e,
    he.affine_kaplanskyOrthogonalize (t : ℝ)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc1 : Continuous fun t : unitInterval ↦ ((1 - (t : ℝ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtypeVal)
    have hc2 : Continuous fun t : unitInterval ↦ ((t : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp continuous_subtypeVal
    exact (hc1.smul continuous_const).add (hc2.smul continuous_const)
  source' := by ext; simp
  target' := by ext; simp

/-- Evaluation formula for the underlying element of `IsIdempotentElem.kaplanskyPath` at
$t \in [0, 1]$. -/
@[simp, grind =]
lemma coe_kaplanskyPath_apply {e : A} (he : IsIdempotentElem e) (t : unitInterval) :
    ((he.kaplanskyPath t : {f : A // IsIdempotentElem f}) : A) =
      ((1 - (t : ℝ) : ℝ) : ℂ) • e + ((t : ℝ) : ℂ) • CStarAlgebra.kaplanskyOrthogonalize e := rfl
end KaplanskyPath
end IsIdempotentElem

/-! ### Concrete Non-Vacuity Witnesses on $M_2(\mathbb{C})$ -/

namespace CStarAlgebra

section Witnesses
open scoped ComplexOrder

/-- Concrete oblique idempotent in $M_2(\mathbb{C})$ with first row $(1, 1)$ and second row
$(0, 0)$. -/
def obliqueIdempotentFinTwo : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.twoByTwo 1 1 0 0

/-- Definitional unfolding of `CStarAlgebra.obliqueIdempotentFinTwo`. -/
lemma obliqueIdempotentFinTwo_def :
    obliqueIdempotentFinTwo = CStarMatrix.twoByTwo 1 1 0 0 := rfl

/-- Entrywise formula for `CStarAlgebra.obliqueIdempotentFinTwo`. -/
@[simp, grind =]
lemma obliqueIdempotentFinTwo_apply (i j : Fin 2) :
    obliqueIdempotentFinTwo i j = if i = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `obliqueIdempotentFinTwo` is an idempotent in $M_2(\mathbb{C})$ that is not a $*$-projection,
and its Kaplansky orthogonalization is a $*$-projection strictly distinct from it. -/
theorem isIdempotentElem_and_not_isStarProjection_obliqueIdempotentFinTwo :
    IsIdempotentElem obliqueIdempotentFinTwo ∧
      ¬ IsStarProjection obliqueIdempotentFinTwo ∧
      IsStarProjection (kaplanskyOrthogonalize obliqueIdempotentFinTwo) ∧
      kaplanskyOrthogonalize obliqueIdempotentFinTwo ≠ obliqueIdempotentFinTwo := by
  have hidem : IsIdempotentElem obliqueIdempotentFinTwo := by
    rw [IsIdempotentElem, obliqueIdempotentFinTwo_def]; simp
  have hnotproj : ¬ IsStarProjection obliqueIdempotentFinTwo := fun h ↦ by
    have hs := congr_fun (congr_fun h.isSelfAdjoint.star_eq 1) 0
    simp [obliqueIdempotentFinTwo_def] at hs
  have hproj : IsStarProjection (kaplanskyOrthogonalize obliqueIdempotentFinTwo) :=
    isStarProjection_kaplanskyOrthogonalize hidem
  exact ⟨hidem, hnotproj, hproj, fun heq ↦ hnotproj (heq ▸ hproj)⟩

/-- Coordinate rank-one $*$-projection in $M_2(\mathbb{C})$ onto the first basis vector. -/
def rankOneProjLeftFinTwo : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.twoByTwo 1 0 0 0

/-- Definitional unfolding of `CStarAlgebra.rankOneProjLeftFinTwo`. -/
lemma rankOneProjLeftFinTwo_def :
    rankOneProjLeftFinTwo = CStarMatrix.twoByTwo 1 0 0 0 := rfl

/-- Entrywise formula for `CStarAlgebra.rankOneProjLeftFinTwo`. -/
@[simp, grind =]
lemma rankOneProjLeftFinTwo_apply (i j : Fin 2) :
    rankOneProjLeftFinTwo i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Diagonal-averaging rank-one $*$-projection in $M_2(\mathbb{C})$ with all entries $1 / 2$. -/
noncomputable def rankOneProjAvgFinTwo : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.twoByTwo (1 / 2) (1 / 2) (1 / 2) (1 / 2)

/-- Definitional unfolding of `CStarAlgebra.rankOneProjAvgFinTwo`. -/
lemma rankOneProjAvgFinTwo_def :
    rankOneProjAvgFinTwo = CStarMatrix.twoByTwo (1 / 2) (1 / 2) (1 / 2) (1 / 2) := rfl

/-- Entrywise formula for `CStarAlgebra.rankOneProjAvgFinTwo`. -/
@[simp, grind =]
lemma rankOneProjAvgFinTwo_apply (i j : Fin 2) : rankOneProjAvgFinTwo i j = (1 / 2 : ℂ) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Concrete `[Nontrivial]` perturbation witness in $M_2(\mathbb{C})$: `rankOneProjLeftFinTwo` and
`rankOneProjAvgFinTwo` are distinct $*$-projections at norm distance $\frac{1}{\sqrt{2}} < 1$,
intertwined by `IsStarProjection.closeProjUnitary` inside `Subgroup.pathComponentOne`. -/
theorem closeProjUnitary_fin_two_witness :
    ∃ (hp : IsStarProjection rankOneProjLeftFinTwo)
      (hq : IsStarProjection rankOneProjAvgFinTwo)
      (hpq : ‖rankOneProjLeftFinTwo - rankOneProjAvgFinTwo‖ < 1),
      rankOneProjLeftFinTwo ≠ rankOneProjAvgFinTwo ∧
      (hp.closeProjUnitary hq hpq : CStarMatrix (Fin 2) (Fin 2) ℂ) * rankOneProjLeftFinTwo *
        star (hp.closeProjUnitary hq hpq : CStarMatrix (Fin 2) (Fin 2) ℂ) =
          rankOneProjAvgFinTwo ∧
      hp.closeProjUnitary hq hpq ∈
        Subgroup.pathComponentOne (unitary (CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
  have hp : IsStarProjection rankOneProjLeftFinTwo :=
    ⟨by rw [IsIdempotentElem, rankOneProjLeftFinTwo_def]; simp,
     by rw [IsSelfAdjoint, rankOneProjLeftFinTwo_def]; simp⟩
  have hq : IsStarProjection rankOneProjAvgFinTwo :=
    ⟨by rw [IsIdempotentElem, rankOneProjAvgFinTwo_def, CStarMatrix.twoByTwo_mul]; norm_num,
     by rw [IsSelfAdjoint, rankOneProjAvgFinTwo_def]; simp⟩
  have hpq : ‖rankOneProjLeftFinTwo - rankOneProjAvgFinTwo‖ < 1 := by
    have hsa : IsSelfAdjoint (rankOneProjLeftFinTwo - rankOneProjAvgFinTwo) :=
      hp.isSelfAdjoint.sub hq.isSelfAdjoint
    have hsq : (rankOneProjLeftFinTwo - rankOneProjAvgFinTwo) *
        (rankOneProjLeftFinTwo - rankOneProjAvgFinTwo) =
        (1 / 2 : ℂ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
      rw [rankOneProjLeftFinTwo_def, rankOneProjAvgFinTwo_def, CStarMatrix.twoByTwo_sub,
        CStarMatrix.twoByTwo_mul, ← CStarMatrix.twoByTwo_one, CStarMatrix.smul_twoByTwo]
      simp only [smul_eq_mul]
      norm_num
    have hnorm_sq : ‖rankOneProjLeftFinTwo - rankOneProjAvgFinTwo‖ ^ 2 = 1 / 2 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hsa.star_eq, hsq, norm_smul, norm_one]; norm_num
    nlinarith [norm_nonneg (rankOneProjLeftFinTwo - rankOneProjAvgFinTwo)]
  have hne : rankOneProjLeftFinTwo ≠ rankOneProjAvgFinTwo := fun heq ↦ by
    have h01 := congr_fun (congr_fun heq 0) 1; simp at h01
  exact ⟨hp, hq, hpq, hne, hp.closeProjUnitary_conj hq hpq,
    hp.closeProjUnitary_mem_pathComponent hq hpq⟩
end Witnesses
end CStarAlgebra
