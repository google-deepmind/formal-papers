module

public import PaperLib.Combinatorics.FiniteFieldIncidence.Basic
public import PaperLib.Combinatorics.PlanarDistance.Circle

import PaperLib.Combinatorics.Additive.FiniteFieldDistance.Basic
import PaperLib.Combinatorics.Additive.FiniteFieldDistance.SphereFourier
import PaperLib.Combinatorics.PlanarDistance.Fourier
import PaperLib.FieldTheory.Finite.QuadraticInvolution

/-!
# Planar Perpendicular Bisectors, Bisector Energy, and Non-Isotropic Isosceles Triples

This module develops the incidence and discrete Fourier geometry of perpendicular bisectors in the
affine plane `F × F` over fields of characteristic different from `2`, proves the weighted Vinh
point–line incidence inequality, establishes the Hanson–Lund–Roche-Newton planar bisector energy
bound, and deduces upper bounds for non-isotropic isosceles triples.

## Main declarations

- **Perpendicular bisectors, line multiplicities, and bisector energy**:
  - `PlanarDistance.perpendicularBisector`: the perpendicular bisector affine line of `a, b : F × F`
    in `FiniteFieldIncidence.AffineLine F`, with `perpendicularBisector_comm`, the division-free
    equality criterion `perpendicularBisector_eq_iff`, and the equidistance characterization
    `mem_perpendicularBisector_iff` (`(2 : F) ≠ 0`, `a ≠ b`).
  - `PlanarDistance.bisectorMult`, `PlanarDistance.bisectorEnergy`: multiplicity of an affine line
    as the perpendicular bisector of non-isotropic pairs in `E ×ˢ E` and the quadruple bisector
    energy, together with `bisectorMult_le_card`, `sum_bisectorMult_le_sq`, and
    `bisectorEnergy_eq_sum_bisectorMult_sq`.
- **Weighted Vinh point–line incidence bound**:
  - `PlanarDistance.abs_weightedPointLineIncidences_sub_le_vinh`,
    `PlanarDistance.weightedPointLineIncidences_le_vinh`: Cauchy–Schwarz discrepancy estimate for
    real-weighted point–line incidences over finite fields.
- **Hanson–Lund–Roche-Newton bisector energy bound**:
  - `PlanarDistance.bisectorEnergy_le`, `PlanarDistance.bisectorEnergy_le_four_ten`: over any finite
    field `F` with `ringChar F ≠ 2`, every finite point set `E : Finset (F × F)` satisfies
    `bisectorEnergy E ≤ |E| ^ 4 / |F| ^ 2 + 5 * |F| * |E| ^ 2`.
- **Non-isotropic isosceles triples and concrete finite-field witnesses**:
  - `PlanarDistance.isoscelesTriples`: count of ordered triples `(a, b₁, b₂) ∈ A × B × B` with
    `planarNormSq (a - b₁) = planarNormSq (a - b₂)` and `planarNormSq (b₁ - b₂) ≠ 0`, linked to
    bisector-weighted incidences via `isoscelesTriples_eq_weighted_bisector_incidences` and bounded
    in `isoscelesTriples_le_of_bisectorEnergy` and `isoscelesTriples_le_four_ten`.
  - Concrete evaluations and sharpness witnesses over `ZMod 2`, `ZMod 3`, and `ZMod 5`.

## References

* Thang Pham, Steven Senger, Dung The Tran, *The Erdos-Falconer distance problem in the tree
  setting*, arXiv:2203.10423 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PlanarDistance

/-! ### Algebraic helpers -/

section AlgebraicHelpers

private lemma ne_of_planarNormSq_sub_ne_zero {R : Type*} [CommRing R] {a b : R × R}
    (h : planarNormSq (a - b) ≠ 0) : a ≠ b := by
  intro hab
  rw [hab, sub_self, planarNormSq_zero] at h
  exact h rfl

private lemma planarNormSq_sub_eq_iff_linear {R : Type*} [CommRing R] (a b x : R × R) :
    planarNormSq (x - a) = planarNormSq (x - b) ↔
      2 * (b.1 - a.1) * x.1 + 2 * (b.2 - a.2) * x.2 = planarNormSq b - planarNormSq a := by
  simp only [planarNormSq_def, Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro h <;> linear_combination h

private lemma eq_of_smul_add_eq {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {u v : F × F} {t : F}
    (hu : planarNormSq u ≠ 0) (huv : planarNormSq v = planarNormSq u)
    (hne : v ≠ -u) (ht : t ≠ 0) :
    t = planarNormSq (t • (u + v)) / (2 * planarDot (t • (u + v)) u) ∧
      v = t⁻¹ • (t • (u + v)) - u := by
  set w : F × F := t • (u + v)
  have hsum_ne : u + v ≠ 0 := fun h0 ↦ hne (eq_neg_of_add_eq_zero_right h0)
  have hw_ne : w ≠ 0 := smul_ne_zero ht hsum_ne
  have hv_eq : v = t⁻¹ • w - u := by simp [w, inv_smul_smul₀ ht]
  have hnorm_rel : planarNormSq w = 2 * t * planarDot w u := by
    have hv_norm : planarNormSq (t⁻¹ • w - u) = planarNormSq u := by rw [← hv_eq, huv]
    rw [planarNormSq_sub, planarNormSq_smul, planarDot_smul_left] at hv_norm
    have hlin : (t⁻¹) ^ 2 * planarNormSq w = 2 * (t⁻¹ * planarDot w u) := by
      linear_combination hv_norm
    have hmul := congrArg (t ^ 2 * ·) hlin
    calc
      planarNormSq w = t ^ 2 * (t⁻¹) ^ 2 * planarNormSq w := by field_simp [ht]
      _ = t ^ 2 * ((t⁻¹) ^ 2 * planarNormSq w) := mul_assoc _ _ _
      _ = t ^ 2 * (2 * (t⁻¹ * planarDot w u)) := hmul
      _ = 2 * t * planarDot w u := by field_simp [ht]
  have hdot_ne : planarDot w u ≠ 0 := by
    intro hdot0
    have hw0 : planarNormSq w = 0 := by rw [hnorm_rel, hdot0, mul_zero]
    have hlag := planarDot_sq_add_cross_sq w u
    rw [hdot0, hw0] at hlag
    have hcross : w.2 * u.1 - w.1 * u.2 = 0 := sq_eq_zero_iff.mp (by linear_combination hlag)
    have hw1 : w.1 * planarNormSq u = 0 := by
      simp only [planarNormSq_def]; simp only [planarDot_def] at hdot0
      linear_combination u.1 * hdot0 - u.2 * hcross
    have hw2 : w.2 * planarNormSq u = 0 := by
      simp only [planarNormSq_def]; simp only [planarDot_def] at hdot0
      linear_combination u.2 * hdot0 + u.1 * hcross
    exact hw_ne (Prod.ext ((mul_eq_zero.mp hw1).resolve_right hu)
      ((mul_eq_zero.mp hw2).resolve_right hu))
  exact ⟨(eq_div_iff (mul_ne_zero h2 hdot_ne)).mpr (by linear_combination -hnorm_rel), hv_eq⟩

private lemma eq_of_midpoint_halfdiff_eq {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a₁ c₁ a₂ c₂ : F × F}
    (hu : (2 : F)⁻¹ • (c₁ - a₁) = (2 : F)⁻¹ • (c₂ - a₂))
    (hm : (2 : F)⁻¹ • (a₁ + c₁) = (2 : F)⁻¹ • (a₂ + c₂)) :
    a₁ = a₂ ∧ c₁ = c₂ := by
  have hsub : c₁ - a₁ = c₂ - a₂ := by
    simpa [smul_smul, mul_inv_cancel₀ h2] using congrArg ((2 : F) • ·) hu
  have hadd : a₁ + c₁ = a₂ + c₂ := by
    simpa [smul_smul, mul_inv_cancel₀ h2] using congrArg ((2 : F) • ·) hm
  have h2a : (2 : F) • a₁ = (2 : F) • a₂ := by
    calc
      (2 : F) • a₁ = (a₁ + c₁) - (c₁ - a₁) := by ext <;> simp <;> ring
      _ = (a₂ + c₂) - (c₂ - a₂) := congrArg₂ (· - ·) hadd hsub
      _ = (2 : F) • a₂ := by ext <;> simp <;> ring
  have ha : a₁ = a₂ := by
    simpa [smul_smul, inv_mul_cancel₀ h2] using congrArg ((2 : F)⁻¹ • ·) h2a
  have hc : c₁ = c₂ := by
    rw [ha] at hadd
    exact add_left_cancel hadd
  exact ⟨ha, hc⟩

private lemma ite_and_mul_boole (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] :
    (if P ∧ Q ∧ R then (1 : ℝ) else 0) =
      if P then (if Q then (1 : ℝ) else 0) * (if R then (1 : ℝ) else 0) else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]

private lemma sum_circle_erase_swap {α : Type*} [AddCommGroup α] [DecidableEq α] (C : Finset α)
    (k : α → α → ℝ) :
    ∑ u ∈ C, ∑ v ∈ C.erase (-u), k v (u + v) =
      ∑ u ∈ C, ∑ v ∈ C.erase (-u), k u (u + v) := by
  let P := (C ×ˢ C).filter fun p ↦ p.1 + p.2 ≠ 0
  have hconv : ∀ f : α → α → ℝ,
      ∑ u ∈ C, ∑ v ∈ C.erase (-u), f u v = ∑ p ∈ P, f p.1 p.2 := by
    intro f
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp only [Finset.mem_erase, Finset.mem_filter]
    exact ⟨fun ⟨hne, hv⟩ ↦ ⟨hv, fun h0 ↦ hne (eq_neg_of_add_eq_zero_right h0)⟩,
      fun ⟨hv, h0⟩ ↦ ⟨fun hne ↦ h0 (by simp [hne]), hv⟩⟩
  rw [hconv (fun u v ↦ k v (u + v)), hconv (fun u v ↦ k u (u + v))]
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hsum⟩
    rcases Finset.mem_product.mp hprod with ⟨hu, hv⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, by rwa [add_comm]⟩
  · intro p₁ _ p₂ _ heq
    injection heq with h1 h2
    exact Prod.ext h2 h1
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hsum⟩
    rcases Finset.mem_product.mp hprod with ⟨hu, hv⟩
    exact ⟨(p.2, p.1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hv, hu⟩, by rwa [add_comm]⟩, rfl⟩
  · intro p _
    dsimp only
    rw [add_comm]

end AlgebraicHelpers

/-! ### Perpendicular bisectors, line multiplicities, and bisector energy -/

section PerpendicularBisector

variable {F : Type*} [Field F] [DecidableEq F]

/-- The perpendicular bisector affine line of `a, b : F × F`, defined as the vertical line
`x = (a.1 + b.1) / 2` when `b.2 = a.2` and as the non-vertical line of slope
`-(b.1 - a.1) / (b.2 - a.2)` and intercept `(planarNormSq b - planarNormSq a) / (2 * (b.2 - a.2))`
otherwise. -/
def perpendicularBisector (a b : F × F) : FiniteFieldIncidence.AffineLine F :=
  if b.2 = a.2 then .vertical ((a.1 + b.1) / 2)
  else .nonVertical (-(b.1 - a.1) / (b.2 - a.2))
    ((planarNormSq b - planarNormSq a) / (2 * (b.2 - a.2)))

theorem perpendicularBisector_def (a b : F × F) :
    perpendicularBisector a b =
      if b.2 = a.2 then .vertical ((a.1 + b.1) / 2)
      else .nonVertical (-(b.1 - a.1) / (b.2 - a.2))
        ((planarNormSq b - planarNormSq a) / (2 * (b.2 - a.2))) := by
  rfl

/-- When `b.2 = a.2`, `perpendicularBisector a b` is the vertical line at `(a.1 + b.1) / 2`. -/
theorem perpendicularBisector_of_snd_eq {a b : F × F} (h : b.2 = a.2) :
    perpendicularBisector a b = .vertical ((a.1 + b.1) / 2) := by
  simp [perpendicularBisector_def, h]

/-- When `b.2 ≠ a.2`, `perpendicularBisector a b` is non-vertical with slope
`-(b.1 - a.1) / (b.2 - a.2)`. -/
theorem perpendicularBisector_of_snd_ne {a b : F × F} (h : b.2 ≠ a.2) :
    perpendicularBisector a b =
      .nonVertical (-(b.1 - a.1) / (b.2 - a.2))
        ((planarNormSq b - planarNormSq a) / (2 * (b.2 - a.2))) := by
  simp [perpendicularBisector_def, h]

/-- Symmetry of the perpendicular bisector in its two endpoints. -/
theorem perpendicularBisector_comm (a b : F × F) :
    perpendicularBisector a b = perpendicularBisector b a := by
  by_cases h : b.2 = a.2
  · rw [perpendicularBisector_of_snd_eq h, perpendicularBisector_of_snd_eq h.symm, add_comm]
  · rw [perpendicularBisector_of_snd_ne h, perpendicularBisector_of_snd_ne (Ne.symm h)]
    congr 1
    · rw [show -(a.1 - b.1) = -(-(b.1 - a.1)) by ring,
        show a.2 - b.2 = -(b.2 - a.2) by ring, neg_div_neg_eq]
    · rw [show planarNormSq a - planarNormSq b = -(planarNormSq b - planarNormSq a) by ring,
        show 2 * (a.2 - b.2) = -(2 * (b.2 - a.2)) by ring, neg_div_neg_eq]

/-- Division-free polynomial characterization of equality of perpendicular bisectors when
`(2 : F) ≠ 0`. -/
theorem perpendicularBisector_eq_iff (h2 : (2 : F) ≠ 0) (a b c d : F × F) :
    perpendicularBisector a b = perpendicularBisector c d ↔
      (b.2 = a.2 ∧ d.2 = c.2 ∧ a.1 + b.1 = c.1 + d.1) ∨
        (b.2 ≠ a.2 ∧ d.2 ≠ c.2 ∧
          (b.1 - a.1) * (d.2 - c.2) = (d.1 - c.1) * (b.2 - a.2) ∧
          (planarNormSq b - planarNormSq a) * (d.2 - c.2) =
            (planarNormSq d - planarNormSq c) * (b.2 - a.2)) := by
  by_cases hb : b.2 = a.2 <;> by_cases hd : d.2 = c.2
  · rw [perpendicularBisector_of_snd_eq hb, perpendicularBisector_of_snd_eq hd]
    simp [hb, hd, div_left_inj₀ h2]
  · rw [perpendicularBisector_of_snd_eq hb, perpendicularBisector_of_snd_ne hd]
    simp [hb, hd]
  · rw [perpendicularBisector_of_snd_ne hb, perpendicularBisector_of_snd_eq hd]
    simp [hb, hd]
  · rw [perpendicularBisector_of_snd_ne hb, perpendicularBisector_of_snd_ne hd]
    have hb2 : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hb
    have hd2 : d.2 - c.2 ≠ 0 := sub_ne_zero.mpr hd
    have h2b : 2 * (b.2 - a.2) ≠ 0 := mul_ne_zero h2 hb2
    have h2d : 2 * (d.2 - c.2) ≠ 0 := mul_ne_zero h2 hd2
    simp only [ne_eq, hb, hd, not_false_eq_true, false_and, false_or, true_and,
      FiniteFieldIncidence.AffineLine.nonVertical.injEq, div_eq_div_iff hb2 hd2,
      div_eq_div_iff h2b h2d]
    exact ⟨fun ⟨hs, hi⟩ ↦ ⟨by linear_combination -hs,
        mul_left_cancel₀ h2 (by linear_combination hi)⟩,
      fun ⟨hs, hi⟩ ↦ ⟨by linear_combination -hs, by linear_combination 2 * hi⟩⟩

/-- Over any field of characteristic not `2`, a point `x` lies on `perpendicularBisector a b`
(for `a ≠ b`) if and only if `x` has equal quadratic distance to `a` and `b`. -/
theorem mem_perpendicularBisector_iff (h2 : (2 : F) ≠ 0) {a b x : F × F} (hab : a ≠ b) :
    (perpendicularBisector a b).mem x ↔ planarNormSq (x - a) = planarNormSq (x - b) := by
  rw [planarNormSq_sub_eq_iff_linear]
  by_cases h : b.2 = a.2
  · rw [perpendicularBisector_of_snd_eq h, FiniteFieldIncidence.AffineLine.mem_vertical]
    have h1 : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr fun hfst ↦ hab (Prod.ext hfst.symm h.symm)
    have hrhs : planarNormSq b - planarNormSq a = (b.1 - a.1) * (a.1 + b.1) := by
      simp only [planarNormSq_def, h]; ring
    rw [h, sub_self, mul_zero, zero_mul, add_zero, hrhs]
    refine ⟨fun hx ↦ by rw [hx]; field_simp [h2], fun hx ↦ mul_left_cancel₀ (mul_ne_zero h2 h1) ?_⟩
    calc
      2 * (b.1 - a.1) * x.1 = (b.1 - a.1) * (a.1 + b.1) := hx
      _ = 2 * (b.1 - a.1) * ((a.1 + b.1) / 2) := by field_simp [h2]
  · rw [perpendicularBisector_of_snd_ne h, FiniteFieldIncidence.AffineLine.mem_nonVertical]
    have hsub : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr h
    refine ⟨fun hx ↦ by rw [hx]; field_simp [h2, hsub]; ring,
      fun hx ↦ mul_left_cancel₀ (mul_ne_zero h2 hsub) ?_⟩
    have hrhs :
        2 * (b.2 - a.2) * (-(b.1 - a.1) / (b.2 - a.2) * x.1 +
          (planarNormSq b - planarNormSq a) / (2 * (b.2 - a.2))) =
          -2 * (b.1 - a.1) * x.1 + (planarNormSq b - planarNormSq a) := by
      field_simp [h2, hsub]
    rw [hrhs]
    linear_combination hx

/-- Membership in `lineFinset (perpendicularBisector a b)` over a finite field of odd
characteristic characterizes equidistance from distinct endpoints `a` and `b`. -/
theorem mem_lineFinset_perpendicularBisector_iff [Fintype F] (h2 : (2 : F) ≠ 0) {a b x : F × F}
    (hab : a ≠ b) :
    x ∈ FiniteFieldIncidence.lineFinset (perpendicularBisector a b) ↔
      planarNormSq (x - a) = planarNormSq (x - b) := by
  rw [FiniteFieldIncidence.mem_lineFinset_iff, mem_perpendicularBisector_iff h2 hab]

private lemma right_eq_of_perpendicularBisector_eq (h2 : (2 : F) ≠ 0) {a b c d d' : F × F}
    (hab : planarNormSq (a - b) ≠ 0)
    (hcd : perpendicularBisector c d = perpendicularBisector a b)
    (hcd' : perpendicularBisector c d' = perpendicularBisector a b) :
    d = d' := by
  by_cases hb : b.2 = a.2
  · rw [perpendicularBisector_of_snd_eq hb] at hcd hcd'
    have hd2 : d.2 = c.2 := by
      by_contra hne; rw [perpendicularBisector_of_snd_ne hne] at hcd; nomatch hcd
    have hd'2 : d'.2 = c.2 := by
      by_contra hne; rw [perpendicularBisector_of_snd_ne hne] at hcd'; nomatch hcd'
    rw [perpendicularBisector_of_snd_eq hd2] at hcd
    rw [perpendicularBisector_of_snd_eq hd'2] at hcd'
    injection hcd with h1; injection hcd' with h1'
    exact Prod.ext (add_left_cancel ((div_left_inj₀ h2).mp (h1.trans h1'.symm)))
      (hd2.trans hd'2.symm)
  · rw [perpendicularBisector_of_snd_ne hb] at hcd hcd'
    set m : F := -(b.1 - a.1) / (b.2 - a.2)
    set k : F := (planarNormSq b - planarNormSq a) / (2 * (b.2 - a.2))
    have hsub_ab : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hb
    have hab1 : b.1 - a.1 = -m * (b.2 - a.2) := by simp only [m]; field_simp [hsub_ab]
    have hm_sq : m ^ 2 + 1 ≠ 0 := fun hm0 ↦ hab <| by
      have hnorm : planarNormSq (a - b) = (m ^ 2 + 1) * (b.2 - a.2) ^ 2 := by
        rw [planarNormSq_sub_comm, planarNormSq_def, Prod.fst_sub, Prod.snd_sub, hab1]; ring
      rw [hnorm, hm0, zero_mul]
    have aux : ∀ {p : F × F}, perpendicularBisector c p = .nonVertical m k →
        p.2 - c.2 = 2 * (k + m * c.1 - c.2) / (m ^ 2 + 1) ∧ p.1 = c.1 - m * (p.2 - c.2) := by
      intro p hp
      have hp2 : p.2 ≠ c.2 := fun heq ↦ by
        rw [perpendicularBisector_of_snd_eq heq] at hp; nomatch hp
      rw [perpendicularBisector_of_snd_ne hp2] at hp
      injection hp with hm_eq hk_eq
      have hpsub : p.2 - c.2 ≠ 0 := sub_ne_zero.mpr hp2
      have hp1 : p.1 = c.1 - m * (p.2 - c.2) := by
        have hmul := (div_eq_iff hpsub).mp hm_eq; linear_combination -hmul
      have hnorm_diff : planarNormSq p - planarNormSq c = 2 * k * (p.2 - c.2) := by
        have hmul := (div_eq_iff (mul_ne_zero h2 hpsub)).mp hk_eq; linear_combination hmul
      have hexp : planarNormSq p - planarNormSq c =
          (p.2 - c.2) * ((m ^ 2 + 1) * (p.2 - c.2) + 2 * (c.2 - m * c.1)) := by
        simp only [planarNormSq_def]; rw [hp1]; ring
      have hcancel : (m ^ 2 + 1) * (p.2 - c.2) + 2 * (c.2 - m * c.1) = 2 * k :=
        mul_left_cancel₀ hpsub (by linear_combination hexp.symm.trans hnorm_diff)
      exact ⟨(eq_div_iff hm_sq).mpr (by linear_combination hcancel), hp1⟩
    obtain ⟨hd2, hd1⟩ := aux hcd; obtain ⟨hd'2, hd'1⟩ := aux hcd'
    have h2_eq : d.2 = d'.2 := by linear_combination hd2.trans hd'2.symm
    exact Prod.ext (by rw [hd1, hd'1, h2_eq]) h2_eq

private lemma midpoint_mem_perpendicularBisector (h2 : (2 : F) ≠ 0) {a b : F × F} (hab : a ≠ b) :
    (perpendicularBisector a b).mem ((2 : F)⁻¹ • (a + b)) := by
  rw [mem_perpendicularBisector_iff h2 hab,
    show (2 : F)⁻¹ • (a + b) - a = (2 : F)⁻¹ • (b - a) by ext <;> simp <;> field_simp [h2] <;> ring,
    show (2 : F)⁻¹ • (a + b) - b = -((2 : F)⁻¹ • (b - a)) by
      ext <;> simp <;> field_simp [h2] <;> ring,
    planarNormSq_neg]

private lemma planarDot_sub_eq_zero_of_mem_perpendicularBisector (h2 : (2 : F) ≠ 0)
    {a b x y : F × F} (hab : a ≠ b)
    (hx : (perpendicularBisector a b).mem x) (hy : (perpendicularBisector a b).mem y) :
    planarDot (b - a) (y - x) = 0 := by
  rw [mem_perpendicularBisector_iff h2 hab, planarNormSq_sub_eq_iff_linear] at hx hy
  refine (mul_eq_zero.mp ?_).resolve_left h2
  simp only [planarDot_def, Prod.fst_sub, Prod.snd_sub]
  linear_combination hy - hx

private lemma bisector_quadruple_identities (h2 : (2 : F) ≠ 0) {a b c d : F × F}
    (hab : planarNormSq (a - b) ≠ 0) (hcd : planarNormSq (c - d) ≠ 0)
    (hB : perpendicularBisector a b = perpendicularBisector c d) :
    planarNormSq (c - a) = planarNormSq (d - b) ∧
      planarDot ((2 : F)⁻¹ • (b + d) - (2 : F)⁻¹ • (a + c))
        ((2 : F)⁻¹ • (c - a) + (2 : F)⁻¹ • (d - b)) = 0 := by
  have hab_ne := ne_of_planarNormSq_sub_ne_zero hab
  have hcd_ne := ne_of_planarNormSq_sub_ne_zero hcd
  let p₁ : F × F := (2 : F)⁻¹ • (a + b)
  let p₂ : F × F := (2 : F)⁻¹ • (c + d)
  have hp₁_ab := midpoint_mem_perpendicularBisector h2 hab_ne
  have hp₂_cd := midpoint_mem_perpendicularBisector h2 hcd_ne
  have horth₁ := planarDot_sub_eq_zero_of_mem_perpendicularBisector h2 hab_ne hp₁_ab (hB ▸ hp₂_cd)
  have horth₂ := planarDot_sub_eq_zero_of_mem_perpendicularBisector h2 hcd_ne
    (hB.symm ▸ hp₁_ab) hp₂_cd
  let u : F × F := (2 : F)⁻¹ • (c - a)
  let v : F × F := (2 : F)⁻¹ • (d - b)
  have huv_sum : u + v = p₂ - p₁ := by ext <;> simp [u, v, p₁, p₂] <;> ring
  have horth_mid : planarDot ((2 : F)⁻¹ • (b + d) - (2 : F)⁻¹ • (a + c)) (u + v) = 0 := by
    rw [show (2 : F)⁻¹ • (b + d) - (2 : F)⁻¹ • (a + c) = (2 : F)⁻¹ • ((b - a) + (d - c)) by
        ext <;> simp <;> ring,
      huv_sum, planarDot_smul_left, planarDot_add_left, horth₁, horth₂, add_zero, mul_zero]
  have hnorm_uv : planarNormSq u = planarNormSq v := by
    have hdot : planarDot (v - u) (u + v) = 0 := by
      rw [show v - u = (2 : F)⁻¹ • ((d - c) - (b - a)) by ext <;> simp [u, v] <;> ring,
        huv_sum, planarDot_smul_left, planarDot_sub_left, horth₂, horth₁, sub_zero, mul_zero]
    have hexp : planarNormSq v - planarNormSq u = planarDot (v - u) (u + v) := by
      simp only [planarNormSq_def, planarDot_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
        Prod.snd_add]; ring
    exact (sub_eq_zero.mp (hexp.trans hdot)).symm
  refine ⟨?_, horth_mid⟩
  calc
    planarNormSq (c - a) = planarNormSq ((2 : F) • u) :=
      congrArg planarNormSq (by ext <;> simp [u] <;> field_simp [h2])
    _ = (2 : F) ^ 2 * planarNormSq u := planarNormSq_smul 2 u
    _ = (2 : F) ^ 2 * planarNormSq v := by rw [hnorm_uv]
    _ = planarNormSq ((2 : F) • v) := (planarNormSq_smul 2 v).symm
    _ = planarNormSq (d - b) :=
      congrArg planarNormSq (by ext <;> simp [v] <;> field_simp [h2])

private lemma exists_smul_sub_of_perpendicularBisector_eq {a b c d : F × F} (hab : a ≠ b)
    (hB : perpendicularBisector a b = perpendicularBisector c d) :
    ∃ t : F, d - c = t • (b - a) := by
  by_cases hb : b.2 = a.2
  · rw [perpendicularBisector_of_snd_eq hb] at hB
    have hd : d.2 = c.2 := by
      by_contra hne; rw [perpendicularBisector_of_snd_ne hne] at hB; nomatch hB
    have hb1 : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr fun h1 ↦ hab (Prod.ext h1.symm hb.symm)
    refine ⟨(d.1 - c.1) / (b.1 - a.1), ?_⟩
    ext; · simp [div_mul_cancel₀ _ hb1]
    · simp [hb, hd]
  · rw [perpendicularBisector_of_snd_ne hb] at hB
    have hd : d.2 ≠ c.2 := fun heq ↦ by rw [perpendicularBisector_of_snd_eq heq] at hB; nomatch hB
    rw [perpendicularBisector_of_snd_ne hd] at hB
    injection hB with hm _
    have hb2 : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hb
    have hcross := (div_eq_div_iff hb2 (sub_ne_zero.mpr hd)).mp hm
    refine ⟨(d.2 - c.2) / (b.2 - a.2), ?_⟩
    ext
    · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      refine mul_right_cancel₀ hb2 ?_
      calc
        (d.1 - c.1) * (b.2 - a.2) = (d.2 - c.2) * (b.1 - a.1) := by linear_combination hcross
        _ = (d.2 - c.2) / (b.2 - a.2) * (b.2 - a.2) * (b.1 - a.1) := by
            rw [div_mul_cancel₀ _ hb2]
        _ = (d.2 - c.2) / (b.2 - a.2) * (b.1 - a.1) * (b.2 - a.2) := by ring
    · simp [div_mul_cancel₀ _ hb2]

private lemma mem_lineThrough_of_add_smul_sub (a b : F × F) (t : F) :
    (FiniteFieldIncidence.lineThrough a b).mem (a + t • (b - a)) := by
  rw [FiniteFieldIncidence.lineThrough_def]
  by_cases h1 : b.1 = a.1
  · simp [h1]
  · simp only [h1, ↓reduceIte, FiniteFieldIncidence.AffineLine.mem_nonVertical,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul]
    field_simp [sub_ne_zero.mpr h1]; ring

private def midpointIndicatorR (E : Finset (F × F)) (m u : F × F) : ℝ :=
  if m - u ∈ E ∧ m + u ∈ E then 1 else 0

private def midpointIndicatorC (E : Finset (F × F)) (m u : F × F) : ℂ :=
  if m - u ∈ E ∧ m + u ∈ E then 1 else 0

private lemma midpointIndicatorR_nonneg (E : Finset (F × F)) (m u : F × F) :
    0 ≤ midpointIndicatorR E m u := by
  by_cases h : m - u ∈ E ∧ m + u ∈ E <;> simp [midpointIndicatorR, h]

private lemma midpointIndicatorC_eq_ofReal (E : Finset (F × F)) (m u : F × F) :
    midpointIndicatorC E m u = (midpointIndicatorR E m u : ℂ) := by
  by_cases h : m - u ∈ E ∧ m + u ∈ E <;> simp [midpointIndicatorC, midpointIndicatorR, h]

private lemma star_midpointIndicatorC (E : Finset (F × F)) (m u : F × F) :
    star (midpointIndicatorC E m u) = midpointIndicatorC E m u := by
  by_cases h : m - u ∈ E ∧ m + u ∈ E <;> simp [midpointIndicatorC, h]

private lemma norm_midpointIndicatorC_sq (E : Finset (F × F)) (m u : F × F) :
    ‖midpointIndicatorC E m u‖ ^ 2 = midpointIndicatorR E m u := by
  by_cases h : m - u ∈ E ∧ m + u ∈ E <;> simp [midpointIndicatorC, midpointIndicatorR, h]

/-- Multiplicity of an affine line `ℓ` as the perpendicular bisector of ordered pairs in `E ×ˢ E`
at nonzero quadratic distance. -/
def bisectorMult (E : Finset (F × F)) (ℓ : FiniteFieldIncidence.AffineLine F) : ℕ :=
  ((E ×ˢ E).filter fun p ↦ planarNormSq (p.1 - p.2) ≠ 0 ∧ perpendicularBisector p.1 p.2 = ℓ).card

theorem bisectorMult_def (E : Finset (F × F)) (ℓ : FiniteFieldIncidence.AffineLine F) :
    bisectorMult E ℓ =
      ((E ×ˢ E).filter fun p ↦
        planarNormSq (p.1 - p.2) ≠ 0 ∧ perpendicularBisector p.1 p.2 = ℓ).card := by
  rfl

@[simp, grind =]
theorem bisectorMult_empty (ℓ : FiniteFieldIncidence.AffineLine F) :
    bisectorMult (∅ : Finset (F × F)) ℓ = 0 := by
  simp [bisectorMult_def]

/-- Monotonicity of `bisectorMult` under point-set inclusion. -/
theorem bisectorMult_mono {E₁ E₂ : Finset (F × F)} (h : E₁ ⊆ E₂)
    (ℓ : FiniteFieldIncidence.AffineLine F) :
    bisectorMult E₁ ℓ ≤ bisectorMult E₂ ℓ := by
  rw [bisectorMult_def, bisectorMult_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product h h))

/-- Trivial `|E| ^ 2` upper bound on `bisectorMult E ℓ`. -/
theorem bisectorMult_le_sq (E : Finset (F × F)) (ℓ : FiniteFieldIncidence.AffineLine F) :
    bisectorMult E ℓ ≤ E.card ^ 2 := by
  calc
    bisectorMult E ℓ ≤ (E ×ˢ E).card := Finset.card_filter_le _ _
    _ = E.card ^ 2 := by rw [Finset.card_product, sq]

/-- Over a field of characteristic not `2`, each point `a ∈ E` determines at most one `b ∈ E`
with `planarNormSq (a - b) ≠ 0` and `perpendicularBisector a b = ℓ`, so `bisectorMult E ℓ ≤ |E|`. -/
theorem bisectorMult_le_card (h2 : (2 : F) ≠ 0) (E : Finset (F × F))
    (ℓ : FiniteFieldIncidence.AffineLine F) :
    bisectorMult E ℓ ≤ E.card := by
  rw [bisectorMult_def]
  refine Finset.card_le_card_of_injOn Prod.fst
    (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) ?_
  intro p hp q hq hf
  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
  have hqp1 : perpendicularBisector p.1 q.2 = perpendicularBisector p.1 p.2 :=
    (congrArg (perpendicularBisector · q.2) hf).trans (hq.2.2.trans hp.2.2.symm)
  exact Prod.ext hf (right_eq_of_perpendicularBisector_eq h2 hp.2.1 rfl hqp1)

/-- Summing `bisectorMult E ℓ` over all affine lines `ℓ` counts all ordered pairs in `E ×ˢ E` at
nonzero quadratic distance. -/
theorem sum_bisectorMult_eq [Fintype F] (E : Finset (F × F)) :
    ∑ ℓ : FiniteFieldIncidence.AffineLine F, bisectorMult E ℓ =
      ((E ×ˢ E).filter fun p ↦ planarNormSq (p.1 - p.2) ≠ 0).card := by
  simp only [bisectorMult_def]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := (E ×ˢ E).filter fun p ↦ planarNormSq (p.1 - p.2) ≠ 0)
    (t := Finset.univ) (f := fun p ↦ perpendicularBisector p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ congrArg Finset.card ?_
  ext p; simp [and_assoc]

/-- The sum of bisector multiplicities over all affine lines is at most `|E| ^ 2`. -/
theorem sum_bisectorMult_le_sq [Fintype F] (E : Finset (F × F)) :
    ∑ ℓ : FiniteFieldIncidence.AffineLine F, bisectorMult E ℓ ≤ E.card ^ 2 := by
  rw [sum_bisectorMult_eq]
  exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_product, sq])

/-- The perpendicular bisector energy of a finite planar point set `E`, counting ordered
quadruples `((a, b), (c, d)) ∈ (E ×ˢ E) ×ˢ (E ×ˢ E)` of non-isotropic pairs sharing the same
perpendicular bisector. -/
def bisectorEnergy (E : Finset (F × F)) : ℕ :=
  (((E ×ˢ E) ×ˢ (E ×ˢ E)).filter fun q ↦
    planarNormSq (q.1.1 - q.1.2) ≠ 0 ∧
      planarNormSq (q.2.1 - q.2.2) ≠ 0 ∧
      perpendicularBisector q.1.1 q.1.2 = perpendicularBisector q.2.1 q.2.2).card

theorem bisectorEnergy_def (E : Finset (F × F)) :
    bisectorEnergy E =
      (((E ×ˢ E) ×ˢ (E ×ˢ E)).filter fun q ↦
        planarNormSq (q.1.1 - q.1.2) ≠ 0 ∧
          planarNormSq (q.2.1 - q.2.2) ≠ 0 ∧
          perpendicularBisector q.1.1 q.1.2 = perpendicularBisector q.2.1 q.2.2).card := by
  rfl

@[simp, grind =]
theorem bisectorEnergy_empty : bisectorEnergy (∅ : Finset (F × F)) = 0 := by
  simp [bisectorEnergy_def]

/-- Monotonicity of `bisectorEnergy` under point-set inclusion. -/
theorem bisectorEnergy_mono {E₁ E₂ : Finset (F × F)} (h : E₁ ⊆ E₂) :
    bisectorEnergy E₁ ≤ bisectorEnergy E₂ := by
  rw [bisectorEnergy_def, bisectorEnergy_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.product_subset_product (Finset.product_subset_product h h)
      (Finset.product_subset_product h h)))

/-- Second-moment identity expressing `bisectorEnergy E` as the sum of squared line multiplicities
`∑ ℓ, bisectorMult E ℓ ^ 2`. -/
theorem bisectorEnergy_eq_sum_bisectorMult_sq [Fintype F] (E : Finset (F × F)) :
    bisectorEnergy E = ∑ ℓ : FiniteFieldIncidence.AffineLine F, bisectorMult E ℓ ^ 2 := by
  let S := (E ×ˢ E).filter fun p ↦ planarNormSq (p.1 - p.2) ≠ 0
  have heq :
      (((E ×ˢ E) ×ˢ (E ×ˢ E)).filter fun q ↦
          planarNormSq (q.1.1 - q.1.2) ≠ 0 ∧
            planarNormSq (q.2.1 - q.2.2) ≠ 0 ∧
            perpendicularBisector q.1.1 q.1.2 = perpendicularBisector q.2.1 q.2.2) =
        (S ×ˢ S).filter fun q ↦
          perpendicularBisector q.1.1 q.1.2 = perpendicularBisector q.2.1 q.2.2 := by
    ext ⟨p₁, p₂⟩; simp [S, and_assoc, and_left_comm]
  rw [bisectorEnergy_def, heq, Finset.card_eq_sum_card_fiberwise
    (s := (S ×ˢ S).filter fun q ↦
      perpendicularBisector q.1.1 q.1.2 = perpendicularBisector q.2.1 q.2.2)
    (t := Finset.univ) (f := fun q ↦ perpendicularBisector q.1.1 q.1.2)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  let Sℓ := S.filter fun p ↦ perpendicularBisector p.1 p.2 = ℓ
  have hfib :
      ((S ×ˢ S).filter fun q ↦
          perpendicularBisector q.1.1 q.1.2 = perpendicularBisector q.2.1 q.2.2).filter
          (fun q ↦ perpendicularBisector q.1.1 q.1.2 = ℓ) =
        Sℓ ×ˢ Sℓ := by
    ext ⟨p₁, p₂⟩
    simp only [Sℓ, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨⟨hp₁, hp₂⟩, heqB⟩, hℓ⟩ ↦ ⟨⟨hp₁, hℓ⟩, ⟨hp₂, heqB.symm.trans hℓ⟩⟩,
      fun ⟨⟨hp₁, hℓ₁⟩, ⟨hp₂, hℓ₂⟩⟩ ↦ ⟨⟨⟨hp₁, hp₂⟩, hℓ₁.trans hℓ₂.symm⟩, hℓ₁⟩⟩
  have hcard : Sℓ.card = bisectorMult E ℓ := by
    rw [bisectorMult_def]; congr 1; ext p; simp [Sℓ, S, and_assoc]
  rw [hfib, Finset.card_product, hcard, sq]

end PerpendicularBisector

/-! ### Weighted Vinh point–line incidence bound -/

section WeightedVinh

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Weighted Vinh point–line discrepancy bound**: for every finite point set `P ⊆ F × F` and
arbitrary real line weights `w : AffineLine F → ℝ`, the weighted incidence discrepancy from
`|P| * (∑ ℓ, w ℓ) / |F|` is bounded by `√|F| * √|P| * √(∑ ℓ, w ℓ ^ 2)`. -/
theorem abs_weightedPointLineIncidences_sub_le_vinh (P : Finset (F × F))
    (w : FiniteFieldIncidence.AffineLine F → ℝ) :
    |(∑ ℓ : FiniteFieldIncidence.AffineLine F,
          w ℓ * ((P ∩ FiniteFieldIncidence.lineFinset ℓ).card : ℝ)) -
        (P.card : ℝ) * (∑ ℓ, w ℓ) / (Fintype.card F : ℝ)| ≤
      Real.sqrt (Fintype.card F : ℝ) * Real.sqrt (P.card : ℝ) *
        Real.sqrt (∑ ℓ, w ℓ ^ 2) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let d : FiniteFieldIncidence.AffineLine F → ℝ := fun ℓ ↦
    ((P ∩ FiniteFieldIncidence.lineFinset ℓ).card : ℝ) - (P.card : ℝ) / q
  have hdiff :
      (∑ ℓ, w ℓ * ((P ∩ FiniteFieldIncidence.lineFinset ℓ).card : ℝ)) -
          (P.card : ℝ) * (∑ ℓ, w ℓ) / q =
        ∑ ℓ, w ℓ * d ℓ := by
    have hmul : (P.card : ℝ) * (∑ ℓ, w ℓ) / q = ∑ ℓ, w ℓ * ((P.card : ℝ) / q) := by
      rw [mul_div_right_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ mul_comm _ _
    rw [hmul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by simp only [d, mul_sub]
  rw [hdiff]
  have hw_nonneg : 0 ≤ ∑ ℓ, w ℓ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq :
      (∑ ℓ, w ℓ * d ℓ) ^ 2 ≤
        (Real.sqrt q * Real.sqrt (P.card : ℝ) * Real.sqrt (∑ ℓ, w ℓ ^ 2)) ^ 2 := by
    calc
      (∑ ℓ, w ℓ * d ℓ) ^ 2 ≤ (∑ ℓ, w ℓ ^ 2) * ∑ ℓ, d ℓ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w d
      _ ≤ (∑ ℓ, w ℓ ^ 2) * (q * (P.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (FiniteFieldIncidence.sum_lineDiscrepancy_sq_le P) hw_nonneg
      _ = q * (P.card : ℝ) * ∑ ℓ, w ℓ ^ 2 := by ring
      _ = (Real.sqrt q * Real.sqrt (P.card : ℝ) * Real.sqrt (∑ ℓ, w ℓ ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt hw_nonneg]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

/-- **Weighted Vinh point–line incidence bound**: for every finite point set `P ⊆ F × F` and real
line weights `w : AffineLine F → ℝ`,
`∑ ℓ, w ℓ * |P ∩ ℓ| ≤ |P| * (∑ ℓ, w ℓ) / |F| + √|F| * √|P| * √(∑ ℓ, w ℓ ^ 2)`. -/
theorem weightedPointLineIncidences_le_vinh (P : Finset (F × F))
    (w : FiniteFieldIncidence.AffineLine F → ℝ) :
    ∑ ℓ : FiniteFieldIncidence.AffineLine F,
        w ℓ * ((P ∩ FiniteFieldIncidence.lineFinset ℓ).card : ℝ) ≤
      (P.card : ℝ) * (∑ ℓ, w ℓ) / (Fintype.card F : ℝ) +
        Real.sqrt (Fintype.card F : ℝ) * Real.sqrt (P.card : ℝ) *
          Real.sqrt (∑ ℓ, w ℓ ^ 2) := by
  have habs := abs_weightedPointLineIncidences_sub_le_vinh P w
  linarith [le_abs_self ((∑ ℓ, w ℓ * ((P ∩ FiniteFieldIncidence.lineFinset ℓ).card : ℝ)) -
    (P.card : ℝ) * (∑ ℓ, w ℓ) / (Fintype.card F : ℝ))]

end WeightedVinh

/-! ### Hanson–Lund–Roche-Newton planar bisector energy bound -/

section BisectorEnergyBound

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private def bisectorQuadruples (E : Finset (F × F)) :
    Finset (((F × F) × (F × F)) × ((F × F) × (F × F))) :=
  ((E ×ˢ E) ×ˢ (E ×ˢ E)).filter fun q ↦
    planarNormSq (q.1.1 - q.1.2) ≠ 0 ∧
      planarNormSq (q.2.1 - q.2.2) ≠ 0 ∧
      perpendicularBisector q.1.1 q.1.2 = perpendicularBisector q.2.1 q.2.2

private lemma card_planarCircle_zero_le_two_mul_card (hF : ringChar F ≠ 2) :
    (planarCircle (0 : F)).card ≤ 2 * Fintype.card F := by
  by_cases hsq : IsSquare (-1 : F)
  · rw [card_planarCircle_zero_of_isSquare_neg_one hF hsq]; omega
  · rw [card_planarCircle_zero_of_not_isSquare_neg_one hsq]
    have := Fintype.card_pos (α := F); omega

private lemma bisector_case_zero_radius_le (hF : ringChar F ≠ 2) (E : Finset (F × F)) :
    ((bisectorQuadruples E).filter fun q ↦ planarNormSq (q.2.1 - q.1.1) = 0).card ≤
      2 * Fintype.card F * E.card ^ 2 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  let S₃ := (bisectorQuadruples E).filter fun q ↦ planarNormSq (q.2.1 - q.1.1) = 0
  let T := (E ×ˢ E).sigma fun p ↦ planarCircleAt p.1 0
  have hcard_le : S₃.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun q ↦ ⟨q.1, q.2.1⟩) ?_ ?_
    · intro q hq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hq) with ⟨hq0, hqr⟩
      exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hq0).1).1,
          mem_planarCircleAt_iff.mpr hqr⟩)
    · intro q₁ hq₁ q₂ hq₂ heq
      have hq₁' := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).1
      have hq₂' := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).1
      injection heq with hp1 hc
      refine Prod.ext hp1 (Prod.ext hc ?_)
      apply right_eq_of_perpendicularBisector_eq h2 hq₁'.2.1 hq₁'.2.2.2.symm
      rw [hc, hp1]; exact hq₂'.2.2.2.symm
  calc
    S₃.card ≤ T.card := hcard_le
    _ = ∑ p ∈ E ×ˢ E, (planarCircleAt p.1 0).card := Finset.card_sigma _ _
    _ ≤ ∑ _p ∈ E ×ˢ E, 2 * Fintype.card F := Finset.sum_le_sum fun p _ ↦ by
        rw [card_planarCircleAt_eq_card_planarCircle]
        exact card_planarCircle_zero_le_two_mul_card hF
    _ = 2 * Fintype.card F * E.card ^ 2 := by
        rw [Finset.sum_const_nat fun _ _ ↦ rfl, Finset.card_product, sq]; ring

private lemma bisector_case_antiparallel_le (hF : ringChar F ≠ 2) (E : Finset (F × F)) :
    ((bisectorQuadruples E).filter fun q ↦
      planarNormSq (q.2.1 - q.1.1) ≠ 0 ∧ (q.2.1 - q.1.1) + (q.2.2 - q.1.2) = 0).card ≤
      Fintype.card F * E.card ^ 2 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  let S₂ := (bisectorQuadruples E).filter fun q ↦
    planarNormSq (q.2.1 - q.1.1) ≠ 0 ∧ (q.2.1 - q.1.1) + (q.2.2 - q.1.2) = 0
  let T := (E ×ˢ E).sigma fun p ↦
    FiniteFieldIncidence.lineFinset (FiniteFieldIncidence.lineThrough p.1 p.2)
  have hd_eq : ∀ {a b c d : F × F}, (c - a) + (d - b) = 0 → d = a + b - c := by
    intro a b c d h
    have h' : d - b = -(c - a) := eq_neg_of_add_eq_zero_right h
    ext <;>
      · have hx := congrArg Prod.fst h'; have hy := congrArg Prod.snd h'
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Prod.fst_add,
          Prod.snd_add] at hx hy ⊢
        first | linear_combination hx | linear_combination hy
  have hcard_le : S₂.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun q ↦ ⟨q.1, q.2.1⟩) ?_ ?_
    · intro q hq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hq) with ⟨hq0, _, hanti⟩
      rcases Finset.mem_filter.mp hq0 with ⟨hq_prod, hab_nz, _, hB⟩
      obtain ⟨t, ht⟩ := exists_smul_sub_of_perpendicularBisector_eq
        (ne_of_planarNormSq_sub_ne_zero hab_nz) hB
      have h2ca : (2 : F) • (q.2.1 - q.1.1) = (1 - t) • (q.1.2 - q.1.1) := by
        rw [hd_eq hanti] at ht
        ext <;>
          · have hx := congrArg Prod.fst ht; have hy := congrArg Prod.snd ht
            simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
              Prod.smul_snd, smul_eq_mul] at hx hy ⊢
            first | linear_combination -hx | linear_combination -hy
      have hc_eq : q.2.1 = q.1.1 + ((2 : F)⁻¹ * (1 - t)) • (q.1.2 - q.1.1) := by
        have hsmul := congrArg ((2 : F)⁻¹ • ·) h2ca
        rw [smul_smul, inv_mul_cancel₀ h2, one_smul, smul_smul] at hsmul
        rw [sub_eq_iff_eq_add.mp hsmul, add_comm]
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨(Finset.mem_product.mp hq_prod).1, FiniteFieldIncidence.mem_lineFinset_iff.mpr ?_⟩)
      dsimp only; rw [hc_eq]
      exact mem_lineThrough_of_add_smul_sub q.1.1 q.1.2 _
    · intro q₁ hq₁ q₂ hq₂ heq
      have hq₁' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).2.2
      have hq₂' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).2.2
      injection heq with hp1 hc
      refine Prod.ext hp1 (Prod.ext hc ?_)
      rw [hd_eq hq₁', hd_eq hq₂', hp1, hc]
  calc
    S₂.card ≤ T.card := hcard_le
    _ = ∑ p ∈ E ×ˢ E,
        (FiniteFieldIncidence.lineFinset (FiniteFieldIncidence.lineThrough p.1 p.2)).card :=
      Finset.card_sigma _ _
    _ = ∑ _p ∈ E ×ˢ E, Fintype.card F :=
      Finset.sum_congr rfl fun _ _ ↦ FiniteFieldIncidence.card_lineFinset _
    _ = Fintype.card F * E.card ^ 2 := by
      rw [Finset.sum_const_nat fun _ _ ↦ rfl, Finset.card_product, sq]; ring

private lemma sum_midpointIndicatorR_eq_planarDistCount (h2 : (2 : F) ≠ 0) (E : Finset (F × F))
    (r : F) :
    ∑ u ∈ planarCircle (r / 4), ∑ m : F × F, midpointIndicatorR E m u =
      (planarDistCount r E E : ℝ) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  rw [← Finset.sum_product']
  simp only [midpointIndicatorR, Finset.sum_boole]
  norm_cast
  rw [planarDistCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.2 - p.1, p.2 + p.1)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hm1, hm2⟩
    have hu : planarNormSq p.1 = r / 4 := mem_planarCircle_iff.mp (Finset.mem_product.mp hprod).1
    refine mem_planarDistPairs_iff.mpr ⟨hm1, hm2, ?_⟩
    rw [show (p.2 - p.1) - (p.2 + p.1) = -((2 : F) • p.1) by ext <;> simp <;> ring,
      planarNormSq_neg, planarNormSq_smul, hu]
    field_simp [h4]; ring
  · intro p₁ _ p₂ _ heq
    injection heq with hsub hadd
    have h2m : (2 : F) • p₁.2 = (2 : F) • p₂.2 := by
      calc
        (2 : F) • p₁.2 = (p₁.2 - p₁.1) + (p₁.2 + p₁.1) := by ext <;> simp <;> ring
        _ = (p₂.2 - p₂.1) + (p₂.2 + p₂.1) := congrArg₂ (· + ·) hsub hadd
        _ = (2 : F) • p₂.2 := by ext <;> simp <;> ring
    have hm : p₁.2 = p₂.2 := by
      simpa [smul_smul, inv_mul_cancel₀ h2] using congrArg ((2 : F)⁻¹ • ·) h2m
    exact Prod.ext (add_left_cancel (hm ▸ hadd)) hm
  · intro ac hac
    rcases mem_planarDistPairs_iff.mp hac with ⟨ha, hc, hdist⟩
    let u : F × F := (2 : F)⁻¹ • (ac.2 - ac.1)
    let m : F × F := (2 : F)⁻¹ • (ac.1 + ac.2)
    have hu_mem : u ∈ planarCircle (r / 4) := by
      rw [mem_planarCircle_iff]
      simp only [u, planarNormSq_smul]
      rw [planarNormSq_sub_comm ac.2 ac.1, hdist]; field_simp [h2, h4]; ring
    have hmu1 : m - u = ac.1 := by ext <;> simp [m, u] <;> field_simp [h2] <;> ring
    have hmu2 : m + u = ac.2 := by ext <;> simp [m, u] <;> field_simp [h2] <;> ring
    exact ⟨(u, m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_mem, Finset.mem_univ _⟩,
      hmu1.symm ▸ hmu2.symm ▸ ⟨ha, hc⟩⟩, Prod.ext hmu1 hmu2⟩

private lemma smul_add_injOn (h2 : (2 : F) ≠ 0) {r : F} (hr : r ≠ 0) {u : F × F}
    (hu : u ∈ planarCircle (r / 4)) :
    Set.InjOn (fun p : (F × F) × F ↦ p.2 • (u + p.1))
      (((planarCircle (r / 4)).erase (-u) ×ˢ Finset.univ.erase (0 : F) :
        Finset ((F × F) × F)) : Set ((F × F) × F)) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hu_norm : planarNormSq u = r / 4 := mem_planarCircle_iff.mp hu
  have hu_ne : planarNormSq u ≠ 0 := hu_norm ▸ div_ne_zero hr h4
  intro p₁ hp₁ p₂ hp₂ heq
  rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨hv₁, ht₁⟩
  rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨hv₂, ht₂⟩
  rcases Finset.mem_erase.mp hv₁ with ⟨hv₁_ne, hv₁_mem⟩
  rcases Finset.mem_erase.mp hv₂ with ⟨hv₂_ne, hv₂_mem⟩
  have h1 := eq_of_smul_add_eq h2 hu_ne ((mem_planarCircle_iff.mp hv₁_mem).trans hu_norm.symm)
    hv₁_ne (Finset.mem_erase.mp ht₁).1
  have h2' := eq_of_smul_add_eq h2 hu_ne ((mem_planarCircle_iff.mp hv₂_mem).trans hu_norm.symm)
    hv₂_ne (Finset.mem_erase.mp ht₂).1
  dsimp only at heq
  have ht_eq : p₁.2 = p₂.2 := by rw [h1.1, h2'.1, heq]
  exact Prod.ext (by rw [h1.2, h2'.2, heq, ht_eq]) ht_eq

private lemma slice_fourier_bound (hF : ringChar F ≠ 2) (E : Finset (F × F)) {r : F}
    (hr : r ≠ 0) :
    let C := planarCircle (r / 4)
    ∑ u ∈ C, ∑ v ∈ C.erase (-u), ∑ m₁ : F × F, ∑ m₂ : F × F,
        (if planarDot (m₂ - m₁) (u + v) = 0 then
          midpointIndicatorR E m₁ u * midpointIndicatorR E m₂ v
        else 0) ≤
      (Fintype.card F : ℝ)⁻¹ * (planarDistCount r E E : ℝ) ^ 2 +
        (Fintype.card F : ℝ) * (planarDistCount r E E : ℝ) := by
  intro C
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  let e : AddChar F ℂ := AddChar.FiniteField.stdAddChar F
  have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  set qR : ℝ := (Fintype.card F : ℝ)
  set qC : ℂ := (Fintype.card F : ℂ)
  have hq_pos : 0 < qR := Nat.cast_pos.mpr Fintype.card_pos
  have hqC_ne : qC ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let g : F × F → F × F → ℂ := fun u w ↦ ∑ m : F × F, midpointIndicatorC E m u * e (-planarDot m w)
  have hg_star : ∀ v w : F × F,
      star (g v w) = ∑ m₂ : F × F, midpointIndicatorC E m₂ v * e (planarDot m₂ w) := by
    intro v w
    simp only [g, star_sum, star_mul, star_midpointIndicatorC]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    have hst : star (e (-planarDot m₂ w)) = e (planarDot m₂ w) := by
      change starRingEnd ℂ (e (-planarDot m₂ w)) = e (planarDot m₂ w)
      rw [← AddChar.map_neg_eq_conj, neg_neg]
    rw [hst, mul_comm]
  have hg_zero : ∀ u : F × F, g u 0 = ((∑ m : F × F, midpointIndicatorR E m u) : ℂ) := by
    intro u; simp [g, planarDot_zero_right, midpointIndicatorC_eq_ofReal]
  have hinner : ∀ u v : F × F,
      (∑ m₁ : F × F, ∑ m₂ : F × F,
          (if planarDot (m₂ - m₁) (u + v) = 0 then
            midpointIndicatorC E m₁ u * midpointIndicatorC E m₂ v
          else 0)) =
        qC⁻¹ * ∑ t : F, g u (t • (u + v)) * star (g v (t • (u + v))) := by
    intro u v
    have hprod_t : ∀ t : F,
        g u (t • (u + v)) * star (g v (t • (u + v))) =
          ∑ m₁ : F × F, ∑ m₂ : F × F,
            midpointIndicatorC E m₁ u * midpointIndicatorC E m₂ v *
              e (t * planarDot (m₂ - m₁) (u + v)) := by
      intro t
      rw [hg_star, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
      have hexp : -planarDot m₁ (t • (u + v)) + planarDot m₂ (t • (u + v)) =
          t * planarDot (m₂ - m₁) (u + v) := by
        rw [planarDot_smul_right, planarDot_smul_right, planarDot_sub_left]; ring
      rw [← hexp, e.map_add_eq_mul]; ring
    symm
    calc
      qC⁻¹ * ∑ t : F, g u (t • (u + v)) * star (g v (t • (u + v)))
        = qC⁻¹ * ∑ t : F, ∑ m₁ : F × F, ∑ m₂ : F × F,
            midpointIndicatorC E m₁ u * midpointIndicatorC E m₂ v *
              e (t * planarDot (m₂ - m₁) (u + v)) := by simp_rw [hprod_t]
      _ = qC⁻¹ * ∑ m₁ : F × F, ∑ m₂ : F × F,
            midpointIndicatorC E m₁ u * midpointIndicatorC E m₂ v *
              ∑ t : F, e (t * planarDot (m₂ - m₁) (u + v)) := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m₂ _ ↦ by rw [Finset.mul_sum]
      _ = ∑ m₁ : F × F, ∑ m₂ : F × F,
            (if planarDot (m₂ - m₁) (u + v) = 0 then
              midpointIndicatorC E m₁ u * midpointIndicatorC E m₂ v
            else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
          rw [AddChar.sum_mulShift (planarDot (m₂ - m₁) (u + v)) he]
          by_cases h0 : planarDot (m₂ - m₁) (u + v) = 0
          · simp only [h0, ↓reduceIte]
            change qC⁻¹ * (midpointIndicatorC E m₁ u * midpointIndicatorC E m₂ v * qC) = _
            field_simp [hqC_ne]
          · simp [h0]
  set Q : ℝ := ∑ u ∈ C, ∑ v ∈ C.erase (-u), ∑ m₁ : F × F, ∑ m₂ : F × F,
    (if planarDot (m₂ - m₁) (u + v) = 0 then
      midpointIndicatorR E m₁ u * midpointIndicatorR E m₂ v
    else 0)
  let T₀ : ℝ := qR⁻¹ * ∑ u ∈ C, ∑ v ∈ C.erase (-u),
    (∑ m : F × F, midpointIndicatorR E m u) * (∑ m : F × F, midpointIndicatorR E m v)
  let T₁ : ℂ := qC⁻¹ * ∑ u ∈ C, ∑ v ∈ C.erase (-u), ∑ t ∈ Finset.univ.erase (0 : F),
    g u (t • (u + v)) * star (g v (t • (u + v)))
  have hQ_eq : (Q : ℂ) = (T₀ : ℂ) + T₁ := by
    have hQC : (Q : ℂ) = ∑ u ∈ C, ∑ v ∈ C.erase (-u), ∑ m₁ : F × F, ∑ m₂ : F × F,
        (if planarDot (m₂ - m₁) (u + v) = 0 then
          midpointIndicatorC E m₁ u * midpointIndicatorC E m₂ v
        else 0) := by
      simp only [Q, Complex.ofReal_sum, midpointIndicatorC_eq_ofReal]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
        Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
      by_cases h0 : planarDot (m₂ - m₁) (u + v) = 0 <;> simp [h0]
    rw [hQC]
    simp_rw [hinner, ← Finset.mul_sum]
    have hsplit : ∀ u v : F × F,
        (∑ t : F, g u (t • (u + v)) * star (g v (t • (u + v)))) =
          ((∑ m : F × F, midpointIndicatorR E m u) : ℂ) *
            ((∑ m : F × F, midpointIndicatorR E m v) : ℂ) +
          ∑ t ∈ Finset.univ.erase (0 : F), g u (t • (u + v)) * star (g v (t • (u + v))) := by
      intro u v
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), zero_smul, hg_zero, hg_zero]
      simp
    simp_rw [hsplit, Finset.sum_add_distrib, mul_add]
    congr 1; simp [T₀, qR, qC]
  have hQ_re : Q = T₀ + T₁.re := by simpa using congrArg Complex.re hQ_eq
  have hT₀_le : T₀ ≤ qR⁻¹ * (planarDistCount r E E : ℝ) ^ 2 := by
    dsimp only [T₀]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hq_pos.le)
    calc
      (∑ u ∈ C, ∑ v ∈ C.erase (-u),
          (∑ m : F × F, midpointIndicatorR E m u) * (∑ m : F × F, midpointIndicatorR E m v)) ≤
        ∑ u ∈ C, ∑ v ∈ C,
          (∑ m : F × F, midpointIndicatorR E m u) * (∑ m : F × F, midpointIndicatorR E m v) :=
        Finset.sum_le_sum fun u _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
            mul_nonneg (Finset.sum_nonneg fun _ _ ↦ midpointIndicatorR_nonneg _ _ _)
              (Finset.sum_nonneg fun _ _ ↦ midpointIndicatorR_nonneg _ _ _)
      _ = (∑ u ∈ C, ∑ m : F × F, midpointIndicatorR E m u) ^ 2 := by
        rw [← Finset.sum_mul_sum, sq]
      _ = (planarDistCount r E E : ℝ) ^ 2 := by
        rw [sum_midpointIndicatorR_eq_planarDistCount h2 E r]
  have hT₁_le : T₁.re ≤ qR * (planarDistCount r E E : ℝ) := by
    have hre_norm : T₁.re ≤ ‖T₁‖ := Complex.re_le_norm T₁
    have hnorm_T₁ :
        ‖T₁‖ ≤ qR⁻¹ * ∑ u ∈ C, ∑ v ∈ C.erase (-u), ∑ t ∈ Finset.univ.erase (0 : F),
          ‖g u (t • (u + v))‖ * ‖g v (t • (u + v))‖ := by
      dsimp only [T₁]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hq_pos.le)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
      rw [norm_mul, norm_star]
    have hamgm :
        (∑ u ∈ C, ∑ v ∈ C.erase (-u), ∑ t ∈ Finset.univ.erase (0 : F),
            ‖g u (t • (u + v))‖ * ‖g v (t • (u + v))‖) ≤
          ∑ u ∈ C, ∑ v ∈ C.erase (-u), ∑ t ∈ Finset.univ.erase (0 : F),
            ‖g u (t • (u + v))‖ ^ 2 := by
      have h1 :
          (∑ u ∈ C, ∑ v ∈ C.erase (-u), ∑ t ∈ Finset.univ.erase (0 : F),
              ‖g u (t • (u + v))‖ * ‖g v (t • (u + v))‖) ≤
            ∑ u ∈ C, ∑ v ∈ C.erase (-u), ∑ t ∈ Finset.univ.erase (0 : F),
              (‖g u (t • (u + v))‖ ^ 2 + ‖g v (t • (u + v))‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun t _ ↦ by
          linarith [sq_nonneg (‖g u (t • (u + v))‖ - ‖g v (t • (u + v))‖)]
      have hsymm := sum_circle_erase_swap C
        (fun x w ↦ ∑ t ∈ Finset.univ.erase (0 : F), ‖g x (t • w)‖ ^ 2)
      refine h1.trans_eq ?_
      simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hsymm]; ring
    have hparseval : ∀ u ∈ C,
        (∑ v ∈ C.erase (-u), ∑ t ∈ Finset.univ.erase (0 : F), ‖g u (t • (u + v))‖ ^ 2) ≤
          qR ^ 2 * ∑ m : F × F, midpointIndicatorR E m u := by
      intro u hu
      have hinj := smul_add_injOn h2 hr hu
      have hle_univ :
          (∑ v ∈ C.erase (-u), ∑ t ∈ Finset.univ.erase (0 : F), ‖g u (t • (u + v))‖ ^ 2) ≤
            ∑ w : F × F, ‖g u w‖ ^ 2 := by
        rw [← Finset.sum_product', ← Finset.sum_image (f := fun w ↦ ‖g u w‖ ^ 2) hinj]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have hg_eq : ∀ w : F × F,
          g u w = qC ^ 2 * planarFourier e (fun m ↦ midpointIndicatorC E m u) w := fun w ↦ by
        rw [planarFourier_def, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hqC_ne), one_mul]
      refine hle_univ.trans_eq ?_
      have hnorm_g : ∀ w : F × F,
          ‖g u w‖ ^ 2 = qR ^ 4 * ‖planarFourier e (fun m ↦ midpointIndicatorC E m u) w‖ ^ 2 :=
        fun w ↦ by rw [hg_eq w, norm_mul, norm_pow, Complex.norm_natCast, mul_pow, ← pow_mul]
      simp_rw [hnorm_g, ← Finset.mul_sum]
      rw [sum_norm_planarFourier_sq he]
      simp_rw [norm_midpointIndicatorC_sq]
      dsimp only [qR]; field_simp [hq_pos.ne']
    have hsum_u :
        qR⁻¹ * (∑ u ∈ C, ∑ v ∈ C.erase (-u), ∑ t ∈ Finset.univ.erase (0 : F),
            ‖g u (t • (u + v))‖ ^ 2) ≤
          qR * (planarDistCount r E E : ℝ) := by
      calc
        qR⁻¹ * (∑ u ∈ C, ∑ v ∈ C.erase (-u), ∑ t ∈ Finset.univ.erase (0 : F),
            ‖g u (t • (u + v))‖ ^ 2) ≤
          qR⁻¹ * ∑ u ∈ C, qR ^ 2 * ∑ m : F × F, midpointIndicatorR E m u :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hparseval) (inv_nonneg.mpr hq_pos.le)
        _ = qR * ∑ u ∈ C, ∑ m : F × F, midpointIndicatorR E m u := by
            rw [← Finset.mul_sum]; field_simp [hq_pos.ne']
        _ = qR * (planarDistCount r E E : ℝ) := by
            rw [sum_midpointIndicatorR_eq_planarDistCount h2 E r]
    exact hre_norm.trans (hnorm_T₁.trans
      ((mul_le_mul_of_nonneg_left hamgm (inv_nonneg.mpr hq_pos.le)).trans hsum_u))
  linarith

private lemma sum_planarDistCount_sq_div_le (hF : ringChar F ≠ 2) (E : Finset (F × F)) :
    (Fintype.card F : ℝ)⁻¹ * ∑ r : F, (planarDistCount r E E : ℝ) ^ 2 ≤
      (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 2 +
        (Fintype.card F : ℝ) * (E.card : ℝ) ^ 2 := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hvar := PaperLib.FiniteFieldDistance.sum_distCount_sub_sq_le hF 2
    (E.map (finTwoArrowEquiv F).symm.toEmbedding) (E.map (finTwoArrowEquiv F).symm.toEmbedding)
  rw [Finset.card_map] at hvar
  simp_rw [PaperLib.FiniteFieldDistance.distCount_fin_two_eq_planarDistCount, ← sq] at hvar
  have hsum_N : ∑ r : F, (planarDistCount r E E : ℝ) = (E.card : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast sum_planarDistCount_eq_mul E E
  have hexp :
      ∑ r : F, ((planarDistCount r E E : ℝ) - (E.card : ℝ) ^ 2 / q) ^ 2 =
        (∑ r : F, (planarDistCount r E E : ℝ) ^ 2) - (E.card : ℝ) ^ 4 / q := by
    have hterm : ∀ r : F,
        ((planarDistCount r E E : ℝ) - (E.card : ℝ) ^ 2 / q) ^ 2 =
          (planarDistCount r E E : ℝ) ^ 2 -
            2 * ((E.card : ℝ) ^ 2 / q) * (planarDistCount r E E : ℝ) +
            (E.card : ℝ) ^ 4 / q ^ 2 := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_N,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [q]; field_simp [hq_pos.ne']; ring
  change ∑ r : F, ((planarDistCount r E E : ℝ) - (E.card : ℝ) ^ 2 / q) ^ 2 ≤
    (q - 1) / q * q ^ 2 * (E.card : ℝ) ^ 2 at hvar
  rw [hexp] at hvar
  have hrhs_le : (q - 1) / q * q ^ 2 * (E.card : ℝ) ^ 2 ≤ q ^ 2 * (E.card : ℝ) ^ 2 := by
    rw [show (q - 1) / q * q ^ 2 = (q - 1) * q by field_simp [hq_pos.ne']]
    nlinarith [sq_nonneg (E.card : ℝ)]
  have hsum_sq_le :
      ∑ r : F, (planarDistCount r E E : ℝ) ^ 2 ≤ (E.card : ℝ) ^ 4 / q + q ^ 2 * (E.card : ℝ) ^ 2 :=
    by linarith
  calc
    q⁻¹ * ∑ r : F, (planarDistCount r E E : ℝ) ^ 2 ≤
        q⁻¹ * ((E.card : ℝ) ^ 4 / q + q ^ 2 * (E.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum_sq_le (inv_nonneg.mpr hq_pos.le)
    _ = (E.card : ℝ) ^ 4 / q ^ 2 + q * (E.card : ℝ) ^ 2 := by field_simp [hq_pos.ne']

omit [Fintype F] [DecidableEq F] in
private lemma midpoint_sub_halfdiff (h2 : (2 : F) ≠ 0) (x y : F × F) :
    (2 : F)⁻¹ • (x + y) - (2 : F)⁻¹ • (y - x) = x := by
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] <;> field_simp [h2] <;> ring

omit [Fintype F] [DecidableEq F] in
private lemma midpoint_add_halfdiff (h2 : (2 : F) ≠ 0) (x y : F × F) :
    (2 : F)⁻¹ • (x + y) + (2 : F)⁻¹ • (y - x) = y := by
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul] <;> field_simp [h2] <;> ring

private lemma bisector_case_generic_slice_le (hF : ringChar F ≠ 2) (E : Finset (F × F))
    {r : F} (hr : r ≠ 0) :
    (((bisectorQuadruples E).filter fun q ↦
        (planarNormSq (q.2.1 - q.1.1) ≠ 0 ∧ (q.2.1 - q.1.1) + (q.2.2 - q.1.2) ≠ 0) ∧
          planarNormSq (q.2.1 - q.1.1) = r).card : ℝ) ≤
      (Fintype.card F : ℝ)⁻¹ * (planarDistCount r E E : ℝ) ^ 2 +
        (Fintype.card F : ℝ) * (planarDistCount r E E : ℝ) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  set C := planarCircle (r / 4)
  let M : Finset ((Σ _ : F × F, F × F) × ((F × F) × (F × F))) :=
    ((C.sigma fun u ↦ C.erase (-u)) ×ˢ
      ((Finset.univ : Finset (F × F)) ×ˢ (Finset.univ : Finset (F × F)))).filter fun x ↦
    planarDot (x.2.2 - x.2.1) (x.1.1 + x.1.2) = 0 ∧
      (x.2.1 - x.1.1 ∈ E ∧ x.2.1 + x.1.1 ∈ E) ∧
      (x.2.2 - x.1.2 ∈ E ∧ x.2.2 + x.1.2 ∈ E)
  have hcard_M :
      ((bisectorQuadruples E).filter fun q ↦
        (planarNormSq (q.2.1 - q.1.1) ≠ 0 ∧ (q.2.1 - q.1.1) + (q.2.2 - q.1.2) ≠ 0) ∧
          planarNormSq (q.2.1 - q.1.1) = r).card ≤ M.card := by
    refine Finset.card_le_card_of_injOn
      (fun q ↦ (⟨(2 : F)⁻¹ • (q.2.1 - q.1.1), (2 : F)⁻¹ • (q.2.2 - q.1.2)⟩,
        ((2 : F)⁻¹ • (q.1.1 + q.2.1), (2 : F)⁻¹ • (q.1.2 + q.2.2)))) ?_ ?_
    · intro q hq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hq) with ⟨hq_base, ⟨_, hsum_ne⟩, hqr⟩
      rcases Finset.mem_filter.mp hq_base with ⟨hq_prod, hab_nz, hcd_nz, hB⟩
      rcases Finset.mem_product.mp hq_prod with ⟨hab_E, hcd_E⟩
      rcases Finset.mem_product.mp hab_E with ⟨haE, hbE⟩
      rcases Finset.mem_product.mp hcd_E with ⟨hcE, hdE⟩
      obtain ⟨hdist_eq, horth⟩ := bisector_quadruple_identities h2 hab_nz hcd_nz hB
      have hu_mem : (2 : F)⁻¹ • (q.2.1 - q.1.1) ∈ C := by
        rw [mem_planarCircle_iff, planarNormSq_smul, hqr]; field_simp [h2, h4]; ring
      have hv_mem : (2 : F)⁻¹ • (q.2.2 - q.1.2) ∈ C := by
        rw [mem_planarCircle_iff, planarNormSq_smul, ← hdist_eq, hqr]; field_simp [h2, h4]; ring
      have hv_ne : (2 : F)⁻¹ • (q.2.2 - q.1.2) ≠ -((2 : F)⁻¹ • (q.2.1 - q.1.1)) := fun heq ↦
        hsum_ne <| ((smul_eq_zero (r := (2 : F)⁻¹)).mp
          (by rw [smul_add, heq, add_neg_cancel])).resolve_left (inv_ne_zero h2)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_sigma.mpr ⟨hu_mem, Finset.mem_erase.mpr ⟨hv_ne, hv_mem⟩⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, ?_⟩)
      dsimp only
      rw [midpoint_sub_halfdiff h2, midpoint_add_halfdiff h2,
        midpoint_sub_halfdiff h2, midpoint_add_halfdiff h2]
      exact ⟨horth, ⟨haE, hcE⟩, ⟨hbE, hdE⟩⟩
    · intro q₁ _ q₂ _ heq
      injection heq with huv hm
      injection huv with hu hv
      injection hm with hm₁ hm₂
      obtain ⟨ha, hc⟩ := eq_of_midpoint_halfdiff_eq h2 hu hm₁
      obtain ⟨hb, hd⟩ := eq_of_midpoint_halfdiff_eq h2 hv hm₂
      exact Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)
  have hM_sum :
      (M.card : ℝ) =
        ∑ u ∈ C, ∑ v ∈ C.erase (-u), ∑ m₁ : F × F, ∑ m₂ : F × F,
          (if planarDot (m₂ - m₁) (u + v) = 0 then
            midpointIndicatorR E m₁ u * midpointIndicatorR E m₂ v
          else 0) := by
    rw [show M.card = ∑ x ∈ (C.sigma fun u ↦ C.erase (-u)) ×ˢ
          ((Finset.univ : Finset (F × F)) ×ˢ (Finset.univ : Finset (F × F))),
        if planarDot (x.2.2 - x.2.1) (x.1.1 + x.1.2) = 0 ∧
            (x.2.1 - x.1.1 ∈ E ∧ x.2.1 + x.1.1 ∈ E) ∧
            (x.2.2 - x.1.2 ∈ E ∧ x.2.2 + x.1.2 ∈ E)
        then (1 : ℕ) else 0 by rw [Finset.card_filter]]
    push_cast
    rw [Finset.sum_product, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    by_cases h0 : planarDot (m₂ - m₁) (u + v) = 0 <;>
      by_cases h1 : m₁ - u ∈ E ∧ m₁ + u ∈ E <;>
      by_cases h2' : m₂ - v ∈ E ∧ m₂ + v ∈ E <;>
      simp [midpointIndicatorR, h0, h1, h2']
  exact (Nat.cast_le.mpr hcard_M).trans (hM_sum.trans_le (slice_fourier_bound hF E hr))

private lemma bisector_case_generic_le (hF : ringChar F ≠ 2) (E : Finset (F × F)) :
    (((bisectorQuadruples E).filter fun q ↦
        planarNormSq (q.2.1 - q.1.1) ≠ 0 ∧ (q.2.1 - q.1.1) + (q.2.2 - q.1.2) ≠ 0).card : ℝ) ≤
      (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 2 +
        2 * (Fintype.card F : ℝ) * (E.card : ℝ) ^ 2 := by
  let qR : ℝ := (Fintype.card F : ℝ)
  let f : ((F × F) × (F × F)) × ((F × F) × (F × F)) → F := fun q ↦ planarNormSq (q.2.1 - q.1.1)
  set S₁ := (bisectorQuadruples E).filter fun q ↦
    planarNormSq (q.2.1 - q.1.1) ≠ 0 ∧ (q.2.1 - q.1.1) + (q.2.2 - q.1.2) ≠ 0 with hS₁_def
  have hpart :
      S₁.card = ∑ r ∈ Finset.univ.erase (0 : F), (S₁.filter fun q ↦ f q = r).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro q hq
    rw [Finset.mem_coe, hS₁_def, Finset.mem_filter] at hq
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hq.2.1, Finset.mem_univ _⟩)
  have hslice_le : ∀ r ∈ Finset.univ.erase (0 : F),
      ((S₁.filter fun q ↦ f q = r).card : ℝ) ≤
        qR⁻¹ * (planarDistCount r E E : ℝ) ^ 2 + qR * (planarDistCount r E E : ℝ) := by
    intro r hr_mem
    have hr : r ≠ 0 := (Finset.mem_erase.mp hr_mem).1
    rw [hS₁_def, Finset.filter_filter]
    exact bisector_case_generic_slice_le hF E hr
  have hcast_part :
      (S₁.card : ℝ) = ∑ r ∈ Finset.univ.erase (0 : F),
        ((S₁.filter fun q ↦ f q = r).card : ℝ) := by
    rw [hpart]; push_cast; rfl
  rw [hcast_part]
  have hsum_le :
      (∑ r ∈ Finset.univ.erase (0 : F),
          ((S₁.filter fun q ↦ planarNormSq (q.2.1 - q.1.1) = r).card : ℝ)) ≤
        (∑ r : F, qR⁻¹ * (planarDistCount r E E : ℝ) ^ 2) +
          ∑ r : F, qR * (planarDistCount r E E : ℝ) := by
    calc
      (∑ r ∈ Finset.univ.erase (0 : F),
          ((S₁.filter fun q ↦ planarNormSq (q.2.1 - q.1.1) = r).card : ℝ)) ≤
        ∑ r ∈ Finset.univ.erase (0 : F),
          (qR⁻¹ * (planarDistCount r E E : ℝ) ^ 2 + qR * (planarDistCount r E E : ℝ)) :=
          Finset.sum_le_sum hslice_le
      _ ≤ ∑ r : F,
          (qR⁻¹ * (planarDistCount r E E : ℝ) ^ 2 + qR * (planarDistCount r E E : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = (∑ r : F, qR⁻¹ * (planarDistCount r E E : ℝ) ^ 2) +
          ∑ r : F, qR * (planarDistCount r E E : ℝ) := Finset.sum_add_distrib
  have h1 := sum_planarDistCount_sq_div_le hF E
  change qR⁻¹ * ∑ r : F, (planarDistCount r E E : ℝ) ^ 2 ≤
    (E.card : ℝ) ^ 4 / qR ^ 2 + qR * (E.card : ℝ) ^ 2 at h1
  rw [Finset.mul_sum] at h1
  have h2_sum : ∑ r : F, qR * (planarDistCount r E E : ℝ) = qR * (E.card : ℝ) ^ 2 := by
    rw [← Finset.mul_sum, sq]
    congr 1; exact_mod_cast sum_planarDistCount_eq_mul E E
  linarith

/-- **Hanson–Lund–Roche-Newton planar bisector energy bound**: over any finite field `F` with
`ringChar F ≠ 2`, every finite point set `E : Finset (F × F)` satisfies
`bisectorEnergy E ≤ |E| ^ 4 / |F| ^ 2 + 5 * |F| * |E| ^ 2`. -/
theorem bisectorEnergy_le (hF : ringChar F ≠ 2) (E : Finset (F × F)) :
    (bisectorEnergy E : ℝ) ≤
      (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 2 +
        5 * (Fintype.card F : ℝ) * (E.card : ℝ) ^ 2 := by
  let S := bisectorQuadruples E
  let S₃ := S.filter fun q ↦ planarNormSq (q.2.1 - q.1.1) = 0
  let S_nz := S.filter fun q ↦ planarNormSq (q.2.1 - q.1.1) ≠ 0
  let S₁ := S.filter fun q ↦
    planarNormSq (q.2.1 - q.1.1) ≠ 0 ∧ (q.2.1 - q.1.1) + (q.2.2 - q.1.2) ≠ 0
  let S₂ := S.filter fun q ↦
    planarNormSq (q.2.1 - q.1.1) ≠ 0 ∧ (q.2.1 - q.1.1) + (q.2.2 - q.1.2) = 0
  have hsplit1 : S.card = S₃.card + S_nz.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hsplit2 : S_nz.card = S₂.card + S₁.card := by
    have h := (Finset.card_filter_add_card_filter_not
      (s := S_nz) (p := fun q ↦ (q.2.1 - q.1.1) + (q.2.2 - q.1.2) = 0)).symm
    rwa [Finset.filter_filter, Finset.filter_filter] at h
  have htot : (bisectorEnergy E : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) := by
    have hnat : bisectorEnergy E = S₁.card + S₂.card + S₃.card := by
      rw [bisectorEnergy_def]; change S.card = S₁.card + S₂.card + S₃.card; omega
    exact_mod_cast hnat
  have h1 := bisector_case_generic_le hF E
  have h2 : (S₂.card : ℝ) ≤ (Fintype.card F : ℝ) * (E.card : ℝ) ^ 2 := by
    exact_mod_cast bisector_case_antiparallel_le hF E
  have h3 : (S₃.card : ℝ) ≤ 2 * (Fintype.card F : ℝ) * (E.card : ℝ) ^ 2 := by
    exact_mod_cast bisector_case_zero_radius_le hF E
  linarith

/-- Corollary form of the planar bisector energy bound with constants `4` and `10`. -/
theorem bisectorEnergy_le_four_ten (hF : ringChar F ≠ 2) (E : Finset (F × F)) :
    (bisectorEnergy E : ℝ) ≤
      4 * (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 2 +
        10 * (Fintype.card F : ℝ) * (E.card : ℝ) ^ 2 := by
  have h := bisectorEnergy_le hF E
  have h1 : 0 ≤ (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 2 := by positivity
  have h2 : 0 ≤ (Fintype.card F : ℝ) * (E.card : ℝ) ^ 2 := by positivity
  rw [mul_div_assoc]
  linarith

end BisectorEnergyBound

/-! ### Non-isotropic isosceles triples -/

section IsoscelesTriples

variable {F : Type*} [CommRing F] [DecidableEq F]

/-- Number of ordered non-isotropic isosceles triples `(a, (b₁, b₂)) ∈ A ×ˢ (B ×ˢ B)` satisfying
`planarNormSq (a - b₁) = planarNormSq (a - b₂)` and `planarNormSq (b₁ - b₂) ≠ 0`. -/
def isoscelesTriples (A B : Finset (F × F)) : ℕ :=
  ((A ×ˢ (B ×ˢ B)).filter fun t ↦
    planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
      planarNormSq (t.2.1 - t.2.2) ≠ 0).card

theorem isoscelesTriples_def (A B : Finset (F × F)) :
    isoscelesTriples A B =
      ((A ×ˢ (B ×ˢ B)).filter fun t ↦
        planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
          planarNormSq (t.2.1 - t.2.2) ≠ 0).card := by
  rfl

@[simp, grind =]
theorem isoscelesTriples_empty_left (B : Finset (F × F)) :
    isoscelesTriples (∅ : Finset (F × F)) B = 0 := by
  simp [isoscelesTriples_def]

@[simp, grind =]
theorem isoscelesTriples_empty_right (A : Finset (F × F)) :
    isoscelesTriples A (∅ : Finset (F × F)) = 0 := by
  simp [isoscelesTriples_def]

/-- Monotonicity of `isoscelesTriples` in both point-set arguments. -/
theorem isoscelesTriples_mono {A₁ A₂ B₁ B₂ : Finset (F × F)} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    isoscelesTriples A₁ B₁ ≤ isoscelesTriples A₂ B₂ := by
  rw [isoscelesTriples_def, isoscelesTriples_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.product_subset_product hA (Finset.product_subset_product hB hB)))

end IsoscelesTriples

section IsoscelesTriplesField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Exact incidence decomposition of `isoscelesTriples A B` as the `bisectorMult B`-weighted
point–line incidences of `A`. -/
theorem isoscelesTriples_eq_weighted_bisector_incidences (hF : ringChar F ≠ 2)
    (A B : Finset (F × F)) :
    isoscelesTriples A B =
      ∑ ℓ : FiniteFieldIncidence.AffineLine F,
        bisectorMult B ℓ * (A ∩ FiniteFieldIncidence.lineFinset ℓ).card := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  let P := (B ×ˢ B).filter fun p ↦ planarNormSq (p.1 - p.2) ≠ 0
  have hcard :
      isoscelesTriples A B =
        ∑ p ∈ P, (A ∩ FiniteFieldIncidence.lineFinset (perpendicularBisector p.1 p.2)).card := by
    rw [isoscelesTriples_def]
    have hbij :
        ((A ×ˢ (B ×ˢ B)).filter fun t ↦
            planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
              planarNormSq (t.2.1 - t.2.2) ≠ 0).card =
          (P.sigma fun p ↦
            A ∩ FiniteFieldIncidence.lineFinset (perpendicularBisector p.1 p.2)).card := by
      refine Finset.card_bij (fun t _ ↦ ⟨t.2, t.1⟩) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_product] at ht
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ht.1.2, ht.2.2⟩,
          Finset.mem_inter.mpr ⟨ht.1.1, (mem_lineFinset_perpendicularBisector_iff h2
            (ne_of_planarNormSq_sub_ne_zero ht.2.2)).mpr ht.2.1⟩⟩
      · intro t₁ _ t₂ _ heq
        injection heq with hp ha
        exact Prod.ext ha hp
      · intro ⟨p, a⟩ hmem
        simp only [P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
          Finset.mem_inter] at hmem
        refine ⟨(a, p), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hmem.2.1, hmem.1.1⟩,
          (mem_lineFinset_perpendicularBisector_iff h2
            (ne_of_planarNormSq_sub_ne_zero hmem.1.2)).mp hmem.2.2, hmem.1.2⟩
    rw [hbij, Finset.card_sigma]
  rw [hcard, ← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ perpendicularBisector p.1 p.2)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hconst :
      ∑ p ∈ P.filter (fun p ↦ perpendicularBisector p.1 p.2 = ℓ),
          (A ∩ FiniteFieldIncidence.lineFinset (perpendicularBisector p.1 p.2)).card =
        ∑ _p ∈ P.filter (fun p ↦ perpendicularBisector p.1 p.2 = ℓ),
          (A ∩ FiniteFieldIncidence.lineFinset ℓ).card :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const_nat fun _ _ ↦ rfl]
  congr 1; rw [bisectorMult_def]; congr 1; ext p; simp [P, and_assoc]

/-- Upper-bound form of the bisector-weighted incidence decomposition of `isoscelesTriples A B`. -/
theorem isoscelesTriples_le_weighted_bisector_incidences (hF : ringChar F ≠ 2)
    (A B : Finset (F × F)) :
    isoscelesTriples A B ≤
      ∑ ℓ : FiniteFieldIncidence.AffineLine F,
        bisectorMult B ℓ * (A ∩ FiniteFieldIncidence.lineFinset ℓ).card :=
  le_of_eq (isoscelesTriples_eq_weighted_bisector_incidences hF A B)

/-- **Planar non-isotropic isosceles triple bound**: combining the perpendicular bisector incidence
decomposition, the weighted Vinh inequality, and `bisectorEnergy_le` bounds `isoscelesTriples A B`
for all `A, B : Finset (F × F)` over a finite field `F` with `ringChar F ≠ 2`. -/
theorem isoscelesTriples_le_of_bisectorEnergy (hF : ringChar F ≠ 2) (A B : Finset (F × F)) :
    (isoscelesTriples A B : ℝ) ≤
      (A.card : ℝ) * (B.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
        Real.sqrt (Fintype.card F : ℝ) * Real.sqrt (A.card : ℝ) *
          Real.sqrt ((B.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 2 +
            5 * (Fintype.card F : ℝ) * (B.card : ℝ) ^ 2) := by
  have hvinh := weightedPointLineIncidences_le_vinh A (fun ℓ ↦ (bisectorMult B ℓ : ℝ))
  have hcast :
      (isoscelesTriples A B : ℝ) =
        ∑ ℓ : FiniteFieldIncidence.AffineLine F,
          (bisectorMult B ℓ : ℝ) * ((A ∩ FiniteFieldIncidence.lineFinset ℓ).card : ℝ) := by
    rw [isoscelesTriples_eq_weighted_bisector_incidences hF A B]; push_cast; rfl
  rw [hcast]
  have hsum_w :
      ∑ ℓ : FiniteFieldIncidence.AffineLine F, (bisectorMult B ℓ : ℝ) ≤ (B.card : ℝ) ^ 2 := by
    exact_mod_cast sum_bisectorMult_le_sq B
  have hmain :
      (A.card : ℝ) * (∑ ℓ, (bisectorMult B ℓ : ℝ)) / (Fintype.card F : ℝ) ≤
        (A.card : ℝ) * (B.card : ℝ) ^ 2 / (Fintype.card F : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_w (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hsum_sq :
      ∑ ℓ : FiniteFieldIncidence.AffineLine F, (bisectorMult B ℓ : ℝ) ^ 2 =
        (bisectorEnergy B : ℝ) := by
    rw [bisectorEnergy_eq_sum_bisectorMult_sq]; push_cast; rfl
  have herr :
      Real.sqrt (Fintype.card F : ℝ) * Real.sqrt (A.card : ℝ) *
          Real.sqrt (∑ ℓ, (bisectorMult B ℓ : ℝ) ^ 2) ≤
        Real.sqrt (Fintype.card F : ℝ) * Real.sqrt (A.card : ℝ) *
          Real.sqrt ((B.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 2 +
            5 * (Fintype.card F : ℝ) * (B.card : ℝ) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hsum_sq]; exact Real.sqrt_le_sqrt (bisectorEnergy_le hF B)
  linarith

/-- Corollary form of the planar non-isotropic isosceles triple bound with constants `4` and
`10` inside the bisector energy radical. -/
theorem isoscelesTriples_le_four_ten (hF : ringChar F ≠ 2) (A B : Finset (F × F)) :
    (isoscelesTriples A B : ℝ) ≤
      (A.card : ℝ) * (B.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
        Real.sqrt (Fintype.card F : ℝ) * Real.sqrt (A.card : ℝ) *
          Real.sqrt (4 * (B.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 2 +
            10 * (Fintype.card F : ℝ) * (B.card : ℝ) ^ 2) := by
  have h := isoscelesTriples_le_of_bisectorEnergy hF A B
  have hrad :
      Real.sqrt ((B.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 2 +
          5 * (Fintype.card F : ℝ) * (B.card : ℝ) ^ 2) ≤
        Real.sqrt (4 * (B.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 2 +
          10 * (Fintype.card F : ℝ) * (B.card : ℝ) ^ 2) := by
    apply Real.sqrt_le_sqrt
    have h1 : 0 ≤ (B.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ^ 2 := by positivity
    have h2 : 0 ≤ (Fintype.card F : ℝ) * (B.card : ℝ) ^ 2 := by positivity
    rw [mul_div_assoc]; linarith
  have hmul := mul_le_mul_of_nonneg_left hrad
    (by positivity : 0 ≤ Real.sqrt (Fintype.card F : ℝ) * Real.sqrt (A.card : ℝ))
  linarith

end IsoscelesTriplesField

/-! ### Concrete witnesses on `ZMod 2`, `ZMod 3`, and `ZMod 5` -/

section Witnesses

/-- Sharpness witness for the `(2 : F) ≠ 0` hypothesis in `mem_perpendicularBisector_iff`: over
`ZMod 2`, the distinct points `a = (0, 0)` and `b = (1, 1)` satisfy
`planarNormSq ((1, 0) - a) = planarNormSq ((1, 0) - b)`, yet `(1, 0)` does not lie on
`perpendicularBisector a b`. -/
theorem not_mem_perpendicularBisector_zmod_two :
    planarNormSq (((1 : ZMod 2), 0) - (0, 0)) = planarNormSq (((1 : ZMod 2), 0) - (1, 1)) ∧
      ¬ (perpendicularBisector ((0 : ZMod 2), 0) (1, 1)).mem (1, 0) := by
  refine ⟨by decide, ?_⟩
  rw [perpendicularBisector_of_snd_ne (by decide), FiniteFieldIncidence.AffineLine.mem_nonVertical]
  have h1 : -(((1 : ZMod 2), (1 : ZMod 2)).1 - ((0 : ZMod 2), (0 : ZMod 2)).1) /
      (((1 : ZMod 2), (1 : ZMod 2)).2 - ((0 : ZMod 2), (0 : ZMod 2)).2) = 1 := by simp
  have h0 : (planarNormSq ((1 : ZMod 2), (1 : ZMod 2)) -
      planarNormSq ((0 : ZMod 2), (0 : ZMod 2))) /
      (2 * (((1 : ZMod 2), (1 : ZMod 2)).2 - ((0 : ZMod 2), (0 : ZMod 2)).2)) = 0 := by
    rw [show planarNormSq ((1 : ZMod 2), (1 : ZMod 2)) -
        planarNormSq ((0 : ZMod 2), (0 : ZMod 2)) = 0 by decide, zero_div]
  rw [h1, h0]; decide

/-- Over `ZMod 3`, the right triangle `{(0, 0), (1, 0), (0, 1)}` determines three distinct
perpendicular bisectors of multiplicity `2` each, giving `bisectorEnergy = 12`. -/
theorem bisectorEnergy_triangle_zmod_three :
    bisectorEnergy ({(0, 0), (1, 0), (0, 1)} : Finset (ZMod 3 × ZMod 3)) = 12 := by
  rw [bisectorEnergy_def]
  simp_rw [perpendicularBisector_eq_iff (by decide : (2 : ZMod 3) ≠ 0)]
  decide

/-- Over `ZMod 3`, the right triangle `{(0, 0), (1, 0), (0, 1)}` spans `2` ordered non-isotropic
isosceles triples (with apex `(0, 0)` and base `{(1, 0), (0, 1)}`). -/
theorem isoscelesTriples_triangle_zmod_three :
    isoscelesTriples ({(0, 0), (1, 0), (0, 1)} : Finset (ZMod 3 × ZMod 3))
      {(0, 0), (1, 0), (0, 1)} = 2 := by
  rw [isoscelesTriples_def]; decide

/-- Over `ZMod 5` (where `-1` is a square), the point set `{(0, 0), (2, 0), (1, 2)}` contains two
isotropic pairs of quadratic distance `0` and one non-isotropic pair `{(0, 0), (2, 0)}` of
multiplicity `2`, giving `bisectorEnergy = 4`. -/
theorem bisectorEnergy_isotropic_zmod_five :
    bisectorEnergy ({(0, 0), (2, 0), (1, 2)} : Finset (ZMod 5 × ZMod 5)) = 4 := by
  rw [bisectorEnergy_def]
  simp_rw [perpendicularBisector_eq_iff (by decide : (2 : ZMod 5) ≠ 0)]
  decide

/-- Over `ZMod 5`, `{(0, 0), (2, 0), (1, 2)}` has `2` non-isotropic isosceles triples: the apex
`(1, 2)` has equal (zero) quadratic distance to `(0, 0)` and `(2, 0)` while `planarNormSq` on the
base `((0, 0), (2, 0))` is `4 ≠ 0`. -/
theorem isoscelesTriples_isotropic_zmod_five :
    isoscelesTriples ({(0, 0), (2, 0), (1, 2)} : Finset (ZMod 5 × ZMod 5))
      {(0, 0), (2, 0), (1, 2)} = 2 := by
  rw [isoscelesTriples_def]; decide

/-- Over `ZMod 5`, the non-isotropic triangle `{(0, 0), (2, 0), (1, 1)}` determines three distinct
perpendicular bisectors of multiplicity `2` each, giving `bisectorEnergy = 12`. -/
theorem bisectorEnergy_triangle_zmod_five :
    bisectorEnergy ({(0, 0), (2, 0), (1, 1)} : Finset (ZMod 5 × ZMod 5)) = 12 := by
  rw [bisectorEnergy_def]
  simp_rw [perpendicularBisector_eq_iff (by decide : (2 : ZMod 5) ≠ 0)]
  decide

/-- Over `ZMod 5`, the non-isotropic triangle `{(0, 0), (2, 0), (1, 1)}` spans `2` ordered
non-isotropic isosceles triples (with apex `(1, 1)` and base `{(0, 0), (2, 0)}`). -/
theorem isoscelesTriples_triangle_zmod_five :
    isoscelesTriples ({(0, 0), (2, 0), (1, 1)} : Finset (ZMod 5 × ZMod 5))
      {(0, 0), (2, 0), (1, 1)} = 2 := by
  rw [isoscelesTriples_def]; decide

end Witnesses

end PlanarDistance
