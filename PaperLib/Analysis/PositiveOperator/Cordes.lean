module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Spectral Radius Commutativity and Cordes' Inequality

This module establishes spectral-radius commutativity and Cordes' operator-power norm inequality:
1. `spectralRadius_mul_comm`: `spectralRadius 𝕜 (a * b) = spectralRadius 𝕜 (b * a)` in any unital
   normed algebra over a normed field `𝕜`.
2. `CStarAlgebra.smul_rpow_of_isStrictlyPositive`: scalar homogeneity
   `(c • a) ^ y = (c ^ y) • (a ^ y)` for strictly positive elements in a unital `CStarAlgebra`
   and `0 < c`.
3. `CStarAlgebra.norm_rpow_mul_rpow_le` and `CStarAlgebra.norm_rpow_mul_rpow_le_of_le`: Cordes'
   inequality `‖a ^ p * b ^ p‖ ≤ ‖a * b‖ ^ p` for `0 ≤ a`, `0 ≤ b`, `p ∈ [0, 1]` (proved via
   Löwner–Heinz operator monotonicity `CFC.rpow_le_rpow`) and its power-ratio generalization
   `‖a ^ r * b ^ r‖ ≤ ‖a ^ s * b ^ s‖ ^ (r / s)` for `0 ≤ r ≤ s` (`0 < s`).
4. `ContinuousLinearMap.norm_rpow_comp_rpow_le`: Hilbert-space operator specialization
   `‖(A ^ p) ∘L (B ^ p)‖ ≤ ‖A ∘L B‖ ^ p`.
5. `ContinuousLinearMap.exists_rpow_two_not_le_finTwo` and
   `ContinuousLinearMap.exists_norm_rpow_two_comp_gt_finTwo`: `Fin 2` exponent-sharpness witnesses
   showing that both `CFC.rpow_le_rpow` and Cordes' inequality fail at `p = 2`.

## Main declarations

* `spectralRadius_mul_comm`
* `CStarAlgebra.smul_rpow_of_isStrictlyPositive`
* `CStarAlgebra.norm_rpow_mul_rpow_le`
* `CStarAlgebra.norm_rpow_mul_rpow_le_of_le`
* `ContinuousLinearMap.norm_rpow_comp_rpow_le`
* `ContinuousLinearMap.exists_rpow_two_not_le_finTwo`
* `ContinuousLinearMap.exists_norm_rpow_two_comp_gt_finTwo`

## References

* Farzaneh Pouladi Najafabadi, Hamid Reza Moradi, *Advanced Refinements of Numerical Radius
  Inequalities*, arXiv:2011.08443 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace NNReal CStarAlgebra

/-- **Spectral radius commutativity**: for all elements `a, b` of a unital normed algebra `A`
over a normed field `𝕜`, `spectralRadius 𝕜 (a * b) = spectralRadius 𝕜 (b * a)`. -/
theorem spectralRadius_mul_comm {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] (a b : A) :
    spectralRadius 𝕜 (a * b) = spectralRadius 𝕜 (b * a) := by
  have hle : ∀ x y : A, spectralRadius 𝕜 (x * y) ≤ spectralRadius 𝕜 (y * x) := fun x y ↦ by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
    refine iSup₂_le fun k hk ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk' : k ∈ spectrum 𝕜 (y * x) :=
        ((spectrum.nonzero_mul_comm x y).subset ⟨hk, hk0⟩).1
      exact le_iSup₂_of_le k hk' le_rfl
  exact le_antisymm (hle a b) (hle b a)

namespace CStarAlgebra

section Cordes

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma isStrictlyPositive_algebraMap_pos {c : ℝ} (hc : 0 < c) :
    IsStrictlyPositive (algebraMap ℝ A c) := by
  refine ⟨?_, ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg hc.le zero_le_one
  · refine isUnit_iff_exists.mpr ⟨algebraMap ℝ A c⁻¹, ?_, ?_⟩
    · rw [← map_mul, mul_inv_cancel₀ hc.ne', map_one]
    · rw [← map_mul, inv_mul_cancel₀ hc.ne', map_one]

/-- Positive scalar homogeneity for `CFC.rpow` on strictly positive elements of a unital
`CStarAlgebra`: `(c • a) ^ y = (c ^ y) • (a ^ y)` for `0 < c`. -/
theorem smul_rpow_of_isStrictlyPositive {c : ℝ} (hc : 0 < c) {a : A}
    (ha : IsStrictlyPositive a) (y : ℝ) :
    (c • a) ^ y = (c ^ y) • (a ^ y) := by
  have hca_nn : 0 ≤ c • a := smul_nonneg hc.le ha.nonneg
  have hsa : IsSelfAdjoint a := ha.nonneg.isSelfAdjoint
  rw [CFC.rpow_eq_cfc_real hca_nn, CFC.rpow_eq_cfc_real ha.nonneg]
  have hcont_mul : ContinuousOn (fun x : ℝ ↦ x ^ y) ((c * ·) '' spectrum ℝ a) := by
    refine ContinuousOn.rpow_const continuousOn_id fun x hx ↦ ?_
    obtain ⟨r, hr, rfl⟩ := hx
    exact Or.inl (mul_pos hc (ha.spectrum_pos hr)).ne'
  have hcont_a : ContinuousOn (fun x : ℝ ↦ x ^ y) (spectrum ℝ a) :=
    ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (ha.spectrum_pos hr).ne'
  rw [← cfc_comp_const_mul c (fun x : ℝ ↦ x ^ y) a hcont_mul hsa,
    ← cfc_smul (R := ℝ) (c ^ y) (fun x : ℝ ↦ x ^ y) a hcont_a]
  exact cfc_congr fun r hr ↦ by
    simpa [smul_eq_mul] using Real.mul_rpow hc.le (ha.spectrum_pos hr).le

private lemma norm_rpow_mul_rpow_le_of_lt {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) {M : ℝ} (hM : ‖a * b‖ < M) :
    ‖a ^ p * b ^ p‖ ≤ M ^ p := by
  have hM_pos : 0 < M := (norm_nonneg (a * b)).trans_lt hM
  let aε : ℝ → A := fun ε ↦ a + algebraMap ℝ A ε
  let bε : ℝ → A := fun ε ↦ b + algebraMap ℝ A ε
  have haε_tend : Tendsto aε (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    simpa only [aε, map_zero, add_zero] using
      (tendsto_const_nhds (x := a)).add
        (((continuous_algebraMap ℝ A).tendsto 0).mono_left nhdsWithin_le_nhds)
  have hbε_tend : Tendsto bε (𝓝[>] (0 : ℝ)) (𝓝 b) := by
    simpa only [bε, map_zero, add_zero] using
      (tendsto_const_nhds (x := b)).add
        (((continuous_algebraMap ℝ A).tendsto 0).mono_left nhdsWithin_le_nhds)
  have hnorm_tend : Tendsto (fun ε ↦ ‖aε ε * bε ε‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖a * b‖) :=
    (haε_tend.mul hbε_tend).norm
  have h_ev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖aε ε * bε ε‖ ≤ M :=
    ((tendsto_order.1 hnorm_tend).2 M hM).mono fun _ h ↦ h.le
  have h_ev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε := self_mem_nhdsWithin
  have h_ev_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖(aε ε) ^ p * (bε ε) ^ p‖ ≤ M ^ p := by
    filter_upwards [h_ev_pos, h_ev_le] with ε hε hxy
    have ha_sp : IsStrictlyPositive (aε ε) := (isStrictlyPositive_algebraMap_pos hε).nonneg_add ha
    have hb_sp : IsStrictlyPositive (bε ε) := (isStrictlyPositive_algebraMap_pos hε).nonneg_add hb
    set x : A := aε ε
    set y : A := bε ε
    have hx_sa : IsSelfAdjoint x := ha_sp.nonneg.isSelfAdjoint
    have hy_sa : IsSelfAdjoint y := hb_sp.nonneg.isSelfAdjoint
    have hprod_id : star (x * y) * (x * y) = y * x ^ 2 * y := by
      rw [star_mul, hx_sa.star_eq, hy_sa.star_eq, sq, mul_assoc, mul_assoc, mul_assoc]
    have hnorm_conj : ‖y * x ^ 2 * y‖ ≤ M ^ 2 := by
      rw [← hprod_id, CStarRing.norm_star_mul_self, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hxy 2
    have hconj_sa : IsSelfAdjoint (y * x ^ 2 * y) := by
      change star (y * x ^ 2 * y) = y * x ^ 2 * y
      simp only [star_mul, star_pow, hx_sa.star_eq, hy_sa.star_eq, mul_assoc]
    have hconj_le : y * x ^ 2 * y ≤ algebraMap ℝ A (M ^ 2) :=
      hconj_sa.le_algebraMap_norm_self.trans (by
        simpa only [Algebra.algebraMap_eq_smul_one] using
          smul_le_smul_of_nonneg_right hnorm_conj (zero_le_one (α := A)))
    have hyinv_sa : IsSelfAdjoint (y ^ (-1 : ℝ)) := CFC.rpow_nonneg.isSelfAdjoint
    have hyinv_mul : y ^ (-1 : ℝ) * y = 1 := by
      simpa only [CFC.rpow_one y hb_sp.nonneg] using CFC.rpow_neg_mul_rpow 1 hb_sp
    have hmul_yinv : y * y ^ (-1 : ℝ) = 1 := by
      simpa only [CFC.rpow_one y hb_sp.nonneg] using CFC.rpow_mul_rpow_neg 1 hb_sp
    set u : A := M • (y ^ (-1 : ℝ))
    have hu_sp : IsStrictlyPositive u := by
      refine ⟨smul_nonneg hM_pos.le CFC.rpow_nonneg, ?_⟩
      dsimp only [u]
      rw [Algebra.smul_def]
      exact (isStrictlyPositive_algebraMap_pos hM_pos).isUnit.mul
        (IsStrictlyPositive.rpow y (-1) hb_sp).isUnit
    have hsq_le : x ^ (2 : ℝ) ≤ u ^ (2 : ℝ) := by
      rw [← show ((2 : ℕ) : ℝ) = 2 by norm_num, CFC.rpow_natCast x 2 ha_sp.nonneg,
        CFC.rpow_natCast u 2 hu_sp.nonneg]
      have hconj := hyinv_sa.conjugate_le_conjugate hconj_le
      have hLHS : y ^ (-1 : ℝ) * (y * x ^ 2 * y) * y ^ (-1 : ℝ) = x ^ 2 := by
        calc y ^ (-1 : ℝ) * (y * x ^ 2 * y) * y ^ (-1 : ℝ)
            = (y ^ (-1 : ℝ) * y) * x ^ 2 * (y * y ^ (-1 : ℝ)) := by simp only [mul_assoc]
          _ = 1 * x ^ 2 * 1 := by rw [hyinv_mul, hmul_yinv]
          _ = x ^ 2 := by simp
      have hRHS : y ^ (-1 : ℝ) * algebraMap ℝ A (M ^ 2) * y ^ (-1 : ℝ) = u ^ 2 := by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
          show u ^ 2 = (M ^ 2) • (y ^ (-1 : ℝ) * y ^ (-1 : ℝ)) by
            simp only [u, sq, smul_mul_assoc, mul_smul_comm, smul_smul],
          ← sq]
      rwa [hLHS, hRHS] at hconj
    have hrpow_le := CFC.rpow_le_rpow ⟨hp.1.le, hp.2⟩ hsq_le
    have hLHS_rpow : (x ^ (2 : ℝ)) ^ p = x ^ (2 * p) := CFC.rpow_rpow x 2 p ha_sp
    have hRHS_rpow : (u ^ (2 : ℝ)) ^ p = (M ^ (2 * p)) • (y ^ (-(2 * p))) := by
      rw [CFC.rpow_rpow u 2 p hu_sp, show u = M • (y ^ (-1 : ℝ)) from rfl,
        smul_rpow_of_isStrictlyPositive hM_pos (IsStrictlyPositive.rpow y (-1) hb_sp) (2 * p),
        CFC.rpow_rpow y (-1) (2 * p) hb_sp]
      simp
    rw [hLHS_rpow, hRHS_rpow] at hrpow_le
    have hyp_sa : IsSelfAdjoint (y ^ p) := CFC.rpow_nonneg.isSelfAdjoint
    have hfinal_le := hyp_sa.conjugate_le_conjugate hrpow_le
    have hLHS_final : y ^ p * x ^ (2 * p) * y ^ p = star (x ^ p * y ^ p) * (x ^ p * y ^ p) := by
      rw [star_mul, (CFC.rpow_nonneg (a := x) (y := p)).star_eq,
        (CFC.rpow_nonneg (a := y) (y := p)).star_eq,
        show x ^ (2 * p) = x ^ p * x ^ p by rw [← CFC.rpow_add ha_sp.isUnit, two_mul],
        mul_assoc, mul_assoc, mul_assoc]
    have hRHS_final :
        y ^ p * ((M ^ (2 * p)) • y ^ (-(2 * p))) * y ^ p = algebraMap ℝ A (M ^ (2 * p)) := by
      rw [mul_smul_comm, smul_mul_assoc,
        show y ^ p * y ^ (-(2 * p)) * y ^ p = (1 : A) by
          rw [← CFC.rpow_add hb_sp.isUnit, ← CFC.rpow_add hb_sp.isUnit,
            show p + -(2 * p) + p = 0 by ring, CFC.rpow_zero y hb_sp.nonneg],
        Algebra.algebraMap_eq_smul_one]
    rw [hLHS_final, hRHS_final] at hfinal_le
    have hnorm_sq : ‖x ^ p * y ^ p‖ ^ 2 ≤ (M ^ p) ^ 2 := by
      rw [sq, ← CStarRing.norm_star_mul_self]
      have hle_norm : ‖star (x ^ p * y ^ p) * (x ^ p * y ^ p)‖ ≤ M ^ (2 * p) :=
        (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity)
          (star_mul_self_nonneg (x ^ p * y ^ p))).mpr hfinal_le
      simpa only [two_mul, Real.rpow_add hM_pos, ← sq] using hle_norm
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
  lift p to ℝ≥0 using hp.1.le
  have hp_pos : (0 : ℝ≥0) < p := hp.1
  have hlim : ∀ z : A, 0 ≤ z →
      Tendsto (fun ε ↦ (z + algebraMap ℝ A ε) ^ (p : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (z ^ (p : ℝ))) := by
    intro z hz
    have hz_tend : Tendsto (fun ε ↦ z + algebraMap ℝ A ε) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      simpa only [map_zero, add_zero] using
        (tendsto_const_nhds (x := z)).add
          (((continuous_algebraMap ℝ A).tendsto 0).mono_left nhdsWithin_le_nhds)
    have hc := (CFC.continuousOn_nnrpow p).continuousWithinAt hz
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z + algebraMap ℝ A ε ∈ {w : A | 0 ≤ w} := by
      filter_upwards [h_ev_pos] with ε hε
      exact add_nonneg hz (isStrictlyPositive_algebraMap_pos hε).nonneg
    have h_nnr : Tendsto (fun ε ↦ (z + algebraMap ℝ A ε) ^ p) (𝓝[>] (0 : ℝ)) (𝓝 (z ^ p)) :=
      hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend hev)
    simp_rw [← CFC.nnrpow_eq_rpow hp_pos]
    exact h_nnr
  exact le_of_tendsto ((hlim a ha).mul (hlim b hb)).norm h_ev_bound

/-- **Cordes' inequality** in a unital `CStarAlgebra`: for nonnegative elements `a, b : A` and
`p ∈ [0, 1]`, `‖a ^ p * b ^ p‖ ≤ ‖a * b‖ ^ p`. -/
theorem norm_rpow_mul_rpow_le {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ‖a ^ p * b ^ p‖ ≤ ‖a * b‖ ^ p := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · rw [CFC.rpow_zero a ha, CFC.rpow_zero b hb, mul_one, Real.rpow_zero]
    by_cases hA : Nontrivial A
    · rw [norm_one]
    · rw [not_nontrivial_iff_subsingleton] at hA
      simp [Subsingleton.elim (1 : A) 0]
  · have hcont : ContinuousOn (fun M : ℝ ↦ M ^ p) (Set.Ici 0) :=
      continuousOn_id.rpow_const fun r hr ↦ by
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
        · exact Or.inr hp_pos.le
        · exact Or.inl hpos.ne'
    have htend : Tendsto (fun M : ℝ ↦ M ^ p) (𝓝[>] ‖a * b‖) (𝓝 (‖a * b‖ ^ p)) :=
      (hcont.continuousWithinAt (norm_nonneg (a * b))).mono_left
        (nhdsWithin_mono _ (Set.Ioi_subset_Ici (norm_nonneg (a * b))))
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with M hM
    exact norm_rpow_mul_rpow_le_of_lt ha hb ⟨hp_pos, hp.2⟩ hM

/-- **Generalized Cordes power-ratio inequality**: for nonnegative elements `a, b : A` and
exponents `0 ≤ r ≤ s` with `0 < s`, `‖a ^ r * b ^ r‖ ≤ ‖a ^ s * b ^ s‖ ^ (r / s)`. -/
theorem norm_rpow_mul_rpow_le_of_le {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : 0 < s) :
    ‖a ^ r * b ^ r‖ ≤ ‖a ^ s * b ^ s‖ ^ (r / s) := by
  have hp : r / s ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hr hs.le, (div_le_one hs).mpr hrs⟩
  have hcord := norm_rpow_mul_rpow_le (CFC.rpow_nonneg (a := a) (y := s))
    (CFC.rpow_nonneg (a := b) (y := s)) hp
  rw [CFC.rpow_rpow_of_exponent_nonneg a s (r / s) hs.le hp.1 ha,
    CFC.rpow_rpow_of_exponent_nonneg b s (r / s) hs.le hp.1 hb,
    mul_div_cancel₀ r hs.ne'] at hcord
  exact hcord

end Cordes

end CStarAlgebra

namespace ContinuousLinearMap

section CordesHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Cordes' inequality for Hilbert-space operators**: for positive bounded operators
`A, B : H →L[ℂ] H` and `p ∈ [0, 1]`, `‖(A ^ p) ∘L (B ^ p)‖ ≤ ‖A ∘L B‖ ^ p`. -/
theorem norm_rpow_comp_rpow_le {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ‖(A ^ p) ∘L (B ^ p)‖ ≤ ‖A ∘L B‖ ^ p := by
  rw [← mul_def, ← mul_def]
  exact CStarAlgebra.norm_rpow_mul_rpow_le hA hB hp

end CordesHilbert

section Witnesses

/-- Exponent-sharpness witness for Löwner–Heinz (`CFC.rpow_le_rpow`) on `EuclideanSpace ℂ (Fin 2)`:
there exist positive operators `0 ≤ A ≤ B` such that `¬ (A ^ (2 : ℝ) ≤ B ^ (2 : ℝ))`. -/
theorem exists_rpow_two_not_le_finTwo :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ A ∧ A ≤ B ∧ ¬ A ^ (2 : ℝ) ≤ B ^ (2 : ℝ) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let v : EuclideanSpace ℂ (Fin 2) := e₀ + e₁
  let w : EuclideanSpace ℂ (Fin 2) := e₀ - (2 : ℂ) • e₁
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ v v
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    A + InnerProductSpace.rankOne ℂ e₀ e₀
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, horth.1 0]; norm_num
  have he11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, horth.1 1]; norm_num
  have he01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have he10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have hv_norm_sq : ‖v‖ ^ 2 = 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, show v = e₀ + e₁ from rfl,
      inner_add_left, inner_add_right, inner_add_right, he00, he01, he10, he11]
    norm_num
  have hA0 : 0 ≤ A := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self v)
  have hAB : A ≤ B :=
    le_add_of_nonneg_right
      (nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀))
  have hB0 : 0 ≤ B := hA0.trans hAB
  have hvw : ⟪v, w⟫_ℂ = -1 := by
    simp only [v, w, inner_add_left, inner_sub_right, inner_smul_right, he00, he01, he10, he11]
    norm_num
  have he0w : ⟪e₀, w⟫_ℂ = 1 := by
    simp only [w, inner_sub_right, inner_smul_right, he00, he01]
    norm_num
  have hAw : A w = -v := by
    rw [show A = InnerProductSpace.rankOne ℂ v v from rfl, InnerProductSpace.rankOne_apply, hvw,
      neg_one_smul]
  have hBw : B w = -e₁ := by
    rw [show B = A + InnerProductSpace.rankOne ℂ e₀ e₀ from rfl, add_apply, hAw,
      InnerProductSpace.rankOne_apply, he0w, one_smul]
    change -(e₀ + e₁) + e₀ = -e₁
    abel
  refine ⟨A, B, hA0, hAB, fun hle ↦ ?_⟩
  rw [← show ((2 : ℕ) : ℝ) = 2 by norm_num, CFC.rpow_natCast A 2 hA0,
    CFC.rpow_natCast B 2 hB0] at hle
  have hpos := nonneg_iff_isPositive.mp (sub_nonneg.mpr hle)
  have hre := hpos.re_inner_nonneg_right w
  have hAsa : IsSelfAdjoint A := hA0.isSelfAdjoint
  have hBsa : IsSelfAdjoint B := hB0.isSelfAdjoint
  have hdiff_re : RCLike.re ⟪w, (B ^ 2 - A ^ 2) w⟫_ℂ = -1 := by
    rw [sub_apply, inner_sub_right, sq, sq, mul_def, mul_def, comp_apply, comp_apply]
    nth_rw 1 [← hBsa.adjoint_eq]
    nth_rw 1 [← hAsa.adjoint_eq]
    rw [adjoint_inner_right B w (B w), adjoint_inner_right A w (A w), map_sub,
      ← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ),
      hBw, hAw, norm_neg, norm_neg, horth.1 1, one_pow, hv_norm_sq]
    norm_num
  linarith

/-- Exponent-sharpness witness for Cordes' inequality on `EuclideanSpace ℂ (Fin 2)`:
there exist positive operators `0 ≤ A, B` such that
`‖A ∘L B‖ ^ (2 : ℝ) < ‖(A ^ (2 : ℝ)) ∘L (B ^ (2 : ℝ))‖`. -/
theorem exists_norm_rpow_two_comp_gt_finTwo :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ A ∧ 0 ≤ B ∧ ‖A ∘L B‖ ^ (2 : ℝ) < ‖(A ^ (2 : ℝ)) ∘L (B ^ (2 : ℝ))‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let v : EuclideanSpace ℂ (Fin 2) := e₀ + e₁
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ v v
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, horth.1 0]; norm_num
  have he11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, horth.1 1]; norm_num
  have he01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have he10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have he0v : ⟪e₀, v⟫_ℂ = 1 := by
    rw [show v = e₀ + e₁ from rfl, inner_add_right, he00, he01, add_zero]
  have hvv : ⟪v, v⟫_ℂ = 2 := by
    simp only [v, inner_add_left, inner_add_right, he00, he01, he10, he11]; norm_num
  have hv_norm_sq : ‖v‖ ^ 2 = 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, hvv]; norm_num
  have hv_norm : ‖v‖ = √2 := by
    rw [← hv_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  have hA0 : 0 ≤ A := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hB0 : 0 ≤ B := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self v)
  have hA2 : A ^ (2 : ℝ) = A := by
    rw [← show ((2 : ℕ) : ℝ) = 2 by norm_num, CFC.rpow_natCast A 2 hA0, sq, mul_def]
    ext x
    rw [comp_apply, show A = InnerProductSpace.rankOne ℂ e₀ e₀ from rfl,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right, he00,
      mul_one]
  have hB2 : B ^ (2 : ℝ) = (2 : ℝ) • B := by
    rw [← show ((2 : ℕ) : ℝ) = 2 by norm_num, CFC.rpow_natCast B 2 hB0, sq, mul_def]
    ext x
    rw [comp_apply, show B = InnerProductSpace.rankOne ℂ v v from rfl,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right, hvv,
      smul_apply, InnerProductSpace.rankOne_apply, ← Complex.coe_smul, smul_smul,
      mul_comm ⟪v, x⟫_ℂ 2]
    rfl
  have hAB : A ∘L B = InnerProductSpace.rankOne ℂ e₀ v := by
    ext x
    rw [comp_apply, show A = InnerProductSpace.rankOne ℂ e₀ e₀ from rfl,
      show B = InnerProductSpace.rankOne ℂ v v from rfl,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, he0v, mul_one]
  have hAB_norm : ‖A ∘L B‖ = √2 := by
    rw [hAB, InnerProductSpace.norm_rankOne, horth.1 0, hv_norm, one_mul]
  have hLHS : ‖A ∘L B‖ ^ (2 : ℝ) = 2 := by
    rw [hAB_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt (by norm_num)]
  have hRHS : ‖(A ^ (2 : ℝ)) ∘L (B ^ (2 : ℝ))‖ = 2 * √2 := by
    rw [hA2, hB2, comp_smul, norm_smul, Real.norm_of_nonneg (by norm_num), hAB_norm]
  have hlt : (2 : ℝ) < 2 * √2 := by
    have h1 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  exact ⟨A, B, hA0, hB0, by rw [hLHS, hRHS]; exact hlt⟩

end Witnesses

end ContinuousLinearMap
