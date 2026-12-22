module

public import PaperLib.Analysis.SturmLiouville.NeumannBessel

import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Remainder Estimates and Uniform Convergence for NSBF Expansions

Horizontal-strip remainder estimates, $\mathrm{Re}\,\rho$-independent real-axis truncation bounds,
and horizontal-strip / compact uniform convergence for the Neumann series of spherical Bessel
functions (NSBF) approximations $\varphi_N$, $S_N$, $\varphi'_N$, $S'_N$, and $T_N$ of regular
Sturm–Liouville equations $-y'' + q(x) y = \rho^2 y$ with real-valued $q \in L^2(0, L)$, proved
under standard Lean axioms.

## Main declarations

* `SturmLiouville.norm_phiSol_sub_nsbfPhiPartial_le`,
  `SturmLiouville.norm_sinSol_sub_nsbfSinPartial_le`,
  `SturmLiouville.norm_mul_sinSol_sub_nsbfSinPartial_le`,
  `SturmLiouville.norm_phiDeriv_sub_nsbfPhiDerivPartial_le`,
  `SturmLiouville.norm_sinDeriv_sub_nsbfSinDerivPartial_le`,
  `SturmLiouville.norm_mul_sinDeriv_sub_nsbfSinDerivPartial_le`,
  `SturmLiouville.norm_termSol_sub_nsbfTermPartial_le`,
  `SturmLiouville.norm_mul_termSol_sub_nsbfTermPartial_le`: explicit horizontal-strip truncation
  remainder bounds via Legendre–Bessel tails.
* `SturmLiouville.tendstoUniformlyOn_strip_nsbfPhiPartial`,
  `SturmLiouville.tendstoUniformlyOn_isCompact_nsbfPhiPartial`,
  `SturmLiouville.tendstoUniformlyOn_strip_nsbfSinPartial`,
  `SturmLiouville.tendstoUniformlyOn_isCompact_nsbfSinPartial`,
  `SturmLiouville.tendstoUniformlyOn_strip_nsbfPhiDerivPartial`,
  `SturmLiouville.tendstoUniformlyOn_isCompact_nsbfPhiDerivPartial`,
  `SturmLiouville.tendstoUniformlyOn_strip_nsbfSinDerivPartial`,
  `SturmLiouville.tendstoUniformlyOn_isCompact_nsbfSinDerivPartial`,
  `SturmLiouville.tendstoUniformlyOn_strip_nsbfTermPartial`,
  `SturmLiouville.tendstoUniformlyOn_isCompact_nsbfTermPartial`: uniform convergence on horizontal
  strips $|\mathrm{Im}\,\rho| \le B$ and compact subsets of $\mathbb{C}$.
* `SturmLiouville.exists_nsbfPhi_real_remainder_bound`,
  `SturmLiouville.exists_nsbfPhi_real_remainder_strict_bound`,
  `SturmLiouville.exists_nsbfSin_real_remainder_bound`,
  `SturmLiouville.exists_nsbfSin_real_remainder_strict_bound`,
  `SturmLiouville.exists_nsbfTerm_real_remainder_bound`: $\mathrm{Re}\,\rho$-independent
  real-axis remainder estimates tending to $0$ as $N \to \infty$.

## References

* Sergei A. Avdonin, Kira V. Khmelnytskaya, Vladislav V. Kravchenko, *Recovery of a potential on
  a quantum star graph from Weyl's matrix*, arXiv:2210.15536 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace SturmLiouville

private lemma memLp_comp_mul_Ioo {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : MemLp f 2 (volume.restrict (Ioo (-x) x))) :
    MemLp (fun u ↦ f (x * u)) 2 (volume.restrict (Ioo (-1) 1)) := by
  have hpre : (fun u : ℝ ↦ x * u) ⁻¹' Ioo (-x) x = Ioo (-1) 1 := by
    ext u
    simp only [mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have hmap : Measure.map (fun u : ℝ ↦ x * u) volume = ENNReal.ofReal |x|⁻¹ • volume := by
    rw [Real.map_volume_mul_left hx.ne', abs_inv]
  have hmp : MeasurePreserving (fun u : ℝ ↦ x * u) (volume.restrict (Ioo (-1) 1))
      (ENNReal.ofReal |x|⁻¹ • volume.restrict (Ioo (-x) x)) := by
    refine ⟨measurable_const.mul measurable_id, ?_⟩
    nth_rw 1 [← hpre]
    rw [← Measure.restrict_map (by fun_prop : Measurable fun u ↦ x * u)
      measurableSet_Ioo, hmap, Measure.restrict_smul]
  exact (hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hmp

private lemma memLp_reflect_potential {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    MemLp (fun u : ℝ ↦ q (L - u)) 2 (volume.restrict (Ioo 0 L)) := by
  have hpre : (fun u : ℝ ↦ L - u) ⁻¹' Ioo 0 L = Ioo 0 L := by
    ext u; simp [mem_Ioo]
  have hmp : MeasurePreserving (fun u : ℝ ↦ L - u) (volume.restrict (Ioo 0 L))
      (volume.restrict (Ioo 0 L)) := by
    refine ⟨measurable_const.sub measurable_id, ?_⟩
    nth_rw 1 [← hpre]
    rw [← Measure.restrict_map (by fun_prop : Measurable fun u ↦ L - u)
      measurableSet_Ioo, (Measure.measurePreserving_sub_left volume L).map_eq]
  exact hq.comp_measurePreserving hmp

private lemma integral_cos_transmutation_eq {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (ρ : ℂ) :
    (∫ t in (-x)..x, (f t : ℂ) * cos (ρ * t)) =
      (x : ℂ) * ∫ u in (-1 : ℝ)..1, (f (x * u) : ℂ) * cos ((ρ * x) * u) := by
  have h := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ (f t : ℂ) * cos (ρ * t)) hx.ne' (a := (-1 : ℝ)) (b := 1)
  have hx1 : x * (-1 : ℝ) = -x := by ring
  have hx2 : x * (1 : ℝ) = x := mul_one x
  rw [hx1, hx2, Complex.real_smul] at h
  have hcongr : (∫ u in (-1 : ℝ)..1, (f (x * u) : ℂ) * cos (ρ * ((x * u : ℝ) : ℂ))) =
      ∫ u in (-1 : ℝ)..1, (f (x * u) : ℂ) * cos ((ρ * x) * u) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    push_cast; ring_nf
  rw [hcongr] at h
  rw [h, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hx.ne', Complex.ofReal_one, one_mul]

private lemma integral_sphericalBesselJ_zero_transmutation_eq {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (ρ : ℂ) :
    (∫ t in (-x)..x, (f t : ℂ) * ((t : ℂ) * sphericalBesselJ 0 (ρ * t))) =
      (x : ℂ) * ((x : ℂ) * ∫ u in (-1 : ℝ)..1,
        (f (x * u) : ℂ) * ((u : ℂ) * sphericalBesselJ 0 ((ρ * x) * u))) := by
  have h := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ (f t : ℂ) * ((t : ℂ) * sphericalBesselJ 0 (ρ * t)))
    hx.ne' (a := (-1 : ℝ)) (b := 1)
  have hx1 : x * (-1 : ℝ) = -x := by ring
  have hx2 : x * (1 : ℝ) = x := mul_one x
  rw [hx1, hx2, Complex.real_smul] at h
  have hcongr : (∫ u in (-1 : ℝ)..1,
        (f (x * u) : ℂ) * (((x * u : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((x * u : ℝ) : ℂ)))) =
      (x : ℂ) * ∫ u in (-1 : ℝ)..1,
        (f (x * u) : ℂ) * ((u : ℂ) * sphericalBesselJ 0 ((ρ * x) * u)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    push_cast; ring_nf
  rw [hcongr] at h
  rw [h, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hx.ne', Complex.ofReal_one, one_mul]

private lemma integral_sin_transmutation_eq {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (ρ : ℂ) :
    (∫ t in (-x)..x, (f t : ℂ) * sin (ρ * t)) =
      (x : ℂ) * ∫ u in (-1 : ℝ)..1, (f (x * u) : ℂ) * sin ((ρ * x) * u) := by
  have h := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ (f t : ℂ) * sin (ρ * t)) hx.ne' (a := (-1 : ℝ)) (b := 1)
  have hx1 : x * (-1 : ℝ) = -x := by ring
  have hx2 : x * (1 : ℝ) = x := mul_one x
  rw [hx1, hx2, Complex.real_smul] at h
  have hcongr : (∫ u in (-1 : ℝ)..1, (f (x * u) : ℂ) * sin (ρ * ((x * u : ℝ) : ℂ))) =
      ∫ u in (-1 : ℝ)..1, (f (x * u) : ℂ) * sin ((ρ * x) * u) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    push_cast; ring_nf
  rw [hcongr] at h
  rw [h, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hx.ne', Complex.ofReal_one, one_mul]

private lemma mul_nsbfSinPartial_eq (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) (x : ℝ) :
    ρ * nsbfSinPartial q N ρ x = sin (ρ * x) + ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x) := by
  rw [nsbfSinPartial_def, mul_add, ← mul_assoc ρ (x : ℂ) (sphericalBesselJ 0 _),
    show ρ * (x : ℂ) * sphericalBesselJ 0 (ρ * x) = sin (ρ * x) from
      mul_sphericalBesselJ_zero_eq_sin (ρ * x),
    ← mul_assoc ρ (x : ℂ), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc (ρ * (x : ℂ)) * ((-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) *
          dividedSphericalBesselJ (2 * n) (ρ * x))
      = (-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) *
          ((ρ * (x : ℂ)) * dividedSphericalBesselJ (2 * n) (ρ * x)) := by ring
    _ = (-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x) := by
        rw [mul_dividedSphericalBesselJ]

private lemma mul_nsbfSinDerivPartial_eq (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) (x : ℝ) :
    ρ * nsbfSinDerivPartial q N ρ x = ρ * cos (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) * sin (ρ * x) +
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * x) := by
  have hmul0 : (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) *
      (ρ * ((x : ℂ) * sphericalBesselJ 0 (ρ * x))) =
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) * sin (ρ * x) := by
    rw [show ρ * ((x : ℂ) * sphericalBesselJ 0 (ρ * x)) =
        (ρ * (x : ℂ)) * sphericalBesselJ 0 (ρ * x) by ring,
      mul_sphericalBesselJ_zero_eq_sin]
  rw [nsbfSinDerivPartial_def, mul_add, mul_add, mul_left_comm ρ _ ((x : ℂ) * _), hmul0,
    ← mul_assoc ρ (x : ℂ), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc (ρ * (x : ℂ)) * ((-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
          dividedSphericalBesselJ (2 * n) (ρ * x))
      = (-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
          ((ρ * (x : ℂ)) * dividedSphericalBesselJ (2 * n) (ρ * x)) := by ring
    _ = (-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * x) := by rw [mul_dividedSphericalBesselJ]

/-! ### Remainder estimates -/

/-- Horizontal-strip remainder bound for the NSBF approximation $\varphi_N(\rho, x)$. -/
theorem norm_phiSol_sub_nsbfPhiPartial_le {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (N : ℕ) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    ‖phiSol q ρ x - nsbfPhiPartial q N ρ x‖ ≤
      x * legendreEvenTail N (fun u ↦ povznerLevitanKernel q x (x * u)) *
        Real.sqrt 2 * Real.cosh (ρ * x).im := by
  let g : ℝ → ℝ := fun u ↦ povznerLevitanKernel q x (x * u)
  have hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)) :=
    memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanKernel_slice hL hq hx)
  have hdiff : phiSol q ρ x - nsbfPhiPartial q N ρ x =
      (x : ℂ) * ((∫ u in (-1 : ℝ)..1, (g u : ℂ) * cos ((ρ * x) * u)) -
        ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 1) *
          (legendreMoment g (2 * n) : ℂ) * sphericalBesselJ (2 * n) (ρ * x)) := by
    rw [phiSol_eq_transmutation hL hq ρ ⟨hx.1.le, hx.2⟩, nsbfPhiPartial_def,
      integral_cos_transmutation_eq hx.1 ρ, mul_sub, Finset.mul_sum]
    have hsum : (∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (nsbfPhiCoeff q n x : ℂ) * sphericalBesselJ (2 * n) (ρ * x)) =
        ∑ n ∈ Finset.range (N + 1), (x : ℂ) * ((-1 : ℂ) ^ n * (4 * (n : ℂ) + 1) *
          (legendreMoment g (2 * n) : ℂ) * sphericalBesselJ (2 * n) (ρ * x)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [nsbfPhiCoeff_def]; dsimp [g]; push_cast; ring
    rw [hsum]; ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
  calc x * ‖(∫ u in (-1 : ℝ)..1, (g u : ℂ) * cos ((ρ * x) * u)) -
          ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 1) *
            (legendreMoment g (2 * n) : ℂ) * sphericalBesselJ (2 * n) (ρ * x)‖
      ≤ x * (legendreEvenTail N g * Real.sqrt 2 * Real.cosh (ρ * x).im) :=
        mul_le_mul_of_nonneg_left (norm_integral_cos_sub_sum_le N hg (ρ * x)) hx.1.le
    _ = x * legendreEvenTail N g * Real.sqrt 2 * Real.cosh (ρ * x).im := by ring

/-- Horizontal-strip remainder bound for the NSBF approximation $S_N(\rho, x)$. -/
theorem norm_sinSol_sub_nsbfSinPartial_le {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (N : ℕ) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    ‖sinSol q ρ x - nsbfSinPartial q N ρ x‖ ≤
      x ^ 2 * legendreOddTail N (fun u ↦ povznerLevitanKernel q x (x * u)) *
        Real.sqrt 2 * Real.cosh (ρ * x).im := by
  let g : ℝ → ℝ := fun u ↦ povznerLevitanKernel q x (x * u)
  have hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)) :=
    memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanKernel_slice hL hq hx)
  have hdiff : sinSol q ρ x - nsbfSinPartial q N ρ x =
      ((x : ℂ) * (x : ℂ)) * ((∫ u in (-1 : ℝ)..1,
          (g u : ℂ) * ((u : ℂ) * sphericalBesselJ 0 ((ρ * x) * u))) -
        ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
          (legendreMoment g (2 * n + 1) : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x)) := by
    have hsum : (∑ n ∈ Finset.range (N + 1),
          (x : ℂ) * ((-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) *
            dividedSphericalBesselJ (2 * n) (ρ * x))) =
        (x : ℂ) * (x : ℂ) * ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
          (legendreMoment g (2 * n + 1) : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [nsbfSinCoeff_def]; dsimp [g]; push_cast; ring
    rw [sinSol_eq_transmutation hL hq ρ ⟨hx.1.le, hx.2⟩, nsbfSinPartial_def,
      integral_sphericalBesselJ_zero_transmutation_eq hx.1 ρ, Finset.mul_sum, hsum]
    ring
  rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
  calc x * x * ‖(∫ u in (-1 : ℝ)..1,
          (g u : ℂ) * ((u : ℂ) * sphericalBesselJ 0 ((ρ * x) * u))) -
        ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
          (legendreMoment g (2 * n + 1) : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x)‖
      ≤ x * x * (legendreOddTail N g * Real.sqrt 2 * Real.cosh (ρ * x).im) :=
        mul_le_mul_of_nonneg_left
          (norm_integral_sphericalBesselJ_zero_sub_sum_le N hg (ρ * x)) (mul_nonneg hx.1.le hx.1.le)
    _ = x ^ 2 * legendreOddTail N g * Real.sqrt 2 * Real.cosh (ρ * x).im := by ring

/-- Scaled horizontal-strip remainder bound for $\rho S_N(\rho, x)$, yielding uniform
$O(\|\rho\|^{-1})$ decay of $S(\rho, x) - S_N(\rho, x)$ along horizontal strips. -/
theorem norm_mul_sinSol_sub_nsbfSinPartial_le {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (N : ℕ) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    ‖ρ * (sinSol q ρ x - nsbfSinPartial q N ρ x)‖ ≤
      x * legendreOddTail N (fun u ↦ povznerLevitanKernel q x (x * u)) *
        Real.sqrt 2 * Real.cosh (ρ * x).im := by
  let g : ℝ → ℝ := fun u ↦ povznerLevitanKernel q x (x * u)
  have hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)) :=
    memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanKernel_slice hL hq hx)
  have hdiff : ρ * (sinSol q ρ x - nsbfSinPartial q N ρ x) =
      (x : ℂ) * ((∫ u in (-1 : ℝ)..1, (g u : ℂ) * sin ((ρ * x) * u)) -
        ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
          (legendreMoment g (2 * n + 1) : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x)) := by
    have hmul_int : ρ * ∫ t in (-x)..x,
        (povznerLevitanKernel q x t : ℂ) * ((t : ℂ) * sphericalBesselJ 0 (ρ * t)) =
        (x : ℂ) * ∫ u in (-1 : ℝ)..1, (g u : ℂ) * sin ((ρ * x) * u) := by
      rw [← intervalIntegral.integral_const_mul, ← integral_sin_transmutation_eq hx.1 ρ]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show ρ * ((povznerLevitanKernel q x t : ℂ) * ((t : ℂ) * sphericalBesselJ 0 (ρ * t))) =
        (povznerLevitanKernel q x t : ℂ) * ((ρ * (t : ℂ)) * sphericalBesselJ 0 (ρ * t)) by ring,
        mul_sphericalBesselJ_zero_eq_sin]
    rw [mul_sub, sinSol_eq_transmutation hL hq ρ ⟨hx.1.le, hx.2⟩, mul_add, ← mul_assoc,
      show ρ * (x : ℂ) * sphericalBesselJ 0 (ρ * x) = sin (ρ * x) from
        mul_sphericalBesselJ_zero_eq_sin (ρ * x),
      hmul_int, mul_nsbfSinPartial_eq, mul_sub, Finset.mul_sum]
    have hsum : (∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x)) =
        ∑ n ∈ Finset.range (N + 1), (x : ℂ) * ((-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
          (legendreMoment g (2 * n + 1) : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [nsbfSinCoeff_def]; dsimp [g]; push_cast; ring
    rw [hsum]; ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
  calc x * ‖(∫ u in (-1 : ℝ)..1, (g u : ℂ) * sin ((ρ * x) * u)) -
          ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
            (legendreMoment g (2 * n + 1) : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x)‖
      ≤ x * (legendreOddTail N g * Real.sqrt 2 * Real.cosh (ρ * x).im) :=
        mul_le_mul_of_nonneg_left (norm_integral_sin_sub_sum_le N hg (ρ * x)) hx.1.le
    _ = x * legendreOddTail N g * Real.sqrt 2 * Real.cosh (ρ * x).im := by ring

/-- Horizontal-strip remainder bound for the NSBF derivative approximation
$\varphi'_N(\rho, x)$. -/
theorem norm_phiDeriv_sub_nsbfPhiDerivPartial_le {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (N : ℕ) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    ‖phiDeriv q ρ x - nsbfPhiDerivPartial q N ρ x‖ ≤
      x * legendreEvenTail N (fun u ↦ povznerLevitanDerivKernel q x (x * u)) *
        Real.sqrt 2 * Real.cosh (ρ * x).im := by
  let g : ℝ → ℝ := fun u ↦ povznerLevitanDerivKernel q x (x * u)
  have hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)) :=
    memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanDerivKernel_slice hL hq hx)
  have hdiff : phiDeriv q ρ x - nsbfPhiDerivPartial q N ρ x =
      (x : ℂ) * ((∫ u in (-1 : ℝ)..1, (g u : ℂ) * cos ((ρ * x) * u)) -
        ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 1) *
          (legendreMoment g (2 * n) : ℂ) * sphericalBesselJ (2 * n) (ρ * x)) := by
    rw [phiDeriv_eq_transmutation hL hq ρ ⟨hx.1.le, hx.2⟩, nsbfPhiDerivPartial_def,
      integral_cos_transmutation_eq hx.1 ρ, mul_sub, Finset.mul_sum]
    have hsum : (∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (nsbfPhiDerivCoeff q n x : ℂ) * sphericalBesselJ (2 * n) (ρ * x)) =
        ∑ n ∈ Finset.range (N + 1), (x : ℂ) * ((-1 : ℂ) ^ n * (4 * (n : ℂ) + 1) *
          (legendreMoment g (2 * n) : ℂ) * sphericalBesselJ (2 * n) (ρ * x)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [nsbfPhiDerivCoeff_def]; dsimp [g]; push_cast; ring
    rw [hsum]; ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
  calc x * ‖(∫ u in (-1 : ℝ)..1, (g u : ℂ) * cos ((ρ * x) * u)) -
          ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 1) *
            (legendreMoment g (2 * n) : ℂ) * sphericalBesselJ (2 * n) (ρ * x)‖
      ≤ x * (legendreEvenTail N g * Real.sqrt 2 * Real.cosh (ρ * x).im) :=
        mul_le_mul_of_nonneg_left (norm_integral_cos_sub_sum_le N hg (ρ * x)) hx.1.le
    _ = x * legendreEvenTail N g * Real.sqrt 2 * Real.cosh (ρ * x).im := by ring

/-- Horizontal-strip remainder bound for the NSBF derivative approximation $S'_N(\rho, x)$. -/
theorem norm_sinDeriv_sub_nsbfSinDerivPartial_le {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (N : ℕ) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    ‖sinDeriv q ρ x - nsbfSinDerivPartial q N ρ x‖ ≤
      x ^ 2 * legendreOddTail N (fun u ↦ povznerLevitanDerivKernel q x (x * u)) *
        Real.sqrt 2 * Real.cosh (ρ * x).im := by
  let g : ℝ → ℝ := fun u ↦ povznerLevitanDerivKernel q x (x * u)
  have hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)) :=
    memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanDerivKernel_slice hL hq hx)
  have hdiff : sinDeriv q ρ x - nsbfSinDerivPartial q N ρ x =
      ((x : ℂ) * (x : ℂ)) * ((∫ u in (-1 : ℝ)..1,
          (g u : ℂ) * ((u : ℂ) * sphericalBesselJ 0 ((ρ * x) * u))) -
        ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
          (legendreMoment g (2 * n + 1) : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x)) := by
    have hsum : (∑ n ∈ Finset.range (N + 1),
          (x : ℂ) * ((-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
            dividedSphericalBesselJ (2 * n) (ρ * x))) =
        (x : ℂ) * (x : ℂ) * ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
          (legendreMoment g (2 * n + 1) : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [nsbfSinDerivCoeff_def]; dsimp [g]; push_cast; ring
    rw [sinDeriv_eq_transmutation hL hq ρ ⟨hx.1.le, hx.2⟩, nsbfSinDerivPartial_def,
      integral_sphericalBesselJ_zero_transmutation_eq hx.1 ρ, Finset.mul_sum, hsum]
    ring
  rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
  calc x * x * ‖(∫ u in (-1 : ℝ)..1,
          (g u : ℂ) * ((u : ℂ) * sphericalBesselJ 0 ((ρ * x) * u))) -
        ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
          (legendreMoment g (2 * n + 1) : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x)‖
      ≤ x * x * (legendreOddTail N g * Real.sqrt 2 * Real.cosh (ρ * x).im) :=
        mul_le_mul_of_nonneg_left
          (norm_integral_sphericalBesselJ_zero_sub_sum_le N hg (ρ * x)) (mul_nonneg hx.1.le hx.1.le)
    _ = x ^ 2 * legendreOddTail N g * Real.sqrt 2 * Real.cosh (ρ * x).im := by ring

/-- Scaled horizontal-strip remainder bound for $\rho S'_N(\rho, x)$. -/
theorem norm_mul_sinDeriv_sub_nsbfSinDerivPartial_le {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (N : ℕ) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    ‖ρ * (sinDeriv q ρ x - nsbfSinDerivPartial q N ρ x)‖ ≤
      x * legendreOddTail N (fun u ↦ povznerLevitanDerivKernel q x (x * u)) *
        Real.sqrt 2 * Real.cosh (ρ * x).im := by
  let g : ℝ → ℝ := fun u ↦ povznerLevitanDerivKernel q x (x * u)
  have hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)) :=
    memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanDerivKernel_slice hL hq hx)
  have hdiff : ρ * (sinDeriv q ρ x - nsbfSinDerivPartial q N ρ x) =
      (x : ℂ) * ((∫ u in (-1 : ℝ)..1, (g u : ℂ) * sin ((ρ * x) * u)) -
        ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
          (legendreMoment g (2 * n + 1) : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x)) := by
    have hmul_int : ρ * ∫ t in (-x)..x,
        (povznerLevitanDerivKernel q x t : ℂ) * ((t : ℂ) * sphericalBesselJ 0 (ρ * t)) =
        (x : ℂ) * ∫ u in (-1 : ℝ)..1, (g u : ℂ) * sin ((ρ * x) * u) := by
      rw [← intervalIntegral.integral_const_mul, ← integral_sin_transmutation_eq hx.1 ρ]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show ρ * ((povznerLevitanDerivKernel q x t : ℂ) *
            ((t : ℂ) * sphericalBesselJ 0 (ρ * t))) =
          (povznerLevitanDerivKernel q x t : ℂ) *
            ((ρ * (t : ℂ)) * sphericalBesselJ 0 (ρ * t)) by ring,
        mul_sphericalBesselJ_zero_eq_sin]
    have hmul_q : ρ * ((((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) *
        ((x : ℂ) * sphericalBesselJ 0 (ρ * x))) =
        (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) * sin (ρ * x) := by
      rw [show ρ * ((((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) *
            ((x : ℂ) * sphericalBesselJ 0 (ρ * x))) =
          (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) *
            ((ρ * (x : ℂ)) * sphericalBesselJ 0 (ρ * x)) by ring,
        mul_sphericalBesselJ_zero_eq_sin]
    rw [mul_sub, sinDeriv_eq_transmutation hL hq ρ ⟨hx.1.le, hx.2⟩, mul_add, mul_add, hmul_q,
      hmul_int, mul_nsbfSinDerivPartial_eq, mul_sub, Finset.mul_sum]
    have hsum : (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * x)) =
        ∑ n ∈ Finset.range (N + 1), (x : ℂ) * ((-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
          (legendreMoment g (2 * n + 1) : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [nsbfSinDerivCoeff_def]; dsimp [g]; push_cast; ring
    rw [hsum]; ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
  calc x * ‖(∫ u in (-1 : ℝ)..1, (g u : ℂ) * sin ((ρ * x) * u)) -
          ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
            (legendreMoment g (2 * n + 1) : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x)‖
      ≤ x * (legendreOddTail N g * Real.sqrt 2 * Real.cosh (ρ * x).im) :=
        mul_le_mul_of_nonneg_left (norm_integral_sin_sub_sum_le N hg (ρ * x)) hx.1.le
    _ = x * legendreOddTail N g * Real.sqrt 2 * Real.cosh (ρ * x).im := by ring

/-- Horizontal-strip remainder bound for the right-endpoint NSBF approximation
$T_N(\rho, x)$ on $x \in [0, L)$. -/
theorem norm_termSol_sub_nsbfTermPartial_le {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (N : ℕ) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ico 0 L) :
    ‖termSol q L ρ x - nsbfTermPartial q L N ρ x‖ ≤
      (L - x) ^ 2 * legendreOddTail N (fun u ↦
          povznerLevitanKernel (fun v ↦ q (L - v)) (L - x) ((L - x) * u)) *
        Real.sqrt 2 * Real.cosh (ρ * (L - x)).im := by
  have hx' : L - x ∈ Ioc 0 L := ⟨sub_pos.mpr hx.2, sub_le_self L hx.1⟩
  have hsub : termSol q L ρ x - nsbfTermPartial q L N ρ x =
      -(sinSol (fun u ↦ q (L - u)) ρ (L - x) -
        nsbfSinPartial (fun u ↦ q (L - u)) N ρ (L - x)) := by
    rw [termSol_def, nsbfTermPartial_eq_neg_nsbfSinPartial]; ring
  rw [hsub, norm_neg]
  simpa only [← Complex.ofReal_sub] using
    norm_sinSol_sub_nsbfSinPartial_le hL (memLp_reflect_potential hq) N ρ hx'

/-- Scaled horizontal-strip remainder bound for $\rho T_N(\rho, x)$ on $x \in [0, L)$. -/
theorem norm_mul_termSol_sub_nsbfTermPartial_le {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (N : ℕ) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ico 0 L) :
    ‖ρ * (termSol q L ρ x - nsbfTermPartial q L N ρ x)‖ ≤
      (L - x) * legendreOddTail N (fun u ↦
          povznerLevitanKernel (fun v ↦ q (L - v)) (L - x) ((L - x) * u)) *
        Real.sqrt 2 * Real.cosh (ρ * (L - x)).im := by
  have hx' : L - x ∈ Ioc 0 L := ⟨sub_pos.mpr hx.2, sub_le_self L hx.1⟩
  have hsub : ρ * (termSol q L ρ x - nsbfTermPartial q L N ρ x) =
      -(ρ * (sinSol (fun u ↦ q (L - u)) ρ (L - x) -
        nsbfSinPartial (fun u ↦ q (L - u)) N ρ (L - x))) := by
    rw [termSol_def, nsbfTermPartial_eq_neg_nsbfSinPartial]; ring
  rw [hsub, norm_neg]
  simpa only [← Complex.ofReal_sub] using
    norm_mul_sinSol_sub_nsbfSinPartial_le hL (memLp_reflect_potential hq) N ρ hx'

/-! ### Horizontal-strip and compact uniform convergence -/

private lemma cosh_im_mul_le_cosh_of_abs_le {ρ : ℂ} {x B : ℝ} (hx : 0 < x) (hB : |ρ.im| ≤ B) :
    Real.cosh (ρ * x).im ≤ Real.cosh (B * x) := by
  have him : (ρ * (x : ℂ)).im = ρ.im * x := by simp
  rw [him, ← Real.cosh_abs (ρ.im * x), ← Real.cosh_abs (B * x), abs_mul, abs_of_pos hx]
  have h1 : |ρ.im| * x ≤ |B| * x :=
    mul_le_mul_of_nonneg_right (hB.trans (le_abs_self B)) hx.le
  rw [abs_mul, abs_of_pos hx]
  have h0 : 0 ≤ (Real.exp (|B| * x) - Real.exp (|ρ.im| * x)) *
      (1 - Real.exp (-(|ρ.im| * x + |B| * x))) :=
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h1))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hexp (y : ℝ) : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : (Real.exp (|B| * x) - Real.exp (|ρ.im| * x)) *
      (1 - Real.exp (-(|ρ.im| * x + |B| * x))) =
      (Real.exp (|B| * x) + Real.exp (-(|B| * x))) -
        (Real.exp (|ρ.im| * x) + Real.exp (-(|ρ.im| * x))) := by
    rw [neg_add, Real.exp_add]
    linear_combination -Real.exp (-(|ρ.im| * x)) * hexp (|B| * x) +
      Real.exp (-(|B| * x)) * hexp (|ρ.im| * x)
  rw [Real.cosh_eq, Real.cosh_eq]
  linarith

private lemma tendstoUniformlyOn_strip_of_tail_bound {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    {tail : ℕ → ℝ} {c x : ℝ} (hx : 0 < x) (hc : 0 ≤ c)
    (htend : Tendsto tail atTop (nhds 0)) (htail_nn : ∀ N, 0 ≤ tail N)
    (hbd : ∀ N ρ, ‖f ρ - F N ρ‖ ≤ c * tail N * Real.sqrt 2 * Real.cosh (ρ * x).im) (B : ℝ) :
    TendstoUniformlyOn F f atTop {ρ : ℂ | |ρ.im| ≤ B} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set K : ℝ := c * Real.sqrt 2 * Real.cosh (B * x)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (by simpa only [zero_mul] using htend.mul_const K) ε hε
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN ρ hρ ↦ ?_⟩
  have hε0 := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (htail_nn N) hK)] at hε0
  rw [Complex.dist_eq]
  have hcosh := cosh_im_mul_le_cosh_of_abs_le hx hρ
  have h1 : c * tail N * Real.sqrt 2 * Real.cosh (ρ * x).im ≤ tail N * K := by
    calc c * tail N * Real.sqrt 2 * Real.cosh (ρ * x).im
        = tail N * (c * Real.sqrt 2 * Real.cosh (ρ * x).im) := by ring
      _ ≤ tail N * K :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcosh (by positivity)) (htail_nn N)
  exact ((hbd N ρ).trans h1).trans_lt hε0

private lemma tendstoUniformlyOn_isCompact_of_strip {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hstrip : ∀ B : ℝ, TendstoUniformlyOn F f atTop {ρ : ℂ | |ρ.im| ≤ B})
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn F f atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [TendstoUniformlyOn]
  obtain ⟨ρ₀, _, hρ₀⟩ := hK.exists_isMaxOn hne Complex.continuous_im.abs.continuousOn
  exact (hstrip |ρ₀.im|).mono fun ρ hρ ↦ hρ₀ hρ

/-- Uniform convergence on horizontal strips
$\{\rho \in \mathbb{C} : |\mathrm{Im}\,\rho| \le B\}$ of
$\varphi_N(\rho, x) \to \varphi(\rho, x)$. -/
theorem tendstoUniformlyOn_strip_nsbfPhiPartial {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) (B : ℝ) :
    TendstoUniformlyOn (fun N ρ ↦ nsbfPhiPartial q N ρ x) (fun ρ ↦ phiSol q ρ x)
      atTop {ρ : ℂ | |ρ.im| ≤ B} :=
  tendstoUniformlyOn_strip_of_tail_bound hx.1 hx.1.le
    (tendsto_legendreEvenTail (memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanKernel_slice hL hq hx)))
    (fun N ↦ legendreEvenTail_nonneg N _)
    (fun N ρ ↦ norm_phiSol_sub_nsbfPhiPartial_le hL hq N ρ hx) B

/-- Uniform convergence on compact subsets of $\mathbb{C}$ of
$\varphi_N(\rho, x) \to \varphi(\rho, x)$. -/
theorem tendstoUniformlyOn_isCompact_nsbfPhiPartial {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N ρ ↦ nsbfPhiPartial q N ρ x) (fun ρ ↦ phiSol q ρ x) atTop K :=
  tendstoUniformlyOn_isCompact_of_strip (tendstoUniformlyOn_strip_nsbfPhiPartial hL hq hx) hK

/-- Uniform convergence on horizontal strips
$\{\rho \in \mathbb{C} : |\mathrm{Im}\,\rho| \le B\}$ of $S_N(\rho, x) \to S(\rho, x)$. -/
theorem tendstoUniformlyOn_strip_nsbfSinPartial {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) (B : ℝ) :
    TendstoUniformlyOn (fun N ρ ↦ nsbfSinPartial q N ρ x) (fun ρ ↦ sinSol q ρ x)
      atTop {ρ : ℂ | |ρ.im| ≤ B} :=
  tendstoUniformlyOn_strip_of_tail_bound hx.1 (sq_nonneg x)
    (tendsto_legendreOddTail (memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanKernel_slice hL hq hx)))
    (fun N ↦ legendreOddTail_nonneg N _)
    (fun N ρ ↦ norm_sinSol_sub_nsbfSinPartial_le hL hq N ρ hx) B

/-- Uniform convergence on compact subsets of $\mathbb{C}$ of
$S_N(\rho, x) \to S(\rho, x)$. -/
theorem tendstoUniformlyOn_isCompact_nsbfSinPartial {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N ρ ↦ nsbfSinPartial q N ρ x) (fun ρ ↦ sinSol q ρ x) atTop K :=
  tendstoUniformlyOn_isCompact_of_strip (tendstoUniformlyOn_strip_nsbfSinPartial hL hq hx) hK

/-- Uniform convergence on horizontal strips
$\{\rho \in \mathbb{C} : |\mathrm{Im}\,\rho| \le B\}$ of
$\varphi'_N(\rho, x) \to \varphi'(\rho, x)$. -/
theorem tendstoUniformlyOn_strip_nsbfPhiDerivPartial {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) (B : ℝ) :
    TendstoUniformlyOn (fun N ρ ↦ nsbfPhiDerivPartial q N ρ x) (fun ρ ↦ phiDeriv q ρ x)
      atTop {ρ : ℂ | |ρ.im| ≤ B} :=
  tendstoUniformlyOn_strip_of_tail_bound hx.1 hx.1.le
    (tendsto_legendreEvenTail
      (memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanDerivKernel_slice hL hq hx)))
    (fun N ↦ legendreEvenTail_nonneg N _)
    (fun N ρ ↦ norm_phiDeriv_sub_nsbfPhiDerivPartial_le hL hq N ρ hx) B

/-- Uniform convergence on compact subsets of $\mathbb{C}$ of
$\varphi'_N(\rho, x) \to \varphi'(\rho, x)$. -/
theorem tendstoUniformlyOn_isCompact_nsbfPhiDerivPartial {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N ρ ↦ nsbfPhiDerivPartial q N ρ x)
      (fun ρ ↦ phiDeriv q ρ x) atTop K :=
  tendstoUniformlyOn_isCompact_of_strip (tendstoUniformlyOn_strip_nsbfPhiDerivPartial hL hq hx) hK

/-- Uniform convergence on horizontal strips
$\{\rho \in \mathbb{C} : |\mathrm{Im}\,\rho| \le B\}$ of $S'_N(\rho, x) \to S'(\rho, x)$. -/
theorem tendstoUniformlyOn_strip_nsbfSinDerivPartial {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) (B : ℝ) :
    TendstoUniformlyOn (fun N ρ ↦ nsbfSinDerivPartial q N ρ x) (fun ρ ↦ sinDeriv q ρ x)
      atTop {ρ : ℂ | |ρ.im| ≤ B} :=
  tendstoUniformlyOn_strip_of_tail_bound hx.1 (sq_nonneg x)
    (tendsto_legendreOddTail
      (memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanDerivKernel_slice hL hq hx)))
    (fun N ↦ legendreOddTail_nonneg N _)
    (fun N ρ ↦ norm_sinDeriv_sub_nsbfSinDerivPartial_le hL hq N ρ hx) B

/-- Uniform convergence on compact subsets of $\mathbb{C}$ of
$S'_N(\rho, x) \to S'(\rho, x)$. -/
theorem tendstoUniformlyOn_isCompact_nsbfSinDerivPartial {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N ρ ↦ nsbfSinDerivPartial q N ρ x)
      (fun ρ ↦ sinDeriv q ρ x) atTop K :=
  tendstoUniformlyOn_isCompact_of_strip (tendstoUniformlyOn_strip_nsbfSinDerivPartial hL hq hx) hK

/-- Uniform convergence on horizontal strips
$\{\rho \in \mathbb{C} : |\mathrm{Im}\,\rho| \le B\}$ of $T_N(\rho, x) \to T(\rho, x)$. -/
theorem tendstoUniformlyOn_strip_nsbfTermPartial {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ico 0 L) (B : ℝ) :
    TendstoUniformlyOn (fun N ρ ↦ nsbfTermPartial q L N ρ x) (fun ρ ↦ termSol q L ρ x)
      atTop {ρ : ℂ | |ρ.im| ≤ B} := by
  have hx' : L - x ∈ Ioc 0 L := ⟨sub_pos.mpr hx.2, sub_le_self L hx.1⟩
  refine tendstoUniformlyOn_strip_of_tail_bound hx'.1 (sq_nonneg (L - x))
    (tendsto_legendreOddTail (memLp_comp_mul_Ioo hx'.1
      (memLp_povznerLevitanKernel_slice hL (memLp_reflect_potential hq) hx')))
    (fun N ↦ legendreOddTail_nonneg N _) (fun N ρ ↦ ?_) B
  simpa only [Complex.ofReal_sub] using norm_termSol_sub_nsbfTermPartial_le hL hq N ρ hx

/-- Uniform convergence on compact subsets of $\mathbb{C}$ of
$T_N(\rho, x) \to T(\rho, x)$. -/
theorem tendstoUniformlyOn_isCompact_nsbfTermPartial {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ico 0 L)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N ρ ↦ nsbfTermPartial q L N ρ x) (fun ρ ↦ termSol q L ρ x)
      atTop K :=
  tendstoUniformlyOn_isCompact_of_strip (tendstoUniformlyOn_strip_nsbfTermPartial hL hq hx) hK

/-! ### $\mathrm{Re}\,\rho$-independent real-axis remainder bounds -/

/-- $\mathrm{Re}\,\rho$-independent real-axis remainder bound for $\varphi_N(\rho, x)$:
there exists $\varepsilon_N \to 0$ such that
$\|\varphi(\rho, x) - \varphi_N(\rho, x)\| \le \varepsilon_N$ for all $\rho \in \mathbb{R}$. -/
theorem exists_nsbfPhi_real_remainder_bound {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      ∀ (N : ℕ) (ρ : ℝ), ‖phiSol q (ρ : ℂ) x - nsbfPhiPartial q N (ρ : ℂ) x‖ ≤ ε N := by
  let g : ℝ → ℝ := fun u ↦ povznerLevitanKernel q x (x * u)
  have hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)) :=
    memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanKernel_slice hL hq hx)
  refine ⟨fun N ↦ x * legendreEvenTail N g * Real.sqrt 2, ?_, fun N ρ ↦ ?_⟩
  · simpa using ((tendsto_legendreEvenTail hg).const_mul x).mul_const (Real.sqrt 2)
  · have h := norm_phiSol_sub_nsbfPhiPartial_le hL hq N (ρ : ℂ) hx
    have him : ((ρ : ℂ) * (x : ℂ)).im = 0 := by simp
    rw [him, Real.cosh_zero, mul_one] at h
    exact h

/-- Strict positive $\mathrm{Re}\,\rho$-independent real-axis remainder bound for
$\varphi_N(\rho, x)$: there exists $\varepsilon_N > 0$ with $\varepsilon_N \to 0$ such that
$\|\varphi(\rho, x) - \varphi_N(\rho, x)\| < \varepsilon_N$ for all $\rho \in \mathbb{R}$. -/
theorem exists_nsbfPhi_real_remainder_strict_bound {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    ∃ ε : ℕ → ℝ, (∀ N : ℕ, 0 < ε N) ∧ Tendsto ε atTop (nhds 0) ∧
      ∀ (N : ℕ) (ρ : ℝ), ‖phiSol q (ρ : ℂ) x - nsbfPhiPartial q N (ρ : ℂ) x‖ < ε N := by
  obtain ⟨ε₀, hε₀_tend, hε₀_le⟩ := exists_nsbfPhi_real_remainder_bound hL hq hx
  refine ⟨fun N ↦ ε₀ N + 1 / ((N : ℝ) + 1), fun N ↦ ?_, ?_, fun N ρ ↦ ?_⟩
  · have h0 : 0 ≤ ε₀ N := (norm_nonneg _).trans (hε₀_le N 0)
    have h1 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    linarith
  · simpa only [add_zero] using hε₀_tend.add tendsto_one_div_add_atTop_nhds_zero_nat
  · have h1 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    exact (hε₀_le N ρ).trans_lt (lt_add_of_pos_right _ h1)

/-- $\mathrm{Re}\,\rho$-independent real-axis remainder bound for $S_N(\rho, x)$:
there exists $\varepsilon_N \to 0$ such that
$\|S(\rho, x) - S_N(\rho, x)\| \le \varepsilon_N$ for all $\rho \in \mathbb{R}$. -/
theorem exists_nsbfSin_real_remainder_bound {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      ∀ (N : ℕ) (ρ : ℝ), ‖sinSol q (ρ : ℂ) x - nsbfSinPartial q N (ρ : ℂ) x‖ ≤ ε N := by
  let g : ℝ → ℝ := fun u ↦ povznerLevitanKernel q x (x * u)
  have hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)) :=
    memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanKernel_slice hL hq hx)
  refine ⟨fun N ↦ x ^ 2 * legendreOddTail N g * Real.sqrt 2, ?_, fun N ρ ↦ ?_⟩
  · simpa using ((tendsto_legendreOddTail hg).const_mul (x ^ 2)).mul_const (Real.sqrt 2)
  · have h := norm_sinSol_sub_nsbfSinPartial_le hL hq N (ρ : ℂ) hx
    have him : ((ρ : ℂ) * (x : ℂ)).im = 0 := by simp
    rw [him, Real.cosh_zero, mul_one] at h
    exact h

/-- Strict positive $\mathrm{Re}\,\rho$-independent real-axis remainder bound for $S_N(\rho, x)$:
there exists $\varepsilon_N > 0$ with $\varepsilon_N \to 0$ such that
$\|S(\rho, x) - S_N(\rho, x)\| < \varepsilon_N$ for all $\rho \in \mathbb{R}$. -/
theorem exists_nsbfSin_real_remainder_strict_bound {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    ∃ ε : ℕ → ℝ, (∀ N : ℕ, 0 < ε N) ∧ Tendsto ε atTop (nhds 0) ∧
      ∀ (N : ℕ) (ρ : ℝ), ‖sinSol q (ρ : ℂ) x - nsbfSinPartial q N (ρ : ℂ) x‖ < ε N := by
  obtain ⟨ε₀, hε₀_tend, hε₀_le⟩ := exists_nsbfSin_real_remainder_bound hL hq hx
  refine ⟨fun N ↦ ε₀ N + 1 / ((N : ℝ) + 1), fun N ↦ ?_, ?_, fun N ρ ↦ ?_⟩
  · have h0 : 0 ≤ ε₀ N := (norm_nonneg _).trans (hε₀_le N 0)
    have h1 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    linarith
  · simpa only [add_zero] using hε₀_tend.add tendsto_one_div_add_atTop_nhds_zero_nat
  · have h1 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    exact (hε₀_le N ρ).trans_lt (lt_add_of_pos_right _ h1)

/-- $\mathrm{Re}\,\rho$-independent real-axis remainder bound for $T_N(\rho, x)$ on
$x \in [0, L)$: there exists $\varepsilon_N \to 0$ such that
$\|T(\rho, x) - T_N(\rho, x)\| \le \varepsilon_N$ for all $\rho \in \mathbb{R}$. -/
theorem exists_nsbfTerm_real_remainder_bound {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ico 0 L) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      ∀ (N : ℕ) (ρ : ℝ), ‖termSol q L ρ x - nsbfTermPartial q L N ρ x‖ ≤ ε N := by
  have hx' : L - x ∈ Ioc 0 L := ⟨sub_pos.mpr hx.2, sub_le_self L hx.1⟩
  let g : ℝ → ℝ := fun u ↦ povznerLevitanKernel (fun v ↦ q (L - v)) (L - x) ((L - x) * u)
  have hg : MemLp g 2 (volume.restrict (Ioo (-1) 1)) :=
    memLp_comp_mul_Ioo hx'.1
      (memLp_povznerLevitanKernel_slice hL (memLp_reflect_potential hq) hx')
  refine ⟨fun N ↦ (L - x) ^ 2 * legendreOddTail N g * Real.sqrt 2, ?_, fun N ρ ↦ ?_⟩
  · simpa using ((tendsto_legendreOddTail hg).const_mul ((L - x) ^ 2)).mul_const (Real.sqrt 2)
  · have h := norm_termSol_sub_nsbfTermPartial_le hL hq N (ρ : ℂ) hx
    have him : ((ρ : ℂ) * ((L : ℂ) - (x : ℂ))).im = 0 := by
      rw [← Complex.ofReal_sub]; simp
    rw [him, Real.cosh_zero, mul_one] at h
    exact h

end SturmLiouville

end
