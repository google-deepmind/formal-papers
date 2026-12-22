module

public import PaperLib.MeasureTheory.Integral.OrthantSpherical.Coords
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Positive-Orthant Hyperspherical Change of Variables

This module re-exports the inductive positive-orthant hyperspherical parametrization from
`PaperLib.MeasureTheory.Integral.OrthantSpherical.Coords` and establishes the pushforward measure
identity and exact `ENNReal` (`lintegral`) and Bochner change-of-variables theorems on the open
positive orthant `(0, ∞)^{n+1}`, derived inductively from two-dimensional polar coordinates and
Fubini's theorem without evaluating an `N × N` Jacobian determinant.

## Main results

* `PaperLib.MeasureTheory.map_orthantSpherical_withDensity`: pushforward of Jacobian-weighted
  Lebesgue measure on `orthantSphericalDomain n` equals `volume.restrict (posOrthant (n + 1))`.
* `PaperLib.MeasureTheory.lintegral_posOrthant_eq_orthantSpherical`: exact `lintegral`
  change-of-variables formula for arbitrary `f : (Fin (n + 1) → ℝ) → ℝ≥0∞` without measurability
  hypotheses.
* `PaperLib.MeasureTheory.lintegral_posOrthant_eq_orthantSpherical_iter`: iterated `lintegral`
  formula over `r ∈ (0, ∞)` and `θ ∈ (0, π / 2)^n`.
* `PaperLib.MeasureTheory.integral_posOrthant_eq_orthantSpherical`: exact Bochner `integral`
  change of variables into any real normed space `E`.
* `PaperLib.MeasureTheory.integrableOn_posOrthant_iff_orthantSpherical`: exact `IntegrableOn`
  equivalence.

## References

* L. E. Blumenson, *A Derivation of n-Dimensional Spherical Coordinates*,
  Amer. Math. Monthly 67 (1960), 63–66, `doi:10.2307/2308932`.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Princeton University Press, 1971, `doi:10.1515/9781400883899`.
* H. Federer, *Geometric Measure Theory*, Springer-Verlag, 1996,
  `doi:10.1007/978-3-642-62010-2`.
* D. L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser, 2013,
  `doi:10.1007/978-1-4614-6956-8`.
* Tianyang He, Zhiwen Liu, Ting Yu, *The Weighted $\boldsymbol{L}^{\boldsymbol{p}}$ estimates
  for the fractional Hardy operator and a class of integral operators on the Heisenberg group*,
  arXiv:2607.10154 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal Real Topology
open Set Real MeasureTheory

namespace PaperLib.MeasureTheory

private lemma cos_pos_of_mem_angleBox' {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

private lemma sin_pos_of_mem_angleBox' {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_trans hθ.2 (half_lt_self Real.pi_pos))

/-! ### Two-Dimensional Positive-Quadrant Polar Change of Variables -/

private lemma polarCoord_symm_image_posQuad :
    polarCoord.symm '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)) =
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, polarCoord_symm_apply]
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨hr, hθ0, hθ1⟩, hxy⟩
    obtain ⟨hx, hy⟩ := Prod.mk.inj hxy
    exact ⟨hx ▸ mul_pos hr (cos_pos_of_mem_angleBox' ⟨hθ0, hθ1⟩),
      hy ▸ mul_pos hr (sin_pos_of_mem_angleBox' ⟨hθ0, hθ1⟩)⟩
  · rintro ⟨hx, hy⟩
    set r := Real.sqrt (x ^ 2 + y ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hdiv_lt : y / r < 1 := (div_lt_one hr).mpr <| by
      rw [← Real.sqrt_sq hy.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_left _ (sq_pos_of_pos hx))
    refine ⟨(r, Real.arcsin (y / r)),
      ⟨hr, Real.arcsin_pos.mpr (div_pos hy hr), Real.arcsin_lt_pi_div_two.mpr hdiv_lt⟩, ?_⟩
    apply Prod.ext
    · rw [Real.cos_arcsin]
      have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
      have hsub : 1 - (y / r) ^ 2 = (x / r) ^ 2 := by field_simp [hr.ne']; linarith
      rw [hsub, Real.sqrt_sq (div_nonneg hx.le hr.le)]; field_simp [hr.ne']
    · rw [Real.sin_arcsin (by linarith [div_pos hy hr]) hdiv_lt.le]; field_simp [hr.ne']

private lemma lintegral_posQuad_eq_polar (f : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), f q =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal p.1 * f (p.1 * Real.sin p.2, p.1 * Real.cos p.2) := by
  have hsub : Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ polarCoord.target := by
    intro ⟨r, θ⟩ ⟨hr, _, hθ1⟩
    exact ⟨hr, by linarith [Real.pi_pos], lt_trans hθ1 (half_lt_self Real.pi_pos)⟩
  have hpre : Prod.swap ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) =
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    ext ⟨a, b⟩; simp
  have hswap : ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), f q =
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), f (Prod.swap q) := by
    rw [Measure.volume_eq_prod]
    have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume))
      |>.setLIntegral_comp_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
        f (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
    rw [hpre] at h; exact h.symm
  rw [hswap, ← polarCoord_symm_image_posQuad,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (measurableSet_Ioi.prod measurableSet_Ioo)
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      (polarCoord.symm.injOn.mono hsub)]
  refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]; rfl

/-! ### Measure Pushforward and Change-of-Variables Theorems -/

private lemma continuous_finCons (n : ℕ) :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
  continuous_pi fun j ↦
    Fin.cases continuous_fst (fun k ↦ (continuous_apply k).comp continuous_snd) j

private lemma piFinSuccAbove_symm_eq_cons {n : ℕ} (a : ℝ) (y : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm (a, y) =
      Fin.cons (α := fun _ ↦ ℝ) a y := by
  ext j; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private lemma lintegral_pi_split {n : ℕ} {s0 : Set ℝ} {s1 : Set (Fin n → ℝ)}
    {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm ''
        (s0 ×ˢ s1), f x =
      ∫⁻ a in s0, ∫⁻ y in s1, f (Fin.cons a y) := by
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  rw [← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding f (e '' (s0 ×ˢ s1)),
    Set.preimage_image_eq _ e.injective, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hcons : (fun p : ℝ × (Fin n → ℝ) ↦ f (e p)) =
      fun p ↦ f (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
    funext fun ⟨a, y⟩ ↦ congrArg f (piFinSuccAbove_symm_eq_cons a y)
  rw [hcons]
  exact lintegral_prod (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2))
    (hf.comp (continuous_finCons n).measurable).aemeasurable

private lemma image_piFinSuccAbove_posOrthant (n : ℕ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) 0).symm ''
      (Set.Ioi (0 : ℝ) ×ˢ posOrthant (n + 1)) = posOrthant (n + 2) := by
  ext x; constructor
  · rintro ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩; intro j
    rw [piFinSuccAbove_symm_eq_cons]; exact Fin.cases ha hy j
  · intro hx; refine ⟨(x 0, Fin.tail x), ⟨hx 0, fun i ↦ hx i.succ⟩, ?_⟩
    rw [piFinSuccAbove_symm_eq_cons]; exact Fin.cons_self_tail x

private lemma image_piFinSuccAbove_angleBox (n : ℕ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm ''
      (Set.Ioo (0 : ℝ) (Real.pi / 2) ×ˢ orthantAngleBox n) = orthantAngleBox (n + 1) := by
  ext θ; constructor
  · rintro ⟨⟨a, φ⟩, ⟨ha, hφ⟩, rfl⟩; intro j
    rw [piFinSuccAbove_symm_eq_cons]; exact Fin.cases ha hφ j
  · intro hθ; refine ⟨(θ 0, Fin.tail θ), ⟨hθ 0, fun i ↦ hθ i.succ⟩, ?_⟩
    rw [piFinSuccAbove_symm_eq_cons]; exact Fin.cons_self_tail θ

private lemma lintegral_posQuad_step {n : ℕ} {f : (Fin (n + 2) → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (φ : Fin n → ℝ) :
    (∫⁻ x0 in Set.Ioi (0 : ℝ), ∫⁻ ρ in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (orthantSphericalJacobian n ρ φ) *
        f (Fin.cons x0 (orthantSpherical n ρ φ))) =
    ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ0 in Set.Ioo (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal (orthantSphericalJacobian (n + 1) r (Fin.cons θ0 φ)) *
        f (orthantSpherical (n + 1) r (Fin.cons θ0 φ)) := by
  have h1 : Measurable (fun q : ℝ × ℝ ↦
      ENNReal.ofReal (orthantSphericalJacobian n q.2 φ) *
        f (Fin.cons q.1 (orthantSpherical n q.2 φ))) :=
    (ENNReal.measurable_ofReal.comp ((continuous_orthantSphericalJacobian n).measurable.comp
      (measurable_snd.prodMk measurable_const))).mul <|
      hf.comp ((continuous_finCons (n + 1)).measurable.comp
        (measurable_fst.prodMk ((measurable_orthantSpherical n).comp
          (measurable_snd.prodMk measurable_const))))
  rw [← lintegral_prod _ h1.aemeasurable, Measure.prod_restrict, ← Measure.volume_eq_prod,
    lintegral_posQuad_eq_polar]
  have hcongr :
      (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal p.1 *
          (ENNReal.ofReal (orthantSphericalJacobian n (p.1 * Real.cos p.2) φ) *
            f (Fin.cons (p.1 * Real.sin p.2) (orthantSpherical n (p.1 * Real.cos p.2) φ)))) =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (orthantSphericalJacobian (n + 1) p.1 (Fin.cons p.2 φ)) *
          f (orthantSpherical (n + 1) p.1 (Fin.cons p.2 φ)) := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hp.1.le,
      show p.1 * orthantSphericalJacobian n (p.1 * Real.cos p.2) φ =
        orthantSphericalJacobian (n + 1) p.1 (Fin.cons p.2 φ) by
        rw [orthantSphericalJacobian_succ]; simp]
    simp [orthantSpherical_succ_eq]
  rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmap : Measurable (fun p : ℝ × ℝ ↦ (p.1, Fin.cons (α := fun _ ↦ ℝ) p.2 φ)) :=
    measurable_fst.prodMk ((continuous_finCons n).measurable.comp
      (measurable_snd.prodMk measurable_const))
  exact lintegral_prod _ ((ENNReal.measurable_ofReal.comp
    ((continuous_orthantSphericalJacobian (n + 1)).measurable.comp hmap)).mul
    (hf.comp ((measurable_orthantSpherical (n + 1)).comp hmap))).aemeasurable

private lemma lintegral_posOrthant_eq_orthantSpherical_aux :
    ∀ (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x in posOrthant (n + 1), f x =
        ∫⁻ p in orthantSphericalDomain n,
          ENNReal.ofReal (orthantSphericalJacobian n p.1 p.2) *
            f (orthantSpherical n p.1 p.2)
  | 0, f, hf => by
      have hfu := (volume_preserving_funUnique (Fin 1) ℝ).symm
      have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' posOrthant 1 =
          Set.Ioi (0 : ℝ) := by ext r; simp [mem_posOrthant]
      have h1 : ∫⁻ x in posOrthant 1, f x = ∫⁻ r in Set.Ioi (0 : ℝ), f (fun _ ↦ r) := by
        have h := hfu.setLIntegral_comp_preimage_emb
          (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding f (posOrthant 1)
        rw [hpre] at h; exact h.symm
      have hdom : orthantSphericalDomain 0 = Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin 0 → ℝ)) := by
        rw [orthantSphericalDomain_def, orthantAngleBox_zero]
      rw [h1, hdom, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hmeas : Measurable (fun p : ℝ × (Fin 0 → ℝ) ↦
          ENNReal.ofReal (orthantSphericalJacobian 0 p.1 p.2) * f (orthantSpherical 0 p.1 p.2)) :=
        (ENNReal.measurable_ofReal.comp (continuous_orthantSphericalJacobian 0).measurable).mul
          (hf.comp (measurable_orthantSpherical 0))
      rw [lintegral_prod _ hmeas.aemeasurable]
      have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        simpa [orthantAngleBox_zero] using volume_orthantAngleBox 0
      have hzero : ∀ r θ, orthantSpherical 0 r θ = fun _ ↦ r := fun r θ ↦ by
        ext j; exact orthantSpherical_zero_apply r θ j
      simp [hzero, orthantSphericalJacobian_zero, hvol]
  | n + 1, f, hf => by
      have hcons_fn : ∀ x0 : ℝ, Measurable (fun y : Fin (n + 1) → ℝ ↦ f (Fin.cons x0 y)) :=
        fun x0 ↦ hf.comp ((continuous_finCons (n + 1)).measurable.comp
          (measurable_const.prodMk measurable_id))
      rw [← image_piFinSuccAbove_posOrthant n, lintegral_pi_split hf]
      simp_rw [fun x0 ↦ lintegral_posOrthant_eq_orthantSpherical_aux n _ (hcons_fn x0)]
      have hinner : ∀ x0 : ℝ,
          (∫⁻ p in orthantSphericalDomain n,
            ENNReal.ofReal (orthantSphericalJacobian n p.1 p.2) *
              f (Fin.cons x0 (orthantSpherical n p.1 p.2))) =
          ∫⁻ φ in orthantAngleBox n, ∫⁻ ρ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (orthantSphericalJacobian n ρ φ) *
              f (Fin.cons x0 (orthantSpherical n ρ φ)) := by
        intro x0
        have hm : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
            ENNReal.ofReal (orthantSphericalJacobian n p.1 p.2) *
              f (Fin.cons x0 (orthantSpherical n p.1 p.2))) :=
          (ENNReal.measurable_ofReal.comp (continuous_orthantSphericalJacobian n).measurable).mul
            ((hcons_fn x0).comp (measurable_orthantSpherical n))
        rw [orthantSphericalDomain_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod _ hm.aemeasurable, lintegral_lintegral_swap hm.aemeasurable]
      simp_rw [hinner]
      have hswap1 : Measurable (fun q : ℝ × (Fin n → ℝ) ↦
          ∫⁻ ρ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (orthantSphericalJacobian n ρ q.2) *
              f (Fin.cons q.1 (orthantSpherical n ρ q.2))) :=
        Measurable.lintegral_prod_right' <|
          (ENNReal.measurable_ofReal.comp ((continuous_orthantSphericalJacobian n).measurable.comp
            (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).mul
            (hf.comp ((continuous_finCons (n + 1)).measurable.comp
              ((measurable_fst.comp measurable_fst).prodMk
                ((measurable_orthantSpherical n).comp
                  (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))))
      rw [lintegral_lintegral_swap hswap1.aemeasurable]
      simp_rw [fun φ ↦ lintegral_posQuad_step hf φ]
      have hswap2 : Measurable (fun q : (Fin n → ℝ) × ℝ ↦
          ∫⁻ θ0 in Set.Ioo (0 : ℝ) (Real.pi / 2),
            ENNReal.ofReal (orthantSphericalJacobian (n + 1) q.2 (Fin.cons θ0 q.1)) *
              f (orthantSpherical (n + 1) q.2 (Fin.cons θ0 q.1))) :=
        Measurable.lintegral_prod_right' <| by
          have hpair : Measurable (fun t : ((Fin n → ℝ) × ℝ) × ℝ ↦
              (t.1.2, Fin.cons (α := fun _ ↦ ℝ) t.2 t.1.1)) :=
            (measurable_snd.comp measurable_fst).prodMk
              ((continuous_finCons n).measurable.comp
                (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
          exact (ENNReal.measurable_ofReal.comp
            ((continuous_orthantSphericalJacobian (n + 1)).measurable.comp hpair)).mul
            (hf.comp ((measurable_orthantSpherical (n + 1)).comp hpair))
      rw [lintegral_lintegral_swap hswap2.aemeasurable]
      have hrecomb : ∀ r : ℝ,
          (∫⁻ φ in orthantAngleBox n, ∫⁻ θ0 in Set.Ioo (0 : ℝ) (Real.pi / 2),
            ENNReal.ofReal (orthantSphericalJacobian (n + 1) r (Fin.cons θ0 φ)) *
              f (orthantSpherical (n + 1) r (Fin.cons θ0 φ))) =
          ∫⁻ θ in orthantAngleBox (n + 1),
            ENNReal.ofReal (orthantSphericalJacobian (n + 1) r θ) *
              f (orthantSpherical (n + 1) r θ) := by
        intro r
        have hg : Measurable (fun θ : Fin (n + 1) → ℝ ↦
            ENNReal.ofReal (orthantSphericalJacobian (n + 1) r θ) *
              f (orthantSpherical (n + 1) r θ)) :=
          (ENNReal.measurable_ofReal.comp
            ((continuous_orthantSphericalJacobian (n + 1)).measurable.comp
              (measurable_const.prodMk measurable_id))).mul
            (hf.comp ((measurable_orthantSpherical (n + 1)).comp
              (measurable_const.prodMk measurable_id)))
        have hswap_r : Measurable (Function.uncurry fun (φ : Fin n → ℝ) (θ0 : ℝ) ↦
            ENNReal.ofReal (orthantSphericalJacobian (n + 1) r (Fin.cons θ0 φ)) *
              f (orthantSpherical (n + 1) r (Fin.cons θ0 φ))) :=
          hg.comp ((continuous_finCons n).measurable.comp (measurable_snd.prodMk measurable_fst))
        rw [lintegral_lintegral_swap hswap_r.aemeasurable,
          ← image_piFinSuccAbove_angleBox n, lintegral_pi_split hg]
      simp_rw [hrecomb]
      rw [orthantSphericalDomain_def, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (lintegral_prod _ ((ENNReal.measurable_ofReal.comp
        (continuous_orthantSphericalJacobian (n + 1)).measurable).mul
        (hf.comp (measurable_orthantSpherical (n + 1)))).aemeasurable).symm

/-- Pushforward measure identity on the ambient space: pushing forward the Jacobian-weighted
Lebesgue measure on `orthantSphericalDomain n` along `orthantSpherical n` yields
`volume.restrict (posOrthant (n + 1))`. -/
theorem map_orthantSpherical_withDensity (n : ℕ) :
    Measure.map (fun p : ℝ × (Fin n → ℝ) ↦ orthantSpherical n p.1 p.2)
      ((volume.restrict (orthantSphericalDomain n)).withDensity
        (fun p ↦ ENNReal.ofReal (orthantSphericalJacobian n p.1 p.2))) =
      volume.restrict (posOrthant (n + 1)) := by
  ext s hs
  rw [Measure.map_apply (measurable_orthantSpherical n) hs,
    withDensity_apply _ ((measurable_orthantSpherical n) hs),
    ← lintegral_indicator ((measurable_orthantSpherical n) hs)]
  have h1 := lintegral_posOrthant_eq_orthantSpherical_aux n (s.indicator 1)
    (measurable_one.indicator hs)
  rw [lintegral_indicator hs] at h1
  simp only [Pi.one_apply, setLIntegral_one] at h1
  rw [h1]
  refine setLIntegral_congr_fun (measurableSet_orthantSphericalDomain n) fun p _ ↦ ?_
  by_cases hp : orthantSpherical n p.1 p.2 ∈ s <;> simp [hp]

private lemma measurableEmbedding_domain_val (n : ℕ) :
    MeasurableEmbedding (Subtype.val : orthantSphericalDomain n → ℝ × (Fin n → ℝ)) :=
  MeasurableEmbedding.subtypeVal (measurableSet_orthantSphericalDomain n)

private lemma measurable_jacobian_subtype (n : ℕ) :
    Measurable (fun p : orthantSphericalDomain n ↦
      ENNReal.ofReal (orthantSphericalJacobian n p.val.1 p.val.2)) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_orthantSphericalJacobian n).measurable.comp measurable_subtypeVal)

private lemma map_comap_orthantSphericalDomain (n : ℕ) :
    Measure.map (Subtype.val : orthantSphericalDomain n → ℝ × (Fin n → ℝ))
      (Measure.comap Subtype.val volume) = volume.restrict (orthantSphericalDomain n) := by
  rw [(measurableEmbedding_domain_val n).map_comap, Subtype.range_coe]

private lemma map_orthantSpherical_subtype (n : ℕ) :
    Measure.map (fun p : orthantSphericalDomain n ↦ orthantSpherical n p.val.1 p.val.2)
      ((Measure.comap (Subtype.val : orthantSphericalDomain n → ℝ × (Fin n → ℝ)) volume).withDensity
        (fun p ↦ ENNReal.ofReal (orthantSphericalJacobian n p.val.1 p.val.2))) =
      volume.restrict (posOrthant (n + 1)) := by
  have hmeas_φ : Measurable
      (fun p : orthantSphericalDomain n ↦ orthantSpherical n p.val.1 p.val.2) :=
    (measurable_orthantSpherical n).comp measurable_subtypeVal
  ext s hs
  rw [Measure.map_apply hmeas_φ hs, withDensity_apply _ (hmeas_φ hs),
    ← map_orthantSpherical_withDensity n, Measure.map_apply (measurable_orthantSpherical n) hs,
    withDensity_apply _ ((measurable_orthantSpherical n) hs),
    ← lintegral_indicator (hmeas_φ hs), ← lintegral_indicator ((measurable_orthantSpherical n) hs),
    ← map_comap_orthantSphericalDomain n, (measurableEmbedding_domain_val n).lintegral_map]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : orthantSpherical n p.val.1 p.val.2 ∈ s <;> simp [hp]

private lemma measurableEmbedding_orthantSpherical_subtype (n : ℕ) :
    MeasurableEmbedding (fun p : orthantSphericalDomain n ↦ orthantSpherical n p.val.1 p.val.2) :=
        by
  have heq : (Subtype.val ∘ ⇑(orthantSphericalHomeomorph n).toMeasurableEquiv) =
      fun p : orthantSphericalDomain n ↦ orthantSpherical n p.val.1 p.val.2 := by
    funext p; exact orthantSphericalHomeomorph_apply n p
  rw [← heq]
  exact (MeasurableEmbedding.subtypeVal (measurableSet_posOrthant (n + 1))).comp
    (orthantSphericalHomeomorph n).toMeasurableEquiv.measurableEmbedding

/-- Exact `ENNReal` (`lintegral`) change-of-variables formula on the open positive orthant, valid
for arbitrary functions `f : (Fin (n + 1) → ℝ) → ℝ≥0∞` without measurability hypotheses. -/
theorem lintegral_posOrthant_eq_orthantSpherical (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ x in posOrthant (n + 1), f x =
      ∫⁻ p in orthantSphericalDomain n,
        ENNReal.ofReal (orthantSphericalJacobian n p.1 p.2) *
          f (orthantSpherical n p.1 p.2) := by
  rw [← map_orthantSpherical_subtype n,
    (measurableEmbedding_orthantSpherical_subtype n).lintegral_map,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_jacobian_subtype n)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← map_comap_orthantSphericalDomain n, (measurableEmbedding_domain_val n).lintegral_map]
  rfl

/-- Iterated `lintegral` change-of-variables formula over `r ∈ (0, ∞)` and
`θ ∈ (0, π / 2)^n`. -/
theorem lintegral_posOrthant_eq_orthantSpherical_iter (n : ℕ)
    {f : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (posOrthant (n + 1)))) :
    ∫⁻ x in posOrthant (n + 1), f x =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in orthantAngleBox n,
        ENNReal.ofReal (orthantSphericalJacobian n r θ) * f (orthantSpherical n r θ) := by
  rw [lintegral_posOrthant_eq_orthantSpherical n f, orthantSphericalDomain_def,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine lintegral_prod _ ?_
  have hJ := (ENNReal.measurable_ofReal.comp (continuous_orthantSphericalJacobian n).measurable)
  refine hJ.aemeasurable.mul ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hf' : AEMeasurable f (Measure.map (fun p : ℝ × (Fin n → ℝ) ↦ orthantSpherical n p.1 p.2)
      ((volume.restrict (orthantSphericalDomain n)).withDensity
        (fun p ↦ ENNReal.ofReal (orthantSphericalJacobian n p.1 p.2)))) := by
    rwa [map_orthantSpherical_withDensity n]
  refine (hf'.comp_measurable (measurable_orthantSpherical n)).mono_ac <|
    Measure.AbsolutelyContinuous.mk fun t ht hzero ↦ ?_
  rw [withDensity_apply _ ht] at hzero
  have h_ae := (lintegral_eq_zero_iff hJ).mp hzero
  have hbot : ∀ᵐ _p ∂(volume.restrict (orthantSphericalDomain n)).restrict t, False := by
    rw [Measure.restrict_restrict ht] at h_ae ⊢
    filter_upwards [h_ae, ae_restrict_mem (ht.inter (measurableSet_orthantSphericalDomain n))]
      with p hp1 hp2
    exact (ENNReal.ofReal_pos.mpr (orthantSphericalJacobian_pos hp2.2.1 hp2.2.2)).ne' hp1
  have hzero_t : (volume.restrict (orthantSphericalDomain n)) t = 0 := by
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hbot
  exact hzero_t

/-- Exact Bochner integral change-of-variables formula on the open positive orthant, valid for
every function `f : (Fin (n + 1) → ℝ) → E` into any real normed space `E`. -/
theorem integral_posOrthant_eq_orthantSpherical {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (f : (Fin (n + 1) → ℝ) → E) :
    ∫ x in posOrthant (n + 1), f x =
      ∫ p in orthantSphericalDomain n,
        orthantSphericalJacobian n p.1 p.2 • f (orthantSpherical n p.1 p.2) := by
  rw [← map_orthantSpherical_subtype n,
    (measurableEmbedding_orthantSpherical_subtype n).integral_map,
    integral_withDensity_eq_integral_toReal_smul (measurable_jacobian_subtype n)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← map_comap_orthantSphericalDomain n, (measurableEmbedding_domain_val n).integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (orthantSphericalJacobian_nonneg p.property.1.le p.property.2)]

/-- Exact integrability equivalence on the open positive orthant in hyperspherical coordinates. -/
theorem integrableOn_posOrthant_iff_orthantSpherical {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (f : (Fin (n + 1) → ℝ) → E) :
    IntegrableOn f (posOrthant (n + 1)) volume ↔
      IntegrableOn
        (fun p : ℝ × (Fin n → ℝ) ↦
          orthantSphericalJacobian n p.1 p.2 • f (orthantSpherical n p.1 p.2))
        (orthantSphericalDomain n) volume := by
  rw [IntegrableOn, ← map_orthantSpherical_subtype n,
    (measurableEmbedding_orthantSpherical_subtype n).integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' (measurable_jacobian_subtype n)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    IntegrableOn, ← map_comap_orthantSphericalDomain n,
    (measurableEmbedding_domain_val n).integrable_map_iff]
  refine integrable_congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (orthantSphericalJacobian_nonneg p.property.1.le p.property.2)]

end PaperLib.MeasureTheory
