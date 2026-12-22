module

public import PaperLib.Analysis.PDE.PeriodicGrating.GratingAnalyticGluing
public import PaperLib.Analysis.PDE.PeriodicGrating.GratingBoundaryRegularity
public import PaperLib.Analysis.PDE.PeriodicGrating.PeriodicGratingBVP

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Uniqueness and Well-Posedness for the Two-Dimensional Periodic Grating BVP

Establishes uniqueness (`eq_zero_of_gratingSesqForm_eq_zero`) and unconditional well-posedness
(`existsUnique_gratingSesqForm`, `existsUnique_gratingBoundaryProblem`) for the two-dimensional
quasi-periodic Helmholtz boundary value problem on a truncated grating cell
`Ω_h = {(x, y) ∈ ℝ² : 0 < x < Λ, f(x) < y < h}` with homogeneous Dirichlet condition on the
`C²` `Λ`-periodic profile `{y = f(x)}` and upward-radiating Rayleigh DtN condition at `y = h`,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PeriodicGrating.eq_zero_of_gratingSesqForm_eq_zero`: uniqueness of solutions to the
  homogeneous quasi-periodic grating variational problem for every `κ > 0`.
- `PeriodicGrating.existsUnique_gratingSesqForm`: unconditional unique solvability of
  `gratingSesqForm` for every `φ : H^1_{qp}(Ω_h) →L⋆[ℂ] ℂ`.
- `PeriodicGrating.existsUnique_gratingBoundaryProblem`: unconditional unique solvability for
  every datum `ρ ∈ H^{-1/2}`.

## References

* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicGrating

open PaperLib.PeriodicGrating
open Bornology Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Topology

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Calculus, Shear Measure Preservation, and Quasi-Periodic Helpers -/

private lemma continuous_coord_gu (j : Fin 2) : Continuous (fun p : E₂ ↦ p j) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j

private lemma planarRealVecMk_eq_linComb_gu (x y : ℝ) :
    Elasticity.planarRealVecMk x y =
      x • Elasticity.planarBasis 0 + y • Elasticity.planarBasis 1 := by
  ext i; fin_cases i <;> simp [Elasticity.planarBasis_apply]

private lemma continuous_planarRealVecMk_prod_gu :
    Continuous (fun p : ℝ × ℝ ↦ Elasticity.planarRealVecMk p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ Elasticity.planarRealVecMk p.1 p.2) =
      fun p ↦ p.1 • Elasticity.planarBasis 0 + p.2 • Elasticity.planarBasis 1 from
    funext fun p ↦ planarRealVecMk_eq_linComb_gu p.1 p.2]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

private lemma isOpen_box_gu (a₁ b₁ a₂ b₂ : ℝ) :
    IsOpen {q : E₂ | a₁ < q 0 ∧ q 0 < b₁ ∧ a₂ < q 1 ∧ q 1 < b₂} :=
  (isOpen_lt continuous_const (continuous_coord_gu 0)).inter
    ((isOpen_lt (continuous_coord_gu 0) continuous_const).inter ((isOpen_lt continuous_const
      (continuous_coord_gu 1)).inter (isOpen_lt (continuous_coord_gu 1) continuous_const)))

private lemma star_mul_exp_I_ofReal (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) * Complex.exp (Complex.I * (r : ℂ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_add]

private lemma periodic_intCast_gu {f : ℝ → ℝ} {Λ : ℝ} (hf_per : f.Periodic Λ) (k : ℤ)
    (x : ℝ) : f (x + (k : ℝ) * Λ) = f x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hf_per, ih]
  | pred k ih =>
      rw [show x + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Λ = (x - Λ) + ((-(k : ℤ) : ℤ) : ℝ) * Λ by
        push_cast; ring, ih (x - Λ)]
      simpa [sub_add_cancel] using (hf_per (x - Λ)).symm

private lemma deriv_periodic_gu {f : ℝ → ℝ} {Λ : ℝ} (hf_per : f.Periodic Λ) :
    (deriv f).Periodic Λ := fun x ↦ by
  have h1 : deriv (fun t ↦ f (t + Λ)) x = deriv f (x + Λ) := by rw [← deriv_comp_add_const f Λ x]
  rw [show (fun t ↦ f (t + Λ)) = f from funext hf_per] at h1; exact h1.symm

private lemma exists_global_abs_bound_of_periodic_gu {g : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hg : Continuous g) (hg_per : g.Periodic Λ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, |g x| ≤ D := by
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Λ) hg.continuousOn
  refine ⟨max D₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  let k : ℤ := Int.floor (x / Λ)
  have hx' : x - (k : ℝ) * Λ ∈ Icc 0 Λ :=
    ⟨sub_nonneg.mpr ((le_div_iff₀ hΛ).mp (Int.floor_le (x / Λ))),
      by have := (div_lt_iff₀ hΛ).mp (Int.lt_floor_add_one (x / Λ)); linarith⟩
  rw [show x = (x - (k : ℝ) * Λ) + (k : ℝ) * Λ by ring, periodic_intCast_gu hg_per k]
  exact (by simpa [Real.norm_eq_abs] using hD₀ _ hx' : |g (x - (k : ℝ) * Λ)| ≤ D₀).trans
    (le_max_left _ _)

private def planarToProdEquiv_gu : E₂ ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma planarToProdEquiv_symm_apply (z : ℝ × ℝ) :
    planarToProdEquiv_gu.symm z = Elasticity.planarRealVecMk z.1 z.2 :=
  Elasticity.euclideanRealFinTwo_ext rfl rfl

private lemma measurePreserving_planarToProdEquiv_gu :
    MeasurePreserving planarToProdEquiv_gu volume (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma measurePreserving_verticalShear {g : ℝ → ℝ} (hg : Continuous g) :
    MeasurePreserving (fun q : E₂ ↦ Elasticity.planarRealVecMk (q 0) (q 1 + g (q 0)))
      volume volume := by
  let S : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, z.2 + g z.1)
  have hSm : Measurable S :=
    measurable_fst.prodMk (measurable_snd.add (hg.measurable.comp measurable_fst))
  have hS : MeasurePreserving S (volume.prod volume) (volume.prod volume) := ⟨hSm, Measure.ext fun A
      hA ↦ by
    rw [Measure.map_apply hSm hA, Measure.prod_apply (hSm hA), Measure.prod_apply hA]
    exact lintegral_congr fun x ↦ (measurePreserving_add_right volume (g x)).measure_preimage
      (measurable_prodMk_left hA).nullMeasurableSet⟩
  rw [show (fun q : E₂ ↦ Elasticity.planarRealVecMk (q 0) (q 1 + g (q 0))) =
      planarToProdEquiv_gu.symm ∘ S ∘ planarToProdEquiv_gu from
    funext fun _ ↦ Elasticity.euclideanRealFinTwo_ext rfl rfl]
  exact (measurePreserving_planarToProdEquiv_gu.symm planarToProdEquiv_gu).comp
    (hS.comp measurePreserving_planarToProdEquiv_gu)

private def verticalShearHomeomorph {g : ℝ → ℝ} (hg : Continuous g) : E₂ ≃ₜ E₂ where
  toFun q := Elasticity.planarRealVecMk (q 0) (q 1 + g (q 0))
  invFun p := Elasticity.planarRealVecMk (p 0) (p 1 - g (p 0))
  left_inv _ := Elasticity.euclideanRealFinTwo_ext rfl (by simp)
  right_inv _ := Elasticity.euclideanRealFinTwo_ext rfl (by simp)
  continuous_toFun := continuous_planarRealVecMk_prod_gu.comp
    ((continuous_coord_gu 0).prodMk ((continuous_coord_gu 1).add (hg.comp (continuous_coord_gu 0))))
  continuous_invFun := continuous_planarRealVecMk_prod_gu.comp
    ((continuous_coord_gu 0).prodMk ((continuous_coord_gu 1).sub (hg.comp (continuous_coord_gu 0))))

private lemma measurableEmbedding_verticalShear {g : ℝ → ℝ} (hg : Continuous g) :
    MeasurableEmbedding (fun q : E₂ ↦ Elasticity.planarRealVecMk (q 0) (q 1 + g (q 0))) :=
  (verticalShearHomeomorph hg).toMeasurableEquiv.measurableEmbedding

private lemma isOpenMap_verticalShear {g : ℝ → ℝ} (hg : Continuous g) :
    IsOpenMap (fun q : E₂ ↦ Elasticity.planarRealVecMk (q 0) (q 1 + g (q 0))) :=
  (verticalShearHomeomorph hg).isOpenMap

private lemma measure_coord_eq_zero_gu (j : Fin 2) (c : ℝ) : volume {p : E₂ | p j = c} = 0 := by
  let ker := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) j : E₂ →ₗ[ℝ] ℝ)
  have hne : ker ≠ ⊤ := fun h ↦ by
    have h0 : Elasticity.planarBasis j ∈ ker := h ▸ Submodule.mem_top
    change Elasticity.planarBasis j j = 0 at h0; simp [Elasticity.planarBasis_apply] at h0
  have hpre : (fun p ↦ p - c • Elasticity.planarBasis j) ⁻¹' (ker : Set E₂) = {p | p j = c} := by
    ext p; change (p - c • Elasticity.planarBasis j) j = 0 ↔ p j = c
    simp [Elasticity.planarBasis_apply, sub_eq_zero]
  rw [← hpre, (measurePreserving_sub_right volume (c • Elasticity.planarBasis j)).measure_preimage
      (Submodule.isClosed_of_finiteDimensional ker).measurableSet.nullMeasurableSet,
    Measure.addHaar_submodule volume ker hne]

private lemma integrableOn_rect_Ioo {E : Type*} [NormedAddCommGroup E] {a b c d : ℝ}
    {g : ℝ × ℝ → E} (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    IntegrableOn g (Ioo a b ×ˢ Ioo c d) (volume.prod volume) :=
  (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private lemma continuousOn_slice_fst {E : Type*} [TopologicalSpace E] {s t : Set ℝ}
    {g : ℝ → ℝ → E} (hg : ContinuousOn (fun z : ℝ × ℝ ↦ g z.1 z.2) (s ×ˢ t))
    {y : ℝ} (hy : y ∈ t) : ContinuousOn (fun x ↦ g x y) s :=
  hg.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hy⟩

private lemma continuousOn_slice_snd {E : Type*} [TopologicalSpace E] {s t : Set ℝ}
    {g : ℝ → ℝ → E} (hg : ContinuousOn (fun z : ℝ × ℝ ↦ g z.1 z.2) (s ×ˢ t))
    {x : ℝ} (hx : x ∈ s) : ContinuousOn (fun y ↦ g x y) t :=
  hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩

private lemma setIntegral_swap_rect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set ℝ} {g : ℝ → ℝ → E}
    (hg : IntegrableOn (fun z : ℝ × ℝ ↦ g z.1 z.2) (s ×ˢ t) (volume.prod volume)) :
    ∫ x in s, ∫ y in t, g x y = ∫ y in t, ∫ x in s, g x y :=
  integral_integral_swap (by rw [Measure.prod_restrict]; exact hg)

private lemma setIntegral_Ioo_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {g : ℝ → E} (g' : ℝ → E)
    (hg' : ContinuousOn g' (Icc a b)) (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) :
    ∫ x in Ioo a b, g' x = g b - g a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hd x (by rwa [uIcc_of_le hab]
    at hx)) ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg'.integrableOn_Icc)

private lemma contDiffOn_planarPartial_gu {k : ℕ} {S : Set E₂} (hS : IsOpen S)
    {φ : E₂ → ℂ} (hφ : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) φ S) (j : Fin 2) :
    ContDiffOn ℝ (k : ℕ∞ω) (Elasticity.planarPartial j φ) S := fun p hp ↦ by
  have hfd := (hφ.contDiffAt (hS.mem_nhds hp)).fderiv_right (m := (k : ℕ∞ω)) (by norm_cast)
  exact ((ContinuousLinearMap.apply ℝ ℂ
    (Elasticity.planarBasis j)).contDiff.contDiffAt.comp p hfd).contDiffWithinAt

private lemma hasDerivAt_comp_planarRealVecMk {S : Set E₂} (hS : IsOpen S)
    {φ : E₂ → ℂ} (hφ : ContDiffOn ℝ 1 φ S) {x y : ℝ → ℝ} {t x' y' : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (ht : Elasticity.planarRealVecMk (x t) (y t) ∈ S) :
    HasDerivAt (fun s ↦ φ (Elasticity.planarRealVecMk (x s) (y s)))
      ((x' : ℂ) * Elasticity.planarPartial 0 φ (Elasticity.planarRealVecMk (x t) (y t)) +
        (y' : ℂ) * Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk (x t) (y t))) t := by
  have hP : HasDerivAt (fun s ↦ Elasticity.planarRealVecMk (x s) (y s))
      (x' • Elasticity.planarBasis 0 + y' • Elasticity.planarBasis 1) t := by
    simp_rw [planarRealVecMk_eq_linComb_gu]
    exact (hx.smul_const (Elasticity.planarBasis 0)).add (hy.smul_const (Elasticity.planarBasis 1))
  refine (((hφ.contDiffAt (hS.mem_nhds ht)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t hP).congr_deriv ?_
  simp only [map_add, ContinuousLinearMap.map_smul_of_tower, ← Elasticity.planarPartial_def,
    Complex.real_smul]

private lemma hasDerivAt_normSq_complex {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ ‖g s‖ ^ 2) (2 * (star (g t) * g').re) t := by
  rw [show (fun s ↦ ‖g s‖ ^ 2) = fun s ↦ (g s).re ^ 2 + (g s).im ^ 2 from
    funext fun s ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; ring]
  exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg).fun_pow 2).fun_add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg).fun_pow 2)).congr_deriv
    (by simp [Complex.mul_re]; ring)

private lemma hasDerivAt_starMul_re {g k : ℝ → ℂ} {g' k' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) (hk : HasDerivAt k k' t) :
    HasDerivAt (fun s ↦ (star (g s) * k s).re) ((star g' * k t + star (g t) * k').re) t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hg).mul hk)

private lemma planarPartial_quasiPeriodic {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ}
    (α : ℝ) {U : E₂ → ℂ}
    (hU_qp : ∀ p ∈ gratingUpperStrip f,
      U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p)
    (j : Fin 2) {p : E₂} (hp : p ∈ gratingUpperStrip f) :
    Elasticity.planarPartial j U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * Elasticity.planarPartial j U p := by
  let a : E₂ := Λ • Elasticity.planarBasis 0
  have ha_eq (q : E₂) : q + a = Elasticity.planarRealVecMk (q 0 + Λ) (q 1) :=
    Elasticity.euclideanRealFinTwo_ext (by simp [a, Elasticity.planarBasis_apply])
      (by simp [a, Elasticity.planarBasis_apply])
  have heq : (fun q ↦ U (q + a)) =ᶠ[𝓝 p]
      fun q ↦ Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U q := Filter.eventually_of_mem
    ((isOpen_gratingUpperStrip hf).mem_nhds hp) fun q hq ↦ by dsimp; rw [ha_eq q]; exact hU_qp q hq
  have h1 := Elasticity.planarPartial_congr_nhds j heq
  rw [Elasticity.planarPartial_const_mul] at h1
  rw [← ha_eq p, ← h1, Elasticity.planarPartial_def, Elasticity.planarPartial_def,
    fderiv_comp_add_right]

private lemma gratingShearFwd_eq_mk_gu (f : ℝ → ℝ) (q : E₂) :
    gratingShearFwd f q = Elasticity.planarRealVecMk (q 0) (q 1 + f (q 0)) := by
  ext i; fin_cases i <;> simp [gratingShearFwd_apply]

private lemma contDiffOn_shear {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {U : E₂ → ℂ}
    (hU_cd : ContDiffOn ℝ 1 U (gratingUpperStrip f)) :
    ContDiffOn ℝ 1 (fun r ↦ U (gratingShearFwd f r)) {r : E₂ | 0 < r 1} := by
  have p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E₂ →L[ℝ] ℝ).contDiff (n := 1)
  have p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E₂ →L[ℝ] ℝ).contDiff (n := 1)
  have hΦ_cd : ContDiff ℝ 1 (gratingShearFwd f) := by
    rw [show gratingShearFwd f = fun r : E₂ ↦ r 0 • Elasticity.planarBasis 0 +
        (r 1 + f (r 0)) • Elasticity.planarBasis 1 from funext fun r ↦ by
      ext i; fin_cases i <;> simp [gratingShearFwd_apply, Elasticity.planarBasis_apply]]
    exact (p0.smul contDiff_const).add ((p1.add (hf1.comp p0)).smul contDiff_const)
  exact hU_cd.comp hΦ_cd.contDiffOn fun r hr ↦
    mem_gratingUpperStrip_iff.mpr (by simpa [gratingShearFwd_apply] using hr)

private lemma continuousOn_shear_components {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {U : E₂ → ℂ}
    (hU_cd : ContDiffOn ℝ 1 U (gratingUpperStrip f)) :
    ContinuousOn (fun q : E₂ ↦ U (gratingShearFwd f q)) {q : E₂ | 0 < q 1} ∧
    ContinuousOn (Elasticity.planarPartial 0 (fun r ↦ U (gratingShearFwd f r)))
      {q : E₂ | 0 < q 1} ∧
    ContinuousOn (Elasticity.planarPartial 1 (fun r ↦ U (gratingShearFwd f r)))
      {q : E₂ | 0 < q 1} :=
  let hW := contDiffOn_shear hf1 hU_cd
  let hS : IsOpen {q : E₂ | 0 < q 1} := isOpen_lt continuous_const (continuous_coord_gu 1)
  ⟨hW.continuousOn, (contDiffOn_planarPartial_gu hS (k := 0) hW 0).continuousOn,
    (contDiffOn_planarPartial_gu hS (k := 0) hW 1).continuousOn⟩

private lemma shear_planarPartial_zero {f : ℝ → ℝ} (hf : Continuous f) (hf1 : ContDiff ℝ 1 f)
    {U : E₂ → ℂ} (hU_cd : ContDiffOn ℝ 1 U (gratingUpperStrip f)) {q : E₂} (hq : 0 < q 1) :
    Elasticity.planarPartial 0 (fun r ↦ U (gratingShearFwd f r)) q =
      Elasticity.planarPartial 0 U (gratingShearFwd f q) +
        ((deriv f (q 0) : ℝ) : ℂ) * Elasticity.planarPartial 1 U (gratingShearFwd f q) := by
  have h1 := hasDerivAt_comp_planarRealVecMk (isOpen_gratingUpperStrip hf) hU_cd
    (hasDerivAt_id (q 0)) ((hf1.differentiable one_ne_zero (q 0)).hasDerivAt.const_add (q 1))
    (mem_gratingUpperStrip_iff.mpr (by simpa [gratingShearFwd_apply] using hq))
  have h2 := hasDerivAt_comp_planarRealVecMk (isOpen_lt continuous_const (continuous_coord_gu 1))
    (contDiffOn_shear hf1 hU_cd) (hasDerivAt_id (q 0)) (hasDerivAt_const (q 0) (q 1)) hq
  simp only [id_eq, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero,
    Elasticity.planarRealVecMk_eta] at h2
  exact h2.unique (by simpa only [gratingShearFwd_eq_mk_gu, id_eq, Complex.ofReal_one, one_mul,
    Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply,
    Elasticity.planarRealVecMk_eta] using h1)

private lemma shear_planarPartial_one {f : ℝ → ℝ} (hf : Continuous f) (hf1 : ContDiff ℝ 1 f)
    {U : E₂ → ℂ} (hU_cd : ContDiffOn ℝ 1 U (gratingUpperStrip f)) {q : E₂} (hq : 0 < q 1) :
    Elasticity.planarPartial 1 (fun r ↦ U (gratingShearFwd f r)) q =
      Elasticity.planarPartial 1 U (gratingShearFwd f q) := by
  have h1 := hasDerivAt_comp_planarRealVecMk (isOpen_gratingUpperStrip hf) hU_cd
    (hasDerivAt_const (q 1) (q 0)) ((hasDerivAt_id (q 1)).add_const (f (q 0)))
    (mem_gratingUpperStrip_iff.mpr (by simpa [gratingShearFwd_apply] using hq))
  have h2 := hasDerivAt_comp_planarRealVecMk (isOpen_lt continuous_const (continuous_coord_gu 1))
    (contDiffOn_shear hf1 hU_cd) (hasDerivAt_const (q 1) (q 0)) (hasDerivAt_id (q 1)) hq
  simp only [id_eq, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add,
    Elasticity.planarRealVecMk_eta] at h2
  exact h2.unique (by simpa only [gratingShearFwd_eq_mk_gu, id_eq, Complex.ofReal_zero, zero_mul,
    Complex.ofReal_one, one_mul, zero_add, Elasticity.planarRealVecMk_zero_apply,
    Elasticity.planarRealVecMk_one_apply, Elasticity.planarRealVecMk_eta] using h1)

private def shearVal (f : ℝ → ℝ) (U : E₂ → ℂ) (x ε : ℝ) : ℂ :=
  U (Elasticity.planarRealVecMk x (ε + f x))

private def shearDx (f : ℝ → ℝ) (U : E₂ → ℂ) (x ε : ℝ) : ℂ :=
  Elasticity.planarPartial 0 (fun q ↦ U (gratingShearFwd f q)) (Elasticity.planarRealVecMk x ε)

private def shearDs (f : ℝ → ℝ) (U : E₂ → ℂ) (x ε : ℝ) : ℂ :=
  Elasticity.planarPartial 1 (fun q ↦ U (gratingShearFwd f q)) (Elasticity.planarRealVecMk x ε)

private def shearEnergy (f : ℝ → ℝ) (U : E₂ → ℂ) (ε x : ℝ) : ℝ :=
  ‖shearVal f U x ε‖ ^ 2 + ‖shearDx f U x ε‖ ^ 2 + ‖shearDs f U x ε‖ ^ 2

private lemma continuousOn_shear_2d {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    {U : E₂ → ℂ} (hU_cd1 : ContDiffOn ℝ 1 U (gratingUpperStrip f)) :
    ContinuousOn (fun z : ℝ × ℝ ↦ shearVal f U z.2 z.1) {z : ℝ × ℝ | 0 < z.1} ∧
    ContinuousOn (fun z : ℝ × ℝ ↦ shearDx f U z.2 z.1) {z : ℝ × ℝ | 0 < z.1} ∧
    ContinuousOn (fun z : ℝ × ℝ ↦ shearDs f U z.2 z.1) {z : ℝ × ℝ | 0 < z.1} := by
  obtain ⟨hc0, hc1, hc2⟩ := continuousOn_shear_components hf1 hU_cd1
  have hmap := continuous_planarRealVecMk_prod_gu.comp (continuous_snd.prodMk continuous_fst)
  have hmaps : MapsTo (fun z : ℝ × ℝ ↦ Elasticity.planarRealVecMk z.2 z.1)
      {z : ℝ × ℝ | 0 < z.1} {q : E₂ | 0 < q 1} := fun _ hz ↦ by simpa using hz
  exact ⟨by simpa only [Function.comp_def, shearVal, gratingShearFwd_eq_mk_gu,
      Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply] using
      hc0.comp hmap.continuousOn hmaps,
    hc1.comp hmap.continuousOn hmaps, hc2.comp hmap.continuousOn hmaps⟩

private lemma continuous_shear_slice {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    {U : E₂ → ℂ} (hU_cd1 : ContDiffOn ℝ 1 U (gratingUpperStrip f)) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun x : ℝ ↦ shearVal f U x ε) ∧ Continuous (fun x : ℝ ↦ shearDx f U x ε) ∧
      Continuous (fun x : ℝ ↦ shearDs f U x ε) := by
  obtain ⟨h0, h1, h2⟩ := continuousOn_shear_2d hf1 hU_cd1
  have hm : Continuous (fun x : ℝ ↦ (ε, x)) := continuous_const.prodMk continuous_id
  exact ⟨h0.comp_continuous hm fun _ ↦ hε, h1.comp_continuous hm fun _ ↦ hε,
    h2.comp_continuous hm fun _ ↦ hε⟩

/-! ### 2. Rellich Pullback Identity on Fixed Unit Rectangle `(0, Λ) × (0, 1)` -/

private lemma rellich_shear_identity {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ) {κ α : ℝ} (hκ : 0 < κ)
    {U : E₂ → ℂ} (hU_cd2 : ContDiffOn ℝ 2 U (gratingUpperStrip f))
    (hU_pde : ∀ p ∈ gratingUpperStrip f,
      Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0)
    (hU_qp : ∀ p ∈ gratingUpperStrip f,
      U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p)
    {γ : TauCeti.CircleSobolev (1 / 2) ℂ}
    (hprop : ∀ n : ℤ, |quasiFreq Λ α n| < κ → γ.coeff n = 0)
    (hU_ray : ∀ p : E₂, h < p 1 → U p = rayleighExpansion Λ α κ h γ p)
    {s₀ : ℝ} (_hs₀ : 0 < s₀) (hhs₀ : ∀ x, 2 * s₀ ≤ h - f x)
    {ε : ℝ} (hε : ε ∈ Ioo 0 s₀) :
    ∫ x in Ioo 0 Λ, (1 + deriv f x ^ 2) * ‖shearDs f U x ε‖ ^ 2 =
      ∫ x in Ioo 0 Λ, (‖shearDx f U x ε‖ ^ 2 - κ ^ 2 * ‖shearVal f U x ε‖ ^ 2) := by
  let S_up := gratingUpperStrip f
  have hS_up : IsOpen S_up := isOpen_gratingUpperStrip hf.continuous
  have hU_cd1 : ContDiffOn ℝ 1 U S_up := hU_cd2.of_le one_le_two
  let dU0 := Elasticity.planarPartial 0 U; let dU1 := Elasticity.planarPartial 1 U
  have hdU_cd1 (j : Fin 2) := contDiffOn_planarPartial_gu hS_up (k := 1) hU_cd2 j
  have hd2 (i j : Fin 2) :
      ContinuousOn (Elasticity.planarPartial i (Elasticity.planarPartial j U)) S_up :=
    (contDiffOn_planarPartial_gu hS_up (k := 0) (hdU_cd1 j) i).continuousOn
  let F₀ : E₂ → ℝ := fun p ↦ 2 * (star (dU1 p) * dU0 p).re
  let F₁ : E₂ → ℝ := fun p ↦ ‖dU1 p‖ ^ 2 - ‖dU0 p‖ ^ 2 + κ ^ 2 * ‖U p‖ ^ 2
  let DF₀ (i : Fin 2) (p : E₂) : ℝ := 2 * (star (Elasticity.planarPartial i dU1 p) * dU0 p +
    star (dU1 p) * Elasticity.planarPartial i dU0 p).re
  let DF₁_y : E₂ → ℝ := fun p ↦ 2 * (star (dU1 p) * Elasticity.planarPartial 1 dU1 p).re -
    2 * (star (dU0 p) * Elasticity.planarPartial 1 dU0 p).re + κ ^ 2 * (2 * (star (U p) * dU1 p).re)
  have hdiv0 : ∀ p ∈ S_up, DF₀ 0 p + DF₁_y p = 0 := fun p hp ↦ by
    have hcomm := hU_cd2.planarPartial_comm hS_up le_rfl hp
    have h1 : (star (Elasticity.planarPartial 0 dU1 p) * dU0 p).re =
        (star (dU0 p) * Elasticity.planarPartial 1 dU0 p).re := by
      rw [hcomm, Complex.mul_re, Complex.mul_re]; simp; ring
    have h3 : (star (dU1 p) * (Elasticity.planarPartial 0 dU0 p +
        Elasticity.planarPartial 1 dU1 p + ((κ ^ 2 : ℝ) : ℂ) * U p)).re = 0 := by
      have hpde : Elasticity.planarPartial 0 dU0 p + Elasticity.planarPartial 1 dU1 p +
          ((κ ^ 2 : ℝ) : ℂ) * U p = 0 := by
        simpa [Elasticity.planarScalarLaplacian_def, dU0, dU1] using hU_pde p hp
      rw [hpde, mul_zero, Complex.zero_re]
    rw [mul_add, mul_add, mul_left_comm (star (dU1 p)) ((κ ^ 2 : ℝ) : ℂ) (U p), Complex.add_re,
      Complex.add_re, show ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re from
        fun _ _ ↦ by simp [Complex.mul_re],
      show (star (dU1 p) * U p).re = (star (U p) * dU1 p).re by
        rw [Complex.mul_re, Complex.mul_re]; simp; ring] at h3
    dsimp only [DF₀, DF₁_y]; rw [Complex.add_re, h1]; linarith
  have hDF₀_curve : ∀ {x y : ℝ → ℝ} {t x' y' : ℝ},
      HasDerivAt x x' t → HasDerivAt y y' t → Elasticity.planarRealVecMk (x t) (y t) ∈ S_up →
      HasDerivAt (fun s ↦ F₀ (Elasticity.planarRealVecMk (x s) (y s)))
        (x' * DF₀ 0 (Elasticity.planarRealVecMk (x t) (y t)) +
          y' * DF₀ 1 (Elasticity.planarRealVecMk (x t) (y t))) t := fun hx hy ht ↦ by
    refine ((hasDerivAt_starMul_re (hasDerivAt_comp_planarRealVecMk hS_up (hdU_cd1 1) hx hy ht)
      (hasDerivAt_comp_planarRealVecMk hS_up (hdU_cd1 0) hx hy ht)).const_mul 2).congr_deriv ?_
    dsimp only [DF₀]; simp [Complex.add_re, Complex.mul_re, mul_add, add_mul]; ring
  let R : ℝ := h + 1; have hR_gt : h < R := by linarith
  let y : ℝ → ℝ → ℝ := fun x t ↦ f x + ε + t * (R - f x - ε)
  let P : ℝ → ℝ → E₂ := fun x t ↦ Elasticity.planarRealVecMk x (y x t)
  have hP_mem : ∀ x : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, P x t ∈ S_up := fun x t ht ↦ by
    have hL : 0 < R - f x - ε := by linarith [hhs₀ x, hε.2]
    dsimp only [S_up, P, y]; rw [mem_gratingUpperStrip_iff]; simp
    linarith [hε.1, mul_nonneg ht.1 hL.le]
  let G : ℝ → ℝ → ℝ := fun x t ↦ (R - f x - ε) * F₀ (P x t)
  let H : ℝ → ℝ → ℝ := fun x t ↦ F₁ (P x t) - (1 - t) * deriv f x * F₀ (P x t)
  let Gx : ℝ → ℝ → ℝ := fun x t ↦ -deriv f x * F₀ (P x t) +
    (R - f x - ε) * (DF₀ 0 (P x t) + (1 - t) * deriv f x * DF₀ 1 (P x t))
  let Ht : ℝ → ℝ → ℝ := fun x t ↦ (R - f x - ε) * DF₁_y (P x t) + deriv f x * F₀ (P x t) -
    (1 - t) * deriv f x * ((R - f x - ε) * DF₀ 1 (P x t))
  have hG_deriv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      HasDerivAt (fun s ↦ G s t) (Gx x t) x := fun t ht x ↦ by
    have hfx := ((hf.of_le one_le_two).differentiable one_ne_zero x).hasDerivAt
    have hLx : HasDerivAt (fun s ↦ R - f s - ε) (-deriv f x) x :=
      (((hasDerivAt_const x R).fun_sub hfx).fun_sub (hasDerivAt_const x ε)).congr_deriv (by ring)
    have hyx : HasDerivAt (fun s ↦ y s t) ((1 - t) * deriv f x) x :=
      ((hfx.add_const ε).add ((hasDerivAt_const x t).mul hLx)).congr_deriv (by simp; ring)
    exact (hLx.mul (hDF₀_curve (hasDerivAt_id x) hyx (hP_mem x t ht))).congr_deriv
      (by dsimp only [Gx, P, id_eq]; ring)
  have hH_deriv : ∀ x : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ H x s) (Ht x t) t := fun x t ht ↦ by
    let L := R - f x - ε; have hp := hP_mem x t ht
    have hyt : HasDerivAt (fun s ↦ y x s) L t :=
      (((hasDerivAt_id t).mul_const L).const_add (f x + ε)).congr_deriv (by simp)
    have hF₁t : HasDerivAt (fun s ↦ F₁ (P x s)) (L * DF₁_y (P x t)) t :=
      (((hasDerivAt_normSq_complex (hasDerivAt_comp_planarRealVecMk hS_up (hdU_cd1 1)
          (hasDerivAt_const t x) hyt hp)).sub
        (hasDerivAt_normSq_complex (hasDerivAt_comp_planarRealVecMk hS_up (hdU_cd1 0)
          (hasDerivAt_const t x) hyt hp))).add
        ((hasDerivAt_normSq_complex (hasDerivAt_comp_planarRealVecMk hS_up hU_cd1
          (hasDerivAt_const t x) hyt hp)).const_mul (κ ^ 2))).congr_deriv
        (by dsimp only [DF₁_y, P, L]; simp [Complex.mul_re]; ring)
    have hlin : HasDerivAt (fun s ↦ (1 - s) * deriv f x) (-deriv f x) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const
        (deriv f x)).congr_deriv (by ring)
    exact (hF₁t.sub (hlin.mul (hDF₀_curve (hasDerivAt_const t x) hyt hp))).congr_deriv
      (by dsimp only [Ht, L, P]; ring)
  have hP_cont : Continuous (fun p : ℝ × ℝ ↦ P p.1 p.2) :=
    continuous_planarRealVecMk_prod_gu.comp (continuous_fst.prodMk
      (((hf.continuous.comp continuous_fst).add continuous_const).add (continuous_snd.mul
        ((continuous_const.sub (hf.continuous.comp continuous_fst)).sub continuous_const))))
  have hP_comp {g : E₂ → ℝ} (hg : ContinuousOn g S_up) :
      ContinuousOn (fun p : ℝ × ℝ ↦ g (P p.1 p.2)) (Icc 0 Λ ×ˢ Icc 0 1) :=
    hg.comp hP_cont.continuousOn fun p hp ↦ hP_mem p.1 p.2 hp.2
  have hconj {g : E₂ → ℂ} (hg : ContinuousOn g S_up) :
      ContinuousOn (fun p ↦ star (g p)) S_up := Complex.conjCLE.continuous.comp_continuousOn hg
  have hre_mul {g₁ g₂ : E₂ → ℂ} (h1 : ContinuousOn g₁ S_up) (h2 : ContinuousOn g₂ S_up) :
      ContinuousOn (fun p ↦ (star (g₁ p) * g₂ p).re) S_up :=
    Complex.continuous_re.comp_continuousOn ((hconj h1).mul h2)
  have hF₀_cont : ContinuousOn F₀ S_up :=
    continuousOn_const.mul (hre_mul (hdU_cd1 1).continuousOn (hdU_cd1 0).continuousOn)
  have hDF₀_cont (i : Fin 2) : ContinuousOn (DF₀ i) S_up := continuousOn_const.mul
    (Complex.continuous_re.comp_continuousOn (((hconj (hd2 i 1)).mul (hdU_cd1 0).continuousOn).add
      ((hconj (hdU_cd1 1).continuousOn).mul (hd2 i 0))))
  have hDF₁_y_cont : ContinuousOn DF₁_y S_up :=
    ((continuousOn_const.mul (hre_mul (hdU_cd1 1).continuousOn (hd2 1 1))).sub
      (continuousOn_const.mul (hre_mul (hdU_cd1 0).continuousOn (hd2 1 0)))).add
      (continuousOn_const.mul (continuousOn_const.mul
        (hre_mul hU_cd1.continuousOn (hdU_cd1 1).continuousOn)))
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hdf_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv f p.1) (Icc 0 Λ ×ˢ Icc 0 1) :=
    (hdf_cont.comp continuous_fst).continuousOn
  have hL_c : ContinuousOn (fun p : ℝ × ℝ ↦ R - f p.1 - ε) (Icc 0 Λ ×ˢ Icc 0 1) :=
    ((continuous_const.sub (hf.continuous.comp continuous_fst)).sub continuous_const).continuousOn
  have hGx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Gx p.1 p.2) (Icc 0 Λ ×ˢ Icc 0 1) :=
    (hdf_c.neg.mul (hP_comp hF₀_cont)).add (hL_c.mul ((hP_comp (hDF₀_cont 0)).add
      (((continuous_const.sub continuous_snd).continuousOn.mul hdf_c).mul
        (hP_comp (hDF₀_cont 1)))))
  have hHt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ht p.1 p.2) (Icc 0 Λ ×ˢ Icc 0 1) :=
    ((hL_c.mul (hP_comp hDF₁_y_cont)).add (hdf_c.mul (hP_comp hF₀_cont))).sub
      (((continuous_const.sub continuous_snd).continuousOn.mul hdf_c).mul
        (hL_c.mul (hP_comp (hDF₀_cont 1))))
  have hGx_int := integrableOn_rect_Ioo hGx_cont; have hHt_int := integrableOn_rect_Ioo hHt_cont
  have hGx_zero : ∫ x in Ioo 0 Λ, ∫ t in Ioo 0 1, Gx x t = 0 := by
    rw [setIntegral_swap_rect hGx_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    rw [setIntegral_Ioo_eq_sub hΛ.le (fun x ↦ Gx x t) (continuousOn_slice_fst hGx_cont ht_icc)
      (fun x _ ↦ hG_deriv t ht_icc x)]
    have hf0 : f Λ = f 0 := by simpa using hf_per 0
    have hP_shift : P Λ t = Elasticity.planarRealVecMk ((P 0 t) 0 + Λ) ((P 0 t) 1) :=
      Elasticity.euclideanRealFinTwo_ext (by simp [P]) (by simp [P, y, hf0])
    have hd0 := planarPartial_quasiPeriodic hf.continuous α hU_qp 0 (hP_mem 0 t ht_icc)
    have hd1 := planarPartial_quasiPeriodic hf.continuous α hU_qp 1 (hP_mem 0 t ht_icc)
    rw [← hP_shift] at hd0 hd1
    simp only [G, hf0, show F₀ (P Λ t) = F₀ (P 0 t) by dsimp only [F₀, dU0, dU1]; rw [hd0, hd1,
      star_mul', mul_mul_mul_comm, star_mul_exp_I_ofReal (α * Λ), one_mul], sub_self]
  have hH_sub_eq : ∫ x in Ioo 0 Λ, (H x 1 - H x 0) = 0 := by
    have hSum : (∫ x in Ioo 0 Λ, ∫ t in Ioo 0 1, Gx x t) +
        (∫ x in Ioo 0 Λ, ∫ t in Ioo 0 1, Ht x t) = 0 := by
      rw [← setIntegral_prod (fun p : ℝ × ℝ ↦ Gx p.1 p.2) hGx_int,
        ← setIntegral_prod (fun p : ℝ × ℝ ↦ Ht p.1 p.2) hHt_int, ← integral_add hGx_int hHt_int]
      exact setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ by
        dsimp only [Pi.add_apply, Gx, Ht]; linear_combination (R - f p.1 - ε) *
          hdiv0 (P p.1 p.2) (hP_mem p.1 p.2 (Ioo_subset_Icc_self hp.2))
    rw [hGx_zero, zero_add] at hSum
    exact (setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ (setIntegral_Ioo_eq_sub zero_le_one
      (fun t ↦ Ht x t) (continuousOn_slice_snd hHt_cont (Ioo_subset_Icc_self hx))
      (fun t ht ↦ hH_deriv x t ht)).symm).trans hSum
  have hF₁_cont : ContinuousOn F₁ S_up :=
    (((hdU_cd1 1).continuousOn.norm.pow 2).sub ((hdU_cd1 0).continuousOn.norm.pow 2)).add
      (continuousOn_const.mul (hU_cd1.continuousOn.norm.pow 2))
  have hH1_int : IntegrableOn (fun x ↦ H x 1) (Ioo 0 Λ) volume :=
    ((continuousOn_slice_fst (g := fun x t ↦ F₁ (P x t)) (hP_comp hF₁_cont)
      (right_mem_Icc.mpr zero_le_one)).congr fun x _ ↦ by simp [H]).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hH0_int : IntegrableOn (fun x ↦ H x 0) (Ioo 0 Λ) volume :=
    (((continuousOn_slice_fst (g := fun x t ↦ F₁ (P x t)) (hP_comp hF₁_cont)
      (left_mem_Icc.mpr zero_le_one)).sub (hdf_cont.continuousOn.mul (continuousOn_slice_fst
      (g := fun x t ↦ F₀ (P x t)) (hP_comp hF₀_cont)
      (left_mem_Icc.mpr zero_le_one)))).congr fun x _ ↦ by simp [H]).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hH1_zero : ∫ x in Ioo 0 Λ, H x 1 = 0 := by
    have hslice := integral_rayleighExpansion_rellich_slice_eq_zero (y := R) hΛ hκ.le hR_gt γ hprop
    rw [intervalIntegral.integral_of_le hΛ.le, integral_Ioc_eq_integral_Ioo] at hslice
    refine (setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_).trans hslice
    have hnhd : U =ᶠ[𝓝 (Elasticity.planarRealVecMk x R)] rayleighExpansion Λ α κ h γ :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_coord_gu 1)).mem_nhds
        (by simpa using hR_gt)) fun _ hq ↦ hU_ray _ hq
    simp only [H, sub_self, zero_mul, sub_zero, show P x 1 = Elasticity.planarRealVecMk x R by
        dsimp only [P, y]; ring_nf, F₁, dU0, dU1, Elasticity.planarPartial_congr_nhds 0 hnhd,
      Elasticity.planarPartial_congr_nhds 1 hnhd, hnhd.eq_of_nhds]
  have hH0_zero : ∫ x in Ioo 0 Λ, H x 0 = 0 := by
    rw [integral_sub hH1_int hH0_int, hH1_zero, zero_sub, neg_eq_zero] at hH_sub_eq; exact hH_sub_eq
  have hH0_eq : ∀ x : ℝ, H x 0 = (1 + deriv f x ^ 2) * ‖shearDs f U x ε‖ ^ 2 -
      (‖shearDx f U x ε‖ ^ 2 - κ ^ 2 * ‖shearVal f U x ε‖ ^ 2) := fun x ↦ by
    let q := Elasticity.planarRealVecMk x ε
    have hW0 := shear_planarPartial_zero hf.continuous (hf.of_le one_le_two) hU_cd1 (q := q)
      (by simp [q, hε.1])
    have hW1 := shear_planarPartial_one hf.continuous (hf.of_le one_le_two) hU_cd1 (q := q)
      (by simp [q, hε.1])
    rw [show gratingShearFwd f q = Elasticity.planarRealVecMk x (ε + f x) by
      rw [gratingShearFwd_eq_mk_gu]; simp [q]] at hW0 hW1
    set a := shearDx f U x ε; set b := shearDs f U x ε; set m : ℝ := deriv f x
    change a = _ at hW0; change b = _ at hW1
    have hu0 : dU0 (Elasticity.planarRealVecMk x (ε + f x)) = a - (m : ℂ) * b := by
      have hqx : q 0 = x := rfl
      rw [hqx, ← hW1] at hW0; dsimp only [dU0, m]; linear_combination -hW0
    rw [show H x 0 = F₁ (Elasticity.planarRealVecMk x (ε + f x)) -
        m * F₀ (Elasticity.planarRealVecMk x (ε + f x)) by
      simp [H, show P x 0 = Elasticity.planarRealVecMk x (ε + f x) by
        dsimp only [P, y]; ring_nf, m],
      show F₀ (Elasticity.planarRealVecMk x (ε + f x)) = 2 * (star b * a).re - 2 * m * ‖b‖ ^ 2 by
        dsimp only [F₀, dU1]; rw [← hW1, hu0]
        simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]; ring]
    dsimp only [F₁, shearVal, dU1]; rw [← hW1, hu0,
      show ‖a - (m : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 - 2 * m * (star b * a).re + m ^ 2 * ‖b‖ ^ 2 by
        simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]; ring]; ring
  obtain ⟨_, _, hW1_cont⟩ := continuous_shear_slice (hf.of_le one_le_two) hU_cd1 hε.1
  have h1_int : IntegrableOn (fun x ↦ (1 + deriv f x ^ 2) * ‖shearDs f U x ε‖ ^ 2)
      (Ioo 0 Λ) volume := ((continuous_const.add (hdf_cont.pow 2)).mul
    (hW1_cont.norm.pow 2)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h2_int : IntegrableOn (fun x ↦ ‖shearDx f U x ε‖ ^ 2 - κ ^ 2 * ‖shearVal f U x ε‖ ^ 2)
      (Ioo 0 Λ) volume := (h1_int.sub hH0_int).congr_fun
    (fun x _ ↦ by dsimp only [Pi.sub_apply]; rw [hH0_eq x]; ring) measurableSet_Ioo
  refine sub_eq_zero.mp ?_; rw [← integral_sub h1_int h2_int]
  exact (setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ (hH0_eq x).symm).trans hH0_zero

/-! ### 3. Collar Integrability and Quasi-Periodic `[-M, M]` Extension -/

private lemma integrableOn_shearEnergy_cell {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ) {α : ℝ}
    (u : QuasiPeriodicGratingH1 hf.continuous Λ h α)
    {U : E₂ → ℂ} (hU_cd : ContDiffOn ℝ 2 U (gratingUpperStrip f))
    (hU_eq : ∀ᵐ p ∂volume.restrict (gratingCell f Λ h),
      U p = MagneticSchrodinger.ComplexW12.toLp u.val p)
    {s₀ : ℝ} (_hs₀ : 0 < s₀) (hhs₀ : ∀ x, 2 * s₀ ≤ h - f x) {δ : ℝ} (hδ : δ ∈ Ioo 0 s₀) :
    IntegrableOn (fun z : ℝ × ℝ ↦ shearEnergy f U z.1 z.2)
      (Ioo 0 δ ×ˢ Ioo 0 Λ) (volume.prod volume) := by
  let Ω := gratingCellOpens hf.continuous Λ h
  have hU_eq' : U =ᵐ[volume.restrict (Ω : Set E₂)]
      (MagneticSchrodinger.ComplexW12.toLp u.val : E₂ → ℂ) :=
    ae_restrict_of_ae_restrict_of_subset (coe_gratingCellOpens hf.continuous Λ h).le hU_eq
  have hcell_sub : (Ω : Set E₂) ⊆ gratingUpperStrip f := fun _ hp ↦ mem_gratingUpperStrip_iff.mpr
    (mem_gratingCell_iff.mp ((mem_gratingCellOpens_iff hf.continuous Λ h).mp hp)).2.2.1
  have hU_cd1_cell : ContDiffOn ℝ 1 U Ω := (hU_cd.mono hcell_sub).of_le one_le_two
  have hpart_int (L : ℂ →L[ℝ] ℝ) (w : TauCeti.W1p volume Ω 2)
      (hw : TauCeti.W1p.value w =ᵐ[volume.restrict Ω]
        fun p ↦ L (MagneticSchrodinger.ComplexW12.toLp u.val p)) :
      IntegrableOn (fun p : E₂ ↦ ‖∇ (fun q ↦ L (U q)) p‖ ^ 2) (Ω : Set E₂) volume := by
    have hval : TauCeti.W1p.value w =ᵐ[volume.restrict Ω] fun p ↦ L (U p) := by
      filter_upwards [hw, hU_eq'] with p h1 h2; rw [h1, h2]
    have hgr : TauCeti.W1p.gradient w =ᵐ[volume.restrict Ω] ∇ (fun p ↦ L (U p)) := by
      filter_upwards [((TauCeti.W1p.hasWeakFDerivOn w).congr_ae hval).ae_eq
        (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
          (L.contDiff.contDiffOn.comp hU_cd1_cell fun _ _ ↦ mem_univ _))] with p hp
      exact ext_inner_right ℝ fun v ↦ by simpa [real_inner_comm] using DFunLike.congr_fun hp v
    exact ((Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq).congr
      (hgr.mono fun _ hp ↦ by simp [hp])
  have hi_u_on : IntegrableOn (fun p : E₂ ↦ ‖U p‖ ^ 2) (Ω : Set E₂) volume :=
    ((Lp.memLp (MagneticSchrodinger.ComplexW12.toLp u.val)).norm.integrable_sq).congr
      (hU_eq'.symm.mono fun p hp ↦ by simp [hp])
  have hi_re_on := hpart_int Complex.reCLM u.val.re
    (MagneticSchrodinger.ComplexW12.toLp_apply_ae u.val |>.mono fun _ hp ↦ by simp [hp])
  have hi_im_on := hpart_int Complex.imCLM u.val.im
    (MagneticSchrodinger.ComplexW12.toLp_apply_ae u.val |>.mono fun _ hp ↦ by simp [hp])
  have hsub_ge := (coe_gratingCellOpens hf.continuous Λ h).ge
  have hcell_int : IntegrableOn (fun p : E₂ ↦
      ‖U p‖ ^ 2 + ‖Elasticity.planarPartial 0 U p‖ ^ 2 + ‖Elasticity.planarPartial 1 U p‖ ^ 2)
      (gratingCell f Λ h) volume := by
    refine (((hi_u_on.mono_set hsub_ge).add (hi_re_on.mono_set hsub_ge)).add
      (hi_im_on.mono_set hsub_ge)).congr_fun (fun p hp ↦ ?_)
      (isOpen_gratingCell hf.continuous Λ h).measurableSet
    have hdU := (hU_cd1_cell.contDiffAt (Ω.isOpen.mem_nhds
      ((mem_gratingCellOpens_iff hf.continuous Λ h).mpr hp))).differentiableAt one_ne_zero
    have hcoord (ψ : E₂ → ℝ) (j : Fin 2) :
        ∇ ψ p j = fderiv ℝ ψ p (Elasticity.planarBasis j) := by
      rw [← inner_gradient_left, PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases j <;> simp [Elasticity.planarBasis_apply]
    have hdrv (L : ℂ →L[ℝ] ℝ) : fderiv ℝ (fun q ↦ L (U q)) p = L.comp (fderiv ℝ U p) :=
      (L.hasFDerivAt.comp p hdU.hasFDerivAt).fderiv
    have h_j (j : Fin 2) : ∇ (fun q ↦ Complex.reCLM (U q)) p j ^ 2 +
        ∇ (fun q ↦ Complex.imCLM (U q)) p j ^ 2 = ‖Elasticity.planarPartial j U p‖ ^ 2 := by
      rw [hcoord _ j, hcoord _ j, hdrv Complex.reCLM, hdrv Complex.imCLM]
      simp [← Elasticity.planarPartial_def, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [Pi.add_apply, Pi.add_apply, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; linarith [h_j 0, h_j 1]
  let B_δ : Set E₂ := {q : E₂ | 0 < q 0 ∧ q 0 < Λ ∧ 0 < q 1 ∧ q 1 < δ}
  have hB_open : IsOpen B_δ := isOpen_box_gu 0 Λ 0 δ
  have hB_sub : (fun q : E₂ ↦ Elasticity.planarRealVecMk (q 0) (q 1 + f (q 0))) '' B_δ ⊆
      gratingCell f Λ h := by
    rintro _ ⟨q, hq, rfl⟩
    simp only [mem_gratingCell_iff, Elasticity.planarRealVecMk_zero_apply,
      Elasticity.planarRealVecMk_one_apply]
    exact ⟨hq.1, hq.2.1, by linarith [hq.2.2.1], by linarith [hq.2.2.2, hδ.2, hhs₀ (q 0)]⟩
  have hB_int_pull : IntegrableOn (fun q : E₂ ↦ ‖U (gratingShearFwd f q)‖ ^ 2 +
      ‖Elasticity.planarPartial 0 U (gratingShearFwd f q)‖ ^ 2 +
      ‖Elasticity.planarPartial 1 U (gratingShearFwd f q)‖ ^ 2) B_δ volume := by
    have hi := ((measurePreserving_verticalShear hf.continuous).integrableOn_image
      (measurableEmbedding_verticalShear hf.continuous) (s := B_δ)
      (f := fun p : E₂ ↦ ‖U p‖ ^ 2 + ‖Elasticity.planarPartial 0 U p‖ ^ 2 +
        ‖Elasticity.planarPartial 1 U p‖ ^ 2)).mp (hcell_int.mono_set hB_sub)
    simpa only [Function.comp_def, gratingShearFwd_eq_mk_gu] using hi
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  obtain ⟨D₁, _, hD₁_bd⟩ := exists_global_abs_bound_of_periodic_gu hΛ
    (hf1.continuous_deriv le_rfl) (deriv_periodic_gu hf_per)
  have hU_cd1 : ContDiffOn ℝ 1 U (gratingUpperStrip f) := hU_cd.of_le one_le_two
  obtain ⟨hc0, hc1, hc2⟩ := continuousOn_shear_components hf1 hU_cd1
  have hB_pos : B_δ ⊆ {q : E₂ | 0 < q 1} := fun _ hq ↦ hq.2.2.1
  have hB_int_W : IntegrableOn (fun q : E₂ ↦ ‖U (gratingShearFwd f q)‖ ^ 2 +
      ‖Elasticity.planarPartial 0 (fun r ↦ U (gratingShearFwd f r)) q‖ ^ 2 +
      ‖Elasticity.planarPartial 1 (fun r ↦ U (gratingShearFwd f r)) q‖ ^ 2) B_δ volume := by
    refine (hB_int_pull.const_mul (2 + 2 * D₁ ^ 2)).mono'
      (((((hc0.mono hB_pos).norm.pow 2).add ((hc1.mono hB_pos).norm.pow 2)).add
        ((hc2.mono hB_pos).norm.pow 2)).aestronglyMeasurable hB_open.measurableSet) ?_
    filter_upwards [ae_restrict_mem hB_open.measurableSet] with q hq
    set u0 := Elasticity.planarPartial 0 U (gratingShearFwd f q)
    set u1 := Elasticity.planarPartial 1 U (gratingShearFwd f q)
    have hm : ‖((deriv f (q 0) : ℝ) : ℂ) * u1‖ ≤ D₁ * ‖u1‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hD₁_bd (q 0)) (norm_nonneg _)
    have hsq0 : ‖Elasticity.planarPartial 0 (fun r ↦ U (gratingShearFwd f r)) q‖ ^ 2 ≤
        2 * ‖u0‖ ^ 2 + 2 * D₁ ^ 2 * ‖u1‖ ^ 2 := by
      rw [shear_planarPartial_zero hf.continuous hf1 hU_cd1 hq.2.2.1]
      have := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le u0 _).trans (add_le_add le_rfl hm)) 2
      nlinarith [sq_nonneg (‖u0‖ - D₁ * ‖u1‖)]
    rw [Real.norm_of_nonneg (by positivity),
      shear_planarPartial_one hf.continuous hf1 hU_cd1 hq.2.2.1]
    nlinarith [sq_nonneg ‖U (gratingShearFwd f q)‖, sq_nonneg ‖u0‖, sq_nonneg ‖u1‖, sq_nonneg D₁]
  have hi := ((measurePreserving_planarToProdEquiv_gu.symm
    planarToProdEquiv_gu).integrableOn_comp_preimage
      planarToProdEquiv_gu.symm.measurableEmbedding).mpr hB_int_W
  rw [show planarToProdEquiv_gu.symm ⁻¹' B_δ = Ioo 0 Λ ×ˢ Ioo 0 δ by
    ext ⟨x, ε⟩; simp [B_δ, planarToProdEquiv_symm_apply, and_assoc]] at hi
  have hprod_B : IntegrableOn (fun p : ℝ × ℝ ↦ shearEnergy f U p.2 p.1)
      (Ioo 0 Λ ×ˢ Ioo 0 δ) (volume.prod volume) := hi.congr_fun (fun _ _ ↦ by
    dsimp only [Function.comp_def, shearEnergy, shearVal, shearDx, shearDs]
    rw [planarToProdEquiv_symm_apply]; simp [-gratingShearFwd_apply, gratingShearFwd_eq_mk_gu])
    (measurableSet_Ioo.prod measurableSet_Ioo)
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).integrableOn_comp_preimage
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
      (s := Ioo 0 Λ ×ˢ Ioo 0 δ) (f := fun p : ℝ × ℝ ↦ shearEnergy f U p.2 p.1)
  rw [show Prod.swap ⁻¹' (Ioo 0 Λ ×ˢ Ioo 0 δ) = Ioo 0 δ ×ˢ Ioo 0 Λ from by
    ext ⟨ε, x⟩; simp [and_comm]] at hswap
  exact hswap.mpr hprod_B

private lemma shearEnergy_periodic {f : ℝ → ℝ} {Λ : ℝ} (_hf : Continuous f)
    (hf_per : f.Periodic Λ) (α : ℝ) {U : E₂ → ℂ}
    (hU_qp : ∀ p ∈ gratingUpperStrip f,
      U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p)
    {ε : ℝ} (hε : 0 < ε) : Function.Periodic (shearEnergy f U ε) Λ := fun x ↦ by
  let c : ℂ := Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ))
  have hc : ‖c‖ = 1 := by
    dsimp only [c]; rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
  let W : E₂ → ℂ := fun q ↦ U (gratingShearFwd f q); let S : Set E₂ := {q : E₂ | 0 < q 1}
  have hW_qp : ∀ q ∈ S, W (Elasticity.planarRealVecMk (q 0 + Λ) (q 1)) = c * W q := fun q hq ↦ by
    change 0 < q 1 at hq; dsimp only [W]; simp only [gratingShearFwd_eq_mk_gu,
      Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply, hf_per (q 0)]
    exact hU_qp (Elasticity.planarRealVecMk (q 0) (q 1 + f (q 0)))
      (mem_gratingUpperStrip_iff.mpr (by simpa using hq))
  let a : E₂ := Λ • Elasticity.planarBasis 0
  have ha_eq (q : E₂) : q + a = Elasticity.planarRealVecMk (q 0 + Λ) (q 1) :=
    Elasticity.euclideanRealFinTwo_ext (by simp [a, Elasticity.planarBasis_apply])
      (by simp [a, Elasticity.planarBasis_apply])
  have hqp_partial (j : Fin 2) :
      Elasticity.planarPartial j W (Elasticity.planarRealVecMk (x + Λ) ε) =
        c * Elasticity.planarPartial j W (Elasticity.planarRealVecMk x ε) := by
    let p := Elasticity.planarRealVecMk x ε
    have heq : (fun q ↦ W (q + a)) =ᶠ[𝓝 p] fun q ↦ c * W q := Filter.eventually_of_mem
      ((isOpen_lt continuous_const (continuous_coord_gu 1)).mem_nhds (by simpa [p] using hε))
      fun q hq ↦ by dsimp only; rw [ha_eq q]; exact hW_qp q hq
    have h1 := Elasticity.planarPartial_congr_nhds j heq
    rw [Elasticity.planarPartial_const_mul] at h1
    rw [show Elasticity.planarRealVecMk (x + Λ) ε = p + a from (ha_eq p).symm, ← h1,
      Elasticity.planarPartial_def, Elasticity.planarPartial_def, fderiv_comp_add_right]
  have hU0 := hW_qp (Elasticity.planarRealVecMk x ε) (by simp [S, hε])
  dsimp only [W] at hU0 hqp_partial; simp only [gratingShearFwd_eq_mk_gu,
    Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply, hf_per x] at hU0
  dsimp only [shearEnergy, shearVal, shearDx, shearDs]
  rw [hf_per x, hU0, hqp_partial 0, hqp_partial 1, norm_mul, norm_mul, norm_mul, hc,
    one_mul, one_mul, one_mul]

private lemma integrableOn_and_integral_periodic_Ioo_symm {Λ : ℝ} (hΛ : 0 < Λ) (K : ℕ)
    {g : ℝ → ℝ} (hg_per : g.Periodic Λ) (hg_int : IntegrableOn g (Ioo 0 Λ) volume) :
    IntegrableOn g (Ioo (-(K : ℝ) * Λ) ((K : ℝ) * Λ)) volume ∧
      ∫ x in Ioo (-(K : ℝ) * Λ) ((K : ℝ) * Λ), g x = ((2 * K : ℕ) : ℝ) * ∫ x in Ioo 0 Λ, g x := by
  have hIoc0 : IntegrableOn g (Ioc 0 Λ) volume := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo (μ := volume) (a := 0) (b := Λ)]
  have hstep : ∀ (k : ℤ) (m : ℕ),
      IntegrableOn g (Ioc ((k : ℝ) * Λ) (((k + (m : ℤ) : ℤ) : ℝ) * Λ)) volume ∧
        ∫ x in Ioc ((k : ℝ) * Λ) (((k + (m : ℤ) : ℤ) : ℝ) * Λ), g x =
          (m : ℝ) * ∫ x in Ioc 0 Λ, g x := by
    intro k m; induction m generalizing k with
    | zero => simp
    | succ m ih =>
        have hsub := ih (k + 1)
        have hmp := measurePreserving_add_right volume ((k : ℝ) * Λ)
        have hemb := (Homeomorph.addRight ((k : ℝ) * Λ)).toMeasurableEquiv.measurableEmbedding
        have hpre : (fun x : ℝ ↦ x + (k : ℝ) * Λ) ⁻¹'
            Ioc ((k : ℝ) * Λ) (((k + 1 : ℤ) : ℝ) * Λ) = Ioc 0 Λ := by
          ext x; simp only [Set.mem_preimage, Set.mem_Ioc, Int.cast_add, Int.cast_one, add_mul,
            one_mul]
          exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
        have hi := (hmp.integrableOn_comp_preimage hemb (f := g)
          (s := Ioc ((k : ℝ) * Λ) (((k + 1 : ℤ) : ℝ) * Λ))).mp
        have heq := hmp.setIntegral_preimage_emb hemb g
          (Ioc ((k : ℝ) * Λ) (((k + 1 : ℤ) : ℝ) * Λ))
        rw [hpre] at hi heq
        have hstep1 : IntegrableOn g (Ioc ((k : ℝ) * Λ) (((k + 1 : ℤ) : ℝ) * Λ)) volume ∧
            ∫ x in Ioc ((k : ℝ) * Λ) (((k + 1 : ℤ) : ℝ) * Λ), g x = ∫ x in Ioc 0 Λ, g x :=
          ⟨hi (hIoc0.congr_fun (fun x _ ↦ (periodic_intCast_gu hg_per k x).symm)
            measurableSet_Ioc), heq.symm.trans (setIntegral_congr_fun measurableSet_Ioc
            fun x _ ↦ periodic_intCast_gu hg_per k x)⟩
        rw [show Ioc ((k : ℝ) * Λ) (((k + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Λ) =
            Ioc ((k : ℝ) * Λ) (((k + 1 : ℤ) : ℝ) * Λ) ∪
              Ioc (((k + 1 : ℤ) : ℝ) * Λ) ((((k + 1) + (m : ℤ) : ℤ) : ℝ) * Λ) from by
          rw [show (((k + 1) + (m : ℤ) : ℤ) : ℝ) = ((k + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) by
            push_cast; ring]
          exact (Ioc_union_Ioc_eq_Ioc (by push_cast; linarith)
            (by push_cast; nlinarith [hΛ.le])).symm]
        refine ⟨hstep1.1.union hsub.1, ?_⟩
        rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hstep1.1 hsub.1,
          hstep1.2, hsub.2]; push_cast; ring
  have hmain := hstep (-(K : ℤ)) (2 * K)
  rw [show ((-(K : ℤ) : ℤ) : ℝ) * Λ = -(K : ℝ) * Λ by push_cast; ring,
    show (((-(K : ℤ) + ((2 * K : ℕ) : ℤ) : ℤ) : ℝ) * Λ) = (K : ℝ) * Λ by push_cast; ring,
    integrableOn_Ioc_iff_integrableOn_Ioo (μ := volume) (a := -(K : ℝ) * Λ) (b := (K : ℝ) * Λ),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hmain
  exact hmain

private lemma integrableOn_and_tendsto_collar_Ioo {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) {κ α : ℝ} (hκ : 0 < κ)
    (u : QuasiPeriodicGratingH1 hf.continuous Λ h α)
    {U : E₂ → ℂ} (hU_cd2 : ContDiffOn ℝ 2 U (gratingUpperStrip f))
    (hU_pde : ∀ p ∈ gratingUpperStrip f,
      Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0)
    (hU_qp : ∀ p ∈ gratingUpperStrip f,
      U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p)
    (hU_eq : ∀ᵐ p ∂volume.restrict (gratingCell f Λ h),
      U p = MagneticSchrodinger.ComplexW12.toLp u.val p)
    {γ : TauCeti.CircleSobolev (1 / 2) ℂ}
    (hprop : ∀ n : ℤ, |quasiFreq Λ α n| < κ → γ.coeff n = 0)
    (hU_ray : ∀ p : E₂, h < p 1 → U p = rayleighExpansion Λ α κ h γ p)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hhs₀ : ∀ x, 2 * s₀ ≤ h - f x) {M : ℝ} (_hM : 0 < M) :
    (∀ δ ∈ Ioo 0 s₀, IntegrableOn (fun z : ℝ × ℝ ↦ shearEnergy f U z.1 z.2)
      (Ioo 0 δ ×ˢ Ioo (-M) M) (volume.prod volume)) ∧
    Filter.Tendsto
      (fun δ : ℝ ↦ δ⁻¹ * ∫ ε in Ioo 0 δ, ∫ x in Ioo (-M) M, shearEnergy f U ε x)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hU_cd1 : ContDiffOn ℝ 1 U (gratingUpperStrip f) := hU_cd2.of_le one_le_two
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hsub_slab : gratingSlab f h ⊆ gratingUpperStrip f := fun _ hp ↦
    mem_gratingUpperStrip_iff.mpr (mem_gratingSlab_iff.mp hp).1
  have ht0 := tendsto_inv_mul_collar_integral_shear_eq_zero hΛ hf hf_per hfh α κ u
    (hU_cd2.mono hsub_slab) (fun p hp ↦ hU_pde p (hsub_slab hp))
    (fun p hp ↦ hU_qp p (hsub_slab hp)) hU_eq
  obtain ⟨K, hK⟩ := exists_nat_ge (M / Λ)
  have hMK : M ≤ (K : ℝ) * Λ := (div_le_iff₀ hΛ).mp hK
  let J : Set ℝ := Ioo (-(K : ℝ) * Λ) ((K : ℝ) * Λ)
  have hsub_K : Ioo (-M) M ⊆ J := Ioo_subset_Ioo (by linarith [hMK]) hMK
  obtain ⟨h2d0, h2d1, h2d2⟩ := continuousOn_shear_2d hf1 hU_cd1
  have hE_2d_cont : ContinuousOn (fun z : ℝ × ℝ ↦ shearEnergy f U z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1} := ((h2d0.norm.pow 2).add (h2d1.norm.pow 2)).add (h2d2.norm.pow 2)
  have hJ_per (ε : ℝ) (hε : 0 < ε) := integrableOn_and_integral_periodic_Ioo_symm hΛ K
    (shearEnergy_periodic hf.continuous hf_per α hU_qp hε) <| by
      obtain ⟨hc0, hc1, hc2⟩ := continuous_shear_slice hf1 hU_cd1 hε
      exact (((hc0.norm.pow 2).add (hc1.norm.pow 2)).add
        (hc2.norm.pow 2)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hleft {δ : ℝ} {B : Set ℝ} {g : ℝ × ℝ → ℝ}
      (hg : IntegrableOn g (Ioo 0 δ ×ˢ B) (volume.prod volume)) :
      Integrable (fun ε ↦ ∫ x in B, g (ε, x)) (volume.restrict (Ioo 0 δ)) :=
    (by rwa [IntegrableOn, ← Measure.prod_restrict] at hg :
      Integrable g ((volume.restrict (Ioo 0 δ)).prod (volume.restrict B))).integral_prod_left
  have hprod_K : ∀ δ ∈ Ioo 0 s₀,
      IntegrableOn (fun z : ℝ × ℝ ↦ shearEnergy f U z.1 z.2)
        (Ioo 0 δ ×ˢ J) (volume.prod volume) := fun δ hδ ↦ by
    have hcell := integrableOn_shearEnergy_cell hΛ hf hf_per u hU_cd2 hU_eq hs₀ hhs₀ hδ
    have hF_meas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ shearEnergy f U z.1 z.2)
        ((volume.restrict (Ioo 0 δ)).prod (volume.restrict J)) := by
      rw [Measure.prod_restrict]
      exact (hE_2d_cont.mono fun z (hz : z ∈ Ioo 0 δ ×ˢ J) ↦ hz.1.1).aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_Ioo)
    rw [IntegrableOn, ← Measure.prod_restrict]
    refine (MeasureTheory.integrable_prod_iff hF_meas).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε; exact (hJ_per ε hε.1).1
    · refine ((hleft hcell).const_mul ((2 * K : ℕ) : ℝ)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
      rw [setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦
        Real.norm_of_nonneg (by dsimp only [shearEnergy]; positivity), (hJ_per ε hε.1).2]
  refine ⟨fun δ hδ ↦ (hprod_K δ hδ).mono_set (Set.prod_mono Subset.rfl hsub_K), ?_⟩
  have hbound : ∀ δ ∈ Ioo 0 s₀,
      0 ≤ δ⁻¹ * ∫ ε in Ioo 0 δ, ∫ x in Ioo (-M) M, shearEnergy f U ε x ∧
      δ⁻¹ * ∫ ε in Ioo 0 δ, ∫ x in Ioo (-M) M, shearEnergy f U ε x ≤
        ((2 * (2 * K : ℕ) : ℝ) * (δ⁻¹ * ∫ ε in Ioo 0 δ, ∫ x in Ioo 0 Λ,
          (‖shearDx f U x ε‖ ^ 2 + ‖shearVal f U x ε‖ ^ 2))) := fun δ hδ ↦ by
    refine ⟨mul_nonneg (inv_nonneg.mpr hδ.1.le) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by dsimp only [shearEnergy]; positivity), ?_⟩
    have hprod_Kδ := hprod_K δ hδ
    have hcell := integrableOn_shearEnergy_cell hΛ hf hf_per u hU_cd2 hU_eq hs₀ hhs₀ hδ
    have h_it1 : ∫ ε in Ioo 0 δ, ∫ x in Ioo (-M) M, shearEnergy f U ε x ≤
        ∫ ε in Ioo 0 δ, ∫ x in J, shearEnergy f U ε x := by
      refine integral_mono_ae (hleft (hprod_Kδ.mono_set (Set.prod_mono Subset.rfl hsub_K)))
        (hleft hprod_Kδ) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
      exact setIntegral_mono_set (hJ_per ε hε.1).1
        (Eventually.of_forall fun _ ↦ by dsimp only [shearEnergy]; positivity)
        (Eventually.of_forall hsub_K)
    have h_it2 : ∫ ε in Ioo 0 δ, ∫ x in J, shearEnergy f U ε x =
        ((2 * K : ℕ) : ℝ) * ∫ ε in Ioo 0 δ, ∫ x in Ioo 0 Λ, shearEnergy f U ε x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun ε hε ↦ (hJ_per ε hε.1).2
    let E₀ : ℝ → ℝ → ℝ := fun ε x ↦ ‖shearDx f U x ε‖ ^ 2 + ‖shearVal f U x ε‖ ^ 2
    have h_it3 : ∫ ε in Ioo 0 δ, ∫ x in Ioo 0 Λ, shearEnergy f U ε x ≤
        2 * ∫ ε in Ioo 0 δ, ∫ x in Ioo 0 Λ, E₀ ε x := by
      have hsub_0 : Ioo 0 δ ×ˢ Ioo 0 Λ ⊆ {z : ℝ × ℝ | 0 < z.1} := fun _ hz ↦ hz.1.1
      have hcell0 : IntegrableOn (fun z : ℝ × ℝ ↦ E₀ z.1 z.2) (Ioo 0 δ ×ˢ Ioo 0 Λ)
          (volume.prod volume) := hcell.mono'
        ((((h2d1.mono hsub_0).norm.pow 2).add ((h2d0.mono hsub_0).norm.pow 2)).aestronglyMeasurable
          (measurableSet_Ioo.prod measurableSet_Ioo)) (Eventually.of_forall fun z ↦ by
          dsimp only [E₀, shearEnergy]; rw [Real.norm_of_nonneg (by positivity)]
          linarith [sq_nonneg ‖shearDs f U z.2 z.1‖])
      rw [← integral_const_mul]
      refine integral_mono_ae (hleft hcell) ((hleft hcell0).const_mul 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
      obtain ⟨hc0, hc1, hc2⟩ := continuous_shear_slice hf1 hU_cd1 hε.1
      have hI {g : ℝ → ℝ} (hg : Continuous g) : IntegrableOn g (Ioo 0 Λ) volume :=
        hg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hE0_int : IntegrableOn (fun x ↦ E₀ ε x) (Ioo 0 Λ) volume :=
        hI ((hc1.norm.pow 2).add (hc0.norm.pow 2))
      have hT1_int : IntegrableOn (fun x ↦ ‖shearDs f U x ε‖ ^ 2) (Ioo 0 Λ) volume :=
        hI (hc2.norm.pow 2)
      have hR0_int : IntegrableOn (fun x ↦ (1 + deriv f x ^ 2) * ‖shearDs f U x ε‖ ^ 2)
          (Ioo 0 Λ) volume :=
        hI ((continuous_const.add ((hf.continuous_deriv (by norm_num)).pow 2)).mul (hc2.norm.pow 2))
      have hR1_int : IntegrableOn (fun x ↦ ‖shearDx f U x ε‖ ^ 2 - κ ^ 2 * ‖shearVal f U x ε‖ ^ 2)
          (Ioo 0 Λ) volume :=
        hI ((hc1.norm.pow 2).sub (continuous_const.mul (hc0.norm.pow 2)))
      have hstep1 : ∫ x in Ioo 0 Λ, shearEnergy f U ε x = (∫ x in Ioo 0 Λ, E₀ ε x) +
          ∫ x in Ioo 0 Λ, ‖shearDs f U x ε‖ ^ 2 := by
        rw [show shearEnergy f U ε = fun x ↦ E₀ ε x + ‖shearDs f U x ε‖ ^ 2 from
          funext fun x ↦ by dsimp only [shearEnergy, E₀]; ring]; exact integral_add hE0_int hT1_int
      have hstep2 := setIntegral_mono_on hT1_int hR0_int measurableSet_Ioo fun x _ ↦
        le_mul_of_one_le_left (sq_nonneg _) (by linarith [sq_nonneg (deriv f x)])
      have hrel := rellich_shear_identity hΛ hf hf_per hκ hU_cd2 hU_pde hU_qp hprop hU_ray hs₀
        hhs₀ ⟨hε.1, hε.2.trans hδ.2⟩
      have hstep3 := setIntegral_mono_on hR1_int hE0_int measurableSet_Ioo fun x _ ↦ by
        dsimp only [E₀]; linarith [mul_nonneg (sq_nonneg κ) (sq_nonneg ‖shearVal f U x ε‖),
          sq_nonneg ‖shearVal f U x ε‖]
      linarith
    have htot := h_it1.trans (h_it2.le.trans (mul_le_mul_of_nonneg_left h_it3 (Nat.cast_nonneg _)))
    exact (mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hδ.1.le)).trans_eq (by ring)
  have hev : Ioo 0 s₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT hs₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Filter.eventually_of_mem hev fun δ hδ ↦ (hbound δ hδ).1)
    (Filter.eventually_of_mem hev fun δ hδ ↦ (hbound δ hδ).2)
  simpa only [mul_zero, shearDx, shearVal] using ht0.const_mul (2 * (2 * K : ℕ) : ℝ)

/-! ### 4. Weak Helmholtz Extension by Zero and Unique Continuation -/

private lemma continuous_zeroExtension {f : ℝ → ℝ} (hf : Continuous f)
    {U : E₂ → ℂ} (hU_cont : ContinuousOn (fun p : E₂ ↦ if f (p 0) < p 1 then U p else 0)
      {p : E₂ | f (p 0) ≤ p 1}) :
    Continuous (fun p : E₂ ↦ if f (p 0) < p 1 then U p else 0) := by
  let U_ext : E₂ → ℂ := fun p ↦ if f (p 0) < p 1 then U p else 0
  let A : Set E₂ := {p : E₂ | f (p 0) ≤ p 1}; let B : Set E₂ := {p : E₂ | p 1 ≤ f (p 0)}
  have hA : IsClosed A := isClosed_le (hf.comp (continuous_coord_gu 0)) (continuous_coord_gu 1)
  have hB : IsClosed B := isClosed_le (continuous_coord_gu 1) (hf.comp (continuous_coord_gu 0))
  have hB_cont : ContinuousOn U_ext B := continuousOn_const.congr fun p hp ↦
    ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr hp hlt).elim
  refine continuous_iff_isClosed.mpr fun C hC ↦ ?_
  rw [show U_ext ⁻¹' C = (A ∩ U_ext ⁻¹' C) ∪ (B ∩ U_ext ⁻¹' C) by
    ext p; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, A, B]
    have hle := le_total (f (p 0)) (p 1); tauto]
  exact (hU_cont.preimage_isClosed_of_isClosed hA hC).union
    (hB_cont.preimage_isClosed_of_isClosed hB hC)

private def collarFlux (f : ℝ → ℝ) (U : E₂ → ℂ) (φ : 𝓓((⊤ : Opens E₂), ℝ)) (ε x : ℝ) : ℂ :=
  let φc : E₂ → ℂ := fun q ↦ ((φ : E₂ → ℝ) q : ℂ)
  let p := Elasticity.planarRealVecMk x (ε + f x)
  (U p * Elasticity.planarPartial 1 φc p - φc p * Elasticity.planarPartial 1 U p) -
    ((deriv f x : ℝ) : ℂ) *
      (U p * Elasticity.planarPartial 0 φc p - φc p * Elasticity.planarPartial 0 U p)

private lemma testCplx_zero_of_notMem (φ : 𝓓((⊤ : Opens E₂), ℝ)) {p : E₂}
    (hp : p ∉ tsupport (φ : E₂ → ℝ)) : ((φ : E₂ → ℝ) p : ℂ) = 0 := by
  simp [image_eq_zero_of_notMem_tsupport hp]

private lemma testCplx_planarPartial_zero_of_notMem (φ : 𝓓((⊤ : Opens E₂), ℝ)) (j : Fin 2)
    {p : E₂} (hp : p ∉ tsupport (φ : E₂ → ℝ)) :
    Elasticity.planarPartial j (fun q ↦ ((φ : E₂ → ℝ) q : ℂ)) p = 0 := by
  have hev : (fun q ↦ ((φ : E₂ → ℝ) q : ℂ)) =ᶠ[𝓝 p] 0 := Filter.eventually_of_mem
    ((isClosed_tsupport _).isOpen_compl.mem_nhds hp) fun q hq ↦ testCplx_zero_of_notMem φ hq
  rw [Elasticity.planarPartial_congr_nhds j hev, Elasticity.planarPartial_zero]

private lemma collarFlux_bound_and_cont {f : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ) {U : E₂ → ℂ}
    (hU_cd1 : ContDiffOn ℝ 1 U (gratingUpperStrip f)) (φ : 𝓓((⊤ : Opens E₂), ℝ)) :
    ∃ C_g : ℝ, 0 ≤ C_g ∧
      ContinuousOn (fun z : ℝ × ℝ ↦ collarFlux f U φ z.1 z.2) {z : ℝ × ℝ | 0 < z.1} ∧
      (∀ ε > 0, ∀ x : ℝ, ‖collarFlux f U φ ε x‖ ≤ C_g *
        (‖shearVal f U x ε‖ + ‖shearDx f U x ε‖ + ‖shearDs f U x ε‖)) := by
  let S_up := gratingUpperStrip f
  have hS_up : IsOpen S_up := isOpen_gratingUpperStrip hf.continuous
  let S_φ : Set E₂ := tsupport (φ : E₂ → ℝ); have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  obtain ⟨D₁, hD₁, hD₁_bd⟩ := exists_global_abs_bound_of_periodic_gu hΛ
    (hf1.continuous_deriv le_rfl) (deriv_periodic_gu hf_per)
  let φc : E₂ → ℂ := fun p ↦ ((φ : E₂ → ℝ) p : ℂ)
  have hφc_cd2 : ContDiff ℝ 2 φc := Complex.ofRealCLM.contDiff.comp (φ.contDiff.of_le (by simp))
  have hφc_cd1 : ContDiff ℝ 1 φc := hφc_cd2.of_le one_le_two
  have hdφ_cd1 (j : Fin 2) : ContDiff ℝ 1 (Elasticity.planarPartial j φc) :=
    contDiffOn_univ.mp (contDiffOn_planarPartial_gu isOpen_univ (k := 1) hφc_cd2.contDiffOn j)
  have hts_bd {h_fn : E₂ → ℂ} (hg : Continuous h_fn) (hgs : ∀ p ∉ S_φ, h_fn p = 0) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖h_fn p‖ ≤ C := by
    obtain ⟨C, hC⟩ := (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun p hp ↦
      by by_contra hnt; exact hp (hgs p hnt)).exists_bound_of_continuousOn hg.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun p ↦ ?_⟩
    by_cases hp : p ∈ tsupport h_fn
    · exact (hC p hp).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero]; exact le_max_right _ _
  obtain ⟨C0, _, hC0⟩ := hts_bd hφc_cd2.continuous fun _ hp ↦ testCplx_zero_of_notMem φ hp
  obtain ⟨C1, _, hC1⟩ :=
    hts_bd (hdφ_cd1 0).continuous fun _ hp ↦ testCplx_planarPartial_zero_of_notMem φ 0 hp
  obtain ⟨C2, _, hC2⟩ :=
    hts_bd (hdφ_cd1 1).continuous fun _ hp ↦ testCplx_planarPartial_zero_of_notMem φ 1 hp
  let C_φ : ℝ := max C0 (max C1 C2)
  have hC_φ_nn : 0 ≤ C_φ := le_trans (norm_nonneg (φc 0)) ((hC0 0).trans (le_max_left _ _))
  have hφ_bd (p : E₂) : ‖φc p‖ ≤ C_φ ∧ ‖Elasticity.planarPartial 0 φc p‖ ≤ C_φ ∧
      ‖Elasticity.planarPartial 1 φc p‖ ≤ C_φ :=
    ⟨(hC0 p).trans (le_max_left _ _), (hC1 p).trans (le_trans (le_max_left _ _) (le_max_right _ _)),
      (hC2 p).trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  let AB (j : Fin 2) (p : E₂) : ℂ :=
    U p * Elasticity.planarPartial j φc p - φc p * Elasticity.planarPartial j U p
  have hAB_cont (j : Fin 2) : ContinuousOn (AB j) S_up :=
    (hU_cd1.continuousOn.mul (hdφ_cd1 j).continuous.continuousOn).sub
      (hφc_cd1.continuous.continuousOn.mul
        (contDiffOn_planarPartial_gu hS_up (k := 0) hU_cd1 j).continuousOn)
  refine ⟨C_φ * (1 + D₁ + D₁ ^ 2), by positivity, ?_, fun ε hε x ↦ ?_⟩
  · have hP_map := continuous_planarRealVecMk_prod_gu.comp
      (continuous_snd.prodMk (continuous_fst.add (hf.continuous.comp continuous_snd)))
    have hP_maps : MapsTo (fun z : ℝ × ℝ ↦ Elasticity.planarRealVecMk z.2 (z.1 + f z.2))
        {z : ℝ × ℝ | 0 < z.1} S_up := fun z hz ↦ mem_gratingUpperStrip_iff.mpr (by simpa using hz)
    exact ((hAB_cont 1).comp hP_map.continuousOn hP_maps).sub ((Complex.continuous_ofReal.comp
      ((hf1.continuous_deriv le_rfl).comp continuous_snd)).continuousOn.mul
      ((hAB_cont 0).comp hP_map.continuousOn hP_maps))
  · let p := Elasticity.planarRealVecMk x (ε + f x); let q := Elasticity.planarRealVecMk x ε
    have hW0 := shear_planarPartial_zero hf.continuous hf1 hU_cd1 (q := q) (by simp [q, hε])
    have hW1 := shear_planarPartial_one hf.continuous hf1 hU_cd1 (q := q) (by simp [q, hε])
    rw [show gratingShearFwd f q = p by rw [gratingShearFwd_eq_mk_gu]; simp [q, p]] at hW0 hW1
    change shearDx f U x ε = _ at hW0; change shearDs f U x ε = _ at hW1
    set w0 := ‖shearVal f U x ε‖; set w1 := ‖shearDx f U x ε‖; set w2 := ‖shearDs f U x ε‖
    have hdu0 : ‖Elasticity.planarPartial 0 U p‖ ≤ w1 + D₁ * w2 := by
      have hm : ‖((deriv f x : ℝ) : ℂ) * shearDs f U x ε‖ ≤ D₁ * w2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hD₁_bd x) (norm_nonneg _)
      rw [show Elasticity.planarPartial 0 U p =
          shearDx f U x ε - ((deriv f x : ℝ) : ℂ) * shearDs f U x ε from by
        have hq0 : q 0 = x := rfl; rw [hq0, ← hW1] at hW0; linear_combination -hW0]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl hm)
    have hsub_bd {g₁ : ℂ} (hg₁ : ‖g₁‖ ≤ C_φ) (v : ℂ) :
        ‖U p * g₁ - φc p * v‖ ≤ C_φ * (w0 + ‖v‖) := by
      have h1 := norm_sub_le (U p * g₁) (φc p * v); rw [norm_mul, norm_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left hg₁ (norm_nonneg (U p))
      have h3 := mul_le_mul_of_nonneg_right (hφ_bd p).1 (norm_nonneg v)
      change _ ≤ C_φ * (‖U p‖ + ‖v‖); linarith
    have hA_bd : ‖AB 0 p‖ ≤ C_φ * (w0 + w1 + D₁ * w2) :=
      (hsub_bd (hφ_bd p).2.1 _).trans (mul_le_mul_of_nonneg_left (by linarith [hdu0]) hC_φ_nn)
    have hB_bd : ‖AB 1 p‖ ≤ C_φ * (w0 + w2) := by
      dsimp only [AB]; rw [← hW1]; exact hsub_bd (hφ_bd p).2.2 _
    have hmA : ‖((deriv f x : ℝ) : ℂ) * AB 0 p‖ ≤ D₁ * ‖AB 0 p‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hD₁_bd x) (norm_nonneg _)
    have h1 : ‖AB 1 p‖ + D₁ * ‖AB 0 p‖ ≤
        C_φ * ((1 + D₁) * w0 + D₁ * w1 + (1 + D₁ ^ 2) * w2) := by nlinarith [hD₁]
    have h2 : (1 + D₁) * w0 + D₁ * w1 + (1 + D₁ ^ 2) * w2 ≤
        (1 + D₁ + D₁ ^ 2) * (w0 + w1 + w2) := by
      nlinarith [sq_nonneg D₁, norm_nonneg (shearVal f U x ε), norm_nonneg (shearDx f U x ε),
        norm_nonneg (shearDs f U x ε)]
    exact ((norm_sub_le (AB 1 p) _).trans (add_le_add le_rfl hmA)).trans
      (h1.trans ((mul_le_mul_of_nonneg_left h2 hC_φ_nn).trans_eq (by ring)))

private lemma weak_helmholtz_collar_ibp {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) {κ : ℝ}
    {U : E₂ → ℂ} (hU_cd2 : ContDiffOn ℝ 2 U (gratingUpperStrip f))
    (hU_pde : ∀ p ∈ gratingUpperStrip f,
      Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0)
    (hU_ext_cont : Continuous (fun p : E₂ ↦ if f (p 0) < p 1 then U p else 0))
    (φ : 𝓓((⊤ : Opens E₂), ℝ)) :
    ∃ (M s₁ : ℝ), 0 < M ∧ 0 < s₁ ∧ ∀ ε ∈ Ioo 0 s₁,
      (∫ p : E₂, ({p : E₂ | f (p 0) + ε < p 1}.indicator
        (fun q ↦ (Δ (φ : E₂ → ℝ) q + κ ^ 2 * φ q) •
          (if f (q 0) < q 1 then U q else 0))) p) = - ∫ x in Ioo (-M) M, collarFlux f U φ ε x := by
  let U_ext : E₂ → ℂ := fun p ↦ if f (p 0) < p 1 then U p else 0
  let S_up := gratingUpperStrip f
  have hS_up : IsOpen S_up := isOpen_gratingUpperStrip hf.continuous
  have hU_cd1 : ContDiffOn ℝ 1 U S_up := hU_cd2.of_le one_le_two
  let S_φ : Set E₂ := tsupport (φ : E₂ → ℝ)
  obtain ⟨C_supp, hC_supp⟩ :=
    φ.hasCompactSupport.exists_bound_of_continuousOn continuous_id.continuousOn
  let M : ℝ := max C_supp 0 + 1; let R_top : ℝ := max C_supp 0 + 1; have hM : 0 < M := by positivity
  have hsupp_bound : ∀ p ∈ S_φ, |p 0| < M ∧ |p 1| < R_top := fun p hp ↦ by
    have hb (j : Fin 2) : |p j| < max C_supp 0 + 1 :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le p j).trans (hC_supp p hp)) (by linarith [le_max_left C_supp 0])
    exact ⟨hb 0, hb 1⟩
  obtain ⟨F_bd, _, hF_bd_le⟩ := exists_global_abs_bound_of_periodic_gu hΛ hf.continuous hf_per
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  let S_max : ℝ := R_top + F_bd + 1; have hS_max : 0 < S_max := by positivity
  obtain ⟨s₀, hs₀, _⟩ := exists_gratingGap_pos hΛ hf.continuous hf_per hfh
  refine ⟨M, min s₀ 1, hM, lt_min hs₀ zero_lt_one, fun ε hε ↦ ?_⟩
  let φc : E₂ → ℂ := fun p ↦ ((φ : E₂ → ℝ) p : ℂ)
  have hφc_cd2 : ContDiff ℝ 2 φc := Complex.ofRealCLM.contDiff.comp (φ.contDiff.of_le (by simp))
  have hφc_cd1 : ContDiff ℝ 1 φc := hφc_cd2.of_le one_le_two
  let dU0 := Elasticity.planarPartial 0 U; let dU1 := Elasticity.planarPartial 1 U
  let dφ0 := Elasticity.planarPartial 0 φc; let dφ1 := Elasticity.planarPartial 1 φc
  have hdU_cd1 (j : Fin 2) := contDiffOn_planarPartial_gu hS_up (k := 1) hU_cd2 j
  have hdφ_cd1 (j : Fin 2) : ContDiff ℝ 1 (Elasticity.planarPartial j φc) :=
    contDiffOn_univ.mp (contDiffOn_planarPartial_gu isOpen_univ (k := 1) hφc_cd2.contDiffOn j)
  let A : E₂ → ℂ := fun p ↦ U p * dφ0 p - φc p * dU0 p
  let B : E₂ → ℂ := fun p ↦ U p * dφ1 p - φc p * dU1 p
  have hA_cd1 : ContDiffOn ℝ 1 A S_up :=
    (hU_cd1.mul (hdφ_cd1 0).contDiffOn).sub (hφc_cd1.contDiffOn.mul (hdU_cd1 0))
  have hB_cd1 : ContDiffOn ℝ 1 B S_up :=
    (hU_cd1.mul (hdφ_cd1 1).contDiffOn).sub (hφc_cd1.contDiffOn.mul (hdU_cd1 1))
  let ψ : E₂ → ℂ := fun p ↦ (Δ (φ : E₂ → ℝ) p + κ ^ 2 * φ p) • U_ext p
  have hψ_cont : Continuous ψ := ((φ.contDiff.laplacian (m := 0) (by simp)).continuous.add
    (continuous_const.mul φ.continuous)).smul hU_ext_cont
  let P : ℝ → ℝ → E₂ := fun x s ↦ Elasticity.planarRealVecMk x (s + ε + f x)
  have hP_mem : ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) S_max, P x s ∈ S_up := fun x s hs ↦ by
    dsimp only [S_up, P]; rw [mem_gratingUpperStrip_iff]; simp; linarith [hs.1, hε.1]
  let DA_x : E₂ → ℂ := fun p ↦ U p * Elasticity.planarPartial 0 dφ0 p -
    φc p * Elasticity.planarPartial 0 dU0 p
  let DA_y : E₂ → ℂ := fun p ↦ dU1 p * dφ0 p + U p * Elasticity.planarPartial 1 dφ0 p -
    (dφ1 p * dU0 p + φc p * Elasticity.planarPartial 1 dU0 p)
  let DB_y : E₂ → ℂ := fun p ↦ U p * Elasticity.planarPartial 1 dφ1 p -
    φc p * Elasticity.planarPartial 1 dU1 p
  have hd_sub_mul {g₁ g₂ g₃ g₄ : E₂ → ℂ} {p : E₂}
      (h1 : DifferentiableAt ℝ g₁ p) (h2 : DifferentiableAt ℝ g₂ p)
      (h3 : DifferentiableAt ℝ g₃ p) (h4 : DifferentiableAt ℝ g₄ p) (j : Fin 2) :
      Elasticity.planarPartial j (fun q ↦ g₁ q * g₂ q - g₃ q * g₄ q) p =
        (Elasticity.planarPartial j g₁ p * g₂ p + g₁ p * Elasticity.planarPartial j g₂ p) -
        (Elasticity.planarPartial j g₃ p * g₄ p + g₃ p * Elasticity.planarPartial j g₄ p) := by
    have hfd := ((h1.hasFDerivAt.mul h2.hasFDerivAt).sub (h3.hasFDerivAt.mul h4.hasFDerivAt)).fderiv
    change fderiv ℝ (fun q ↦ g₁ q * g₂ q - g₃ q * g₄ q) p = _ at hfd
    rw [Elasticity.planarPartial_def, hfd]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, ← Elasticity.planarPartial_def]; ring
  have df {g : E₂ → ℂ} (hg : ContDiffOn ℝ 1 g S_up) {p : E₂} (hp : p ∈ S_up) :
      DifferentiableAt ℝ g p := (hg.contDiffAt (hS_up.mem_nhds hp)).differentiableAt one_ne_zero
  have hdAx_eq : ∀ p ∈ S_up, Elasticity.planarPartial 0 A p = DA_x p := fun p hp ↦ by
    dsimp only [A, DA_x]; rw [hd_sub_mul (df hU_cd1 hp) ((hdφ_cd1 0).differentiable one_ne_zero p)
      (hφc_cd1.differentiable one_ne_zero p) (df (hdU_cd1 0) hp) 0]; dsimp only [dU0, dφ0]; ring
  have hdAy_eq : ∀ p ∈ S_up, Elasticity.planarPartial 1 A p = DA_y p := fun p hp ↦ by
    dsimp only [A, DA_y]; exact hd_sub_mul (df hU_cd1 hp) ((hdφ_cd1 0).differentiable one_ne_zero p)
      (hφc_cd1.differentiable one_ne_zero p) (df (hdU_cd1 0) hp) 1
  have hdBy_eq : ∀ p ∈ S_up, Elasticity.planarPartial 1 B p = DB_y p := fun p hp ↦ by
    dsimp only [B, DB_y]; rw [hd_sub_mul (df hU_cd1 hp) ((hdφ_cd1 1).differentiable one_ne_zero p)
      (hφc_cd1.differentiable one_ne_zero p) (df (hdU_cd1 1) hp) 1]; dsimp only [dU1, dφ1]; ring
  let G₁ : ℝ → ℝ → ℂ := fun x s ↦ A (P x s)
  let G₂ : ℝ → ℝ → ℂ := fun x s ↦ B (P x s) - ((deriv f x : ℝ) : ℂ) * A (P x s)
  let G₁x : ℝ → ℝ → ℂ := fun x s ↦ DA_x (P x s) + ((deriv f x : ℝ) : ℂ) * DA_y (P x s)
  let G₂s : ℝ → ℝ → ℂ := fun x s ↦ DB_y (P x s) - ((deriv f x : ℝ) : ℂ) * DA_y (P x s)
  have hG₁_deriv : ∀ s ∈ Icc (0 : ℝ) S_max, ∀ x : ℝ,
      HasDerivAt (fun r ↦ G₁ r s) (G₁x x s) x := fun s hs x ↦ by
    have hp := hP_mem x s hs
    have hd := hasDerivAt_comp_planarRealVecMk hS_up hA_cd1 (hasDerivAt_id x)
      ((hf1.differentiable one_ne_zero x).hasDerivAt.const_add (s + ε)) hp
    dsimp only [id_eq] at hd; rwa [Complex.ofReal_one, one_mul, hdAx_eq _ hp, hdAy_eq _ hp] at hd
  have hG₂_deriv : ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) S_max,
      HasDerivAt (fun t ↦ G₂ x t) (G₂s x s) s := fun x s hs ↦ by
    have hp := hP_mem x s hs
    have hy : HasDerivAt (fun t ↦ t + ε + f x) 1 s :=
      (((hasDerivAt_id s).add_const ε).add_const (f x)).congr_deriv (by simp)
    have hdB := hasDerivAt_comp_planarRealVecMk hS_up hB_cd1 (hasDerivAt_const s x) hy hp
    have hdA := hasDerivAt_comp_planarRealVecMk hS_up hA_cd1 (hasDerivAt_const s x) hy hp
    simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul] at hdB hdA
    rw [hdBy_eq _ hp] at hdB; rw [hdAy_eq _ hp] at hdA
    exact hdB.sub (hdA.const_mul _)
  have hsum_eq : ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) S_max,
      G₁x x s + G₂s x s = (Δ (φ : E₂ → ℝ) (P x s) + κ ^ 2 * φ (P x s)) • U (P x s) :=
    fun x s hs ↦ by
      have h1 : DA_x (P x s) + DB_y (P x s) =
          U (P x s) * Elasticity.planarScalarLaplacian φc (P x s) -
            φc (P x s) * Elasticity.planarScalarLaplacian U (P x s) := by
        dsimp only [DA_x, DB_y, dφ0, dφ1, dU0, dU1, Elasticity.planarScalarLaplacian_def]; ring
      have h2 : Elasticity.planarScalarLaplacian U (P x s) = -((κ ^ 2 : ℝ) : ℂ) * U (P x s) := by
        rw [eq_neg_of_add_eq_zero_left (hU_pde (P x s) (hP_mem x s hs))]; ring
      rw [show G₁x x s + G₂s x s = DA_x (P x s) + DB_y (P x s) by dsimp only [G₁x, G₂s]; ring,
        h1, h2, Elasticity.planarScalarLaplacian_testFunction_eq_laplacian φ (P x s)]
      simp only [φc, Complex.real_smul]; push_cast; ring
  have hP_cont : Continuous (fun z : ℝ × ℝ ↦ P z.1 z.2) :=
    continuous_planarRealVecMk_prod_gu.comp (continuous_fst.prodMk
      ((continuous_snd.add continuous_const).add (hf.continuous.comp continuous_fst)))
  have hP_comp {h_fn : E₂ → ℂ} (hg : ContinuousOn h_fn S_up) :
      ContinuousOn (fun z : ℝ × ℝ ↦ h_fn (P z.1 z.2)) (Icc (-M) M ×ˢ Icc 0 S_max) :=
    hg.comp hP_cont.continuousOn fun z hz ↦ hP_mem z.1 z.2 hz.2
  have hpd_φ (i j : Fin 2) :
      ContinuousOn (Elasticity.planarPartial i (Elasticity.planarPartial j φc)) S_up :=
    (contDiffOn_planarPartial_gu isOpen_univ (k := 0) (contDiffOn_planarPartial_gu isOpen_univ
      (k := 1) hφc_cd2.contDiffOn j) i).continuousOn.mono (subset_univ _)
  have hpd_U (i j : Fin 2) :
      ContinuousOn (Elasticity.planarPartial i (Elasticity.planarPartial j U)) S_up :=
    (contDiffOn_planarPartial_gu hS_up (k := 0) (hdU_cd1 j) i).continuousOn
  have hDA_y_cont : ContinuousOn DA_y S_up :=
    (((hdU_cd1 1).continuousOn.mul (hdφ_cd1 0).continuous.continuousOn).add (hU_cd1.continuousOn.mul
      (hpd_φ 1 0))).sub (((hdφ_cd1 1).continuous.continuousOn.mul (hdU_cd1 0).continuousOn).add
        (hφc_cd1.continuous.continuousOn.mul (hpd_U 1 0)))
  have hdf_c : ContinuousOn (fun z : ℝ × ℝ ↦ ((deriv f z.1 : ℝ) : ℂ))
      (Icc (-M) M ×ˢ Icc 0 S_max) :=
    Complex.continuous_ofReal.continuousOn.comp
      ((hf1.continuous_deriv le_rfl).comp continuous_fst).continuousOn fun _ _ ↦ mem_univ _
  have hG₁x_cont : ContinuousOn (fun z : ℝ × ℝ ↦ G₁x z.1 z.2) (Icc (-M) M ×ˢ Icc 0 S_max) :=
    (hP_comp ((hU_cd1.continuousOn.mul (hpd_φ 0 0)).sub
      (hφc_cd1.continuous.continuousOn.mul (hpd_U 0 0)))).add (hdf_c.mul (hP_comp hDA_y_cont))
  have hG₂s_cont : ContinuousOn (fun z : ℝ × ℝ ↦ G₂s z.1 z.2) (Icc (-M) M ×ˢ Icc 0 S_max) :=
    (hP_comp ((hU_cd1.continuousOn.mul (hpd_φ 1 1)).sub
      (hφc_cd1.continuous.continuousOn.mul (hpd_U 1 1)))).sub (hdf_c.mul (hP_comp hDA_y_cont))
  have hG₁_zero : ∫ x in Ioo (-M) M, ∫ s in Ioo 0 S_max, G₁x x s = 0 := by
    rw [setIntegral_swap_rect (integrableOn_rect_Ioo hG₁x_cont)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hs_icc : s ∈ Icc (0 : ℝ) S_max := Ioo_subset_Icc_self hs
    rw [setIntegral_Ioo_eq_sub (by linarith : -M ≤ M) (fun x ↦ G₁x x s)
      (continuousOn_slice_fst hG₁x_cont hs_icc) (fun x _ ↦ hG₁_deriv s hs_icc x)]
    have hnot (c : ℝ) (hc : |c| = M) : P c s ∉ S_φ :=
      fun hm ↦ (hsupp_bound _ hm).1.not_ge (by simp [P, hc])
    simp [G₁, A, dφ0, φc, testCplx_zero_of_notMem φ (hnot M (abs_of_pos hM)),
      testCplx_planarPartial_zero_of_notMem φ 0 (hnot M (abs_of_pos hM)),
      testCplx_zero_of_notMem φ (hnot (-M) (by simp [abs_of_pos hM])),
      testCplx_planarPartial_zero_of_notMem φ 0 (hnot (-M) (by simp [abs_of_pos hM]))]
  have hG₂_eval : ∫ x in Ioo (-M) M, ∫ s in Ioo 0 S_max, G₂s x s = - ∫ x in Ioo (-M) M, G₂ x 0 := by
    rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [setIntegral_Ioo_eq_sub hS_max.le (fun s ↦ G₂s x s)
      (continuousOn_slice_snd hG₂s_cont (Ioo_subset_Icc_self hx)) (fun s hs ↦ hG₂_deriv x s hs)]
    have hnot_S : P x S_max ∉ S_φ := fun hm ↦ by
      have h1 := (hsupp_bound _ hm).2; simp only [P, Elasticity.planarRealVecMk_one_apply] at h1
      exact (by dsimp [S_max]; linarith [hε.1, neg_le_of_abs_le (hF_bd_le x)] :
        R_top < S_max + ε + f x).not_ge ((le_abs_self _).trans h1.le)
    simp [G₂, B, A, dφ0, dφ1, φc, testCplx_zero_of_notMem φ hnot_S,
      testCplx_planarPartial_zero_of_notMem φ 0 hnot_S,
      testCplx_planarPartial_zero_of_notMem φ 1 hnot_S]
  have hLHS_eq : ∫ x in Ioo (-M) M, ∫ s in Ioo 0 S_max,
      (Δ (φ : E₂ → ℝ) (P x s) + κ ^ 2 * φ (P x s)) • U (P x s) =
      ∫ p : E₂, ({p : E₂ | f (p 0) + ε < p 1}.indicator ψ) p := by
    let S_rect : Set E₂ := {q : E₂ | -M < q 0 ∧ q 0 < M ∧ 0 < q 1 ∧ q 1 < S_max}
    let g_ε : ℝ → ℝ := fun t ↦ ε + f t
    have hg_ε_cont : Continuous g_ε := continuous_const.add hf.continuous
    let Φ : E₂ → E₂ := fun q ↦ Elasticity.planarRealVecMk (q 0) (q 1 + g_ε (q 0))
    have h_ind_eq : (Φ '' S_rect).indicator ψ = {p : E₂ | f (p 0) + ε < p 1}.indicator ψ := by
      ext p; by_cases hp_in : p ∈ Φ '' S_rect
      · obtain ⟨q, hq, rfl⟩ := hp_in
        rw [indicator_of_mem (Set.mem_image_of_mem Φ hq), indicator_of_mem (by
          simp only [Set.mem_ofPred_eq, Φ, g_ε, Elasticity.planarRealVecMk_zero_apply,
            Elasticity.planarRealVecMk_one_apply]; linarith [hq.2.2.1])]
      · rw [indicator_of_notMem hp_in]
        by_cases hmem : f (p 0) + ε < p 1
        · rw [indicator_of_mem hmem]
          have hnot_supp : p ∉ S_φ := fun hps ↦ hp_in <| by
            have hb := hsupp_bound p hps
            refine ⟨Elasticity.planarRealVecMk (p 0) (p 1 - (ε + f (p 0))),
              ⟨(abs_lt.mp hb.1).1, (abs_lt.mp hb.1).2, by simp; linarith, by
                simp only [Elasticity.planarRealVecMk_one_apply, S_max]
                linarith [hε.1, neg_le_of_abs_le (hF_bd_le (p 0)), (abs_lt.mp hb.2).2]⟩,
              Elasticity.euclideanRealFinTwo_ext (by simp [Φ]) (by simp [Φ, g_ε])⟩
          simp [ψ, image_eq_zero_of_notMem_tsupport hnot_supp, image_eq_zero_of_notMem_tsupport
            fun hm ↦ hnot_supp (TauCeti.tsupport_laplacian_subset _ hm)]
        · rw [indicator_of_notMem hmem]
    rw [← h_ind_eq, integral_indicator (isOpenMap_verticalShear hg_ε_cont S_rect
        (isOpen_box_gu (-M) M 0 S_max)).measurableSet,
      (measurePreserving_verticalShear hg_ε_cont).setIntegral_image_emb
        (measurableEmbedding_verticalShear hg_ε_cont) ψ S_rect]
    have h1 := ((measurePreserving_planarToProdEquiv_gu.symm
      planarToProdEquiv_gu).setIntegral_preimage_emb
        planarToProdEquiv_gu.symm.measurableEmbedding (fun q ↦ ψ (Φ q)) S_rect).symm
    rw [show planarToProdEquiv_gu.symm ⁻¹' S_rect = Ioo (-M) M ×ˢ Ioo 0 S_max by
      ext ⟨x, s⟩; simp [S_rect, planarToProdEquiv_symm_apply, and_assoc]] at h1
    have h2 : ∫ z in Ioo (-M) M ×ˢ Ioo 0 S_max, ψ (Φ (planarToProdEquiv_gu.symm z))
          ∂(volume.prod volume) =
        ∫ z in Ioo (-M) M ×ˢ Ioo 0 S_max, ψ (P z.1 z.2) ∂(volume.prod volume) :=
      setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun z _ ↦ by
        rw [planarToProdEquiv_symm_apply]; simp [Φ, P, g_ε, add_assoc]
    rw [h1, h2, setIntegral_prod (fun z : ℝ × ℝ ↦ ψ (P z.1 z.2)) (integrableOn_rect_Ioo
      (a := -M) (b := M) (c := 0) (d := S_max) (hψ_cont.comp hP_cont).continuousOn)]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp [ψ, U_ext, show f (P x s 0) < (P x s) 1 by simp [P]; linarith [hs.1, hε.1]]
  have hG₁x_int := integrableOn_rect_Ioo hG₁x_cont; have hG₂s_int := integrableOn_rect_Ioo hG₂s_cont
  have hcongr : ∫ x in Ioo (-M) M, ∫ s in Ioo 0 S_max,
        (Δ (φ : E₂ → ℝ) (P x s) + κ ^ 2 * φ (P x s)) • U (P x s) =
      (∫ x in Ioo (-M) M, ∫ s in Ioo 0 S_max, G₁x x s) +
        (∫ x in Ioo (-M) M, ∫ s in Ioo 0 S_max, G₂s x s) := by
    rw [← setIntegral_prod (fun z : ℝ × ℝ ↦ G₁x z.1 z.2) hG₁x_int,
      ← setIntegral_prod (fun z : ℝ × ℝ ↦ G₂s z.1 z.2) hG₂s_int, ← integral_add hG₁x_int hG₂s_int,
      ← setIntegral_prod _ ((hG₁x_int.add hG₂s_int).congr_fun (fun z hz ↦
        hsum_eq z.1 z.2 (Ioo_subset_Icc_self hz.2)) (measurableSet_Ioo.prod measurableSet_Ioo))]
    exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      fun z hz ↦ (hsum_eq z.1 z.2 (Ioo_subset_Icc_self hz.2)).symm
  rw [← hLHS_eq, hcongr, hG₁_zero, zero_add, hG₂_eval]
  exact congrArg (- ·) (setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
    dsimp only [G₂, collarFlux, P, B, A, dφ0, dφ1, φc, dU0, dU1]; rw [zero_add])

private lemma isWeakHelmholtzOn_zeroExtension {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) {κ α : ℝ} (hκ : 0 < κ)
    (u : QuasiPeriodicGratingH1 hf.continuous Λ h α)
    {U : E₂ → ℂ} (hU_cd2 : ContDiffOn ℝ 2 U (gratingUpperStrip f))
    (hU_pde : ∀ p ∈ gratingUpperStrip f,
      Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0)
    (hU_qp : ∀ p ∈ gratingUpperStrip f,
      U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p)
    (hU_eq : ∀ᵐ p ∂volume.restrict (gratingCell f Λ h),
      U p = MagneticSchrodinger.ComplexW12.toLp u.val p)
    {γ : TauCeti.CircleSobolev (1 / 2) ℂ}
    (hprop : ∀ n : ℤ, |quasiFreq Λ α n| < κ → γ.coeff n = 0)
    (hU_ray : ∀ p : E₂, h < p 1 → U p = rayleighExpansion Λ α κ h γ p) :
    Elasticity.IsWeakHelmholtzOn (κ ^ 2) (⊤ : Opens E₂)
      (fun p : E₂ ↦ if f (p 0) < p 1 then U p else 0) := by
  let U_ext : E₂ → ℂ := fun p ↦ if f (p 0) < p 1 then U p else 0
  have hU_cd1 : ContDiffOn ℝ 1 U (gratingUpperStrip f) := hU_cd2.of_le one_le_two
  have hsub_slab : gratingSlab f h ⊆ gratingUpperStrip f := fun _ hp ↦
    mem_gratingUpperStrip_iff.mpr (mem_gratingSlab_iff.mp hp).1
  have hU_ext_cont : Continuous U_ext := continuous_zeroExtension hf.continuous
    (continuousOn_zeroExtension_of_quasiPeriodicGratingH1 hΛ hf hf_per hfh α κ u
      (hU_cd2.mono hsub_slab) hU_cd1.continuousOn (fun p hp ↦ hU_pde p (hsub_slab hp))
      (fun p hp ↦ hU_qp p (hsub_slab hp)) hU_eq)
  refine ⟨hU_ext_cont.continuousOn.locallyIntegrableOn MeasurableSet.univ, fun φ ↦ ?_⟩
  obtain ⟨M, s₁, hM, hs₁, h_ibp⟩ :=
    weak_helmholtz_collar_ibp hΛ hf hf_per hfh hU_cd2 hU_pde hU_ext_cont φ
  obtain ⟨C_g, _, hg_cont_all, hg_bd⟩ := collarFlux_bound_and_cont hΛ hf hf_per hU_cd1 φ
  obtain ⟨s₀, hs₀, hhs₀⟩ := exists_gratingGap_pos hΛ hf.continuous hf_per hfh
  let ψ : E₂ → ℂ := fun p ↦ (Δ (φ : E₂ → ℝ) p + κ ^ 2 * φ p) • U_ext p
  have hψ_cont : Continuous ψ :=
    ((φ.contDiff.laplacian (m := 0) (by simp)).continuous.add
      (continuous_const.mul φ.continuous)).smul hU_ext_cont
  have hψ_int : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun p hp ↦ by
      by_contra hnt
      have h2 : Δ (φ : E₂ → ℝ) p = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnt (TauCeti.tsupport_laplacian_subset _ hm)
      exact hp (by simp [ψ, image_eq_zero_of_notMem_tsupport hnt, h2]))
  let L : ℝ → ℂ := fun ε ↦ ∫ p : E₂, ({p : E₂ | f (p 0) + ε < p 1}.indicator ψ) p
  have hL_cont : Continuous L := continuous_iff_continuousAt.mpr fun ε₀ ↦ by
    have hN0 : volume {p : E₂ | p 1 = f (p 0) + ε₀} = 0 := by
      have hNm : MeasurableSet {p : E₂ | p 1 = f (p 0) + ε₀} := (isClosed_eq (continuous_coord_gu 1)
        ((hf.continuous.comp (continuous_coord_gu 0)).add continuous_const)).measurableSet
      rw [← (measurePreserving_verticalShear hf.continuous).measure_preimage hNm.nullMeasurableSet,
        show (fun q : E₂ ↦ Elasticity.planarRealVecMk (q 0) (q 1 + f (q 0))) ⁻¹'
          {p : E₂ | p 1 = f (p 0) + ε₀} = {q : E₂ | q 1 = ε₀} by
          ext q; simp only [Set.mem_preimage, Set.mem_ofPred_eq,
            Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, measure_coord_eq_zero_gu 1 ε₀]
    refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖ψ p‖)
      (Eventually.of_forall fun ε ↦ hψ_int.aestronglyMeasurable.indicator (isOpen_lt
        ((hf.continuous.comp (continuous_coord_gu 0)).add continuous_const)
        (continuous_coord_gu 1)).measurableSet)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
      hψ_int.norm ?_
    filter_upwards [compl_mem_ae_iff.mpr hN0] with p hpN
    rcases lt_or_gt_of_ne (Ne.symm (by simpa using hpN) : f (p 0) + ε₀ ≠ p 1) with hlt | hgt
    · rw [indicator_of_mem hlt]
      exact tendsto_const_nhds.congr' (((continuous_const.add
        continuous_id).continuousAt.eventually_lt continuousAt_const hlt).mono
          fun _ hε ↦ (indicator_of_mem hε ψ).symm)
    · rw [indicator_of_notMem (not_lt.mpr hgt.le)]
      exact tendsto_const_nhds.congr' ((continuousAt_const.eventually_lt
        (continuous_const.add continuous_id).continuousAt hgt).mono fun _ hε ↦
          (indicator_of_notMem (not_lt.mpr hε.le) ψ).symm)
  have hL0 : L 0 = ∫ p : E₂, ψ p := integral_congr_ae <| Eventually.of_forall fun p ↦ by
    by_cases hp : f (p 0) < p 1
    · rw [indicator_of_mem (by simpa using hp)]
    · rw [indicator_of_notMem (by simpa using hp)]; simp [ψ, U_ext, hp]
  have hLHS_lim : Filter.Tendsto (fun δ : ℝ ↦ (δ⁻¹ : ℂ) * ∫ ε in Ioo 0 δ, L ε)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ p, ψ p)) := by
    rw [← hL0, Metric.tendsto_nhdsWithin_nhds]; intro η hη
    obtain ⟨r, hr, hr_c⟩ := Metric.continuousAt_iff.mp (hL_cont.continuousAt (x := 0)) (η / 2)
      (half_pos hη)
    refine ⟨r, hr, fun {δ} hδ0 hδ_d ↦ ?_⟩
    have hLi : IntegrableOn L (Ioo 0 δ) volume :=
      hL_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hLc : IntegrableOn (fun _ : ℝ ↦ L 0) (Ioo 0 δ) volume :=
      integrableOn_const measure_Ioo_lt_top.ne
    have hvol : volume.real (Ioo 0 δ) = δ := by
      rw [MeasureTheory.measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hδ0.le]
    have hconst : (δ⁻¹ : ℂ) * ∫ _ in Ioo 0 δ, L 0 = L 0 := by
      rw [setIntegral_const, hvol, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hδ0.ne', Complex.ofReal_one, one_mul]
    rw [dist_eq_norm, ← hconst, ← mul_sub, ← integral_sub hLi hLc, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hδ0.le]
    have h2 := mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (hLi.sub hLc).norm (integrableOn_const measure_Ioo_lt_top.ne)
        measurableSet_Ioo fun ε hε ↦ (dist_eq_norm (L ε) (L 0)).symm.trans_le (hr_c <| by
          have hδr : δ < r := by simpa [Real.dist_eq, abs_of_pos hδ0] using hδ_d
          simpa [Real.dist_eq, abs_of_pos hε.1] using hε.2.trans hδr).le))
      (inv_nonneg.mpr hδ0.le)
    rw [setIntegral_const, hvol, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hδ0.ne', one_mul]
      at h2
    dsimp only [Pi.sub_apply] at h2; linarith [half_lt_self hη]
  obtain ⟨hE_int, hE_lim⟩ := integrableOn_and_tendsto_collar_Ioo hΛ hf hf_per hfh hκ u hU_cd2
    hU_pde hU_qp hU_eq hprop hU_ray hs₀ hhs₀ hM
  let s₂ : ℝ := min s₀ s₁; have hs₂ : 0 < s₂ := lt_min hs₀ hs₁; let g := collarFlux f U φ
  have hRHS_lim : Filter.Tendsto
      (fun δ : ℝ ↦ (δ⁻¹ : ℂ) * ∫ ε in Ioo 0 δ, - ∫ x in Ioo (-M) M, g ε x)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    let B : ℝ → Set (ℝ × ℝ) := fun δ ↦ Ioo 0 δ ×ˢ Ioo (-M) M
    have hnorm_sq_bound : ∀ δ ∈ Ioo 0 s₂,
        ‖(δ⁻¹ : ℂ) * ∫ ε in Ioo 0 δ, - ∫ x in Ioo (-M) M, g ε x‖ ^ 2 ≤ (2 * M) * (3 * C_g ^ 2) *
          (δ⁻¹ * ∫ ε in Ioo 0 δ, ∫ x in Ioo (-M) M, shearEnergy f U ε x) := fun δ hδ ↦ by
      have hEδ := hE_int δ ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
      have hg_cont : ContinuousOn (fun z : ℝ × ℝ ↦ g z.1 z.2) (B δ) :=
        hg_cont_all.mono fun z hz ↦ hz.1.1
      have hBm : MeasurableSet (B δ) := measurableSet_Ioo.prod measurableSet_Ioo
      have hbox_ne : (volume.prod volume) (B δ) ≠ ⊤ := by
        rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
      have hg_sq_le : ∀ z ∈ B δ, ‖g z.1 z.2‖ ^ 2 ≤ 3 * C_g ^ 2 * shearEnergy f U z.1 z.2 :=
        fun z hz ↦ by
          set a := ‖shearVal f U z.2 z.1‖; set b := ‖shearDx f U z.2 z.1‖
          set c := ‖shearDs f U z.2 z.1‖
          have h2 : (a + b + c) ^ 2 ≤ 3 * shearEnergy f U z.1 z.2 := by
            dsimp only [shearEnergy]
            nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
          exact ((pow_le_pow_left₀ (norm_nonneg _) (hg_bd z.1 hz.1.1 z.2) 2).trans
            ((mul_pow _ _ 2).trans_le (mul_le_mul_of_nonneg_left h2 (sq_nonneg C_g)))).trans_eq
            (by ring)
      have hg_sq_int : IntegrableOn (fun z : ℝ × ℝ ↦ ‖g z.1 z.2‖ ^ 2) (B δ)
          (volume.prod volume) := (hEδ.const_mul (3 * C_g ^ 2)).mono'
        ((hg_cont.norm.pow 2).aestronglyMeasurable hBm) <| by
          filter_upwards [ae_restrict_mem hBm] with z hz
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hg_sq_le z hz
      have hg_int : IntegrableOn (fun z : ℝ × ℝ ↦ g z.1 z.2) (B δ) (volume.prod volume) :=
        (hg_sq_int.add (integrableOn_const (C := (1 : ℝ)) hbox_ne)).mono'
          (hg_cont.aestronglyMeasurable hBm) <| Filter.Eventually.of_forall fun z ↦ by
            dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖g z.1 z.2‖ - 1)]
      have h1 : ‖(δ⁻¹ : ℂ) * ∫ ε in Ioo 0 δ, - ∫ x in Ioo (-M) M, g ε x‖ ≤
          δ⁻¹ * ∫ z in B δ, ‖g z.1 z.2‖ ∂(volume.prod volume) := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.1.le]
        have hgi : Integrable (fun z : ℝ × ℝ ↦ g z.1 z.2)
            ((volume.restrict (Ioo 0 δ)).prod (volume.restrict (Ioo (-M) M))) := by
          rw [Measure.prod_restrict]; exact hg_int
        refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
          ((integral_mono hgi.integral_prod_left.neg.norm hgi.norm.integral_prod_left fun ε ↦ by
            dsimp; rw [norm_neg]; exact norm_integral_le_integral_norm _).trans_eq
            (setIntegral_prod (fun z : ℝ × ℝ ↦ ‖g z.1 z.2‖) hg_int.norm).symm))
          (inv_nonneg.mpr hδ.1.le)
      have hCS := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq
        (fun z : ℝ × ℝ ↦ ‖g z.1 z.2‖) (B δ) hbox_ne hg_sq_int
      rw [show (volume.prod volume).real (B δ) = δ * (2 * M) by
        rw [MeasureTheory.measureReal_def, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
          sub_zero, sub_neg_eq_add, two_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hδ.1.le, ENNReal.toReal_ofReal (by linarith)]] at hCS
      have hle : ∫ z in B δ, ‖g z.1 z.2‖ ^ 2 ∂(volume.prod volume) ≤
          (3 * C_g ^ 2) * ∫ ε in Ioo 0 δ, ∫ x in Ioo (-M) M, shearEnergy f U ε x := by
        rw [← setIntegral_prod (fun z : ℝ × ℝ ↦ shearEnergy f U z.1 z.2) hEδ, ← integral_const_mul]
        exact setIntegral_mono_on hg_sq_int (hEδ.const_mul (3 * C_g ^ 2)) hBm hg_sq_le
      have h2 := ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)).trans
        (mul_le_mul_of_nonneg_left hCS (sq_nonneg _))
      rw [show δ⁻¹ ^ 2 * (δ * (2 * M) * ∫ z in B δ, ‖g z.1 z.2‖ ^ 2 ∂(volume.prod volume)) =
          (2 * M) * (δ⁻¹ * ∫ z in B δ, ‖g z.1 z.2‖ ^ 2 ∂(volume.prod volume)) by
        rw [sq, mul_assoc, mul_assoc, ← mul_assoc δ⁻¹ δ, inv_mul_cancel₀ hδ.1.ne', one_mul]; ring]
        at h2
      exact h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle
        (inv_nonneg.mpr hδ.1.le)) (by positivity)).trans_eq (by ring))
    have hnsq0 : Filter.Tendsto
        (fun δ : ℝ ↦ ‖(δ⁻¹ : ℂ) * ∫ ε in Ioo 0 δ, - ∫ x in Ioo (-M) M, g ε x‖ ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ((hE_lim.const_mul ((2 * M) * (3 * C_g ^ 2))).trans (by rw [mul_zero]))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hs₂) hnorm_sq_bound)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (((Real.continuous_sqrt.tendsto 0).comp
      hnsq0).congr' (Eventually.of_forall fun δ ↦ Real.sqrt_sq (norm_nonneg _)) |>.trans (by simp))
  have hLHS_eq_RHS : (fun δ : ℝ ↦ (δ⁻¹ : ℂ) * ∫ ε in Ioo 0 δ, L ε) =ᶠ[nhdsWithin 0 (Ioi 0)]
      (fun δ : ℝ ↦ (δ⁻¹ : ℂ) * ∫ ε in Ioo 0 δ, - ∫ x in Ioo (-M) M, g ε x) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hs₂) fun δ hδ ↦ congrArg ((δ⁻¹ : ℂ) * ·)
      (setIntegral_congr_fun measurableSet_Ioo fun ε hε ↦
        h_ibp ε ⟨hε.1, lt_of_lt_of_le (hε.2.trans hδ.2) (min_le_right _ _)⟩)
  exact tendsto_nhds_unique (hLHS_lim.congr' hLHS_eq_RHS) hRHS_lim

/-! ### 5. Main Uniqueness and Well-Posedness Theorems -/

/-- **Uniqueness for the homogeneous quasi-periodic grating problem:** for every `Λ > 0`,
`C²` `Λ`-periodic grating profile `f < h`, wavenumber `κ > 0`, and Floquet exponent `α ∈ ℝ`,
the only solution `u ∈ QuasiPeriodicGratingH1 hf.continuous Λ h α` of
`∀ v, gratingSesqForm hf.continuous hΛ h α κ u v = 0` is `u = 0`. -/
theorem eq_zero_of_gratingSesqForm_eq_zero {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) {κ : ℝ} (hκ : 0 < κ)
    (α : ℝ) (u : QuasiPeriodicGratingH1 hf.continuous Λ h α)
    (h_sesq : ∀ v : QuasiPeriodicGratingH1 hf.continuous Λ h α,
      gratingSesqForm hf.continuous hΛ h α κ u v = 0) : u = 0 := by
  have hprop : ∀ n : ℤ, |quasiFreq Λ α n| < κ →
      (gratingTopTrace hf.continuous hΛ h α u).coeff n = 0 := fun _ hn ↦
    propagating_coeff_eq_zero_of_gratingSesqForm_self_eq_zero hf.continuous hΛ (h_sesq u) hn
  obtain ⟨U, hU_an, hU_pde, hU_qp, hU_eq, hU_ray⟩ :=
    exists_analytic_glued_of_gratingSesqForm_eq_zero hΛ hf.continuous hf_per hfh α κ u h_sesq
  have hweak := isWeakHelmholtzOn_zeroExtension hΛ hf hf_per hfh hκ u
    hU_an.contDiffOn_of_completeSpace hU_pde hU_qp hU_eq hprop hU_ray
  let x₀ : E₂ := Elasticity.planarRealVecMk 0 (f 0 - 1)
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (continuous_coord_gu 1) (hf.continuous.comp (continuous_coord_gu 0)))
    x₀ (by simp [x₀])
  have hzero_univ := hweak.ae_eq_zero_of_isPreconnected_of_ae_eq_zero_ball isPreconnected_univ
    (mem_univ x₀) hr <| by
      filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
      exact ite_eq_right_iff.mpr fun hnot ↦ ((hr_ball hp).asymm hnot).elim
  rw [Opens.coe_top, Measure.restrict_univ] at hzero_univ
  let Ω := gratingCellOpens hf.continuous Λ h
  have hcell_zero : (MagneticSchrodinger.ComplexW12.toLp u.val : E₂ → ℂ) =ᵐ[volume.restrict Ω]
      0 := by
    filter_upwards [ae_restrict_of_ae (s := (Ω : Set E₂)) hzero_univ,
      ae_restrict_of_ae_restrict_of_subset (coe_gratingCellOpens hf.continuous Λ h).le hU_eq,
      ae_restrict_mem Ω.isOpen.measurableSet] with p hp0 hpU hpcell
    have hgt : f (p 0) < p 1 :=
      (mem_gratingCell_iff.mp ((mem_gratingCellOpens_iff hf.continuous Λ h).mp hpcell)).2.2.1
    rw [← hpU, ← (ite_eq_left_iff (x := U p) (y := 0)).mpr fun hn ↦ (hn hgt).elim, hp0]
  have hlp0 : MagneticSchrodinger.ComplexW12.toLp u.val = 0 := Lp.ext <| by
    filter_upwards [hcell_zero, Lp.coeFn_zero ℂ 2 (volume.restrict (Ω : Set E₂))] with p h1 h2
    rw [h1, h2]
  exact Subtype.ext (MagneticSchrodinger.ComplexW12.toLp_injective (by simpa using hlp0))

/-- **Unconditional unique variational solvability of `gratingSesqForm`:** for every `Λ > 0`,
`C²` `Λ`-periodic profile `f < h`, wavenumber `κ > 0`, `α ∈ ℝ`, and continuous conjugate-linear
functional `φ : QuasiPeriodicGratingH1 hf.continuous Λ h α →L⋆[ℂ] ℂ`, there exists a unique
`u` satisfying `∀ v, gratingSesqForm hf.continuous hΛ h α κ u v = φ v`. -/
theorem existsUnique_gratingSesqForm {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) {κ : ℝ} (hκ : 0 < κ)
    (α : ℝ) (φ : QuasiPeriodicGratingH1 hf.continuous Λ h α →L⋆[ℂ] ℂ) :
    ∃! u : QuasiPeriodicGratingH1 hf.continuous Λ h α,
      ∀ v : QuasiPeriodicGratingH1 hf.continuous Λ h α,
        gratingSesqForm hf.continuous hΛ h α κ u v = φ v :=
  existsUnique_gratingSesqForm_of_ker_eq_bot hΛ hf hfh α κ
    (fun u h_sesq ↦ eq_zero_of_gratingSesqForm_eq_zero hΛ hf hf_per hfh hκ α u h_sesq) φ

/-- **Unconditional well-posedness of the periodic grating boundary value problem:** for every
`Λ > 0`, `C²` `Λ`-periodic profile `f < h`, wavenumber `κ > 0`, `α ∈ ℝ`, and top-boundary datum
`ρ ∈ H^{-1/2}`, there exists a unique variational solution `u ∈ QuasiPeriodicGratingH1` satisfying
`∀ v, gratingSesqForm hf.continuous hΛ h α κ u v = gratingBoundaryRhs hf.continuous hΛ h α ρ v`. -/
theorem existsUnique_gratingBoundaryProblem {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) {κ : ℝ} (hκ : 0 < κ)
    (α : ℝ) (ρ : TauCeti.CircleSobolev (-1 / 2) ℂ) :
    ∃! u : QuasiPeriodicGratingH1 hf.continuous Λ h α,
      ∀ v : QuasiPeriodicGratingH1 hf.continuous Λ h α,
        gratingSesqForm hf.continuous hΛ h α κ u v = gratingBoundaryRhs hf.continuous hΛ h α ρ v :=
  existsUnique_gratingSesqForm hΛ hf hf_per hfh hκ α (gratingBoundaryRhs hf.continuous hΛ h α ρ)

end PeriodicGrating

end
