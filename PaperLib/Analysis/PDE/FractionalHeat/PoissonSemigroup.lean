module

public import PaperLib.Analysis.PDE.FractionalHeat.PrincipalValue
public import PaperLib.Analysis.UpperHalfSpaceCarleson.Defs

import PaperLib.Analysis.UpperHalfSpaceCarleson.PoissonRepresentation
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic

/-!
# Forward Cauchy–Poisson Semigroup Solver for the 1D Fractional Heat Equation

Analytical properties of the forward Cauchy–Poisson semigroup extension
`P_τ[ν](x, t) = cauchyPoissonSemigroup1D τ ν x t` for continuous initial data `ν : ℝ → ℝ` in the
weighted Cauchy tail class `MemCauchyTail1D`:

1. **Identification with the 1D Euclidean Poisson extension**: exact equivalence between
   `cauchyHeatKernel1D x t` and `MeasureTheory.poissonKernel t` on `EuclideanSpace ℝ (Fin 1)`, and
   between `cauchyPoissonSemigroup1D τ ν x t` (`τ < t`) and `MeasureTheory.poissonExtension` at
   height `t - τ`.
2. **Joint continuity, smoothness, and harmonicity**: joint continuity of `P_τ[ν]` on
   `ℝ × [τ, ∞)` (combining interior continuity on `ℝ × (τ, ∞)` with boundary convergence at
   `t = τ⁺`), joint `C^∞` regularity and harmonicity `∂_x² P_τ[ν] + ∂_t² P_τ[ν] = 0` on
   `ℝ × (τ, ∞)`.
3. **Weighted tail persistence and fractional heat equation**: preservation of `MemCauchyTail1D`
   for all `t ≥ τ` via the Chapman–Kolmogorov semigroup identity and Tonelli's theorem,
   differentiation under the integral sign in `t`, Fubini interchange on the folded
   second-difference integral yielding `(-Δ)_{PV}^{1/2} (P_τ[ν](·, t))(x) = -∂_t P_τ[ν](x, t)`,
   global strong solution regularity on `ℝ × [τ, ∞)`, smooth solution regularity of `P_0[ν]` on
   `ℝ × (0, T)`, and the strict positivity principle.

## Main declarations

* `PaperLib.PDE.cauchyHeatKernel1D_eq_poissonKernel1D`,
  `PaperLib.PDE.cauchyPoissonSemigroup1D_eq_poissonExtension1D`
* `PaperLib.PDE.continuousOn_cauchyPoissonSemigroup1D`
* `PaperLib.PDE.contDiffOn_cauchyPoissonSemigroup1D`,
  `PaperLib.PDE.cauchyPoissonSemigroup1D_harmonic`
* `PaperLib.PDE.MemCauchyTail1D.cauchyPoissonSemigroup1D`
* `PaperLib.PDE.hasDerivAt_cauchyPoissonSemigroup1D_time`
* `PaperLib.PDE.hasPVHalfLaplacian1DAt_cauchyPoissonSemigroup1D`
* `PaperLib.PDE.isGlobalStrongFracHeatSolution1D_cauchyPoissonSemigroup1D`
* `PaperLib.PDE.isSmoothFracHeatSolution1D_cauchyPoissonSemigroup1D_zero`
* `PaperLib.PDE.cauchyPoissonSemigroup1D_pos`

## References

* Mateusz Dembny, Mikołaj Sierżęga, *A sharp Harnack bound for a nonlocal heat equation*,
  arXiv:2303.08186 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Module Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace PaperLib.PDE

/-! ### 1. Identification with the 1D Euclidean Poisson kernel and extension -/

section PoissonBridge

private abbrev Euc1 := EuclideanSpace ℝ (Fin 1)

private def euc1 : Euc1 ≃ₗᵢ[ℝ] ℝ :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm

private lemma euc1_symm_apply (x : ℝ) : euc1.symm x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x) := by
  ext i
  fin_cases i
  change (OrthonormalBasis.singleton (Fin 1) ℝ).repr x 0 = x
  simp

private lemma euc1_apply (y : Euc1) : euc1 y = y 0 := by
  have h : euc1.symm (y 0) = y := by
    ext i
    fin_cases i
    rw [euc1_symm_apply]
    rfl
  exact (congrArg euc1 h).symm.trans (euc1.apply_symm_apply (y 0))

private lemma norm_euc1_symm (x : ℝ) : ‖euc1.symm x‖ = |x| := by
  rw [euc1.symm.norm_map, Real.norm_eq_abs]

private lemma finrank_euc1 : finrank ℝ Euc1 = 1 := by
  simp

private lemma euc1_sub_symm (x : ℝ) (z : Euc1) :
    WithLp.toLp 2 (fun _ : Fin 1 ↦ x) - z = euc1.symm (x - euc1 z) := by
  ext i
  fin_cases i
  simp [euc1_apply, euc1_symm_apply]

private lemma continuous_cauchyHeatKernel1D {r : ℝ} (hr : 0 < r) :
    Continuous (fun x : ℝ ↦ cauchyHeatKernel1D x r) := by
  have hfun : (fun x : ℝ ↦ cauchyHeatKernel1D x r) =
      fun x ↦ r / (Real.pi * (r ^ 2 + x ^ 2)) :=
    funext (cauchyHeatKernel1D_eq_div hr.ne')
  rw [hfun]
  exact Continuous.div continuous_const (by fun_prop) fun _ ↦ by positivity

/-- Identification of the 1D Cauchy–Poisson heat kernel `cauchyHeatKernel1D x t` with the
Euclidean Poisson kernel `MeasureTheory.poissonKernel t` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem cauchyHeatKernel1D_eq_poissonKernel1D (x t : ℝ) :
    cauchyHeatKernel1D x t =
      MeasureTheory.poissonKernel t (WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) := by
  rw [MeasureTheory.poissonKernel_def, finrank_euc1]
  push_cast
  have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ x)‖ = |x| := by
    simpa [euc1_symm_apply] using norm_euc1_symm x
  have hexp : -(((1 : ℝ) + 1) / 2) = -1 := by norm_num
  rw [hnorm, hexp, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, one_mul,
    Real.rpow_neg_one, Real.rpow_neg_one]
  by_cases ht : t = 0
  · subst ht
    simp
  · rw [cauchyHeatKernel1D_eq_div ht, sq_abs]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden : t ^ 2 + x ^ 2 ≠ 0 := by positivity
    field_simp [hpi, ht, hden]
    ring

private lemma cauchyHeatKernel1D_eq_poissonKernel_euc1 (x t : ℝ) :
    cauchyHeatKernel1D x t = MeasureTheory.poissonKernel t (euc1.symm x) := by
  rw [cauchyHeatKernel1D_eq_poissonKernel1D, euc1_symm_apply]

/-- For `τ < t`, `cauchyPoissonSemigroup1D τ ν x t` coincides with the Euclidean Poisson extension
`MeasureTheory.poissonExtension` of `y ↦ ν (y 0)` on `EuclideanSpace ℝ (Fin 1)` at height
`t - τ`. -/
theorem cauchyPoissonSemigroup1D_eq_poissonExtension1D {τ t : ℝ} (ht : τ < t) (ν : ℝ → ℝ)
    (x : ℝ) :
    cauchyPoissonSemigroup1D τ ν x t =
      MeasureTheory.poissonExtension (fun y : EuclideanSpace ℝ (Fin 1) ↦ ν (y 0))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) (t - τ) := by
  rw [cauchyPoissonSemigroup1D_of_lt ht, MeasureTheory.poissonExtension_def]
  have hcomp : (fun z : Euc1 ↦
      MeasureTheory.poissonKernel (t - τ) (WithLp.toLp 2 (fun _ : Fin 1 ↦ x) - z) * ν (z 0)) =
      fun z : Euc1 ↦ cauchyHeatKernel1D (x - euc1 z) (t - τ) * ν (euc1 z) := by
    ext z
    rw [euc1_sub_symm, ← cauchyHeatKernel1D_eq_poissonKernel_euc1, euc1_apply]
  rw [hcomp]
  exact (euc1.measurePreserving.integral_comp euc1.toHomeomorph.measurableEmbedding
    (fun y : ℝ ↦ cauchyHeatKernel1D (x - y) (t - τ) * ν y)).symm

private lemma cauchyPoissonSemigroup1D_eq_poissonExtension_euc1 {τ t : ℝ} (ht : τ < t) (ν : ℝ → ℝ)
    (x : ℝ) :
    cauchyPoissonSemigroup1D τ ν x t =
      MeasureTheory.poissonExtension (ν ∘ euc1) (euc1.symm x) (t - τ) := by
  rw [cauchyPoissonSemigroup1D_eq_poissonExtension1D ht, euc1_symm_apply]
  congr 1

private lemma memCauchyTail1D_to_poissonTail {ν : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable ν volume) (htail : MemCauchyTail1D ν) :
    Integrable (fun z : Euc1 ↦
      (1 + ‖z‖) ^ (-((finrank ℝ Euc1 : ℝ) + 1)) * |(ν ∘ euc1) z|) volume := by
  have hreal : Integrable (fun y : ℝ ↦ (1 + |y|) ^ (-2 : ℝ) * |ν y|) volume := by
    refine htail.abs.integrable.mono'
      ((((continuous_const.add continuous_abs).rpow_const fun y ↦
        Or.inl (by positivity : 1 + |y| ≠ 0)).aestronglyMeasurable).mul
        hmeas.norm) (Eventually.of_forall fun y ↦ ?_)
    have hw_nn : 0 ≤ (1 + |y|) ^ (-2 : ℝ) := Real.rpow_nonneg (by positivity) _
    have h1y_pos : 0 < 1 + y ^ 2 := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hw_nn (abs_nonneg _)), div_eq_mul_inv, mul_comm (|ν y|)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    exact inv_anti₀ h1y_pos (by nlinarith [sq_abs y, abs_nonneg y])
  have hcomp := (euc1.measurePreserving.integrable_comp_emb euc1.toHomeomorph.measurableEmbedding
    (g := fun y : ℝ ↦ (1 + |y|) ^ (-2 : ℝ) * |ν y|)).mpr hreal
  refine hcomp.congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_def]
  rw [finrank_euc1, ← euc1.norm_map, Real.norm_eq_abs]
  norm_num

private lemma aestronglyMeasurable_comp_euc1 {ν : ℝ → ℝ} (hcont : Continuous ν) :
    AEStronglyMeasurable (ν ∘ euc1) volume :=
  (hcont.comp euc1.continuous).aestronglyMeasurable

private lemma integrable_cauchyHeatKernel1D_mul_of_tail {ν : ℝ → ℝ} (hcont : Continuous ν)
    (htail : MemCauchyTail1D ν) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y : ℝ ↦ cauchyHeatKernel1D (x - y) r * ν y) volume := by
  have heuc := MeasureTheory.integrable_poissonKernel_mul_of_tail
    (aestronglyMeasurable_comp_euc1 hcont)
    (memCauchyTail1D_to_poissonTail hcont.aestronglyMeasurable htail) (euc1.symm x) hr
  have hreal := (euc1.symm.measurePreserving.integrable_comp_emb
    euc1.symm.toHomeomorph.measurableEmbedding).mpr heuc
  refine hreal.congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← map_sub, ← cauchyHeatKernel1D_eq_poissonKernel_euc1, LinearIsometryEquiv.apply_symm_apply]

end PoissonBridge

/-! ### 2. Joint continuity on `ℝ × [τ, ∞)` -/

section Continuity

private def embedUpperHalf1D (τ : ℝ) (p : ℝ × ℝ) : WithLp 2 (Euc1 × ℝ) :=
  WithLp.toLp 2 (euc1.symm p.1, p.2 - τ)

private lemma continuous_embedUpperHalf1D (τ : ℝ) : Continuous (embedUpperHalf1D τ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Euc1 ℝ).symm.continuous.comp
    ((euc1.symm.continuous.comp continuous_fst).prodMk (continuous_snd.sub continuous_const))

private lemma embedUpperHalf1D_mem_upperHalfSpace {τ : ℝ} {p : ℝ × ℝ} (hp : τ < p.2) :
    embedUpperHalf1D τ p ∈ MeasureTheory.upperHalfSpaceSet Euc1 := by
  rw [MeasureTheory.mem_upperHalfSpaceSet_iff]
  exact sub_pos.mpr hp

private lemma continuousOn_cauchyPoissonSemigroup1D_Ioi {ν : ℝ → ℝ} (hcont : Continuous ν)
    (htail : MemCauchyTail1D ν) (τ : ℝ) :
    ContinuousOn (Function.uncurry (cauchyPoissonSemigroup1D τ ν)) (univ ×ˢ Ioi τ) := by
  have hP := MeasureTheory.continuousOn_poissonExtension_of_tail
    (aestronglyMeasurable_comp_euc1 hcont)
    (memCauchyTail1D_to_poissonTail hcont.aestronglyMeasurable htail)
  refine (hP.comp (continuous_embedUpperHalf1D τ).continuousOn fun p hp ↦
    embedUpperHalf1D_mem_upperHalfSpace (mem_prod.mp hp).2).congr fun p hp ↦ ?_
  dsimp only [Function.uncurry, Function.comp_def]
  rw [MeasureTheory.toUpperHalfSpace_apply]
  exact cauchyPoissonSemigroup1D_eq_poissonExtension_euc1 (mem_prod.mp hp).2 ν p.1

/-- Joint continuity of the forward Cauchy–Poisson semigroup extension `P_τ[ν]` on
`ℝ × [τ, ∞)` for continuous initial data `ν` in `MemCauchyTail1D`. -/
theorem continuousOn_cauchyPoissonSemigroup1D {ν : ℝ → ℝ} (hcont : Continuous ν)
    (htail : MemCauchyTail1D ν) (τ : ℝ) :
    ContinuousOn (Function.uncurry (cauchyPoissonSemigroup1D τ ν)) (Set.univ ×ˢ Set.Ici τ) := by
  intro p hp
  rcases eq_or_lt_of_le (mem_Ici.mp hp.2) with hτ | hlt
  · have hp_eq : p = (p.1, τ) := Prod.ext rfl hτ.symm
    rw [hp_eq]
    have hval : Function.uncurry (cauchyPoissonSemigroup1D τ ν) (p.1, τ) = ν p.1 := by
      simp [Function.uncurry]
    rw [ContinuousWithinAt, hval]
    have hunion : (univ : Set ℝ) ×ˢ Ici τ = (univ ×ˢ {τ}) ∪ (univ ×ˢ Ioi τ) := by
      ext ⟨y, s⟩
      simp [le_iff_eq_or_lt, eq_comm]
    rw [hunion, nhdsWithin_union]
    refine Filter.Tendsto.sup ?_ ?_
    · have hcont_fst : ContinuousAt (fun q : ℝ × ℝ ↦ ν q.1) (p.1, τ) :=
        (hcont.comp continuous_fst).continuousAt
      refine (hcont_fst.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hqτ : q.2 = τ := mem_singleton_iff.mp hq.2
      simp [Function.uncurry, hqτ]
    · have htend_bdry := MeasureTheory.tendsto_poissonExtension_of_continuousAt_of_tail
        (aestronglyMeasurable_comp_euc1 hcont)
        (memCauchyTail1D_to_poissonTail hcont.aestronglyMeasurable htail)
        ((hcont.comp euc1.continuous).continuousAt (x := euc1.symm p.1))
      have hlim : (ν ∘ euc1) (euc1.symm p.1) = ν p.1 := by simp
      rw [hlim] at htend_bdry
      have hmap_tend : Tendsto (embedUpperHalf1D τ) (𝓝[univ ×ˢ Ioi τ] (p.1, τ))
          (𝓝[MeasureTheory.upperHalfSpaceSet Euc1] WithLp.toLp 2 (euc1.symm p.1, (0 : ℝ))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc := ((continuous_embedUpperHalf1D τ).continuousAt (x := (p.1, τ))).tendsto
          have h0 : embedUpperHalf1D τ (p.1, τ) = WithLp.toLp 2 (euc1.symm p.1, (0 : ℝ)) := by
            simp [embedUpperHalf1D]
          rw [h0] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with q hq
          exact embedUpperHalf1D_mem_upperHalfSpace hq.2
      refine (htend_bdry.comp hmap_tend).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      change MeasureTheory.poissonExtension (ν ∘ euc1) (euc1.symm q.1) (q.2 - τ) =
        cauchyPoissonSemigroup1D τ ν q.1 q.2
      rw [cauchyPoissonSemigroup1D_eq_poissonExtension_euc1 hq.2]
  · have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi τ) := isOpen_univ.prod isOpen_Ioi
    exact ((continuousOn_cauchyPoissonSemigroup1D_Ioi hcont htail τ).continuousAt
      (hopen.mem_nhds ⟨mem_univ p.1, hlt⟩)).continuousWithinAt

end Continuity

/-! ### 3. Smoothness and harmonicity on `ℝ × (τ, ∞)` -/

section SmoothAndHarmonic

/-- Joint `C^∞` regularity of `P_τ[ν]` on `ℝ × (τ, ∞)` for continuous initial data `ν` in
`MemCauchyTail1D`. -/
theorem contDiffOn_cauchyPoissonSemigroup1D {ν : ℝ → ℝ} (hcont : Continuous ν)
    (htail : MemCauchyTail1D ν) (τ : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (cauchyPoissonSemigroup1D τ ν)) (Set.univ ×ˢ Set.Ioi τ) := by
  have hharm := MeasureTheory.isHarmonicOnUpperHalfSpace_poissonExtension_of_tail
    (aestronglyMeasurable_comp_euc1 hcont)
    (memCauchyTail1D_to_poissonTail hcont.aestronglyMeasurable htail)
  have hcd_top : ContDiffOn ℝ ⊤
      (MeasureTheory.toUpperHalfSpace (MeasureTheory.poissonExtension (ν ∘ euc1)))
      (MeasureTheory.upperHalfSpaceSet Euc1) :=
    (MeasureTheory.isHarmonicOnUpperHalfSpace_iff.mp hharm).analyticOnNhd.contDiffOn
      (MeasureTheory.isOpen_upperHalfSpaceSet Euc1).uniqueDiffOn
  have hcd_emb : ContDiff ℝ ⊤ (embedUpperHalf1D τ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Euc1 ℝ).symm.contDiff.comp
      ((euc1.symm.contDiff.comp contDiff_fst).prodMk (contDiff_snd.sub contDiff_const))
  have hcomp : ContDiffOn ℝ ∞
      (MeasureTheory.toUpperHalfSpace (MeasureTheory.poissonExtension (ν ∘ euc1)) ∘
        embedUpperHalf1D τ) (univ ×ˢ Ioi τ) :=
    (hcd_top.of_le (by simp)).comp (hcd_emb.contDiffOn.of_le (by simp)) fun _ hp ↦
      embedUpperHalf1D_mem_upperHalfSpace (mem_prod.mp hp).2
  refine hcomp.congr fun p hp ↦ ?_
  dsimp only [Function.uncurry, Function.comp_def]
  rw [MeasureTheory.toUpperHalfSpace_apply]
  exact cauchyPoissonSemigroup1D_eq_poissonExtension_euc1 (mem_prod.mp hp).2 ν p.1

private abbrev SpaceTime1D := WithLp 2 (Euc1 × ℝ)

private def spaceTimeBasisVec (i : Fin 2) : SpaceTime1D :=
  match i with
  | 0 => WithLp.toLp 2 (euc1.symm 1, (0 : ℝ))
  | 1 => WithLp.toLp 2 ((0 : Euc1), (1 : ℝ))

private lemma orthonormal_spaceTimeBasisVec : Orthonormal ℝ spaceTimeBasisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [spaceTimeBasisVec]

private lemma finrank_spaceTime1D : finrank ℝ SpaceTime1D = Fintype.card (Fin 2) := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ Euc1 ℝ).toLinearEquiv.finrank_eq,
    Module.finrank_prod, finrank_euc1, Module.finrank_self, Fintype.card_fin]

private def spaceTimeOrthonormalBasis : OrthonormalBasis (Fin 2) ℝ SpaceTime1D :=
  (basisOfLinearIndependentOfCardEqFinrank orthonormal_spaceTimeBasisVec.linearIndependent
    finrank_spaceTime1D.symm).toOrthonormalBasis (by simpa using orthonormal_spaceTimeBasisVec)

private lemma iteratedDeriv_two_line_eval {U : SpaceTime1D → ℝ} {z₀ v : SpaceTime1D}
    (hU : ContDiffAt ℝ 3 U z₀) :
    iteratedDeriv 2 (fun r : ℝ ↦ U (z₀ + r • v)) 0 =
      fderiv ℝ (fun w : SpaceTime1D ↦ fderiv ℝ U w v) z₀ v := by
  have hline : ContDiff ℝ ⊤ (fun r : ℝ ↦ z₀ + r • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hderiv_line : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ z₀ + s • v) v r := fun r ↦ by
    simpa using ((hasDerivAt_id' r).smul_const v).const_add z₀
  have hd1_nhds : ∀ᶠ r in 𝓝 (0 : ℝ),
      deriv (fun s : ℝ ↦ U (z₀ + s • v)) r = fderiv ℝ U (z₀ + r • v) v := by
    have hnhds : ∀ᶠ w in 𝓝 z₀, ContDiffAt ℝ 3 U w := hU.eventually (by norm_num)
    filter_upwards [(hline.continuous.continuousAt (x := 0)).eventually
      (by simpa using hnhds)] with r hr
    exact ((hr.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
      (hderiv_line r)).deriv
  have hfd_diff : DifferentiableAt ℝ (fun w : SpaceTime1D ↦ fderiv ℝ U w v) z₀ := by
    have hfd_cd : ContDiffAt ℝ 2 (fderiv ℝ U) z₀ :=
      hU.fderiv_right (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z₀ hfd_cd).differentiableAt
      (by norm_num)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    Filter.EventuallyEq.deriv_eq hd1_nhds]
  have hz0 : z₀ + (0 : ℝ) • v = z₀ := by simp
  have hcomp2 := (hz0 ▸ hfd_diff.hasFDerivAt).comp_hasDerivAt 0 (hderiv_line 0)
  simpa [Function.comp_def, hz0] using hcomp2.deriv

/-- Harmonicity `∂_x² P_τ[ν] + ∂_t² P_τ[ν] = 0` on `ℝ × (τ, ∞)` for continuous initial data `ν`
in `MemCauchyTail1D`. -/
theorem cauchyPoissonSemigroup1D_harmonic {ν : ℝ → ℝ} (hcont : Continuous ν)
    (htail : MemCauchyTail1D ν) (τ x : ℝ) {t : ℝ} (ht : τ < t) :
    iteratedDeriv 2 (fun y ↦ cauchyPoissonSemigroup1D τ ν y t) x +
      iteratedDeriv 2 (fun s ↦ cauchyPoissonSemigroup1D τ ν x s) t = 0 := by
  obtain ⟨U, hU_def⟩ : ∃ U : SpaceTime1D → ℝ,
      U = MeasureTheory.toUpperHalfSpace (MeasureTheory.poissonExtension (ν ∘ euc1)) :=
    ⟨_, rfl⟩
  obtain ⟨z₀, hz₀_def⟩ : ∃ z₀ : SpaceTime1D,
      z₀ = WithLp.toLp 2 (euc1.symm x, t - τ) :=
    ⟨_, rfl⟩
  have hz₀_mem : z₀ ∈ MeasureTheory.upperHalfSpaceSet Euc1 := by
    rw [hz₀_def]
    exact sub_pos.mpr ht
  have hharm := MeasureTheory.isHarmonicOnUpperHalfSpace_poissonExtension_of_tail
    (aestronglyMeasurable_comp_euc1 hcont)
    (memCauchyTail1D_to_poissonTail hcont.aestronglyMeasurable htail)
  have hharm_at : HarmonicAt U z₀ := by
    rw [hU_def]
    exact (MeasureTheory.isHarmonicOnUpperHalfSpace_iff.mp hharm) z₀ hz₀_mem
  have hlap0 : Δ U z₀ = 0 := hharm_at.2.eq_of_nhds
  have hU_cd3 : ContDiffAt ℝ 3 U z₀ :=
    ((hharm_at.analyticAt.contDiffAt).of_le le_top)
  have hfd_cd2 : ContDiffAt ℝ 2 (fderiv ℝ U) z₀ :=
    hU_cd3.fderiv_right (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply spaceTimeOrthonormalBasis
    (hfd_cd2.differentiableAt (by norm_num)), Fin.sum_univ_two] at hlap0
  have hb0 : spaceTimeOrthonormalBasis 0 = spaceTimeBasisVec 0 := by
    simp [spaceTimeOrthonormalBasis]
  have hb1 : spaceTimeOrthonormalBasis 1 = spaceTimeBasisVec 1 := by
    simp [spaceTimeOrthonormalBasis]
  rw [hb0, hb1] at hlap0
  have hx_eq : iteratedDeriv 2 (fun y ↦ cauchyPoissonSemigroup1D τ ν y t) x =
      fderiv ℝ (fun w : SpaceTime1D ↦ fderiv ℝ U w (spaceTimeBasisVec 0)) z₀
        (spaceTimeBasisVec 0) := by
    rw [← iteratedDeriv_two_line_eval hU_cd3]
    have hfun : (fun y ↦ cauchyPoissonSemigroup1D τ ν y t) =
        fun y ↦ U (z₀ + (y - x) • spaceTimeBasisVec 0) := by
      ext y
      have hpt : z₀ + (y - x) • spaceTimeBasisVec 0 = WithLp.toLp 2 (euc1.symm y, t - τ) := by
        rw [hz₀_def]
        apply (WithLp.equiv 2 (Euc1 × ℝ)).injective
        ext <;> simp [spaceTimeBasisVec, euc1_symm_apply, sub_eq_add_neg]
      rw [hpt, hU_def, MeasureTheory.toUpperHalfSpace_apply]
      exact cauchyPoissonSemigroup1D_eq_poissonExtension_euc1 ht ν y
    rw [hfun, show (0 : ℝ) = x - x by ring]
    have hshift := congrFun (iteratedDeriv_comp_sub_const 2
      (fun r ↦ U (z₀ + r • spaceTimeBasisVec 0)) x) x
    exact hshift
  have ht_eq : iteratedDeriv 2 (fun s ↦ cauchyPoissonSemigroup1D τ ν x s) t =
      fderiv ℝ (fun w : SpaceTime1D ↦ fderiv ℝ U w (spaceTimeBasisVec 1)) z₀
        (spaceTimeBasisVec 1) := by
    rw [← iteratedDeriv_two_line_eval hU_cd3]
    have hev : (fun s ↦ cauchyPoissonSemigroup1D τ ν x s) =ᶠ[𝓝 t]
        fun s ↦ U (z₀ + (s - t) • spaceTimeBasisVec 1) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hpt : z₀ + (s - t) • spaceTimeBasisVec 1 = WithLp.toLp 2 (euc1.symm x, s - τ) := by
        rw [hz₀_def]
        apply (WithLp.equiv 2 (Euc1 × ℝ)).injective
        ext <;> simp [spaceTimeBasisVec]
      rw [hpt, hU_def, MeasureTheory.toUpperHalfSpace_apply]
      exact cauchyPoissonSemigroup1D_eq_poissonExtension_euc1 hs ν x
    rw [hev.iteratedDeriv_eq 2, show (0 : ℝ) = t - t by ring]
    have hshift := congrFun (iteratedDeriv_comp_sub_const 2
      (fun r ↦ U (z₀ + r • spaceTimeBasisVec 1)) t) t
    exact hshift
  rw [hx_eq, ht_eq]
  exact hlap0

end SmoothAndHarmonic

/-! ### 4. Weighted Cauchy tail persistence via Chapman–Kolmogorov and Tonelli -/

section TailPersistence

private lemma integral_cauchyHeatKernel1D_chapman {s : ℝ} (hs : 0 < s) (y : ℝ) :
    ∫ x : ℝ, cauchyHeatKernel1D (-x) 1 * cauchyHeatKernel1D (x - y) s =
      cauchyHeatKernel1D y (1 + s) := by
  have h1 : (fun x : ℝ ↦ cauchyHeatKernel1D (-x) 1 * cauchyHeatKernel1D (x - y) s) =
      fun x ↦ cauchyHeatKernel1D (0 - x) 1 * cauchyHeatKernel1D (y - x) s := by
    ext x
    rw [zero_sub, cauchyHeatKernel1D_sub_comm x y s]
  have hcomp : (fun z : Euc1 ↦
      MeasureTheory.poissonKernel 1 (0 - z) * MeasureTheory.poissonKernel s (euc1.symm y - z)) =
      fun z : Euc1 ↦ cauchyHeatKernel1D (0 - euc1 z) 1 * cauchyHeatKernel1D (y - euc1 z) s := by
    ext z
    have h0 : (0 : Euc1) - z = euc1.symm (0 - euc1 z) := by simp
    have hy : euc1.symm y - z = euc1.symm (y - euc1 z) := by simp
    rw [h0, hy, ← cauchyHeatKernel1D_eq_poissonKernel_euc1,
      ← cauchyHeatKernel1D_eq_poissonKernel_euc1]
  rw [h1, ← euc1.measurePreserving.integral_comp euc1.toHomeomorph.measurableEmbedding
    (fun x : ℝ ↦ cauchyHeatKernel1D (0 - x) 1 * cauchyHeatKernel1D (y - x) s), ← hcomp]
  have hshift : ∫ z : Euc1, MeasureTheory.poissonKernel 1 (0 - z) *
      MeasureTheory.poissonKernel s (euc1.symm y - z) =
      ∫ w : Euc1, MeasureTheory.poissonKernel 1 (euc1.symm y - w) *
        MeasureTheory.poissonKernel s w := by
    rw [← integral_sub_left_eq_self
      (fun w : Euc1 ↦ MeasureTheory.poissonKernel 1 (euc1.symm y - w) *
        MeasureTheory.poissonKernel s w) volume (euc1.symm y)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hsub : euc1.symm y - (euc1.symm y - z) = -(0 - z) := by abel
    rw [hsub, MeasureTheory.poissonKernel_neg]
  rw [hshift,
    MeasureTheory.integral_poissonKernel_mul_poissonKernel zero_lt_one hs (euc1.symm y),
    ← cauchyHeatKernel1D_eq_poissonKernel_euc1]

private lemma integrable_cauchyHeatKernel1D_mul_abs_of_tail {ν : ℝ → ℝ} (hcont : Continuous ν)
    (htail : MemCauchyTail1D ν) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y : ℝ ↦ cauchyHeatKernel1D y r * |ν y|) volume := by
  let C : ℝ := r / (Real.pi * min (r ^ 2) 1)
  refine (htail.abs.integrable.const_mul C).mono'
    (((integrable_cauchyHeatKernel1D hr).aestronglyMeasurable).mul
      hcont.abs.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  have h1y_pos : 0 < 1 + y ^ 2 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (cauchyHeatKernel1D_nonneg hr.le y) (abs_nonneg _)),
    div_eq_mul_inv, mul_comm (|ν y|), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [cauchyHeatKernel1D_eq_div hr.ne',
    show r / (Real.pi * (r ^ 2 + y ^ 2)) = r * Real.pi⁻¹ * (r ^ 2 + y ^ 2)⁻¹ by
      rw [div_eq_mul_inv, mul_inv_rev]; ring,
    show C * (1 + y ^ 2)⁻¹ = r * Real.pi⁻¹ * (min (r ^ 2) 1 * (1 + y ^ 2))⁻¹ by
      dsimp only [C]; rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev]; ring]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos (lt_min (sq_pos_of_pos hr) zero_lt_one)
    h1y_pos) ?_) (by positivity)
  have hm1 : min (r ^ 2) 1 ≤ r ^ 2 := min_le_left _ _
  have hm2 : min (r ^ 2) 1 ≤ 1 := min_le_right _ _
  nlinarith [sq_nonneg y]

/-- Preservation of the weighted Cauchy tail class `MemCauchyTail1D` along the forward
Cauchy–Poisson semigroup `t ↦ P_τ[ν](·, t)` for all `t ≥ τ`. -/
theorem MemCauchyTail1D.cauchyPoissonSemigroup1D {ν : ℝ → ℝ} (hcont : Continuous ν)
    (htail : MemCauchyTail1D ν) {τ t : ℝ} (ht : τ ≤ t) :
    MemCauchyTail1D (fun x ↦ PaperLib.PDE.cauchyPoissonSemigroup1D τ ν x t) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simpa [cauchyPoissonSemigroup1D_self] using htail
  · rw [memCauchyTail1D_iff]
    set s : ℝ := t - τ
    have hs : 0 < s := sub_pos.mpr hlt
    have hcont_u : Continuous (fun x ↦ PaperLib.PDE.cauchyPoissonSemigroup1D τ ν x t) :=
      (continuousOn_cauchyPoissonSemigroup1D hcont htail τ).comp_continuous
        (continuous_id.prodMk continuous_const) fun _ ↦ ⟨mem_univ _, mem_Ici.mpr ht⟩
    have hmeas_div : AEStronglyMeasurable
        (fun x ↦ PaperLib.PDE.cauchyPoissonSemigroup1D τ ν x t / (1 + x ^ 2)) volume :=
      (Continuous.div₀ hcont_u (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
    refine ⟨hmeas_div, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (cauchyHeatKernel1D (-p.1) 1 * (cauchyHeatKernel1D (p.1 - p.2) s * |ν p.2|))
    have hF_meas : Measurable F := by
      have hk1 : Continuous (fun p : ℝ × ℝ ↦ cauchyHeatKernel1D (-p.1) 1) :=
        (continuous_cauchyHeatKernel1D zero_lt_one).comp continuous_fst.neg
      have hk2 : Continuous (fun p : ℝ × ℝ ↦ cauchyHeatKernel1D (p.1 - p.2) s) :=
        (continuous_cauchyHeatKernel1D hs).comp (continuous_fst.sub continuous_snd)
      exact ((hk1.mul (hk2.mul (hcont.abs.comp continuous_snd))).measurable).ennreal_ofReal
    have htonelli : ∫⁻ x : ℝ, ∫⁻ y : ℝ, F (x, y) < ⊤ := by
      rw [MeasureTheory.lintegral_lintegral_swap hF_meas.aemeasurable]
      have hinner_y (y : ℝ) : ∫⁻ x : ℝ, F (x, y) =
          ENNReal.ofReal (cauchyHeatKernel1D y (1 + s) * |ν y|) := by
        have hfact : ∀ x : ℝ, F (x, y) = ENNReal.ofReal |ν y| *
            ENNReal.ofReal (cauchyHeatKernel1D (-x) 1 * cauchyHeatKernel1D (x - y) s) := fun x ↦ by
          dsimp only [F]
          rw [← ENNReal.ofReal_mul (abs_nonneg _)]
          congr 1; ring
        have hk1 : Continuous (fun x : ℝ ↦ cauchyHeatKernel1D (-x) 1) :=
          (continuous_cauchyHeatKernel1D zero_lt_one).comp continuous_neg
        have hk2 : Continuous (fun x : ℝ ↦ cauchyHeatKernel1D (x - y) s) :=
          (continuous_cauchyHeatKernel1D hs).comp (continuous_id.sub continuous_const)
        have hmeas_y : Measurable
            (fun x : ℝ ↦ ENNReal.ofReal (cauchyHeatKernel1D (-x) 1 *
              cauchyHeatKernel1D (x - y) s)) :=
          (hk1.mul hk2).measurable.ennreal_ofReal
        simp_rw [hfact, lintegral_const_mul _ hmeas_y]
        have hnn : ∀ x : ℝ, 0 ≤ cauchyHeatKernel1D (-x) 1 * cauchyHeatKernel1D (x - y) s :=
          fun x ↦ mul_nonneg (cauchyHeatKernel1D_nonneg zero_le_one _)
            (cauchyHeatKernel1D_nonneg hs.le _)
        have hint_x : Integrable
            (fun x : ℝ ↦ cauchyHeatKernel1D (-x) 1 * cauchyHeatKernel1D (x - y) s) volume := by
          refine ((integrable_cauchyHeatKernel1D_sub hs y).const_mul (Real.pi⁻¹)).mono'
            (hk1.mul hk2).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_of_nonneg (hnn x), cauchyHeatKernel1D_eq_inv_sq (-x) 1]
          have hle : (Real.pi * 1)⁻¹ * (1 + (-x) ^ 2 / 1 ^ 2)⁻¹ ≤ Real.pi⁻¹ := by
            rw [mul_one]
            exact mul_le_of_le_one_right (inv_nonneg.mpr Real.pi_pos.le)
              (inv_le_one_of_one_le₀ (by linarith [sq_nonneg (-x)]))
          calc (Real.pi * 1)⁻¹ * (1 + (-x) ^ 2 / 1 ^ 2)⁻¹ * cauchyHeatKernel1D (x - y) s
              ≤ Real.pi⁻¹ * cauchyHeatKernel1D (x - y) s :=
                mul_le_mul_of_nonneg_right hle (cauchyHeatKernel1D_nonneg hs.le _)
            _ = Real.pi⁻¹ * cauchyHeatKernel1D (y - x) s := by
                rw [cauchyHeatKernel1D_sub_comm]
        rw [← ofReal_integral_eq_lintegral_ofReal hint_x (Eventually.of_forall hnn),
          integral_cauchyHeatKernel1D_chapman hs y,
          ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
      simp_rw [hinner_y]
      have hfin := (integrable_cauchyHeatKernel1D_mul_abs_of_tail hcont htail
        (by positivity : 0 < 1 + s)).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y ↦
        mul_nonneg (cauchyHeatKernel1D_nonneg (by positivity) y) (abs_nonneg _))] at hfin
      exact hfin
    have hpt_le : ∀ x : ℝ,
        ENNReal.ofReal ‖PaperLib.PDE.cauchyPoissonSemigroup1D τ ν x t / (1 + x ^ 2)‖ ≤
          ENNReal.ofReal Real.pi * ∫⁻ y : ℝ, F (x, y) := fun x ↦ by
      have h1x_eq : (1 + x ^ 2)⁻¹ = Real.pi * cauchyHeatKernel1D (-x) 1 := by
        rw [cauchyHeatKernel1D_eq_inv_sq]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
      have habs_u : |PaperLib.PDE.cauchyPoissonSemigroup1D τ ν x t| ≤
          ∫ y : ℝ, cauchyHeatKernel1D (x - y) s * |ν y| := by
        rw [cauchyPoissonSemigroup1D_of_lt hlt, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyHeatKernel1D_pos hs _)]
      have hslice_int : Integrable (fun y : ℝ ↦ cauchyHeatKernel1D (x - y) s * |ν y|) volume :=
        integrable_cauchyHeatKernel1D_mul_of_tail hcont.abs htail.abs x hs
      have hslice_nn : ∀ y : ℝ, 0 ≤ cauchyHeatKernel1D (x - y) s * |ν y| := fun y ↦
        mul_nonneg (cauchyHeatKernel1D_nonneg hs.le _) (abs_nonneg _)
      have hmeas_slice : Measurable
          (fun y : ℝ ↦ ENNReal.ofReal (cauchyHeatKernel1D (x - y) s * |ν y|)) := by
        have hk : Continuous (fun y : ℝ ↦ cauchyHeatKernel1D (x - y) s) :=
          (continuous_cauchyHeatKernel1D hs).comp (continuous_const.sub continuous_id)
        exact (hk.mul hcont.abs).measurable.ennreal_ofReal
      have hinner_x : ENNReal.ofReal (cauchyHeatKernel1D (-x) 1 *
          ∫ y : ℝ, cauchyHeatKernel1D (x - y) s * |ν y|) = ∫⁻ y : ℝ, F (x, y) := by
        rw [ENNReal.ofReal_mul (cauchyHeatKernel1D_nonneg zero_le_one _),
          ofReal_integral_eq_lintegral_ofReal hslice_int (Eventually.of_forall hslice_nn),
          ← lintegral_const_mul _ hmeas_slice]
        refine lintegral_congr fun y ↦ ?_
        dsimp only [F]
        rw [← ENNReal.ofReal_mul (cauchyHeatKernel1D_nonneg zero_le_one _)]
      rw [← hinner_x, ← ENNReal.ofReal_mul Real.pi_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + x ^ 2), div_eq_mul_inv,
        h1x_eq]
      calc |PaperLib.PDE.cauchyPoissonSemigroup1D τ ν x t| * (Real.pi * cauchyHeatKernel1D (-x) 1)
          ≤ (∫ y : ℝ, cauchyHeatKernel1D (x - y) s * |ν y|) *
              (Real.pi * cauchyHeatKernel1D (-x) 1) :=
            mul_le_mul_of_nonneg_right habs_u
              (mul_nonneg Real.pi_pos.le (cauchyHeatKernel1D_nonneg zero_le_one _))
        _ = Real.pi * (cauchyHeatKernel1D (-x) 1 *
              ∫ y : ℝ, cauchyHeatKernel1D (x - y) s * |ν y|) := by ring
    calc ∫⁻ x : ℝ, ENNReal.ofReal ‖PaperLib.PDE.cauchyPoissonSemigroup1D τ ν x t / (1 + x ^ 2)‖
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal Real.pi * ∫⁻ y : ℝ, F (x, y) := lintegral_mono hpt_le
      _ = ENNReal.ofReal Real.pi * ∫⁻ x : ℝ, ∫⁻ y : ℝ, F (x, y) :=
          lintegral_const_mul _ (hF_meas.lintegral_prod_right')
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top htonelli

end TailPersistence

/-! ### 5. Time derivative and principal-value half-Laplacian of `P_τ[ν]` -/

section FractionalHeatEvolution

/-- Differentiation under the integral sign in `t` for `P_τ[ν](x, t)` at `t > τ`:
`∂_t P_τ[ν](x, t) = ∫ y, ∂_t k(x - y, t - τ) ν(y) dy`. -/
theorem hasDerivAt_cauchyPoissonSemigroup1D_time {ν : ℝ → ℝ} (hcont : Continuous ν)
    (htail : MemCauchyTail1D ν) (τ x : ℝ) {t : ℝ} (ht : τ < t) :
    HasDerivAt (fun s ↦ cauchyPoissonSemigroup1D τ ν x s)
      (∫ y, deriv (fun r ↦ cauchyHeatKernel1D (x - y) r) (t - τ) * ν y) t := by
  have hd_euc := MeasureTheory.hasDerivAt_poissonExtension_time_of_tail
    (aestronglyMeasurable_comp_euc1 hcont)
    (memCauchyTail1D_to_poissonTail hcont.aestronglyMeasurable htail)
    (euc1.symm x) (sub_pos.mpr ht)
  have hcomp := hd_euc.comp t ((hasDerivAt_id' t).sub_const τ)
  simp only [Function.comp_def, mul_one] at hcomp
  have hev : (fun s ↦ cauchyPoissonSemigroup1D τ ν x s) =ᶠ[𝓝 t]
      fun s ↦ MeasureTheory.poissonExtension (ν ∘ euc1) (euc1.symm x) (s - τ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact cauchyPoissonSemigroup1D_eq_poissonExtension_euc1 hs ν x
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  have hintegrand : (fun z : Euc1 ↦
      deriv (fun r ↦ MeasureTheory.poissonKernel r (euc1.symm x - z)) (t - τ) * ν (euc1 z)) =
      fun z : Euc1 ↦ deriv (fun r ↦ cauchyHeatKernel1D (x - euc1 z) r) (t - τ) * ν (euc1 z) := by
    ext z
    have hsub : euc1.symm x - z = euc1.symm (x - euc1 z) := by simp
    have hfun : (fun r ↦ MeasureTheory.poissonKernel r (euc1.symm x - z)) =
        fun r ↦ cauchyHeatKernel1D (x - euc1 z) r := by
      ext r
      rw [hsub, cauchyHeatKernel1D_eq_poissonKernel_euc1]
    rw [hfun]
  rw [hintegrand]
  exact euc1.measurePreserving.integral_comp euc1.toHomeomorph.measurableEmbedding
    (fun y : ℝ ↦ deriv (fun r ↦ cauchyHeatKernel1D (x - y) r) (t - τ) * ν y)

private def kernelSecondDiff1D (x r h y : ℝ) : ℝ :=
  (cauchyHeatKernel1D (x + h - y) r + cauchyHeatKernel1D (x - h - y) r -
    2 * cauchyHeatKernel1D (x - y) r) / h ^ 2

private lemma kernelSecondDiff1D_eq_alg {r h : ℝ} (hr : r ≠ 0) (hh : h ≠ 0) (x y : ℝ) :
    kernelSecondDiff1D x r h y =
      (r / Real.pi) * (6 * (x - y) ^ 2 - 2 * r ^ 2 - 2 * h ^ 2) /
        ((r ^ 2 + (x + h - y) ^ 2) * (r ^ 2 + (x - h - y) ^ 2) * (r ^ 2 + (x - y) ^ 2)) := by
  unfold kernelSecondDiff1D
  rw [cauchyHeatKernel1D_eq_div hr, cauchyHeatKernel1D_eq_div hr, cauchyHeatKernel1D_eq_div hr]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd1 : r ^ 2 + (x + h - y) ^ 2 ≠ 0 := by positivity
  have hd2 : r ^ 2 + (x - h - y) ^ 2 ≠ 0 := by positivity
  have hd0 : r ^ 2 + (x - y) ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hh, hd1, hd2, hd0]
  ring

private lemma quad_shift_prod_ge {r h : ℝ} (hr : 0 < r) (hh : h ∈ Ioc (0 : ℝ) 1) (a : ℝ) :
    (r ^ 4 / (4 * (r ^ 2 + 1))) * (r ^ 2 + a ^ 2) ≤
      (r ^ 2 + (a + h) ^ 2) * (r ^ 2 + (a - h) ^ 2) := by
  rcases le_or_gt (a ^ 2) 4 with ha4 | ha4
  · have hprod : r ^ 4 ≤ (r ^ 2 + (a + h) ^ 2) * (r ^ 2 + (a - h) ^ 2) := by
      nlinarith [sq_nonneg r, sq_nonneg (a + h), sq_nonneg (a - h)]
    have hfrac : (r ^ 4 / (4 * (r ^ 2 + 1))) * (r ^ 2 + a ^ 2) ≤ r ^ 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg r]) (by positivity)
    exact hfrac.trans hprod
  · have ha_cases : a < -2 ∨ 2 < a := by
      by_contra hnot
      push Not at hnot
      nlinarith
    have hshift_sq : a ^ 2 / 4 ≤ (a + h) ^ 2 := by
      rcases ha_cases with ha_neg | ha_pos
      · have h1 : a + 2 * h < 0 := by linarith [hh.2]
        have h2 : 3 * a + 2 * h < 0 := by linarith [hh.2]
        have hid : (a + h) ^ 2 - a ^ 2 / 4 = (3 * a + 2 * h) * (a + 2 * h) / 4 := by ring
        linarith [hid, mul_pos_of_neg_of_neg h2 h1]
      · have h1 : 0 < a + 2 * h := by linarith [hh.1]
        have h2 : 0 < 3 * a + 2 * h := by linarith [hh.1]
        have hid : (a + h) ^ 2 - a ^ 2 / 4 = (3 * a + 2 * h) * (a + 2 * h) / 4 := by ring
        linarith [hid, mul_pos h2 h1]
    have hprod : (r ^ 2 / 4) * (r ^ 2 + a ^ 2) ≤
        (r ^ 2 + (a + h) ^ 2) * (r ^ 2 + (a - h) ^ 2) := by
      nlinarith [sq_nonneg r, sq_nonneg (a - h)]
    have hfrac : r ^ 4 / (4 * (r ^ 2 + 1)) ≤ r ^ 2 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg r]
    exact (mul_le_mul_of_nonneg_right hfrac (by positivity)).trans hprod

private lemma abs_kernelSecondDiff1D_le_small {r h : ℝ} (hr : 0 < r) (hh : h ∈ Ioc (0 : ℝ) 1)
    (x y : ℝ) :
    |kernelSecondDiff1D x r h y| ≤
      ((4 * (r ^ 2 + 1) * (6 + 2 / r ^ 2)) / (Real.pi * r ^ 3)) *
        (1 / (r ^ 2 + (x - y) ^ 2)) := by
  rw [kernelSecondDiff1D_eq_alg hr.ne' hh.1.ne' x y, abs_div, abs_mul,
    abs_of_pos (div_pos hr Real.pi_pos)]
  have hd0 : 0 < r ^ 2 + (x - y) ^ 2 := by positivity
  have hden_pos : 0 <
      (r ^ 2 + (x + h - y) ^ 2) * (r ^ 2 + (x - h - y) ^ 2) * (r ^ 2 + (x - y) ^ 2) := by
    positivity
  rw [abs_of_pos hden_pos]
  have hnum : |6 * (x - y) ^ 2 - 2 * r ^ 2 - 2 * h ^ 2| ≤
      (6 + 2 / r ^ 2) * (r ^ 2 + (x - y) ^ 2) := by
    have h1 : |6 * (x - y) ^ 2 - 2 * r ^ 2 - 2 * h ^ 2| ≤
        6 * (x - y) ^ 2 + 2 * r ^ 2 + 2 * h ^ 2 := by
      calc |6 * (x - y) ^ 2 - 2 * r ^ 2 - 2 * h ^ 2|
          ≤ |6 * (x - y) ^ 2 - 2 * r ^ 2| + |2 * h ^ 2| := abs_sub _ _
        _ ≤ |6 * (x - y) ^ 2| + |2 * r ^ 2| + |2 * h ^ 2| := by
            linarith [abs_sub (6 * (x - y) ^ 2) (2 * r ^ 2)]
        _ = 6 * (x - y) ^ 2 + 2 * r ^ 2 + 2 * h ^ 2 := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
              abs_of_nonneg (by positivity)]
    have hh_sq : h ^ 2 ≤ 1 := by nlinarith [hh.1, hh.2]
    have hr_ne : r ^ 2 ≠ 0 := by positivity
    have hid : (6 + 2 / r ^ 2) * (r ^ 2 + (x - y) ^ 2) =
        6 * r ^ 2 + 6 * (x - y) ^ 2 + 2 + (2 / r ^ 2) * (x - y) ^ 2 := by
      field_simp [hr_ne]; ring
    linarith [show 0 ≤ 4 * r ^ 2 + (2 / r ^ 2) * (x - y) ^ 2 by positivity]
  have hden_ge : (r ^ 4 / (4 * (r ^ 2 + 1))) * (r ^ 2 + (x - y) ^ 2) ^ 2 ≤
      (r ^ 2 + (x + h - y) ^ 2) * (r ^ 2 + (x - h - y) ^ 2) * (r ^ 2 + (x - y) ^ 2) := by
    calc (r ^ 4 / (4 * (r ^ 2 + 1))) * (r ^ 2 + (x - y) ^ 2) ^ 2
        = ((r ^ 4 / (4 * (r ^ 2 + 1))) * (r ^ 2 + (x - y) ^ 2)) * (r ^ 2 + (x - y) ^ 2) := by ring
      _ ≤ ((r ^ 2 + (x + h - y) ^ 2) * (r ^ 2 + (x - h - y) ^ 2)) * (r ^ 2 + (x - y) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hd0.le
          convert quad_shift_prod_ge hr hh (x - y) using 2 <;> ring
  calc (r / Real.pi) * |6 * (x - y) ^ 2 - 2 * r ^ 2 - 2 * h ^ 2| /
        ((r ^ 2 + (x + h - y) ^ 2) * (r ^ 2 + (x - h - y) ^ 2) * (r ^ 2 + (x - y) ^ 2))
      ≤ (r / Real.pi) * ((6 + 2 / r ^ 2) * (r ^ 2 + (x - y) ^ 2)) /
          ((r ^ 4 / (4 * (r ^ 2 + 1))) * (r ^ 2 + (x - y) ^ 2) ^ 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hnum (div_nonneg hr.le Real.pi_pos.le))
          (by positivity) hden_ge
    _ = ((4 * (r ^ 2 + 1) * (6 + 2 / r ^ 2)) / (Real.pi * r ^ 3)) *
          (1 / (r ^ 2 + (x - y) ^ 2)) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hr_ne : r ≠ 0 := hr.ne'
        field_simp [hpi, hr_ne, hd0.ne']

private lemma integrable_kernelSecondDiff1D_prod {ν : ℝ → ℝ} (hcont : Continuous ν)
    (htail : MemCauchyTail1D ν) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (Function.uncurry fun h y ↦ kernelSecondDiff1D x r h y * ν y)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hk_cont : Continuous (fun z : ℝ ↦ cauchyHeatKernel1D z r) :=
    continuous_cauchyHeatKernel1D hr
  have hmeas_prod : AEStronglyMeasurable
      (Function.uncurry fun h y ↦ kernelSecondDiff1D x r h y * ν y) (μ.prod volume) := by
    have hcont_on : ContinuousOn (Function.uncurry fun h y ↦ kernelSecondDiff1D x r h y * ν y)
        (Ioi (0 : ℝ) ×ˢ univ) := by
      unfold kernelSecondDiff1D
      refine ContinuousOn.mul (ContinuousOn.div ?_ (by fun_prop) fun p hp ↦
        (sq_pos_of_pos hp.1).ne') (hcont.comp continuous_snd).continuousOn
      refine ((hk_cont.comp (by fun_prop)).add (hk_cont.comp (by fun_prop))).sub
        (continuous_const.mul (hk_cont.comp (by fun_prop))) |>.continuousOn
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hcont_on.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  rw [integrable_prod_iff hmeas_prod]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h _
    have h1 := integrable_cauchyHeatKernel1D_mul_of_tail hcont htail (x + h) hr
    have h2 := integrable_cauchyHeatKernel1D_mul_of_tail hcont htail (x - h) hr
    have h3 := (integrable_cauchyHeatKernel1D_mul_of_tail hcont htail x hr).const_mul 2
    refine (((h1.add h2).sub h3).mul_const (h ^ 2)⁻¹).congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply, Function.uncurry, kernelSecondDiff1D]
    ring
  · have hnorm_meas : AEStronglyMeasurable
        (fun h : ℝ ↦ ∫ y : ℝ, ‖kernelSecondDiff1D x r h y * ν y‖) μ :=
      hmeas_prod.norm.integral_prod_right'
    change IntegrableOn (fun h : ℝ ↦ ∫ y : ℝ, ‖kernelSecondDiff1D x r h y * ν y‖) (Ioi 0) volume
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · let C₀ : ℝ := (4 * (r ^ 2 + 1) * (6 + 2 / r ^ 2)) / (Real.pi * r ^ 3)
      let M₀ : ℝ := C₀ * (Real.pi / r) * ∫ y : ℝ, cauchyHeatKernel1D (x - y) r * |ν y|
      refine (integrableOn_const (C := M₀) measure_Ioc_lt_top.ne).mono'
        (hnorm_meas.mono_set Ioc_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun h hh ↦ ?_)
      have hint_abs := integrable_cauchyHeatKernel1D_mul_of_tail hcont.abs htail.abs x hr
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ y : ℝ, ‖kernelSecondDiff1D x r h y * ν y‖
          ≤ ∫ y : ℝ, (C₀ * (Real.pi / r)) * (cauchyHeatKernel1D (x - y) r * |ν y|) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hint_abs.const_mul _) (Eventually.of_forall fun y ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul]
            have hk_eq : (1 / (r ^ 2 + (x - y) ^ 2)) =
                (Real.pi / r) * cauchyHeatKernel1D (x - y) r := by
              rw [cauchyHeatKernel1D_eq_div hr.ne']
              have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
              have hd0 : r ^ 2 + (x - y) ^ 2 ≠ 0 := by positivity
              field_simp [hpi, hr.ne', hd0]
            calc |kernelSecondDiff1D x r h y| * |ν y|
                ≤ (C₀ * (1 / (r ^ 2 + (x - y) ^ 2))) * |ν y| :=
                  mul_le_mul_of_nonneg_right (abs_kernelSecondDiff1D_le_small hr hh x y)
                    (abs_nonneg _)
              _ = (C₀ * (Real.pi / r)) * (cauchyHeatKernel1D (x - y) r * |ν y|) := by
                  rw [hk_eq]; ring
        _ = M₀ := by rw [integral_const_mul]
    · let u_abs : ℝ → ℝ := fun z ↦ cauchyPoissonSemigroup1D 0 (fun y ↦ |ν y|) z r
      have hu_cont : Continuous u_abs :=
        (continuousOn_cauchyPoissonSemigroup1D hcont.abs htail.abs 0).comp_continuous
          (continuous_id.prodMk continuous_const) fun _ ↦ ⟨mem_univ _, mem_Ici.mpr hr.le⟩
      have hu_tail : MemCauchyTail1D u_abs :=
        MemCauchyTail1D.cauchyPoissonSemigroup1D hcont.abs htail.abs hr.le
      have hu_nonneg : ∀ z : ℝ, 0 ≤ u_abs z := fun z ↦ by
        dsimp only [u_abs]
        rw [cauchyPoissonSemigroup1D_of_lt hr]
        simp only [sub_zero]
        exact integral_nonneg fun y ↦
          mul_nonneg (cauchyHeatKernel1D_nonneg hr.le _) (abs_nonneg _)
      have hplus : IntegrableOn (fun h : ℝ ↦ u_abs (x + h) / h ^ 2) (Ioi 1) volume := by
        have hcomp := ((hu_tail.integrable.comp_add_left x).const_mul (2 * x ^ 2 + 3)).integrableOn
          (s := Ioi 1)
        have hmeas_p : AEStronglyMeasurable (fun h : ℝ ↦ u_abs (x + h) / h ^ 2)
            (volume.restrict (Ioi 1)) :=
          (ContinuousOn.div
            ((hu_cont.comp (continuous_const.add continuous_id)).continuousOn)
            (by fun_prop) fun h hh ↦ (sq_pos_of_pos (zero_lt_one.trans hh)).ne'
          ).aestronglyMeasurable measurableSet_Ioi
        refine hcomp.mono' hmeas_p (ae_restrict_of_forall_mem measurableSet_Ioi fun h hh ↦ ?_)
        have h1_lt : (1 : ℝ) < h := hh
        have hpos_h : 0 < h ^ 2 := sq_pos_of_pos (zero_lt_one.trans h1_lt)
        have hpos_den : 0 < 1 + (x + h) ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos_h, abs_of_nonneg (hu_nonneg (x + h)),
          mul_div_assoc', div_le_div_iff₀ hpos_h hpos_den]
        have h1_le : 1 ≤ h ^ 2 := by nlinarith
        have hx_le : x ^ 2 ≤ x ^ 2 * h ^ 2 := by nlinarith [sq_nonneg x]
        have hsq : (x + h) ^ 2 ≤ 2 * x ^ 2 + 2 * h ^ 2 := by nlinarith [sq_nonneg (x - h)]
        nlinarith [hu_nonneg (x + h)]
      have hminus : IntegrableOn (fun h : ℝ ↦ u_abs (x - h) / h ^ 2) (Ioi 1) volume := by
        have hcomp := ((hu_tail.integrable.comp_sub_left x).const_mul (2 * x ^ 2 + 3)).integrableOn
          (s := Ioi 1)
        have hmeas_m : AEStronglyMeasurable (fun h : ℝ ↦ u_abs (x - h) / h ^ 2)
            (volume.restrict (Ioi 1)) :=
          (ContinuousOn.div
            ((hu_cont.comp (continuous_const.sub continuous_id)).continuousOn)
            (by fun_prop) fun h hh ↦ (sq_pos_of_pos (zero_lt_one.trans hh)).ne'
          ).aestronglyMeasurable measurableSet_Ioi
        refine hcomp.mono' hmeas_m (ae_restrict_of_forall_mem measurableSet_Ioi fun h hh ↦ ?_)
        have h1_lt : (1 : ℝ) < h := hh
        have hpos_h : 0 < h ^ 2 := sq_pos_of_pos (zero_lt_one.trans h1_lt)
        have hpos_den : 0 < 1 + (x - h) ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos_h, abs_of_nonneg (hu_nonneg (x - h)),
          mul_div_assoc', div_le_div_iff₀ hpos_h hpos_den]
        have h1_le : 1 ≤ h ^ 2 := by nlinarith
        have hx_le : x ^ 2 ≤ x ^ 2 * h ^ 2 := by nlinarith [sq_nonneg x]
        have hsq : (x - h) ^ 2 ≤ 2 * x ^ 2 + 2 * h ^ 2 := by nlinarith [sq_nonneg (x + h)]
        nlinarith [hu_nonneg (x - h)]
      have hdiag : IntegrableOn (fun h : ℝ ↦ 2 * u_abs x / h ^ 2) (Ioi 1) volume := by
        have hinv : IntegrableOn (fun h : ℝ ↦ (h ^ 2)⁻¹) (Ioi 1) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun
            (fun h hh ↦ by
              dsimp only
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
                Real.rpow_neg (zero_lt_one.trans hh).le, Real.rpow_natCast]) measurableSet_Ioi
        exact (hinv.const_mul (2 * u_abs x)).congr
          (Eventually.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)
      refine ((hplus.add hminus).add hdiag).mono'
        (hnorm_meas.mono_set (Ioi_subset_Ioi zero_le_one))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun h hh ↦ ?_)
      have h1_lt : (1 : ℝ) < h := hh
      have hpos_h : 0 < h ^ 2 := sq_pos_of_pos (zero_lt_one.trans h1_lt)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hint1 := integrable_cauchyHeatKernel1D_mul_of_tail hcont.abs htail.abs (x + h) hr
      have hint2 := integrable_cauchyHeatKernel1D_mul_of_tail hcont.abs htail.abs (x - h) hr
      have hint3 := (integrable_cauchyHeatKernel1D_mul_of_tail hcont.abs htail.abs x hr).const_mul 2
      have hbound_int : ∫ y : ℝ, ‖kernelSecondDiff1D x r h y * ν y‖ ≤
          (∫ y : ℝ, (cauchyHeatKernel1D (x + h - y) r * |ν y| +
            cauchyHeatKernel1D (x - h - y) r * |ν y| +
            2 * (cauchyHeatKernel1D (x - y) r * |ν y|))) / h ^ 2 := by
        rw [div_eq_mul_inv, ← integral_mul_const]
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((hint1.add hint2).add hint3).mul_const _) (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul]
        dsimp only [kernelSecondDiff1D]
        rw [abs_div, abs_of_pos hpos_h, div_eq_mul_inv, mul_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hpos_h.le)
        have htri : |cauchyHeatKernel1D (x + h - y) r + cauchyHeatKernel1D (x - h - y) r -
            2 * cauchyHeatKernel1D (x - y) r| ≤
            cauchyHeatKernel1D (x + h - y) r + cauchyHeatKernel1D (x - h - y) r +
              2 * cauchyHeatKernel1D (x - y) r := by
          calc |cauchyHeatKernel1D (x + h - y) r + cauchyHeatKernel1D (x - h - y) r -
                2 * cauchyHeatKernel1D (x - y) r|
              ≤ |cauchyHeatKernel1D (x + h - y) r + cauchyHeatKernel1D (x - h - y) r| +
                  |2 * cauchyHeatKernel1D (x - y) r| := abs_sub _ _
            _ ≤ |cauchyHeatKernel1D (x + h - y) r| + |cauchyHeatKernel1D (x - h - y) r| +
                  |2 * cauchyHeatKernel1D (x - y) r| := by
                linarith [abs_add_le (cauchyHeatKernel1D (x + h - y) r)
                  (cauchyHeatKernel1D (x - h - y) r)]
            _ = cauchyHeatKernel1D (x + h - y) r + cauchyHeatKernel1D (x - h - y) r +
                  2 * cauchyHeatKernel1D (x - y) r := by
                rw [abs_of_pos (cauchyHeatKernel1D_pos hr _),
                  abs_of_pos (cauchyHeatKernel1D_pos hr _),
                  abs_of_pos (mul_pos two_pos (cauchyHeatKernel1D_pos hr _))]
        calc |cauchyHeatKernel1D (x + h - y) r + cauchyHeatKernel1D (x - h - y) r -
              2 * cauchyHeatKernel1D (x - y) r| * |ν y|
            ≤ (cauchyHeatKernel1D (x + h - y) r + cauchyHeatKernel1D (x - h - y) r +
                2 * cauchyHeatKernel1D (x - y) r) * |ν y| :=
              mul_le_mul_of_nonneg_right htri (abs_nonneg _)
          _ = cauchyHeatKernel1D (x + h - y) r * |ν y| +
                cauchyHeatKernel1D (x - h - y) r * |ν y| +
                2 * (cauchyHeatKernel1D (x - y) r * |ν y|) := by ring
      have hsum12 := integral_add hint1 hint2
      have hsum123 := integral_add (hint1.add hint2) hint3
      refine hbound_int.trans_eq ?_
      dsimp only [Pi.add_apply] at hsum12 hsum123
      rw [hsum123, hsum12, integral_const_mul]
      dsimp only [u_abs]
      rw [cauchyPoissonSemigroup1D_of_lt hr, cauchyPoissonSemigroup1D_of_lt hr,
        cauchyPoissonSemigroup1D_of_lt hr]
      simp only [sub_zero]
      ring

/-- Pointwise fractional heat evolution `(-Δ)_{PV}^{1/2} (P_τ[ν](·, t))(x) = -∂_t P_τ[ν](x, t)`
on `ℝ × (τ, ∞)` for continuous initial data `ν` in `MemCauchyTail1D`. -/
theorem hasPVHalfLaplacian1DAt_cauchyPoissonSemigroup1D {ν : ℝ → ℝ} (hcont : Continuous ν)
    (htail : MemCauchyTail1D ν) (τ x : ℝ) {t : ℝ} (ht : τ < t) :
    HasPVHalfLaplacian1DAt (fun y ↦ cauchyPoissonSemigroup1D τ ν y t) x
      (-deriv (fun s ↦ cauchyPoissonSemigroup1D τ ν x s) t) := by
  let u_t : ℝ → ℝ := fun z ↦ cauchyPoissonSemigroup1D τ ν z t
  have hu_cd2 : ContDiff ℝ 2 u_t := by
    have hcd : ContDiffOn ℝ 2 (Function.uncurry (cauchyPoissonSemigroup1D τ ν))
        (Set.univ ×ˢ Set.Ioi τ) :=
      (contDiffOn_cauchyPoissonSemigroup1D hcont htail τ).of_le (by simp)
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi τ) := isOpen_univ.prod isOpen_Ioi
    exact (hcd.contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (mem_univ z) ht))).comp z
      (contDiff_id.prodMk contDiff_const).contDiffAt
  have hu_tail : MemCauchyTail1D u_t :=
    MemCauchyTail1D.cauchyPoissonSemigroup1D hcont htail ht.le
  have hpv_u := ContDiff.hasPVHalfLaplacian1DAt_of_memCauchyTail1D hu_cd2 hu_tail x
  suffices hval : pvHalfLaplacian1D u_t x =
      -deriv (fun s ↦ cauchyPoissonSemigroup1D τ ν x s) t by
    rwa [hval] at hpv_u
  set r : ℝ := t - τ
  have hr : 0 < r := sub_pos.mpr ht
  rw [pvHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi hu_cd2.continuous.locallyIntegrable hu_tail
    (ContDiff.integrableOn_secondDiff_of_memCauchyTail1D hu_cd2 hu_tail x)]
  have hslice_h : ∀ h ∈ Ioi (0 : ℝ),
      (u_t (x + h) + u_t (x - h) - 2 * u_t x) / h ^ 2 =
        ∫ y : ℝ, kernelSecondDiff1D x r h y * ν y := fun h _ ↦ by
    have h1 := integrable_cauchyHeatKernel1D_mul_of_tail hcont htail (x + h) hr
    have h2 := integrable_cauchyHeatKernel1D_mul_of_tail hcont htail (x - h) hr
    have h3 := (integrable_cauchyHeatKernel1D_mul_of_tail hcont htail x hr).const_mul 2
    have hsum12 := integral_add h1 h2
    have hsum123 := integral_sub (h1.add h2) h3
    dsimp only [Pi.add_apply, Pi.sub_apply] at hsum12 hsum123
    dsimp only [u_t, kernelSecondDiff1D]
    rw [cauchyPoissonSemigroup1D_of_lt ht, cauchyPoissonSemigroup1D_of_lt ht,
      cauchyPoissonSemigroup1D_of_lt ht, ← integral_const_mul 2, ← hsum12, ← hsum123,
      div_eq_mul_inv, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hslice_h,
    integral_integral_swap (integrable_kernelSecondDiff1D_prod hcont htail x hr),
    ← integral_const_mul]
  have hpt_y : ∀ y : ℝ,
      (-Real.pi⁻¹ * ∫ h in Ioi (0 : ℝ), kernelSecondDiff1D x r h y * ν y) =
        -deriv (fun s ↦ cauchyHeatKernel1D (x - y) s) r * ν y := fun y ↦ by
    have hk_cd2 : ContDiff ℝ 2 (fun z : ℝ ↦ cauchyHeatKernel1D (z - y) r) := by
      have hfun : (fun z : ℝ ↦ cauchyHeatKernel1D (z - y) r) =
          fun z ↦ (r / Real.pi) / (r ^ 2 + (z - y) ^ 2) := by
        ext z
        rw [cauchyHeatKernel1D_eq_div hr.ne', div_div]
      rw [hfun]
      exact ContDiff.div contDiff_const (by fun_prop) fun _ ↦ by positivity
    have hk_tail : MemCauchyTail1D (fun z : ℝ ↦ cauchyHeatKernel1D (z - y) r) := by
      refine MemCauchyTail1D.of_bounded (C := (Real.pi * r)⁻¹)
        hk_cd2.continuous.aestronglyMeasurable fun z ↦ ?_
      rw [abs_of_pos (cauchyHeatKernel1D_pos hr _), cauchyHeatKernel1D_eq_inv_sq]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (mul_pos Real.pi_pos hr).le)
        (inv_le_one_of_one_le₀ (by linarith [div_nonneg (sq_nonneg (z - y)) (sq_nonneg r)]))
    have hpv_k := pvHalfLaplacian1D_eq_neg_pi_inv_mul_integral_Ioi
      hk_cd2.continuous.locallyIntegrable hk_tail
      (ContDiff.integrableOn_secondDiff_of_memCauchyTail1D hk_cd2 hk_tail x)
    unfold kernelSecondDiff1D
    rw [integral_mul_const, ← mul_assoc, ← hpv_k, pvHalfLaplacian1D_cauchyHeatKernel1D hr x y,
      (hasDerivAt_cauchyHeatKernel1D_time hr x y).deriv]
    ring
  simp_rw [hpt_y, neg_mul, integral_neg]
  rw [(hasDerivAt_cauchyPoissonSemigroup1D_time hcont htail τ x ht).deriv]

end FractionalHeatEvolution

/-! ### 6. Global strong solution, smooth solution at `τ = 0`, and strict positivity -/

section SolutionAndPositivity

/-- For any continuous `ν` in `MemCauchyTail1D` and `τ : ℝ`, `P_τ[ν]` is a global strong
fractional heat solution on `ℝ × [τ, ∞)`. -/
theorem isGlobalStrongFracHeatSolution1D_cauchyPoissonSemigroup1D {ν : ℝ → ℝ}
    (hcont : Continuous ν) (htail : MemCauchyTail1D ν) (τ : ℝ) :
    IsGlobalStrongFracHeatSolution1D (cauchyPoissonSemigroup1D τ ν) τ := by
  rw [isGlobalStrongFracHeatSolution1D_iff]
  intro T _
  rw [isStrongFracHeatSolution1D_iff]
  have hcd := contDiffOn_cauchyPoissonSemigroup1D hcont htail τ
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioi τ) := isOpen_univ.prod isOpen_Ioi
  have hfd_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (cauchyPoissonSemigroup1D τ ν)) p (0, 1))
      (univ ×ˢ Ioo τ T) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.comp_continuousOn
      (hcd.continuousOn_fderiv_of_isOpen hopen (by simp))).mono
      (prod_mono Subset.rfl Ioo_subset_Ioi_self)
  have hderiv_eq : ∀ x, ∀ t ∈ Ioo τ T,
      HasDerivAt (fun s ↦ cauchyPoissonSemigroup1D τ ν x s)
        (fderiv ℝ (Function.uncurry (cauchyPoissonSemigroup1D τ ν)) (x, t) (0, 1)) t := by
    intro x t ht
    have hmem : (x, t) ∈ (univ : Set ℝ) ×ˢ Ioi τ := Set.mk_mem_prod (mem_univ x) ht.1
    have hdiff := ((hcd.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp))
    have hemb : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
      (((hasDerivAt_const t x).hasFDerivAt.prodMk (hasDerivAt_id' t).hasFDerivAt).hasDerivAt
        ).congr_deriv (by simp)
    exact HasFDerivAt.comp_hasDerivAt t hdiff.hasFDerivAt hemb
  exact ⟨(continuousOn_cauchyPoissonSemigroup1D hcont htail τ).mono
      (prod_mono Subset.rfl Ico_subset_Ici_self),
    ⟨fun x _ ht ↦ (hasDerivAt_cauchyPoissonSemigroup1D_time hcont htail τ x ht.1).differentiableAt,
      hfd_cont.congr fun p hp ↦ (hderiv_eq p.1 p.2 hp.2).deriv⟩,
    fun x _ ht ↦ hasPVHalfLaplacian1DAt_cauchyPoissonSemigroup1D hcont htail τ x ht.1⟩

/-- For any continuous `ν` in `MemCauchyTail1D` and `T > 0`, `P_0[ν]` is a smooth fractional heat
solution on `ℝ × (0, T)`. -/
theorem isSmoothFracHeatSolution1D_cauchyPoissonSemigroup1D_zero {ν : ℝ → ℝ}
    (hcont : Continuous ν) (htail : MemCauchyTail1D ν) {T : ℝ} (_hT : 0 < T) :
    IsSmoothFracHeatSolution1D (cauchyPoissonSemigroup1D 0 ν) T := by
  rw [isSmoothFracHeatSolution1D_iff]
  exact ⟨(contDiffOn_cauchyPoissonSemigroup1D hcont htail 0).mono
      (prod_mono Subset.rfl Ioo_subset_Ioi_self),
    fun x _ ht ↦ hasPVHalfLaplacian1DAt_cauchyPoissonSemigroup1D hcont htail 0 x ht.1⟩

/-- Strict positivity principle: if `ν : ℝ → ℝ` is continuous in `MemCauchyTail1D`, nonnegative
everywhere, and strictly positive at some point `y₀`, then `P_τ[ν](x, t) > 0` for all `x : ℝ`
and `t > τ`. -/
theorem cauchyPoissonSemigroup1D_pos {ν : ℝ → ℝ} (hcont : Continuous ν)
    (htail : MemCauchyTail1D ν) (hnonneg : ∀ y, 0 ≤ ν y) (hpos : ∃ y₀, 0 < ν y₀)
    {τ t : ℝ} (ht : τ < t) (x : ℝ) :
    0 < cauchyPoissonSemigroup1D τ ν x t := by
  rw [cauchyPoissonSemigroup1D_of_lt ht]
  have hr : 0 < t - τ := sub_pos.mpr ht
  obtain ⟨y₀, hy₀⟩ := hpos
  let g : ℝ → ℝ := fun y ↦ cauchyHeatKernel1D (x - y) (t - τ) * ν y
  have hg_cont : Continuous g :=
    ((continuous_cauchyHeatKernel1D hr).comp (continuous_const.sub continuous_id)).mul hcont
  have hg_nn : ∀ y : ℝ, 0 ≤ g y := fun y ↦
    mul_nonneg (cauchyHeatKernel1D_nonneg hr.le _) (hnonneg y)
  have hg_int : Integrable g volume :=
    integrable_cauchyHeatKernel1D_mul_of_tail hcont htail x hr
  have hy₀_mem : y₀ ∈ Function.support g :=
    ne_of_gt (mul_pos (cauchyHeatKernel1D_pos hr _) hy₀)
  have hsupp_pos : 0 < volume (Function.support g) :=
    (isOpen_ne_fun hg_cont continuous_const).measure_pos volume ⟨y₀, hy₀_mem⟩
  exact (integral_pos_iff_support_of_nonneg hg_nn hg_int).mpr hsupp_pos

end SolutionAndPositivity

end PaperLib.PDE

end

end
