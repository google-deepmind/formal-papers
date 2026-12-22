module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Codimension-m Local Bifurcation via Extended Systems and Simple Relative Eigenpair Curves

Reusable Banach-space bifurcation theory for:
1. **Kawanago's codimension-$m$ (and codimension-$2$) local bifurcation theorem via extended
   systems**: given $C^2$ $g : \Lambda \times X \to Y$ with $g(\lambda, 0) = 0$ and continuous
   linear constraints $l = (l_1, l_2) : X \to \mathbb{R} \times \Lambda'$, bijectivity of
   $D H(0, u^*)$ for `extendedBifurcationMap g l` yields exact local zero-set decomposition for
   `bifurcationTargetMap g l₂` (`exists_codimBifurcation_of_bijective`,
   `exists_codimTwo_bifurcation_of_bijective`).
2. **Sharpness of bijectivity vs bare isolatedness**: `isolatedZeroCounterexampleMap` has
   $((0, 0), (1, 0))$ as a unique global zero of its extended system (`IsIsolatedExtendedZero`),
   yet its derivative is non-bijective and no local bifurcation curve exists
   (`not_exists_codimTwo_bifurcation_isolatedZeroCounterexampleMap`).
3. **Crandall–Rabinowitz perturbed simple relative eigenpair curves**: for complex Banach spaces
   $U, V$, bounded $\iota : U \to V$, and $C^n$ ($1 \le n$) $T : \mathbb{R} \to \mathcal{L}(U, V)$,
   a simple relative eigenpair (`IsSimpleRelativeEigenpair`) persists as a $C^n$ curve normalized
   by any $l \in U^*$ with $l(\psi_0) = 1$ (`exists_contDiffOn_simple_relative_eigenpair_curve`),
   with first-order transversality identity (`transversality_eq_of_eigenpair_curve`) and
   curve-invariance of $\mu'(0)$ (`deriv_eigenvalue_eq_of_isSimpleRelativeEigenpair`).

## Main declarations
- `Bifurcation.extendedBifurcationMap`, `Bifurcation.bifurcationTargetMap`,
  `Bifurcation.IsIsolatedExtendedZero`, `Bifurcation.isIsolatedExtendedZero_of_equiv_fderiv`,
  `Bifurcation.isIsolatedExtendedZero_of_bijective_fderiv`.
- `Bifurcation.exists_codimBifurcation_of_bijective`,
  `Bifurcation.exists_codimTwo_bifurcation_of_bijective`.
- `Bifurcation.isolatedZeroCounterexampleMap`,
  `Bifurcation.isIsolatedExtendedZero_isolatedZeroCounterexampleMap`,
  `Bifurcation.not_bijective_fderiv_isolatedZeroCounterexampleMap`,
  `Bifurcation.not_exists_codimTwo_bifurcation_isolatedZeroCounterexampleMap`,
  `Bifurcation.witnessCodimTwoMap`, `Bifurcation.exists_codimTwo_bifurcation_witnessCodimTwoMap`.
- `Bifurcation.IsSimpleRelativeEigenpair`, `Bifurcation.exists_complexDual_apply_eq_one`,
  `Bifurcation.exists_contDiffOn_simple_relative_eigenpair_curve`,
  `Bifurcation.transversality_eq_of_eigenpair_curve`,
  `Bifurcation.deriv_eigenvalue_eq_of_isSimpleRelativeEigenpair`.
- Witnesses `projSecondComplex`, `nilpotentJordanComplex`, `sharpness_zero_iota_counterexample`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval unitInterval

namespace Bifurcation

/-! ### 1. Extended Bifurcation Map, Target Map, and Isolated Zeros -/

section ExtendedMaps
variable {Λ Λ' X Y : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The **extended bifurcation map** $H(\lambda, u) = (l(u) - (1, 0), D_u g(\lambda, 0) u)$
associated to $g : \Lambda \times X \to Y$ and $l : X \to \mathbb{R} \times \Lambda'$. -/
noncomputable def extendedBifurcationMap [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : Λ × X → Y) (l : X →L[ℝ] ℝ × Λ') (p : Λ × X) : (ℝ × Λ') × Y :=
  (l p.2 - (1, 0), fderiv ℝ (fun u ↦ g (p.1, u)) 0 p.2)

/-- Definitional unfolding of `Bifurcation.extendedBifurcationMap`. -/
theorem extendedBifurcationMap_def [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : Λ × X → Y) (l : X →L[ℝ] ℝ × Λ') (p : Λ × X) :
    extendedBifurcationMap g l p = (l p.2 - (1, 0), fderiv ℝ (fun u ↦ g (p.1, u)) 0 p.2) := by
  rfl

@[simp, grind =]
theorem extendedBifurcationMap_fst [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : Λ × X → Y) (l : X →L[ℝ] ℝ × Λ') (p : Λ × X) :
    (extendedBifurcationMap g l p).1 = l p.2 - (1, 0) := by rfl

@[simp, grind =]
theorem extendedBifurcationMap_snd [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : Λ × X → Y) (l : X →L[ℝ] ℝ × Λ') (p : Λ × X) :
    (extendedBifurcationMap g l p).2 = fderiv ℝ (fun u ↦ g (p.1, u)) 0 p.2 := by rfl

@[simp, grind =]
theorem extendedBifurcationMap_eq_zero_iff [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : Λ × X → Y) (l : X →L[ℝ] ℝ × Λ') (p : Λ × X) :
    extendedBifurcationMap g l p = 0 ↔
      l p.2 = (1, 0) ∧ fderiv ℝ (fun u ↦ g (p.1, u)) 0 p.2 = 0 := by
  simp [extendedBifurcationMap, Prod.ext_iff, sub_eq_zero]

/-- The **augmented target map** $(l_2(u), g(\lambda, u))$ obtained by adjoining the linear
codimension constraints $l_2 : X \to \Lambda'$ to $g : \Lambda \times X \to Y$. -/
def bifurcationTargetMap (g : Λ × X → Y) (l₂ : X →L[ℝ] Λ') (p : Λ × X) : Λ' × Y := (l₂ p.2, g p)

/-- Definitional unfolding of `Bifurcation.bifurcationTargetMap`. -/
theorem bifurcationTargetMap_def (g : Λ × X → Y) (l₂ : X →L[ℝ] Λ') (p : Λ × X) :
    bifurcationTargetMap g l₂ p = (l₂ p.2, g p) := by rfl

@[simp, grind =]
theorem bifurcationTargetMap_fst (g : Λ × X → Y) (l₂ : X →L[ℝ] Λ') (p : Λ × X) :
    (bifurcationTargetMap g l₂ p).1 = l₂ p.2 := by rfl

@[simp, grind =]
theorem bifurcationTargetMap_snd (g : Λ × X → Y) (l₂ : X →L[ℝ] Λ') (p : Λ × X) :
    (bifurcationTargetMap g l₂ p).2 = g p := by rfl

@[simp, grind =]
theorem bifurcationTargetMap_eq_zero_iff [Zero Y] (g : Λ × X → Y) (l₂ : X →L[ℝ] Λ') (p : Λ × X) :
    bifurcationTargetMap g l₂ p = 0 ↔ l₂ p.2 = 0 ∧ g p = 0 := by
  simp [bifurcationTargetMap, Prod.ext_iff]

/-- Along $u = 0$, `bifurcationTargetMap g l₂ (lam, 0)` vanishes whenever $g(\lambda, 0) = 0$. -/
theorem bifurcationTargetMap_zero_snd [Zero Y] {g : Λ × X → Y} {l₂ : X →L[ℝ] Λ'} {lam : Λ}
    (hg0 : g (lam, 0) = 0) : bifurcationTargetMap g l₂ (lam, 0) = 0 := by
  simp [bifurcationTargetMap, hg0]

end ExtendedMaps

section IsolatedZero

/-- A point `p₀` is an **isolated zero** of `H : E → F` if `H p₀ = 0` and some open neighborhood
`U` of `p₀` contains no other zero of `H`. -/
def IsIsolatedExtendedZero {E F : Type*} [TopologicalSpace E] [Zero F]
    (H : E → F) (p₀ : E) : Prop :=
  H p₀ = 0 ∧ ∃ U : Set E, IsOpen U ∧ p₀ ∈ U ∧ ∀ p ∈ U, H p = 0 → p = p₀

/-- Definitional unfolding of `Bifurcation.IsIsolatedExtendedZero`. -/
theorem isIsolatedExtendedZero_def {E F : Type*} [TopologicalSpace E] [Zero F]
    (H : E → F) (p₀ : E) :
    IsIsolatedExtendedZero H p₀ =
      (H p₀ = 0 ∧ ∃ U : Set E, IsOpen U ∧ p₀ ∈ U ∧ ∀ p ∈ U, H p = 0 → p = p₀) := by rfl

@[simp, grind =]
theorem isIsolatedExtendedZero_iff {E F : Type*} [TopologicalSpace E] [Zero F]
    (H : E → F) (p₀ : E) :
    IsIsolatedExtendedZero H p₀ ↔
      H p₀ = 0 ∧ ∃ U : Set E, IsOpen U ∧ p₀ ∈ U ∧ ∀ p ∈ U, H p = 0 → p = p₀ := by rfl

/-- A unique global zero of `H` is in particular an isolated zero. -/
theorem IsIsolatedExtendedZero.of_unique {E F : Type*} [TopologicalSpace E] [Zero F]
    {H : E → F} {p₀ : E} (h0 : H p₀ = 0) (huniq : ∀ p, H p = 0 → p = p₀) :
    IsIsolatedExtendedZero H p₀ :=
  ⟨h0, Set.univ, isOpen_univ, mem_univ p₀, fun p _ hp ↦ huniq p hp⟩

/-- Isolatedness of a zero is a local germ property at `p₀`. -/
theorem isIsolatedExtendedZero_congr_nhds {E F : Type*} [TopologicalSpace E] [Zero F]
    {H H' : E → F} {p₀ : E} (hfg : H =ᶠ[𝓝 p₀] H') :
    IsIsolatedExtendedZero H p₀ ↔ IsIsolatedExtendedZero H' p₀ := by
  have heq0 : H p₀ = H' p₀ := hfg.self_of_nhds
  obtain ⟨V, hV_sub, hV_open, hp₀V⟩ := mem_nhds_iff.mp hfg
  constructor <;> rintro ⟨h0, U, hU, hp₀U, huniq⟩
  · exact ⟨heq0 ▸ h0, U ∩ V, hU.inter hV_open, ⟨hp₀U, hp₀V⟩,
      fun p hp hp0 ↦ huniq p hp.1 ((hV_sub hp.2).trans hp0)⟩
  · exact ⟨heq0.symm ▸ h0, U ∩ V, hU.inter hV_open, ⟨hp₀U, hp₀V⟩,
      fun p hp hp0 ↦ huniq p hp.1 ((hV_sub hp.2).symm.trans hp0)⟩

/-- If `H p₀ = 0` and `H` is Fréchet differentiable at `p₀` with a continuous linear equivalence
derivative `L : E ≃L[ℝ] F`, then `p₀` is an isolated zero of `H`. -/
theorem isIsolatedExtendedZero_of_equiv_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : E → F} {p₀ : E} {L : E ≃L[ℝ] F} (h0 : H p₀ = 0)
    (hH : HasFDerivAt H (L : E →L[ℝ] F) p₀) : IsIsolatedExtendedZero H p₀ := by
  set c : ℝ := (2 * ‖(L.symm : F →L[ℝ] E)‖ + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  obtain ⟨U, hU_sub, hU_open, hp₀U⟩ :=
    mem_nhds_iff.mp ((Asymptotics.isLittleO_iff.mp hH.isLittleO) hc_pos)
  refine ⟨h0, U, hU_open, hp₀U, fun p hp hp0 ↦ ?_⟩
  have hbound : ‖L (p - p₀)‖ ≤ c * ‖p - p₀‖ := by
    have h : ‖H p - H p₀ - L (p - p₀)‖ ≤ c * ‖p - p₀‖ := hU_sub hp
    rwa [hp0, h0, sub_self, zero_sub, norm_neg] at h
  have hinv : ‖p - p₀‖ ≤ ‖(L.symm : F →L[ℝ] E)‖ * ‖L (p - p₀)‖ := by
    simpa using (L.symm : F →L[ℝ] E).le_opNorm (L (p - p₀))
  have hmul : ‖(L.symm : F →L[ℝ] E)‖ * c ≤ 1 / 2 := by
    have hpos : 0 < 2 * ‖(L.symm : F →L[ℝ] E)‖ + 1 := by positivity
    rw [show ‖(L.symm : F →L[ℝ] E)‖ * c =
        ‖(L.symm : F →L[ℝ] E)‖ / (2 * ‖(L.symm : F →L[ℝ] E)‖ + 1) from div_eq_mul_inv _ _ |>.symm]
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hle : ‖p - p₀‖ ≤ (1 / 2) * ‖p - p₀‖ := calc
    ‖p - p₀‖ ≤ ‖(L.symm : F →L[ℝ] E)‖ * ‖L (p - p₀)‖ := hinv
    _ ≤ ‖(L.symm : F →L[ℝ] E)‖ * (c * ‖p - p₀‖) :=
        mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = (‖(L.symm : F →L[ℝ] E)‖ * c) * ‖p - p₀‖ := by ring
    _ ≤ (1 / 2) * ‖p - p₀‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

/-- If `H p₀ = 0` on real Banach spaces and `H` is Fréchet differentiable at `p₀` with bijective
derivative `L : E →L[ℝ] F`, then `p₀` is an isolated zero of `H`. -/
theorem isIsolatedExtendedZero_of_bijective_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {H : E → F} {p₀ : E} {L : E →L[ℝ] F} (h0 : H p₀ = 0)
    (hH : HasFDerivAt H L p₀) (hbij : Function.Bijective L) : IsIsolatedExtendedZero H p₀ := by
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  exact isIsolatedExtendedZero_of_equiv_fderiv (L := e) h0
    ((ContinuousLinearEquiv.coe_ofBijective L _ _).symm ▸ hH)

/-- Positive non-vacuity witness: `0` is an isolated zero of `id : ℝ → ℝ`. -/
theorem isIsolatedExtendedZero_id_zero : IsIsolatedExtendedZero (id : ℝ → ℝ) 0 :=
  IsIsolatedExtendedZero.of_unique rfl fun _ hp ↦ hp

/-- Negative witness: `0` is not an isolated zero of the constant zero map on `ℝ`. -/
theorem not_isIsolatedExtendedZero_const_zero :
    ¬ IsIsolatedExtendedZero (fun _ : ℝ ↦ (0 : ℝ)) 0 := by
  rintro ⟨_, U, hU, h0, huniq⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  have hmem : r / 2 ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
  linarith [huniq (r / 2) hmem rfl]

end IsolatedZero

/-! ### 2. Codimension-m and Codimension-2 Bifurcation Theorem -/

section CodimHelpers
variable {Λ X Y : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma fderiv_slice_eq_comp_inr {g : Λ × X → Y} {J : Set Λ} {O : Set X}
    (hJ : IsOpen J) (hO : IsOpen O) (hg : ContDiffOn ℝ 2 g (J ×ˢ O))
    {lam : Λ} (hlam : lam ∈ J) {x : X} (hx : x ∈ O) :
    fderiv ℝ (fun u ↦ g (lam, u)) x = (fderiv ℝ g (lam, x)).comp (.inr ℝ Λ X) := by
  have hdiff : DifferentiableAt ℝ g (lam, x) :=
    (hg.contDiffAt ((hJ.prod hO).mem_nhds ⟨hlam, hx⟩)).differentiableAt (by norm_num)
  exact (hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right lam x)).fderiv

private lemma hadamard_smul_integral_eq [CompleteSpace Y] {g : Λ × X → Y} {J : Set Λ} {O : Set X}
    (hJ : IsOpen J) (hO : IsOpen O) (hg : ContDiffOn ℝ 2 g (J ×ˢ O))
    {lam : Λ} (hlam : lam ∈ J) (hg0 : g (lam, 0) = 0) (α : ℝ) (v : X)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, s • (α • v) ∈ O) :
    g (lam, α • v) =
      α • ∫ s in (0 : ℝ)..1, fderiv ℝ (fun u ↦ g (lam, u)) (s • (α • v)) v := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ g (lam, t • (α • v)))
      (α • fderiv ℝ (fun u ↦ g (lam, u)) (s • (α • v)) v) s := by
    intro s hs; rw [uIcc_of_le zero_le_one] at hs
    have hdiff_g : DifferentiableAt ℝ g (lam, s • (α • v)) :=
      (hg.contDiffAt ((hJ.prod hO).mem_nhds ⟨hlam, hseg s hs⟩)).differentiableAt (by norm_num)
    have hslice : HasFDerivAt (fun u ↦ g (lam, u))
        (fderiv ℝ (fun u ↦ g (lam, u)) (s • (α • v))) (s • (α • v)) :=
      (hdiff_g.comp (s • (α • v))
        ((differentiableAt_const lam).prodMk differentiableAt_id)).hasFDerivAt
    have hray : HasDerivAt (fun t : ℝ ↦ t • (α • v)) (α • v) s := by
      simpa using (hasDerivAt_id s).smul_const (α • v)
    simpa [Function.comp_def, map_smul] using hslice.comp_hasDerivAt s hray
  have hcont_fd : ContinuousOn (fun p : Λ × X ↦ fderiv ℝ g p) (J ×ˢ O) :=
    hg.continuousOn_fderiv_of_isOpen (hJ.prod hO) (by norm_num)
  have hcont_int : ContinuousOn
      (fun s : ℝ ↦ α • fderiv ℝ (fun u ↦ g (lam, u)) (s • (α • v)) v) (Icc 0 1) := by
    have h1 : ContinuousOn (fun s : ℝ ↦ α • fderiv ℝ g (lam, s • (α • v)) (0, v)) (Icc 0 1) :=
      ((hcont_fd.comp (by fun_prop : Continuous fun s : ℝ ↦ (lam, s • (α • v))).continuousOn
        fun s hs ↦ ⟨hlam, hseg s hs⟩).clm_apply
          (continuousOn_const (c := ((0 : Λ), v)))).const_smul α
    refine h1.congr fun s hs ↦ ?_
    rw [fderiv_slice_eq_comp_inr hJ hO hg hlam (hseg s hs)]; simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hcont_int.integrableOn_Icc)
  simp only [one_smul, zero_smul, hg0, sub_zero] at hftc
  rw [← hftc, intervalIntegral.integral_smul]

private lemma contDiffOn_hadamard_extended {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
    {g : Λ × X → Y} {J : Set Λ} {O : Set X}
    (hJ : IsOpen J) (hO : IsOpen O) (hg : ContDiffOn ℝ 2 g (J ×ˢ O))
    (l : X →L[ℝ] ℝ × Λ') (uStar : X) {r₀ : ℝ} (hr₀ : Metric.ball (0 : X) r₀ ⊆ O) :
    let Ω : Set (ℝ × (Λ × X)) := {q | q.2.1 ∈ J ∧ |q.1| * ‖uStar + q.2.2‖ < r₀}
    ContDiffOn ℝ 1 (fun q : ℝ × (Λ × X) ↦
      (l q.2.2, ∫ s in (0 : ℝ)..1,
        fderiv ℝ (fun u ↦ g (q.2.1, u)) (s • (q.1 • (uStar + q.2.2))) (uStar + q.2.2))) Ω := by
  intro Ω
  have hfst : ContDiffOn ℝ 1 (fun q : ℝ × (Λ × X) ↦ l q.2.2) Ω :=
    (l.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  set W : Set ((ℝ × (Λ × X)) × ℝ) :=
    {p | (p.1.2.1, p.2 • (p.1.1 • (uStar + p.1.2.2))) ∈ J ×ˢ O}
  have hpos : ContDiff ℝ 1
      (fun p : (ℝ × (Λ × X)) × ℝ ↦ (p.1.2.1, p.2 • (p.1.1 • (uStar + p.1.2.2)))) := by fun_prop
  have hfd_cd : ContDiffOn ℝ 1 (fun p : Λ × X ↦ fderiv ℝ g p) (J ×ˢ O) :=
    hg.fderiv_of_isOpen (hJ.prod hO) (m := 1) (by norm_num)
  have hF_cd : ContDiffOn ℝ 1 (fun p : (ℝ × (Λ × X)) × ℝ ↦
      fderiv ℝ g (p.1.2.1, p.2 • (p.1.1 • (uStar + p.1.2.2))) (0, uStar + p.1.2.2)) W :=
    (hfd_cd.comp hpos.contDiffOn fun _ hp ↦ hp).clm_apply
      (by fun_prop : ContDiff ℝ 1 fun p : (ℝ × (Λ × X)) × ℝ ↦ ((0 : Λ), uStar + p.1.2.2)).contDiffOn
  have hΩW : ∀ q ∈ Ω, ∀ s : unitInterval, (q, (s : ℝ)) ∈ W := fun q hq s ↦ ⟨hq.1, hr₀ (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg s.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) s.property.2) hq.2)⟩
  have hsnd : ContDiffOn ℝ 1 (fun q : ℝ × (Λ × X) ↦
      ∫ s in (0 : ℝ)..1,
        fderiv ℝ (fun u ↦ g (q.2.1, u)) (s • (q.1 • (uStar + q.2.2))) (uStar + q.2.2)) Ω := by
    refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I))
      (integrable_const (1 : ℝ)) continuous_subtypeVal ((hJ.prod hO).preimage hpos.continuous)
      hF_cd hΩW).congr fun q hq ↦ ?_
    rw [TauCeti.intervalIntegral_eq_integral_unitInterval]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    have hmem := hΩW q hq s
    simp only [one_smul]; rw [fderiv_slice_eq_comp_inr hJ hO hg hmem.1 hmem.2]; rfl
  exact hfst.prodMk hsnd

private lemma fderiv_extendedBifurcationMap_zero_snd {Λ' : Type*}
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {g : Λ × X → Y} {J : Set Λ} {O : Set X}
    (hJ : IsOpen J) (hJ0 : (0 : Λ) ∈ J) (hO : IsOpen O) (hO0 : (0 : X) ∈ O)
    (hg : ContDiffOn ℝ 2 g (J ×ˢ O)) (l : X →L[ℝ] ℝ × Λ') (uStar w : X) :
    fderiv ℝ (extendedBifurcationMap g l) (0, uStar) (0, w) =
      (l w, fderiv ℝ (fun u ↦ g (0, u)) 0 w) := by
  have hH_cd : ContDiffOn ℝ 1 (extendedBifurcationMap g l) (J ×ˢ Set.univ) := by
    have h1 : ContDiffOn ℝ 1 (fun p : Λ × X ↦ l p.2 - (1, 0)) (J ×ˢ Set.univ) :=
      ((l.contDiff.comp contDiff_snd).sub contDiff_const).contDiffOn
    have hfd_cd : ContDiffOn ℝ 1 (fun p : Λ × X ↦ fderiv ℝ g p) (J ×ˢ O) :=
      hg.fderiv_of_isOpen (hJ.prod hO) (m := 1) (by norm_num)
    have h2 : ContDiffOn ℝ 1
        (fun p : Λ × X ↦ fderiv ℝ (fun u ↦ g (p.1, u)) 0 p.2) (J ×ˢ Set.univ) :=
      ((hfd_cd.comp (by fun_prop : ContDiff ℝ 1 fun p : Λ × X ↦ (p.1, (0 : X))).contDiffOn
        fun p (hp : p ∈ J ×ˢ Set.univ) ↦ ⟨hp.1, hO0⟩).clm_apply
          (by fun_prop : ContDiff ℝ 1 fun p : Λ × X ↦ ((0 : Λ), p.2)).contDiffOn).congr
        fun p hp ↦ by rw [fderiv_slice_eq_comp_inr hJ hO hg hp.1 hO0]; rfl
    exact h1.prodMk h2
  have hdiff : DifferentiableAt ℝ (extendedBifurcationMap g l) (0, uStar) :=
    (hH_cd.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hJ0, mem_univ _⟩)).differentiableAt
      (by norm_num)
  have hcomp := hdiff.hasFDerivAt.comp uStar (hasFDerivAt_prodMk_right (0 : Λ) uStar)
  have haff : HasFDerivAt (fun u ↦ extendedBifurcationMap g l (0, u))
      (l.prod (fderiv ℝ (fun u ↦ g (0, u)) 0)) uStar :=
    (l.hasFDerivAt.sub_const _).prodMk (fderiv ℝ (fun x ↦ g (0, x)) 0).hasFDerivAt
  simpa using congrArg (fun T : X →L[ℝ] (ℝ × Λ') × Y ↦ T w) (hcomp.unique haff)

private lemma norm_fderiv_zero_le_of_target_zero [CompleteSpace Y]
    {g : Λ × X → Y} {J : Set Λ} {O : Set X}
    (hJ : IsOpen J) (hJ0 : (0 : Λ) ∈ J) (hO : IsOpen O) (hO0 : (0 : X) ∈ O)
    (hg : ContDiffOn ℝ 2 g (J ×ˢ O)) {lam : Λ} (hlam : lam ∈ J) (hg0 : g (lam, 0) = 0)
    {u : X} (hgu : g (lam, u) = 0) {r₀ δ_raw ε : ℝ} (hr₀ : Metric.ball (0 : X) r₀ ⊆ O)
    (hu_r₀ : u ∈ Metric.ball (0 : X) r₀) (hlam_δ : dist lam 0 < δ_raw)
    (hu_δ : ‖u‖ < δ_raw)
    (hδ_raw : ∀ {p : Λ × X}, dist p ((0 : Λ), (0 : X)) < δ_raw →
      dist ((fderiv ℝ g p).comp (.inr ℝ Λ X)) ((fderiv ℝ g (0, 0)).comp (.inr ℝ Λ X)) < ε) :
    ‖fderiv ℝ (fun x ↦ g (0, x)) 0 u‖ ≤ ε * ‖u‖ := by
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, s • u ∈ O := fun s hs ↦ hr₀ (by
    rw [Metric.mem_ball, dist_zero_right] at hu_r₀ ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hu_r₀)
  have hhad := hadamard_smul_integral_eq hJ hO hg hlam hg0 1 u (by simpa using hseg)
  simp only [one_smul] at hhad
  have hcont_fd : ContinuousOn (fun p : Λ × X ↦ fderiv ℝ g p) (J ×ˢ O) :=
    hg.continuousOn_fderiv_of_isOpen (hJ.prod hO) (by norm_num)
  have hcont_s : ContinuousOn (fun s : ℝ ↦ fderiv ℝ (fun x ↦ g (lam, x)) (s • u) u) (Icc 0 1) :=
    ((hcont_fd.comp (by fun_prop : Continuous fun s : ℝ ↦ (lam, s • u)).continuousOn
      fun s hs ↦ ⟨hlam, hseg s hs⟩).clm_apply continuousOn_const).congr fun s hs ↦ by
        rw [fderiv_slice_eq_comp_inr hJ hO hg hlam (hseg s hs)]; rfl
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ fderiv ℝ (fun x ↦ g (lam, x)) (s • u) u) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hcont_s.integrableOn_Icc
  have hDg_eq : fderiv ℝ (fun x ↦ g (0, x)) 0 u = ∫ s in (0 : ℝ)..1,
      (fderiv ℝ (fun x ↦ g (0, x)) 0 u - fderiv ℝ (fun x ↦ g (lam, x)) (s • u) u) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const, sub_zero, one_smul, ← hhad, hgu, sub_zero]
  rw [hDg_eq]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖u‖) fun s hs ↦ ?_).trans
    (by norm_num)
  rw [uIoc_of_le zero_le_one] at hs
  rw [fderiv_slice_eq_comp_inr hJ hO hg hJ0 hO0,
    fderiv_slice_eq_comp_inr hJ hO hg hlam (hseg s ⟨hs.1.le, hs.2⟩), ← sub_apply]
  have hdist : dist (lam, s • u) ((0 : Λ), (0 : X)) < δ_raw := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hlam_δ, ?_⟩
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hu_δ
  have hop : ‖(fderiv ℝ g (0, 0)).comp (.inr ℝ Λ X) -
      (fderiv ℝ g (lam, s • u)).comp (.inr ℝ Λ X)‖ ≤ ε := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact (hδ_raw hdist).le
  exact (((fderiv ℝ g (0, 0)).comp (.inr ℝ Λ X) -
    (fderiv ℝ g (lam, s • u)).comp (.inr ℝ Λ X)).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg u))

private lemma seg_mem_of_norm_lt {r₀ : ℝ} {O : Set X} (hr₀ : Metric.ball (0 : X) r₀ ⊆ O)
    {v : X} (hv : ‖v‖ < r₀) : ∀ s ∈ Icc (0 : ℝ) 1, s • v ∈ O := fun s hs ↦ hr₀ (by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hv)

private lemma hadamard_integral_eq_zero_of_g_zero [CompleteSpace Y] {g : Λ × X → Y}
    {J : Set Λ} {O : Set X} (hJ : IsOpen J) (hO : IsOpen O) (hg : ContDiffOn ℝ 2 g (J ×ˢ O))
    {lam : Λ} (hlam : lam ∈ J) (hg0 : g (lam, 0) = 0) {r₀ α : ℝ} (hr₀ : Metric.ball (0 : X) r₀ ⊆ O)
    {v : X} (hnorm : ‖α • v‖ < r₀) (hα : α ≠ 0) (hgu : g (lam, α • v) = 0) :
    ∫ s in (0 : ℝ)..1, fderiv ℝ (fun u ↦ g (lam, u)) (s • (α • v)) v = 0 := by
  have hftc := hadamard_smul_integral_eq hJ hO hg hlam hg0 α v (seg_mem_of_norm_lt hr₀ hnorm)
  rw [hgu] at hftc
  exact (smul_eq_zero.mp hftc.symm).resolve_left hα

private lemma g_eq_zero_of_hadamard_integral_zero [CompleteSpace Y] {g : Λ × X → Y}
    {J : Set Λ} {O : Set X} (hJ : IsOpen J) (hO : IsOpen O) (hg : ContDiffOn ℝ 2 g (J ×ˢ O))
    {lam : Λ} (hlam : lam ∈ J) (hg0 : g (lam, 0) = 0) {r₀ α : ℝ} (hr₀ : Metric.ball (0 : X) r₀ ⊆ O)
    {v : X} (hnorm : ‖α • v‖ < r₀)
    (hint : ∫ s in (0 : ℝ)..1, fderiv ℝ (fun u ↦ g (lam, u)) (s • (α • v)) v = 0) :
    g (lam, α • v) = 0 := by
  rw [hadamard_smul_integral_eq hJ hO hg hlam hg0 α v (seg_mem_of_norm_lt hr₀ hnorm), hint,
    smul_zero]

private lemma hadamard_zero_slice_fderiv [CompleteSpace Y] {Λ' : Type*}
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {g : Λ × X → Y}
    {l : X →L[ℝ] ℝ × Λ'} {uStar : X} (hl_uStar : l uStar = (1, 0))
    {Φ : ℝ × (Λ × X) → (ℝ × Λ') × Y}
    (hΦ_def : ∀ q, Φ q = (l q.2.2, ∫ s in (0 : ℝ)..1,
      fderiv ℝ (fun u ↦ g (q.2.1, u)) (s • (q.1 • (uStar + q.2.2))) (uStar + q.2.2)))
    (hdiff : DifferentiableAt ℝ Φ (0, (0, 0))) :
    (∀ p : Λ × X, Φ (0, p) = extendedBifurcationMap g l (p.1, uStar + p.2)) ∧
      (fderiv ℝ Φ (0, (0, 0))).comp (.inr ℝ ℝ (Λ × X)) =
        fderiv ℝ (extendedBifurcationMap g l) (0, uStar) := by
  have hslice : ∀ p : Λ × X, Φ (0, p) = extendedBifurcationMap g l (p.1, uStar + p.2) := by
    rintro ⟨lam, η⟩
    have h1 : l (uStar + η) - (1, 0) = l η := by rw [map_add, hl_uStar, add_sub_cancel_left]
    rw [hΦ_def]
    simp only [extendedBifurcationMap, zero_smul, smul_zero, intervalIntegral.integral_const,
      sub_zero, one_smul, h1]
  refine ⟨hslice, ?_⟩
  have h1 := hdiff.hasFDerivAt.comp (0, 0) (hasFDerivAt_prodMk_right (0 : ℝ) (0, 0))
  have hshift : Φ ∘ Prod.mk (0 : ℝ) =
      fun p : Λ × X ↦ extendedBifurcationMap g l (p + (0, uStar)) := funext fun ⟨lam, η⟩ ↦ by
    change Φ (0, (lam, η)) = _
    rw [hslice, Prod.mk_add_mk, add_zero, add_comm]
  rw [← h1.fderiv, hshift, fderiv_comp_add_right]; simp

private lemma ker_l_norm_le_of_fderiv_equiv {Λ' : Type*}
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {g : Λ × X → Y} {J : Set Λ} {O : Set X}
    (hJ : IsOpen J) (hJ0 : (0 : Λ) ∈ J) (hO : IsOpen O) (hO0 : (0 : X) ∈ O)
    (hg : ContDiffOn ℝ 2 g (J ×ˢ O)) (l : X →L[ℝ] ℝ × Λ') (uStar : X)
    (eDH : (Λ × X) ≃L[ℝ] (ℝ × Λ') × Y)
    (heDH_coe : (eDH : Λ × X →L[ℝ] (ℝ × Λ') × Y) =
      fderiv ℝ (extendedBifurcationMap g l) (0, uStar))
    {w : X} (hlw : l w = 0) :
    ‖w‖ ≤ (‖(eDH.symm : (ℝ × Λ') × Y →L[ℝ] Λ × X)‖ + 1) * ‖fderiv ℝ (fun u ↦ g (0, u)) 0 w‖ := by
  have hew : eDH ((0 : Λ), w) = ((0 : ℝ × Λ'), fderiv ℝ (fun u ↦ g (0, u)) 0 w) := by
    change (eDH : Λ × X →L[ℝ] (ℝ × Λ') × Y) (0, w) = _
    rw [heDH_coe, fderiv_extendedBifurcationMap_zero_snd hJ hJ0 hO hO0 hg l uStar w, hlw]
  have hnorm3 : ‖eDH ((0 : Λ), w)‖ = ‖fderiv ℝ (fun u ↦ g (0, u)) 0 w‖ := by
    rw [hew, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  calc ‖w‖ ≤ ‖((0 : Λ), w)‖ := le_max_right _ _
    _ ≤ ‖(eDH.symm : (ℝ × Λ') × Y →L[ℝ] Λ × X)‖ * ‖eDH ((0 : Λ), w)‖ := by
        simpa using (eDH.symm : (ℝ × Λ') × Y →L[ℝ] Λ × X).le_opNorm (eDH ((0 : Λ), w))
    _ ≤ (‖(eDH.symm : (ℝ × Λ') × Y →L[ℝ] Λ × X)‖ + 1) * ‖fderiv ℝ (fun u ↦ g (0, u)) 0 w‖ := by
        rw [hnorm3]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma exists_contraction_eps {C r_η uNorm : ℝ} (hC : 0 < C) (hr_η : 0 < r_η)
    (hu : 0 ≤ uNorm) : ∃ ε : ℝ, 0 < ε ∧ C * ε ≤ 1 / 2 ∧ 2 * C * ε * uNorm < r_η := by
  refine ⟨min ((2 * C)⁻¹) (r_η / (4 * C * (uNorm + 1))),
    lt_min (by positivity) (by positivity),
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans (by field_simp; rfl), ?_⟩
  have h1 : 2 * C * min ((2 * C)⁻¹) (r_η / (4 * C * (uNorm + 1))) * uNorm ≤
      2 * C * (r_η / (4 * C * (uNorm + 1))) * uNorm := by gcongr; exact min_le_right _ _
  have h2 : 2 * C * (r_η / (4 * C * (uNorm + 1))) * uNorm =
      (r_η / 2) * (uNorm / (uNorm + 1)) := by
    have : uNorm + 1 ≠ 0 := by positivity
    field_simp [hC.ne', this]; ring
  have h3 : (r_η / 2) * (uNorm / (uNorm + 1)) < r_η / 2 := by
    simpa using mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith))
      (half_pos hr_η)
  linarith

private lemma contraction_decomp_of_ker_bound {u uStar : X} (hu0 : u ≠ 0) {α C ε r_η : ℝ}
    (hCε_nonneg : 0 ≤ C * ε) (hCε_half : C * ε ≤ 1 / 2)
    (h2Cε : 2 * C * ε * ‖uStar‖ < r_η)
    (hw_le : ‖u - α • uStar‖ ≤ C * ε * ‖u‖) :
    α ≠ 0 ∧ α • (uStar + α⁻¹ • (u - α • uStar)) = u ∧
      α⁻¹ • (u - α • uStar) ∈ Metric.ball (0 : X) r_η := by
  set w : X := u - α • uStar
  have hu_tri : ‖u‖ ≤ |α| * ‖uStar‖ + ‖w‖ := by
    simpa [w, norm_smul, Real.norm_eq_abs] using norm_add_le (α • uStar) w
  have hw_le_α : ‖w‖ ≤ 2 * C * ε * |α| * ‖uStar‖ := by
    have h1 := hw_le.trans (mul_le_mul_of_nonneg_left hu_tri hCε_nonneg)
    have h2 := mul_le_mul_of_nonneg_right hCε_half (norm_nonneg w)
    linarith
  have hα_ne : α ≠ 0 := by
    intro hα0; rw [hα0, abs_zero, mul_zero, zero_mul] at hw_le_α
    have hw0 : w = 0 := norm_eq_zero.mp (le_antisymm hw_le_α (norm_nonneg w))
    exact hu0 (by simpa [w, hα0] using sub_eq_zero.mp hw0)
  refine ⟨hα_ne, ?_, ?_⟩
  · rw [smul_add, smul_smul, mul_inv_cancel₀ hα_ne, one_smul]; simp [w]
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv]
    have hα_pos : 0 < |α| := abs_pos.mpr hα_ne
    calc |α|⁻¹ * ‖w‖ ≤ |α|⁻¹ * (2 * C * ε * |α| * ‖uStar‖) :=
          mul_le_mul_of_nonneg_left hw_le_α (inv_nonneg.mpr hα_pos.le)
      _ = 2 * C * ε * ‖uStar‖ := by field_simp [hα_pos.ne']
      _ < r_η := h2Cε

omit [NormedSpace ℝ Λ] [NormedSpace ℝ X] in
private lemma exists_triple_ball_of_eventually_nhds {P : ℝ × (Λ × X) → Prop}
    (hP : ∀ᶠ q in 𝓝 ((0 : ℝ), ((0 : Λ), (0 : X))), P q) :
    ∃ a₂ r_lam r_η : ℝ, 0 < a₂ ∧ 0 < r_lam ∧ 0 < r_η ∧
      ∀ {α lam η}, α ∈ Metric.ball (0 : ℝ) a₂ → lam ∈ Metric.ball (0 : Λ) r_lam →
        η ∈ Metric.ball (0 : X) r_η → P (α, (lam, η)) := by
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp (nhds_prod_eq (x := (0 : ℝ))
    (y := ((0 : Λ), (0 : X))) ▸ hP)
  obtain ⟨a₂, ha₂, ha₂_sub⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨B₁, hB₁, B₂, hB₂, hB12⟩ := Filter.mem_prod_iff.mp (nhds_prod_eq (x := (0 : Λ))
    (y := (0 : X)) ▸ hB)
  obtain ⟨r_lam, hr_lam, hr_lam_sub⟩ := Metric.mem_nhds_iff.mp hB₁
  obtain ⟨r_η, hr_η, hr_η_sub⟩ := Metric.mem_nhds_iff.mp hB₂
  exact ⟨a₂, r_lam, r_η, ha₂, hr_lam, hr_η, fun hα hlam hη ↦
    hAB ⟨ha₂_sub hα, hB12 ⟨hr_lam_sub hlam, hr_η_sub hη⟩⟩⟩

end CodimHelpers

section CodimBifurcation
variable {Λ Λ' X Y : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [CompleteSpace Λ']
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Kawanago's codimension-$m$ local bifurcation theorem via extended systems.**
Let $\Lambda, \Lambda', X, Y$ be real Banach spaces, $J \subseteq \Lambda$ and $O \subseteq X$ be
open neighborhoods of $0$, and $g : \Lambda \times X \to Y$ be $C^2$ on $J \times O$ with
$g(\lambda, 0) = 0$ on $J$. Given $l = (l_1, l_2) : X \to \mathbb{R} \times \Lambda'$ and
$u^* \in X$ with $H(0, u^*) = 0$ and bijective Fréchet derivative $D H(0, u^*)$ for
$H = \mathrm{extendedBifurcationMap}\; g\; l$, there exist an open neighborhood
$W \subseteq J \times O$ of $(0, 0)$, $a > 0$, and $C^1$ curves $\zeta : (-a, a) \to \Lambda$,
$\eta : (-a, a) \to X$ with $\zeta(0) = 0$, $\eta(0) = 0$, $l(\eta(\alpha)) = 0$, such that the
zero set of `bifurcationTargetMap g l₂` in $W$ equals the union of the trivial branch $u = 0$ and
the bifurcating curve $\alpha \mapsto (\zeta(\alpha), \alpha u^* + \alpha \eta(\alpha))$. -/
theorem exists_codimBifurcation_of_bijective
    {J : Set Λ} (hJ : IsOpen J) (hJ0 : (0 : Λ) ∈ J)
    {O : Set X} (hO : IsOpen O) (hO0 : (0 : X) ∈ O)
    {g : Λ × X → Y} (hg : ContDiffOn ℝ 2 g (J ×ˢ O)) (hg0 : ∀ lam ∈ J, g (lam, 0) = 0)
    (l : X →L[ℝ] ℝ × Λ') (uStar : X)
    (hH0 : extendedBifurcationMap g l (0, uStar) = 0)
    (hHbij : Function.Bijective (fderiv ℝ (extendedBifurcationMap g l) (0, uStar))) :
    ∃ (W : Set (Λ × X)) (a : ℝ) (ζ : ℝ → Λ) (η : ℝ → X),
      IsOpen W ∧ ((0 : Λ), (0 : X)) ∈ W ∧ W ⊆ J ×ˢ O ∧ 0 < a ∧
      ContDiffOn ℝ 1 ζ (Ioo (-a) a) ∧ ContDiffOn ℝ 1 η (Ioo (-a) a) ∧
      ζ 0 = 0 ∧ η 0 = 0 ∧
      (∀ α ∈ Ioo (-a) a, l (η α) = 0) ∧
      (∀ α ∈ Ioo (-a) a, (ζ α, α • uStar + α • η α) ∈ W) ∧
      {p ∈ W | bifurcationTargetMap g ((ContinuousLinearMap.snd ℝ ℝ Λ').comp l) p = 0} =
        {p ∈ W | p.2 = 0} ∪ (fun α ↦ (ζ α, α • uStar + α • η α)) '' Ioo (-a) a := by
  have hl_uStar : l uStar = (1, 0) := ((extendedBifurcationMap_eq_zero_iff g l _).mp hH0).1
  have hDg_uStar : fderiv ℝ (fun u ↦ g (0, u)) 0 uStar = 0 :=
    ((extendedBifurcationMap_eq_zero_iff g l _).mp hH0).2
  set l₁ : X →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Λ').comp l
  set l₂ : X →L[ℝ] Λ' := (ContinuousLinearMap.snd ℝ ℝ Λ').comp l
  have hl₁_uStar : l₁ uStar = 1 := congrArg Prod.fst hl_uStar
  have hl₂_uStar : l₂ uStar = 0 := congrArg Prod.snd hl_uStar
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hO 0 hO0
  set Φ : ℝ × (Λ × X) → (ℝ × Λ') × Y := fun q ↦ (l q.2.2, ∫ s in (0 : ℝ)..1,
    fderiv ℝ (fun u ↦ g (q.2.1, u)) (s • (q.1 • (uStar + q.2.2))) (uStar + q.2.2))
  set Ω : Set (ℝ × (Λ × X)) := {q | q.2.1 ∈ J ∧ |q.1| * ‖uStar + q.2.2‖ < r₀}
  have hΩ_open : IsOpen Ω := (hJ.preimage (continuous_fst.comp continuous_snd)).inter
    (isOpen_lt ((continuous_abs.comp continuous_fst).mul
      ((continuous_const.add (continuous_snd.comp continuous_snd)).norm)) continuous_const)
  have hΩ_mem : ((0 : ℝ), ((0 : Λ), (0 : X))) ∈ Ω := ⟨hJ0, by simpa using hr₀_pos⟩
  have hΦ_cd : ContDiffOn ℝ 1 Φ Ω := contDiffOn_hadamard_extended hJ hO hg l uStar hr₀_sub
  obtain ⟨hΦ_zero_slice, hD₂Φ_eq⟩ := hadamard_zero_slice_fderiv (Φ := Φ) hl_uStar (fun _ ↦ rfl)
    ((hΦ_cd.contDiffAt (hΩ_open.mem_nhds hΩ_mem)).differentiableAt one_ne_zero)
  have hΦ0 : Φ (0, (0, 0)) = 0 := by rw [hΦ_zero_slice, add_zero]; exact hH0
  let eDH : (Λ × X) ≃L[ℝ] (ℝ × Λ') × Y := ContinuousLinearEquiv.ofBijective
    (fderiv ℝ (extendedBifurcationMap g l) (0, uStar))
    (LinearMap.ker_eq_bot.mpr hHbij.1) (LinearMap.range_eq_top.mpr hHbij.2)
  have heDH_coe : (eDH : Λ × X →L[ℝ] (ℝ × Λ') × Y) =
      fderiv ℝ (extendedBifurcationMap g l) (0, uStar) :=
    ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hi : (fderiv ℝ Φ (0, (0, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ (Λ × X)).IsInvertible :=
    ⟨eDH, heDH_coe.trans hD₂Φ_eq.symm⟩
  obtain ⟨U₁, hU₁_open, h0U₁, hφ_cd⟩ := ContDiffOn.exists_isOpen_contDiffOn_implicitFunction
    (n := (1 : ℕ∞ω)) (by exact_mod_cast hΦ_cd) hΩ_open hΩ_mem one_ne_zero hi
  set φ : ℝ → Λ × X := ((by exact_mod_cast hΦ_cd : ContDiffOn ℝ (1 : ℕ∞ω) Φ Ω).contDiffAt
    (hΩ_open.mem_nhds hΩ_mem)).implicitFunction one_ne_zero hi
  have hφ0 : φ 0 = (0, 0) := ContDiffAt.implicitFunction_apply_self _ one_ne_zero hi
  have hφ_sol : ∀ᶠ α in 𝓝 (0 : ℝ), Φ (α, φ α) = 0 := by
    simpa [hΦ0] using ContDiffAt.eventually_apply_implicitFunction _ one_ne_zero hi
  have hφ_uniq : ∀ᶠ q : ℝ × (Λ × X) in 𝓝 ((0 : ℝ), ((0 : Λ), (0 : X))), Φ q = 0 ↔ φ q.1 = q.2 := by
    simpa [hΦ0] using ContDiffAt.eventually_apply_eq_iff_implicitFunction _ one_ne_zero hi
  have h0U₁' : (0 : ℝ) ∈ U₁ := h0U₁
  have hφ_cont0 : ContinuousAt φ 0 := hφ_cd.continuousOn.continuousAt (hU₁_open.mem_nhds h0U₁')
  have hφ_in_Ω : ∀ᶠ α in 𝓝 (0 : ℝ), (α, φ α) ∈ Ω :=
    (by simpa [hφ0] using tendsto_id.prodMk_nhds hφ_cont0.tendsto :
      Tendsto (fun α : ℝ ↦ (α, φ α)) (𝓝 0) (𝓝 (0, (0, 0)))) (hΩ_open.mem_nhds hΩ_mem)
  have ha1_nhds : ∀ᶠ α in 𝓝 (0 : ℝ), α ∈ U₁ ∧ Φ (α, φ α) = 0 ∧ (α, φ α) ∈ Ω := by
    filter_upwards [hU₁_open.mem_nhds h0U₁', hφ_sol, hφ_in_Ω] with α h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨a₁, ha₁_pos, ha₁_sub⟩ := Metric.mem_nhds_iff.mp ha1_nhds
  obtain ⟨a₂, r_lam, r_η, ha₂_pos, hr_lam_pos, hr_η_pos, huniq_ball⟩ :=
    exists_triple_ball_of_eventually_nhds hφ_uniq
  set C : ℝ := ‖(eDH.symm : (ℝ × Λ') × Y →L[ℝ] Λ × X)‖ + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨ε, hε_pos, hCε_half, h2Cε_uStar⟩ :=
    exists_contraction_eps hC_pos hr_η_pos (norm_nonneg uStar)
  have hD2_cont : ContinuousAt (fun p : Λ × X ↦ (fderiv ℝ g p).comp (.inr ℝ Λ X)) (0, 0) :=
    ((ContinuousLinearMap.precomp Y (.inr ℝ Λ X)).continuous.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen (hJ.prod hO) (by norm_num))).continuousAt
        ((hJ.prod hO).mem_nhds ⟨hJ0, hO0⟩)
  obtain ⟨δ_raw, hδ_raw_pos, hδ_raw⟩ := Metric.continuousAt_iff.mp hD2_cont ε hε_pos
  obtain ⟨r_J, hr_J_pos, hr_J_sub⟩ := Metric.isOpen_iff.mp hJ 0 hJ0
  set δ_lam : ℝ := min (min r_J r_lam) δ_raw; set δ_u : ℝ := min r₀ δ_raw
  have hδ_lam_pos : 0 < δ_lam := lt_min (lt_min hr_J_pos hr_lam_pos) hδ_raw_pos
  have hδ_u_pos : 0 < δ_u := lt_min hr₀_pos hδ_raw_pos
  set ζ : ℝ → Λ := fun α ↦ (φ α).1; set η : ℝ → X := fun α ↦ (φ α).2
  have hbranch_cont : ContinuousAt (fun α : ℝ ↦ (ζ α, α • uStar + α • η α)) 0 :=
    (continuous_fst.continuousAt.comp hφ_cont0).prodMk
      ((continuousAt_id.smul_const uStar).add
        (continuousAt_id.smul (continuous_snd.continuousAt.comp hφ_cont0)))
  obtain ⟨a₃, ha₃_pos, ha₃_sub⟩ := Metric.mem_nhds_iff.mp
    (hbranch_cont.tendsto ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      (by simp [ζ, η, hφ0, hδ_lam_pos, hδ_u_pos] : (ζ 0, (0 : ℝ) • uStar + (0 : ℝ) • η 0) ∈
        Metric.ball (0 : Λ) δ_lam ×ˢ Metric.ball (0 : X) δ_u)))
  set a : ℝ := min (min a₁ a₂) a₃
  have ha_pos : 0 < a := lt_min (lt_min ha₁_pos ha₂_pos) ha₃_pos
  set W : Set (Λ × X) :=
    {p | p.1 ∈ Metric.ball (0 : Λ) δ_lam ∧ p.2 ∈ Metric.ball (0 : X) δ_u ∧ |l₁ p.2| < a}
  have hW_open : IsOpen W := (Metric.isOpen_ball.preimage continuous_fst).inter
    ((Metric.isOpen_ball.preimage continuous_snd).inter
      (isOpen_lt (continuous_abs.comp (l₁.continuous.comp continuous_snd)) continuous_const))
  have hW_sub : W ⊆ J ×ˢ O := fun ⟨lam, u⟩ ⟨hlam, hu, _⟩ ↦
    ⟨hr_J_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hlam),
      hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) hu)⟩
  have hIoo_ball : ∀ {b : ℝ}, a ≤ b → ∀ α ∈ Ioo (-a) a, α ∈ Metric.ball (0 : ℝ) b :=
    fun hb α hα ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hφ_cd_a : ContDiffOn ℝ 1 φ (Ioo (-a) a) := by
    exact_mod_cast (hφ_cd.mono fun α hα ↦
      (ha₁_sub (hIoo_ball ((min_le_left _ _).trans (min_le_left _ _)) α hα)).1)
  have hl_η : ∀ α ∈ Ioo (-a) a, l (η α) = 0 := fun α hα ↦
    congrArg Prod.fst (ha₁_sub (hIoo_ball ((min_le_left _ _).trans (min_le_left _ _)) α hα)).2.1
  have hbranch_W : ∀ α ∈ Ioo (-a) a, (ζ α, α • uStar + α • η α) ∈ W := fun α hα ↦ by
    have hmem := ha₃_sub (hIoo_ball (min_le_right _ _) α hα)
    refine ⟨hmem.1, hmem.2, ?_⟩
    have hl1_η : l₁ (η α) = 0 := congrArg Prod.fst (hl_η α hα)
    have : l₁ (α • uStar + α • η α) = α := by simp [map_add, map_smul, hl₁_uStar, hl1_η]
    rw [this, abs_lt]; exact hα
  refine ⟨W, a, ζ, η, hW_open, ⟨Metric.mem_ball_self hδ_lam_pos, Metric.mem_ball_self hδ_u_pos,
    by simpa using ha_pos⟩, hW_sub, ha_pos, hφ_cd_a.fst, hφ_cd_a.snd,
    congrArg Prod.fst hφ0, congrArg Prod.snd hφ0, hl_η, hbranch_W, ?_⟩
  ext ⟨lam, u⟩; constructor
  · rintro ⟨hpW, hp0⟩
    obtain ⟨hl2u, hgu⟩ := (bifurcationTargetMap_eq_zero_iff g l₂ (lam, u)).mp hp0
    by_cases hu0 : u = 0
    · exact Or.inl ⟨hpW, hu0⟩
    · right
      set α : ℝ := l₁ u; set w : X := u - α • uStar
      have hlw : l w = 0 := Prod.ext
        (by change l₁ (u - α • uStar) = 0; simp [map_sub, map_smul, hl₁_uStar, α])
        (by change l₂ (u - α • uStar) = 0; simp [map_sub, map_smul, hl₂_uStar, hl2u])
      have hlam_J : lam ∈ J := (hW_sub hpW).1
      have hDg_u_le := norm_fderiv_zero_le_of_target_zero hJ hJ0 hO hO0 hg hlam_J (hg0 lam hlam_J)
        hgu hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) hpW.2.1)
        (lt_of_lt_of_le (Metric.mem_ball.mp hpW.1) (min_le_right _ _))
        (by simpa [dist_zero_right] using
          lt_of_lt_of_le (Metric.mem_ball.mp hpW.2.1) (min_le_right _ _))
        fun h ↦ hδ_raw h
      have hw_le_u : ‖w‖ ≤ C * ε * ‖u‖ := calc
        ‖w‖ ≤ C * ‖fderiv ℝ (fun x ↦ g (0, x)) 0 w‖ :=
            ker_l_norm_le_of_fderiv_equiv hJ hJ0 hO hO0 hg l uStar eDH heDH_coe hlw
        _ = C * ‖fderiv ℝ (fun x ↦ g (0, x)) 0 u‖ := by simp [w, map_sub, map_smul, hDg_uStar]
        _ ≤ C * (ε * ‖u‖) := mul_le_mul_of_nonneg_left hDg_u_le hC_pos.le
        _ = C * ε * ‖u‖ := by ring
      obtain ⟨hα_ne, hu_decomp, hη₀_ball⟩ := contraction_decomp_of_ker_bound hu0
        (mul_nonneg hC_pos.le hε_pos.le) hCε_half h2Cε_uStar hw_le_u
      set η₀ : X := α⁻¹ • w
      have hα_Ioo : α ∈ Ioo (-a) a := abs_lt.mp hpW.2.2
      have hΦ_zero : Φ (α, (lam, η₀)) = 0 := Prod.ext
        (by change l η₀ = 0; simp [η₀, map_smul, hlw])
        (hadamard_integral_eq_zero_of_g_zero hJ hO hg hlam_J (hg0 lam hlam_J) hr₀_sub
          (by rw [hu_decomp]
              simpa [dist_zero_right] using Metric.ball_subset_ball (min_le_left _ _) hpW.2.1)
          hα_ne (by rwa [hu_decomp]))
      have heq_φ : φ α = (lam, η₀) := (huniq_ball
        (hIoo_ball ((min_le_left _ _).trans (min_le_right _ _)) α hα_Ioo)
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hpW.1)
        hη₀_ball).mp hΦ_zero
      refine ⟨α, hα_Ioo, Prod.ext ?_ ?_⟩
      · dsimp only; exact congrArg Prod.fst heq_φ
      · dsimp only
        rw [show η α = η₀ from congrArg Prod.snd heq_φ, ← smul_add, hu_decomp]
  · rintro (⟨hpW, hu0⟩ | ⟨α, hα, hpeq⟩)
    · subst hu0; exact ⟨hpW, bifurcationTargetMap_zero_snd (hg0 lam (hW_sub hpW).1)⟩
    · rw [← hpeq]; refine ⟨hbranch_W α hα, (bifurcationTargetMap_eq_zero_iff g l₂ _).mpr ⟨?_, ?_⟩⟩
      · have hl2_η : l₂ (η α) = 0 := congrArg Prod.snd (hl_η α hα)
        simp [map_add, map_smul, hl₂_uStar, hl2_η]
      · have hα1 := ha₁_sub (hIoo_ball ((min_le_left _ _).trans (min_le_left _ _)) α hα)
        dsimp only; rw [← smul_add]
        exact g_eq_zero_of_hadamard_integral_zero hJ hO hg hα1.2.2.1 (hg0 (ζ α) hα1.2.2.1)
          hr₀_sub (by rw [norm_smul, Real.norm_eq_abs]; exact hα1.2.2.2)
          (congrArg Prod.snd hα1.2.1)

/-- **Codimension-2 specialization** of `exists_codimBifurcation_of_bijective` with
$\Lambda = \mathbb{R} \times \mathbb{R}$ and $\Lambda' = \mathbb{R}$. -/
theorem exists_codimTwo_bifurcation_of_bijective
    {J : Set (ℝ × ℝ)} (hJ : IsOpen J) (hJ0 : ((0 : ℝ), (0 : ℝ)) ∈ J)
    {O : Set X} (hO : IsOpen O) (hO0 : (0 : X) ∈ O)
    {g : (ℝ × ℝ) × X → Y} (hg : ContDiffOn ℝ 2 g (J ×ˢ O)) (hg0 : ∀ lam ∈ J, g (lam, 0) = 0)
    (l : X →L[ℝ] ℝ × ℝ) (uStar : X)
    (hH0 : extendedBifurcationMap g l ((0, 0), uStar) = 0)
    (hHbij : Function.Bijective (fderiv ℝ (extendedBifurcationMap g l) ((0, 0), uStar))) :
    ∃ (W : Set ((ℝ × ℝ) × X)) (a : ℝ) (ζ : ℝ → ℝ × ℝ) (η : ℝ → X),
      IsOpen W ∧ (((0 : ℝ), (0 : ℝ)), (0 : X)) ∈ W ∧ W ⊆ J ×ˢ O ∧ 0 < a ∧
      ContDiffOn ℝ 1 ζ (Ioo (-a) a) ∧ ContDiffOn ℝ 1 η (Ioo (-a) a) ∧
      ζ 0 = (0, 0) ∧ η 0 = 0 ∧
      (∀ α ∈ Ioo (-a) a, l (η α) = 0) ∧
      (∀ α ∈ Ioo (-a) a, (ζ α, α • uStar + α • η α) ∈ W) ∧
      {p ∈ W | bifurcationTargetMap g ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp l) p = 0} =
        {p ∈ W | p.2 = 0} ∪ (fun α ↦ (ζ α, α • uStar + α • η α)) '' Ioo (-a) a :=
  exists_codimBifurcation_of_bijective hJ hJ0 hO hO0 hg hg0 l uStar hH0 hHbij

end CodimBifurcation

/-! ### 3. Sharpness Counterexample (Bare Isolated Zero) and Positive Codimension-2 Witness -/

section CounterexampleAndWitness

private lemma fderiv_cubic_pair_zero (a b : ℝ) :
    fderiv ℝ (fun v : ℝ × ℝ ↦ (a * v.1 + v.1 ^ 3, b * v.1)) (0, 0) =
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  have hfst : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsq : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1 * v.1) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    simpa using hfst.fun_mul hfst
  have hcube : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1 ^ 3) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    have h3 : (fun v : ℝ × ℝ ↦ v.1 ^ 3) = fun v : ℝ × ℝ ↦ v.1 * (v.1 * v.1) := by
      funext v; ring
    rw [h3]; simpa using hfst.fun_mul hsq
  have h1 : HasFDerivAt (fun v : ℝ × ℝ ↦ a * v.1 + v.1 ^ 3)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
    simpa using (hfst.const_mul a).fun_add hcube
  have h2 : HasFDerivAt (fun v : ℝ × ℝ ↦ b * v.1) (b • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
    simpa using hfst.const_mul b
  exact (h1.prodMk h2).fderiv

/-- Polynomial counterexample showing bare topological isolatedness of the zero $((0, 0), (1, 0))$
of the extended system does **not** yield a bifurcating curve:
$g((\lambda_1, \lambda_2), (u_1, u_2)) = (\lambda_1^2 u_1 + u_1^3, \lambda_2 u_1)$. -/
def isolatedZeroCounterexampleMap (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  (p.1.1 ^ 2 * p.2.1 + p.2.1 ^ 3, p.1.2 * p.2.1)

/-- Definitional unfolding of `Bifurcation.isolatedZeroCounterexampleMap`. -/
theorem isolatedZeroCounterexampleMap_def (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    isolatedZeroCounterexampleMap p = (p.1.1 ^ 2 * p.2.1 + p.2.1 ^ 3, p.1.2 * p.2.1) := by rfl

@[simp, grind =]
theorem isolatedZeroCounterexampleMap_apply (lam₁ lam₂ u₁ u₂ : ℝ) :
    isolatedZeroCounterexampleMap ((lam₁, lam₂), (u₁, u₂)) =
      (lam₁ ^ 2 * u₁ + u₁ ^ 3, lam₂ * u₁) := by rfl

/-- `isolatedZeroCounterexampleMap` is $C^\infty$ globally. -/
theorem contDiff_isolatedZeroCounterexampleMap : ContDiff ℝ ⊤ isolatedZeroCounterexampleMap := by
  change ContDiff ℝ ⊤ fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.1 ^ 2 * p.2.1 + p.2.1 ^ 3, p.1.2 * p.2.1)
  fun_prop

@[simp, grind =]
theorem isolatedZeroCounterexampleMap_zero_snd (lam : ℝ × ℝ) :
    isolatedZeroCounterexampleMap (lam, (0, 0)) = 0 := by simp [isolatedZeroCounterexampleMap]

/-- Closed form of `extendedBifurcationMap` for `isolatedZeroCounterexampleMap`
with $l = \mathrm{id}$. -/
theorem extendedBifurcationMap_isolatedZeroCounterexampleMap (lam u : ℝ × ℝ) :
    extendedBifurcationMap isolatedZeroCounterexampleMap
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (lam, u) =
      ((u.1 - 1, u.2), (lam.1 ^ 2 * u.1, lam.2 * u.1)) := by
  rw [extendedBifurcationMap_def]
  have hfun : (fun v : ℝ × ℝ ↦ isolatedZeroCounterexampleMap (lam, v)) =
      fun v : ℝ × ℝ ↦ (lam.1 ^ 2 * v.1 + v.1 ^ 3, lam.2 * v.1) := rfl
  change (u - (1, 0), fderiv ℝ (fun v ↦ isolatedZeroCounterexampleMap (lam, v)) (0, 0) u) = _
  rw [hfun, fderiv_cubic_pair_zero]; ext <;> simp

/-- $((0, 0), (1, 0))$ is the **unique global zero** (hence isolated) of the extended system for
`isolatedZeroCounterexampleMap`. -/
theorem isIsolatedExtendedZero_isolatedZeroCounterexampleMap :
    IsIsolatedExtendedZero
      (extendedBifurcationMap isolatedZeroCounterexampleMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)))
      ((0, 0), (1, 0)) := by
  refine IsIsolatedExtendedZero.of_unique ?_ ?_
  · rw [extendedBifurcationMap_isolatedZeroCounterexampleMap]; simp
  · rintro ⟨⟨lam₁, lam₂⟩, ⟨u₁, u₂⟩⟩ hp
    rw [extendedBifurcationMap_isolatedZeroCounterexampleMap] at hp
    have h1 : u₁ - 1 = 0 := congrArg (fun q ↦ q.1.1) hp
    have hu₁ : u₁ = 1 := by linarith
    have hu₂ : u₂ = 0 := congrArg (fun q ↦ q.1.2) hp
    subst hu₁
    have hlam₁ : lam₁ = 0 := sq_eq_zero_iff.mp (by simpa using congrArg (fun q ↦ q.2.1) hp)
    have hlam₂ : lam₂ = 0 := by simpa using congrArg (fun q ↦ q.2.2) hp
    simp [hu₂, hlam₁, hlam₂]

/-- The extended Fréchet derivative of `isolatedZeroCounterexampleMap` at $((0, 0), (1, 0))$ is
not bijective (its kernel contains $((1, 0), (0, 0))$). -/
theorem not_bijective_fderiv_isolatedZeroCounterexampleMap :
    ¬ Function.Bijective
      (fderiv ℝ
        (extendedBifurcationMap isolatedZeroCounterexampleMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)))
        ((0, 0), (1, 0))) := by
  set H := extendedBifurcationMap isolatedZeroCounterexampleMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))
  have hH_eq : H = fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ((p.2.1 - 1, p.2.2), (p.1.1 ^ 2 * p.2.1, p.1.2 * p.2.1)) :=
    funext fun ⟨lam, u⟩ ↦ extendedBifurcationMap_isolatedZeroCounterexampleMap lam u
  have hcurve : HasDerivAt (fun t : ℝ ↦ H ((t, 0), (1, 0))) 0 0 := by
    rw [hH_eq]
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
      have : (fun t : ℝ ↦ t ^ 2) = fun t ↦ t * t := funext fun t ↦ sq t
      rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id 0)
    have hprod : HasDerivAt (fun t : ℝ ↦ (((0 : ℝ), (0 : ℝ)), (t ^ 2, (0 : ℝ))))
        (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) 0 :=
      (hasDerivAt_const (0 : ℝ) ((0 : ℝ), (0 : ℝ))).prodMk
        (hsq.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have hzero_eq : (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) = 0 := rfl
    rw [hzero_eq] at hprod
    simpa [mul_one, zero_mul] using hprod
  have hH_diff : DifferentiableAt ℝ H ((0, 0), (1, 0)) := by rw [hH_eq]; fun_prop
  have hg : HasDerivAt (fun t : ℝ ↦ (((t : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))))
      (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) 0 :=
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)).prodMk (hasDerivAt_const 0 (1, 0))
  have hchain : HasDerivAt (fun t : ℝ ↦ H ((t, 0), (1, 0)))
      (fderiv ℝ H ((0, 0), (1, 0)) ((1, 0), (0, 0))) 0 := by
    simpa [Function.comp_def] using hH_diff.hasFDerivAt.comp_hasDerivAt 0 hg
  intro hbij
  have hzero : (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) = 0 :=
    hbij.1 (by rw [hchain.unique hcurve, map_zero])
  have : (1 : ℝ) = 0 := congrArg (fun q ↦ q.1.1) hzero
  norm_num at this

/-- Every zero of the target map for `isolatedZeroCounterexampleMap` lies on $u = 0$. -/
theorem eq_zero_of_bifurcationTargetMap_isolatedZeroCounterexampleMap
    {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : bifurcationTargetMap isolatedZeroCounterexampleMap
      (ContinuousLinearMap.snd ℝ ℝ ℝ) p = 0) : p.2 = 0 := by
  rcases p with ⟨⟨lam₁, lam₂⟩, ⟨u₁, u₂⟩⟩
  obtain ⟨hu₂, hg0⟩ := (bifurcationTargetMap_eq_zero_iff _ _ _).mp hp
  have hu₁ : u₁ = 0 := by
    by_contra hne
    have h1 : lam₁ ^ 2 * u₁ + u₁ ^ 3 = 0 := congrArg Prod.fst hg0
    have hfac : u₁ * (lam₁ ^ 2 + u₁ ^ 2) = 0 := by linarith
    exact (mul_ne_zero hne (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero hne)).ne') hfac
  exact Prod.ext hu₁ hu₂

/-- **Refutation of bare isolatedness**: no local zero-set representation with `a > 0` and `η`
continuous at `0` with `η 0 = 0` exists for `isolatedZeroCounterexampleMap`, even though
`((0, 0), (1, 0))` is a global isolated zero of its extended system. -/
theorem not_exists_codimTwo_bifurcation_isolatedZeroCounterexampleMap :
    ¬ ∃ (W : Set ((ℝ × ℝ) × (ℝ × ℝ))) (a : ℝ) (ζ : ℝ → ℝ × ℝ) (η : ℝ → ℝ × ℝ),
      0 < a ∧ ContinuousAt η 0 ∧ η 0 = 0 ∧
      {p ∈ W | bifurcationTargetMap isolatedZeroCounterexampleMap
          (ContinuousLinearMap.snd ℝ ℝ ℝ) p = 0} =
        {p ∈ W | p.2 = 0} ∪
          (fun α ↦ (ζ α, α • ((1 : ℝ), (0 : ℝ)) + α • η α)) '' Ioo (-a) a := by
  rintro ⟨W, a, ζ, η, ha, hη_cont, hη0, hset⟩
  obtain ⟨δ, hδ, hη_ball⟩ := Metric.continuousAt_iff.mp hη_cont 1 one_pos
  set α : ℝ := min a δ / 2
  have hα_pos : 0 < α := half_pos (lt_min ha hδ)
  have hα_Ioo : α ∈ Ioo (-a) a :=
    ⟨by linarith, lt_of_lt_of_le (half_lt_self (lt_min ha hδ)) (min_le_left _ _)⟩
  have hmem : (ζ α, α • ((1 : ℝ), (0 : ℝ)) + α • η α) ∈
      {p ∈ W | bifurcationTargetMap isolatedZeroCounterexampleMap
        (ContinuousLinearMap.snd ℝ ℝ ℝ) p = 0} := by
    rw [hset]; exact Or.inr ⟨α, hα_Ioo, rfl⟩
  have hu0 := eq_zero_of_bifurcationTargetMap_isolatedZeroCounterexampleMap hmem.2
  rw [← smul_add] at hu0
  have hηα : η α = (-1, 0) := by
    simpa using eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp hu0).resolve_left hα_pos.ne')
  have hdist : dist α 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min ha hδ)) (min_le_right _ _)
  have hlt : ‖η α‖ < 1 := by simpa [hη0, dist_zero_right] using hη_ball hdist
  have heq : ‖η α‖ = 1 := by rw [hηα, Prod.norm_def]; simp
  linarith

/-- Positive witness for `exists_codimTwo_bifurcation_of_bijective`:
$g((\lambda_1, \lambda_2), (u_1, u_2)) = (\lambda_1 u_1 + u_1^3, \lambda_2 u_1)$. -/
def witnessCodimTwoMap (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  (p.1.1 * p.2.1 + p.2.1 ^ 3, p.1.2 * p.2.1)

/-- Definitional unfolding of `Bifurcation.witnessCodimTwoMap`. -/
theorem witnessCodimTwoMap_def (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    witnessCodimTwoMap p = (p.1.1 * p.2.1 + p.2.1 ^ 3, p.1.2 * p.2.1) := by rfl

@[simp, grind =]
theorem witnessCodimTwoMap_apply (lam₁ lam₂ u₁ u₂ : ℝ) :
    witnessCodimTwoMap ((lam₁, lam₂), (u₁, u₂)) = (lam₁ * u₁ + u₁ ^ 3, lam₂ * u₁) := by rfl

/-- Active positive witness certifying that all hypotheses of
`exists_codimTwo_bifurcation_of_bijective` are simultaneously satisfied on `ℝ × ℝ`. -/
theorem exists_codimTwo_bifurcation_witnessCodimTwoMap :
    ∃ (W : Set ((ℝ × ℝ) × (ℝ × ℝ))) (a : ℝ) (ζ : ℝ → ℝ × ℝ) (η : ℝ → ℝ × ℝ),
      IsOpen W ∧ (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) ∈ W ∧ 0 < a ∧
      ContDiffOn ℝ 1 ζ (Ioo (-a) a) ∧ ContDiffOn ℝ 1 η (Ioo (-a) a) ∧
      ζ 0 = (0, 0) ∧ η 0 = 0 ∧ (∀ α ∈ Ioo (-a) a, η α = 0) ∧
      (∀ α ∈ Ioo (-a) a, (ζ α, α • ((1 : ℝ), (0 : ℝ)) + α • η α) ∈ W) ∧
      {p ∈ W | bifurcationTargetMap witnessCodimTwoMap
          (ContinuousLinearMap.snd ℝ ℝ ℝ) p = 0} =
        {p ∈ W | p.2 = 0} ∪
          (fun α ↦ (ζ α, α • ((1 : ℝ), (0 : ℝ)) + α • η α)) '' Ioo (-a) a := by
  have hg_cd : ContDiff ℝ 2 witnessCodimTwoMap := by
    change ContDiff ℝ 2 fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.1 * p.2.1 + p.2.1 ^ 3, p.1.2 * p.2.1)
    fun_prop
  have hH_eq : extendedBifurcationMap witnessCodimTwoMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)) =
      fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((p.2.1 - 1, p.2.2), (p.1.1 * p.2.1, p.1.2 * p.2.1)) := by
    funext ⟨lam, u⟩
    rw [extendedBifurcationMap_def]
    change (u - (1, 0), fderiv ℝ (fun v ↦ witnessCodimTwoMap (lam, v)) (0, 0) u) = _
    have hfun : (fun v : ℝ × ℝ ↦ witnessCodimTwoMap (lam, v)) =
        fun v : ℝ × ℝ ↦ (lam.1 * v.1 + v.1 ^ 3, lam.2 * v.1) := rfl
    rw [hfun, fderiv_cubic_pair_zero]; ext <;> simp
  set swapL : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).prod (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  have hH_deriv : HasFDerivAt
      (extendedBifurcationMap witnessCodimTwoMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)))
      swapL ((0, 0), (1, 0)) := by
    rw [hH_eq]
    set p₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (1, 0))
    let f11 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
    let f12 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
    let f21 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
    let f22 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
    have h11 : HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1) f11 p₀ := f11.hasFDerivAt
    have h12 : HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2) f12 p₀ := f12.hasFDerivAt
    have h21 : HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.1) f21 p₀ := f21.hasFDerivAt
    have h22 : HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.2) f22 p₀ := f22.hasFDerivAt
    have hf1 := (h21.sub_const 1).prodMk h22
    have hm1 : HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1 * p.2.1) f11 p₀ := by
      simpa [p₀, f11] using h11.fun_mul h21
    have hm2 : HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2 * p.2.1) f12 p₀ := by
      simpa [p₀, f12] using h12.fun_mul h21
    refine (hf1.prodMk (hm1.prodMk hm2)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ by
      simp [swapL, f11, f12, f21, f22]
  have hbij : Function.Bijective
      (fderiv ℝ (extendedBifurcationMap witnessCodimTwoMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)))
        ((0, 0), (1, 0))) := by
    rw [hH_deriv.fderiv]
    exact ⟨fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
        simp only [swapL, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.coe_fst', Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1,
      fun ⟨a, b⟩ ↦ ⟨⟨b, a⟩, by simp [swapL]⟩⟩
  obtain ⟨W, a, ζ, η, hW, hW0, -, ha, hζ, hη, hζ0, hη0, hlη, hmemW, hset⟩ :=
    exists_codimTwo_bifurcation_of_bijective (J := Set.univ) isOpen_univ (mem_univ _)
      (O := Set.univ) isOpen_univ (mem_univ _) hg_cd.contDiffOn
      (fun lam _ ↦ by simp [witnessCodimTwoMap]) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      ((1 : ℝ), (0 : ℝ)) (by rw [hH_eq]; simp) hbij
  exact ⟨W, a, ζ, η, hW, hW0, ha, hζ, hη, hζ0, hη0, fun α hα ↦ hlη α hα, hmemW, hset⟩

end CounterexampleAndWitness

/-! ### 4. Crandall–Rabinowitz Perturbed Simple Relative Eigenpair Curves -/

section RelativeEigenpair
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A pair $(\mu_0, \psi_0) \in \mathbb{C} \times U$ is a **simple relative eigenpair** of
$T_0 : U \to V$ with respect to $\iota : U \to V$ if $\psi_0 \neq 0$, $\iota \psi_0 \neq 0$,
$T_0 \psi_0 = \mu_0 \iota \psi_0$, $\ker(\mu_0 \iota - T_0) = \mathbb{C} \psi_0$, and
$V = \mathrm{ran}(\mu_0 \iota - T_0) \oplus \mathbb{C}(\iota \psi_0)$.

Note that $\iota \psi_0 \neq 0$ is sharp: without it, a surjective operator with 1-dimensional
kernel (such as $U = \mathbb{C}^2, V = \mathbb{C}, \iota = 0, T_0(z_1, z_2) = z_2$) satisfies
`IsCompl range (span {0})`, yet $\mu'(0)$ is not uniquely determined. -/
def IsSimpleRelativeEigenpair (ι T₀ : U →L[ℂ] V) (μ₀ : ℂ) (ψ₀ : U) : Prop :=
  ψ₀ ≠ 0 ∧ ι ψ₀ ≠ 0 ∧ T₀ ψ₀ = μ₀ • ι ψ₀ ∧
    LinearMap.ker (μ₀ • ι - T₀).toLinearMap = Submodule.span ℂ {ψ₀} ∧
    IsCompl (LinearMap.range (μ₀ • ι - T₀).toLinearMap) (Submodule.span ℂ {ι ψ₀})

/-- Definitional unfolding of `Bifurcation.IsSimpleRelativeEigenpair`. -/
theorem isSimpleRelativeEigenpair_def (ι T₀ : U →L[ℂ] V) (μ₀ : ℂ) (ψ₀ : U) :
    IsSimpleRelativeEigenpair ι T₀ μ₀ ψ₀ =
      (ψ₀ ≠ 0 ∧ ι ψ₀ ≠ 0 ∧ T₀ ψ₀ = μ₀ • ι ψ₀ ∧
        LinearMap.ker (μ₀ • ι - T₀).toLinearMap = Submodule.span ℂ {ψ₀} ∧
        IsCompl (LinearMap.range (μ₀ • ι - T₀).toLinearMap) (Submodule.span ℂ {ι ψ₀})) := by rfl

@[simp, grind =]
theorem isSimpleRelativeEigenpair_iff (ι T₀ : U →L[ℂ] V) (μ₀ : ℂ) (ψ₀ : U) :
    IsSimpleRelativeEigenpair ι T₀ μ₀ ψ₀ ↔
      ψ₀ ≠ 0 ∧ ι ψ₀ ≠ 0 ∧ T₀ ψ₀ = μ₀ • ι ψ₀ ∧
        LinearMap.ker (μ₀ • ι - T₀).toLinearMap = Submodule.span ℂ {ψ₀} ∧
        IsCompl (LinearMap.range (μ₀ • ι - T₀).toLinearMap) (Submodule.span ℂ {ι ψ₀}) := by rfl

/-- Constructor for `IsSimpleRelativeEigenpair` when $\iota$ is injective. -/
theorem IsSimpleRelativeEigenpair.of_injective {ι T₀ : U →L[ℂ] V} {μ₀ : ℂ} {ψ₀ : U}
    (hι : Function.Injective ι) (hψ₀ : ψ₀ ≠ 0) (heig : T₀ ψ₀ = μ₀ • ι ψ₀)
    (hker : LinearMap.ker (μ₀ • ι - T₀).toLinearMap = Submodule.span ℂ {ψ₀})
    (hcompl : IsCompl (LinearMap.range (μ₀ • ι - T₀).toLinearMap) (Submodule.span ℂ {ι ψ₀})) :
    IsSimpleRelativeEigenpair ι T₀ μ₀ ψ₀ :=
  ⟨hψ₀, fun h ↦ hψ₀ (hι (by simpa using h)), heig, hker, hcompl⟩

/-- Equivalent characterization using $\iota \psi_0 \notin \mathrm{ran}(\mu_0 \iota - T_0)$ and
$\mathrm{ran}(\mu_0 \iota - T_0) \sqcup \mathbb{C} (\iota \psi_0) = \top$. -/
theorem isSimpleRelativeEigenpair_iff_not_mem_range (ι T₀ : U →L[ℂ] V) (μ₀ : ℂ) (ψ₀ : U) :
    IsSimpleRelativeEigenpair ι T₀ μ₀ ψ₀ ↔
      ψ₀ ≠ 0 ∧ T₀ ψ₀ = μ₀ • ι ψ₀ ∧
        LinearMap.ker (μ₀ • ι - T₀).toLinearMap = Submodule.span ℂ {ψ₀} ∧
        ι ψ₀ ∉ LinearMap.range (μ₀ • ι - T₀).toLinearMap ∧
        LinearMap.range (μ₀ • ι - T₀).toLinearMap ⊔ Submodule.span ℂ {ι ψ₀} = ⊤ := by
  constructor
  · rintro ⟨hψ, hιψ, heig, hker, hcompl⟩
    refine ⟨hψ, heig, hker, fun hmem ↦ hιψ ?_, hcompl.codisjoint.eq_top⟩
    exact (Submodule.mem_bot ℂ).mp
      (hcompl.disjoint.le_bot ⟨hmem, Submodule.subset_span (mem_singleton _)⟩)
  · rintro ⟨hψ, heig, hker, hnot, htop⟩
    refine ⟨hψ, fun h ↦ hnot (by rw [h]; exact Submodule.zero_mem _), heig, hker,
      ⟨?_, codisjoint_iff.mpr htop⟩⟩
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro v ⟨hv_ran, hv_span⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      exact hnot (by simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ c⁻¹ hv_ran)

/-- Hahn–Banach existence of a continuous $\mathbb{C}$-linear functional $l \in U^*$ with
$l(\psi_0) = 1$ for any nonzero $\psi_0 \neq 0$. -/
theorem exists_complexDual_apply_eq_one {ψ₀ : U} (hψ₀ : ψ₀ ≠ 0) :
    ∃ l : U →L[ℂ] ℂ, l ψ₀ = 1 := by
  have hnorm : ‖ψ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hψ₀
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℂ ψ₀ hnorm
  refine ⟨((‖ψ₀‖ : ℂ)⁻¹) • g, ?_⟩
  simp only [smul_apply, hg, smul_eq_mul]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm)

private lemma isBoundedBilinearMap_eval :
    IsBoundedBilinearMap ℝ (fun p : (U →L[ℂ] V) × U ↦ p.1 p.2) where
  add_left A B u := by simp
  smul_left r A u := by simp
  add_right A u v := map_add A u v
  smul_right r A u := A.toLinearMap.map_smul_of_tower r u
  bound := ⟨1, one_pos, fun A u ↦ by simpa using A.le_opNorm u⟩

private lemma isBoundedBilinearMap_complexSmul :
    IsBoundedBilinearMap ℝ (fun p : ℂ × V ↦ p.1 • p.2) where
  add_left c d v := add_smul c d v
  smul_left r c v := by rw [smul_assoc]
  add_right c v w := smul_add c v w
  smul_right r c v := (smul_comm r c v).symm
  bound := ⟨1, one_pos, fun c v ↦ by rw [one_mul, norm_smul]⟩

private lemma bijective_eigenpair_linearization {ι T₀ : U →L[ℂ] V} {μ₀ : ℂ} {ψ₀ : U}
    (hsimp : IsSimpleRelativeEigenpair ι T₀ μ₀ ψ₀) {l : U →L[ℂ] ℂ} (hl : l ψ₀ = 1) :
    Function.Bijective (fun p : ℂ × U ↦ (l p.2, p.1 • ι ψ₀ + (μ₀ • ι - T₀) p.2)) := by
  obtain ⟨-, hιψ₀, heig, hker, hcompl⟩ := hsimp
  constructor
  · rintro ⟨dμ₁, dψ₁⟩ ⟨dμ₂, dψ₂⟩ heq
    have h1 : l dψ₁ = l dψ₂ := congrArg Prod.fst heq
    have hl_eq : l (dψ₁ - dψ₂) = 0 := by rw [map_sub, h1, sub_self]
    have h2 : dμ₁ • ι ψ₀ + (μ₀ • ι - T₀) dψ₁ = dμ₂ • ι ψ₀ + (μ₀ • ι - T₀) dψ₂ :=
      congrArg Prod.snd heq
    have hv_eq : (dμ₁ - dμ₂) • ι ψ₀ + (μ₀ • ι - T₀) (dψ₁ - dψ₂) = 0 := calc
      (dμ₁ - dμ₂) • ι ψ₀ + (μ₀ • ι - T₀) (dψ₁ - dψ₂)
          = (dμ₁ • ι ψ₀ + (μ₀ • ι - T₀) dψ₁) - (dμ₂ • ι ψ₀ + (μ₀ • ι - T₀) dψ₂) := by
            rw [sub_smul, map_sub]; abel
      _ = 0 := sub_eq_zero.mpr h2
    have hmem_ran : (dμ₁ - dμ₂) • ι ψ₀ ∈ LinearMap.range (μ₀ • ι - T₀).toLinearMap :=
      ⟨-(dψ₁ - dψ₂), by
        change (μ₀ • ι - T₀) (-(dψ₁ - dψ₂)) = (dμ₁ - dμ₂) • ι ψ₀
        rw [map_neg]
        exact (eq_neg_of_add_eq_zero_right hv_eq).symm |> fun h ↦ by rw [← h, neg_neg]⟩
    have hμ_zero : (dμ₁ - dμ₂) • ι ψ₀ = 0 := (Submodule.mem_bot ℂ).mp
      (hcompl.disjoint.le_bot
        ⟨hmem_ran, Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))⟩)
    have hdμ : dμ₁ = dμ₂ := sub_eq_zero.mp ((smul_eq_zero.mp hμ_zero).resolve_right hιψ₀)
    have hdψ_ker : dψ₁ - dψ₂ ∈ LinearMap.ker (μ₀ • ι - T₀).toLinearMap := by
      rw [LinearMap.mem_ker]; change (μ₀ • ι - T₀) (dψ₁ - dψ₂) = 0; simpa [hdμ] using hv_eq
    rw [hker] at hdψ_ker
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdψ_ker
    have hc0 : c = 0 := by
      have := congrArg l hc; simpa [map_smul, hl, hl_eq] using this
    exact Prod.ext hdμ (sub_eq_zero.mp (by rw [← hc, hc0, zero_smul]))
  · rintro ⟨a, v⟩
    have hv_top : v ∈ LinearMap.range (μ₀ • ι - T₀).toLinearMap ⊔ Submodule.span ℂ {ι ψ₀} := by
      rw [hcompl.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨v₁, ⟨u₁, rfl⟩, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv_top
    obtain ⟨dμ, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    refine ⟨(dμ, u₁ + (a - l u₁) • ψ₀), Prod.ext (by simp [map_add, map_smul, hl]) ?_⟩
    have hAψ : (μ₀ • ι - T₀) ψ₀ = 0 := by simp [heig]
    change dμ • ι ψ₀ + (μ₀ • ι - T₀) (u₁ + (a - l u₁) • ψ₀) = (μ₀ • ι - T₀) u₁ + dμ • ι ψ₀
    rw [map_add, map_smul, hAψ, smul_zero, add_zero, add_comm]

/-- **Perturbed simple relative eigenpair curves.**
Let $U, V$ be complex Banach spaces, $\iota : U \to V$ bounded $\mathbb{C}$-linear, and
$T : \mathbb{R} \to \mathcal{L}_{\mathbb{C}}(U, V)$ be $C^n$ ($1 \le n$) on an open neighborhood
$K \subseteq \mathbb{R}$ of $0$. Given a simple relative eigenpair $(\mu_0, \psi_0)$ of $T(0)$
with respect to $\iota$ and $l \in U^*$ with $l(\psi_0) = 1$, there exist $r > 0$ with
$(-r, r) \subseteq K$ and $C^n$ curves $\mu : \mathbb{R} \to \mathbb{C}$, $\psi : \mathbb{R} \to U$
through $(\mu_0, \psi_0)$ at $0$ satisfying $l(\psi(\lambda)) = 1$ and
$T(\lambda)\psi(\lambda) = \mu(\lambda)\,\iota(\psi(\lambda))$ on $(-r, r)$. -/
theorem exists_contDiffOn_simple_relative_eigenpair_curve
    [CompleteSpace U] [CompleteSpace V]
    {ι : U →L[ℂ] V} {T : ℝ → (U →L[ℂ] V)} {K : Set ℝ} {n : ℕ∞}
    (hK : IsOpen K) (h0K : (0 : ℝ) ∈ K) (hn : 1 ≤ n) (hT : ContDiffOn ℝ n T K)
    {μ₀ : ℂ} {ψ₀ : U} (hsimp : IsSimpleRelativeEigenpair ι (T 0) μ₀ ψ₀)
    {l : U →L[ℂ] ℂ} (hl : l ψ₀ = 1) :
    ∃ (r : ℝ) (μ : ℝ → ℂ) (ψ : ℝ → U),
      0 < r ∧ Ioo (-r) r ⊆ K ∧
      ContDiffOn ℝ n μ (Ioo (-r) r) ∧ ContDiffOn ℝ n ψ (Ioo (-r) r) ∧
      μ 0 = μ₀ ∧ ψ 0 = ψ₀ ∧
      (∀ lam ∈ Ioo (-r) r, l (ψ lam) = 1) ∧
      (∀ lam ∈ Ioo (-r) r, T lam (ψ lam) = μ lam • ι (ψ lam)) := by
  set F : ℝ × (ℂ × U) → ℂ × V := fun q ↦ (l q.2.2 - 1, q.2.1 • ι q.2.2 - T q.1 q.2.2)
  set Ω : Set (ℝ × (ℂ × U)) := K ×ˢ Set.univ
  have hΩ_open : IsOpen Ω := hK.prod isOpen_univ
  have h0Ω : ((0 : ℝ), (μ₀, ψ₀)) ∈ Ω := ⟨h0K, mem_univ _⟩
  have hF0 : F (0, (μ₀, ψ₀)) = 0 :=
    Prod.ext (by change l ψ₀ - 1 = 0; rw [hl, sub_self])
      (by change μ₀ • ι ψ₀ - T 0 ψ₀ = 0; rw [hsimp.2.2.1, sub_self])
  have hF_cd : ContDiffOn ℝ (n : ℕ∞ω) F Ω := by
    have h1 : ContDiffOn ℝ (n : ℕ∞ω) (fun q : ℝ × (ℂ × U) ↦ l q.2.2 - 1) Ω :=
      (((l.restrictScalars ℝ).contDiff.comp (contDiff_snd.comp contDiff_snd)).sub
        contDiff_const).contDiffOn
    have h2 : ContDiffOn ℝ (n : ℕ∞ω) (fun q : ℝ × (ℂ × U) ↦ q.2.1 • ι q.2.2) Ω :=
      ((isBoundedBilinearMap_complexSmul.contDiff.of_le le_top).comp
        ((contDiff_fst.comp contDiff_snd).prodMk
          ((ι.restrictScalars ℝ).contDiff.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn
    have h3 : ContDiffOn ℝ (n : ℕ∞ω) (fun q : ℝ × (ℂ × U) ↦ T q.1 q.2.2) Ω :=
      ((isBoundedBilinearMap_eval (U := U) (V := V)).contDiff.of_le le_top).comp_contDiffOn
        (((by exact_mod_cast hT : ContDiffOn ℝ (n : ℕ∞ω) T K).comp contDiff_fst.contDiffOn
          fun q (hq : q ∈ Ω) ↦ hq.1).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)
    exact h1.prodMk (h2.sub h3)
  have hn_ne : (n : ℕ∞ω) ≠ 0 := by
    intro h; have hn0 : n = 0 := by exact_mod_cast h
    rw [hn0] at hn; exact absurd hn (by decide)
  set L₁ : (ℂ × U) →L[ℝ] V :=
    (((ContinuousLinearMap.lsmul ℂ ℂ).flip (ι ψ₀)).restrictScalars ℝ).comp (.fst ℝ ℂ U)
  set L : (ℂ × U) →L[ℝ] ℂ × V :=
    ((l.restrictScalars ℝ).comp (.snd ℝ ℂ U)).prod
      (L₁ + ((μ₀ • ι - T 0).restrictScalars ℝ).comp (.snd ℝ ℂ U))
  have hL_apply : ∀ p : ℂ × U, L p = (l p.2, p.1 • ι ψ₀ + (μ₀ • ι - T 0) p.2) := fun ⟨_, _⟩ ↦
    Prod.ext rfl (by simp [L, L₁])
  have hslice_deriv : HasFDerivAt (fun p : ℂ × U ↦ F (0, p)) L (μ₀, ψ₀) := by
    have h1 : HasFDerivAt (fun p : ℂ × U ↦ l p.2 - 1)
        ((l.restrictScalars ℝ).comp (.snd ℝ ℂ U)) (μ₀, ψ₀) :=
      ((l.restrictScalars ℝ).comp (.snd ℝ ℂ U)).hasFDerivAt.sub_const 1
    have h2 : HasFDerivAt (fun p : ℂ × U ↦ p.1 • ι p.2)
        (L₁ + ((μ₀ • ι).restrictScalars ℝ).comp (.snd ℝ ℂ U)) (μ₀, ψ₀) := by
      have hsmul := (isBoundedBilinearMap_complexSmul (V := V)).hasFDerivAt (μ₀, ι ψ₀)
      have hpair : HasFDerivAt (fun p : ℂ × U ↦ (p.1, ι p.2))
          ((ContinuousLinearMap.fst ℝ ℂ U).prod
            ((ι.restrictScalars ℝ).comp (.snd ℝ ℂ U))) (μ₀, ψ₀) :=
        (ContinuousLinearMap.fst ℝ ℂ U).hasFDerivAt.prodMk
          ((ι.restrictScalars ℝ).comp (.snd ℝ ℂ U)).hasFDerivAt
      have heq : (isBoundedBilinearMap_complexSmul (V := V)).deriv (μ₀, ι ψ₀) ∘L
          (ContinuousLinearMap.fst ℝ ℂ U).prod
            ((ι.restrictScalars ℝ).comp (.snd ℝ ℂ U)) =
          L₁ + ((μ₀ • ι).restrictScalars ℝ).comp (.snd ℝ ℂ U) :=
        ContinuousLinearMap.ext fun ⟨dμ, dψ⟩ ↦ by simp [L₁, add_comm]
      exact (hsmul.comp (μ₀, ψ₀) hpair).congr_fderiv heq
    have h3 : HasFDerivAt (fun p : ℂ × U ↦ T 0 p.2)
        (((T 0).restrictScalars ℝ).comp (.snd ℝ ℂ U)) (μ₀, ψ₀) :=
      ((T 0).restrictScalars ℝ |>.comp (.snd ℝ ℂ U)).hasFDerivAt
    have heqL : ((l.restrictScalars ℝ).comp (.snd ℝ ℂ U)).prod
        (L₁ + ((μ₀ • ι).restrictScalars ℝ).comp (.snd ℝ ℂ U) -
          ((T 0).restrictScalars ℝ).comp (.snd ℝ ℂ U)) = L :=
      ContinuousLinearMap.ext fun ⟨dμ, dψ⟩ ↦ Prod.ext (by simp [L]) (by
        simp [L, L₁, sub_eq_add_neg, add_assoc])
    exact (h1.prodMk (h2.fun_sub h3)).congr_fderiv heqL
  have hD₂F_eq : (fderiv ℝ F (0, (μ₀, ψ₀))).comp (.inr ℝ ℝ (ℂ × U)) = L :=
    (((hF_cd.contDiffAt (hΩ_open.mem_nhds h0Ω)).differentiableAt hn_ne).hasFDerivAt.comp
      (μ₀, ψ₀) (hasFDerivAt_prodMk_right (0 : ℝ) (μ₀, ψ₀))).unique hslice_deriv
  have hL_bij : Function.Bijective L := by
    rw [show ⇑L = fun p : ℂ × U ↦ (l p.2, p.1 • ι ψ₀ + (μ₀ • ι - T 0) p.2) from funext hL_apply]
    exact bijective_eigenpair_linearization hsimp hl
  let eL : (ℂ × U) ≃L[ℝ] ℂ × V := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hL_bij.1) (LinearMap.range_eq_top.mpr hL_bij.2)
  have hi : (fderiv ℝ F (0, (μ₀, ψ₀)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℂ × U)).IsInvertible :=
    ⟨eL, (ContinuousLinearEquiv.coe_ofBijective L _ _).trans hD₂F_eq.symm⟩
  obtain ⟨U₁, hU₁_open, h0U₁, hφ_cd⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hF_cd hΩ_open h0Ω hn_ne hi
  set φ : ℝ → ℂ × U := (hF_cd.contDiffAt (hΩ_open.mem_nhds h0Ω)).implicitFunction hn_ne hi
  have hφ0 : φ 0 = (μ₀, ψ₀) := ContDiffAt.implicitFunction_apply_self _ hn_ne hi
  have hφ_sol : ∀ᶠ lam in 𝓝 (0 : ℝ), F (lam, φ lam) = 0 := by
    simpa [hF0] using ContDiffAt.eventually_apply_implicitFunction _ hn_ne hi
  have h0U₁' : (0 : ℝ) ∈ U₁ := h0U₁
  have hnhds : ∀ᶠ lam in 𝓝 (0 : ℝ), lam ∈ K ∧ lam ∈ U₁ ∧ F (lam, φ lam) = 0 := by
    filter_upwards [hK.mem_nhds h0K, hU₁_open.mem_nhds h0U₁', hφ_sol] with lam h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hIoo_sub : ∀ lam ∈ Ioo (-r) r, lam ∈ Metric.ball (0 : ℝ) r := fun lam hlam ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hlam
  have hφ_cd_r : ContDiffOn ℝ n φ (Ioo (-r) r) := by
    have h1 : ContDiffOn ℝ (n : ℕ∞ω) φ (Ioo (-r) r) :=
      hφ_cd.mono fun lam hlam ↦ (hr_sub (hIoo_sub lam hlam)).2.1
    exact_mod_cast h1
  refine ⟨r, fun lam ↦ (φ lam).1, fun lam ↦ (φ lam).2, hr_pos,
    fun lam hlam ↦ (hr_sub (hIoo_sub lam hlam)).1, hφ_cd_r.fst, hφ_cd_r.snd,
    congrArg Prod.fst hφ0, congrArg Prod.snd hφ0,
    fun lam hlam ↦ sub_eq_zero.mp (congrArg Prod.fst (hr_sub (hIoo_sub lam hlam)).2.2),
    fun lam hlam ↦ (sub_eq_zero.mp (congrArg Prod.snd (hr_sub (hIoo_sub lam hlam)).2.2)).symm⟩

/-- **First-order transversality identity** for any differentiable relative eigenpair curve
$(\mu(\lambda), \psi(\lambda))$ through $(\mu_0, \psi_0)$ at $\lambda = 0$:
$\mu'(0)\,\iota(\psi_0) + (\mu_0 \iota - T(0))\,\psi'(0) = T'(0)\,\psi_0$. -/
theorem transversality_eq_of_eigenpair_curve
    {ι : U →L[ℂ] V} {T : ℝ → (U →L[ℂ] V)} {μ : ℝ → ℂ} {ψ : ℝ → U} {μ₀ : ℂ} {ψ₀ : U}
    (hT : DifferentiableAt ℝ T 0) (hμ : DifferentiableAt ℝ μ 0) (hψ : DifferentiableAt ℝ ψ 0)
    (hμ0 : μ 0 = μ₀) (hψ0 : ψ 0 = ψ₀)
    (heq : ∀ᶠ lam in 𝓝 (0 : ℝ), T lam (ψ lam) = μ lam • ι (ψ lam)) :
    deriv μ 0 • ι ψ₀ + (μ₀ • ι - T 0) (deriv ψ 0) = (deriv T 0) ψ₀ := by
  have hLHS : HasDerivAt (fun lam : ℝ ↦ T lam (ψ lam)) ((deriv T 0) ψ₀ + T 0 (deriv ψ 0)) 0 := by
    simpa [Function.comp_def, hψ0, add_comm] using
      ((isBoundedBilinearMap_eval (U := U) (V := V)).hasFDerivAt (T 0, ψ 0)).comp_hasDerivAt 0
        (hT.hasDerivAt.prodMk hψ.hasDerivAt)
  have hRHS : HasDerivAt (fun lam : ℝ ↦ μ lam • ι (ψ lam))
      (deriv μ 0 • ι ψ₀ + μ₀ • ι (deriv ψ 0)) 0 := by
    have hιψ : HasDerivAt (fun lam : ℝ ↦ ι (ψ lam)) (ι (deriv ψ 0)) 0 := by
      simpa [Function.comp_def] using
        (ι.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hψ.hasDerivAt
    simpa [Function.comp_def, hμ0, hψ0, add_comm] using
      ((isBoundedBilinearMap_complexSmul (V := V)).hasFDerivAt (μ 0, ι (ψ 0))).comp_hasDerivAt 0
        (hμ.hasDerivAt.prodMk hιψ)
  have hd_eq : (deriv T 0) ψ₀ + T 0 (deriv ψ 0) = deriv μ 0 • ι ψ₀ + μ₀ • ι (deriv ψ 0) :=
    hLHS.unique (hRHS.congr_of_eventuallyEq heq)
  rw [← sub_eq_zero]
  calc deriv μ 0 • ι ψ₀ + (μ₀ • ι - T 0) (deriv ψ 0) - (deriv T 0) ψ₀
      = (deriv μ 0 • ι ψ₀ + μ₀ • ι (deriv ψ 0)) - ((deriv T 0) ψ₀ + T 0 (deriv ψ 0)) := by
        simp; abel
    _ = 0 := sub_eq_zero.mpr hd_eq.symm

/-- **Curve-invariance of $\mu'(0)$**: at a simple relative eigenpair $(\mu_0, \psi_0)$, any two
differentiable eigenpair curves $(\mu_1, \psi_1)$ and $(\mu_2, \psi_2)$ through $(\mu_0, \psi_0)$
at $\lambda = 0$ satisfy $\mu_1'(0) = \mu_2'(0)$. -/
theorem deriv_eigenvalue_eq_of_isSimpleRelativeEigenpair
    {ι : U →L[ℂ] V} {T : ℝ → (U →L[ℂ] V)} {μ₀ : ℂ} {ψ₀ : U}
    (hT : DifferentiableAt ℝ T 0) (hsimp : IsSimpleRelativeEigenpair ι (T 0) μ₀ ψ₀)
    {μ₁ μ₂ : ℝ → ℂ} {ψ₁ ψ₂ : ℝ → U}
    (hμ₁ : DifferentiableAt ℝ μ₁ 0) (hψ₁ : DifferentiableAt ℝ ψ₁ 0)
    (hμ₁0 : μ₁ 0 = μ₀) (hψ₁0 : ψ₁ 0 = ψ₀)
    (heq₁ : ∀ᶠ lam in 𝓝 (0 : ℝ), T lam (ψ₁ lam) = μ₁ lam • ι (ψ₁ lam))
    (hμ₂ : DifferentiableAt ℝ μ₂ 0) (hψ₂ : DifferentiableAt ℝ ψ₂ 0)
    (hμ₂0 : μ₂ 0 = μ₀) (hψ₂0 : ψ₂ 0 = ψ₀)
    (heq₂ : ∀ᶠ lam in 𝓝 (0 : ℝ), T lam (ψ₂ lam) = μ₂ lam • ι (ψ₂ lam)) :
    deriv μ₁ 0 = deriv μ₂ 0 := by
  have ht₁ := transversality_eq_of_eigenpair_curve hT hμ₁ hψ₁ hμ₁0 hψ₁0 heq₁
  have ht₂ := transversality_eq_of_eigenpair_curve hT hμ₂ hψ₂ hμ₂0 hψ₂0 heq₂
  have hdiff : (deriv μ₁ 0 - deriv μ₂ 0) • ι ψ₀ = (μ₀ • ι - T 0) (deriv ψ₂ 0 - deriv ψ₁ 0) := by
    rw [← sub_eq_zero]
    calc (deriv μ₁ 0 - deriv μ₂ 0) • ι ψ₀ - (μ₀ • ι - T 0) (deriv ψ₂ 0 - deriv ψ₁ 0)
        = (deriv μ₁ 0 • ι ψ₀ + (μ₀ • ι - T 0) (deriv ψ₁ 0)) -
            (deriv μ₂ 0 • ι ψ₀ + (μ₀ • ι - T 0) (deriv ψ₂ 0)) := by
          rw [sub_smul, map_sub]; abel
      _ = 0 := sub_eq_zero.mpr (ht₁.trans ht₂.symm)
  have hzero : (deriv μ₁ 0 - deriv μ₂ 0) • ι ψ₀ = 0 := (Submodule.mem_bot ℂ).mp
    (hsimp.2.2.2.2.disjoint.le_bot
      ⟨⟨deriv ψ₂ 0 - deriv ψ₁ 0, hdiff.symm⟩,
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))⟩)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hsimp.2.1)

end RelativeEigenpair

/-! ### 5. Positive and Negative Witnesses for `IsSimpleRelativeEigenpair` -/

section RelativeEigenpairWitnesses

/-- The diagonal operator `(z₁, z₂) ↦ (0, z₂)` on `ℂ × ℂ` (positive witness). -/
noncomputable def projSecondComplex : (ℂ × ℂ) →L[ℂ] ℂ × ℂ :=
  (0 : (ℂ × ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)

/-- Definitional unfolding of `Bifurcation.projSecondComplex`. -/
theorem projSecondComplex_def :
    projSecondComplex = (0 : (ℂ × ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ) := by rfl

@[simp, grind =]
theorem projSecondComplex_apply (z : ℂ × ℂ) : projSecondComplex z = (0, z.2) := by rfl

/-- Positive non-vacuity witness: `(0, (1, 0))` is a simple relative eigenpair of
`projSecondComplex` with respect to `id` on `ℂ × ℂ`. -/
theorem isSimpleRelativeEigenpair_projSecondComplex :
    IsSimpleRelativeEigenpair (ContinuousLinearMap.id ℂ (ℂ × ℂ)) projSecondComplex 0 (1, 0) := by
  refine ⟨by simp, by simp, by simp, ?_, ?_⟩
  · ext ⟨z₁, z₂⟩
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, zero_smul, zero_sub, neg_apply,
      projSecondComplex_apply, Submodule.mem_span_singleton, Prod.mk_eq_zero, neg_eq_zero,
      Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, true_and]
    exact ⟨fun hz₂ ↦ ⟨z₁, Prod.ext rfl hz₂.symm⟩, fun ⟨_, hc⟩ ↦ (congrArg Prod.snd hc).symm⟩
  · refine ⟨?_, codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨z₁, z₂⟩ _ ↦ Submodule.mem_sup.mpr
      ⟨(0, z₂), ⟨(0, -z₂), by simp⟩, (z₁, 0), Submodule.mem_span_singleton.mpr ⟨z₁, by simp⟩,
        by simp⟩)⟩
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro ⟨z₁, z₂⟩ ⟨⟨⟨_, _⟩, hu⟩, hsp⟩
    obtain ⟨_, hc⟩ := Submodule.mem_span_singleton.mp hsp
    exact Prod.ext (by simpa [projSecondComplex] using (congrArg Prod.fst hu).symm)
      (by simpa using (congrArg Prod.snd hc).symm)

/-- The nilpotent Jordan block `(z₁, z₂) ↦ (z₂, 0)` on `ℂ × ℂ` (negative witness). -/
noncomputable def nilpotentJordanComplex : (ℂ × ℂ) →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (0 : (ℂ × ℂ) →L[ℂ] ℂ)

/-- Definitional unfolding of `Bifurcation.nilpotentJordanComplex`. -/
theorem nilpotentJordanComplex_def :
    nilpotentJordanComplex = (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (0 : (ℂ × ℂ) →L[ℂ] ℂ) := by rfl

@[simp, grind =]
theorem nilpotentJordanComplex_apply (z : ℂ × ℂ) : nilpotentJordanComplex z = (z.2, 0) := by rfl

/-- Negative witness (Jordan block): `(0, (1, 0))` fails `IsSimpleRelativeEigenpair` for
`nilpotentJordanComplex` because `(1, 0)` lies in the range of `-nilpotentJordanComplex`. -/
theorem not_isSimpleRelativeEigenpair_nilpotentJordanComplex :
    ¬ IsSimpleRelativeEigenpair (ContinuousLinearMap.id ℂ (ℂ × ℂ))
        nilpotentJordanComplex 0 (1, 0) := fun h ↦
  ((isSimpleRelativeEigenpair_iff_not_mem_range _ _ _ _).mp h).2.2.2.1 ⟨(0, -1), by simp⟩

/-- Negative witness (non-simple kernel): `(0, (1, 0))` fails `IsSimpleRelativeEigenpair` for `0`
on `ℂ × ℂ` because the kernel is 2-dimensional. -/
theorem not_isSimpleRelativeEigenpair_zero :
    ¬ IsSimpleRelativeEigenpair (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 0 (1, 0) := by
  intro h
  have hmem : ((0 : ℂ), (1 : ℂ)) ∈
      LinearMap.ker ((0 : ℂ) • ContinuousLinearMap.id ℂ (ℂ × ℂ) - 0).toLinearMap := by simp
  rw [h.2.2.2.1] at hmem
  obtain ⟨_, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact zero_ne_one (α := ℂ) (by simpa using congrArg Prod.snd hc)

/-- Sharpness witness for `ι ψ₀ ≠ 0`: on `U = ℂ × ℂ`, `V = ℂ` with `ι = 0` and
`T₀ (z₁, z₂) = z₂`, all conditions without `ι ψ₀ ≠ 0` hold at `(0, (1, 0))`, yet
`¬ IsSimpleRelativeEigenpair` and distinct eigenpair curves have different derivatives at `0`. -/
theorem sharpness_zero_iota_counterexample :
    let ι : (ℂ × ℂ) →L[ℂ] ℂ := 0
    let T₀ : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ
    ((1 : ℂ), (0 : ℂ)) ≠ 0 ∧ T₀ (1, 0) = (0 : ℂ) • ι (1, 0) ∧
      LinearMap.ker ((0 : ℂ) • ι - T₀).toLinearMap = Submodule.span ℂ {((1 : ℂ), (0 : ℂ))} ∧
      IsCompl (LinearMap.range ((0 : ℂ) • ι - T₀).toLinearMap) (Submodule.span ℂ {ι (1, 0)}) ∧
      ¬ IsSimpleRelativeEigenpair ι T₀ 0 (1, 0) ∧
      deriv (fun t : ℝ ↦ (t : ℂ)) 0 ≠ deriv (fun _ : ℝ ↦ (0 : ℂ)) 0 := by
  refine ⟨by simp, by simp, ?_, ?_, fun h ↦ h.2.1 (by simp), ?_⟩
  · ext ⟨z₁, z₂⟩
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton,
      Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
    constructor
    · intro h
      have hz₂ : z₂ = 0 := by simpa using h
      exact ⟨z₁, Prod.ext rfl hz₂.symm⟩
    · rintro ⟨c, hc⟩
      have hz₂ : z₂ = 0 := (congrArg Prod.snd hc).symm
      simp [hz₂]
  · have hran : LinearMap.range
        ((0 : ℂ) • (0 : (ℂ × ℂ) →L[ℂ] ℂ) - ContinuousLinearMap.snd ℂ ℂ ℂ).toLinearMap = ⊤ :=
      eq_top_iff.mpr fun z _ ↦ ⟨(0, -z), by simp⟩
    rw [hran, show Submodule.span ℂ {((0 : (ℂ × ℂ) →L[ℂ] ℂ) (1, 0))} = ⊥ by simp]
    exact isCompl_top_bot
  · have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp
    rw [h1.deriv, (hasDerivAt_const 0 (0 : ℂ)).deriv]; exact one_ne_zero

end RelativeEigenpairWitnesses

end Bifurcation
