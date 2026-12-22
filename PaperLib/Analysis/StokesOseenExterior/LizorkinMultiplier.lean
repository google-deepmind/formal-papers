module

public import PaperLib.Analysis.StokesOseenExterior.EuclideanMultiplier
import PaperLib.Analysis.StokesOseenExterior.BoxIntegralRepresentation
import PaperLib.Analysis.StokesOseenExterior.KyedMarcinkiewicz
import PaperLib.Analysis.StokesOseenExterior.RieszSubordination
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lizorkin Anisotropic $(L^q, L^s)$ Fourier Multiplier Theorem on $\mathbb{R}^d$

This module assembles the complete proof under standard Lean axioms of Lizorkin's anisotropic
$(L^q, L^s)$ Fourier
multiplier theorem on $\mathbb{R}^d$ (`TauCeti.PDE.lizorkin_fourier_multiplier_proved`):

1. **Weight rescaling into the $\beta = 0$ Marcinkiewicz class**: given $0 < \beta < 1$ and a
   symbol $m$ satisfying `SatisfiesLizorkinSymbolBound d β B m`, the rescaled symbol
   $\tilde m(\xi) = (\prod_{j=0}^{d-1} |\xi_j|^\beta) m(\xi)$ satisfies the $\beta = 0$
   Marcinkiewicz symbol condition `SatisfiesLizorkinSymbolBound d 0 (2 ^ d * B) m0`, proved via an
   exact forward Leibniz expansion for `multiIndexPartialDerivEuc (indMultiIndex S)`.
2. **Final assembly**: for $q = s$ ($\beta = 0$), `marcinkiewicz_fourier_multiplier_pure` applies
   directly; for $1 < q < s$ with $\beta = 1/q - 1/s \in (0, 1)$, combining the Marcinkiewicz $L^q$
   bound on $T_{\tilde m}$ with pointwise product Riesz domination
   (`enorm_euclideanFourierMultiplierOp_le_prodRieszPot`) and the iterated 1D
   Hardy–Littlewood–Sobolev bound (`exists_eLpNorm_prodRieszPot_le`) yields the bounded
   $(L^q(\mathbb{R}^d), L^s(\mathbb{R}^d))$ Fourier multiplier estimate.

## Main declarations

* `TauCeti.PDE.lizorkin_fourier_multiplier_proved`: complete proof under standard Lean axioms of
  the
  Lizorkin–Marcinkiewicz anisotropic $(L^q, L^s)$ Fourier multiplier theorem on $\mathbb{R}^d$.
-/

public section

noncomputable section

namespace TauCeti.PDE

/-! ### Weight Rescaling from Order $\beta \in (0, 1)$ to Order $0$ -/

section RescaledSymbol

open MeasureTheory
open scoped FourierTransform SchwartzMap

private def lizorkinWeight (d : ℕ) (β : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, |ξ j| ^ β

private def lizorkinRescaledSymbol (d : ℕ) (β : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((lizorkinWeight d β ξ : ℝ) : ℂ) * m ξ

private lemma contDiffAt_abs_rpow {n : ℕ} {β t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ (n : ℕ) (fun s : ℝ ↦ |s| ^ β) t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hcd : ContDiffAt ℝ (n : ℕ) (fun s : ℝ ↦ (-s) ^ β) t :=
      contDiffAt_id.neg.rpow_const_of_ne (neg_ne_zero.2 ht)
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hneg] with s hs
    exact congrArg (· ^ β) (abs_of_neg hs)
  · have hcd : ContDiffAt ℝ (n : ℕ) (fun s : ℝ ↦ s ^ β) t :=
      contDiffAt_id.rpow_const_of_ne ht
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
    exact congrArg (· ^ β) (abs_of_pos hs)

private lemma hasDerivAt_abs_rpow {β t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ β) ((β / t) * |t| ^ β) t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hnt : 0 < -t := neg_pos.2 hneg
    have h1 : HasDerivAt (fun s : ℝ ↦ (-s) ^ β) (β * (-t) ^ (β - 1) * (-1)) t := by
      have hcomp := (Real.hasDerivAt_rpow_const (p := β) (Or.inl hnt.ne')).comp t
        (hasDerivAt_id t).neg
      simpa [Function.comp_def] using hcomp
    have hval : β * (-t) ^ (β - 1) * (-1) = (β / t) * |t| ^ β := by
      rw [abs_of_neg hneg, Real.rpow_sub hnt, Real.rpow_one]
      field_simp [ht]
    rw [hval] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hneg] with s hs
    exact congrArg (· ^ β) (abs_of_neg hs)
  · have h1 : HasDerivAt (fun s : ℝ ↦ s ^ β) (β * t ^ (β - 1)) t := by
      simpa using Real.hasDerivAt_rpow_const (p := β) (Or.inl hpos.ne')
    have hval : β * t ^ (β - 1) = (β / t) * |t| ^ β := by
      rw [abs_of_pos hpos, Real.rpow_sub hpos, Real.rpow_one]
      field_simp [ht]
    rw [hval] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
    exact congrArg (· ^ β) (abs_of_pos hs)

private lemma contDiffOn_lizorkinWeight {d : ℕ} (β : ℝ) :
    ContDiffOn ℝ (d : ℕ) (lizorkinWeight d β) (nonZeroCoordSet d) := by
  intro ξ hξ
  refine (contDiffAt_prod fun j _ ↦ ?_).contDiffWithinAt
  have hproj : ContDiffAt ℝ (d : ℕ) (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) ξ := by
    rw [← EuclideanSpace.coe_proj ℝ (i := j)]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  exact (contDiffAt_abs_rpow (n := d) (β := β) (mem_nonZeroCoordSet.1 hξ j)).comp ξ hproj

private def coeffWeight (d : ℕ) (β : ℝ) (R : Finset (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∏ i ∈ R, (β / y i)) * lizorkinWeight d β y

private lemma differentiableAt_coeffWeight {d : ℕ} (β : ℝ) (R : Finset (Fin d))
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ nonZeroCoordSet d) :
    DifferentiableAt ℝ (coeffWeight d β R) ξ := by
  have hproj : ∀ k : Fin d, DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y k) ξ :=
    fun k ↦ by
      rw [← EuclideanSpace.coe_proj ℝ (i := k)]
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ R, (β / y i)) ξ := by
    have heq : (∏ i ∈ R, fun y : EuclideanSpace ℝ (Fin d) ↦ β / y i) =
        fun y ↦ ∏ i ∈ R, β / y i := by
      ext y; simp
    rw [← heq]
    exact Finset.prod_induction (s := R) (fun i (y : EuclideanSpace ℝ (Fin d)) ↦ β / y i)
      (fun f ↦ DifferentiableAt ℝ f ξ) (fun _ _ ha hb ↦ ha.mul hb) (differentiableAt_const 1)
      fun i _ ↦ by
        simpa only [Function.comp_def, ← div_eq_mul_inv] using
          ((hasDerivAt_inv (mem_nonZeroCoordSet.1 hξ i)).const_mul β).differentiableAt.comp ξ
            (hproj i)
  have h2 : DifferentiableAt ℝ (lizorkinWeight d β) ξ := by
    have heq : (∏ k : Fin d, fun y : EuclideanSpace ℝ (Fin d) ↦ |y k| ^ β) =
        lizorkinWeight d β := by
      ext y; simp [lizorkinWeight]
    rw [← heq]
    exact Finset.prod_induction (s := (Finset.univ : Finset (Fin d)))
      (fun k (y : EuclideanSpace ℝ (Fin d)) ↦ |y k| ^ β)
      (fun f ↦ DifferentiableAt ℝ f ξ) (fun _ _ ha hb ↦ ha.mul hb) (differentiableAt_const 1)
      fun k _ ↦ by
        simpa only [Function.comp_def] using
          (hasDerivAt_abs_rpow (mem_nonZeroCoordSet.1 hξ k)).differentiableAt.comp ξ (hproj k)
  exact h1.mul h2

private lemma partialDerivEuc_coeffWeight {d : ℕ} (β : ℝ) {j : Fin d} {R : Finset (Fin d)}
    (hjR : j ∉ R) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ nonZeroCoordSet d) :
    partialDerivEuc j (coeffWeight d β R) ξ = coeffWeight d β (insert j R) ξ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ξ + t • EuclideanSpace.single j (1 : ℝ)
  have hγ : HasDerivAt γ (EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add
      ξ
  have hγ0 : γ 0 = ξ := by simp [γ]
  have hfd : HasDerivAt (coeffWeight d β R ∘ γ) (partialDerivEuc j (coeffWeight d β R) ξ) 0 := by
    rw [partialDerivEuc_apply]
    have hdiff : HasFDerivAt (coeffWeight d β R) (fderiv ℝ (coeffWeight d β R) ξ) (γ 0) := by
      rw [hγ0]
      exact (differentiableAt_coeffWeight β R hξ).hasFDerivAt
    exact hdiff.comp_hasDerivAt 0 hγ
  let C₀ : ℝ := (∏ i ∈ R, (β / ξ i)) * (∏ k ∈ Finset.univ.erase j, |ξ k| ^ β)
  have hcomp_eq : coeffWeight d β R ∘ γ = fun t : ℝ ↦ C₀ * |ξ j + t| ^ β := by
    ext t
    have hcoord : ∀ k : Fin d, (γ t) k = if k = j then ξ j + t else ξ k := fun k ↦ by
      by_cases hk : k = j
      · subst hk; simp [γ]
      · simp [γ, hk]
    have hprod1 : (∏ i ∈ R, (β / (γ t) i)) = ∏ i ∈ R, (β / ξ i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := fun h ↦ hjR (h ▸ hi)
      simp [hcoord i, hij]
    have hprod2 : lizorkinWeight d β (γ t) =
        |ξ j + t| ^ β * ∏ k ∈ Finset.univ.erase j, |ξ k| ^ β := by
      rw [lizorkinWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      rw [hcoord j]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp [hcoord k, Finset.ne_of_mem_erase hk]
    simp only [Function.comp_apply, coeffWeight, hprod1, hprod2, C₀]
    ring
  have hder : HasDerivAt (fun t : ℝ ↦ C₀ * |ξ j + t| ^ β) (C₀ * ((β / ξ j) * |ξ j| ^ β)) 0 := by
    have hshift : HasDerivAt (fun t : ℝ ↦ ξ j + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (ξ j)
    have hpow : HasDerivAt (fun t : ℝ ↦ |ξ j + t| ^ β) ((β / ξ j) * |ξ j| ^ β) 0 := by
      have h0 : HasDerivAt (fun s : ℝ ↦ |s| ^ β) ((β / ξ j) * |ξ j| ^ β) (ξ j + 0) := by
        simpa only [add_zero] using hasDerivAt_abs_rpow (β := β) (mem_nonZeroCoordSet.1 hξ j)
      simpa [Function.comp_def] using h0.comp (0 : ℝ) hshift
    exact hpow.const_mul C₀
  rw [hcomp_eq] at hfd
  rw [hfd.unique hder]
  rw [coeffWeight, Finset.prod_insert hjR, lizorkinWeight,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ |ξ k| ^ β) (Finset.mem_univ j)]
  dsimp only [C₀]
  ring

private lemma partialDerivEuc_mul_at {d : ℕ} (j : Fin d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f ξ) (hg : DifferentiableAt ℝ g ξ) :
    partialDerivEuc j (fun y ↦ f y * g y) ξ =
      partialDerivEuc j f ξ * g ξ + f ξ * partialDerivEuc j g ξ := by
  simp only [partialDerivEuc_apply, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma partialDerivEuc_sum_at {d : ℕ} {ι : Type*} (s : Finset ι) (j : Fin d)
    {F : ι → EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) ξ) :
    partialDerivEuc j (fun y ↦ ∑ i ∈ s, F i y) ξ = ∑ i ∈ s, partialDerivEuc j (F i) ξ := by
  simp only [partialDerivEuc_apply, fderiv_fun_sum hF, FunLike.coe_sum, Finset.sum_apply]

private lemma multiIndexPartialDerivEuc_lizorkinWeight_mul {d : ℕ} (β : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiffOn ℝ (d : ℕ) φ (nonZeroCoordSet d))
    (S : Finset (Fin d)) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ nonZeroCoordSet d) :
    multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ lizorkinWeight d β y * φ y) ξ =
      ∑ T ∈ S.powerset,
        coeffWeight d β (S \ T) ξ * multiIndexPartialDerivEuc (indMultiIndex T) φ ξ := by
  induction hcard : S.card generalizing S ξ with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.1 hcard
    subst hS
    simp [indMultiIndex_empty, coeffWeight]
  | succ m ih =>
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    let j : Fin d := S.max' hne
    let S' : Finset (Fin d) := S.erase j
    have hjS : j ∈ S := Finset.max'_mem S hne
    have hjS' : j ∉ S' := Finset.notMem_erase j S
    have hSj : ∀ i ∈ S', i < j := fun i hi ↦
      lt_of_le_of_ne (Finset.le_max' S i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
    have hins : insert j S' = S := Finset.insert_erase hjS
    have hcard' : S'.card = m := by
      have h := Finset.card_erase_of_mem hjS
      dsimp only [S']
      omega
    have hSle : S.card ≤ d := (Finset.card_le_univ S).trans_eq (Fintype.card_fin d)
    have hev : multiIndexPartialDerivEuc (indMultiIndex S') (fun y ↦ lizorkinWeight d β y * φ y)
        =ᶠ[nhds ξ]
        fun y ↦ ∑ T ∈ S'.powerset,
          coeffWeight d β (S' \ T) y * multiIndexPartialDerivEuc (indMultiIndex T) φ y := by
      filter_upwards [(isOpen_nonZeroCoordSet d).mem_nhds hξ] with y hy
      exact ih S' hy hcard'
    have hdiff_T : ∀ T ∈ S'.powerset,
        DifferentiableAt ℝ (multiIndexPartialDerivEuc (indMultiIndex T) φ) ξ := by
      intro T hT
      have hTle : T.card ≤ m := (Finset.card_le_card (Finset.mem_powerset.1 hT)).trans hcard'.le
      have hcd := contDiffOn_multiIndexPartialDerivEuc_indMultiIndex
        (isOpen_nonZeroCoordSet d) hφ T
      have h1le : (1 : WithTop ℕ∞) ≤ ((d - T.card : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (show 1 ≤ d - T.card by omega)
      exact ((hcd.of_le h1le).contDiffAt
        ((isOpen_nonZeroCoordSet d).mem_nhds hξ)).differentiableAt one_ne_zero
    have hderiv_step :
        partialDerivEuc j
          (multiIndexPartialDerivEuc (indMultiIndex S') (fun y ↦ lizorkinWeight d β y * φ y)) ξ =
        ∑ T ∈ S'.powerset,
          (coeffWeight d β (insert j (S' \ T)) ξ *
              multiIndexPartialDerivEuc (indMultiIndex T) φ ξ +
            coeffWeight d β (S' \ T) ξ *
              multiIndexPartialDerivEuc (indMultiIndex (insert j T)) φ ξ) := by
      rw [partialDerivEuc_apply, hev.fderiv_eq, ← partialDerivEuc_apply]
      rw [partialDerivEuc_sum_at S'.powerset j
        (F := fun T y ↦
          coeffWeight d β (S' \ T) y * multiIndexPartialDerivEuc (indMultiIndex T) φ y)
        fun T hT ↦ (differentiableAt_coeffWeight β (S' \ T) hξ).mul (hdiff_T T hT)]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hTsub : T ⊆ S' := Finset.mem_powerset.1 hT
      have hj_diff : j ∉ S' \ T := fun h ↦ hjS' (Finset.mem_sdiff.1 h).1
      have hTj : ∀ i ∈ T, i < j := fun i hi ↦ hSj i (hTsub hi)
      rw [partialDerivEuc_mul_at j (differentiableAt_coeffWeight β (S' \ T) hξ) (hdiff_T T hT),
        partialDerivEuc_coeffWeight β hj_diff hξ,
        ← multiIndexPartialDerivEuc_indMultiIndex_insert j T hTj φ]
    rw [← hins, multiIndexPartialDerivEuc_indMultiIndex_insert j S' hSj, hderiv_step,
      Finset.sum_add_distrib, Finset.powerset_insert]
    have hdisj : Disjoint S'.powerset (S'.powerset.image (insert j)) := by
      rw [Finset.disjoint_left]
      intro U hU hUimg
      rcases Finset.mem_image.1 hUimg with ⟨T, _, rfl⟩
      exact hjS' (Finset.mem_powerset.1 hU (Finset.mem_insert_self j T))
    rw [Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hjT : j ∉ T := fun h ↦ hjS' (Finset.mem_powerset.1 hT h)
      have hsd : insert j (S' \ T) = (insert j S') \ T := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [hjT]
        · simp [hk]
      rw [hsd]
    · have hinj : Set.InjOn (insert j) (S'.powerset : Set (Finset (Fin d))) := by
        intro T₁ hT₁ T₂ hT₂ heq
        have hj₁ : j ∉ T₁ := fun h ↦ hjS' (Finset.mem_powerset.1 hT₁ h)
        have hj₂ : j ∉ T₂ := fun h ↦ hjS' (Finset.mem_powerset.1 hT₂ h)
        have h1 : (insert j T₁).erase j = T₁ := Finset.erase_insert hj₁
        have h2 : (insert j T₂).erase j = T₂ := Finset.erase_insert hj₂
        rw [← h1, ← h2, heq]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hsd : (insert j S') \ (insert j T) = S' \ T := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [hjS']
        · simp [hk]
      rw [hsd]

private lemma complexMultiIndexPartialDeriv_lizorkinRescaledSymbol {d : ℕ} (β : ℝ)
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : ContDiffOn ℝ (d : ℕ) m (nonZeroCoordSet d))
    (S : Finset (Fin d)) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ nonZeroCoordSet d) :
    complexMultiIndexPartialDeriv (indMultiIndex S) (lizorkinRescaledSymbol d β m) ξ =
      ∑ T ∈ S.powerset,
        ((coeffWeight d β (S \ T) ξ : ℝ) : ℂ) *
          complexMultiIndexPartialDeriv (indMultiIndex T) m ξ := by
  have hre_cd : ContDiffOn ℝ (d : ℕ) (fun y ↦ (m y).re) (nonZeroCoordSet d) :=
    Complex.reCLM.contDiff.comp_contDiffOn hm
  have him_cd : ContDiffOn ℝ (d : ℕ) (fun y ↦ (m y).im) (nonZeroCoordSet d) :=
    Complex.imCLM.contDiff.comp_contDiffOn hm
  have hre_eq : (fun y ↦ (lizorkinRescaledSymbol d β m y).re) =
      fun y ↦ lizorkinWeight d β y * (m y).re := by
    ext y; simp [lizorkinRescaledSymbol]
  have him_eq : (fun y ↦ (lizorkinRescaledSymbol d β m y).im) =
      fun y ↦ lizorkinWeight d β y * (m y).im := by
    ext y; simp [lizorkinRescaledSymbol]
  apply Complex.ext
  · simp only [complexMultiIndexPartialDeriv_re, hre_eq, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact multiIndexPartialDerivEuc_lizorkinWeight_mul β hre_cd S hξ
  · simp only [complexMultiIndexPartialDeriv_im, him_eq, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact multiIndexPartialDerivEuc_lizorkinWeight_mul β him_cd S hξ

private lemma prod_abs_mul_abs_coeffWeight {d : ℕ} {β : ℝ} (hβ0 : 0 < β)
    {S T : Finset (Fin d)} (hTS : T ⊆ S) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ nonZeroCoordSet d) :
    (∏ j : Fin d, |ξ j| ^ ((0 : ℝ) + (indMultiIndex S j : ℝ))) * |coeffWeight d β (S \ T) ξ| =
      β ^ (S \ T).card * ∏ j : Fin d, |ξ j| ^ (β + (indMultiIndex T j : ℝ)) := by
  have h1 : |coeffWeight d β (S \ T) ξ| =
      (β ^ (S \ T).card * ∏ j : Fin d, (if j ∈ S \ T then |ξ j|⁻¹ else 1)) *
        ∏ j : Fin d, |ξ j| ^ β := by
    rw [coeffWeight, lizorkinWeight, abs_mul, Finset.abs_prod, abs_of_nonneg
      (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) β)]
    congr 1
    have habs_div : (∏ i ∈ S \ T, |β / ξ i|) = ∏ i ∈ S \ T, (β * |ξ i|⁻¹) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [abs_div, abs_of_pos hβ0, div_eq_mul_inv]
    rw [habs_div, Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h1]
  have h2 : (∏ j : Fin d, |ξ j| ^ ((0 : ℝ) + (indMultiIndex S j : ℝ))) *
      ((β ^ (S \ T).card * ∏ j : Fin d, (if j ∈ S \ T then |ξ j|⁻¹ else 1)) *
        ∏ j : Fin d, |ξ j| ^ β) =
      β ^ (S \ T).card *
        ∏ j : Fin d, (|ξ j| ^ ((0 : ℝ) + (indMultiIndex S j : ℝ)) *
          (if j ∈ S \ T then |ξ j|⁻¹ else 1) * |ξ j| ^ β) := by
    simp only [Finset.prod_mul_distrib]
    ring
  rw [h2]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have habs_pos : 0 < |ξ j| := abs_pos.2 (mem_nonZeroCoordSet.1 hξ j)
  by_cases hjT : j ∈ T
  · have hjS : j ∈ S := hTS hjT
    have hj_not : j ∉ S \ T := fun h ↦ (Finset.mem_sdiff.1 h).2 hjT
    simp only [indMultiIndex_apply, hjS, hjT, hj_not, ↓reduceIte, Nat.cast_one,
      zero_add, Real.rpow_one, mul_one]
    rw [Real.rpow_add habs_pos, Real.rpow_one, mul_comm]
  · by_cases hjS : j ∈ S
    · have hj_in : j ∈ S \ T := Finset.mem_sdiff.2 ⟨hjS, hjT⟩
      simp only [indMultiIndex_apply, hjS, hjT, hj_in, ↓reduceIte, Nat.cast_one,
        Nat.cast_zero, zero_add, add_zero, Real.rpow_one]
      rw [mul_inv_cancel₀ habs_pos.ne', one_mul]
    · have hj_not : j ∉ S \ T := fun h ↦ hjS (Finset.mem_sdiff.1 h).1
      simp only [indMultiIndex_apply, hjS, hjT, hj_not, ↓reduceIte, Nat.cast_zero,
        add_zero, Real.rpow_zero, one_mul]

private lemma satisfiesLizorkinSymbolBound_zero_rescaled {d : ℕ} {β B : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : SatisfiesLizorkinSymbolBound d β B m) :
    SatisfiesLizorkinSymbolBound d 0 (2 ^ d * B) (lizorkinRescaledSymbol d β m) := by
  obtain ⟨_, _, hB, _, hm_cd, hbd_all⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
  have hm0_cd : ContDiffOn ℝ (d : ℕ) (lizorkinRescaledSymbol d β m) (nonZeroCoordSet d) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_lizorkinWeight β)).mul hm_cd
  have hm0_bd0 : ∀ ξ ∈ nonZeroCoordSet d, ‖lizorkinRescaledSymbol d β m ξ‖ ≤ B := by
    intro ξ hξ
    have h0 := hbd_all 0 (isBinaryMultiIndex_zero d) ξ hξ
    simp only [Pi.zero_apply, Nat.cast_zero, add_zero, complexMultiIndexPartialDeriv_zero] at h0
    have hnorm : ‖lizorkinRescaledSymbol d β m ξ‖ =
        (∏ j : Fin d, |ξ j| ^ β) * ‖m ξ‖ := by
      rw [lizorkinRescaledSymbol, lizorkinWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) β)]
    rwa [hnorm]
  have hm0_aesm : AEStronglyMeasurable (lizorkinRescaledSymbol d β m) volume := by
    have hind : AEStronglyMeasurable
        ((nonZeroCoordSet d).indicator (lizorkinRescaledSymbol d β m)) volume :=
      (aestronglyMeasurable_indicator_iff (isOpen_nonZeroCoordSet d).measurableSet).2
        (hm0_cd.continuousOn.aestronglyMeasurable (isOpen_nonZeroCoordSet d).measurableSet)
    have hae : (nonZeroCoordSet d).indicator (lizorkinRescaledSymbol d β m) =ᵐ[volume]
        lizorkinRescaledSymbol d β m := by
      have hnz : ∀ᵐ ξ : EuclideanSpace ℝ (Fin d) ∂volume, ξ ∈ nonZeroCoordSet d := by
        rw [ae_iff]
        exact volume_compl_nonZeroCoordSet d
      filter_upwards [hnz] with ξ hξ
      exact Set.indicator_of_mem hξ _
    exact hind.congr hae
  have hm0_int : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      Integrable (fun ξ ↦ lizorkinRescaledSymbol d β m ξ * 𝓕 φ ξ) volume := by
    intro φ
    have hnz : ∀ᵐ ξ : EuclideanSpace ℝ (Fin d) ∂volume, ξ ∈ nonZeroCoordSet d := by
      rw [ae_iff]
      exact volume_compl_nonZeroCoordSet d
    refine (((𝓕 φ).integrable (μ := volume)).norm.const_mul B).mono'
      (hm0_aesm.mul (𝓕 φ).continuous.aestronglyMeasurable) ?_
    filter_upwards [hnz] with ξ hξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hm0_bd0 ξ hξ) (norm_nonneg _)
  rw [satisfiesLizorkinSymbolBound_iff]
  refine ⟨le_rfl, zero_lt_one, mul_nonneg (by positivity) hB, hm0_int, hm0_cd, ?_⟩
  intro α hα ξ hξ
  let S : Finset (Fin d) := Finset.univ.filter (fun j ↦ α j = 1)
  have hα_eq : α = indMultiIndex S := by
    ext j
    have hle : α j ≤ 1 := (isBinaryMultiIndex_iff.1 hα) j
    by_cases h1 : α j = 1
    · simp [S, h1]
    · have h0 : α j = 0 := by omega
      simp [S, h0]
  rw [hα_eq, complexMultiIndexPartialDeriv_lizorkinRescaledSymbol β hm_cd S hξ]
  have hprod_nn : 0 ≤ ∏ j : Fin d, |ξ j| ^ ((0 : ℝ) + (indMultiIndex S j : ℝ)) :=
    Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc (∏ j : Fin d, |ξ j| ^ ((0 : ℝ) + (indMultiIndex S j : ℝ))) *
          ‖∑ T ∈ S.powerset, ((coeffWeight d β (S \ T) ξ : ℝ) : ℂ) *
              complexMultiIndexPartialDeriv (indMultiIndex T) m ξ‖
      ≤ (∏ j : Fin d, |ξ j| ^ ((0 : ℝ) + (indMultiIndex S j : ℝ))) *
          ∑ T ∈ S.powerset, ‖((coeffWeight d β (S \ T) ξ : ℝ) : ℂ) *
              complexMultiIndexPartialDeriv (indMultiIndex T) m ξ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hprod_nn
    _ = ∑ T ∈ S.powerset,
          ((∏ j : Fin d, |ξ j| ^ ((0 : ℝ) + (indMultiIndex S j : ℝ))) *
            |coeffWeight d β (S \ T) ξ|) *
            ‖complexMultiIndexPartialDeriv (indMultiIndex T) m ξ‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    _ ≤ ∑ _T ∈ S.powerset, B := by
        refine Finset.sum_le_sum fun T hT ↦ ?_
        rw [prod_abs_mul_abs_coeffWeight hβ0 (Finset.mem_powerset.1 hT) hξ, mul_assoc]
        have hpow_le : β ^ (S \ T).card ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
        have hterm_nn : 0 ≤ (∏ j : Fin d, |ξ j| ^ (β + (indMultiIndex T j : ℝ))) *
            ‖complexMultiIndexPartialDeriv (indMultiIndex T) m ξ‖ :=
          mul_nonneg (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (norm_nonneg _)
        calc β ^ (S \ T).card * ((∏ j : Fin d, |ξ j| ^ (β + (indMultiIndex T j : ℝ))) *
                ‖complexMultiIndexPartialDeriv (indMultiIndex T) m ξ‖)
            ≤ 1 * ((∏ j : Fin d, |ξ j| ^ (β + (indMultiIndex T j : ℝ))) *
                ‖complexMultiIndexPartialDeriv (indMultiIndex T) m ξ‖) :=
              mul_le_mul_of_nonneg_right hpow_le hterm_nn
          _ = (∏ j : Fin d, |ξ j| ^ (β + (indMultiIndex T j : ℝ))) *
                ‖complexMultiIndexPartialDeriv (indMultiIndex T) m ξ‖ := one_mul _
          _ ≤ B := hbd_all (indMultiIndex T) (isBinaryMultiIndex_indMultiIndex T) ξ hξ
    _ = (S.powerset.card : ℝ) * B := by simp
    _ ≤ 2 ^ d * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        rw [Finset.card_powerset]
        have hSle : S.card ≤ d := (Finset.card_le_univ S).trans_eq (Fintype.card_fin d)
        have hpow : (2 : ℕ) ^ S.card ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hSle
        exact_mod_cast hpow

end RescaledSymbol

/-! ### Lizorkin Anisotropic $(L^q, L^s)$ Fourier Multiplier Theorem -/

section LizorkinTheorem

open MeasureTheory
open scoped ENNReal FourierTransform NNReal SchwartzMap

private lemma continuous_euclideanFourierMultiplierOp {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} {φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hint : Integrable (fun ξ ↦ m ξ * 𝓕 φ ξ) volume) :
    Continuous (euclideanFourierMultiplierOp m φ) := by
  have heq : euclideanFourierMultiplierOp m φ =
      fun x ↦ 𝓕 (fun ξ ↦ m ξ * 𝓕 φ ξ) (-x) := by
    ext x
    rw [euclideanFourierMultiplierOp_apply, Real.fourierInv_eq, Real.fourier_eq]
    congr 1; ext ξ
    rw [inner_neg_right, neg_neg]
  rw [heq]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hint).comp continuous_neg

/-- **Lizorkin–Marcinkiewicz anisotropic $(L^q, L^s)$ Fourier multiplier theorem** on
$\mathbb{R}^d$: complete proof under standard Lean axioms for every $d \ge 1$ and $1 < q \le s <
\infty$ with
$1/q - 1/s < 1$. -/
theorem lizorkin_fourier_multiplier_proved {d : ℕ} (_hd : 1 ≤ d) {q s : ℝ} (hq : 1 < q)
    (hqs : q ≤ s) (hβ : 1 / q - 1 / s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℂ),
      SatisfiesLizorkinSymbolBound d (1 / q - 1 / s) B m →
      IsEuclideanLpMultiplier d q s (C * B) m := by
  rcases eq_or_lt_of_le hqs with rfl | hlt
  · obtain ⟨C, hC, hmul⟩ := marcinkiewicz_fourier_multiplier_pure d hq
    exact ⟨C, hC, fun B m hm ↦ hmul B m (by simpa only [sub_self] using hm)⟩
  · set β : ℝ := 1 / q - 1 / s
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hβ0 : 0 < β := sub_pos.2 (one_div_lt_one_div_of_lt hq0 hlt)
    have hβ1 : β < 1 := hβ
    obtain ⟨Cm, hCm_pos, hCm⟩ := marcinkiewicz_fourier_multiplier_pure d hq
    obtain ⟨Cr, hCr⟩ := exists_eLpNorm_prodRieszPot_le (d := d) hq hlt
    have hsub_pos : 0 < subordConst β := subordConst_pos hβ0 hβ1
    let C : ℝ := max 1 (subordConst β ^ d * (Cr : ℝ) * (Cm * (2 : ℝ) ^ d))
    have hC_pos : 0 < C := lt_max_of_lt_left zero_lt_one
    refine ⟨C, hC_pos, fun B m hm ↦ ?_⟩
    obtain ⟨_, _, hB, hm_int_all, _, _⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
    let m0 : EuclideanSpace ℝ (Fin d) → ℂ := lizorkinRescaledSymbol d β m
    have hm0_sym : SatisfiesLizorkinSymbolBound d 0 ((2 : ℝ) ^ d * B) m0 :=
      satisfiesLizorkinSymbolBound_zero_rescaled hβ0 hβ1 hm
    have hm0_mul : IsEuclideanLpMultiplier d q q (Cm * ((2 : ℝ) ^ d * B)) m0 :=
      hCm ((2 : ℝ) ^ d * B) m0 hm0_sym
    rw [isEuclideanLpMultiplier_iff]
    refine ⟨mul_nonneg hC_pos.le hB, fun φ ↦ ?_⟩
    have hmφ : Integrable (fun ξ ↦ m ξ * 𝓕 φ ξ) volume := hm_int_all φ
    obtain ⟨hm0φ, hm0_mem, hm0_lp⟩ := (isEuclideanLpMultiplier_iff.1 hm0_mul).2 φ
    have hm_aesm : AEStronglyMeasurable (euclideanFourierMultiplierOp m φ) volume :=
      (continuous_euclideanFourierMultiplierOp hmφ).aestronglyMeasurable
    have hm0_aesm : AEStronglyMeasurable (euclideanFourierMultiplierOp m0 φ) volume :=
      (continuous_euclideanFourierMultiplierOp hm0φ).aestronglyMeasurable
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖euclideanFourierMultiplierOp m φ x‖ₑ ≤
          ((subordConst β).toNNReal ^ d : ℝ≥0) *
            ‖prodRieszPot β (fun y ↦ ‖euclideanFourierMultiplierOp m0 φ y‖ₑ) x‖ₑ := fun x ↦ by
      rw [eNorm_eq_self, ENNReal.coe_pow, ← ENNReal.ofReal]
      exact enorm_euclideanFourierMultiplierOp_le_prodRieszPot hβ0 hβ1 (fun _ _ ↦ rfl) φ hmφ hm0φ x
    have hstep1 : eLpNorm (euclideanFourierMultiplierOp m φ) (ENNReal.ofReal s) volume ≤
        (ENNReal.ofReal (subordConst β)) ^ d *
          eLpNorm (prodRieszPot β (fun y ↦ ‖euclideanFourierMultiplierOp m0 φ y‖ₑ))
            (ENNReal.ofReal s) volume := by
      have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' hm_aesm
        (.of_forall hpt) (ENNReal.ofReal s)
      simpa only [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow, ENNReal.ofReal] using h
    have heLp_enorm :
        eLpNorm (fun y ↦ ‖euclideanFourierMultiplierOp m0 φ y‖ₑ) (ENNReal.ofReal q) volume =
          eLpNorm (euclideanFourierMultiplierOp m0 φ) (ENNReal.ofReal q) volume :=
      eLpNorm_eNorm _ hm0_aesm
    have hstep2 : eLpNorm (euclideanFourierMultiplierOp m φ) (ENNReal.ofReal s) volume ≤
        (ENNReal.ofReal (subordConst β)) ^ d * (Cr : ℝ≥0∞) *
          eLpNorm (euclideanFourierMultiplierOp m0 φ) (ENNReal.ofReal q) volume := by
      calc eLpNorm (euclideanFourierMultiplierOp m φ) (ENNReal.ofReal s) volume
          ≤ (ENNReal.ofReal (subordConst β)) ^ d *
              eLpNorm (prodRieszPot β (fun y ↦ ‖euclideanFourierMultiplierOp m0 φ y‖ₑ))
                (ENNReal.ofReal s) volume := hstep1
        _ ≤ (ENNReal.ofReal (subordConst β)) ^ d *
              ((Cr : ℝ≥0∞) *
                eLpNorm (fun y ↦ ‖euclideanFourierMultiplierOp m0 φ y‖ₑ)
                  (ENNReal.ofReal q) volume) := by
            gcongr
            exact hCr (fun y ↦ ‖euclideanFourierMultiplierOp m0 φ y‖ₑ) hm0_aesm.eNorm
        _ = (ENNReal.ofReal (subordConst β)) ^ d * (Cr : ℝ≥0∞) *
              eLpNorm (euclideanFourierMultiplierOp m0 φ) (ENNReal.ofReal q) volume := by
            rw [heLp_enorm, mul_assoc]
    have hfin : (ENNReal.ofReal (subordConst β)) ^ d * (Cr : ℝ≥0∞) *
        eLpNorm (euclideanFourierMultiplierOp m0 φ) (ENNReal.ofReal q) volume < ∞ :=
      ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top)
        hm0_mem.eLpNorm_lt_top
    have hmem : MemLp (euclideanFourierMultiplierOp m φ) (ENNReal.ofReal s) volume :=
      (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 (hq0.trans hlt))).2
        (lt_of_le_of_lt hstep2 hfin)
    refine ⟨hmφ, hmem, ?_⟩
    have hlp_le : lpNorm (euclideanFourierMultiplierOp m φ) (ENNReal.ofReal s) volume ≤
        subordConst β ^ d * (Cr : ℝ) *
          lpNorm (euclideanFourierMultiplierOp m0 φ) (ENNReal.ofReal q) volume := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      calc (eLpNorm (euclideanFourierMultiplierOp m φ) (ENNReal.ofReal s) volume).toReal
          ≤ ((ENNReal.ofReal (subordConst β)) ^ d * (Cr : ℝ≥0∞) *
              eLpNorm (euclideanFourierMultiplierOp m0 φ) (ENNReal.ofReal q) volume).toReal :=
            ENNReal.toReal_mono hfin.ne hstep2
        _ = subordConst β ^ d * (Cr : ℝ) *
              (eLpNorm (euclideanFourierMultiplierOp m0 φ) (ENNReal.ofReal q) volume).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
              ENNReal.toReal_ofReal hsub_pos.le, ENNReal.coe_toReal]
    calc lpNorm (euclideanFourierMultiplierOp m φ) (ENNReal.ofReal s) volume
        ≤ subordConst β ^ d * (Cr : ℝ) *
            lpNorm (euclideanFourierMultiplierOp m0 φ) (ENNReal.ofReal q) volume := hlp_le
      _ ≤ subordConst β ^ d * (Cr : ℝ) *
            (Cm * ((2 : ℝ) ^ d * B) *
              lpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume) := by
          exact mul_le_mul_of_nonneg_left hm0_lp (by positivity)
      _ = (subordConst β ^ d * (Cr : ℝ) * (Cm * (2 : ℝ) ^ d)) *
            (B * lpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume) := by
          ring
      _ ≤ C * (B * lpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume) := by
          exact mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg hB lpNorm_nonneg)
      _ = C * B * lpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume := by
          ring

end LizorkinTheorem

end TauCeti.PDE
