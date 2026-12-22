module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.CompatTube
public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.HalfSpaceDirichlet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ParametricIntegral.Segment
import TauCeti.Analysis.PDE.Parabolic.Holder.Restriction
import TauCeti.Analysis.PDE.Parabolic.Holder.Smooth

/-!
# Parabolic Hölder Nemytskii Primitives, Spatial Cutoffs, and Hadamard FTC Helpers

Provides the reusable `HolderSpace (1 / 2)` Nemytskii primitives for short-time nonlinear
parabolic continuation on smooth bounded domains in `EuclideanSpace ℝ (Fin n)`:

1. **General `HolderSpace` & Hadamard FTC primitives**: `mkHolderSpace`,
   `holderSpace_sub_le`, `holderSpace_intervalIntegral`, `exists_norm_lip_of_contDiffOn_isCompact`,
   `holderComp`, and `hadamard_ftc_sub`.
2. **Smooth spatial cutoff, collar neighborhood, compact jet tube, and `P₁_glob1` lift**:
   `exists_compat_collar_and_tube` building the `C^∞` spatial cutoff `θ_Q`, compact collar `K₁`,
   compact jet tube `K_tube ⊆ Ω_jet`, global `ParabolicC2HolderSpace` lift `P₁_glob1` on `[0, 1]`,
   and `O(τ^(3 / 4))` `HolderSpace` bounds on `K₁ × [0, τ]` for `nlCompatPoly F u₀ 1`.
3. **2-jet CLM & derivative helpers**: `injZ'`, `injP'`, `injR'`, `dualSymmCLM`, `hessOfCLM'`,
   `l1_jet_bounds'`, `matrixPartialDeriv_mul_eq_fderiv'`, `deriv_nlCompatPoly_one_eq`, and
   `grad_hess_add_w_eq`.

## Main declarations

* `TauCeti.PDE.mkHolderSpace`, `TauCeti.PDE.holderSpace_sub_le`,
  `TauCeti.PDE.holderSpace_intervalIntegral`, `TauCeti.PDE.exists_norm_lip_of_contDiffOn_isCompact`,
  `TauCeti.PDE.holderComp`, `TauCeti.PDE.hadamard_ftc_sub`
* `TauCeti.PDE.exists_compat_collar_and_tube`
* `TauCeti.PDE.l1_jet_bounds'`, `TauCeti.PDE.matrixPartialDeriv_mul_eq_fderiv'`,
  `TauCeti.PDE.deriv_nlCompatPoly_one_eq`, `TauCeti.PDE.grad_hess_add_w_eq`,
  `TauCeti.PDE.continuous_L_op`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology ParabolicSpaceTime ParabolicC2HolderSpace TauCeti
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Jet4 (n : ℕ) := Euc n × ℝ × Euc n × Mat n

/-- Matrix-free 2-jet coordinate space `ℝⁿ × ℝ × ℝⁿ × (Fin n → Fin n → ℝ)`, matching
`Pi.topologicalSpace` so `ContinuousLinearMap` operator norms synthesize automatically. -/
abbrev Jet4' (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × (Fin n → Fin n → ℝ)

private local instance {n : ℕ} :
    SeminormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance {n : ℕ} :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance {n : ℕ} :
    SeminormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private local instance {n : ℕ} :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private local instance {n : ℕ} :
    SeminormedAddCommGroup (Fin n → Fin n → ℝ) := Pi.seminormedAddCommGroup

private local instance {n : ℕ} :
    NormedSpace ℝ (Fin n → Fin n → ℝ) := Pi.normedSpace

/-! ### Section 1: General `HolderSpace`, `intervalIntegral`, and Hadamard FTC helpers -/

section HolderAndHadamard

/-- Constructs a `HolderSpace α X Y` element from explicit uniform norm and `α`-Hölder bounds. -/
@[expose] def mkHolderSpace {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hα : 0 < α) {f : X → Y} {M H : ℝ}
    (hH : 0 ≤ H) (hbd : ∀ x, ‖f x‖ ≤ M)
    (hhold : ∀ x y, ‖f x - f y‖ ≤ H * dist x y ^ (α : ℝ)) : HolderSpace α X Y :=
  let hw : HolderWith H.toNNReal α f := fun x y ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal H hH,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
      ← ENNReal.ofReal_mul hH]
    exact ENNReal.ofReal_le_ofReal (hhold x y)
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup f (hw.continuous hα) M hbd)
    (by simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hw.memHolder)

/-- Definitional evaluation of `mkHolderSpace`. -/
@[simp] theorem mkHolderSpace_apply {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hα : 0 < α) {f : X → Y} {M H : ℝ}
    (hH : 0 ≤ H) (hbd : ∀ x, ‖f x‖ ≤ M)
    (hhold : ∀ x y, ‖f x - f y‖ ≤ H * dist x y ^ (α : ℝ)) (x : X) :
    mkHolderSpace hα hH hbd hhold x = f x := by
  rw [mkHolderSpace, HolderSpace.ofBoundedContinuousFunction_apply]; rfl

/-- Norm bound for `mkHolderSpace`. -/
theorem norm_mkHolderSpace_le {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hα : 0 < α) {f : X → Y} {M H : ℝ}
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hbd : ∀ x, ‖f x‖ ≤ M)
    (hhold : ∀ x y, ‖f x - f y‖ ≤ H * dist x y ^ (α : ℝ)) :
    ‖mkHolderSpace hα hH hbd hhold‖ ≤ M + H :=
  HolderSpace.norm_le_of_norm_le_of_norm_sub_le hM hH (fun x ↦ by simpa using hbd x)
    fun x y ↦ by simpa using hhold x y

/-- Pointwise `α`-Hölder difference bound for any `HolderSpace α X Y` element. -/
theorem holderSpace_sub_le {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : HolderSpace α X Y) (x y : X) :
    ‖f x - f y‖ ≤ ‖f‖ * dist x y ^ (α : ℝ) := by
  simpa only [dist_eq_norm, coe_nnNorm] using f.holderWith_nnnorm.dist_le x y

private lemma intervalIntegral_abs_le {g : ℝ → ℝ} {M : ℝ}
    (hint : IntervalIntegrable g MeasureTheory.volume 0 1)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, |g s| ≤ M) : ‖∫ s in (0 : ℝ)..1, g s‖ ≤ M := by
  rw [Real.norm_eq_abs]
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := 1) (f := g) zero_le_one
  have h2 := intervalIntegral.integral_mono_on zero_le_one hint.abs
    intervalIntegrable_const hbd
  simpa using h1.trans h2

/-- Constructs a `HolderSpace α X ℝ` element for `x ↦ ∫ s in (0 : ℝ)..1, g s x` with norm
bound `≤ M + H`. -/
theorem holderSpace_intervalIntegral {α : ℝ≥0} {X : Type*} [MetricSpace X] (hα : 0 < α)
    {g : ℝ → X → ℝ} {M H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hcont : ∀ x, ContinuousOn (fun s ↦ g s x) (Icc (0 : ℝ) 1))
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, |g s x| ≤ M)
    (hhold : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x y, |g s x - g s y| ≤ H * dist x y ^ (α : ℝ)) :
    ∃ f : HolderSpace α X ℝ,
      (∀ x, f x = ∫ s in (0 : ℝ)..1, g s x) ∧ ‖f‖ ≤ M + H := by
  have hint : ∀ x, IntervalIntegrable (fun s ↦ g s x) MeasureTheory.volume 0 1 := fun x ↦
    (hcont x).intervalIntegrable_of_Icc zero_le_one
  let f := mkHolderSpace hα hH
    (fun x ↦ intervalIntegral_abs_le (hint x) fun s hs ↦ hbd s hs x)
    (fun x y ↦ by
      rw [← intervalIntegral.integral_sub (hint x) (hint y)]
      exact intervalIntegral_abs_le ((hint x).sub (hint y)) fun s hs ↦ hhold s hs x y)
  exact ⟨f, fun x ↦ mkHolderSpace_apply hα hH _ _ x, norm_mkHolderSpace_le hα hM hH _ _⟩

/-- Extracts uniform norm and global Lipschitz constants on a compact subset `K ⊆ Ω` of an open
set `Ω` for any `ContDiffOn ℝ 1` map `H`. -/
theorem exists_norm_lip_of_contDiffOn_isCompact {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω K : Set V} {H : V → W} (hΩ : IsOpen Ω) (hK : IsCompact K) (hK_sub : K ⊆ Ω)
    (hH : ContDiffOn ℝ 1 H Ω) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ v ∈ K, ‖H v‖ ≤ M) ∧
      (∀ v₁ ∈ K, ∀ v₂ ∈ K, ‖H v₁ - H v₂‖ ≤ L * ‖v₁ - v₂‖) := by
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hH.continuousOn.mono hK_sub)
  have hloc : LocallyLipschitzOn K H := fun v hv ↦ by
    have hv1 : ContDiffAt ℝ (1 : ℕ) H v := hH.contDiffAt (hΩ.mem_nhds (hK_sub hv))
    obtain ⟨L₀, t, ht, hlip⟩ := hv1.exists_lipschitzOnWith
    exact ⟨L₀, t, nhdsWithin_le_nhds ht, hlip⟩
  obtain ⟨L₀, hL₀⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  refine ⟨max M₀ 0, L₀, le_max_right _ _, L₀.coe_nonneg,
    fun v hv ↦ (hM₀ v hv).trans (le_max_left _ _), fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  simpa only [dist_eq_norm] using hL₀.dist_le_mul v₁ hv₁ v₂ hv₂

/-- Composes a map with `M` bound and `L` Lipschitz bound on `K` with a `HolderSpace α X V` map
taking values in `K`. -/
@[expose] def holderComp {α : ℝ≥0} {X V W : Type*} [MetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hα : 0 < α) {K : Set V} {H : V → W} {M L : ℝ} (hL : 0 ≤ L)
    (hH_bd : ∀ v ∈ K, ‖H v‖ ≤ M)
    (hH_lip : ∀ v₁ ∈ K, ∀ v₂ ∈ K, ‖H v₁ - H v₂‖ ≤ L * ‖v₁ - v₂‖)
    (u : HolderSpace α X V) (hu_mem : ∀ x, u x ∈ K) : HolderSpace α X W :=
  mkHolderSpace hα (H := L * ‖u‖) (by positivity) (fun x ↦ hH_bd (u x) (hu_mem x)) fun x y ↦
    (hH_lip (u x) (hu_mem x) (u y) (hu_mem y)).trans
      ((mul_le_mul_of_nonneg_left (holderSpace_sub_le u x y) hL).trans_eq (by ring))

/-- Evaluation of `holderComp`. -/
@[simp] theorem holderComp_apply {α : ℝ≥0} {X V W : Type*} [MetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hα : 0 < α) {K : Set V} {H : V → W} {M L : ℝ} (hL : 0 ≤ L)
    (hH_bd : ∀ v ∈ K, ‖H v‖ ≤ M)
    (hH_lip : ∀ v₁ ∈ K, ∀ v₂ ∈ K, ‖H v₁ - H v₂‖ ≤ L * ‖v₁ - v₂‖)
    (u : HolderSpace α X V) (hu_mem : ∀ x, u x ∈ K) (x : X) :
    holderComp hα hL hH_bd hH_lip u hu_mem x = H (u x) := by
  simp [holderComp]

/-- Norm bound for `holderComp`. -/
theorem norm_holderComp_le {α : ℝ≥0} {X V W : Type*} [MetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hα : 0 < α) {K : Set V} {H : V → W} {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hH_bd : ∀ v ∈ K, ‖H v‖ ≤ M)
    (hH_lip : ∀ v₁ ∈ K, ∀ v₂ ∈ K, ‖H v₁ - H v₂‖ ≤ L * ‖v₁ - v₂‖)
    (u : HolderSpace α X V) (hu_mem : ∀ x, u x ∈ K) :
    ‖holderComp hα hL hH_bd hH_lip u hu_mem‖ ≤ M + L * ‖u‖ :=
  norm_mkHolderSpace_le hα (H := L * ‖u‖) hM (by positivity) _ _

/-- Hadamard Fundamental Theorem of Calculus along a segment contained in an open set `Ω`. -/
theorem hadamard_ftc_sub {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {Ω : Set V} {Φ : V → W} (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 1 Φ Ω)
    {v₁ v₂ : V} (hseg : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • v₂ + s • v₁ ∈ Ω) :
    Φ v₁ - Φ v₂ = ∫ s in (0 : ℝ)..1, fderiv ℝ Φ ((1 - s) • v₂ + s • v₁) (v₁ - v₂) := by
  have hseg' : ∀ s : ℝ, v₂ + s • (v₁ - v₂) = (1 - s) • v₂ + s • v₁ := fun s ↦ by
    rw [sub_smul, one_smul, smul_sub]; abel
  simpa only [RCLike.ofReal_real_eq_id, id_eq, hseg'] using
    TauCeti.sub_eq_intervalIntegral_fderiv_apply (𝕜 := ℝ) (f := Φ) (a := v₂) (b := v₁)
      fun s hs ↦ hΦ.contDiffAt (hΩ.mem_nhds
        (by simpa only [RCLike.ofReal_real_eq_id, id_eq, hseg'] using hseg s hs))

end HolderAndHadamard

/-! ### Section 2: Spatial cutoff, collar neighborhood, compact jet tube, and `P₁_glob1` lift -/

section CompatCollarAndTube

private lemma continuousOn_hessianMatrix_of_contDiffAt {U : Set (Euc n)}
    {u₀ : Euc n → ℝ} (hu₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ u₀ x) :
    ContinuousOn (hessianMatrix u₀) U := fun x hx ↦ by
  have h2 : ContDiffAt ℝ (2 : ℕ) (fun y ↦ u₀ y) x := (hu₀ x hx).of_le (by simp)
  have hev : (fun y ↦ hessianMatrix u₀ y) =ᶠ[𝓝 x]
      fun y ↦ Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ u₀) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    Filter.Eventually.of_forall fun y ↦ by ext i j; exact hessianMatrix_apply u₀ y i j
  have hcont : ContinuousAt
      (fun y (i j : Fin n) ↦
        fderiv ℝ (fderiv ℝ u₀) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x := by
    rw [continuousAt_pi]; intro i; rw [continuousAt_pi]; intro j
    have hfd2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ u₀)) x :=
      ((h2.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide))
    exact ((hfd2.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const)
  exact (hcont.congr hev.symm).continuousWithinAt

private lemma continuousOn_gradient_of_contDiffAt {U : Set (Euc n)}
    {u₀ : Euc n → ℝ} (hu₀ : ∀ x ∈ U, ContDiffAt ℝ ∞ u₀ x) :
    ContinuousOn (gradient u₀) U := fun x hx ↦ by
  have hfd : ContinuousAt (fderiv ℝ u₀) x :=
    (((hu₀ x hx).of_le (WithTop.coe_le_coe.mpr le_top) :
      ContDiffAt ℝ (1 : ℕ) u₀ x).fderiv_right (m := 0) (by decide)).continuousAt
  have heq : gradient u₀ = fun y ↦ (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ u₀ y) := by
    funext y; apply (InnerProductSpace.toDual ℝ (Euc n)).injective; simp [toDual_gradient]
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ (Euc n)).symm.continuous.continuousAt.comp
    hfd).continuousWithinAt

private lemma exists_compactSet_holder_small_time_bound_normed {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K₁ : Set (Euc n)}
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) {τ₁ : ℝ} (hτ₁_pos : 0 < τ₁) (hτ₁_le : τ₁ ≤ 1)
    {f : Euc n → ℝ → W}
    (hf0 : ∀ x ∈ K₁, f x 0 = 0)
    (hf_cd : ∀ z ∈ K₁ ×ˢ Icc (0 : ℝ) τ₁, ContDiffAt ℝ ∞ (uncurry f) z)
    (hK₁ : IsCompact K₁) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
      ∃ g : HolderSpace α {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁} W,
        (∀ p : {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁},
          g p = f (ParabolicSpaceTime.space p.val.val) p.val.val.time) ∧
        ‖g‖ ≤ M * τ ^ (1 - (α : ℝ) / 2) := by
  have hK_comp : IsCompact (K₁ ×ˢ Icc (0 : ℝ) τ₁) := hK₁.prod isCompact_Icc
  let f_t : Euc n → ℝ → W := fun x t ↦ deriv (f x) t
  have hft_cd : ∀ z ∈ K₁ ×ˢ Icc (0 : ℝ) τ₁, ContDiffAt ℝ (2 : ℕ) (uncurry f_t) z := fun z hz ↦ by
    have h3 : ContDiffAt ℝ (3 : ℕ) (uncurry f) z :=
      (hf_cd z hz).of_le (WithTop.coe_le_coe.mpr le_top)
    have hopen := h3.eventually (by simp)
    have hfd_cd : ContDiffAt ℝ (2 : ℕ) (fun w : Euc n × ℝ ↦ fderiv ℝ (uncurry f) w (0, 1)) z :=
      (h3.fderiv_right (m := 2) (by decide)).clm_apply contDiffAt_const
    have hev : uncurry f_t =ᶠ[𝓝 z] fun w ↦ fderiv ℝ (uncurry f) w (0, 1) :=
      hopen.mono fun w hw ↦ by
        have hfd := (hw.differentiableAt (by decide)).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ ↦ (w.1, s)) ((0 : Euc n), (1 : ℝ)) w.2 :=
          (hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)
        exact (hfd.comp_hasDerivAt w.2 hline).deriv
    exact hfd_cd.congr_of_eventuallyEq hev
  obtain ⟨M_t0, hMt0⟩ := hK_comp.exists_bound_of_continuousOn
    (fun z hz ↦ (hft_cd z hz).continuousAt.norm.continuousWithinAt)
  let M_t : ℝ := max M_t0 0
  have hMt_nn : 0 ≤ M_t := le_max_right _ _
  have hdiff_t : ∀ x ∈ K₁, ∀ s ∈ Icc (0 : ℝ) τ₁, DifferentiableAt ℝ (f x) s :=
    fun x hx s hs ↦ ((hf_cd (x, s) ⟨hx, hs⟩).differentiableAt (by decide)).comp s
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hMt_bd : ∀ x ∈ K₁, ∀ t ∈ Icc (0 : ℝ) τ₁, ‖deriv (f x) t‖ ≤ M_t := fun x hx t ht ↦
    (by simpa [Real.norm_eq_abs, norm_norm] using hMt0 (x, t) ⟨hx, ht⟩ : ‖f_t x t‖ ≤ M_t0).trans
      (le_max_left _ _)
  have htime_lip : ∀ x ∈ K₁, ∀ t₁ ∈ Icc (0 : ℝ) τ₁, ∀ t₂ ∈ Icc (0 : ℝ) τ₁,
      ‖f x t₁ - f x t₂‖ ≤ M_t * |t₁ - t₂| := fun x hx t₁ ht₁ t₂ ht₂ ↦ by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (hdiff_t x hx) (fun t ht ↦ hMt_bd x hx t ht) (convex_Icc 0 τ₁) ht₂ ht₁
  have hloc : LocallyLipschitzOn (K₁ ×ˢ Icc (0 : ℝ) τ₁) (uncurry f_t) := fun z hz ↦ by
    obtain ⟨L₀, t, ht, hlip⟩ :=
      ((hft_cd z hz).of_le (by simp : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
    exact ⟨L₀, t, nhdsWithin_le_nhds ht, hlip⟩
  obtain ⟨L_lip, hL_lip⟩ := hloc.exists_lipschitzOnWith_of_compact hK_comp
  let L_x : ℝ := L_lip
  have hLx_nn : 0 ≤ L_x := L_lip.coe_nonneg
  have hspace_lip : ∀ x₁ ∈ K₁, ∀ x₂ ∈ K₁, ∀ t ∈ Icc (0 : ℝ) τ₁,
      ‖f x₁ t - f x₂ t‖ ≤ L_x * t * ‖x₁ - x₂‖ := fun x₁ hx₁ x₂ hx₂ t ht ↦ by
    let h : ℝ → W := fun s ↦ f x₁ s - f x₂ s
    have hh0 : h 0 = 0 := by simp [h, hf0 x₁ hx₁, hf0 x₂ hx₂]
    have hdiff_h : ∀ s ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ h s := fun s hs ↦
      (hdiff_t x₁ hx₁ s ⟨hs.1, hs.2.trans ht.2⟩).sub (hdiff_t x₂ hx₂ s ⟨hs.1, hs.2.trans ht.2⟩)
    have hderiv_h : ∀ s ∈ Icc (0 : ℝ) t, ‖deriv h s‖ ≤ L_x * ‖x₁ - x₂‖ := fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) τ₁ := ⟨hs.1, hs.2.trans ht.2⟩
      rw [deriv_fun_sub (hdiff_t x₁ hx₁ s hs') (hdiff_t x₂ hx₂ s hs')]
      simpa [Prod.dist_eq, dist_eq_norm, L_x] using
        hL_lip.dist_le_mul (x₁, s) ⟨hx₁, hs'⟩ (x₂, s) ⟨hx₂, hs'⟩
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_h hderiv_h
      (convex_Icc 0 t) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
    linarith
  let M_sp : ℝ := max L_x (2 * M_t)
  have hMsp_nn : 0 ≤ M_sp := le_trans hLx_nn (le_max_left _ _)
  let M : ℝ := 2 * M_t + M_sp
  refine ⟨M, by positivity, fun τ hτ_pos hτ_le ↦ ?_⟩
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα₀
  have hα_lt1 : (α : ℝ) < 1 := hα₁
  have hexp_pos : (0 : ℝ) < 1 - (α : ℝ) / 2 := by linarith
  have hτ_rpow : τ ≤ τ ^ (1 - (α : ℝ) / 2) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hτ_pos
      (hτ_le.trans hτ₁_le) (by linarith : 1 - (α : ℝ) / 2 ≤ 1)
  let F_pt : {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁} → W := fun p ↦
    f (ParabolicSpaceTime.space p.val.val) p.val.val.time
  have hsup_bd : ∀ p : {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁},
      ‖F_pt p‖ ≤ M_t * τ ^ (1 - (α : ℝ) / 2) := fun p ↦ by
    have hpt := mem_slab.mp p.val.property
    have h1 := htime_lip (ParabolicSpaceTime.space p.val.val) p.property p.val.val.time
      ⟨hpt.1, hpt.2.trans hτ_le⟩ 0 (left_mem_Icc.mpr hτ₁_pos.le)
    rw [hf0 _ p.property, sub_zero, sub_zero, abs_of_nonneg hpt.1] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left hpt.2 hMt_nn)).trans
      (mul_le_mul_of_nonneg_left hτ_rpow hMt_nn)
  have hhold_bd : ∀ p q : {p : slab (E := Euc n) 0 τ | p.val.space ∈ K₁},
      ‖F_pt p - F_pt q‖ ≤
        (M_t + M_sp) * τ ^ (1 - (α : ℝ) / 2) * dist p q ^ (α : ℝ) := fun p q ↦ by
    have hpt := mem_slab.mp p.val.property
    have hqt := mem_slab.mp q.val.property
    have hpt1 : p.val.val.time ∈ Icc (0 : ℝ) τ₁ := ⟨hpt.1, hpt.2.trans hτ_le⟩
    have hqt1 : q.val.val.time ∈ Icc (0 : ℝ) τ₁ := ⟨hqt.1, hqt.2.trans hτ_le⟩
    have hdpq : dist p q = dist p.val.val q.val.val := rfl
    have htime_part :
        ‖f (ParabolicSpaceTime.space p.val.val) p.val.val.time -
            f (ParabolicSpaceTime.space p.val.val) q.val.val.time‖ ≤
          M_t * τ ^ (1 - (α : ℝ) / 2) * dist p q ^ (α : ℝ) := by
      by_cases hteq : p.val.val.time = q.val.val.time
      · rw [hteq, sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg hMt_nn (Real.rpow_nonneg hτ_pos.le _))
          (Real.rpow_nonneg dist_nonneg _)
      · have hdt_pos : 0 < |p.val.val.time - q.val.val.time| := abs_pos.mpr (sub_ne_zero.mpr hteq)
        have hdt_abs : |p.val.val.time - q.val.val.time| ≤ τ := by
          rw [abs_le]; constructor <;> linarith [hpt.1, hpt.2, hqt.1, hqt.2]
        have hsplit : |p.val.val.time - q.val.val.time| =
            |p.val.val.time - q.val.val.time| ^ (1 - (α : ℝ) / 2) *
              (√|p.val.val.time - q.val.val.time|) ^ (α : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hdt_pos.le, ← Real.rpow_add hdt_pos,
            show 1 - (α : ℝ) / 2 + 1 / 2 * (α : ℝ) = 1 by ring, Real.rpow_one]
        calc ‖f (ParabolicSpaceTime.space p.val.val) p.val.val.time -
                f (ParabolicSpaceTime.space p.val.val) q.val.val.time‖
            ≤ M_t * |p.val.val.time - q.val.val.time| :=
              htime_lip _ p.property p.val.val.time hpt1 q.val.val.time hqt1
          _ = M_t * (|p.val.val.time - q.val.val.time| ^ (1 - (α : ℝ) / 2) *
                (√|p.val.val.time - q.val.val.time|) ^ (α : ℝ)) := by rw [← hsplit]
          _ ≤ M_t * (τ ^ (1 - (α : ℝ) / 2) * dist p q ^ (α : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul
                (Real.rpow_le_rpow hdt_pos.le hdt_abs hexp_pos.le)
                (Real.rpow_le_rpow (Real.sqrt_nonneg _)
                  (hdpq ▸ sqrt_abs_time_sub_le_dist p.val.val q.val.val) hα_pos.le)
                (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg hτ_pos.le _)) hMt_nn
          _ = M_t * τ ^ (1 - (α : ℝ) / 2) * dist p q ^ (α : ℝ) := by ring
    have hspace_part :
        ‖f (ParabolicSpaceTime.space p.val.val) q.val.val.time -
            f (ParabolicSpaceTime.space q.val.val) q.val.val.time‖ ≤
          M_sp * τ ^ (1 - (α : ℝ) / 2) * dist p q ^ (α : ℝ) := by
      have hdist_x : ‖ParabolicSpaceTime.space p.val.val - ParabolicSpaceTime.space q.val.val‖ ≤
          dist p q := by simpa [dist_eq_norm, hdpq] using dist_space_le p.val.val q.val.val
      by_cases hle1 : ‖ParabolicSpaceTime.space p.val.val - ParabolicSpaceTime.space q.val.val‖ ≤ 1
      · have hnx_pow :
            ‖ParabolicSpaceTime.space p.val.val - ParabolicSpaceTime.space q.val.val‖ ≤
              ‖ParabolicSpaceTime.space p.val.val -
                ParabolicSpaceTime.space q.val.val‖ ^ (α : ℝ) := by
          by_cases hx0 :
              ‖ParabolicSpaceTime.space p.val.val - ParabolicSpaceTime.space q.val.val‖ = 0
          · rw [hx0, Real.zero_rpow hα_pos.ne']
          · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
              (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)) hle1 hα_lt1.le
        calc ‖f (ParabolicSpaceTime.space p.val.val) q.val.val.time -
                f (ParabolicSpaceTime.space q.val.val) q.val.val.time‖
            ≤ L_x * q.val.val.time *
                ‖ParabolicSpaceTime.space p.val.val - ParabolicSpaceTime.space q.val.val‖ :=
              hspace_lip _ p.property _ q.property q.val.val.time hqt1
          _ ≤ M_sp * τ * dist p q ^ (α : ℝ) :=
              mul_le_mul (mul_le_mul (le_max_left _ _) hqt.2 hqt.1 hMsp_nn)
                (hnx_pow.trans (Real.rpow_le_rpow (norm_nonneg _) hdist_x hα_pos.le))
                (norm_nonneg _) (mul_nonneg hMsp_nn hτ_pos.le)
          _ ≤ M_sp * τ ^ (1 - (α : ℝ) / 2) * dist p q ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_rpow hMsp_nn)
                (Real.rpow_nonneg dist_nonneg _)
      · push Not at hle1
        have hpt0 : ∀ y ∈ K₁, ‖f y q.val.val.time‖ ≤ M_t * τ := fun y hy ↦ by
          have := htime_lip y hy q.val.val.time hqt1 0 (left_mem_Icc.mpr hτ₁_pos.le)
          rw [hf0 y hy, sub_zero, sub_zero, abs_of_nonneg hqt.1] at this
          exact this.trans (mul_le_mul_of_nonneg_left hqt.2 hMt_nn)
        calc ‖f (ParabolicSpaceTime.space p.val.val) q.val.val.time -
                f (ParabolicSpaceTime.space q.val.val) q.val.val.time‖
            ≤ ‖f (ParabolicSpaceTime.space p.val.val) q.val.val.time‖ +
                ‖f (ParabolicSpaceTime.space q.val.val) q.val.val.time‖ := norm_sub_le _ _
          _ ≤ 2 * M_t * τ := by linarith [hpt0 _ p.property, hpt0 _ q.property]
          _ ≤ M_sp * τ := mul_le_mul_of_nonneg_right (le_max_right _ _) hτ_pos.le
          _ ≤ M_sp * τ ^ (1 - (α : ℝ) / 2) := mul_le_mul_of_nonneg_left hτ_rpow hMsp_nn
          _ = M_sp * τ ^ (1 - (α : ℝ) / 2) * 1 := (mul_one _).symm
          _ ≤ M_sp * τ ^ (1 - (α : ℝ) / 2) * dist p q ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.one_le_rpow (hle1.le.trans hdist_x) hα_pos.le)
                (mul_nonneg hMsp_nn (Real.rpow_nonneg hτ_pos.le _))
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (f (ParabolicSpaceTime.space p.val.val) p.val.val.time)
      (f (ParabolicSpaceTime.space p.val.val) q.val.val.time)
      (f (ParabolicSpaceTime.space q.val.val) q.val.val.time)
    linarith [htri, htime_part, hspace_part]
  refine ⟨mkHolderSpace hα₀ (by positivity) hsup_bd hhold_bd,
    fun p ↦ mkHolderSpace_apply hα₀ (by positivity) hsup_bd hhold_bd p,
    (norm_mkHolderSpace_le hα₀ (by positivity) (by positivity) hsup_bd hhold_bd).trans_eq
      (by dsimp only [M]; ring)⟩

/-- Constructs the open initial-jet domain `U_ok`, `C^∞` spatial cutoff `θ_Q`, compact collar
`K₁`, compact jet tube `K_tube ⊆ Ω_jet`, global `ParabolicC2HolderSpace` lift `P₁_glob1` on
`[0, 1]`, and `O(τ^(3 / 4))` `HolderSpace (1 / 2)` bounds for `nlCompatPoly F u₀ 1`. -/
theorem exists_compat_collar_and_tube
    {Q U_init : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ε_jet : ℝ}
    (hQ : IsSmoothBoundedDomain Q) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hU_init : IsOpen U_init) (hcl_init : closure Q ⊆ U_init)
    (hu₀_sm : ∀ x ∈ U_init, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_init F g u₀)
    (hjet_init : ∀ x ∈ closure Q, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet)
    (hε_jet : 0 < ε_jet) :
    ∃ (U_ok K₁ : Set (EuclideanSpace ℝ (Fin n)))
      (K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
        Matrix (Fin n) (Fin n) ℝ))
      (θ_Q : EuclideanSpace ℝ (Fin n) → ℝ)
      (θ_holder : HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ)
      (P₁_glob1 : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ zero_lt_one)
      (τ₁ δ_tube M_P C_θ : ℝ),
      IsOpen U_ok ∧ U_ok ⊆ U_init ∧ closure Q ⊆ U_ok ∧
      (∀ x ∈ U_ok, (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ∈ Ω_jet) ∧
      IsCompact K₁ ∧ K₁ ⊆ U_ok ∧ closure Q ⊆ interior (θ_Q ⁻¹' {1}) ∧
      tsupport θ_Q ⊆ K₁ ∧
      IsCompact K_tube ∧ K_tube ⊆ Ω_jet ∧
      0 < τ₁ ∧ τ₁ ≤ 1 ∧ 0 < δ_tube ∧ 2 * δ_tube ≤ ε_jet ∧ 0 ≤ M_P ∧ 0 ≤ C_θ ∧
      (∀ x, θ_holder x = θ_Q x) ∧ ‖θ_holder‖ ≤ C_θ ∧
      (∀ x ∈ interior (θ_Q ⁻¹' {1}), ∀ t : Icc (0 : ℝ) 1,
        P₁_glob1 (slabMk x t) = nlCompatPoly F u₀ 1 x t.val) ∧
      (∀ x ∈ frontier Q, ∀ t : Icc (0 : ℝ) 1, P₁_glob1 (slabMk x t) = g x) ∧
      (∀ x ∈ K₁, ∀ t ∈ Icc (0 : ℝ) τ₁,
        dist (parJet2 (nlCompatPoly F u₀ 1) (x, t))
          (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ≤ δ_tube) ∧
      (∀ x ∈ K₁, ∀ t ∈ Icc (0 : ℝ) τ₁, ∀ z p R,
        |z - nlCompatPoly F u₀ 1 x t| +
          ‖p - gradient (fun y ↦ nlCompatPoly F u₀ 1 y t) x‖ +
          (∑ i, ∑ j, |R i j - hessianMatrix (fun y ↦ nlCompatPoly F u₀ 1 y t) x i j|) ≤ δ_tube →
        (x, z, p, R) ∈ K_tube) ∧
      (∀ x ∈ K₁, ∀ q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
          Matrix (Fin n) (Fin n) ℝ,
        dist q (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) ≤ 2 * δ_tube →
        ∀ r ∈ Icc (0 : ℝ) 1,
          (1 - r) • (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) + r • q ∈ K_tube) ∧
      (∀ {τ : ℝ}, 0 < τ → τ ≤ τ₁ →
        ∃ r₁_s : HolderSpace (1 / 2 : ℝ≥0)
            {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁} ℝ,
          (∀ p : {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁},
            r₁_s p = deriv (nlCompatPoly F u₀ 1 (ParabolicSpaceTime.space p.val.val))
                p.val.val.time -
              nlOp F (nlCompatPoly F u₀ 1) (ParabolicSpaceTime.space p.val.val) p.val.val.time) ∧
          ‖r₁_s‖ ≤ M_P * τ ^ (3 / 4 : ℝ)) ∧
      (∀ {τ : ℝ}, 0 < τ → τ ≤ τ₁ →
        ∃ dJ_s : HolderSpace (1 / 2 : ℝ≥0)
            {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁} (Jet4' n),
          (∀ p : {p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ | p.val.space ∈ K₁},
            dJ_s p =
              (0, nlCompatPoly F u₀ 1 (ParabolicSpaceTime.space p.val.val) p.val.val.time -
                u₀ (ParabolicSpaceTime.space p.val.val),
                gradient (fun y ↦ nlCompatPoly F u₀ 1 y p.val.val.time)
                  (ParabolicSpaceTime.space p.val.val) -
                  gradient u₀ (ParabolicSpaceTime.space p.val.val),
                fun i j ↦ hessianMatrix (fun y ↦ nlCompatPoly F u₀ 1 y p.val.val.time)
                  (ParabolicSpaceTime.space p.val.val) i j -
                  hessianMatrix u₀ (ParabolicSpaceTime.space p.val.val) i j)) ∧
          ‖dJ_s‖ ≤ M_P * τ ^ (3 / 4 : ℝ)) := by
  let J₀ : Euc n → Jet4 n := fun x ↦ (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x)
  have hJ₀_cont : ContinuousOn J₀ U_init :=
    continuousOn_id.prodMk (ContinuousOn.prodMk
      (fun x hx ↦ (hu₀_sm x hx).continuousAt.continuousWithinAt)
      ((continuousOn_gradient_of_contDiffAt hu₀_sm).prodMk
        (continuousOn_hessianMatrix_of_contDiffAt hu₀_sm)))
  let U_ok : Set (Euc n) := U_init ∩ J₀ ⁻¹' Ω_jet
  have hU_ok : IsOpen U_ok := isOpen_iff_mem_nhds.mpr fun x hx ↦
    Filter.inter_mem (hU_init.mem_nhds hx.1)
      (((hJ₀_cont x hx.1).continuousAt (hU_init.mem_nhds hx.1)).preimage_mem_nhds
        (hΩ.mem_nhds hx.2))
  have hU_ok_sub : U_ok ⊆ U_init := inter_subset_left
  have hcl_ok : closure Q ⊆ U_ok := fun x hx ↦ ⟨hcl_init hx, hjet_init x hx⟩
  have hU_ok_jet : ∀ x ∈ U_ok, J₀ x ∈ Ω_jet := fun _ hx ↦ hx.2
  obtain ⟨θ_Q, hθ_cd, _, hθ_one, hθ_cpt, hθ_ts⟩ :=
    hQ.isCompact_closure.exists_contDiff_cutoff hU_ok hcl_ok
  let K_sp : Set (Euc n) := tsupport θ_Q
  have hKsp_comp : IsCompact K_sp := hθ_cpt.isCompact
  obtain ⟨δ_sp, hδ_sp_pos, hthick_sp⟩ :=
    hKsp_comp.exists_thickening_subset_open hU_ok hθ_ts
  let K₁ : Set (Euc n) := Metric.cthickening (δ_sp / 2) K_sp
  have hK₁_comp : IsCompact K₁ :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
      hKsp_comp.isBounded.cthickening
  have hK₁_sub : K₁ ⊆ U_ok := fun x hx ↦
    hthick_sp (Metric.cthickening_subset_thickening' hδ_sp_pos (by linarith) _ hx)
  let P₁ := nlCompatPoly F u₀ 1
  have hP₁_sm : ∀ x ∈ U_ok, ∀ t : ℝ, ContDiffAt ℝ ∞ (uncurry P₁) (x, t) := fun x hx t ↦
    contDiffAt_nlCompatPoly hΩ hF_sm (hu₀_sm x (hU_ok_sub hx)) (hU_ok_jet x hx) 1 t
  have hK₀_comp : IsCompact (J₀ '' K₁) :=
    hK₁_comp.image_of_continuousOn (hJ₀_cont.mono (hK₁_sub.trans hU_ok_sub))
  have hK₀_sub : J₀ '' K₁ ⊆ Ω_jet := by rintro _ ⟨x, hx, rfl⟩; exact hU_ok_jet x (hK₁_sub hx)
  obtain ⟨ε₀, hε₀_pos, hthick_open⟩ := hK₀_comp.exists_thickening_subset_open hΩ hK₀_sub
  let δ : ℝ := min (ε₀ / 4) (ε_jet / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_eps : 2 * δ ≤ ε_jet := by have : δ ≤ ε_jet / 2 := min_le_right _ _; linarith
  let K_tube : Set (Jet4 n) := Metric.cthickening (2 * δ) (J₀ '' K₁)
  have hK_tube_sub : K_tube ⊆ Ω_jet := fun q hq ↦
    hthick_open (Metric.cthickening_subset_thickening' hε₀_pos
      (by have : δ ≤ ε₀ / 4 := min_le_left _ _; linarith) _ hq)
  have hK_tube_comp : IsCompact K_tube :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
      hK₀_comp.isBounded.cthickening
  have hP₁_jet_ucont : UniformContinuousOn (parJet2 P₁) (K₁ ×ˢ Icc (0 : ℝ) 1) :=
    (hK₁_comp.prod isCompact_Icc).uniformContinuousOn_of_continuous fun z hz ↦
      (contDiffAt_parJet2_top (hP₁_sm z.1 (hK₁_sub hz.1) z.2)).continuousAt.continuousWithinAt
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp hP₁_jet_ucont δ hδ_pos
  let τ₁ : ℝ := min 1 (η / 2)
  have hτ₁_pos : 0 < τ₁ := lt_min one_pos (by positivity)
  have hτ₁_le1 : τ₁ ≤ 1 := min_le_left _ _
  have hjet_close : ∀ x ∈ K₁, ∀ t ∈ Icc (0 : ℝ) τ₁,
      dist (parJet2 P₁ (x, t)) (J₀ x) ≤ δ := fun x hx t ht ↦ by
    have hd_lt : dist (x, t) (x, (0 : ℝ)) < η := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg ht.1, max_eq_right ht.1]
      exact lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (by linarith)
    dsimp only [J₀]
    rw [← parJet2_nlCompatPoly_at_zero (F := F) (u₀ := u₀) 1 x]
    exact (hη_uc (x, t) ⟨hx, ⟨ht.1, ht.2.trans hτ₁_le1⟩⟩
      (x, 0) ⟨hx, ⟨le_rfl, zero_le_one⟩⟩ hd_lt).le
  have hstar_tube : ∀ x ∈ K₁, ∀ q : Jet4 n, dist q (J₀ x) ≤ 2 * δ →
      ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • J₀ x + r • q ∈ K_tube := fun x hx q hq r hr ↦ by
    have hdist_r : dist ((1 - r) • J₀ x + r • q) (J₀ x) ≤ 2 * δ := by
      rw [dist_eq_norm, show ((1 - r) • J₀ x + r • q) - J₀ x = r • (q - J₀ x) by
        rw [sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg hr.1]
      calc r * ‖q - J₀ x‖ ≤ 1 * ‖q - J₀ x‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
        _ = dist q (J₀ x) := by rw [one_mul, dist_eq_norm]
        _ ≤ 2 * δ := hq
    have hmem : J₀ x ∈ J₀ '' K₁ := ⟨x, hx, rfl⟩
    exact Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem hmem).trans
      (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hdist_r))
  have hjet_tube : ∀ x ∈ K₁, ∀ t ∈ Icc (0 : ℝ) τ₁, ∀ z p R,
      |z - P₁ x t| + ‖p - gradient (fun y ↦ P₁ y t) x‖ +
        (∑ i, ∑ j, |R i j - hessianMatrix (fun y ↦ P₁ y t) x i j|) ≤ δ →
      (x, z, p, R) ∈ K_tube := fun x hx t ht z p R hdist_sum ↦ by
    have hmat_dist : dist R (hessianMatrix (fun y ↦ P₁ y t) x) ≤
        ∑ i, ∑ j, |R i j - hessianMatrix (fun y ↦ P₁ y t) x i j| := by
      rw [dist_eq_norm, Matrix.norm_le_iff (Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ abs_nonneg _)]
      intro i j; rw [Matrix.sub_apply, Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun b ↦ |R i b - hessianMatrix (fun y ↦ P₁ y t) x i b|)
        (fun b _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun a ↦ ∑ b, |R a b - hessianMatrix (fun y ↦ P₁ y t) x a b|)
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _) (Finset.mem_univ i))
    have hd1 : dist (x, z, p, R) (parJet2 P₁ (x, t)) ≤ δ := by
      simp only [parJet2_apply, Prod.dist_eq, dist_self]
      have hz_nn : 0 ≤ |z - P₁ x t| := abs_nonneg _
      have hp_nn : 0 ≤ ‖p - gradient (fun y ↦ P₁ y t) x‖ := norm_nonneg _
      have hR_nn : 0 ≤ ∑ i, ∑ j, |R i j - hessianMatrix (fun y ↦ P₁ y t) x i j| :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      refine max_le (by linarith [hδ_pos]) (max_le ?_ (max_le ?_ ?_))
      · rw [Real.dist_eq]; linarith
      · rw [dist_eq_norm]; linarith
      · exact hmat_dist.trans (by linarith)
    simpa using hstar_tube x hx (x, z, p, R)
      ((dist_triangle _ _ _).trans (by linarith [hjet_close x hx t ht])) 1
      (right_mem_Icc.mpr zero_le_one)
  -- Build global smooth cutoff lift `P₁_glob1` on `[0, 1]`.
  let η_t : ℝ → ℝ := fun t ↦ Real.smoothTransition (t + 1) * Real.smoothTransition (2 - t)
  have hη_cd : ContDiff ℝ ∞ η_t :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hη_one : ∀ t ∈ Icc (0 : ℝ) 1, η_t t = 1 := fun t ht ↦ by
    simp only [η_t, Real.smoothTransition.one_of_one_le (by linarith [ht.1] : 1 ≤ t + 1),
      Real.smoothTransition.one_of_one_le (by linarith [ht.2] : 1 ≤ 2 - t), mul_one]
  have hη_supp : HasCompactSupport η_t :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 2)) fun t ht ↦ by
      rw [mem_support] at ht; by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · exact ht (by simp [η_t, Real.smoothTransition.zero_of_nonpos (by linarith : t + 1 ≤ 0)])
      · exact ht (by simp [η_t, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - t ≤ 0)])
  let χ_st : Euc n × ℝ → ℝ := fun z ↦ θ_Q z.1 * η_t z.2
  have hχ_cpt : HasCompactSupport χ_st :=
    HasCompactSupport.of_support_subset_isCompact (hθ_cpt.isCompact.prod hη_supp.isCompact)
      fun z hz ↦ by
        rw [mem_support] at hz
        exact ⟨subset_tsupport θ_Q (left_ne_zero_of_mul hz),
          subset_tsupport η_t (right_ne_zero_of_mul hz)⟩
  have hχ_ts : tsupport χ_st ⊆ U_ok ×ˢ (univ : Set ℝ) := by
    refine (closure_minimal (fun z hz ↦ ?_) ((isClosed_tsupport θ_Q).prod isClosed_univ)).trans
      (prod_mono hθ_ts subset_rfl)
    rw [mem_support] at hz; exact ⟨subset_tsupport θ_Q (left_ne_zero_of_mul hz), mem_univ _⟩
  have hP₁_on_U : ContDiffOn ℝ ∞ (uncurry P₁) (U_ok ×ˢ (univ : Set ℝ)) := fun z hz ↦
    (hP₁_sm z.1 hz.1 z.2).contDiffWithinAt
  let P₁_raw : Euc n × ℝ → ℝ := fun z ↦ χ_st z • uncurry P₁ z
  have hP₁_raw_cd : ContDiff ℝ ∞ P₁_raw :=
    hP₁_on_U.contDiff_smul_of_tsupport_subset (hU_ok.prod isOpen_univ)
      ((hθ_cd.comp contDiff_fst).mul (hη_cd.comp contDiff_snd)).contDiffOn hχ_ts
  obtain ⟨_, _, hcomp_P1⟩ := ParabolicC2HolderSpace.exists_norm_le_comp_coords
    (E := Euc n) (F := ℝ) (α := (1 / 2 : ℝ≥0)) (by norm_num) (hP₁_raw_cd.of_le (by simp))
    hχ_cpt.smul_right
  obtain ⟨P₁_glob1, hP1_glob1_eq, _⟩ := hcomp_P1 (0, 0) 0 1 zero_lt_one
  have hθ_1 : ContDiff ℝ 1 θ_Q := hθ_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M_θ, hMθ_nn, hθ_abs, _⟩ := hθ_1.exists_abs_le_and_norm_gradient_le hθ_cpt
  obtain ⟨L_θg, hLθg⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hθ_cpt hθ_1 (by simp)
  have hθ_hold : ∀ x y : Euc n, ‖θ_Q x - θ_Q y‖ ≤ (2 * M_θ + (L_θg : ℝ)) * dist x y ^ (1 / 2 : ℝ) :=
    fun x y ↦ by
      rw [Real.norm_eq_abs]
      by_cases hd1 : dist x y ≤ 1
      · have h1 : dist x y ≤ dist x y ^ (1 / 2 : ℝ) := by
          by_cases hd0 : dist x y = 0
          · rw [hd0, Real.zero_rpow (by norm_num)]
          · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
              (lt_of_le_of_ne dist_nonneg (Ne.symm hd0)) hd1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
        exact (by simpa [Real.dist_eq] using hLθg.dist_le_mul x y :
          |θ_Q x - θ_Q y| ≤ (L_θg : ℝ) * dist x y).trans
          ((mul_le_mul_of_nonneg_left h1 L_θg.coe_nonneg).trans
            (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)))
      · push Not at hd1
        have h1 : |θ_Q x - θ_Q y| ≤ 2 * M_θ :=
          (abs_sub _ _).trans (by linarith [hθ_abs x, hθ_abs y])
        have h2 : (1 : ℝ) ≤ dist x y ^ (1 / 2 : ℝ) := Real.one_le_rpow hd1.le (by norm_num)
        calc |θ_Q x - θ_Q y| ≤ 2 * M_θ * 1 := by linarith
          _ ≤ (2 * M_θ + (L_θg : ℝ)) * dist x y ^ (1 / 2 : ℝ) :=
              mul_le_mul (by linarith [L_θg.coe_nonneg]) h2 zero_le_one (by positivity)
  let θ_holder : HolderSpace (1 / 2 : ℝ≥0) (Euc n) ℝ :=
    mkHolderSpace (by norm_num : (0 : ℝ≥0) < 1 / 2) (by positivity)
      (fun x ↦ by rw [Real.norm_eq_abs]; exact hθ_abs x) hθ_hold
  let r₁ : Euc n → ℝ → ℝ := fun x t ↦ deriv (P₁ x) t - nlOp F P₁ x t
  have hr₁_zero : ∀ x ∈ K₁, r₁ x 0 = 0 := fun x hx ↦ by
    simpa only [qbPDeriv_nil] using (nlCompatPoly_residual_deriv_zero hΩ hF_sm hu₀_sm le_rfl
      (hU_ok_sub (hK₁_sub hx)) (hU_ok_jet x (hK₁_sub hx))).1 [] (by simp)
  have hP₁_in_Ω : ∀ z ∈ K₁ ×ˢ Icc (0 : ℝ) τ₁, parJet2 P₁ z ∈ Ω_jet := fun z hz ↦
    hK_tube_sub (hjet_tube z.1 hz.1 z.2 hz.2 (P₁ z.1 z.2)
      (gradient (fun y ↦ P₁ y z.2) z.1) (hessianMatrix (fun y ↦ P₁ y z.2) z.1)
      (by simp [hδ_pos.le]))
  have hr₁_cd : ∀ z ∈ K₁ ×ˢ Icc (0 : ℝ) τ₁, ContDiffAt ℝ ∞ (uncurry r₁) z := fun z hz ↦ by
    have hP := hP₁_sm z.1 (hK₁_sub hz.1) z.2
    have hev : uncurry r₁ =ᶠ[𝓝 z] uncurry (fun x t ↦ parDeriv1 none P₁ x t - nlOp F P₁ x t) :=
      ((hP.of_le (by simp) : ContDiffAt ℝ (1 : ℕ) _ _).eventually (by simp)).mono fun w hw ↦ by
        simp only [uncurry, r₁, parDeriv1_none_eq_deriv (hw.differentiableAt (by decide))]
    exact ((contDiffAt_parDeriv1_top hP none).sub
      (contDiffAt_nlOp_top hΩ hF_sm hP (hP₁_in_Ω z hz))).congr_of_eventuallyEq hev
  let dJ : Euc n → ℝ → Jet4' n := fun x t ↦
    (0, P₁ x t - u₀ x, gradient (fun y ↦ P₁ y t) x - gradient u₀ x,
      fun i j ↦ hessianMatrix (fun y ↦ P₁ y t) x i j - hessianMatrix u₀ x i j)
  have hdJ_zero : ∀ x ∈ K₁, dJ x 0 = 0 := fun x _ ↦ by
    ext <;> simp [dJ, P₁, nlCompatPoly_at_zero]
  have hdJ_cd : ∀ z ∈ K₁ ×ˢ Icc (0 : ℝ) τ₁, ContDiffAt ℝ ∞ (uncurry dJ) z := fun z hz ↦ by
    let toJet4' : Jet4 n →L[ℝ] Jet4' n :=
      LinearMap.toContinuousLinearMap
        { toFun := fun q ↦ (q.1, q.2.1, q.2.2.1, fun i j ↦ q.2.2.2 i j)
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hfun : uncurry dJ = fun w : Euc n × ℝ ↦
        toJet4' (parJet2 P₁ w - parJet2 P₁ (w.1, 0)) := funext fun w ↦ by
      dsimp only [uncurry, dJ, toJet4']
      rw [parJet2_nlCompatPoly_at_zero (F := F) (u₀ := u₀) 1 w.1]
      simp only [parJet2_apply, P₁, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk]
      apply Prod.ext
      · exact (sub_self w.1).symm
      · rfl
    rw [hfun]
    exact toJet4'.contDiff.contDiffAt.comp z
      ((contDiffAt_parJet2_top (hP₁_sm z.1 (hK₁_sub hz.1) z.2)).sub
        ((contDiffAt_parJet2_top (hP₁_sm z.1 (hK₁_sub hz.1) 0)).comp z
          (contDiffAt_fst.prodMk contDiffAt_const)))
  obtain ⟨M_r, hMr_nn, hMr⟩ := exists_compactSet_holder_small_time_bound_normed
    (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1)
    hτ₁_pos hτ₁_le1 hr₁_zero hr₁_cd hK₁_comp
  obtain ⟨M_J, hMJ_nn, hMJ⟩ := exists_compactSet_holder_small_time_bound_normed
    (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1)
    hτ₁_pos hτ₁_le1 hdJ_zero hdJ_cd hK₁_comp
  let M_P : ℝ := M_r + M_J
  have hthree_q : (1 - ((1 / 2 : ℝ≥0) : ℝ) / 2) = (3 / 4 : ℝ) := by norm_num
  refine ⟨U_ok, K₁, K_tube, θ_Q, θ_holder, P₁_glob1, τ₁, δ, M_P, M_θ + (2 * M_θ + (L_θg : ℝ)),
    hU_ok, hU_ok_sub, hcl_ok, hU_ok_jet, hK₁_comp, hK₁_sub, hθ_one,
    Metric.self_subset_cthickening K_sp, hK_tube_comp, hK_tube_sub, hτ₁_pos, hτ₁_le1, hδ_pos,
    hδ_eps, by positivity, by positivity, fun x ↦ mkHolderSpace_apply (by norm_num) _ _ _ x,
    norm_mkHolderSpace_le (by norm_num) hMθ_nn (by positivity) _ hθ_hold,
    fun x hx t ↦ ?_, fun x hx t ↦ ?_, hjet_close, hjet_tube, hstar_tube,
    fun {τ} hτ hτ1 ↦ ?_, fun {τ} hτ hτ1 ↦ ?_⟩
  · have hp := hP1_glob1_eq (slabMk x t)
    simp only [sub_zero, space_slabMk, time_slabMk] at hp
    rw [hp]
    have hx1 : θ_Q x = 1 := interior_subset hx
    simp [P₁_raw, χ_st, hx1, hη_one t.val t.property, uncurry, P₁]
  · have hp := hP1_glob1_eq (slabMk x t)
    simp only [sub_zero, space_slabMk, time_slabMk] at hp
    rw [hp]
    have hx1 : θ_Q x = 1 := interior_subset (hθ_one hx.1)
    simp only [P₁_raw, χ_st, hx1, hη_one t.val t.property, mul_one, smul_eq_mul, one_mul, uncurry]
    exact nlCompatPoly_eq_g_on_frontier hΩ hF_sm hcompat ⟨hcl_init hx.1, hx⟩
      (hu₀_sm x (hcl_init hx.1)) (hjet_init x hx.1) 1 t.val
  · obtain ⟨g, hg_eq, hg_bd⟩ := hMr _ hτ hτ1
    rw [hthree_q] at hg_bd
    exact ⟨g, hg_eq, hg_bd.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hMJ_nn) (Real.rpow_nonneg hτ.le _))⟩
  · obtain ⟨g, hg_eq, hg_bd⟩ := hMJ _ hτ hτ1
    rw [hthree_q] at hg_bd
    exact ⟨g, hg_eq, hg_bd.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hMr_nn) (Real.rpow_nonneg hτ.le _))⟩

end CompatCollarAndTube

/-! ### Section 3: Matrix-free 2-jet CLMs and PDE derivative identities -/

section JetHelpers

/-- Inclusion of the `z`-coordinate into `Jet4' n`. -/
@[expose] def injZ' (n : ℕ) : ℝ →L[ℝ] Jet4' n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (0, z, 0, 0), map_add' := fun _ _ ↦ by ext <;> simp,
      map_smul' := fun _ _ ↦ by ext <;> simp }

/-- Pointwise evaluation of the scalar jet inclusion `injZ'`. -/
@[simp, grind =] theorem injZ'_apply (n : ℕ) (z : ℝ) : injZ' n z = (0, z, 0, 0) := rfl

/-- Inclusion of the gradient coordinate into `Jet4' n`. -/
@[expose] def injP' (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] Jet4' n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (0, 0, p, 0), map_add' := fun _ _ ↦ by ext <;> simp,
      map_smul' := fun _ _ ↦ by ext <;> simp }

/-- Pointwise evaluation of the gradient jet inclusion `injP'`. -/
@[simp, grind =] theorem injP'_apply (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    injP' n p = (0, 0, p, 0) := rfl

/-- Inclusion of the Hessian coordinate into `Jet4' n`. -/
@[expose] def injR' (n : ℕ) : (Fin n → Fin n → ℝ) →L[ℝ] Jet4' n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun R ↦ (0, 0, 0, R), map_add' := fun _ _ ↦ by ext <;> simp,
      map_smul' := fun _ _ ↦ by ext <;> simp }

/-- Pointwise evaluation of the Hessian jet inclusion `injR'`. -/
@[simp, grind =] theorem injR'_apply (n : ℕ) (R : Fin n → Fin n → ℝ) :
    injR' n R = (0, 0, 0, R) := rfl

/-- Operator norm bound `‖injZ' n‖ ≤ 1`. -/
theorem norm_injZ'_le (n : ℕ) : ‖injZ' n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp [injZ']

/-- Operator norm bound `‖injP' n‖ ≤ 1`. -/
theorem norm_injP'_le (n : ℕ) : ‖injP' n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp [injP']

/-- Operator norm bound `‖injR' n‖ ≤ 1`. -/
theorem norm_injR'_le (n : ℕ) : ‖injR' n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp [injR']

/-- Riesz dual map `(ℝⁿ →L ℝ) →L ℝⁿ`. -/
@[expose] def dualSymmCLM (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap

/-- Pointwise evaluation of the Riesz dual map `dualSymmCLM`. -/
@[simp, grind =] theorem dualSymmCLM_apply (n : ℕ)
    (φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    dualSymmCLM n φ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ := rfl

/-- Operator norm bound `‖dualSymmCLM n‖ ≤ 1`. -/
theorem norm_dualSymmCLM_le (n : ℕ) : ‖dualSymmCLM n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp [dualSymmCLM]

/-- Evaluates a bilinear form on standard basis vectors to produce `Fin n → Fin n → ℝ`. -/
@[expose] def hessOfCLM' (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (Fin n → Fin n → ℝ) :=
  { toFun := fun B i j ↦ B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_pi fun i ↦ continuous_pi fun j ↦
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
        (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ))).continuous }

/-- Pointwise evaluation of `hessOfCLM'`. -/
@[simp, grind =] theorem hessOfCLM'_apply (n : ℕ)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i j : Fin n) :
    hessOfCLM' n B i j = B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- Operator norm bound `‖hessOfCLM' n‖ ≤ 1`. -/
theorem norm_hessOfCLM'_le (n : ℕ) : ‖hessOfCLM' n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg B)]
    intro i; rw [pi_norm_le_iff_of_nonneg (norm_nonneg B)]; intro j
    rw [hessOfCLM'_apply]
    calc ‖B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))‖
        ≤ ‖B‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
          B.le_opNorm₂ _ _
      _ ≤ ‖B‖ := by simp

/-- Operator norm bound `‖hessOfCLM' n B‖ ≤ ‖B‖`. -/
theorem norm_hessOfCLM'_apply_le (n : ℕ)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖hessOfCLM' n B‖ ≤ ‖B‖ :=
  ((hessOfCLM' n).le_opNorm B).trans
    ((mul_le_of_le_one_left (norm_nonneg B) (norm_hessOfCLM'_le n)))

/-- L1 bounds on the value, gradient, and Hessian entries of a `ParabolicC2HolderSpace` map. -/
theorem l1_jet_bounds' {a b : ℝ} {hab : a < b} {α : ℝ≥0}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    |w p| ≤ ‖w‖ ∧ ‖dualSymmCLM n (spatialFDerivL w p)‖ ≤ ‖w‖ ∧
      ‖hessOfCLM' n (spatialSecondFDerivL w p)‖ ≤ ‖w‖ ∧
      (∑ i : Fin n, ∑ j : Fin n, |hessOfCLM' n (spatialSecondFDerivL w p) i j|) ≤
        (n : ℝ) ^ 2 * ‖w‖ := by
  have h0 : |w p| ≤ ‖w‖ := by
    have := (valueL w).norm_coe_le_norm p
    rw [Real.norm_eq_abs, valueL_apply] at this
    exact this.trans (norm_valueL_le w)
  have h1 : ‖dualSymmCLM n (spatialFDerivL w p)‖ ≤ ‖w‖ :=
    (by simp [dualSymmCLM] : ‖dualSymmCLM n (spatialFDerivL w p)‖ ≤
      ‖spatialFDerivL w p‖).trans (((spatialFDerivL w).norm_coe_le_norm p).trans
      (by rw [norm_eq]; linarith [norm_nonneg (valueL w),
        norm_nonneg (spatialSecondFDerivL w), norm_nonneg (timeDerivL w)]))
  have h2_norm : ‖hessOfCLM' n (spatialSecondFDerivL w p)‖ ≤ ‖w‖ :=
    (norm_hessOfCLM'_apply_le n _).trans
      (((spatialSecondFDerivL w).norm_apply_le p).trans (norm_spatialSecondFDerivL_le w))
  have h2 : (∑ i : Fin n, ∑ j : Fin n, |hessOfCLM' n (spatialSecondFDerivL w p) i j|) ≤
      (n : ℝ) ^ 2 * ‖w‖ := by
    have hij : ∀ i j : Fin n, |hessOfCLM' n (spatialSecondFDerivL w p) i j| ≤ ‖w‖ := fun i j ↦
      ((norm_le_pi_norm (hessOfCLM' n (spatialSecondFDerivL w p) i) j).trans
        (norm_le_pi_norm (hessOfCLM' n (spatialSecondFDerivL w p)) i)).trans h2_norm
    calc ∑ i : Fin n, ∑ j : Fin n, |hessOfCLM' n (spatialSecondFDerivL w p) i j|
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖w‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij i j
      _ = (n : ℝ) * ((n : ℝ) * ‖w‖) := by simp
      _ = (n : ℝ) ^ 2 * ‖w‖ := by ring
  exact ⟨h0, h1, h2_norm, h2⟩

/-- Expresses the Frobenius pairing `∑ i j, ∂F/∂R_{ij} * M_{ij}` as
`fderiv ℝ Φ' q' (0, 0, 0, M)`. -/
theorem matrixPartialDeriv_mul_eq_fderiv'
    {Φ' : Jet4' n → ℝ} {q' : Jet4' n} (hΦ' : DifferentiableAt ℝ Φ' q') (M : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j,
        matrixPartialDeriv (fun R : Matrix (Fin n) (Fin n) ℝ ↦
          Φ' (q'.1, q'.2.1, q'.2.2.1, fun a b ↦ R a b)) (Matrix.of q'.2.2.2) i j * M i j) =
      fderiv ℝ Φ' q' (0, 0, 0, M) := by
  let singleFn : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j a b ↦
    if a = i ∧ b = j then 1 else 0
  have hM_sum : M = ∑ i : Fin n, ∑ j : Fin n, M i j • singleFn i j := by
    ext a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, singleFn]
    rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    rw [Finset.sum_eq_single b] <;> simp +contextual [Ne.symm]
  conv_rhs => rw [hM_sum]
  have hzero : (0, 0, 0, ∑ i : Fin n, ∑ j : Fin n, M i j • singleFn i j) =
      ∑ i : Fin n, ∑ j : Fin n, M i j • ((0 : Euc n), (0 : ℝ), (0 : Euc n), singleFn i j) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    apply Prod.ext
    · simp [Prod.fst_sum, Prod.snd_sum]
    apply Prod.ext
    · simp [Prod.fst_sum, Prod.snd_sum]
    · simp only [Prod.snd_sum, Prod.smul_snd]
  rw [hzero, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm (M i j)]; congr 1
  rw [matrixPartialDeriv_apply]
  have h4 : HasDerivAt (fun s : ℝ ↦ q'.2.2.2 + s • singleFn i j) (singleFn i j) (0 : ℝ) := by
    simpa only [id, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (singleFn i j)).const_add q'.2.2.2
  have hline : HasDerivAt
      (fun s : ℝ ↦ (q'.1, q'.2.1, q'.2.2.1, q'.2.2.2 + s • singleFn i j))
      (0, 0, 0, singleFn i j) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) q'.1).prodMk
      ((hasDerivAt_const (0 : ℝ) q'.2.1).prodMk ((hasDerivAt_const (0 : ℝ) q'.2.2.1).prodMk h4))
  have hΦ'' : HasFDerivAt Φ' (fderiv ℝ Φ' q')
      (q'.1, q'.2.1, q'.2.2.1, q'.2.2.2 + (0 : ℝ) • singleFn i j) := by
    simpa only [zero_smul, add_zero] using hΦ'.hasFDerivAt
  have heq : (fun s : ℝ ↦ Φ' (q'.1, q'.2.1, q'.2.2.1,
        fun a b ↦ (Matrix.of q'.2.2.2 + s • Matrix.single i j (1 : ℝ)) a b)) =
      fun s : ℝ ↦ Φ' (q'.1, q'.2.1, q'.2.2.1, q'.2.2.2 + s • singleFn i j) := by
    funext s; congr 1; ext <;> simp [singleFn, Matrix.single_apply, eq_comm]
  rw [heq]
  exact (hΦ''.comp_hasDerivAt 0 hline).deriv

/-- Derivative of `t ↦ nlCompatPoly F u₀ 1 x t`. -/
theorem deriv_nlCompatPoly_one_eq
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    deriv (nlCompatPoly F u₀ 1 x) t = F x (u₀ x) (gradient u₀ x) (hessianMatrix u₀ x) := by
  have hfn : nlCompatPoly F u₀ 1 x =
      fun s : ℝ ↦ u₀ x + s * F x (u₀ x) (gradient u₀ x) (hessianMatrix u₀ x) :=
    funext fun s ↦ by rw [nlCompatPoly_one, nlOp_apply]
  rw [hfn]
  exact (by simpa using ((hasDerivAt_id t).mul_const
    (F x (u₀ x) (gradient u₀ x) (hessianMatrix u₀ x))).const_add (u₀ x) :
    HasDerivAt (fun s : ℝ ↦ u₀ x + s * F x (u₀ x) (gradient u₀ x) (hessianMatrix u₀ x))
      (F x (u₀ x) (gradient u₀ x) (hessianMatrix u₀ x)) t).deriv

/-- Splits the spatial gradient and Hessian of `y ↦ P y + w (slabMk y t)` at `x`. -/
theorem grad_hess_add_w_eq {P : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} {hab : a < b}
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (t : Icc a b) (x : EuclideanSpace ℝ (Fin n)) (hP : ContDiffAt ℝ 2 P x) :
    gradient (fun y ↦ P y + w (slabMk y t)) x =
      gradient P x + dualSymmCLM n (spatialFDerivL w (slabMk x t)) ∧
    hessianMatrix (fun y ↦ P y + w (slabMk y t)) x =
      hessianMatrix P x + Matrix.of (hessOfCLM' n (spatialSecondFDerivL w (slabMk x t))) := by
  have hw_cd : ContDiffAt ℝ 2 (fun y ↦ w (slabMk y t)) x := by
    refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      ⟨fun y ↦ spatialFDerivL w (slabMk y t),
        ⟨univ, univ_mem, fun y _ ↦ w.hasSpatialFDerivAt t y⟩, ?_⟩
    refine (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
      ⟨fun y ↦ spatialSecondFDerivL w (slabMk y t),
        ⟨univ, univ_mem, fun y _ ↦ w.hasSpatialSecondFDerivAt t y⟩, ?_⟩
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
        spatialSecondFDerivL w (slabMk y t)) := by
      simp_rw [← spatialSlice_apply t]
      exact (spatialSecondFDerivL w).continuous.comp (spatialSlice t).continuous
    exact contDiffAt_zero.mpr ⟨univ, univ_mem, hcont.continuousOn⟩
  refine ⟨?_, ?_⟩
  · have h2 : dualSymmCLM n (spatialFDerivL w (slabMk x t)) =
        gradient (fun y ↦ w (slabMk y t)) x := by
      dsimp only [dualSymmCLM]; apply (InnerProductSpace.toDual ℝ (Euc n)).injective
      simp [toDual_gradient, w.fderiv_eq t x]
    rw [h2]; apply (InnerProductSpace.toDual ℝ (Euc n)).injective
    simp only [map_add, toDual_gradient]
    exact fderiv_add (hP.differentiableAt (by decide)) (hw_cd.differentiableAt (by decide))
  · have h2 : Matrix.of (hessOfCLM' n (spatialSecondFDerivL w (slabMk x t))) =
        hessianMatrix (fun y ↦ w (slabMk y t)) x := by
      ext i j; simp [hessOfCLM', hessianMatrix_apply, w.fderiv_fderiv_eq t x]
    change hessianMatrix (P + fun y ↦ w (slabMk y t)) x = _
    rw [hessianMatrix_add hP hw_cd, h2]

/-- Pointwise continuity of the linearized constant-time parabolic operator `∂_t w - a : D²w`
on `ParabolicC2HolderSpace (1 / 2)`. -/
theorem continuous_L_op {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (a : Fin n → Fin n → ℝ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    Continuous (fun w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
        (EuclideanSpace ℝ (Fin n)) ℝ hτ ↦
      timeDerivL w p - ∑ i, ∑ j, a i j *
        spatialSecondFDerivL w p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  have hdt : Continuous (fun w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hτ ↦ timeDerivL w p) := by
    simpa only [Function.comp_def, HolderSpace.evalCLM_apply] using
      (HolderSpace.evalCLM p).continuous.comp (timeDerivL (α := 1 / 2)
        (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) (hab := hτ)).continuous
  have hd2 : ∀ i j : Fin n, Continuous (fun w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin n)) ℝ hτ ↦
      spatialSecondFDerivL w p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
    fun i j ↦ by
      simpa only [Function.comp_def, HolderSpace.evalCLM_apply,
        ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
            (EuclideanSpace.single i 1)).continuous.comp ((HolderSpace.evalCLM p).continuous.comp
              (spatialSecondFDerivL (α := 1 / 2) (E := EuclideanSpace ℝ (Fin n))
                (F := ℝ) (hab := hτ)).continuous))
  have hsum : ∀ (s : Finset (Fin n))
      (g : Fin n → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ → ℝ),
      (∀ x ∈ s, Continuous (g x)) → Continuous (fun w ↦ ∑ x ∈ s, g x w) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => intro g _; simp [continuous_const]
    | @insert x s hx ih =>
      intro g hg
      rw [show (fun w ↦ ∑ y ∈ insert x s, g y w) = fun w ↦ g x w + ∑ y ∈ s, g y w from
        funext fun w ↦ Finset.sum_insert hx]
      exact (hg x (Finset.mem_insert_self x s)).add
        (ih g fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))
  exact hdt.sub (hsum Finset.univ _ fun i _ ↦
    hsum Finset.univ _ fun j _ ↦ continuous_const.mul (hd2 i j))

end JetHelpers

end TauCeti.PDE

end
