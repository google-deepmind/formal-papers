module

public import PaperLib.Analysis.Approximation.ChebyshevSystem
public import PaperLib.Analysis.Approximation.DiscreteWronskian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.IntervalCases
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Multi-Interval Kernel Integrals, Blockwise Andréief Identity, and Power-Affine ECT Systems

Higher-order parametric differentiation under interval integrals, the blockwise Andréief simplex
identity over products of open strict simplices, the general multi-interval kernel integral
criterion for nonvanishing leading principal Wronskians and CT-systems, Vandermonde evaluation of
power-affine kernels `|A t + y * B t| ^ β`, and explicit nontrivial and sharpness witnesses.

## Main declarations

* Parametric differentiation under interval integrals:
  `Real.intervalIntegrable_mul_iteratedDeriv_kernel`,
  `Real.iteratedDeriv_intervalIntegral_mul_kernel`,
  `Real.contDiffOn_intervalIntegral_mul_kernel`.
* Blockwise Andréief simplex identity:
  `Real.kernelIntegralFamily`, `Real.blockProductSimplex`, `Real.blockFlatten`,
  `Real.strictMono_blockFlatten`, `Real.volume_blockProductSimplex_pos`,
  `Real.smoothWronskian_kernelIntegralFamily_eq_simplex`.
* General multi-interval kernel ECT criterion:
  `Real.hasNonvanishingWronskiansOn_kernelIntegralFamily`,
  `Real.isCTSystemOn_kernelIntegralFamily`,
  `Real.hasNonvanishingDiscreteWronskiansOn_kernelIntegralFamily`,
  `Real.card_zeros_lt_kernelIntegralFamily_connectedComponentIn`.
* Power-affine Vandermonde kernel theorem:
  `Real.contDiffOn_rpow_affine`, `Real.iteratedDeriv_rpow_affine`,
  `Real.hasNonvanishingDiscreteWronskiansOn_rpow_affine`,
  `Real.HasNonvanishingWronskiansOn.congr_of_isOpen`,
  `Real.hasNonvanishingWronskiansOn_powerAffineKernelIntegral`,
  `Real.hasNonvanishingWronskiansOn_powerAffineKernelIntegral_pos`.
* Nontrivial and sharpness witnesses:
  `Real.powerAffineWitness`, `Real.hasNonvanishingWronskiansOn_powerAffineWitness_Ioi`,
  `Real.isCTSystemOn_powerAffineWitness_Ioi`, `Real.signedPowerAffineWitness`,
  `Real.isECTSystemOn_signedPowerAffineWitness_Ioi`,
  `Real.not_hasNonvanishingDiscreteWronskiansOn_rpow_zero`, `Real.powerAffineZeroWitness`,
  `Real.not_hasNonvanishingWronskiansOn_powerAffineZeroWitness`.

## References

* Haihua Liang, Jianfeng Huang, *Bifurcation of limit cycles in a class of piecewise smooth
  generalized Abel equations with two asymmetric zones*, arXiv:2603.25149 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

namespace Real

/-! ### 1. Higher-Order Parametric Differentiation Under Interval Integrals -/

section ParametricKernelIntegral

private lemma contDiffOn_swap_prod {K : ℕ} {G : ℝ → ℝ → ℝ} {E' U : Set ℝ}
    (hG : ContDiffOn ℝ K (Function.uncurry G) (E' ×ˢ U)) :
    ContDiffOn ℝ K (fun p : ℝ × ℝ ↦ G p.2 p.1) (U ×ˢ E') :=
  hG.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hp ↦ ⟨hp.2, hp.1⟩

private lemma contDiffOn_iteratedDeriv_kernel {K r : ℕ} (hr : r ≤ K) {G : ℝ → ℝ → ℝ}
    {E' U : Set ℝ} (hE' : IsOpen E') (hU : IsOpen U)
    (hG : ContDiffOn ℝ K (Function.uncurry G) (E' ×ˢ U)) :
    ContDiffOn ℝ (K - r : ℕ) (fun p : ℝ × ℝ ↦ iteratedDeriv r (G p.2) p.1) (U ×ˢ E') := by
  induction r with
  | zero =>
    simpa only [Nat.sub_zero, iteratedDeriv_zero] using contDiffOn_swap_prod hG
  | succ r ih =>
    have hih := ih (Nat.le_of_succ_le hr)
    have hcast : ((K - r : ℕ) : WithTop ℕ∞) = ((K - (r + 1) : ℕ) : WithTop ℕ∞) + 1 := by
      norm_cast; omega
    have hfd : ContDiffOn ℝ (K - (r + 1) : ℕ)
        (fun p : ℝ × ℝ ↦ fderiv ℝ (fun x ↦ iteratedDeriv r (G p.2) x) p.1) (U ×ˢ E') :=
      ContDiffOn.fderiv_partial_of_isOpen (m := (K - (r + 1) : ℕ)) (hcast ▸ hih) (hU.prod hE')
    have hclm : ContDiffOn ℝ (K - (r + 1) : ℕ)
        (fun p : ℝ × ℝ ↦ fderiv ℝ (fun x ↦ iteratedDeriv r (G p.2) x) p.1 1) (U ×ˢ E') :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hfd
    refine hclm.congr fun p _ ↦ ?_
    rw [fderiv_apply_one_eq_deriv, ← iteratedDeriv_succ]

private lemma integrableOn_Icc_of_intervalIntegrable {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) : IntegrableOn f (Icc a b) volume :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf).congr_set_ae Ioc_ae_eq_Icc.symm

private lemma intervalIntegral_eq_setIntegral_Icc {a b : ℝ} (hab : a ≤ b) (h : ℝ → ℝ) :
    (∫ t in a..b, h t) = ∫ t in Icc a b, h t := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

private lemma intervalIntegral_eq_subtype_Icc {a b : ℝ} (hab : a ≤ b) (h : ℝ → ℝ) :
    (∫ t in a..b, h t) =
      ∫ t : Icc a b, h t.val ∂(Measure.comap Subtype.val volume) := by
  rw [intervalIntegral_eq_setIntegral_Icc hab, ← integral_subtype_comap measurableSet_Icc]

private lemma integrable_comap_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    Integrable (fun t : Icc a b ↦ f t.val) (Measure.comap Subtype.val volume) :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
    (integrableOn_Icc_of_intervalIntegrable hab hf)

/-- Weighted iterated kernel derivatives `t ↦ f t * iteratedDeriv r (G t) y` are interval
integrable on `a..b` when `a ≤ b`, `Icc a b ⊆ E'`, `f` is interval integrable on `a..b`,
`Function.uncurry G` is `C^K` on open `E' ×ˢ U`, `r ≤ K`, and `y ∈ U`. -/
theorem intervalIntegrable_mul_iteratedDeriv_kernel {K r : ℕ} (hr : r ≤ K) {a b : ℝ}
    (hab : a ≤ b) {E' U : Set ℝ} (hE' : IsOpen E') (hU : IsOpen U) (hsub : Icc a b ⊆ E')
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) {G : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ K (Function.uncurry G) (E' ×ˢ U)) {y : ℝ} (hy : y ∈ U) :
    IntervalIntegrable (fun t ↦ f t * iteratedDeriv r (G t) y) volume a b := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont := (contDiffOn_iteratedDeriv_kernel hr hE' hU hG).continuousOn
  have hint_sub : Integrable (fun t : Icc a b ↦ f t.val * iteratedDeriv r (G t.val) y)
      (Measure.comap Subtype.val volume) :=
    TauCeti.integrable_smul_of_continuousOn (integrable_comap_Icc hab hf) continuous_subtypeVal
      hcont fun t ↦ ⟨hy, hsub t.property⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (((integrableOn_iff_comap_subtypeVal measurableSet_Icc).mpr hint_sub).congr_set_ae
      Ioc_ae_eq_Icc)

/-- Higher-order differentiation under the interval integral sign: if `a ≤ b`, `E', U` are open
with `Icc a b ⊆ E'`, `f` is interval integrable on `a..b`, and `Function.uncurry G` is `C^K` on
`E' ×ˢ U`, then for every `r ≤ K` and `y ∈ U`,
`iteratedDeriv r (fun y' ↦ ∫ t in a..b, f t * G t y') y` equals
`∫ t in a..b, f t * iteratedDeriv r (G t) y`. -/
theorem iteratedDeriv_intervalIntegral_mul_kernel {K r : ℕ} (hr : r ≤ K) {a b : ℝ} (hab : a ≤ b)
    {E' U : Set ℝ} (hE' : IsOpen E') (hU : IsOpen U) (hsub : Icc a b ⊆ E') {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) {G : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ K (Function.uncurry G) (E' ×ˢ U)) {y : ℝ} (hy : y ∈ U) :
    iteratedDeriv r (fun y' ↦ ∫ t in a..b, f t * G t y') y =
      ∫ t in a..b, f t * iteratedDeriv r (G t) y := by
  induction r generalizing y with
  | zero => simp
  | succ r ih =>
    have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hf_sub := integrable_comap_Icc hab hf
    have hF_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ iteratedDeriv r (G p.2) p.1) (U ×ˢ E') := by
      refine (contDiffOn_iteratedDeriv_kernel (Nat.le_of_succ_le hr) hE' hU hG).of_le ?_
      norm_cast; omega
    have hFderiv := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn
      (μ := Measure.comap Subtype.val volume) (g := fun t : Icc a b ↦ f t.val) (ι := Subtype.val)
      (W := U ×ˢ E') (F := fun p : ℝ × ℝ ↦ iteratedDeriv r (G p.2) p.1)
      hf_sub continuous_subtypeVal (hU.prod hE') hF_cd (x₀ := y) fun t ↦ ⟨hy, hsub t.property⟩
    have hD_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ fderiv ℝ (fun x ↦ iteratedDeriv r (G p.2) x) p.1) (U ×ˢ E') :=
      (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hF_cd)
        (hU.prod hE')).continuousOn
    have hD_int : Integrable
        (fun t : Icc a b ↦ f t.val • fderiv ℝ (fun x ↦ iteratedDeriv r (G t.val) x) y)
        (Measure.comap Subtype.val volume) :=
      TauCeti.integrable_smul_of_continuousOn hf_sub continuous_subtypeVal hD_cont
        fun t ↦ ⟨hy, hsub t.property⟩
    have hderiv_sub : HasDerivAt
        (fun y' ↦ ∫ t : Icc a b, f t.val * iteratedDeriv r (G t.val) y'
          ∂(Measure.comap Subtype.val volume))
        (∫ t : Icc a b, f t.val * iteratedDeriv (r + 1) (G t.val) y
          ∂(Measure.comap Subtype.val volume)) y := by
      have hd := hFderiv.hasDerivAt
      rw [ContinuousLinearMap.integral_apply hD_int] at hd
      refine hd.congr_deriv (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
      dsimp only
      rw [smul_apply, smul_eq_mul, fderiv_apply_one_eq_deriv, ← iteratedDeriv_succ]
    have hderiv : HasDerivAt
        (fun y' ↦ ∫ t in a..b, f t * iteratedDeriv r (G t) y')
        (∫ t in a..b, f t * iteratedDeriv (r + 1) (G t) y) y := by
      simp_rw [intervalIntegral_eq_subtype_Icc hab]; exact hderiv_sub
    have hev : iteratedDeriv r (fun y' ↦ ∫ t in a..b, f t * G t y') =ᶠ[𝓝 y]
        fun y' ↦ ∫ t in a..b, f t * iteratedDeriv r (G t) y' := by
      filter_upwards [hU.mem_nhds hy] with y' hy'
      exact ih (Nat.le_of_succ_le hr) hy'
    rw [iteratedDeriv_succ, hev.deriv_eq, hderiv.deriv]

/-- Smoothness of weighted kernel interval integrals: if `a ≤ b`, `E', U` are open with
`Icc a b ⊆ E'`, `f` is interval integrable on `a..b`, and `Function.uncurry G` is `C^K` on
`E' ×ˢ U`, then `fun y' ↦ ∫ t in a..b, f t * G t y'` is `C^K` on `U`. -/
theorem contDiffOn_intervalIntegral_mul_kernel {K : ℕ} {a b : ℝ} (hab : a ≤ b) {E' U : Set ℝ}
    (hE' : IsOpen E') (hU : IsOpen U) (hsub : Icc a b ⊆ E') {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) {G : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ K (Function.uncurry G) (E' ×ˢ U)) :
    ContDiffOn ℝ K (fun y' ↦ ∫ t in a..b, f t * G t y') U := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (μ := Measure.comap Subtype.val volume) (n := (K : ℕ∞))
    (g := fun t : Icc a b ↦ f t.val) (ι := Subtype.val) (W := U ×ˢ E')
    (F := fun p : ℝ × ℝ ↦ G p.2 p.1) (integrable_comap_Icc hab hf) continuous_subtypeVal
    (hU.prod hE') (contDiffOn_swap_prod hG) fun y hy t ↦ ⟨hy, hsub t.property⟩
  refine hcd.congr fun y _ ↦ ?_
  have heq := intervalIntegral_eq_subtype_Icc hab (fun t ↦ f t * G t y)
  simpa [smul_eq_mul] using heq

end ParametricKernelIntegral

/-! ### 2. Blockwise Andréief Simplex Identity -/

section BlockwiseAndreief

/-- Blockwise multi-interval kernel integral family indexed by `Fin (∑ b, len b)` via
`finSigmaFinEquiv`: the `(b, j)`-th component is `y ↦ ∫ t in a b..c b, f b j t * G t y`. -/
noncomputable def kernelIntegralFamily {B : ℕ} (a c : Fin B → ℝ) (len : Fin B → ℕ)
    (f : ∀ b, Fin (len b) → ℝ → ℝ) (G : ℝ → ℝ → ℝ) : Fin (∑ b, len b) → ℝ → ℝ :=
  fun q y ↦
    let p := finSigmaFinEquiv.symm q
    ∫ t in a p.1..c p.1, f p.1 p.2 t * G t y

theorem kernelIntegralFamily_def {B : ℕ} (a c : Fin B → ℝ) (len : Fin B → ℕ)
    (f : ∀ b, Fin (len b) → ℝ → ℝ) (G : ℝ → ℝ → ℝ) :
    kernelIntegralFamily a c len f G = fun q y ↦
      let p := finSigmaFinEquiv.symm q
      ∫ t in a p.1..c p.1, f p.1 p.2 t * G t y := by rfl

@[simp, grind =] theorem kernelIntegralFamily_apply {B : ℕ} (a c : Fin B → ℝ) (len : Fin B → ℕ)
    (f : ∀ b, Fin (len b) → ℝ → ℝ) (G : ℝ → ℝ → ℝ) (q : Fin (∑ b, len b)) (y : ℝ) :
    kernelIntegralFamily a c len f G q y =
      ∫ t in a (finSigmaFinEquiv.symm q).1..c (finSigmaFinEquiv.symm q).1,
        f (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2 t * G t y := by rfl

theorem kernelIntegralFamily_finSigmaFinEquiv {B : ℕ} (a c : Fin B → ℝ)
    (len : Fin B → ℕ) (f : ∀ b, Fin (len b) → ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (b : Fin B) (j : Fin (len b)) (y : ℝ) :
    kernelIntegralFamily a c len f G (finSigmaFinEquiv ⟨b, j⟩) y =
      ∫ t in a b..c b, f b j t * G t y := by
  rw [kernelIntegralFamily_apply, Equiv.symm_apply_apply]

/-- The open product of strict simplices `∏ b, { t_b : Fin (len b) → ℝ | StrictMono t_b ∧ ∀ j,
t_b j ∈ Ioo (a b) (c b) }`. -/
def blockProductSimplex {B : ℕ} (a c : Fin B → ℝ) (len : Fin B → ℕ) :
    Set (∀ b : Fin B, Fin (len b) → ℝ) :=
  { t | ∀ b, StrictMono (t b) ∧ ∀ j, t b j ∈ Ioo (a b) (c b) }

theorem blockProductSimplex_def {B : ℕ} (a c : Fin B → ℝ) (len : Fin B → ℕ) :
    blockProductSimplex a c len =
      { t | ∀ b, StrictMono (t b) ∧ ∀ j, t b j ∈ Ioo (a b) (c b) } := by rfl

theorem mem_blockProductSimplex_iff {B : ℕ} (a c : Fin B → ℝ) (len : Fin B → ℕ)
    (t : ∀ b : Fin B, Fin (len b) → ℝ) :
    t ∈ blockProductSimplex a c len ↔
      ∀ b, StrictMono (t b) ∧ ∀ j, t b j ∈ Ioo (a b) (c b) := by rfl

/-- Flattening a block-indexed tuple `t : ∀ b, Fin (len b) → ℝ` into `Fin (∑ b, len b) → ℝ` via
`finSigmaFinEquiv`. -/
def blockFlatten {B : ℕ} {len : Fin B → ℕ} (t : ∀ b : Fin B, Fin (len b) → ℝ) :
    Fin (∑ b, len b) → ℝ :=
  fun q ↦ t (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2

theorem blockFlatten_def {B : ℕ} {len : Fin B → ℕ} (t : ∀ b : Fin B, Fin (len b) → ℝ) :
    blockFlatten t = fun q ↦ t (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2 := by rfl

@[simp, grind =] theorem blockFlatten_apply {B : ℕ} {len : Fin B → ℕ}
    (t : ∀ b : Fin B, Fin (len b) → ℝ) (q : Fin (∑ b, len b)) :
    blockFlatten t q = t (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2 := by rfl

theorem blockFlatten_finSigmaFinEquiv {B : ℕ} {len : Fin B → ℕ}
    (t : ∀ b : Fin B, Fin (len b) → ℝ) (b : Fin B) (j : Fin (len b)) :
    blockFlatten t (finSigmaFinEquiv ⟨b, j⟩) = t b j := by
  rw [blockFlatten_apply, Equiv.symm_apply_apply]

private lemma block_prefix_add_le_of_lt {B : ℕ} (len : Fin B → ℕ) {b₁ b₂ : Fin B}
    (hlt : b₁ < b₂) :
    (∑ i : Fin b₁, len (Fin.castLE b₁.isLt.le i)) + len b₁ ≤
      ∑ i : Fin b₂, len (Fin.castLE b₂.isLt.le i) := by
  let g : ℕ → ℕ := fun i ↦ if h : i < B then len ⟨i, h⟩ else 0
  have hg_eq : ∀ b : Fin B, (∑ i : Fin b, len (Fin.castLE b.isLt.le i)) =
      ∑ i ∈ Finset.range b.val, g i := fun b ↦ by
    have hsum : (∑ i : Fin b, len (Fin.castLE b.isLt.le i)) = ∑ i : Fin b, g i.val :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [g]
        rw [dite_eq_left (i.isLt.trans b.isLt)]
        rfl
    rw [hsum, Fin.sum_univ_eq_sum_range g b.val]
  rw [hg_eq b₁, hg_eq b₂]
  have hb₁_mem : b₁.val ∈ Finset.range b₂.val := Finset.mem_range.mpr hlt
  rw [← Finset.add_sum_erase (Finset.range b₂.val) g hb₁_mem, add_comm]
  have hb₁_eq : g b₁.val = len b₁ := by simp [g, b₁.isLt]
  rw [hb₁_eq]
  refine Nat.add_le_add_left ?_ (len b₁)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ Finset.mem_erase.mpr ⟨(Finset.mem_range.mp hi).ne,
      Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans hlt)⟩)
    fun _ _ _ ↦ Nat.zero_le _

private lemma finSigmaFinEquiv_val_lt_of_lt {B : ℕ} {len : Fin B → ℕ}
    {p₁ p₂ : (b : Fin B) × Fin (len b)}
    (hp : p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ (p₁.2 : ℕ) < p₂.2)) :
    (finSigmaFinEquiv p₁ : ℕ) < (finSigmaFinEquiv p₂ : ℕ) := by
  rcases p₁ with ⟨b₁, j₁⟩; rcases p₂ with ⟨b₂, j₂⟩
  rcases hp with hlt | ⟨rfl, hj⟩
  · calc (finSigmaFinEquiv ⟨b₁, j₁⟩ : ℕ)
      _ = (∑ i : Fin b₁, len (Fin.castLE b₁.isLt.le i)) + j₁ := finSigmaFinEquiv_apply _
      _ < (∑ i : Fin b₁, len (Fin.castLE b₁.isLt.le i)) + len b₁ := Nat.add_lt_add_left j₁.isLt _
      _ ≤ ∑ i : Fin b₂, len (Fin.castLE b₂.isLt.le i) := block_prefix_add_le_of_lt len hlt
      _ ≤ (∑ i : Fin b₂, len (Fin.castLE b₂.isLt.le i)) + j₂ := Nat.le_add_right _ _
      _ = (finSigmaFinEquiv ⟨b₂, j₂⟩ : ℕ) := (finSigmaFinEquiv_apply (n := len) ⟨b₂, j₂⟩).symm
  · rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    exact Nat.add_lt_add_left hj _

/-- If the intervals `[a b, c b]` are ordered (`b₁ < b₂ → c b₁ ≤ a b₂`), then `blockFlatten t` is
strictly increasing on `blockProductSimplex a c len`. -/
theorem strictMono_blockFlatten {B : ℕ} {a c : Fin B → ℝ} {len : Fin B → ℕ}
    (hord : ∀ b₁ b₂ : Fin B, b₁ < b₂ → c b₁ ≤ a b₂)
    {t : ∀ b : Fin B, Fin (len b) → ℝ} (ht : t ∈ blockProductSimplex a c len) :
    StrictMono (blockFlatten t) := by
  intro q₁ q₂ hq
  rw [blockFlatten_apply, blockFlatten_apply]
  rcases hq₁ : finSigmaFinEquiv.symm q₁ with ⟨b₁, j₁⟩
  rcases hq₂ : finSigmaFinEquiv.symm q₂ with ⟨b₂, j₂⟩
  have hnot : ¬ (b₂ < b₁ ∨ (b₂ = b₁ ∧ (j₂ : ℕ) < j₁)) := fun h ↦ by
    have hlt := finSigmaFinEquiv_val_lt_of_lt (len := len) (p₁ := ⟨b₂, j₂⟩) (p₂ := ⟨b₁, j₁⟩) h
    have h1 : finSigmaFinEquiv ⟨b₁, j₁⟩ = q₁ := hq₁ ▸ Equiv.apply_symm_apply _ _
    have h2 : finSigmaFinEquiv ⟨b₂, j₂⟩ = q₂ := hq₂ ▸ Equiv.apply_symm_apply _ _
    rw [h1, h2] at hlt
    exact (Nat.not_lt_of_gt hq) hlt
  rcases lt_trichotomy b₁ b₂ with hb | rfl | hb
  · have h1 := ((ht b₁).2 j₁).2
    have h2 := ((ht b₂).2 j₂).1
    exact h1.trans_le ((hord b₁ b₂ hb).trans h2.le)
  · have hj : j₁ < j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact hlt
      · exfalso
        exact hq.ne (finSigmaFinEquiv.symm.injective (hq₁.trans hq₂.symm))
      · exfalso; exact hnot (Or.inr ⟨rfl, hgt⟩)
    exact (ht b₁).1 hj
  · exact (hnot (Or.inl hb)).elim

/-- `blockProductSimplex a c len` is open in `∀ b, Fin (len b) → ℝ`. -/
private lemma isOpen_blockProductSimplex {B : ℕ} (a c : Fin B → ℝ) (len : Fin B → ℕ) :
    IsOpen (blockProductSimplex a c len) := by
  have heq : blockProductSimplex a c len =
      (⋂ b : Fin B, ⋂ p : { p : Fin (len b) × Fin (len b) // p.1 < p.2 },
        { t : ∀ b', Fin (len b') → ℝ | t b p.val.1 < t b p.val.2 }) ∩
      (⋂ b : Fin B, ⋂ j : Fin (len b),
        { t : ∀ b', Fin (len b') → ℝ | t b j ∈ Ioo (a b) (c b) }) := by
    ext t
    simp only [mem_blockProductSimplex_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      Subtype.forall]
    exact ⟨fun ht ↦ ⟨fun b p hp ↦ (ht b).1 hp, fun b j ↦ (ht b).2 j⟩,
      fun ⟨hm, hi⟩ b ↦ ⟨fun i j hij ↦ hm b (i, j) hij, fun j ↦ hi b j⟩⟩
  rw [heq]
  refine (isOpen_iInter_of_finite fun b ↦ isOpen_iInter_of_finite fun p ↦ ?_).inter
    (isOpen_iInter_of_finite fun b ↦ isOpen_iInter_of_finite fun j ↦ ?_)
  · exact isOpen_lt (by fun_prop) (by fun_prop)
  · exact isOpen_Ioo.preimage (by fun_prop)

/-- If every block interval `Ioo (a b) (c b)` is nonempty (`a b < c b`), then
`blockProductSimplex a c len` has strictly positive Lebesgue volume. -/
theorem volume_blockProductSimplex_pos {B : ℕ} {a c : Fin B → ℝ} (hab : ∀ b, a b < c b)
    (len : Fin B → ℕ) : 0 < volume (blockProductSimplex a c len) := by
  let δ : Fin B → ℝ := fun b ↦ (c b - a b) / (2 * ((len b : ℝ) + 1))
  let x : ∀ b : Fin B, Fin (len b) → ℝ := fun b j ↦
    a b + ((j.val + 1 : ℝ) / ((len b : ℝ) + 1)) * (c b - a b)
  let tinyBox : Set (∀ b : Fin B, Fin (len b) → ℝ) :=
    Set.univ.pi fun b ↦ Set.univ.pi fun j ↦ Ioo (x b j - δ b) (x b j + δ b)
  have hδ_pos : ∀ b, 0 < δ b := fun b ↦ div_pos (sub_pos.mpr (hab b)) (by positivity)
  have hsub : tinyBox ⊆ blockProductSimplex a c len := fun t ht b ↦ by
    have htb : ∀ j, t b j ∈ Ioo (x b j - δ b) (x b j + δ b) := fun j ↦ ht b trivial j trivial
    have hgap : (c b - a b) / ((len b : ℝ) + 1) = 2 * δ b := by
      dsimp only [δ]; field_simp
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
    · have hij' : (1 : ℝ) ≤ (j.val : ℝ) - i.val := by
        have : i.val + 1 ≤ j.val := hij
        exact_mod_cast (by omega : 1 ≤ (j.val : ℤ) - i.val)
      have hdiff : 2 * δ b ≤ x b j - x b i := by
        have heq : x b j - x b i = ((j.val : ℝ) - i.val) * ((c b - a b) / ((len b : ℝ) + 1)) := by
          dsimp only [x]; ring
        rw [heq, hgap]; nlinarith [hδ_pos b]
      linarith [(htb i).2, (htb j).1]
    · have h1 : a b + 2 * δ b ≤ x b j := by
        have heq : x b j - a b = ((j.val : ℝ) + 1) * ((c b - a b) / ((len b : ℝ) + 1)) := by
          dsimp only [x]; ring
        have hj1 : (1 : ℝ) ≤ (j.val : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ j.val by positivity]
        rw [← sub_nonneg, show x b j - (a b + 2 * δ b) = (x b j - a b) - 2 * δ b by ring,
          heq, hgap]
        nlinarith [hδ_pos b]
      have h2 : x b j + 2 * δ b ≤ c b := by
        have heq : c b - x b j = ((len b : ℝ) - j.val) * ((c b - a b) / ((len b : ℝ) + 1)) := by
          dsimp only [x]
          have hne : (len b : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
        have hj2 : (1 : ℝ) ≤ (len b : ℝ) - j.val := by
          have : j.val + 1 ≤ len b := j.isLt
          exact_mod_cast (by omega : 1 ≤ (len b : ℤ) - j.val)
        rw [← sub_nonneg, show c b - (x b j + 2 * δ b) = (c b - x b j) - 2 * δ b by ring,
          heq, hgap]
        nlinarith [hδ_pos b]
      exact ⟨by linarith [(htb j).1, hδ_pos b], by linarith [(htb j).2, hδ_pos b]⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  change 0 < (Measure.pi fun b : Fin B ↦ (volume : Measure (Fin (len b) → ℝ))) tinyBox
  rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro b _
  change (Measure.pi fun _ : Fin (len b) ↦ (volume : Measure ℝ))
    (Set.univ.pi fun j ↦ Ioo (x b j - δ b) (x b j + δ b)) ≠ 0
  rw [Measure.pi_pi, Finset.prod_ne_zero_iff]
  intro j _
  rw [Real.volume_Ioo]
  exact (ENNReal.ofReal_pos.mpr (by linarith [hδ_pos b])).ne'

private lemma volume_diag_eq_zero {B : ℕ} (len : Fin B → ℕ) (b : Fin B)
    {i j : Fin (len b)} (hij : i ≠ j) :
    (volume : Measure (∀ b', Fin (len b') → ℝ))
      { t : ∀ b', Fin (len b') → ℝ | t b i = t b j } = 0 := by
  have hsingle : (volume : Measure (Fin (len b) → ℝ))
      { u : Fin (len b) → ℝ | u i = u j } = 0 := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, len b = m + 1 :=
      ⟨len b - 1, (Nat.succ_pred_eq_of_pos i.pos).symm⟩
    let e : Fin (len b) ≃ Fin (m + 1) := finCongr hm
    let mp1 := volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e
    let i' : Fin (m + 1) := e i
    let j' : Fin (m + 1) := e j
    have hij' : i' ≠ j' := e.injective.ne hij
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij'.symm
    let mp2 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i'
    have hpre1 : { u : Fin (len b) → ℝ | u i = u j } =
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e) ⁻¹'
          { v : Fin (m + 1) → ℝ | v i' = v j' } := by
      ext u; simp [i', j', MeasurableEquiv.piCongrLeft]
    rw [hpre1, mp1.measure_preimage (MeasurableSet.nullMeasurableSet
      (isClosed_eq (continuous_apply i') (continuous_apply j') |>.measurableSet))]
    have hpre2 : { v : Fin (m + 1) → ℝ | v i' = v j' } =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i') ⁻¹'
          { p : ℝ × (Fin m → ℝ) | p.1 = p.2 k } := by
      ext v
      rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
      dsimp only
      rw [Fin.removeNth_apply, hk]
    have hs_meas : MeasurableSet { p : ℝ × (Fin m → ℝ) | p.1 = p.2 k } :=
      (isClosed_eq (continuous_fst (X := ℝ) (Y := Fin m → ℝ))
        ((continuous_apply k).comp
          (continuous_snd (X := ℝ) (Y := Fin m → ℝ))) |>.measurableSet)
    rw [hpre2, mp2.measure_preimage hs_meas.nullMeasurableSet]
    change (volume.prod volume) { p : ℝ × (Fin m → ℝ) | p.1 = p.2 k } = 0
    rw [Measure.prod_apply_symm hs_meas]
    simp [Set.ofPred_eq_eq_singleton, measure_singleton]
  exact Measure.pi_eval_preimage_null (fun b' ↦ (volume : Measure (Fin (len b') → ℝ))) hsingle

private lemma sign_sigmaCongrRight : ∀ {B : ℕ} {len : Fin B → ℕ}
    (τ : ∀ b : Fin B, Equiv.Perm (Fin (len b))),
    Equiv.Perm.sign (Equiv.sigmaCongrRight τ) = ∏ b : Fin B, Equiv.Perm.sign (τ b)
  | 0, len, τ => by
    have : Subsingleton ((b : Fin 0) × Fin (len b)) := ⟨fun p ↦ Fin.elim0 p.1⟩
    rw [Subsingleton.elim (Equiv.sigmaCongrRight τ) 1, Equiv.Perm.sign_one, Fin.prod_univ_zero]
  | B + 1, len, τ => by
    let e : (Σ b : Fin (B + 1), Fin (len b)) ≃
        Fin (len 0) ⊕ (Σ b : Fin B, Fin (len b.succ)) :=
      { toFun := fun p ↦ match p with
          | ⟨⟨0, _⟩, j⟩ => Sum.inl j
          | ⟨⟨b + 1, hb⟩, j⟩ => Sum.inr ⟨⟨b, Nat.lt_of_succ_lt_succ hb⟩, j⟩
        invFun := Sum.elim (fun j ↦ ⟨0, j⟩) (fun p ↦ ⟨p.1.succ, p.2⟩)
        left_inv := fun ⟨⟨b, hb⟩, j⟩ ↦ by cases b <;> rfl
        right_inv := fun x ↦ by rcases x with j | ⟨⟨b, hb⟩, j⟩ <;> rfl }
    have hconj : e.permCongr (Equiv.sigmaCongrRight τ) =
        Equiv.Perm.sumCongr (τ 0) (Equiv.sigmaCongrRight fun b ↦ τ b.succ) := by
      ext x; rcases x with j | ⟨⟨b, hb⟩, j⟩ <;> rfl
    rw [← Equiv.Perm.sign_permCongr e, hconj, Equiv.Perm.sign_sumCongr,
      sign_sigmaCongrRight (fun b ↦ τ b.succ), Fin.prod_univ_succ]

private lemma measurePreserving_permBlock {B : ℕ} {len : Fin B → ℕ}
    (τ : ∀ b : Fin B, Equiv.Perm (Fin (len b))) :
    MeasurePreserving (fun (t : ∀ b, Fin (len b) → ℝ) b j ↦ t b (τ b j)) volume volume := by
  change MeasurePreserving (fun (t : ∀ b, Fin (len b) → ℝ) b j ↦ t b (τ b j))
    (Measure.pi fun _ ↦ volume) (Measure.pi fun _ ↦ volume)
  refine MeasureTheory.measurePreserving_pi
    (f := fun b (u : Fin (len b) → ℝ) j ↦ u (τ b j))
    (fun _ ↦ volume) (fun _ ↦ volume) fun b ↦ ?_
  have h := volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (τ b).symm
  convert h using 1
  ext t j; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

private lemma discreteWronskian_transpose_eq {n : ℕ} (g : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    Matrix.det (Matrix.of fun (r i : Fin n) ↦ g r (x i)) = discreteWronskian g x := by
  rw [discreteWronskian_def, ← Matrix.det_transpose]
  congr 1; ext r i; simp

private lemma integrable_finset_sum_fun {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∑ i ∈ s, ∫ x, f i x ∂μ) = ∫ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      ← integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **Blockwise Andréief simplex identity**: for `B` intervals `Icc (a b) (c b)` (`a b ≤ c b`)
inside an open set `E'`, `f b j` interval integrable on `a b..c b`, and `Function.uncurry G` of
class `C^(∑ b, len b - 1)` on `E' ×ˢ U`, the smooth Wronskian of
`kernelIntegralFamily a c len f G` at `y ∈ U` equals the Lebesgue integral over
`blockProductSimplex a c len` of `(∏ b, discreteWronskian (f b) (t b)) * discreteWronskian
(fun r s ↦ iteratedDeriv r.1 (G s) y) (blockFlatten t)`. -/
theorem smoothWronskian_kernelIntegralFamily_eq_simplex {B : ℕ} {a c : Fin B → ℝ}
    (hab : ∀ b, a b ≤ c b) (len : Fin B → ℕ) {E' U : Set ℝ} (hE' : IsOpen E') (hU : IsOpen U)
    (hsub : ∀ b, Icc (a b) (c b) ⊆ E') {f : ∀ b, Fin (len b) → ℝ → ℝ}
    (hf_int : ∀ b j, IntervalIntegrable (f b j) volume (a b) (c b)) {G : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ (∑ b, len b - 1) (Function.uncurry G) (E' ×ˢ U)) {y : ℝ} (hy : y ∈ U) :
    smoothWronskian (kernelIntegralFamily a c len f G) y =
      ∫ t in blockProductSimplex a c len,
        (∏ b : Fin B, discreteWronskian (f b) (t b)) *
          discreteWronskian (fun (r : Fin (∑ b, len b)) (s : ℝ) ↦ iteratedDeriv r.val (G s) y)
            (blockFlatten t) := by
  let N : ℕ := ∑ b, len b
  let g : Fin N → ℝ → ℝ := fun r s ↦ iteratedDeriv r.val (G s) y
  let ν : ∀ b : Fin B, Measure ℝ := fun b ↦ volume.restrict (Ioo (a b) (c b))
  have : ∀ b : Fin B, IsFiniteMeasure (ν b) := fun b ↦
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let μb : ∀ b : Fin B, Measure (Fin (len b) → ℝ) := fun b ↦ Measure.pi fun _ : Fin (len b) ↦ ν b
  have : ∀ b : Fin B, IsFiniteMeasure (μb b) := fun b ↦ Measure.pi.instIsFiniteMeasure _
  let μtot : Measure (∀ b : Fin B, Fin (len b) → ℝ) := Measure.pi μb
  let Box : Set (∀ b : Fin B, Fin (len b) → ℝ) :=
    Set.univ.pi fun b ↦ Set.univ.pi fun _ : Fin (len b) ↦ Ioo (a b) (c b)
  have hμb_eq : ∀ b, μb b = volume.restrict (Set.univ.pi fun _ : Fin (len b) ↦ Ioo (a b) (c b)) :=
    fun b ↦ (Measure.restrict_pi_pi (fun _ : Fin (len b) ↦ volume) _).symm
  have hμtot_eq : μtot = volume.restrict Box := by
    have hμb_eq' : μb = fun b ↦
        volume.restrict (Set.univ.pi fun _ : Fin (len b) ↦ Ioo (a b) (c b)) := funext hμb_eq
    dsimp only [μtot, Box]; rw [hμb_eq']
    exact (Measure.restrict_pi_pi (fun b ↦ (volume : Measure (Fin (len b) → ℝ))) _).symm
  have hfg_int : ∀ (r : Fin N) (b : Fin B) (j : Fin (len b)),
      Integrable (fun s ↦ f b j s * g r s) (ν b) := fun r b j ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hab b)).mp
      (intervalIntegrable_mul_iteratedDeriv_kernel (Nat.le_pred_of_lt r.isLt) (hab b) hE' hU
        (hsub b) (hf_int b j) hG hy)
  have hmat_entry : ∀ (r : Fin N) (b : Fin B) (j : Fin (len b)),
      iteratedDeriv r.val (kernelIntegralFamily a c len f G (finSigmaFinEquiv ⟨b, j⟩)) y =
        ∫ s, f b j s * g r s ∂(ν b) := fun r b j ↦ by
    have hfun : kernelIntegralFamily a c len f G (finSigmaFinEquiv ⟨b, j⟩) =
        fun y' ↦ ∫ t in a b..c b, f b j t * G t y' :=
      funext fun y' ↦ kernelIntegralFamily_finSigmaFinEquiv a c len f G b j y'
    rw [hfun, iteratedDeriv_intervalIntegral_mul_kernel (Nat.le_pred_of_lt r.isLt) (hab b) hE' hU
      (hsub b) (hf_int b j) hG hy, intervalIntegral.integral_of_le (hab b),
      integral_Ioc_eq_integral_Ioo]
  let Φ : (∀ b, Fin (len b) → ℝ) → ℝ := fun t ↦
    (∏ b : Fin B, ∏ j : Fin (len b), f b j (t b j)) * discreteWronskian g (blockFlatten t)
  have hΦ_eq : ∀ t : ∀ b, Fin (len b) → ℝ,
      (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ b : Fin B, ∏ j : Fin (len b), f b j (t b j)) *
          (∏ b : Fin B, ∏ j : Fin (len b), g (σ (finSigmaFinEquiv ⟨b, j⟩)) (t b j)))) =
      Φ t := fun t ↦ by
    have hsum : (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ b : Fin B, ∏ j : Fin (len b), f b j (t b j)) *
          (∏ b : Fin B, ∏ j : Fin (len b), g (σ (finSigmaFinEquiv ⟨b, j⟩)) (t b j)))) =
        (∏ b : Fin B, ∏ j : Fin (len b), f b j (t b j)) *
          (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ q : Fin N, g (σ q) (blockFlatten t q)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hq : (∏ q : Fin N, g (σ q) (blockFlatten t q)) =
          ∏ b : Fin B, ∏ j : Fin (len b), g (σ (finSigmaFinEquiv ⟨b, j⟩)) (t b j) := by
        rw [← finSigmaFinEquiv.prod_comp, Fintype.prod_sigma]
        refine Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
        rw [blockFlatten_finSigmaFinEquiv]
      rw [hq]; ring
    have hdet : (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ q : Fin N, g (σ q) (blockFlatten t q)) = discreteWronskian g (blockFlatten t) := by
      rw [← discreteWronskian_transpose_eq g (blockFlatten t), Matrix.det_apply']; rfl
    rw [hsum, hdet]
  have hint_term : ∀ σ : Equiv.Perm (Fin N),
      Integrable (fun t ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ b : Fin B, ∏ j : Fin (len b), f b j (t b j)) *
          (∏ b : Fin B, ∏ j : Fin (len b),
            g (σ (finSigmaFinEquiv ⟨b, j⟩)) (t b j)))) (volume.restrict Box) := fun σ ↦ by
    rw [← hμtot_eq]; refine Integrable.const_mul ?_ _
    have heq : (fun t : ∀ b, Fin (len b) → ℝ ↦
        (∏ b : Fin B, ∏ j : Fin (len b), f b j (t b j)) *
          (∏ b : Fin B, ∏ j : Fin (len b), g (σ (finSigmaFinEquiv ⟨b, j⟩)) (t b j))) =
        fun t ↦ ∏ b : Fin B, ∏ j : Fin (len b),
          f b j (t b j) * g (σ (finSigmaFinEquiv ⟨b, j⟩)) (t b j) := by
      ext t; simp only [Finset.prod_mul_distrib]
    rw [heq]
    exact Integrable.fintype_prod_dep fun b ↦
      Integrable.fintype_prod fun j ↦ hfg_int (σ (finSigmaFinEquiv ⟨b, j⟩)) b j
  have hint_box : IntegrableOn Φ Box volume :=
    (integrable_finset_sum_fun Finset.univ fun σ _ ↦ hint_term σ).congr (ae_of_all _ hΦ_eq)
  have hW_box : smoothWronskian (kernelIntegralFamily a c len f G) y = ∫ t in Box, Φ t := by
    rw [smoothWronskian_def, Matrix.det_apply']
    have hperm : ∀ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
          (∏ q : Fin N, smoothWronskianMatrix (kernelIntegralFamily a c len f G) y (σ q) q) =
        ∫ t in Box, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((∏ b : Fin B, ∏ j : Fin (len b), f b j (t b j)) *
            (∏ b : Fin B, ∏ j : Fin (len b),
              g (σ (finSigmaFinEquiv ⟨b, j⟩)) (t b j))) := fun σ ↦ by
      have hprod_split : (∏ q : Fin N,
          smoothWronskianMatrix (kernelIntegralFamily a c len f G) y (σ q) q) =
          ∏ b : Fin B, ∏ j : Fin (len b), iteratedDeriv (σ (finSigmaFinEquiv ⟨b, j⟩)).val
            (kernelIntegralFamily a c len f G (finSigmaFinEquiv ⟨b, j⟩)) y := by
        rw [← finSigmaFinEquiv.prod_comp, Fintype.prod_sigma]
        exact Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun j _ ↦
          smoothWronskianMatrix_apply _ _ _ _
      have hprod_eq : (∏ b : Fin B, ∏ j : Fin (len b),
          iteratedDeriv (σ (finSigmaFinEquiv ⟨b, j⟩)).val
            (kernelIntegralFamily a c len f G (finSigmaFinEquiv ⟨b, j⟩)) y) =
          ∏ b : Fin B, ∫ t_b : Fin (len b) → ℝ,
            (∏ j : Fin (len b), f b j (t_b j) *
              g (σ (finSigmaFinEquiv ⟨b, j⟩)) (t_b j)) ∂(μb b) :=
        Finset.prod_congr rfl fun b _ ↦ by
          simp_rw [hmat_entry]
          exact (integral_fintype_prod_eq_prod (fun j s ↦
            f b j s * g (σ (finSigmaFinEquiv ⟨b, j⟩)) s)).symm
      rw [hprod_split, hprod_eq, ← integral_fintype_prod_eq_prod, ← hμtot_eq,
        ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by simp only [Finset.prod_mul_distrib])
    rw [Finset.sum_congr rfl fun σ _ ↦ hperm σ,
      integral_finset_sum_fun Finset.univ fun σ _ ↦ hint_term σ]
    exact integral_congr_ae (ae_of_all _ hΦ_eq)
  let GPerm := ∀ b : Fin B, Equiv.Perm (Fin (len b))
  let act : GPerm → (∀ b, Fin (len b) → ℝ) → (∀ b, Fin (len b) → ℝ) :=
    fun τ t b j ↦ t b (τ b j)
  let S : Set (∀ b, Fin (len b) → ℝ) := blockProductSimplex a c len
  let Sτ : GPerm → Set (∀ b, Fin (len b) → ℝ) := fun τ ↦ act τ ⁻¹' S
  have hS_meas : MeasurableSet S := (isOpen_blockProductSimplex a c len).measurableSet
  have hSτ_meas : ∀ τ : GPerm, MeasurableSet (Sτ τ) := fun τ ↦
    hS_meas.preimage (measurePreserving_permBlock τ).measurable
  have hSτ_sub : ∀ τ : GPerm, Sτ τ ⊆ Box := fun τ t ht b _ j _ ↦ by
    simpa [act] using (ht b).2 ((τ b)⁻¹ j)
  have hSτ_disj : Pairwise (Function.onFun Disjoint Sτ) := fun τ₁ τ₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro t ht₁ ht₂; apply hne; funext b
    have hcomp := Tuple.unique_monotone (ht₁ b).1.monotone (ht₂ b).1.monotone
    have htb_inj : Function.Injective (t b) := fun j₁ j₂ hj ↦ by
      obtain ⟨k₁, rfl⟩ := (τ₁ b).surjective j₁; obtain ⟨k₂, rfl⟩ := (τ₁ b).surjective j₂
      exact congrArg (τ₁ b) ((ht₁ b).1.injective hj)
    exact Equiv.ext fun j ↦ htb_inj (congrFun hcomp j)
  let Diag : Set (∀ b, Fin (len b) → ℝ) :=
    ⋃ (b : Fin B) (i : Fin (len b)) (j : Fin (len b)) (_ : i ≠ j),
      { t : ∀ b', Fin (len b') → ℝ | t b i = t b j }
  have hDiag_null : volume Diag = 0 := measure_iUnion_null fun b ↦ measure_iUnion_null fun i ↦
    measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦ volume_diag_eq_zero len b hij
  have hBox_ae : Box =ᵐ[volume] ⋃ τ : GPerm, Sτ τ := by
    have hsub1 : (⋃ τ : GPerm, Sτ τ) ⊆ Box := Set.iUnion_subset hSτ_sub
    have hsub2 : Box \ (⋃ τ : GPerm, Sτ τ) ⊆ Diag := fun t ⟨htB, htU⟩ ↦ by
      by_contra htD
      have hinj : ∀ b, Function.Injective (t b) := fun b i j hij ↦ by
        by_contra hne
        exact htD (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
          Set.mem_iUnion.mpr ⟨hne, hij⟩⟩⟩⟩)
      exact htU (Set.mem_iUnion.mpr ⟨fun b ↦ Tuple.sort (t b), fun b ↦
        ⟨(Tuple.monotone_sort (t b)).strictMono_of_injective
          ((hinj b).comp (Tuple.sort (t b)).injective), fun j ↦ htB b trivial _ trivial⟩⟩)
    exact MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null hsub2 hDiag_null,
      by rw [Set.sdiff_eq_empty.mpr hsub1, measure_empty]⟩
  have hΦ_int_Sτ : ∀ τ : GPerm, IntegrableOn Φ (Sτ τ) volume := fun τ ↦
    hint_box.mono_set (hSτ_sub τ)
  let mkEquiv : GPerm → (∀ b, Fin (len b) → ℝ) ≃ᵐ (∀ b, Fin (len b) → ℝ) := fun τ ↦
    { toFun := act τ, invFun := act τ⁻¹
      left_inv := fun t ↦ by ext b j; exact congrArg (t b) ((τ b).apply_symm_apply j)
      right_inv := fun t ↦ by ext b j; exact congrArg (t b) ((τ b).symm_apply_apply j)
      measurable_toFun := (measurePreserving_permBlock τ).measurable
      measurable_invFun := (measurePreserving_permBlock τ⁻¹).measurable }
  have hterm_eq : ∀ τ : GPerm, (∫ t in Sτ τ, Φ t) = ∫ s in S, Φ (act τ⁻¹ s) := fun τ ↦ by
    have hmp := (measurePreserving_permBlock τ).setIntegral_preimage_emb
      (mkEquiv τ).measurableEmbedding (fun s ↦ Φ (act τ⁻¹ s)) S
    have hcomp : (fun t ↦ Φ (act τ⁻¹ (act τ t))) = Φ := by
      ext t; congr 1; ext b j; exact congrArg (t b) ((τ b).apply_symm_apply j)
    change (∫ t in Sτ τ, Φ t) = ∫ s in S, Φ (act τ⁻¹ s)
    rw [← hmp]; exact setIntegral_congr_fun (hSτ_meas τ) fun t _ ↦ (congrFun hcomp t).symm
  have hint_inv : ∀ τ : GPerm, IntegrableOn (fun s ↦ Φ (act τ s)) S volume := fun τ ↦ by
    have hmp_res := (measurePreserving_permBlock τ⁻¹).restrict_preimage_emb
      (mkEquiv τ⁻¹).measurableEmbedding S
    have hint' : Integrable ((fun s ↦ Φ (act τ s)) ∘ mkEquiv τ⁻¹) (volume.restrict (Sτ τ⁻¹)) := by
      have hcomp : ((fun s ↦ Φ (act τ s)) ∘ mkEquiv τ⁻¹) = Φ := by
        ext t; exact congrArg Φ (by funext b j; exact congrArg (t b) ((τ b).symm_apply_apply j))
      rw [hcomp]; exact hΦ_int_Sτ τ⁻¹
    exact (hmp_res.integrable_comp_emb (mkEquiv τ⁻¹).measurableEmbedding).mp hint'
  have huniv : (⋃ τ : GPerm, Sτ τ) = ⋃ τ ∈ (Finset.univ : Finset GPerm), Sτ τ := by ext t; simp
  rw [hW_box, setIntegral_congr_set hBox_ae, huniv,
    MeasureTheory.integral_biUnion_finset Finset.univ (fun τ _ ↦ hSτ_meas τ)
      (fun τ₁ _ τ₂ _ hne ↦ hSτ_disj hne) fun τ _ ↦ hΦ_int_Sτ τ]
  simp_rw [hterm_eq]
  have hsum_inv : (∑ τ : GPerm, ∫ s in S, Φ (act τ⁻¹ s)) = ∑ τ : GPerm, ∫ s in S, Φ (act τ s) :=
    Fintype.sum_equiv (Equiv.inv GPerm) _ _ fun _ ↦ rfl
  rw [hsum_inv, integral_finset_sum_fun Finset.univ fun τ _ ↦ hint_inv τ]
  refine setIntegral_congr_fun hS_meas fun s _ ↦ ?_
  have hblockPerm : ∀ τ : GPerm, ∃ pPerm : Equiv.Perm (Fin N),
      blockFlatten (act τ s) = (blockFlatten s) ∘ pPerm ∧
      Equiv.Perm.sign pPerm = ∏ b : Fin B, Equiv.Perm.sign (τ b) := fun τ ↦ by
    let pPerm : Equiv.Perm (Fin N) :=
      finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight τ).trans finSigmaFinEquiv)
    refine ⟨pPerm, ?_, ?_⟩
    · ext q; dsimp only [Function.comp_apply, pPerm, act]
      rw [blockFlatten_apply, blockFlatten_apply, Equiv.trans_apply, Equiv.trans_apply,
        Equiv.sigmaCongrRight_apply, Equiv.symm_apply_apply]
    · have hp : pPerm = finSigmaFinEquiv.permCongr (Equiv.sigmaCongrRight τ) := by ext q; rfl
      rw [hp, Equiv.Perm.sign_permCongr, sign_sigmaCongrRight]
  have hterm_s : ∀ τ : GPerm, Φ (act τ s) =
      (∏ b : Fin B, ((Equiv.Perm.sign (τ b) : ℤ) : ℝ) *
        (∏ j : Fin (len b), f b j (s b (τ b j)))) * discreteWronskian g (blockFlatten s) :=
    fun τ ↦ by
      obtain ⟨pPerm, hπ_comp, hπ_sign⟩ := hblockPerm τ
      simp only [Φ]; rw [hπ_comp, discreteWronskian_nodes_comp_perm, hπ_sign]
      simp only [act, Units.coe_prod, Int.cast_prod, Finset.prod_mul_distrib]; ring
  simp_rw [hterm_s, ← Finset.sum_mul]; congr 1
  rw [← Fintype.prod_sum (fun b (σ : Equiv.Perm (Fin (len b))) ↦
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin (len b), f b j (s b (σ j)))]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [discreteWronskian_def, Matrix.det_apply']; simp only [discreteWronskianMatrix_apply]

end BlockwiseAndreief

/-! ### 3. General Multi-Interval Kernel ECT Criterion -/

section KernelECT

private def truncLen {B : ℕ} (len : Fin B → ℕ) (k : ℕ) (b : Fin B) : ℕ :=
  min (len b) (k - ∑ i : Fin b, len (Fin.castLE b.isLt.le i))

private lemma sum_truncLen : ∀ {B : ℕ} (len : Fin B → ℕ) (k : ℕ),
    k ≤ ∑ b, len b → ∑ b, truncLen len k b = k
  | 0, _, _, hk => by simp only [Finset.univ_eq_empty, Finset.sum_empty] at hk ⊢; omega
  | B + 1, len, k, hk => by
    rw [Fin.sum_univ_succ] at hk ⊢
    have h0 : truncLen len k 0 = min (len 0) k := by
      dsimp only [truncLen]
      rw [Finset.sum_eq_zero (fun i _ ↦ absurd i.isLt (Nat.not_lt_zero _)), Nat.sub_zero]
    have hs : ∀ i : Fin B, truncLen len k i.succ =
        truncLen (fun j ↦ len j.succ) (k - len 0) i := fun i ↦ by
      simp only [truncLen]
      have hpref : (∑ j : Fin i.succ, len (Fin.castLE i.succ.isLt.le j)) =
          len 0 + ∑ j : Fin i, len (Fin.castLE i.isLt.le j).succ := by
        dsimp only [Fin.val_succ]; rw [Fin.sum_univ_succ]; congr 1
      rw [hpref, Nat.sub_add_eq]
    simp_rw [hs]; rw [h0, sum_truncLen (fun j ↦ len j.succ) (k - len 0) (by omega)]; omega

private lemma finSigmaFinEquiv_truncLen_val {B : ℕ} (len : Fin B → ℕ) (k : ℕ)
    (b : Fin B) (j : Fin (truncLen len k b)) :
    (finSigmaFinEquiv (n := truncLen len k) ⟨b, j⟩ : ℕ) =
      (finSigmaFinEquiv (n := len) ⟨b, ⟨j.val, lt_of_lt_of_le j.isLt (min_le_left _ _)⟩⟩ : ℕ) := by
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt : ∑ r : Fin b, len (Fin.castLE b.isLt.le r) < k := by
    have hj := lt_of_lt_of_le j.isLt (min_le_right _ _); omega
  have hi := block_prefix_add_le_of_lt len (b₁ := Fin.castLE b.isLt.le i) (b₂ := b) i.isLt
  exact min_eq_left (by omega)

private lemma smoothWronskian_finCongr {m n : ℕ} (h : m = n) (u : Fin m → ℝ → ℝ) (y : ℝ) :
    smoothWronskian (fun i : Fin n ↦ u (Fin.cast h.symm i)) y = smoothWronskian u y := by
  let e : Fin n ≃ Fin m := finCongr h.symm
  rw [smoothWronskian_def, smoothWronskian_def]
  have hmat : smoothWronskianMatrix (fun i : Fin n ↦ u (e i)) y =
      (smoothWronskianMatrix u y).submatrix e e := by
    ext i j; simp only [smoothWronskianMatrix_apply, Matrix.submatrix_apply]; rfl
  change (smoothWronskianMatrix (fun i : Fin n ↦ u (e i)) y).det = (smoothWronskianMatrix u y).det
  rw [hmat, Matrix.det_submatrix_equiv_self e]

private lemma continuousOn_finset_prod' {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {K : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) K) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_discreteWronskian {n : ℕ} {X : Type*} [TopologicalSpace X]
    {u : Fin n → ℝ → ℝ} {φ : X → Fin n → ℝ} {K : Set X}
    (hu : ∀ i j, ContinuousOn (fun x ↦ u j (φ x i)) K) :
    ContinuousOn (fun x ↦ discreteWronskian u (φ x)) K := by
  simp_rw [discreteWronskian_def, Matrix.det_apply', discreteWronskianMatrix_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ContinuousOn (fun x ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, u i (φ x (σ i))) K :=
    fun σ ↦ continuousOn_const.mul (continuousOn_finset_prod' Finset.univ fun i _ ↦ hu (σ i) i)
  fun_prop

/-- **General multi-interval kernel ECT criterion**: if every block basis `f b` is continuous on
`Icc (a b) (c b)` and has nonvanishing discrete Wronskians on `Ioo (a b) (c b)`, the blocks are
ordered (`b₁ < b₂ → c b₁ ≤ a b₂`) inside a preconnected set `E₀ ⊆ E'`, `Function.uncurry G` is
`C^(∑ b, len b - 1)` on open `E' ×ˢ U`, and `r ↦ iteratedDeriv r.1 (G ·) y` has nonvanishing
discrete Wronskians on `E₀` for every `y ∈ U`, then `kernelIntegralFamily a c len f G` has
nonvanishing leading principal smooth Wronskians on `U`. -/
theorem hasNonvanishingWronskiansOn_kernelIntegralFamily {B : ℕ} {a c : Fin B → ℝ}
    (hab : ∀ b, a b < c b) (hord : ∀ b₁ b₂ : Fin B, b₁ < b₂ → c b₁ ≤ a b₂)
    (len : Fin B → ℕ) {E' E₀ U : Set ℝ} (hE' : IsOpen E') (hU : IsOpen U)
    (hE₀_pre : IsPreconnected E₀) (hE₀_sub : E₀ ⊆ E')
    (hsub_E₀ : ∀ b, Ioo (a b) (c b) ⊆ E₀) (hsub_E' : ∀ b, Icc (a b) (c b) ⊆ E')
    {f : ∀ b, Fin (len b) → ℝ → ℝ} (hf_cont : ∀ b j, ContinuousOn (f b j) (Icc (a b) (c b)))
    (hf_ndw : ∀ b, HasNonvanishingDiscreteWronskiansOn (f b) (Ioo (a b) (c b)))
    {G : ℝ → ℝ → ℝ} (hG : ContDiffOn ℝ (∑ b, len b - 1) (Function.uncurry G) (E' ×ˢ U))
    (hG_ndw : ∀ y ∈ U, HasNonvanishingDiscreteWronskiansOn
      (fun (r : Fin (∑ b, len b)) (s : ℝ) ↦ iteratedDeriv r.val (G s) y) E₀) :
    HasNonvanishingWronskiansOn (kernelIntegralFamily a c len f G) U := by
  refine ⟨fun q y hy ↦ ?_, fun k hk y hy ↦ ?_⟩
  · let p := finSigmaFinEquiv.symm q
    have hcd := contDiffOn_intervalIntegral_mul_kernel (hab p.1).le hE' hU (hsub_E' p.1)
      ((hf_cont p.1 p.2).intervalIntegrable_of_Icc (hab p.1).le) hG
    exact (hcd y hy).contDiffAt (hU.mem_nhds hy)
  · rcases Nat.eq_zero_or_pos k with rfl | _
    · rw [smoothWronskian_zero]; exact one_ne_zero
    · let len' := truncLen len k
      have hsum : ∑ b, len' b = k := sum_truncLen len k hk
      let f' : ∀ b, Fin (len' b) → ℝ → ℝ :=
        fun b j ↦ f b ⟨j.val, lt_of_lt_of_le j.isLt (min_le_left _ _)⟩
      have hpref_eq : (fun i : Fin k ↦ kernelIntegralFamily a c len f G
            ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
          fun i : Fin k ↦ kernelIntegralFamily a c len' f' G (Fin.cast hsum.symm i) := by
        ext i y'
        let p' := finSigmaFinEquiv.symm (Fin.cast hsum.symm i)
        let p_orig : (b : Fin B) × Fin (len b) :=
          ⟨p'.1, ⟨p'.2.val, lt_of_lt_of_le p'.2.isLt (min_le_left _ _)⟩⟩
        have hsym : finSigmaFinEquiv.symm ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = p_orig :=
          finSigmaFinEquiv.symm_apply_eq.mpr (Fin.ext (by
            rw [← finSigmaFinEquiv_truncLen_val len k p'.1 p'.2,
              Equiv.apply_symm_apply]; rfl)).symm
        rw [kernelIntegralFamily_apply, hsym, kernelIntegralFamily_apply]
      have hG' : ContDiffOn ℝ (∑ b, len' b - 1) (Function.uncurry G) (E' ×ˢ U) :=
        hG.of_le (Nat.cast_le.mpr (hsum ▸ Nat.sub_le_sub_right hk 1))
      rw [hpref_eq, smoothWronskian_finCongr hsum,
        smoothWronskian_kernelIntegralFamily_eq_simplex (fun b ↦ (hab b).le) len' hE' hU hsub_E'
          (fun b j ↦ (hf_cont b _).intervalIntegrable_of_Icc (hab b).le) hG' hy]
      let g_k : Fin (∑ b, len' b) → ℝ → ℝ := fun r s ↦ iteratedDeriv r.val (G s) y
      let S : Set (∀ b, Fin (len' b) → ℝ) := blockProductSimplex a c len'
      let H : (∀ b, Fin (len' b) → ℝ) → ℝ := fun t ↦
        (∏ b : Fin B, discreteWronskian (f' b) (t b)) * discreteWronskian g_k (blockFlatten t)
      choose σf _ hσf_pos using fun b ↦ discreteWronskian_constant_sign_of_continuous
        isPreconnected_Ioo (fun j ↦ (hf_cont b _).mono Ioo_subset_Icc_self)
        (fun u hu hum ↦ (hasNonvanishingDiscreteWronskiansOn_iff.mp (hf_ndw b))
          (len' b) (min_le_left _ _) u hu hum)
      have hg_cont : ∀ r : Fin (∑ b, len' b), ContinuousOn (g_k r) E' := fun r ↦
        (contDiffOn_iteratedDeriv_kernel (by omega) hE' hU hG).continuousOn.comp
          (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hy, hs⟩
      obtain ⟨σG, _, hσG_pos⟩ := discreteWronskian_constant_sign_of_continuous hE₀_pre
        (fun r ↦ (hg_cont r).mono hE₀_sub) fun u hu hum ↦
          (hasNonvanishingDiscreteWronskiansOn_iff.mp (hG_ndw y hy))
            (∑ b, len' b) (hsum ▸ hk) u hu hum
      let σ : ℝ := (∏ b : Fin B, σf b) * σG
      have hσH_pos : ∀ t ∈ S, 0 < σ * H t := fun t ht ↦ by
        have hprod_pos : 0 < ∏ b : Fin B, σf b * discreteWronskian (f' b) (t b) :=
          Finset.prod_pos fun b _ ↦ hσf_pos b (t b) (ht b).2 (ht b).1
        have hG_pos : 0 < σG * discreteWronskian g_k (blockFlatten t) :=
          hσG_pos (blockFlatten t) (fun q ↦ by
            rw [blockFlatten_apply]; exact hsub_E₀ _ ((ht _).2 _))
            (strictMono_blockFlatten hord ht)
        have hfact : σ * H t = (∏ b : Fin B, σf b * discreteWronskian (f' b) (t b)) *
            (σG * discreteWronskian g_k (blockFlatten t)) := by
          dsimp only [σ, H]; rw [Finset.prod_mul_distrib]; ring
        rw [hfact]; exact mul_pos hprod_pos hG_pos
      let K_box : Set (∀ b, Fin (len' b) → ℝ) :=
        Set.univ.pi fun b ↦ Set.univ.pi fun _ : Fin (len' b) ↦ Icc (a b) (c b)
      have hH_cont : ContinuousOn H K_box := by
        refine (continuousOn_finset_prod' Finset.univ fun b _ ↦ ?_).mul ?_
        · exact continuousOn_discreteWronskian (X := ∀ b', Fin (len' b') → ℝ) (u := f' b)
            (φ := fun t ↦ t b) fun i _ ↦ (hf_cont b _).comp
              ((continuous_apply i).comp (continuous_apply b)).continuousOn
              fun t ht ↦ ht b trivial i trivial
        · refine continuousOn_discreteWronskian (X := ∀ b', Fin (len' b') → ℝ) (u := g_k)
            (φ := blockFlatten) fun q r ↦ ?_
          simp_rw [blockFlatten_apply]
          exact (hg_cont r).comp ((continuous_apply (finSigmaFinEquiv.symm q).2).comp
            (continuous_apply (finSigmaFinEquiv.symm q).1)).continuousOn
            fun t ht ↦ hsub_E' _ (ht _ trivial _ trivial)
      have hσH_int : IntegrableOn (fun t ↦ σ * H t) S volume :=
        ((hH_cont.integrableOn_compact
          (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
          fun t ht b _ j _ ↦ Ioo_subset_Icc_self ((ht b).2 j)).const_mul σ
      have hint_pos : 0 < ∫ t in S, σ * H t :=
        (setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem (isOpen_blockProductSimplex a c len').measurableSet
            fun t ht ↦ (hσH_pos t ht).le) hσH_int).mpr (by
          rw [Set.inter_eq_right.mpr fun t ht ↦ (hσH_pos t ht).ne']
          exact volume_blockProductSimplex_pos hab len')
      have hmul : σ * ∫ t in S, H t = ∫ t in S, σ * H t := (integral_const_mul σ H).symm
      rw [← hmul] at hint_pos; exact right_ne_zero_of_mul hint_pos.ne'

/-- Under the hypotheses of `hasNonvanishingWronskiansOn_kernelIntegralFamily`, if `U` is convex,
then `kernelIntegralFamily a c len f G` is a CT-system on `U`. -/
theorem isCTSystemOn_kernelIntegralFamily {B : ℕ} {a c : Fin B → ℝ} (hab : ∀ b, a b < c b)
    (hord : ∀ b₁ b₂ : Fin B, b₁ < b₂ → c b₁ ≤ a b₂) (len : Fin B → ℕ) {E' E₀ U : Set ℝ}
    (hE' : IsOpen E') (hU : IsOpen U) (hU_cvx : Convex ℝ U) (hE₀_pre : IsPreconnected E₀)
    (hE₀_sub : E₀ ⊆ E') (hsub_E₀ : ∀ b, Ioo (a b) (c b) ⊆ E₀)
    (hsub_E' : ∀ b, Icc (a b) (c b) ⊆ E')
    {f : ∀ b, Fin (len b) → ℝ → ℝ} (hf_cont : ∀ b j, ContinuousOn (f b j) (Icc (a b) (c b)))
    (hf_ndw : ∀ b, HasNonvanishingDiscreteWronskiansOn (f b) (Ioo (a b) (c b))) {G : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ (∑ b, len b - 1) (Function.uncurry G) (E' ×ˢ U))
    (hG_ndw : ∀ y ∈ U, HasNonvanishingDiscreteWronskiansOn
      (fun (r : Fin (∑ b, len b)) (s : ℝ) ↦ iteratedDeriv r.val (G s) y) E₀) :
    IsCTSystemOn (kernelIntegralFamily a c len f G) U :=
  (hasNonvanishingWronskiansOn_kernelIntegralFamily hab hord len hE' hU hE₀_pre hE₀_sub hsub_E₀
    hsub_E' hf_cont hf_ndw hG hG_ndw).isCTSystemOn_of_convex hU hU_cvx

/-- Under the hypotheses of `hasNonvanishingWronskiansOn_kernelIntegralFamily`, if `U` is convex,
then `kernelIntegralFamily a c len f G` has nonvanishing discrete Wronskians on `U`. -/
theorem hasNonvanishingDiscreteWronskiansOn_kernelIntegralFamily {B : ℕ} {a c : Fin B → ℝ}
    (hab : ∀ b, a b < c b) (hord : ∀ b₁ b₂ : Fin B, b₁ < b₂ → c b₁ ≤ a b₂) (len : Fin B → ℕ)
    {E' E₀ U : Set ℝ} (hE' : IsOpen E') (hU : IsOpen U) (hU_cvx : Convex ℝ U)
    (hE₀_pre : IsPreconnected E₀) (hE₀_sub : E₀ ⊆ E') (hsub_E₀ : ∀ b, Ioo (a b) (c b) ⊆ E₀)
    (hsub_E' : ∀ b, Icc (a b) (c b) ⊆ E') {f : ∀ b, Fin (len b) → ℝ → ℝ}
    (hf_cont : ∀ b j, ContinuousOn (f b j) (Icc (a b) (c b)))
    (hf_ndw : ∀ b, HasNonvanishingDiscreteWronskiansOn (f b) (Ioo (a b) (c b))) {G : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ (∑ b, len b - 1) (Function.uncurry G) (E' ×ˢ U))
    (hG_ndw : ∀ y ∈ U, HasNonvanishingDiscreteWronskiansOn
      (fun (r : Fin (∑ b, len b)) (s : ℝ) ↦ iteratedDeriv r.val (G s) y) E₀) :
    HasNonvanishingDiscreteWronskiansOn (kernelIntegralFamily a c len f G) U :=
  (hasNonvanishingWronskiansOn_kernelIntegralFamily hab hord len hE' hU hE₀_pre hE₀_sub hsub_E₀
    hsub_E' hf_cont hf_ndw hG hG_ndw).hasNonvanishingDiscreteWronskiansOn_of_convex hU hU_cvx

/-- Every nontrivial linear combination of `kernelIntegralFamily a c len f G` has strictly fewer
than `∑ b, len b` distinct zeros in each connected component of the open parameter set `U`. -/
theorem card_zeros_lt_kernelIntegralFamily_connectedComponentIn {B : ℕ} {a c : Fin B → ℝ}
    (hab : ∀ b, a b < c b) (hord : ∀ b₁ b₂ : Fin B, b₁ < b₂ → c b₁ ≤ a b₂) (len : Fin B → ℕ)
    {E' E₀ U : Set ℝ} (hE' : IsOpen E') (hU : IsOpen U) (hE₀_pre : IsPreconnected E₀)
    (hE₀_sub : E₀ ⊆ E') (hsub_E₀ : ∀ b, Ioo (a b) (c b) ⊆ E₀)
    (hsub_E' : ∀ b, Icc (a b) (c b) ⊆ E')
    {f : ∀ b, Fin (len b) → ℝ → ℝ} (hf_cont : ∀ b j, ContinuousOn (f b j) (Icc (a b) (c b)))
    (hf_ndw : ∀ b, HasNonvanishingDiscreteWronskiansOn (f b) (Ioo (a b) (c b))) {G : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ (∑ b, len b - 1) (Function.uncurry G) (E' ×ˢ U))
    (hG_ndw : ∀ y ∈ U, HasNonvanishingDiscreteWronskiansOn
      (fun (r : Fin (∑ b, len b)) (s : ℝ) ↦ iteratedDeriv r.val (G s) y) E₀)
    {y₀ : ℝ} {d : Fin (∑ b, len b) → ℝ} (hd : d ≠ 0) {Z : Finset ℝ}
    (hZ : ↑Z ⊆ connectedComponentIn U y₀)
    (hzero : ∀ y ∈ Z, ∑ q, d q * kernelIntegralFamily a c len f G q y = 0) :
    Z.card < ∑ b, len b := by
  have hnw := (hasNonvanishingWronskiansOn_kernelIntegralFamily hab hord len hE' hU hE₀_pre
    hE₀_sub hsub_E₀ hsub_E' hf_cont hf_ndw hG hG_ndw).mono (connectedComponentIn_subset U y₀)
  exact (isTSystemOn_iff.mp (hnw.isCTSystemOn_of_convex hU.connectedComponentIn
    (Real.convex_iff_isPreconnected.mpr isPreconnected_connectedComponentIn)).isTSystemOn)
    d hd Z hZ hzero

end KernelECT

/-! ### 4. Power-Affine Vandermonde Kernel Theorem -/

section PowerAffineVandermonde

private lemma contDiffAt_abs_rpow_const {x β : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (fun z : ℝ ↦ |z| ^ β) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · refine ((Real.contDiffAt_rpow_const_of_ne (p := β) (neg_ne_zero.mpr hx)).comp x
      contDiff_neg.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hneg] with z hz; rw [abs_of_neg hz]; rfl
  · refine (Real.contDiffAt_rpow_const_of_ne (p := β) hx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hpos] with z hz; rw [abs_of_pos hz]

/-- Smoothness of power-affine kernels `G t y = |A t + y * B t| ^ β` on `E' ×ˢ U` when `A, B`
are `C^K` on `E'` and `A t + y * B t ≠ 0` on `E' ×ˢ U`. -/
theorem contDiffOn_rpow_affine {K : ℕ} {A B : ℝ → ℝ} {E' U : Set ℝ}
    (hA : ContDiffOn ℝ K A E') (hB : ContDiffOn ℝ K B E')
    (hAB : ∀ t ∈ E', ∀ y ∈ U, A t + y * B t ≠ 0) (β : ℝ) :
    ContDiffOn ℝ K (Function.uncurry fun t y ↦ |A t + y * B t| ^ β) (E' ×ˢ U) := by
  have hL : ContDiffOn ℝ K (fun p : ℝ × ℝ ↦ A p.1 + p.2 * B p.1) (E' ×ˢ U) :=
    (hA.comp (contDiff_fst (E := ℝ) (F := ℝ)).contDiffOn (s := E' ×ˢ U) fun _ hp ↦ hp.1).add
      (((contDiff_snd (E := ℝ) (F := ℝ)).contDiffOn (s := E' ×ˢ U)).mul
        (hB.comp (contDiff_fst (E := ℝ) (F := ℝ)).contDiffOn (s := E' ×ˢ U) fun _ hp ↦ hp.1))
  have hpow : ContDiffOn ℝ (⊤ : ℕ∞ω) (fun z : ℝ ↦ |z| ^ β) {0}ᶜ := fun z hz ↦
    (contDiffAt_abs_rpow_const hz).contDiffWithinAt
  exact (hpow.of_le le_top).comp hL fun p hp ↦ hAB p.1 hp.1 p.2 hp.2

private lemma hasDerivAt_abs_rpow_affine_const {a b β y : ℝ} (h : a + y * b ≠ 0) :
    HasDerivAt (fun z ↦ |a + z * b| ^ β) (β * |a + y * b| ^ β * (b / (a + y * b))) y := by
  have hcont : Continuous fun z ↦ a + z * b :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hlin : HasDerivAt (fun z ↦ a + z * b) b y := by
    simpa using ((hasDerivAt_id y).mul_const b).const_add a
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have hev : (fun z ↦ |a + z * b| ^ β) =ᶠ[𝓝 y] fun z ↦ (-(a + z * b)) ^ β := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg)] with z hz
      rw [abs_of_neg hz]
    refine ((hlin.neg.rpow_const (Or.inl (neg_pos.mpr hneg).ne')).congr_of_eventuallyEq
      hev).congr_deriv ?_
    dsimp only [Pi.neg_apply]; rw [abs_of_neg hneg, Real.rpow_sub_one (neg_pos.mpr hneg).ne']
    have hne : a + y * b ≠ 0 := hneg.ne; field_simp
  · have hev : (fun z ↦ |a + z * b| ^ β) =ᶠ[𝓝 y] fun z ↦ (a + z * b) ^ β := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)] with z hz
      rw [abs_of_pos hz]
    refine ((hlin.rpow_const (Or.inl hpos.ne')).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hpos, Real.rpow_sub_one hpos.ne']; field_simp

private lemma hasDerivAt_div_affine_pow (a b : ℝ) {y : ℝ} (h : a + y * b ≠ 0) (j : ℕ) :
    HasDerivAt (fun z ↦ (b / (a + z * b)) ^ j) (-(j : ℝ) * (b / (a + y * b)) ^ (j + 1)) y := by
  have hlin : HasDerivAt (fun z ↦ a + z * b) b y := by
    simpa using ((hasDerivAt_id y).mul_const b).const_add a
  have hdiv : HasDerivAt (fun z ↦ b / (a + z * b)) (-(b / (a + y * b)) ^ 2) y :=
    ((hasDerivAt_const y b).div hlin h).congr_deriv (by field_simp; ring)
  refine (HasDerivAt.pow hdiv j).congr_deriv ?_
  cases j with
  | zero => simp
  | succ m => simp only [Nat.cast_succ, Nat.add_sub_cancel]; ring

private lemma iteratedDeriv_rpow_affine_const : ∀ (j : ℕ) {a b β y : ℝ}, a + y * b ≠ 0 →
    iteratedDeriv j (fun y' ↦ |a + y' * b| ^ β) y =
      (∏ m ∈ Finset.range j, (β - m)) * |a + y * b| ^ β * (b / (a + y * b)) ^ j
  | 0, _, _, _, _, _ => by simp
  | j + 1, a, b, β, y, h => by
    have hcont : Continuous fun z ↦ a + z * b :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hev : iteratedDeriv j (fun y' ↦ |a + y' * b| ^ β) =ᶠ[𝓝 y]
        fun z ↦ (∏ m ∈ Finset.range j, (β - m)) * |a + z * b| ^ β * (b / (a + z * b)) ^ j := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds h)] with z hz
      exact iteratedDeriv_rpow_affine_const j hz
    have hmul : HasDerivAt
        (fun z ↦ (∏ m ∈ Finset.range j, (β - m)) * (|a + z * b| ^ β * (b / (a + z * b)) ^ j))
        ((∏ m ∈ Finset.range j, (β - m)) * ((β - j) * |a + y * b| ^ β *
          (b / (a + y * b)) ^ (j + 1))) y :=
      (((hasDerivAt_abs_rpow_affine_const h).mul
        (hasDerivAt_div_affine_pow a b h j)).const_mul _).congr_deriv (by ring)
    have hmul' : HasDerivAt
        (fun z ↦ (∏ m ∈ Finset.range j, (β - m)) * |a + z * b| ^ β * (b / (a + z * b)) ^ j)
        ((∏ m ∈ Finset.range (j + 1), (β - m)) * |a + y * b| ^ β *
          (b / (a + y * b)) ^ (j + 1)) y :=
      (hmul.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring)).congr_deriv
        (by rw [Finset.prod_range_succ]; ring)
    rw [iteratedDeriv_succ, hev.deriv_eq, hmul'.deriv]

/-- Explicit closed form for the `j`-th `y`-derivative of `|A t + y * B t| ^ β`. -/
theorem iteratedDeriv_rpow_affine (j : ℕ) {A B : ℝ → ℝ} {t β y : ℝ}
    (h : A t + y * B t ≠ 0) :
    iteratedDeriv j (fun y' ↦ |A t + y' * B t| ^ β) y =
      (∏ m ∈ Finset.range j, (β - m)) * |A t + y * B t| ^ β * (B t / (A t + y * B t)) ^ j :=
  iteratedDeriv_rpow_affine_const j h

/-- **Power-affine Vandermonde discrete-Wronskian theorem**: if `β ∉ {0, ..., K - 1}`,
`A t + y * B t ≠ 0` on `E₀`, and `A t₁ * B t₂ - A t₂ * B t₁ ≠ 0` for all `t₁ < t₂` in `E₀`,
then `(r ↦ iteratedDeriv r.1 (fun y' ↦ |A · + y' * B ·| ^ β) y)` has nonvanishing discrete
Wronskians on `E₀`. -/
theorem hasNonvanishingDiscreteWronskiansOn_rpow_affine {K : ℕ} {A B : ℝ → ℝ} {E₀ : Set ℝ}
    {β y : ℝ} (hβ : ∀ j : ℕ, j < K → β ≠ j) (hAB : ∀ t ∈ E₀, A t + y * B t ≠ 0)
    (hdet : ∀ t₁ ∈ E₀, ∀ t₂ ∈ E₀, t₁ < t₂ → A t₁ * B t₂ - A t₂ * B t₁ ≠ 0) :
    HasNonvanishingDiscreteWronskiansOn
      (fun (r : Fin K) (s : ℝ) ↦ iteratedDeriv r.val (fun y' ↦ |A s + y' * B s| ^ β) y) E₀ := by
  rw [hasNonvanishingDiscreteWronskiansOn_iff]; intro k hk t ht htm
  let c : Fin k → ℝ := fun r ↦ ∏ m ∈ Finset.range r.val, (β - m)
  let w : ℝ → ℝ := fun s ↦ |A s + y * B s| ^ β
  let g : Fin k → ℝ → ℝ := fun r s ↦ (B s / (A s + y * B s)) ^ r.val
  let v : Fin k → ℝ := fun i ↦ B (t i) / (A (t i) + y * B (t i))
  have hmat : discreteWronskianMatrix
        (fun i : Fin k ↦ fun s ↦ iteratedDeriv i.val (fun y' ↦ |A s + y' * B s| ^ β) y) t =
      discreteWronskianMatrix (fun r s ↦ c r * (w s * g r s)) t := by
    ext a r
    simp only [discreteWronskianMatrix_apply, iteratedDeriv_rpow_affine r.val (hAB (t a) (ht a)),
      c, w, g]; ring
  rw [discreteWronskian_def, hmat, ← discreteWronskian_def, discreteWronskian_mul_const,
    discreteWronskian_mul_weight, discreteWronskian_def]
  have hvan : discreteWronskianMatrix g t = Matrix.vandermonde v := by
    ext a r; simp only [discreteWronskianMatrix_apply, Matrix.vandermonde_apply, g, v]
  rw [hvan, Matrix.det_vandermonde]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
  · exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ Finset.prod_ne_zero_iff.mpr fun m hm ↦
      sub_ne_zero.mpr (hβ m (by have := Finset.mem_range.mp hm; omega))
  · exact Finset.prod_ne_zero_iff.mpr fun a _ ↦
      (Real.rpow_pos_of_pos (abs_pos.mpr (hAB (t a) (ht a))) β).ne'
  · refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have h1 := hAB (t i) (ht i); have h2 := hAB (t j) (ht j)
    have hdiff : v j - v i = (A (t i) * B (t j) - A (t j) * B (t i)) /
        ((A (t j) + y * B (t j)) * (A (t i) + y * B (t i))) := by
      dsimp only [v]; rw [div_sub_div _ _ h2 h1, div_eq_div_iff (mul_ne_zero h2 h1)
        (mul_ne_zero h2 h1)]; ring
    rw [hdiff]
    exact div_ne_zero (hdet (t i) (ht i) (t j) (ht j) (htm hij)) (mul_ne_zero h2 h1)

/-- If two tuples of functions agree pointwise on an open set `U`, then
`HasNonvanishingWronskiansOn` transfers between them on `U`. -/
theorem HasNonvanishingWronskiansOn.congr_of_isOpen {n : ℕ} {u v : Fin n → ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hu : HasNonvanishingWronskiansOn u U)
    (huv : ∀ i, ∀ y ∈ U, u i y = v i y) : HasNonvanishingWronskiansOn v U := by
  have hev : ∀ i (y : ℝ), y ∈ U → v i =ᶠ[𝓝 y] u i := fun i y hy ↦ by
    filter_upwards [hU.mem_nhds hy] with y' hy'; exact (huv i y' hy').symm
  refine ⟨fun i y hy ↦ (hu.1 i y hy).congr_of_eventuallyEq (hev i y hy), fun k hk y hy ↦ ?_⟩
  have hmat : smoothWronskianMatrix (fun i : Fin k ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) y =
      smoothWronskianMatrix (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) y := by
    ext r i; simp only [smoothWronskianMatrix_apply]
    exact (hev ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ y hy).iteratedDeriv_eq r.val
  rw [smoothWronskian_def, hmat, ← smoothWronskian_def]; exact hu.2 k hk y hy

/-- **Power-affine multi-interval kernel ECT criterion** (for `|A t + y * B t| ^ β`). -/
theorem hasNonvanishingWronskiansOn_powerAffineKernelIntegral {B_num : ℕ} {a c : Fin B_num → ℝ}
    (hab : ∀ b, a b < c b) (hord : ∀ b₁ b₂ : Fin B_num, b₁ < b₂ → c b₁ ≤ a b₂)
    (len : Fin B_num → ℕ) {E' E₀ U : Set ℝ} (hE' : IsOpen E') (hU : IsOpen U)
    (hE₀_pre : IsPreconnected E₀) (hE₀_sub : E₀ ⊆ E') (hsub_E₀ : ∀ b, Ioo (a b) (c b) ⊆ E₀)
    (hsub_E' : ∀ b, Icc (a b) (c b) ⊆ E') {f : ∀ b, Fin (len b) → ℝ → ℝ}
    (hf_cont : ∀ b j, ContinuousOn (f b j) (Icc (a b) (c b)))
    (hf_ndw : ∀ b, HasNonvanishingDiscreteWronskiansOn (f b) (Ioo (a b) (c b)))
    {A B : ℝ → ℝ} (hA : ContDiffOn ℝ (∑ b, len b - 1) A E')
    (hB : ContDiffOn ℝ (∑ b, len b - 1) B E') {β : ℝ} (hβ : ∀ j : ℕ, j < ∑ b, len b → β ≠ j)
    (hAB : ∀ t ∈ E', ∀ y ∈ U, A t + y * B t ≠ 0)
    (hdet : ∀ t₁ ∈ E₀, ∀ t₂ ∈ E₀, t₁ < t₂ → A t₁ * B t₂ - A t₂ * B t₁ ≠ 0) :
    HasNonvanishingWronskiansOn
      (kernelIntegralFamily a c len f fun t y ↦ |A t + y * B t| ^ β) U :=
  hasNonvanishingWronskiansOn_kernelIntegralFamily hab hord len hE' hU hE₀_pre hE₀_sub hsub_E₀
    hsub_E' hf_cont hf_ndw (contDiffOn_rpow_affine hA hB hAB β) fun y hy ↦
      hasNonvanishingDiscreteWronskiansOn_rpow_affine hβ (fun t ht ↦ hAB t (hE₀_sub ht) y hy) hdet

/-- **Power-affine multi-interval kernel ECT criterion** on positive regions
(`(A t + y * B t) ^ β` when `0 < A t + y * B t`). -/
theorem hasNonvanishingWronskiansOn_powerAffineKernelIntegral_pos {B_num : ℕ}
    {a c : Fin B_num → ℝ} (hab : ∀ b, a b < c b)
    (hord : ∀ b₁ b₂ : Fin B_num, b₁ < b₂ → c b₁ ≤ a b₂) (len : Fin B_num → ℕ)
    {E' E₀ U : Set ℝ} (hE' : IsOpen E') (hU : IsOpen U) (hE₀_pre : IsPreconnected E₀)
    (hE₀_sub : E₀ ⊆ E') (hsub_E₀ : ∀ b, Ioo (a b) (c b) ⊆ E₀)
    (hsub_E' : ∀ b, Icc (a b) (c b) ⊆ E') {f : ∀ b, Fin (len b) → ℝ → ℝ}
    (hf_cont : ∀ b j, ContinuousOn (f b j) (Icc (a b) (c b)))
    (hf_ndw : ∀ b, HasNonvanishingDiscreteWronskiansOn (f b) (Ioo (a b) (c b)))
    {A B : ℝ → ℝ} (hA : ContDiffOn ℝ (∑ b, len b - 1) A E')
    (hB : ContDiffOn ℝ (∑ b, len b - 1) B E') {β : ℝ} (hβ : ∀ j : ℕ, j < ∑ b, len b → β ≠ j)
    (hAB : ∀ t ∈ E', ∀ y ∈ U, 0 < A t + y * B t)
    (hdet : ∀ t₁ ∈ E₀, ∀ t₂ ∈ E₀, t₁ < t₂ → A t₁ * B t₂ - A t₂ * B t₁ ≠ 0) :
    HasNonvanishingWronskiansOn
      (kernelIntegralFamily a c len f fun t y ↦ (A t + y * B t) ^ β) U := by
  have hnw := hasNonvanishingWronskiansOn_powerAffineKernelIntegral hab hord len hE' hU hE₀_pre
    hE₀_sub hsub_E₀ hsub_E' hf_cont hf_ndw hA hB hβ (fun t ht y hy ↦ (hAB t ht y hy).ne') hdet
  refine hnw.congr_of_isOpen hU fun q y hy ↦ ?_
  let p := finSigmaFinEquiv.symm q
  rw [kernelIntegralFamily_apply, kernelIntegralFamily_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (hab p.1).le] at ht
  rw [abs_of_pos (hAB t (hsub_E' p.1 ht) y hy)]

end PowerAffineVandermonde

/-! ### 5. Nontrivial and Sharpness Witnesses -/

section Witnesses

private lemma witness_pos_box {y₀ t z : ℝ} (hy₀ : 0 < y₀)
    (ht : t ∈ Ioo (-1 / (4 * y₀)) 2) (hz : z ∈ Ioo (y₀ / 2) (2 * y₀)) : 0 < 1 + z * t := by
  rcases le_or_gt 0 t with ht0 | ht0
  · have hz0 : 0 < z := lt_trans (by positivity) hz.1; nlinarith
  · have h1 : -1 < 4 * y₀ * t := by
      have := (div_lt_iff₀ (by positivity : 0 < 4 * y₀)).mp ht.1; linarith
    have h2 : 2 * y₀ * t < z * t := mul_lt_mul_of_neg_right hz.2 ht0
    linarith

private lemma finSigmaFinEquiv_symm_one_block {K : ℕ} (q : Fin (∑ _ : Fin 1, K)) :
    (finSigmaFinEquiv (n := fun _ : Fin 1 ↦ K)).symm q =
      ⟨0, Fin.cast (Fin.sum_univ_one (fun _ : Fin 1 ↦ K)) q⟩ := by
  have hzero : (∑ i : Fin ((0 : Fin 1) : ℕ), K) = 0 := by simp
  rw [Equiv.symm_apply_eq]; ext
  rw [finSigmaFinEquiv_apply, hzero, zero_add, Fin.val_cast]

private lemma kernelIntegralFamily_one_block {a c : ℝ} {K : ℕ} (f : Fin K → ℝ → ℝ)
    (G : ℝ → ℝ → ℝ) (q : Fin (∑ _ : Fin 1, K)) (y : ℝ) :
    kernelIntegralFamily (fun _ : Fin 1 ↦ a) (fun _ ↦ c) (fun _ ↦ K) (fun _ ↦ f) G q y =
      ∫ t in a..c, f (Fin.cast (Fin.sum_univ_one (fun _ : Fin 1 ↦ K)) q) t * G t y := by
  rw [kernelIntegralFamily_apply, finSigmaFinEquiv_symm_one_block]

private lemma blockFlatten_one_block {K : ℕ} (t : Fin 1 → Fin K → ℝ)
    (q : Fin (∑ _ : Fin 1, K)) :
    blockFlatten t q = t 0 (Fin.cast (Fin.sum_univ_one (fun _ : Fin 1 ↦ K)) q) := by
  rw [blockFlatten_apply, finSigmaFinEquiv_symm_one_block]

private lemma powerAffineWitness_aux {c : Fin 2 → ℝ} (hc : ∀ j, c j ≠ 0) :
    HasNonvanishingWronskiansOn
      (kernelIntegralFamily (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2)
        (fun _ j t ↦ c j * t ^ j.val) (fun t y ↦ |1 + y * t| ^ (-1 : ℝ))) (Ioi 0) := by
  have hloc : ∀ y₀ ∈ Ioi (0 : ℝ),
      HasNonvanishingWronskiansOn
        (kernelIntegralFamily (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2)
          (fun _ j t ↦ c j * t ^ j.val) (fun t y ↦ |1 + y * t| ^ (-1 : ℝ)))
        (Ioo (y₀ / 2) (2 * y₀)) := fun y₀ hy₀ ↦ by
    have hy₀' : 0 < y₀ := hy₀
    have hneg : -1 / (4 * y₀) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    exact hasNonvanishingWronskiansOn_powerAffineKernelIntegral
      (E' := Ioo (-1 / (4 * y₀)) 2) (E₀ := Ioo 0 1) (U := Ioo (y₀ / 2) (2 * y₀))
      (fun _ ↦ zero_lt_one) (fun b₁ b₂ h ↦ (h.ne (Subsingleton.elim b₁ b₂)).elim)
      (fun _ ↦ 2) isOpen_Ioo isOpen_Ioo isPreconnected_Ioo
      (fun t ht ↦ ⟨lt_trans hneg ht.1, lt_trans ht.2 one_lt_two⟩) (fun _ ↦ Subset.rfl)
      (fun _ t ht ↦ ⟨lt_of_lt_of_le hneg ht.1, lt_of_le_of_lt ht.2 one_lt_two⟩)
      (fun _ j ↦ continuousOn_const.mul (continuous_pow j.val).continuousOn)
      (fun _ ↦ ((hasNonvanishingDiscreteWronskiansOn_monomial 2).const_mul hc).mono
        (Set.subset_univ _))
      (A := fun _ ↦ (1 : ℝ)) (B := id) contDiffOn_const contDiffOn_id
      (fun j _ ↦ by linarith [show (0 : ℝ) ≤ j by positivity])
      (fun t ht y hy ↦ (witness_pos_box hy₀' ht hy).ne')
      (fun t₁ _ t₂ _ hlt ↦ by simp only [id_eq]; linarith)
  refine ⟨fun i y hy ↦ (hloc y hy).1 i y ⟨half_lt_self hy, lt_two_mul_self hy⟩,
    fun k hk y hy ↦ (hloc y hy).2 k hk y ⟨half_lt_self hy, lt_two_mul_self hy⟩⟩

/-- Nontrivial `2`-function power-affine kernel integral system
`y ↦ ∫_0^1 t^j |1 + y * t|^(-1) dt` (`j = 0, 1`) on `(0, ∞)`. -/
noncomputable def powerAffineWitness : Fin 2 → ℝ → ℝ :=
  kernelIntegralFamily (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2)
    (fun _ j t ↦ (1 : ℝ) * t ^ j.val) (fun t y ↦ |1 + y * t| ^ (-1 : ℝ))

theorem powerAffineWitness_def :
    powerAffineWitness = kernelIntegralFamily (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2)
      (fun _ j t ↦ (1 : ℝ) * t ^ j.val) (fun t y ↦ |1 + y * t| ^ (-1 : ℝ)) := by rfl

@[simp, grind =] theorem powerAffineWitness_apply (j : Fin 2) (y : ℝ) :
    powerAffineWitness j y = ∫ t in (0 : ℝ)..1, t ^ j.val * |1 + y * t| ^ (-1 : ℝ) := by
  rw [powerAffineWitness_def]
  exact (kernelIntegralFamily_one_block (a := 0) (c := 1) (K := 2)
    (fun j t ↦ (1 : ℝ) * t ^ j.val) (fun t y ↦ |1 + y * t| ^ (-1 : ℝ)) j y).trans
    (by simp only [one_mul]; rfl)

/-- `powerAffineWitness` has nonvanishing leading principal smooth Wronskians on `(0, ∞)`. -/
theorem hasNonvanishingWronskiansOn_powerAffineWitness_Ioi :
    HasNonvanishingWronskiansOn powerAffineWitness (Ioi 0) :=
  powerAffineWitness_aux (c := fun _ ↦ 1) fun _ ↦ one_ne_zero

/-- `powerAffineWitness` is a CT-system on `(0, ∞)`. -/
theorem isCTSystemOn_powerAffineWitness_Ioi :
    IsCTSystemOn powerAffineWitness (Ioi 0) :=
  hasNonvanishingWronskiansOn_powerAffineWitness_Ioi.isCTSystemOn_of_convex isOpen_Ioi
    (convex_Ioi 0)

/-- Sign-adjusted `2`-function power-affine kernel integral system
`y ↦ ∫_0^1 (-1)^j t^j |1 + y * t|^(-1) dt` (`j = 0, 1`), which is an ECT system on `(0, ∞)`. -/
noncomputable def signedPowerAffineWitness : Fin 2 → ℝ → ℝ :=
  kernelIntegralFamily (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2)
    (fun _ j t ↦ (-1 : ℝ) ^ j.val * t ^ j.val) (fun t y ↦ |1 + y * t| ^ (-1 : ℝ))

theorem signedPowerAffineWitness_def :
    signedPowerAffineWitness = kernelIntegralFamily (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
      (fun _ ↦ 2) (fun _ j t ↦ (-1 : ℝ) ^ j.val * t ^ j.val) (fun t y ↦ |1 +
          y * t| ^ (-1 : ℝ)) := by
  rfl

@[simp, grind =] theorem signedPowerAffineWitness_apply (j : Fin 2) (y : ℝ) :
    signedPowerAffineWitness j y =
      ∫ t in (0 : ℝ)..1, (-1 : ℝ) ^ j.val * t ^ j.val * |1 + y * t| ^ (-1 : ℝ) := by
  rw [signedPowerAffineWitness_def]
  exact kernelIntegralFamily_one_block (a := 0) (c := 1) (K := 2)
    (fun j t ↦ (-1 : ℝ) ^ j.val * t ^ j.val) (fun t y ↦ |1 + y * t| ^ (-1 : ℝ)) j y

/-- `signedPowerAffineWitness` is an ECT system on `(0, ∞)`. -/
theorem isECTSystemOn_signedPowerAffineWitness_Ioi :
    IsECTSystemOn signedPowerAffineWitness (Ioi 0) := by
  have hnw := powerAffineWitness_aux (c := fun j : Fin 2 ↦ (-1 : ℝ) ^ j.val)
    fun j ↦ pow_ne_zero j.val (by norm_num)
  refine ⟨fun i y hy ↦ hnw.1 i y hy, fun k hk y hy ↦ ?_⟩
  have hy_pos : 0 < y := hy
  interval_cases k
  · rw [smoothWronskian_zero]; exact zero_lt_one
  · have hcast : (fun i : Fin 1 ↦ signedPowerAffineWitness ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
        fun _ ↦ signedPowerAffineWitness 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hcast, smoothWronskian_one, signedPowerAffineWitness_apply]
    have hcont : ContinuousOn (fun t ↦ (-1 : ℝ) ^ 0 * t ^ 0 * |1 + y * t| ^ (-1 : ℝ)) (Icc 0 1) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀
        fun t ht ↦ (by nlinarith [ht.1] : 1 + y * t ≠ 0)).congr fun t ht ↦ by
        simp [abs_of_pos (by nlinarith [ht.1] : 0 < 1 + y * t), Real.rpow_neg_one]
    refine intervalIntegral.integral_pos zero_lt_one hcont
      (fun t ht ↦ mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht.1.le _))
        (Real.rpow_nonneg (abs_nonneg _) _)) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  · have hcast : (fun i : Fin 2 ↦ signedPowerAffineWitness ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
        signedPowerAffineWitness := funext fun i ↦ by fin_cases i <;> rfl
    rw [hcast]
    have hneg : -1 / (4 * y) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hsub' : ∀ _ : Fin 1, Icc (0 : ℝ) 1 ⊆ Ioo (-1 / (4 * y)) 2 := fun _ _ ht ↦
      ⟨lt_of_lt_of_le hneg ht.1, lt_of_le_of_lt ht.2 one_lt_two⟩
    have hG : ContDiffOn ℝ (∑ _ : Fin 1, (2 : ℕ) - 1)
        (Function.uncurry fun t z ↦ |1 + z * t| ^ (-1 : ℝ))
        (Ioo (-1 / (4 * y)) 2 ×ˢ Ioo (y / 2) (2 * y)) :=
      contDiffOn_rpow_affine contDiffOn_const contDiffOn_id
        (fun t ht z hz ↦ (witness_pos_box hy_pos ht hz).ne') (-1)
    change 0 < smoothWronskian (kernelIntegralFamily (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
      (fun _ ↦ 2) (fun _ j t ↦ (-1 : ℝ) ^ j.val * t ^ j.val) (fun t z ↦ |1 + z * t| ^ (-1 : ℝ))) y
    rw [smoothWronskian_kernelIntegralFamily_eq_simplex
      (f := fun _ j t ↦ (-1 : ℝ) ^ j.val * t ^ j.val)
      (fun _ ↦ zero_le_one) (fun _ ↦ 2) isOpen_Ioo isOpen_Ioo hsub'
      (fun _ j ↦ (continuousOn_const.mul
        (continuous_pow j.val).continuousOn).intervalIntegrable_of_Icc zero_le_one)
      hG ⟨half_lt_self hy_pos, lt_two_mul_self hy_pos⟩]
    let e : Fin (∑ _ : Fin 1, 2) ≃ Fin 2 := finCongr (Fin.sum_univ_one (fun _ : Fin 1 ↦ 2))
    let S := blockProductSimplex (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2)
    let g : Fin (∑ _ : Fin 1, 2) → ℝ → ℝ :=
      fun r s ↦ iteratedDeriv r.val (fun z ↦ |1 + z * s| ^ (-1 : ℝ)) y
    let H : (∀ _ : Fin 1, Fin 2 → ℝ) → ℝ := fun t ↦
      (∏ b : Fin 1, discreteWronskian (fun j s ↦ (-1 : ℝ) ^ j.val * s ^ j.val) (t b)) *
        discreteWronskian g (blockFlatten t)
    have hg0 : ∀ s, 0 < 1 + y * s → g (e.symm 0) s = (1 + y * s)⁻¹ := fun s hs ↦ by
      dsimp only [g]; rw [show (e.symm 0 : ℕ) = 0 by rfl, iteratedDeriv_zero, abs_of_pos hs,
        Real.rpow_neg_one]
    have hg1 : ∀ s, 0 < 1 + y * s → g (e.symm 1) s = -s / (1 + y * s) ^ 2 := fun s hs ↦ by
      dsimp only [g]
      rw [show (e.symm 1 : ℕ) = 1 by rfl,
        iteratedDeriv_rpow_affine (A := fun _ ↦ 1) (B := fun x ↦ x) 1 hs.ne',
        Finset.prod_range_one, abs_of_pos hs, Real.rpow_neg_one]
      field_simp; ring
    have hH_pos : ∀ t ∈ S, 0 < H t := fun t ht ↦ by
      have hm : t 0 0 < t 0 1 := (ht 0).1 (by norm_num : (0 : Fin 2) < 1)
      have ht0 : 0 < t 0 0 := ((ht 0).2 0).1; have ht1 : 0 < t 0 1 := ((ht 0).2 1).1
      have hf_neg : discreteWronskian (fun j s ↦ (-1 : ℝ) ^ j.val * s ^ j.val) (t 0) < 0 := by
        have heq : (fun j s ↦ (-1 : ℝ) ^ j.val * s ^ j.val) = ![(fun _ ↦ 1), fun s ↦ -s] := by
          ext j s; fin_cases j <;> simp
        rw [heq, discreteWronskian_two]; linarith
      have hpos0 : 0 < 1 + y * t 0 0 := by nlinarith
      have hpos1 : 0 < 1 + y * t 0 1 := by nlinarith
      have hg_neg : discreteWronskian g (blockFlatten t) < 0 := by
        have hmat : discreteWronskianMatrix g (blockFlatten t) =
            (discreteWronskianMatrix ![g (e.symm 0), g (e.symm 1)] (t 0)).submatrix e e := by
          ext i j
          simp only [discreteWronskianMatrix_apply, Matrix.submatrix_apply,
            blockFlatten_one_block]
          have hj : (![g (e.symm 0), g (e.symm 1)] (e j)) = g j := by
            obtain ⟨x, hx⟩ : ∃ x : Fin 2, e j = x := ⟨e j, rfl⟩
            have hinv : e.symm x = j := by rw [← hx, e.symm_apply_apply]
            rw [hx]; fin_cases x <;> simp [← hinv]
          have hi : Fin.cast (Fin.sum_univ_one (fun _ : Fin 1 ↦ 2)) i = e i := rfl
          rw [hi, hj]
        rw [discreteWronskian_def, hmat, Matrix.det_submatrix_equiv_self e,
          ← discreteWronskian_def, discreteWronskian_two, hg0 _ hpos0, hg0 _ hpos1,
          hg1 _ hpos0, hg1 _ hpos1]
        have hcalc : (1 + y * t 0 0)⁻¹ * (-t 0 1 / (1 + y * t 0 1) ^ 2) -
            (-t 0 0 / (1 + y * t 0 0) ^ 2) * (1 + y * t 0 1)⁻¹ =
            -(t 0 1 - t 0 0) / ((1 + y * t 0 0) ^ 2 * (1 + y * t 0 1) ^ 2) := by
          field_simp; ring
        rw [hcalc]
        exact div_neg_of_neg_of_pos (by linarith)
          (mul_pos (sq_pos_of_pos hpos0) (sq_pos_of_pos hpos1))
      simpa [H] using mul_pos_of_neg_of_neg hf_neg hg_neg
    let K_box : Set (∀ _ : Fin 1, Fin 2 → ℝ) :=
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1
    have hG_cont : ∀ r : Fin (∑ _ : Fin 1, 2), ContinuousOn (g r) (Icc 0 1) := fun r ↦ by
      obtain ⟨r', rfl⟩ : ∃ r' : Fin 2, r = e.symm r' := ⟨e r, (e.symm_apply_apply r).symm⟩
      fin_cases r'
      · refine ContinuousOn.congr ?_ fun s hs ↦ hg0 s (by nlinarith [hs.1])
        exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀
          fun s hs ↦ (by nlinarith [hs.1] : 1 + y * s ≠ 0)
      · refine ContinuousOn.congr ?_ fun s hs ↦ hg1 s (by nlinarith [hs.1])
        exact continuous_id.neg.continuousOn.div
          ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousOn
          fun s hs ↦ pow_ne_zero 2 (by nlinarith [hs.1] : 1 + y * s ≠ 0)
    have hH_cont : ContinuousOn H K_box := by
      refine (continuousOn_finset_prod' Finset.univ fun b _ ↦ ?_).mul ?_
      · exact continuousOn_discreteWronskian (X := ∀ _ : Fin 1, Fin 2 → ℝ)
          (u := fun j s ↦ (-1 : ℝ) ^ j.val * s ^ j.val) (φ := fun t ↦ t b) fun i _ ↦
          (continuousOn_const.mul (continuous_pow _).continuousOn).comp
            ((continuous_apply i).comp (continuous_apply b)).continuousOn
            fun t ht ↦ ht b trivial i trivial
      · refine continuousOn_discreteWronskian (X := ∀ _ : Fin 1, Fin 2 → ℝ) (u := g)
            (φ := blockFlatten) fun q r ↦ ?_
        simp_rw [blockFlatten_one_block]
        exact (hG_cont r).comp
          ((continuous_apply (Fin.cast (Fin.sum_univ_one (fun _ : Fin 1 ↦ 2)) q)).comp
            (continuous_apply 0)).continuousOn
          fun t ht ↦ ht 0 trivial _ trivial
    have hH_int : IntegrableOn H S volume :=
      (hH_cont.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        fun t ht b _ j _ ↦ Ioo_subset_Icc_self ((ht b).2 j)
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem (isOpen_blockProductSimplex (fun _ : Fin 1 ↦ (0 : ℝ))
        (fun _ ↦ 1) (fun _ ↦ 2)).measurableSet fun t ht ↦ (hH_pos t ht).le) hH_int).mpr (by
      rw [Set.inter_eq_right.mpr fun t ht ↦ (hH_pos t ht).ne']
      exact volume_blockProductSimplex_pos (fun _ ↦ zero_lt_one) (fun _ ↦ 2))

/-- Sharpness failure of `hasNonvanishingDiscreteWronskiansOn_rpow_affine` at `β = 0`: the first
`y`-derivative vanishes identically, making every `2 × 2` discrete Wronskian vanish. -/
theorem not_hasNonvanishingDiscreteWronskiansOn_rpow_zero {K : ℕ} (hK : 2 ≤ K)
    {A B : ℝ → ℝ} {E₀ : Set ℝ} {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ E₀) (hs₁ : s₁ ∈ E₀)
    (hlt : s₀ < s₁) (y : ℝ) :
    ¬ HasNonvanishingDiscreteWronskiansOn
        (fun (r : Fin K) (s : ℝ) ↦ iteratedDeriv r.val (fun y' ↦ |A s + y' * B s| ^ (0 : ℝ)) y)
        E₀ := by
  intro hndw
  let t : Fin 2 → ℝ := ![s₀, s₁]
  have ht : ∀ i, t i ∈ E₀ := fun i ↦ by fin_cases i <;> assumption
  have htm : StrictMono t := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [t]
  have hne := (hasNonvanishingDiscreteWronskiansOn_iff.mp hndw) 2 hK t ht htm
  have hrow1 : ∀ s, iteratedDeriv 1 (fun y' ↦ |A s + y' * B s| ^ (0 : ℝ)) y = 0 := fun s ↦ by
    simp only [Real.rpow_zero, iteratedDeriv_one, deriv_const']
  have hmat : discreteWronskian
      (fun i : Fin 2 ↦ fun s ↦ iteratedDeriv i.val (fun y' ↦ |A s + y' * B s| ^ (0 : ℝ)) y)
      t = 0 := by
    rw [discreteWronskian_def, discreteWronskianMatrix_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hrow1, mul_zero, zero_mul, sub_self]
  exact hne hmat

/-- Sharpness failure witness at `β = 0`: `y ↦ ∫_0^1 t^j |1 + y * t|^0 dt` fails to have
nonvanishing Wronskians on `(0, ∞)`. -/
noncomputable def powerAffineZeroWitness : Fin 2 → ℝ → ℝ :=
  kernelIntegralFamily (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2)
    (fun _ j t ↦ t ^ j.val) (fun t y ↦ |1 + y * t| ^ (0 : ℝ))

theorem powerAffineZeroWitness_def :
    powerAffineZeroWitness = kernelIntegralFamily (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
      (fun _ ↦ 2) (fun _ j t ↦ t ^ j.val) (fun t y ↦ |1 + y * t| ^ (0 : ℝ)) := by rfl

@[simp, grind =] theorem powerAffineZeroWitness_apply (j : Fin 2) (y : ℝ) :
    powerAffineZeroWitness j y = ∫ t in (0 : ℝ)..1, t ^ j.val * |1 + y * t| ^ (0 : ℝ) := by
  rw [powerAffineZeroWitness_def]
  exact kernelIntegralFamily_one_block (a := 0) (c := 1) (K := 2)
    (fun j t ↦ t ^ j.val) (fun t y ↦ |1 + y * t| ^ (0 : ℝ)) j y

/-- `powerAffineZeroWitness` fails `HasNonvanishingWronskiansOn` on `(0, ∞)` because every
component is constant in `y`, so `W_2(powerAffineZeroWitness; 1) = 0`. -/
theorem not_hasNonvanishingWronskiansOn_powerAffineZeroWitness :
    ¬ HasNonvanishingWronskiansOn powerAffineZeroWitness (Ioi 0) := by
  intro hnw
  have hconst : ∀ j : Fin 2, powerAffineZeroWitness j = fun _ ↦ ∫ t in (0 : ℝ)..1, t ^ j.val :=
    fun j ↦ funext fun y ↦ by simp [powerAffineZeroWitness_apply, Real.rpow_zero]
  have hdrv : ∀ j : Fin 2, deriv (powerAffineZeroWitness j) 1 = 0 := fun j ↦ by
    rw [hconst j, deriv_const']
  exact hnw.2 2 le_rfl 1 one_pos (by
    have hcast : (fun i : Fin 2 ↦ powerAffineZeroWitness ⟨i.val, i.isLt⟩) =
        powerAffineZeroWitness :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hcast, smoothWronskian_def, smoothWronskianMatrix_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, iteratedDeriv_one, hdrv, mul_zero,
      sub_self])

end Witnesses

end Real
