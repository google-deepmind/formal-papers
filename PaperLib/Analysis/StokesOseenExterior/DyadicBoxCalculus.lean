module

public import PaperLib.Analysis.StokesOseenExterior.EuclideanMultiplier
public import PaperLib.Analysis.StokesOseenExterior.ProductLittlewoodPaley

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dyadic Box Calculus and Sign-Flip Reduction for Marcinkiewicz Multipliers

This module supplies the geometric, analytic, and measure-theoretic ingredients for the
$d$-dimensional Marcinkiewicz Fourier multiplier theorem:

1. **Hyperplane nullity and Schwartz identification**: coordinate hyperplanes are Lebesgue null,
   every symbol satisfying `SatisfiesLizorkinSymbolBound d 0 B m` lies in $L^\infty(\mathbb{R}^d)$,
   and its $L^2$ multiplier `Lp.fourierMultiplierCLM ℂ` agrees almost everywhere with
   `euclideanFourierMultiplierOp m` on Schwartz functions.
2. **Coordinate sign-flip symmetry and orthant decomposition**: orthogonal coordinate reflections
   `signFlip d σ` preserve `SatisfiesLizorkinSymbolBound` and partition $T_m f$ into $2^d$
   orthant pieces reduced to the positive orthant `posOrthantLp d`.
3. **$d$-fold Fundamental Theorem of Calculus on dyadic boxes**: on each positive dyadic box
   $\prod_{k=0}^{d-1} (2^{j_k - 1}, 2^{j_k + 1}]$, $m(\xi)$ is expressed as a sum over subsets
   $S \subseteq \mathrm{Fin}\,d$ of probability averages over $[1, 4]^d$ of uniformly bounded
   continuous weights `blockWeight m j S t` against coordinate half-line indicators
   `prodCoordHalfLineInd d S (cutPt j t) ξ`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform NNReal SchwartzMap Topology ComplexInnerProductSpace

/-! ### Coordinate hyperplanes, $L^\infty$ bounds, and Schwartz identification -/

section HyperplanesAndSchwartz

/-- Every coordinate hyperplane $\{\xi_k = c\} \subset \mathbb{R}^d$ has Lebesgue measure zero. -/
lemma ae_coord_ne (d : ℕ) (k : Fin d) (c : ℝ) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin d), ξ k ≠ c := by
  have h0 : ∀ᵐ ξ : EuclideanSpace ℝ (Fin d), ξ k ≠ 0 := by
    rw [ae_iff]
    simp only [Classical.not_not]
    have hker : {ξ : EuclideanSpace ℝ (Fin d) | ξ k = 0} =
        ((EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap.ker : Set (EuclideanSpace ℝ (Fin d))) := by
      ext ξ
      simp [LinearMap.mem_ker]
    rw [hker]
    refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
    have hmem : EuclideanSpace.single k (1 : ℝ) ∈
        (EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap.ker := by
      rw [htop]; trivial
    simp [LinearMap.mem_ker] at hmem
  have hmp : MeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ξ - EuclideanSpace.single k c) volume volume :=
    measurePreserving_sub_right volume (EuclideanSpace.single k c)
  filter_upwards [hmp.quasiMeasurePreserving.ae h0] with ξ hξ
  intro heq
  apply hξ
  simp [heq]

/-- Almost every $\xi \in \mathbb{R}^d$ lies in the nonzero-coordinate set $\mathbb{R}_*^d$. -/
lemma ae_mem_nonZeroCoordSet (d : ℕ) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin d), ξ ∈ nonZeroCoordSet d :=
  (ae_all_iff.2 fun k ↦ ae_coord_ne d k 0).mono fun _ h ↦ mem_nonZeroCoordSet.2 h

/-- Every symbol satisfying `SatisfiesLizorkinSymbolBound d 0 B m` belongs to
$L^\infty(\mathbb{R}^d; \mathbb{C})$. -/
lemma memLp_top_of_satisfiesLizorkinSymbolBound {d : ℕ} {B : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : SatisfiesLizorkinSymbolBound d 0 B m) :
    MemLp m ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨_, _, _, _, hcd, hderiv⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
  have hcont : ContinuousOn m (nonZeroCoordSet d) := hcd.continuousOn
  have hmeas : AEStronglyMeasurable m (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hind : AEStronglyMeasurable ((nonZeroCoordSet d).indicator m)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      (aestronglyMeasurable_indicator_iff (isOpen_nonZeroCoordSet d).measurableSet).2
        (hcont.aestronglyMeasurable (isOpen_nonZeroCoordSet d).measurableSet)
    refine hind.congr ?_
    filter_upwards [ae_mem_nonZeroCoordSet d] with ξ hξ
    exact Set.indicator_of_mem hξ m
  refine memLp_top_of_bound hmeas B ?_
  filter_upwards [ae_mem_nonZeroCoordSet d] with ξ hξ
  have h0 := hderiv 0 (isBinaryMultiIndex_zero d) ξ hξ
  simpa using h0

/-- On Schwartz functions, the $L^2$ multiplier `Lp.fourierMultiplierCLM ℂ` agrees almost everywhere
with the classical inverse Fourier integral `euclideanFourierMultiplierOp m`. -/
lemma coeFn_fourierMultiplierCLM_schwartz_eq_euclidean {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : MemLp m ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (Lp.fourierMultiplierCLM ℂ (hm.toLp m) (φ.toLp 2 volume) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      euclideanFourierMultiplierOp m φ := by
  have hint_mφ : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ m ξ * 𝓕 φ ξ) volume := by
    have hlt : eLpNormEssSup m volume ≠ ⊤ := by
      simpa [eLpNorm_exponent_top hm.aestronglyMeasurable] using hm.eLpNorm_lt_top.ne
    have hC : ∀ᵐ ξ : EuclideanSpace ℝ (Fin d), ‖m ξ‖ ≤ (eLpNormEssSup m volume).toReal := by
      filter_upwards [ae_le_eLpNormEssSup (f := m) (μ := volume)] with ξ hξ
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
        (by simpa [ofReal_norm, ENNReal.ofReal_toReal hlt] using hξ)
    exact (𝓕 φ).integrable.bdd_mul hm.aestronglyMeasurable hC
  have hcont_op : Continuous (euclideanFourierMultiplierOp m φ) := by
    rw [euclideanFourierMultiplierOp_def]
    have hfeq : 𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ m ξ * 𝓕 φ ξ) =
        fun x ↦ 𝓕 (fun ξ ↦ m ξ * 𝓕 φ ξ) (-x) :=
      funext fun x ↦ Real.fourierInv_eq_fourier_neg _ x
    rw [hfeq]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hint_mφ).comp continuous_neg
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two) hcont_op.locallyIntegrable
    fun g hg_diff hg_supp ↦ ?_
  let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg_diff)
  have hψ_apply : ∀ x, ψ x = (g x : ℂ) := fun x ↦
    HasCompactSupport.toSchwartzMap_toFun _ _ x
  have hlhs : ∫ x, g x •
      (Lp.fourierMultiplierCLM ℂ (hm.toLp m) (φ.toLp 2 volume) :
        EuclideanSpace ℝ (Fin d) → ℂ) x =
      inner ℂ (ψ.toLp 2 volume)
        (Lp.fourierMultiplierCLM ℂ (hm.toLp m) (φ.toLp 2 volume)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp two_ne_zero volume] with x hx
    rw [hx, hψ_apply, RCLike.inner_apply, Complex.conj_ofReal, mul_comm, Complex.real_smul]
  rw [hlhs, Lp.inner_fourierMultiplierCLM_apply]
  have hfside : ∫ ξ, (hm.toLp m : EuclideanSpace ℝ (Fin d) → ℂ) ξ *
        inner ℂ ((𝓕 (ψ.toLp 2 volume) : Lp ℂ 2 volume) ξ)
          ((𝓕 (φ.toLp 2 volume) : Lp ℂ 2 volume) ξ) =
      ∫ ξ, (starRingEnd ℂ (𝓕 ψ ξ)) * (m ξ * 𝓕 φ ξ) := by
    refine integral_congr_ae ?_
    rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    filter_upwards [hm.coeFn_toLp, (𝓕 ψ).coeFn_toLp two_ne_zero volume,
      (𝓕 φ).coeFn_toLp two_ne_zero volume] with ξ h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply]
    ring
  rw [hfside]
  have hjoint_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (g p.1 : ℂ) * (Complex.exp (↑(2 * Real.pi * inner ℝ p.2 p.1) * Complex.I) *
          (m p.2 * 𝓕 φ p.2)))
      (volume.prod volume) := by
    have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (g x : ℂ)) volume :=
      (Complex.ofRealCLM.continuous.comp hg_diff.continuous).integrable_of_hasCompactSupport
        (hg_supp.comp_left Complex.ofReal_zero)
    have hprod_int : Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖(g p.1 : ℂ)‖ * ‖m p.2 * 𝓕 φ p.2‖) (volume.prod volume) :=
      hg_int.norm.mul_prod hint_mφ.norm
    have hcont_g : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (g x : ℂ) :=
      Complex.ofRealCLM.continuous.comp hg_diff.continuous
    have hcont_exp : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (↑(2 * Real.pi * inner ℝ p.2 p.1) * Complex.I) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_snd.inner continuous_fst))).mul continuous_const)
    refine hprod_int.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · exact (hcont_g.aestronglyMeasurable.comp_fst).mul
        (hcont_exp.aestronglyMeasurable.mul hint_mφ.aestronglyMeasurable.comp_snd)
    · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hrhs : ∫ x, g x • euclideanFourierMultiplierOp m φ x =
      ∫ x, ∫ ξ, (g x : ℂ) * (Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) *
        (m ξ * 𝓕 φ ξ)) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [euclideanFourierMultiplierOp_apply, Real.fourierInv_eq', Complex.real_smul,
      ← integral_const_mul]
    simp only [smul_eq_mul]
  rw [hrhs, ← integral_prod _ hjoint_int, integral_prod_symm _ hjoint_int]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  have hpull : ∀ x : EuclideanSpace ℝ (Fin d),
      (g x : ℂ) * (Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) * (m ξ * 𝓕 φ ξ)) =
        ((g x : ℂ) * Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I)) * (m ξ * 𝓕 φ ξ) :=
    fun x ↦ by ring
  simp_rw [hpull]
  rw [integral_mul_const]
  congr 1
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hψ_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, real_inner_comm, mul_comm]
  congr 2
  push_cast
  ring

end HyperplanesAndSchwartz

/-! ### Sign-flip coordinate symmetries and orthant decomposition -/

section OrthantReduction

private lemma prod_norm_le_one {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {f : ι → E} (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ∏ i ∈ s, ‖f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Coordinate sign-flip reflection $x \mapsto ((-1)^{\sigma_k} x_k)$ on $\mathbb{R}^d$. -/
def signFlip (d : ℕ) (σ : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun k ↦ if σ k then -(x k) else x k
  invFun x := WithLp.toLp 2 fun k ↦ if σ k then -(x k) else x k
  left_inv x := by ext k; by_cases h : σ k <;> simp [h]
  right_inv x := by ext k; by_cases h : σ k <;> simp [h]
  map_add' x y := by ext k; by_cases h : σ k <;> simp [h]; ring
  map_smul' c x := by ext k; by_cases h : σ k <;> simp [h]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : σ k <;> simp [h]

/-- Coordinate evaluation of `signFlip`. -/
@[simp]
lemma signFlip_apply {d : ℕ} (σ : Fin d → Bool)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    signFlip d σ x k = if σ k then -(x k) else x k := by rfl

/-- `signFlip d σ` is an involution on $\mathbb{R}^d$. -/
@[simp]
lemma signFlip_self {d : ℕ} (σ : Fin d → Bool)
    (x : EuclideanSpace ℝ (Fin d)) :
    signFlip d σ (signFlip d σ x) = x := by
  ext k; by_cases h : σ k <;> simp [h]

private lemma signFlip_mem_nonZeroCoordSet {d : ℕ} (σ : Fin d → Bool)
    {ξ : EuclideanSpace ℝ (Fin d)} :
    signFlip d σ ξ ∈ nonZeroCoordSet d ↔ ξ ∈ nonZeroCoordSet d := by
  simp only [mem_nonZeroCoordSet, signFlip_apply]
  refine forall_congr' fun k ↦ ?_
  by_cases h : σ k <;> simp [h]

private lemma contDiffOn_partialDerivEuc {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {n : ℕ} (k : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f U) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (partialDerivEuc k f) U := by
  have hfd : ContDiffOn ℝ (n : WithTop ℕ∞) (fderivWithin ℝ f U) U := by
    refine hf.fderivWithin hU.uniqueDiffOn ?_
    norm_cast
  have happ : ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun x ↦ fderivWithin ℝ f U x (EuclideanSpace.single k 1)) U :=
    hfd.clm_apply contDiffOn_const
  refine happ.congr fun x hx ↦ ?_
  rw [partialDerivEuc_apply, fderivWithin_of_isOpen hU hx]

private def binIdx {d : ℕ} (S : Finset (Fin d)) : Fin d → ℕ :=
  fun k ↦ if k ∈ S then 1 else 0

private lemma isBinaryMultiIndex_binIdx {d : ℕ} (S : Finset (Fin d)) :
    IsBinaryMultiIndex (binIdx S) :=
  isBinaryMultiIndex_iff.2 fun k ↦ by
    by_cases hk : k ∈ S <;> simp [binIdx, hk]

private def prefixDeriv {d : ℕ} (r : ℕ) (S : Finset (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  ((List.finRange d).take r).foldl (fun h i ↦ (partialDerivEuc i)^[binIdx S i] h) f

private lemma prefixDeriv_zero {d : ℕ} (S : Finset (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : prefixDeriv 0 S f = f := rfl

private lemma prefixDeriv_self {d : ℕ} (S : Finset (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    prefixDeriv d S f = multiIndexPartialDerivEuc (binIdx S) f := by
  have htake : (List.finRange d).take d = List.finRange d :=
    List.take_of_length_le (by simp)
  simp [prefixDeriv, multiIndexPartialDerivEuc, htake]

private lemma prefixDeriv_succ {d : ℕ} {r : ℕ} (hr : r < d) (S : Finset (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    prefixDeriv (r + 1) S f =
      if (⟨r, hr⟩ : Fin d) ∈ S then partialDerivEuc ⟨r, hr⟩ (prefixDeriv r S f)
      else prefixDeriv r S f := by
  have htake : (List.finRange d).take (r + 1) =
      (List.finRange d).take r ++ [⟨r, hr⟩] := by
    rw [List.take_add_one]
    have hget : (List.finRange d)[r]? = some ⟨r, hr⟩ := by
      rw [List.getElem?_eq_getElem (by simp [hr])]
      simp
    simp [hget]
  simp only [prefixDeriv, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
  by_cases hmem : (⟨r, hr⟩ : Fin d) ∈ S <;> simp [binIdx, hmem]

private lemma list_foldl_congr {α β : Type*} {f g : α → β → α} {l : List β} {a : α}
    (h : ∀ x, ∀ y ∈ l, f x y = g x y) : l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [h a y List.mem_cons_self]
    exact ih fun x z hz ↦ h x z (List.mem_cons_of_mem y hz)

private lemma prefixDeriv_insert_of_ge {d : ℕ} {r : ℕ} (hr : r < d)
    (S : Finset (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    prefixDeriv r (insert ⟨r, hr⟩ S) f = prefixDeriv r S f := by
  unfold prefixDeriv
  refine list_foldl_congr fun h i hi ↦ ?_
  have hlt : i.val < r := by
    obtain ⟨m, hm, hget⟩ := List.mem_take_iff_getElem.1 hi
    have hm1 : m < r := (lt_min_iff.1 hm).1
    have hm2 : m < d := by
      have := (lt_min_iff.1 hm).2
      simpa using this
    have heq : (List.finRange d)[m] = ⟨m, hm2⟩ := List.getElem_finRange _
    rw [heq] at hget
    rw [← hget]
    exact hm1
  have hne : i ≠ ⟨r, hr⟩ := fun heq ↦ by
    have hval : i.val = r := congrArg Fin.val heq
    omega
  simp [binIdx, hne]

private lemma contDiffOn_prefixDeriv {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ (d : WithTop ℕ∞) f U) (S : Finset (Fin d)) :
    ∀ r ≤ d, ContDiffOn ℝ ((d - r : ℕ) : WithTop ℕ∞) (prefixDeriv r S f) U := by
  intro r
  induction r with
  | zero =>
    intro _
    simpa [prefixDeriv_zero] using hf
  | succ r ih =>
    intro hr
    have hr' : r < d := Nat.lt_of_succ_le hr
    have hprev := ih hr'.le
    rw [prefixDeriv_succ hr']
    have hsub : d - r = (d - (r + 1)) + 1 := by omega
    rw [hsub] at hprev
    split_ifs
    · exact contDiffOn_partialDerivEuc hU ⟨r, hr'⟩ hprev
    · exact hprev.of_le (by norm_cast; omega)

private lemma partialDerivEuc_comp_signFlip {d : ℕ} (σ : Fin d → Bool) (k : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f (signFlip d σ ξ)) :
    partialDerivEuc k (f ∘ signFlip d σ) ξ =
      (if σ k then -1 else 1) * partialDerivEuc k f (signFlip d σ ξ) := by
  rw [partialDerivEuc_apply, partialDerivEuc_apply]
  have hcomp : HasFDerivAt (f ∘ signFlip d σ)
      ((fderiv ℝ f (signFlip d σ ξ)).comp (signFlip d σ).toContinuousLinearMap) ξ :=
    hf.hasFDerivAt.comp ξ (signFlip d σ).toContinuousLinearMap.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (signFlip d σ ξ) (signFlip d σ (EuclideanSpace.single k 1)) = _
  have he : signFlip d σ (EuclideanSpace.single k (1 : ℝ)) =
      (if σ k then (-1 : ℝ) else 1) • EuclideanSpace.single k 1 := by
    ext i
    by_cases hi : i = k
    · subst hi; by_cases h : σ i <;> simp [h]
    · by_cases h1 : σ i <;> by_cases h2 : σ k <;> simp [h1, h2, hi]
  rw [he, map_smul, smul_eq_mul]

private lemma prefixDeriv_comp_signFlip {d : ℕ} (σ : Fin d → Bool)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ (d : WithTop ℕ∞) f (nonZeroCoordSet d))
    (S : Finset (Fin d)) :
    ∀ r ≤ d, ∀ ξ ∈ nonZeroCoordSet d,
      prefixDeriv r S (f ∘ signFlip d σ) ξ =
        (∏ i ∈ S.filter (fun i : Fin d ↦ i.val < r), if σ i then (-1 : ℝ) else 1) *
          prefixDeriv r S f (signFlip d σ ξ) := by
  intro r
  induction r with
  | zero =>
    intro _ ξ _
    simp [prefixDeriv_zero]
  | succ r ih =>
    intro hr ξ hξ
    have hr' : r < d := Nat.lt_of_succ_le hr
    rw [prefixDeriv_succ hr', prefixDeriv_succ hr']
    set k : Fin d := ⟨r, hr'⟩
    have hfilt : S.filter (fun i : Fin d ↦ i.val < r + 1) =
        if k ∈ S then insert k (S.filter (fun i : Fin d ↦ i.val < r))
        else S.filter (fun i : Fin d ↦ i.val < r) := by
      ext i
      by_cases hk : k ∈ S <;> simp only [Finset.mem_filter, Finset.mem_insert, hk, ite_true,
        ite_false]
      · constructor
        · rintro ⟨hiS, hi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
          · exact Or.inr ⟨hiS, hlt⟩
          · exact Or.inl (Fin.ext (show i.val = k.val from heq))
        · rintro (rfl | ⟨hiS, hlt⟩)
          · exact ⟨hk, Nat.lt_succ_self r⟩
          · exact ⟨hiS, Nat.lt_succ_of_lt hlt⟩
      · constructor
        · rintro ⟨hiS, hi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
          · exact ⟨hiS, hlt⟩
          · exfalso; exact hk ((Fin.ext (show i.val = k.val from heq)) ▸ hiS)
        · rintro ⟨hiS, hlt⟩
          exact ⟨hiS, Nat.lt_succ_of_lt hlt⟩
    have hcd : ContDiffOn ℝ ((d - r : ℕ) : WithTop ℕ∞) (prefixDeriv r S f) (nonZeroCoordSet d) :=
      contDiffOn_prefixDeriv (isOpen_nonZeroCoordSet d) hf S r hr'.le
    have hcd1 : ContDiffOn ℝ (1 : WithTop ℕ∞) (prefixDeriv r S f) (nonZeroCoordSet d) :=
      hcd.of_le (by norm_cast; omega)
    have hdiff_at : DifferentiableAt ℝ (prefixDeriv r S f) (signFlip d σ ξ) :=
      (hcd1.differentiableOn one_ne_zero _
        ((signFlip_mem_nonZeroCoordSet σ).2 hξ)).differentiableAt
        ((isOpen_nonZeroCoordSet d).mem_nhds ((signFlip_mem_nonZeroCoordSet σ).2 hξ))
    split_ifs with hk
    · rw [hfilt]
      simp only [hk, ite_true]
      rw [Finset.prod_insert (by simp [k])]
      set c : ℝ := ∏ i ∈ S.filter (fun i : Fin d ↦ i.val < r), if σ i then (-1 : ℝ) else 1
      have hev : prefixDeriv r S (f ∘ signFlip d σ) =ᶠ[𝓝 ξ]
          fun y ↦ c * prefixDeriv r S f (signFlip d σ y) := by
        filter_upwards [(isOpen_nonZeroCoordSet d).mem_nhds hξ] with y hy
        exact ih hr'.le y hy
      rw [partialDerivEuc_apply, hev.fderiv_eq]
      have hfd : fderiv ℝ (fun y ↦ c * prefixDeriv r S f (signFlip d σ y)) ξ =
          c • fderiv ℝ (prefixDeriv r S f ∘ signFlip d σ) ξ := by
        have hd : DifferentiableAt ℝ (prefixDeriv r S f ∘ signFlip d σ) ξ :=
          hdiff_at.comp ξ (signFlip d σ).toContinuousLinearMap.differentiableAt
        exact fderiv_const_mul hd c
      rw [hfd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ← partialDerivEuc_apply, partialDerivEuc_comp_signFlip σ k hdiff_at]
      ring
    · rw [hfilt]
      simp only [hk, ite_false]
      exact ih hr'.le ξ hξ

/-- Precomposition by any coordinate sign-flip preserves `SatisfiesLizorkinSymbolBound d 0 B`. -/
lemma satisfiesLizorkinSymbolBound_comp_signFlip {d : ℕ} {B : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : SatisfiesLizorkinSymbolBound d 0 B m)
    (σ : Fin d → Bool) :
    SatisfiesLizorkinSymbolBound d 0 B (m ∘ signFlip d σ) := by
  obtain ⟨hβ0, hβ1, hB0, hint_m, hcd, hderiv⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
  refine satisfiesLizorkinSymbolBound_iff.2 ⟨hβ0, hβ1, hB0, ?_, ?_, ?_⟩
  · intro φ
    let φ' : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (signFlip d σ).toContinuousLinearEquiv φ
    have hInt := hint_m φ'
    have hmp := (signFlip d σ).measurePreserving
    refine (hmp.integrable_comp_emb (signFlip d σ).toHomeomorph.measurableEmbedding).1 ?_
    refine hInt.congr (Eventually.of_forall fun ξ ↦ ?_)
    have hF : 𝓕 φ' ξ = 𝓕 φ (signFlip d σ ξ) := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
      exact Real.fourier_comp_linearIsometry (signFlip d σ) φ ξ
    simp only [Function.comp_apply, signFlip_self, hF]
  · refine hcd.comp (signFlip d σ).toContinuousLinearMap.contDiff.contDiffOn ?_
    intro ξ hξ
    exact (signFlip_mem_nonZeroCoordSet σ).2 hξ
  · intro α hα ξ hξ
    have hα' := isBinaryMultiIndex_iff.1 hα
    let S : Finset (Fin d) := Finset.univ.filter fun k ↦ α k = 1
    have hα_eq : α = binIdx S := funext fun k ↦ by
      have hk := hα' k
      by_cases h1 : α k = 1
      · simp [S, binIdx, h1]
      · have h0 : α k = 0 := by omega
        simp [S, binIdx, h0]
    rw [hα_eq]
    have hre : ContDiffOn ℝ (d : WithTop ℕ∞) (fun y ↦ (m y).re) (nonZeroCoordSet d) :=
      Complex.reCLM.contDiff.comp_contDiffOn hcd
    have him : ContDiffOn ℝ (d : WithTop ℕ∞) (fun y ↦ (m y).im) (nonZeroCoordSet d) :=
      Complex.imCLM.contDiff.comp_contDiffOn hcd
    set sgn : ℝ := ∏ i ∈ S.filter (fun i : Fin d ↦ i.val < d), if σ i then (-1 : ℝ) else 1
    have hsgn_abs : |sgn| = 1 := by
      rw [Finset.abs_prod]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases h : σ i <;> simp [h]
    have hderiv_re := prefixDeriv_comp_signFlip σ hre S d le_rfl ξ hξ
    have hderiv_im := prefixDeriv_comp_signFlip σ him S d le_rfl ξ hξ
    rw [prefixDeriv_self, prefixDeriv_self] at hderiv_re hderiv_im
    have hcmplx : complexMultiIndexPartialDeriv (binIdx S) (m ∘ signFlip d σ) ξ =
        (sgn : ℂ) * complexMultiIndexPartialDeriv (binIdx S) m (signFlip d σ ξ) := by
      apply Complex.ext
      · simp only [complexMultiIndexPartialDeriv_re, Function.comp_apply, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, complexMultiIndexPartialDeriv_im, zero_mul,
          sub_zero]
        exact hderiv_re
      · simp only [complexMultiIndexPartialDeriv_im, Function.comp_apply, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, complexMultiIndexPartialDeriv_re, zero_mul,
          add_zero]
        exact hderiv_im
    rw [hcmplx, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsgn_abs, one_mul]
    have hprod_eq : (∏ j : Fin d, |ξ j| ^ (0 + (binIdx S j : ℝ))) =
        ∏ j : Fin d, |(signFlip d σ ξ) j| ^ (0 + (binIdx S j : ℝ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases h : σ j <;> simp [h]
    rw [hprod_eq]
    exact hderiv (binIdx S) (isBinaryMultiIndex_binIdx S) (signFlip d σ ξ)
      ((signFlip_mem_nonZeroCoordSet σ).2 hξ)

/-- Product of coordinate half-line indicators $\prod_{k \in S} \mathbf{1}_{\{\xi_k > a_k\}}$. -/
def prodCoordHalfLineInd (d : ℕ) (S : Finset (Fin d)) (a : Fin d → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∏ k ∈ S, halfLineIndicator (a k) (ξ k)

/-- Pointwise evaluation of `prodCoordHalfLineInd`. -/
lemma prodCoordHalfLineInd_apply (d : ℕ) (S : Finset (Fin d)) (a : Fin d → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    prodCoordHalfLineInd d S a ξ = ∏ k ∈ S, halfLineIndicator (a k) (ξ k) := by rfl

/-- `prodCoordHalfLineInd` is bounded in norm by `1` everywhere. -/
lemma norm_prodCoordHalfLineInd_le_one (d : ℕ) (S : Finset (Fin d)) (a : Fin d → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖prodCoordHalfLineInd d S a ξ‖ ≤ 1 := by
  rw [prodCoordHalfLineInd_apply, norm_prod]
  refine prod_norm_le_one S fun k _ ↦ ?_
  by_cases h : a k < ξ k <;> simp [halfLineIndicator_apply, h]

/-- `prodCoordHalfLineInd` lies in $L^\infty(\mathbb{R}^d; \mathbb{C})$. -/
lemma memLp_prodCoordHalfLineInd (d : ℕ) (S : Finset (Fin d)) (a : Fin d → ℝ) :
    MemLp (prodCoordHalfLineInd d S a) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hmeas : Measurable (prodCoordHalfLineInd d S a) := by
    refine Finset.measurable_prod S fun k _ ↦ ?_
    have hm1 : Measurable (halfLineIndicator (a k)) := by
      have heq : halfLineIndicator (a k) = fun r : ℝ ↦ if a k < r then (1 : ℂ) else 0 :=
        funext (halfLineIndicator_apply (a k))
      rw [heq]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const
    exact hm1.comp (PiLp.continuous_apply 2 _ k).measurable
  exact memLp_top_of_bound hmeas.aestronglyMeasurable 1
    (Eventually.of_forall (norm_prodCoordHalfLineInd_le_one d S a))

/-- The $L^\infty$ symbol corresponding to $\prod_{k \in S} \mathbf{1}_{\{\xi_k > a_k\}}$. -/
def prodCoordHalfLineLp (d : ℕ) (S : Finset (Fin d)) (a : Fin d → ℝ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_prodCoordHalfLineInd d S a).toLp (prodCoordHalfLineInd d S a)

/-- Almost-everywhere evaluation of `prodCoordHalfLineLp`. -/
lemma coeFn_prodCoordHalfLineLp (d : ℕ) (S : Finset (Fin d)) (a : Fin d → ℝ) :
    (prodCoordHalfLineLp d S a : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      prodCoordHalfLineInd d S a :=
  (memLp_prodCoordHalfLineInd d S a).coeFn_toLp

/-- Uniform $L^\infty$ bound $\| \mathrm{prodCoordHalfLineLp}\,d\,S\,a \|_\infty \le 1$. -/
lemma norm_prodCoordHalfLineLp_le_one (d : ℕ) (S : Finset (Fin d)) (a : Fin d → ℝ) :
    ‖prodCoordHalfLineLp d S a‖ ≤ 1 := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  refine (eLpNorm_congr_ae (coeFn_prodCoordHalfLineLp d S a)).le.trans ?_
  rw [eLpNorm_exponent_top (memLp_prodCoordHalfLineInd d S a).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound
    (Eventually.of_forall (norm_prodCoordHalfLineInd_le_one d S a))

/-- The empty product of half-line symbols is almost everywhere `1`. -/
lemma prodCoordHalfLineLp_empty (d : ℕ) (a : Fin d → ℝ) :
    (prodCoordHalfLineLp d ∅ a : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun _ ↦ 1 := by
  filter_upwards [coeFn_prodCoordHalfLineLp d ∅ a] with ξ hξ
  simp [hξ, prodCoordHalfLineInd]

/-- Inserting a coordinate $k \notin S$ multiplies `prodCoordHalfLineLp` by `coordHalfLineLp`. -/
lemma prodCoordHalfLineLp_insert (d : ℕ) {S : Finset (Fin d)} {k : Fin d}
    (hk : k ∉ S) (a : Fin d → ℝ) :
    prodCoordHalfLineLp d (insert k S) a =
      (coordHalfLineLp d k (a k) • prodCoordHalfLineLp d S a :
        Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  apply Lp.ext
  filter_upwards [coeFn_prodCoordHalfLineLp d (insert k S) a,
    Lp.coeFn_lpSMul (r := ∞) (coordHalfLineLp d k (a k)) (prodCoordHalfLineLp d S a),
    coeFn_coordHalfLineLp d k (a k), coeFn_prodCoordHalfLineLp d S a] with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply', h3, h4, prodCoordHalfLineInd_apply, prodCoordHalfLineInd_apply,
    Finset.prod_insert hk, smul_eq_mul]

/-- The $L^\infty$ indicator of the positive orthant $(0, \infty)^d \subset \mathbb{R}^d$. -/
def posOrthantLp (d : ℕ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  prodCoordHalfLineLp d Finset.univ (fun _ ↦ 0)

/-- Definitional unfolding of `posOrthantLp`. -/
lemma posOrthantLp_def (d : ℕ) :
    posOrthantLp d = prodCoordHalfLineLp d Finset.univ (fun _ ↦ 0) := by rfl

/-- Almost-everywhere evaluation of `posOrthantLp`. -/
lemma coeFn_posOrthantLp (d : ℕ) :
    (posOrthantLp d : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ∏ k : Fin d, halfLineIndicator 0 (ξ k) :=
  coeFn_prodCoordHalfLineLp d Finset.univ (fun _ ↦ 0)

/-- Decomposition of an $L^2$ Fourier multiplier into $2^d$ sign-flipped positive-orthant pieces. -/
lemma sum_orthant_compMeasurePreserving_fourierMultiplierCLM {d : ℕ}
    (mLp : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp.fourierMultiplierCLM ℂ mLp f =
      ∑ σ : Fin d → Bool,
        Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving
          (Lp.fourierMultiplierCLM ℂ
            (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving mLp)
            (Lp.fourierMultiplierCLM ℂ (posOrthantLp d)
              (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving f))) := by
  have hterm : ∀ σ : Fin d → Bool,
      Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving
        (Lp.fourierMultiplierCLM ℂ
          (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving mLp)
          (Lp.fourierMultiplierCLM ℂ (posOrthantLp d)
            (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving f))) =
      Lp.fourierMultiplierCLM ℂ
        (mLp • Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving
          (posOrthantLp d) : Lp ℂ ∞ volume) f := fun σ ↦ by
    rw [Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
      compMeasurePreserving_fourierMultiplierCLM]
    have hcomp_f : Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving
        (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving f) = f := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving f)
          (signFlip d σ).measurePreserving,
        (signFlip d σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving f (signFlip d σ).measurePreserving)] with x h1 h2
      rw [h1, h2]
      exact congrArg (f : EuclideanSpace ℝ (Fin d) → ℂ) (signFlip_self σ x)
    rw [hcomp_f]
    refine congrArg (fun u ↦ Lp.fourierMultiplierCLM ℂ u f) ?_
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving mLp •
          posOrthantLp d : Lp ℂ ∞ volume)
        (signFlip d σ).measurePreserving,
      (signFlip d σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_lpSMul (r := ∞)
          (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving mLp)
          (posOrthantLp d)),
      Lp.coeFn_lpSMul (r := ∞) mLp
        (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving (posOrthantLp d)),
      Lp.coeFn_compMeasurePreserving (posOrthantLp d) (signFlip d σ).measurePreserving,
      (signFlip d σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving mLp (signFlip d σ).measurePreserving)]
      with ξ h1 h2 h3 h4 h5
    simp only [Function.comp_apply] at h5
    rw [h1, h2, Function.comp_apply, Pi.smul_apply', h5, signFlip_self, h3, Pi.smul_apply', h4,
      Function.comp_apply]
  simp_rw [hterm]
  rw [← sum_apply, ← Lp.fourierMultiplierCLM_sum]
  refine congrArg (fun u ↦ Lp.fourierMultiplierCLM ℂ u f) ?_
  apply Lp.ext
  have hall : ∀ᵐ ξ : EuclideanSpace ℝ (Fin d), ∀ σ : Fin d → Bool,
      ((mLp • Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving
        (posOrthantLp d) : Lp ℂ ∞ volume) : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      mLp ξ * ∏ k : Fin d, halfLineIndicator 0 (signFlip d σ ξ k) :=
    ae_all_iff.2 fun σ ↦ by
      filter_upwards [Lp.coeFn_lpSMul (r := ∞) mLp
          (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving
            (posOrthantLp d)),
        Lp.coeFn_compMeasurePreserving (posOrthantLp d) (signFlip d σ).measurePreserving,
        (signFlip d σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp
          (coeFn_posOrthantLp d)] with ξ h1 h2 h3
      rw [h1, Pi.smul_apply', h2, h3, Function.comp_apply, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun σ : Fin d → Bool ↦
        (mLp • Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving
          (posOrthantLp d) : Lp ℂ ∞ volume)),
    hall, ae_mem_nonZeroCoordSet d] with ξ hsum hσ hnz
  rw [hsum]
  have hrew : ∑ σ : Fin d → Bool,
        ((mLp • Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving
          (posOrthantLp d) : Lp ℂ ∞ volume) : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      mLp ξ * ∑ σ : Fin d → Bool, ∏ k : Fin d, halfLineIndicator 0 (signFlip d σ ξ k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ hσ σ
  rw [hrew]
  let σ₀ : Fin d → Bool := fun k ↦ decide (ξ k < 0)
  have hsum1 : ∑ σ : Fin d → Bool, ∏ k : Fin d, halfLineIndicator 0 (signFlip d σ ξ k) = 1 := by
    rw [Finset.sum_eq_single σ₀]
    · refine Finset.prod_eq_one fun k _ ↦ ?_
      have hk : ξ k ≠ 0 := mem_nonZeroCoordSet.1 hnz k
      by_cases hneg : ξ k < 0
      · simp [σ₀, hneg, halfLineIndicator_apply, Left.neg_pos_iff.2 hneg]
      · have hpos : 0 < ξ k := lt_of_le_of_ne (not_lt.1 hneg) hk.symm
        simp [σ₀, hneg, halfLineIndicator_apply, hpos]
    · intro σ _ hne
      obtain ⟨k, hk⟩ : ∃ k : Fin d, σ k ≠ σ₀ k := by
        by_contra hall'; push Not at hall'; exact hne (funext hall')
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      have hnz_k : ξ k ≠ 0 := mem_nonZeroCoordSet.1 hnz k
      by_cases hneg : ξ k < 0
      · have hσk : σ k = false := by
          cases h : σ k
          · rfl
          · exfalso; exact hk (by simp [σ₀, hneg, h])
        simp [hσk, halfLineIndicator_apply, not_lt.2 hneg.le]
      · have hpos : 0 < ξ k := lt_of_le_of_ne (not_lt.1 hneg) hnz_k.symm
        have hσk : σ k = true := by
          cases h : σ k
          · exfalso; exact hk (by simp [σ₀, hneg, h])
          · rfl
        simp [hσk, halfLineIndicator_apply, not_lt.2 (neg_nonpos.2 hpos.le)]
    · intro h; exact absurd (Finset.mem_univ σ₀) h
  rw [hsum1, mul_one]

end OrthantReduction

/-! ### Probability cube measure and $d$-fold FTC on positive dyadic boxes -/

section CubeMeasureAndFTC

/-- Normalized uniform probability measure on $[1, 4] \subset \mathbb{R}$. -/
def cubeMeas1 : Measure ℝ :=
  (3 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (1 : ℝ) 4)

/-- Definitional unfolding of `cubeMeas1`. -/
lemma cubeMeas1_def :
    cubeMeas1 = (3 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (1 : ℝ) 4) := by rfl

/-- `cubeMeas1` is a probability measure on $\mathbb{R}$. -/
lemma isProbabilityMeasure_cubeMeas1 : IsProbabilityMeasure cubeMeas1 := by
  refine ⟨?_⟩
  rw [cubeMeas1_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Normalized product probability measure on $[1, 4]^d \subset \mathbb{R}^d$. -/
def cubeMeas (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ cubeMeas1

/-- Definitional unfolding of `cubeMeas`. -/
lemma cubeMeas_def (d : ℕ) :
    cubeMeas d = Measure.pi fun _ : Fin d ↦ cubeMeas1 := by rfl

/-- `cubeMeas d` is a probability measure on $\mathrm{Fin}\,d \to \mathbb{R}$. -/
lemma isProbabilityMeasure_cubeMeas (d : ℕ) : IsProbabilityMeasure (cubeMeas d) :=
  let _ : IsProbabilityMeasure cubeMeas1 := isProbabilityMeasure_cubeMeas1
  Measure.pi.instIsProbabilityMeasure _

/-- The compact cube $[1, 4]^d \subset \mathrm{Fin}\,d \to \mathbb{R}$. -/
def cubeSet (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (1 : ℝ) 4

/-- Definitional unfolding of `cubeSet`. -/
lemma cubeSet_def (d : ℕ) :
    cubeSet d = Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (1 : ℝ) 4 := by rfl

/-- The cube $[1, 4]^d$ is compact. -/
lemma isCompact_cubeSet (d : ℕ) : IsCompact (cubeSet d) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Almost every point with respect to `cubeMeas d` belongs to `cubeSet d`. -/
lemma ae_mem_cubeSet (d : ℕ) : ∀ᵐ t ∂(cubeMeas d), t ∈ cubeSet d := by
  let _ : IsProbabilityMeasure cubeMeas1 := isProbabilityMeasure_cubeMeas1
  let _ : IsProbabilityMeasure (cubeMeas d) := isProbabilityMeasure_cubeMeas d
  rw [ae_iff]
  have hcompl : {t : Fin d → ℝ | ¬ t ∈ cubeSet d} = (cubeSet d)ᶜ := rfl
  rw [hcompl, cubeSet_def, prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
  rw [cubeMeas_def, Measure.pi_pi]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [cubeMeas1_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_cubeMeas1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ u, f u ∂cubeMeas1 = (3 : ℝ)⁻¹ • ∫ u in Set.Icc (1 : ℝ) 4, f u := by
  rw [cubeMeas1_def, integral_smul_measure]
  norm_num

private lemma update_eq_piFinSuccAbove_symm {n : ℕ} (k : Fin (n + 1))
    (t : Fin (n + 1) → ℝ) (u : ℝ) :
    Function.update t k u =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm
        (u, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k t).2) := by
  ext j
  by_cases hj : j = k
  · subst hj; simp
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [hj]
    rfl

private lemma integral_integral_update_cubeMeas {d : ℕ} (k : Fin d)
    {F : (Fin d → ℝ) → ℝ} (hF : Integrable F (cubeMeas d)) :
    (∫ t, (∫ u, F (Function.update t k u) ∂cubeMeas1) ∂(cubeMeas d)) =
      ∫ t, F t ∂(cubeMeas d) := by
  cases d with
  | zero => exact Fin.elim0 k
  | succ n =>
    let _ : IsProbabilityMeasure cubeMeas1 := isProbabilityMeasure_cubeMeas1
    let _ : IsProbabilityMeasure (cubeMeas n) := isProbabilityMeasure_cubeMeas n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
    have hmp : MeasurePreserving e (cubeMeas (n + 1)) (cubeMeas1.prod (cubeMeas n)) :=
      measurePreserving_piFinSuccAbove (fun _ ↦ cubeMeas1) k
    have hF' : Integrable (F ∘ e.symm) (cubeMeas1.prod (cubeMeas n)) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hF
    simp_rw [update_eq_piFinSuccAbove_symm k]
    have hcomp_eq : (∫ t, (∫ u, F (e.symm (u, (e t).2)) ∂cubeMeas1) ∂(cubeMeas (n + 1))) =
        ∫ p : ℝ × (Fin n → ℝ), (∫ u, F (e.symm (u, p.2)) ∂cubeMeas1)
          ∂(cubeMeas1.prod (cubeMeas n)) :=
      hmp.integral_comp (g := fun p : ℝ × (Fin n → ℝ) ↦ ∫ u, F (e.symm (u, p.2)) ∂cubeMeas1)
        e.measurableEmbedding
    rw [hcomp_eq]
    have hinner_int : Integrable
        (fun p : ℝ × (Fin n → ℝ) ↦ ∫ u, F (e.symm (u, p.2)) ∂cubeMeas1)
        (cubeMeas1.prod (cubeMeas n)) := hF'.integral_prod_right.comp_snd cubeMeas1
    rw [integral_prod _ hinner_int]
    dsimp only
    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
      ← integral_prod_symm (fun p : ℝ × (Fin n → ℝ) ↦ F (e.symm p)) hF',
      hmp.symm.integral_comp (g := F) e.symm.measurableEmbedding]

private lemma ftc_1d_cubeMeas1 {g g' : ℝ → ℝ} {a ξ : ℝ} (ha : 0 < a)
    (hξ1 : a < ξ) (hξ2 : ξ ≤ 4 * a)
    (hderiv : ∀ u ∈ Set.Icc a (4 * a), HasDerivAt g (g' u) u)
    (hcont : ContinuousOn g' (Set.Icc a (4 * a))) :
    g ξ = g a + ∫ u, (if a * u < ξ then (3 * a) * g' (a * u) else 0) ∂cubeMeas1 := by
  have hdiv1 : 1 < ξ / a := (one_lt_div ha).2 hξ1
  have hdiv2 : ξ / a ≤ 4 := (div_le_iff₀ ha).2 (by linarith)
  have hsub : Set.uIcc a ξ ⊆ Set.Icc a (4 * a) := by
    rw [Set.uIcc_of_le hξ1.le]
    exact Set.Icc_subset_Icc_right hξ2
  have hftc : ∫ y in a..ξ, g' y = g ξ - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hderiv u (hsub hu))
      ((hcont.mono hsub).intervalIntegrable)
  have hscale : ∫ u in (1 : ℝ)..(ξ / a), a * g' (a * u) = ∫ y in a..ξ, g' y := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left g' ha.ne']
    have ha1 : a * 1 = a := mul_one a
    have ha2 : a * (ξ / a) = ξ := mul_div_cancel₀ ξ ha.ne'
    rw [ha1, ha2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hsplit : (∫ u in Set.Icc (1 : ℝ) 4, if a * u < ξ then (3 * a) * g' (a * u) else 0) =
      3 * ∫ u in (1 : ℝ)..(ξ / a), a * g' (a * u) := by
    have hae : (fun u : ℝ ↦ if a * u < ξ then (3 * a) * g' (a * u) else 0) =ᵐ[volume.restrict
        (Set.Icc (1 : ℝ) 4)]
        (Set.Ioc (1 : ℝ) (ξ / a)).indicator (fun u ↦ 3 * (a * g' (a * u))) := by
      have hne : ∀ᵐ u : ℝ, u ≠ 1 ∧ u ≠ ξ / a := by
        refine (ae_iff.2 ?_).and (ae_iff.2 ?_)
        · simp
        · simp
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with u ⟨hu1, hu2⟩ hu
      by_cases hlt : a * u < ξ
      · have hlt' : u < ξ / a := (lt_div_iff₀ ha).2 (by linarith)
        have hmem : u ∈ Set.Ioc (1 : ℝ) (ξ / a) := ⟨lt_of_le_of_ne hu.1 hu1.symm, hlt'.le⟩
        simp only [hlt, ite_true, Set.indicator_of_mem hmem]
        ring
      · have hge' : ξ / a < u := lt_of_le_of_ne ((div_le_iff₀ ha).2 (by linarith)) hu2.symm
        have hnot : u ∉ Set.Ioc (1 : ℝ) (ξ / a) := fun h ↦ not_lt.2 h.2 hge'
        simp only [hlt, ite_false, Set.indicator_of_notMem hnot]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, Measure.restrict_restrict
      measurableSet_Ioc]
    have hinter : Set.Ioc (1 : ℝ) (ξ / a) ∩ Set.Icc (1 : ℝ) 4 = Set.Ioc (1 : ℝ) (ξ / a) :=
      Set.inter_eq_left.2 fun u hu ↦ ⟨hu.1.le, hu.2.trans hdiv2⟩
    rw [hinter, ← intervalIntegral.integral_of_le hdiv1.le, intervalIntegral.integral_const_mul]
  rw [integral_cubeMeas1, hsplit, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by norm_num),
    one_mul, hscale, hftc]
  ring

private def linePt {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (u : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  x + (u - x k) • EuclideanSpace.single k 1

@[simp]
private lemma linePt_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k i : Fin d) (u : ℝ) :
    linePt x k u i = if i = k then u else x i := by
  by_cases hi : i = k
  · subst hi; simp [linePt]
  · simp [linePt, hi]

private lemma hasDerivAt_comp_linePt {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {k : Fin d} {u : ℝ}
    (hf : DifferentiableAt ℝ f (linePt x k u)) :
    HasDerivAt (fun s : ℝ ↦ f (linePt x k s)) (partialDerivEuc k f (linePt x k u)) u := by
  have hline : HasDerivAt (fun s : ℝ ↦ linePt x k s) (EuclideanSpace.single k (1 : ℝ)) u := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - x k) 1 u := (hasDerivAt_id u).sub_const (x k)
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - x k) • EuclideanSpace.single k (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single k 1) u :=
      h1.smul_const (EuclideanSpace.single k 1)
    simpa [linePt, one_smul] using h2.const_add x
  rw [partialDerivEuc_apply]
  exact hf.hasFDerivAt.comp_hasDerivAt u hline

private def partialPt {d : ℕ} (r : ℕ) (j : Fin d → ℤ) (S : Finset (Fin d))
    (t : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    if i.val < r then (if i ∈ S then (2 : ℝ) ^ (j i - 1) * t i else (2 : ℝ) ^ (j i - 1))
    else ξ i

private def boxPt {d : ℕ} (j : Fin d → ℤ) (S : Finset (Fin d))
    (t : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    if i ∈ S then (2 : ℝ) ^ (j i - 1) * t i else (2 : ℝ) ^ (j i - 1)

private lemma partialPt_self {d : ℕ} (j : Fin d → ℤ) (S : Finset (Fin d))
    (t : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    partialPt d j S t ξ = boxPt j S t := by
  ext i; simp [partialPt, boxPt]

private lemma partialPt_mem_nonZeroCoordSet {d : ℕ} (r : ℕ) (j : Fin d → ℤ)
    (S : Finset (Fin d)) {t : Fin d → ℝ} (ht : t ∈ cubeSet d)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ∀ i : Fin d, 0 < ξ i) :
    partialPt r j S t ξ ∈ nonZeroCoordSet d := by
  refine mem_nonZeroCoordSet.2 fun i ↦ ?_
  simp only [partialPt, PiLp.toLp_apply]
  split_ifs with h1 h2
  · exact (mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (ht i trivial).1)).ne'
  · exact (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j i - 1)).ne'
  · exact (hξ i).ne'

private def realBoxTerm {d : ℕ} (r : ℕ) (j : Fin d → ℤ) (S : Finset (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (t : Fin d → ℝ) : ℝ :=
  (∏ i ∈ S, 3 * (2 : ℝ) ^ (j i - 1)) * prefixDeriv r S f (partialPt r j S t ξ) *
    ∏ i ∈ S, if (2 : ℝ) ^ (j i - 1) * t i < ξ i then (1 : ℝ) else 0

private lemma integrable_realBoxTerm {d : ℕ} {r : ℕ} (hr : r ≤ d) (j : Fin d → ℤ)
    (S : Finset (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ (d : WithTop ℕ∞) f (nonZeroCoordSet d))
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ∀ i : Fin d, 0 < ξ i) :
    Integrable (realBoxTerm r j S f ξ) (cubeMeas d) := by
  let _ : IsProbabilityMeasure (cubeMeas d) := isProbabilityMeasure_cubeMeas d
  have hcont_f : ContinuousOn (prefixDeriv r S f) (nonZeroCoordSet d) :=
    (contDiffOn_prefixDeriv (isOpen_nonZeroCoordSet d) hf S r hr).continuousOn
  have hcont_pt : Continuous fun t : Fin d → ℝ ↦ partialPt r j S t ξ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    split_ifs <;> fun_prop
  have hcont_comp : ContinuousOn (fun t ↦ prefixDeriv r S f (partialPt r j S t ξ)) (cubeSet d) :=
    hcont_f.comp hcont_pt.continuousOn fun t ht ↦ partialPt_mem_nonZeroCoordSet r j S ht hξ
  obtain ⟨M, hM⟩ := (isCompact_cubeSet d).exists_bound_of_continuousOn hcont_comp
  have hmeas_comp : AEStronglyMeasurable
      (fun t ↦ prefixDeriv r S f (partialPt r j S t ξ)) (cubeMeas d) := by
    have h1 : AEStronglyMeasurable
        ((cubeSet d).indicator fun t ↦ prefixDeriv r S f (partialPt r j S t ξ)) (cubeMeas d) :=
      (aestronglyMeasurable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).2
        (hcont_comp.aestronglyMeasurable (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))
    refine h1.congr ?_
    filter_upwards [ae_mem_cubeSet d] with t ht
    exact Set.indicator_of_mem ht _
  have hmeas_ind : Measurable fun t : Fin d → ℝ ↦
      ∏ i ∈ S, if (2 : ℝ) ^ (j i - 1) * t i < ξ i then (1 : ℝ) else 0 := by
    refine Finset.measurable_prod S fun i _ ↦ ?_
    have hset : MeasurableSet {t : Fin d → ℝ | (2 : ℝ) ^ (j i - 1) * t i < ξ i} :=
      measurableSet_lt (measurable_const.mul (measurable_pi_apply i)) measurable_const
    exact Measurable.ite hset measurable_const measurable_const
  have hmeas : AEStronglyMeasurable (realBoxTerm r j S f ξ) (cubeMeas d) :=
    (aestronglyMeasurable_const.mul hmeas_comp).mul hmeas_ind.aestronglyMeasurable
  refine Integrable.of_bound hmeas
    (|∏ i ∈ S, 3 * (2 : ℝ) ^ (j i - 1)| * max M 0) ?_
  filter_upwards [ae_mem_cubeSet d] with t ht
  rw [realBoxTerm, norm_mul, norm_mul, Real.norm_eq_abs]
  have hprod_le : ‖∏ i ∈ S, if (2 : ℝ) ^ (j i - 1) * t i < ξ i then (1 : ℝ) else 0‖ ≤ 1 := by
    rw [norm_prod]
    refine prod_norm_le_one S fun i _ ↦ ?_
    split_ifs <;> simp
  calc |∏ i ∈ S, 3 * (2 : ℝ) ^ (j i - 1)| * ‖prefixDeriv r S f (partialPt r j S t ξ)‖ *
        ‖∏ i ∈ S, if (2 : ℝ) ^ (j i - 1) * t i < ξ i then (1 : ℝ) else 0‖
      ≤ |∏ i ∈ S, 3 * (2 : ℝ) ^ (j i - 1)| * max M 0 * 1 := by
        gcongr
        · exact (hM t ht).trans (le_max_left M 0)
    _ = |∏ i ∈ S, 3 * (2 : ℝ) ^ (j i - 1)| * max M 0 := mul_one _

private lemma real_ftc_dyadic_box_prefix {d : ℕ} (j : Fin d → ℤ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ (d : WithTop ℕ∞) f (nonZeroCoordSet d))
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i : Fin d, (2 : ℝ) ^ (j i - 1) < ξ i ∧ ξ i ≤ (2 : ℝ) ^ (j i + 1)) :
    ∀ r ≤ d, f ξ = ∑ S ∈ (Finset.univ.filter fun i : Fin d ↦ i.val < r).powerset,
      ∫ t, realBoxTerm r j S f ξ t ∂(cubeMeas d) := by
  let _ : IsProbabilityMeasure (cubeMeas d) := isProbabilityMeasure_cubeMeas d
  have hξpos : ∀ i : Fin d, 0 < ξ i := fun i ↦ lt_trans (by positivity) (hξ i).1
  intro r
  induction r with
  | zero =>
    intro _
    have hfilt : (Finset.univ.filter fun i : Fin d ↦ i.val < 0) = ∅ := by ext i; simp
    rw [hfilt, Finset.powerset_empty, Finset.sum_singleton]
    have hpt : ∀ t : Fin d → ℝ, partialPt 0 j ∅ t ξ = ξ := fun t ↦ by
      ext i; simp [partialPt]
    simp [realBoxTerm, prefixDeriv_zero, hpt]
  | succ r ih =>
    intro hr
    have hr' : r < d := Nat.lt_of_succ_le hr
    set k : Fin d := ⟨r, hr'⟩
    set A : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ i.val < r
    have hkA : k ∉ A := by simp [A, k]
    have hA_succ : (Finset.univ.filter fun i : Fin d ↦ i.val < r + 1) = insert k A := by
      ext i
      simp only [A, k, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext (show i.val = r from heq))
      · rintro (rfl | hlt)
        · exact Nat.lt_succ_self r
        · exact Nat.lt_succ_of_lt hlt
    rw [ih hr'.le, hA_succ, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun S₁ h₁ S₂ h₂ heq ↦ by
          have hk1 : k ∉ S₁ := fun h ↦ hkA (Finset.mem_powerset.1 h₁ h)
          have hk2 : k ∉ S₂ := fun h ↦ hkA (Finset.mem_powerset.1 h₂ h)
          rw [← Finset.erase_insert hk1, ← Finset.erase_insert hk2, heq])]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hSA : S ⊆ A := Finset.mem_powerset.1 hS
      have hkS : k ∉ S := fun h ↦ hkA (hSA h)
      have ha_pos : (0 : ℝ) < (2 : ℝ) ^ (j k - 1) := by positivity
      have h4a : 4 * (2 : ℝ) ^ (j k - 1) = (2 : ℝ) ^ (j k + 1) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
        rw [h4, ← zpow_add₀ two_ne_zero]
        congr 1; omega
      have hcd : ContDiffOn ℝ ((d - r : ℕ) : WithTop ℕ∞) (prefixDeriv r S f)
          (nonZeroCoordSet d) :=
        contDiffOn_prefixDeriv (isOpen_nonZeroCoordSet d) hf S r hr'.le
      have hcd1 : ContDiffOn ℝ (1 : WithTop ℕ∞) (prefixDeriv r S f) (nonZeroCoordSet d) :=
        hcd.of_le (by norm_cast; omega)
      have hcd_k : ContinuousOn (partialDerivEuc k (prefixDeriv r S f)) (nonZeroCoordSet d) :=
        (contDiffOn_partialDerivEuc (isOpen_nonZeroCoordSet d) k hcd1).continuousOn
      have hstep : ∀ t ∈ cubeSet d,
          realBoxTerm r j S f ξ t =
            realBoxTerm (r + 1) j S f ξ t +
              ∫ u, realBoxTerm (r + 1) j (insert k S) f ξ (Function.update t k u) ∂cubeMeas1 := by
        intro t ht
        set x := partialPt r j S t ξ
        have hxk : x k = ξ k := by simp [x, partialPt, k]
        have hline_mem : ∀ s ∈ Set.Icc ((2 : ℝ) ^ (j k - 1)) (4 * (2 : ℝ) ^ (j k - 1)),
            linePt x k s ∈ nonZeroCoordSet d := by
          intro s hs
          refine mem_nonZeroCoordSet.2 fun i ↦ ?_
          rw [linePt_apply]
          by_cases hi : i = k
          · simp [hi, (lt_of_lt_of_le ha_pos hs.1).ne']
          · simp only [hi, ite_false]
            exact mem_nonZeroCoordSet.1 (partialPt_mem_nonZeroCoordSet r j S ht hξpos) i
        have hftc := ftc_1d_cubeMeas1 ha_pos (hξ k).1 (h4a.symm ▸ (hξ k).2)
          (g := fun s ↦ prefixDeriv r S f (linePt x k s))
          (g' := fun s ↦ partialDerivEuc k (prefixDeriv r S f) (linePt x k s))
          (fun s hs ↦ hasDerivAt_comp_linePt <|
            (hcd1.differentiableOn one_ne_zero _ (hline_mem s hs)).differentiableAt
              ((isOpen_nonZeroCoordSet d).mem_nhds (hline_mem s hs)))
          (hcd_k.comp (continuous_const.add
            ((continuous_id.sub continuous_const).smul continuous_const)).continuousOn hline_mem)
        have hline_self : linePt x k (ξ k) = x := by
          ext i; rw [linePt_apply]; by_cases hi : i = k
          · subst hi; simp [hxk]
          · simp [hi]
        have hline_base : linePt x k ((2 : ℝ) ^ (j k - 1)) = partialPt (r + 1) j S t ξ := by
          ext i
          rw [linePt_apply]
          by_cases hi : i = k
          · subst hi; simp [partialPt, k, hkS]
          · have hneq : i.val ≠ r := fun h ↦ hi (Fin.ext h)
            have hiff : i.val < r ↔ i.val < r + 1 := by omega
            simp [hi, x, partialPt, hiff]
        have hline_upd : ∀ u : ℝ,
            linePt x k ((2 : ℝ) ^ (j k - 1) * u) =
              partialPt (r + 1) j (insert k S) (Function.update t k u) ξ := fun u ↦ by
          ext i
          rw [linePt_apply]
          by_cases hi : i = k
          · subst hi; simp [partialPt, k]
          · have hneq : i.val ≠ r := fun h ↦ hi (Fin.ext h)
            have hiff : i.val < r ↔ i.val < r + 1 := by omega
            simp [hi, x, partialPt, hiff]
        rw [hline_self, hline_base] at hftc
        have hpref_S : prefixDeriv (r + 1) S f = prefixDeriv r S f := by
          rw [prefixDeriv_succ hr']
          have hnot : (⟨r, hr'⟩ : Fin d) ∉ S := hkS
          simp [hnot]
        have hpref_kS : prefixDeriv (r + 1) (insert k S) f =
            partialDerivEuc k (prefixDeriv r S f) := by
          rw [prefixDeriv_succ hr']
          have hmem : (⟨r, hr'⟩ : Fin d) ∈ insert k S := Finset.mem_insert_self k S
          simp only [hmem, ite_true]
          exact congrArg (partialDerivEuc k) (prefixDeriv_insert_of_ge hr' S f)
        set cS : ℝ := ∏ i ∈ S, 3 * (2 : ℝ) ^ (j i - 1)
        set indS : ℝ := ∏ i ∈ S, if (2 : ℝ) ^ (j i - 1) * t i < ξ i then (1 : ℝ) else 0
        have hind_upd : ∀ u : ℝ,
            (∏ i ∈ insert k S,
              if (2 : ℝ) ^ (j i - 1) * Function.update t k u i < ξ i then (1 : ℝ) else 0) =
            (if (2 : ℝ) ^ (j k - 1) * u < ξ k then (1 : ℝ) else 0) * indS := fun u ↦ by
          rw [Finset.prod_insert hkS, Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hik : i ≠ k := fun h ↦ hkS (h ▸ hi)
          rw [Function.update_of_ne hik]
        change cS * prefixDeriv r S f x * indS =
          cS * prefixDeriv (r + 1) S f (partialPt (r + 1) j S t ξ) * indS +
            ∫ u, realBoxTerm (r + 1) j (insert k S) f ξ (Function.update t k u) ∂cubeMeas1
        rw [hftc, hpref_S, mul_add, add_mul]
        congr 1
        rw [← integral_const_mul, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only [realBoxTerm]
        rw [Finset.prod_insert hkS, hpref_kS, ← hline_upd u, hind_upd u]
        by_cases hlt : (2 : ℝ) ^ (j k - 1) * u < ξ k <;>
          simp only [hlt, ite_true, ite_false] <;> ring
      have hint1 : Integrable (realBoxTerm (r + 1) j S f ξ) (cubeMeas d) :=
        integrable_realBoxTerm hr j S hf hξpos
      have hint2 : Integrable (realBoxTerm (r + 1) j (insert k S) f ξ) (cubeMeas d) :=
        integrable_realBoxTerm hr j (insert k S) hf hξpos
      have hint2' : Integrable
          (fun t ↦ ∫ u, realBoxTerm (r + 1) j (insert k S) f ξ (Function.update t k u) ∂cubeMeas1)
          (cubeMeas d) := by
        cases d with
        | zero => exact Fin.elim0 k
        | succ n =>
          let _ : IsProbabilityMeasure cubeMeas1 := isProbabilityMeasure_cubeMeas1
          let _ : IsProbabilityMeasure (cubeMeas n) := isProbabilityMeasure_cubeMeas n
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
          have hmp : MeasurePreserving e (cubeMeas (n + 1)) (cubeMeas1.prod (cubeMeas n)) :=
            measurePreserving_piFinSuccAbove (fun _ ↦ cubeMeas1) k
          have hF' : Integrable ((realBoxTerm (r + 1) j (insert k S) f ξ) ∘ e.symm)
              (cubeMeas1.prod (cubeMeas n)) :=
            (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hint2
          have hcomp : (fun t ↦ ∫ u, realBoxTerm (r + 1) j (insert k S) f ξ
              (Function.update t k u) ∂cubeMeas1) =
            (fun p : ℝ × (Fin n → ℝ) ↦
              ∫ u, realBoxTerm (r + 1) j (insert k S) f ξ (e.symm (u, p.2)) ∂cubeMeas1) ∘ e := by
            funext t
            simp_rw [Function.comp_apply, update_eq_piFinSuccAbove_symm k t]
            rfl
          rw [hcomp]
          exact (hmp.integrable_comp_emb e.measurableEmbedding).2
            (hF'.integral_prod_right.comp_snd cubeMeas1)
      calc ∫ t, realBoxTerm r j S f ξ t ∂(cubeMeas d)
          = ∫ t, (realBoxTerm (r + 1) j S f ξ t +
              ∫ u, realBoxTerm (r + 1) j (insert k S) f ξ (Function.update t k u) ∂cubeMeas1)
              ∂(cubeMeas d) := by
            refine integral_congr_ae ?_
            filter_upwards [ae_mem_cubeSet d] with t ht
            exact hstep t ht
        _ = (∫ t, realBoxTerm (r + 1) j S f ξ t ∂(cubeMeas d)) +
              ∫ t, (∫ u, realBoxTerm (r + 1) j (insert k S) f ξ
                (Function.update t k u) ∂cubeMeas1) ∂(cubeMeas d) :=
            integral_add hint1 hint2'
        _ = (∫ t, realBoxTerm (r + 1) j S f ξ t ∂(cubeMeas d)) +
              ∫ t, realBoxTerm (r + 1) j (insert k S) f ξ t ∂(cubeMeas d) := by
            rw [integral_integral_update_cubeMeas k hint2]
    · rw [Finset.disjoint_left]
      intro S hS hIm
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.1 hIm
      exact hkA (Finset.mem_powerset.1 hS (Finset.mem_insert_self k T))

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Continuous coordinatewise clamping onto $[1, 4]^d$. -/
def clamp14 {d : ℕ} (t : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ max 1 (min 4 (t k))

/-- Continuity of `clamp14`. -/
lemma continuous_clamp14 (d : ℕ) : Continuous (clamp14 (d := d)) :=
  continuous_pi fun k ↦ continuous_const.max (continuous_const.min (continuous_apply k))

/-- `clamp14 t` always lies in `cubeSet d`. -/
lemma clamp14_mem_cubeSet {d : ℕ} (t : Fin d → ℝ) : clamp14 t ∈ cubeSet d := fun k _ ↦
  ⟨le_max_left 1 _, max_le (by norm_num) (min_le_left 4 _)⟩

/-- `clamp14` is the identity on `cubeSet d`. -/
lemma clamp14_eq_of_mem {d : ℕ} {t : Fin d → ℝ} (ht : t ∈ cubeSet d) :
    clamp14 t = t := funext fun k ↦ by
  have hk := ht k trivial
  rw [clamp14, min_eq_right hk.2, max_eq_right hk.1]

/-- Dyadic cutpoint coordinate $k \mapsto 2^{j_k - 1} \mathrm{clamp14}(t)_k$. -/
def cutPt {d : ℕ} (j : Fin d → ℤ) (t : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ (2 : ℝ) ^ (j k - 1) * clamp14 t k

/-- Coordinate evaluation of `cutPt`. -/
lemma cutPt_apply {d : ℕ} (j : Fin d → ℤ) (t : Fin d → ℝ) (k : Fin d) :
    cutPt j t k = (2 : ℝ) ^ (j k - 1) * clamp14 t k := by rfl

/-- Bounded continuous derivative weight appearing in the $d$-fold FTC expansion on dyadic box
$\mathbf{j}$ for subset $S$. -/
def blockWeight {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (j : Fin d → ℤ) (S : Finset (Fin d)) (t : Fin d → ℝ) : ℂ :=
  ((∏ k ∈ S, 3 * (2 : ℝ) ^ (j k - 1) : ℝ) : ℂ) *
    complexMultiIndexPartialDeriv (binIdx S) m (boxPt j S (clamp14 t))

/-- Continuity of `blockWeight m j S` on all of $\mathrm{Fin}\,d \to \mathbb{R}$. -/
lemma continuous_blockWeight {d : ℕ} {B : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : SatisfiesLizorkinSymbolBound d 0 B m) (j : Fin d → ℤ) (S : Finset (Fin d)) :
    Continuous (blockWeight m j S) := by
  obtain ⟨_, _, _, _, hcd, _⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
  have hre : ContDiffOn ℝ (d : WithTop ℕ∞) (fun y ↦ (m y).re) (nonZeroCoordSet d) :=
    Complex.reCLM.contDiff.comp_contDiffOn hcd
  have him : ContDiffOn ℝ (d : WithTop ℕ∞) (fun y ↦ (m y).im) (nonZeroCoordSet d) :=
    Complex.imCLM.contDiff.comp_contDiffOn hcd
  have hre_cont : ContinuousOn (multiIndexPartialDerivEuc (binIdx S) fun y ↦ (m y).re)
      (nonZeroCoordSet d) := by
    rw [← prefixDeriv_self]
    exact (contDiffOn_prefixDeriv (isOpen_nonZeroCoordSet d) hre S d le_rfl).continuousOn
  have him_cont : ContinuousOn (multiIndexPartialDerivEuc (binIdx S) fun y ↦ (m y).im)
      (nonZeroCoordSet d) := by
    rw [← prefixDeriv_self]
    exact (contDiffOn_prefixDeriv (isOpen_nonZeroCoordSet d) him S d le_rfl).continuousOn
  have hpt_cont : Continuous fun t : Fin d → ℝ ↦ boxPt j S (clamp14 t) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
    split_ifs
    · exact continuous_const.mul ((continuous_apply k).comp (continuous_clamp14 d))
    · exact continuous_const
  have hpt_mem : ∀ t : Fin d → ℝ, boxPt j S (clamp14 t) ∈ nonZeroCoordSet d := fun t ↦ by
    refine mem_nonZeroCoordSet.2 fun k ↦ ?_
    simp only [boxPt, PiLp.toLp_apply]
    split_ifs
    · exact (mul_pos (by positivity)
        (lt_of_lt_of_le zero_lt_one ((clamp14_mem_cubeSet t) k trivial).1)).ne'
    · exact (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j k - 1)).ne'
  have hcre : Continuous fun t ↦
      multiIndexPartialDerivEuc (binIdx S) (fun y ↦ (m y).re) (boxPt j S (clamp14 t)) :=
    hre_cont.comp_continuous hpt_cont hpt_mem
  have hcim : Continuous fun t ↦
      multiIndexPartialDerivEuc (binIdx S) (fun y ↦ (m y).im) (boxPt j S (clamp14 t)) :=
    him_cont.comp_continuous hpt_cont hpt_mem
  unfold blockWeight
  simp_rw [complexMultiIndexPartialDeriv_def]
  exact continuous_const.mul
    ((Complex.continuous_ofReal.comp hcre).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hcim)))

/-- Uniform pointwise bound $\| \mathrm{blockWeight}\,m\,j\,S\,t \| \le 3^d B$. -/
lemma norm_blockWeight_le {d : ℕ} {B : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : SatisfiesLizorkinSymbolBound d 0 B m) (j : Fin d → ℤ) (S : Finset (Fin d))
    (t : Fin d → ℝ) :
    ‖blockWeight m j S t‖ ≤ (3 : ℝ) ^ d * B := by
  obtain ⟨_, _, hB0, _, _, hderiv⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
  set η := boxPt j S (clamp14 t)
  have hη : η ∈ nonZeroCoordSet d := by
    refine mem_nonZeroCoordSet.2 fun k ↦ ?_
    simp only [η, boxPt, PiLp.toLp_apply]
    split_ifs
    · exact (mul_pos (by positivity)
        (lt_of_lt_of_le zero_lt_one ((clamp14_mem_cubeSet t) k trivial).1)).ne'
    · exact (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j k - 1)).ne'
  have hbound := hderiv (binIdx S) (isBinaryMultiIndex_binIdx S) η hη
  have hprod_le : (∏ k ∈ S, (2 : ℝ) ^ (j k - 1)) ≤
      ∏ k : Fin d, |η k| ^ (0 + (binIdx S k : ℝ)) := by
    have hrew : (∏ k : Fin d, |η k| ^ (0 + (binIdx S k : ℝ))) = ∏ k ∈ S, |η k| := by
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        simp [binIdx, hk]
      · intro k _ hk
        simp [binIdx, hk]
    rw [hrew]
    refine prod_le_prod_real S (fun _ _ ↦ by positivity) fun k hk ↦ ?_
    have h1 : (1 : ℝ) ≤ clamp14 t k := ((clamp14_mem_cubeSet t) k trivial).1
    have hpos : 0 < (2 : ℝ) ^ (j k - 1) * clamp14 t k :=
      mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one h1)
    simp only [η, boxPt, PiLp.toLp_apply, hk, ite_true, abs_of_pos hpos]
    exact le_mul_of_one_le_right (by positivity) h1
  have hpow3 : (3 : ℝ) ^ S.card ≤ (3 : ℝ) ^ d := by
    have hcard : S.card ≤ d := by
      simpa using Finset.card_le_univ S
    exact pow_le_pow_right₀ (by norm_num) hcard
  rw [blockWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity), Finset.prod_mul_distrib,
    Finset.prod_const, mul_assoc]
  calc (3 : ℝ) ^ S.card * ((∏ k ∈ S, (2 : ℝ) ^ (j k - 1)) *
          ‖complexMultiIndexPartialDeriv (binIdx S) m η‖)
      ≤ (3 : ℝ) ^ S.card * ((∏ k : Fin d, |η k| ^ (0 + (binIdx S k : ℝ))) *
          ‖complexMultiIndexPartialDeriv (binIdx S) m η‖) := by gcongr
    _ ≤ (3 : ℝ) ^ S.card * B := by gcongr
    _ ≤ (3 : ℝ) ^ d * B := mul_le_mul_of_nonneg_right hpow3 hB0

/-- **$d$-fold FTC representation on positive dyadic boxes**: for every $\xi$ in the positive
dyadic box $\prod_k (2^{j_k - 1}, 2^{j_k + 1}]$, $m(\xi)$ equals the sum over subsets $S$ of the
`cubeMeas d` average of `blockWeight m j S t * prodCoordHalfLineInd d S (cutPt j t) ξ`. -/
lemma complex_ftc_dyadic_box {d : ℕ} {B : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : SatisfiesLizorkinSymbolBound d 0 B m) (j : Fin d → ℤ)
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ i : Fin d, (2 : ℝ) ^ (j i - 1) < ξ i ∧ ξ i ≤ (2 : ℝ) ^ (j i + 1)) :
    m ξ = ∑ S : Finset (Fin d),
      ∫ t, blockWeight m j S t * prodCoordHalfLineInd d S (cutPt j t) ξ ∂(cubeMeas d) := by
  obtain ⟨_, _, _, _, hcd, _⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
  have hre_cd : ContDiffOn ℝ (d : WithTop ℕ∞) (fun y ↦ (m y).re) (nonZeroCoordSet d) :=
    Complex.reCLM.contDiff.comp_contDiffOn hcd
  have him_cd : ContDiffOn ℝ (d : WithTop ℕ∞) (fun y ↦ (m y).im) (nonZeroCoordSet d) :=
    Complex.imCLM.contDiff.comp_contDiffOn hcd
  have hre := real_ftc_dyadic_box_prefix j hre_cd hξ d le_rfl
  have him := real_ftc_dyadic_box_prefix j him_cd hξ d le_rfl
  have hpow : (Finset.univ.filter fun i : Fin d ↦ i.val < d).powerset = Finset.univ := by
    ext S; simp
  rw [hpow] at hre him
  have hterm : ∀ S : Finset (Fin d),
      ((∫ t, realBoxTerm d j S (fun y ↦ (m y).re) ξ t ∂(cubeMeas d) : ℝ) : ℂ) +
        Complex.I * ((∫ t, realBoxTerm d j S (fun y ↦ (m y).im) ξ t ∂(cubeMeas d) : ℝ) : ℂ) =
      ∫ t, blockWeight m j S t * prodCoordHalfLineInd d S (cutPt j t) ξ ∂(cubeMeas d) := by
    intro S
    have hξpos : ∀ i : Fin d, 0 < ξ i := fun i ↦ lt_trans (by positivity) (hξ i).1
    have hint_re : Integrable (realBoxTerm d j S (fun y ↦ (m y).re) ξ) (cubeMeas d) :=
      integrable_realBoxTerm le_rfl j S hre_cd hξpos
    have hint_im : Integrable (realBoxTerm d j S (fun y ↦ (m y).im) ξ) (cubeMeas d) :=
      integrable_realBoxTerm le_rfl j S him_cd hξpos
    have hofReal_re :
        ((∫ t, realBoxTerm d j S (fun y ↦ (m y).re) ξ t ∂(cubeMeas d) : ℝ) : ℂ) =
          ∫ t, ((realBoxTerm d j S (fun y ↦ (m y).re) ξ t : ℝ) : ℂ) ∂(cubeMeas d) :=
      (Complex.ofRealCLM.integral_comp_comm hint_re).symm
    have hofReal_im :
        ((∫ t, realBoxTerm d j S (fun y ↦ (m y).im) ξ t ∂(cubeMeas d) : ℝ) : ℂ) =
          ∫ t, ((realBoxTerm d j S (fun y ↦ (m y).im) ξ t : ℝ) : ℂ) ∂(cubeMeas d) :=
      (Complex.ofRealCLM.integral_comp_comm hint_im).symm
    have hint_re_c : Integrable (fun t ↦ (realBoxTerm d j S (fun y ↦ (m y).re) ξ t : ℂ))
        (cubeMeas d) := Complex.ofRealCLM.integrable_comp hint_re
    have hint_im_c : Integrable (fun t ↦ (realBoxTerm d j S (fun y ↦ (m y).im) ξ t : ℂ))
        (cubeMeas d) := Complex.ofRealCLM.integrable_comp hint_im
    rw [hofReal_re, hofReal_im, ← integral_const_mul,
      ← integral_add hint_re_c (hint_im_c.const_mul Complex.I)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_cubeSet d] with t ht
    have hind : prodCoordHalfLineInd d S (cutPt j t) ξ =
        ((∏ i ∈ S, if (2 : ℝ) ^ (j i - 1) * t i < ξ i then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      rw [prodCoordHalfLineInd_apply, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [cutPt_apply, clamp14_eq_of_mem ht]
      by_cases hlt : (2 : ℝ) ^ (j i - 1) * t i < ξ i <;>
        simp [halfLineIndicator_apply, hlt]
    rw [blockWeight, clamp14_eq_of_mem ht, hind, complexMultiIndexPartialDeriv_def,
      realBoxTerm, realBoxTerm, prefixDeriv_self, prefixDeriv_self, partialPt_self]
    push_cast
    ring
  calc m ξ
      = ((m ξ).re : ℂ) + Complex.I * ((m ξ).im : ℂ) := by
          rw [mul_comm Complex.I]; exact (Complex.re_add_im (m ξ)).symm
    _ = ∑ S : Finset (Fin d),
          (((∫ t, realBoxTerm d j S (fun y ↦ (m y).re) ξ t ∂(cubeMeas d) : ℝ) : ℂ) +
            Complex.I *
              ((∫ t, realBoxTerm d j S (fun y ↦ (m y).im) ξ t ∂(cubeMeas d) : ℝ) : ℂ)) := by
        rw [hre, him, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
    _ = ∑ S : Finset (Fin d),
          ∫ t, blockWeight m j S t * prodCoordHalfLineInd d S (cutPt j t) ξ ∂(cubeMeas d) :=
        Finset.sum_congr rfl fun S _ ↦ hterm S

end CubeMeasureAndFTC

end TauCeti.PDE
