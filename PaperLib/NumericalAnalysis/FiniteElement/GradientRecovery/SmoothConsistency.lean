module

public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.PatchBoundedness
public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.InterpolationError

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Smooth and Sobolev `H^{r+2}` Consistency of Cartesian PPR Gradient Recovery

Establishes optimal `O(h^{r+1})` consistency estimates for arbitrary-degree `r ≥ 1` Cartesian
Polynomial-Preserving Recovery (`cartesianPPR`) on aspect-ratio-bounded `d`-dimensional
hyperrectangle meshes in the smooth `C^{r+2}` and supercritical `H^{r+2}` (`d < 2(r + 2)`) regimes:

1. `C^m` to `W^{m, 2}(U)` embedding helpers (`contDiffToWkp`, `value_contDiffToWkp_ae`,
   `contDiffToWkp_eq_smoothToWkp`, `iteratedGradient_zero_contDiffToWkp_ae`) on bounded open sets.
2. Global `C^{r+2}(\overline{Ω})` functions in every dimension `d ≥ 1` via cellwise super-patch
   multivariate Taylor polynomials (`exists_cartesianPPR_smooth_consistency_const`).
3. Sobolev `H^{r+2}(Ω)` functions in the supercritical regime `d < 2(r + 2)` via Bramble–Hilbert
   polynomial approximation and unit-cube `H^{r+2} ↪ C^0` embeddings on cell super-patches
   (`exists_cartesianPPR_h_consistency_const`).

## Main declarations

* Smooth embedding helper: `FiniteElement.exists_wkp_of_contDiff_nat_of_isBounded`,
  `FiniteElement.contDiffToWkp`, `FiniteElement.value_contDiffToWkp_ae`,
  `FiniteElement.contDiffToWkp_eq_smoothToWkp`,
  `FiniteElement.iteratedGradient_zero_contDiffToWkp_ae`.
* Smooth & `H^{r+2}` consistency estimates:
  `FiniteElement.exists_cartesianPPR_smooth_consistency_const`,
  `FiniteElement.exists_cartesianPPR_h_consistency_const`.

## References

* Ferhat Sindy, Annalisa Buffa, Marco Picasso, *A Recovery-Based Error Indicator for Finite
  Difference Methods*, arXiv:2601.11308 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace FiniteElement

/-! ### 0. `C^m` Sobolev Embeddings & Bridge Lemmas -/

section SmoothToWkpBridge

/-- Membership in `W^{m, 2}(U)` of every `C^m` function on `ℝ^n` restricted to a bounded open
set `U`. -/
theorem exists_wkp_of_contDiff_nat_of_isBounded {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (m : ℕ) f) :
    ∃ u : TauCeti.Wkp volume U 2 m,
      (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U] f :=
  TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact m isOpen_univ hf.contDiffOn
    hUb.isCompact_closure subset_closure (subset_univ _)

/-- Canonical `W^{m, 2}(U)` element associated to a `C^m` function `f` on `ℝ^n` over a bounded
open set `U`. -/
def contDiffToWkp {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ (m : ℕ) f) :
    TauCeti.Wkp volume U 2 m :=
  (exists_wkp_of_contDiff_nat_of_isBounded hUb m hf).choose

/-- Almost-everywhere equality between `TauCeti.Wkp.value m (contDiffToWkp U hUb m f hf)` and
`f` on `U`. -/
theorem value_contDiffToWkp_ae {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ (m : ℕ) f) :
    (TauCeti.Wkp.value m (contDiffToWkp U hUb m f hf) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict U] f :=
  (exists_wkp_of_contDiff_nat_of_isBounded hUb m hf).choose_spec

/-- Compatibility of `contDiffToWkp` with `smoothToWkp` for `C^∞` functions on `ℝ^n`. -/
theorem contDiffToWkp_eq_smoothToWkp {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    contDiffToWkp U hUb m f (hf.of_le (by simp)) = smoothToWkp U hUb m f hf :=
  TauCeti.Wkp.ext m (Lp.ext ((value_contDiffToWkp_ae U hUb m f _).trans
    (value_smoothToWkp_ae U hUb m f hf).symm))

/-- Almost-everywhere agreement of the weak gradient of `contDiffToWkp U hUb 1 f hf` with the
classical gradient `∇ f` on `U`. -/
theorem iteratedGradient_zero_contDiffToWkp_ae {n : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ (1 : ℕ) f) :
    (TauCeti.Wkp.iteratedGradient 0 (contDiffToWkp U hUb 1 f hf) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict U] ∇ f := by
  simpa only [TauCeti.iteratedGradientChain_zero] using
    TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (contDiffToWkp U hUb 1 f hf)
      hf.contDiffOn (value_contDiffToWkp_ae U hUb 1 f hf)

end SmoothToWkpBridge

/-! ### 1. Shared Cellwise `L^2` Helpers & Smooth `C^{r+2}` Consistency -/

section SmoothConsistency

private lemma cellSuperPatchLower_lt_upper' {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (α : CartesianCellIdx M) (k : Fin d) :
    cellSuperPatchLower a b M α k < cellSuperPatchUpper a b M α k := by
  rw [← sub_pos, cellSuperPatchUpper_sub_cellSuperPatchLower]
  have hMk : (0 : ℝ) < M k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (α k).isLt)
  have hw : (0 : ℝ) < cellSuperPatchWidth1D (M k) (α k).val := by
    have := two_le_cellSuperPatchWidth1D (M k) (α k).val; exact_mod_cast (by omega : 0 < _)
  exact mul_pos hw (div_pos (sub_pos.mpr (hab k)) hMk)

private lemma eLpNorm_two_toReal_le_of_ae_bound {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    (s : Opens (EuclideanSpace ℝ (Fin d)))
    (hs : volume (s : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin d) → G} (hf : AEStronglyMeasurable f (volume.restrict (s : Set _)))
    {B : ℝ} (hB_nn : 0 ≤ B) (hbd : ∀ᵐ x ∂volume.restrict (s : Set _), ‖f x‖ ≤ B) :
    (eLpNorm f 2 (volume.restrict (s : Set _))).toReal ≤
      √(volume.real (s : Set (EuclideanSpace ℝ (Fin d)))) * B := by
  let μ := volume.restrict (s : Set (EuclideanSpace ℝ (Fin d)))
  have hμ : μ Set.univ = ENNReal.ofReal (volume.real (s : Set (EuclideanSpace ℝ (Fin d)))) := by
    simp [μ, measureReal_def, ENNReal.ofReal_toReal hs]
  have hto := ENNReal.toReal_mono (by
    rw [hμ]; exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) (eLpNorm_le_of_ae_bound (p := 2) hf hbd)
  rw [hμ, ENNReal.toReal_ofNat, ENNReal.toReal_mul,
    ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg measureReal_nonneg _), ENNReal.toReal_ofReal hB_nn]
    at hto
  rwa [Real.sqrt_eq_rpow, one_div]

private lemma eLpNorm_two_toReal_sub_le {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f g : EuclideanSpace ℝ (Fin d) → G}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (f - g) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (MeasureTheory.eLpNorm_sub_le (p := 2) (μ := μ) (f := f) (g := g) (by norm_num))
  rwa [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at h

private lemma lp_norm_sq_openBox_eq_sum_meshCell {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    {a b : Fin d → ℝ} {M : Fin d → ℕ} (hab : ∀ k, a k < b k) (hM1 : ∀ k, 1 ≤ M k)
    (F : Lp G 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖F‖ ^ 2 = ∑ α : CartesianCellIdx M,
      (eLpNorm F 2 (volume.restrict (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d))))).toReal ^
        2 := by
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq F,
    setIntegral_openBox_eq_sum_meshCell hab hM1 ((Lp.memLp F).integrable_norm_pow two_ne_zero)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hmem : MemLp F 2 (volume.restrict (meshCell a b M α : Set _)) :=
    (Lp.memLp F).mono_measure (Measure.restrict_mono (meshCell_le hab α) le_rfl)
  rw [← MeasureTheory.MemLp.norm_toLp_sq hmem, MeasureTheory.Lp.norm_toLp]

private lemma sum_meshCell_volume_real {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (hM1 : ∀ k, 1 ≤ M k) :
    ∑ α : CartesianCellIdx M,
      volume.real (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d))) =
      ∏ k : Fin d, (b k - a k) := by
  have hs := setIntegral_openBox_eq_sum_meshCell hab hM1
    (integrableOn_const (volume_openBox_ne_top a b) : IntegrableOn (fun _ ↦ (1 : ℝ)) _ _)
  simpa only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    volume_openBox_of_le (fun k ↦ (hab k).le),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun k _ ↦ (sub_pos.mpr (hab k)).le)] using hs.symm

private lemma multilinear_diag_mem_totalDegreePolySubmodule {d m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ A (fun _ ↦ x)) ∈ totalDegreePolySubmodule d m := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hexp : (fun x : EuclideanSpace ℝ (Fin d) ↦ A (fun _ ↦ x)) =
      ∑ idx : Fin m → Fin d, (A (fun j ↦ e (idx j))) •
        monomialFun (fun i ↦ (Finset.univ.filter (fun j ↦ idx j = i)).card) := by
    ext x
    have hx : (fun _ : Fin m ↦ x) = fun _ ↦ ∑ i : Fin d, x i • e i :=
      funext fun _ ↦ (e.sum_repr x).symm
    have hsum := A.toMultilinearMap.map_sum (fun (_ : Fin m) (i : Fin d) ↦ x i • e i)
    rw [hx]; change A.toMultilinearMap (fun _ ↦ ∑ i, x i • e i) = _; rw [hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContinuousMultilinearMap.coe_coe]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [A.map_smul_univ, mul_comm, monomialFun_def]; congr 1
    calc ∏ j : Fin m, x (idx j)
        = ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j ↦ idx j = i), x (idx j) :=
          (Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ = ∏ i : Fin d, (x i) ^ (Finset.univ.filter (fun j ↦ idx j = i)).card :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
              Finset.prod_const]
  rw [hexp]
  refine Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _
    (monomialFun_mem_totalDegreePolySubmodule ?_)
  have hcard : ∑ i : Fin d, (Finset.univ.filter (fun j ↦ idx j = i)).card = m := by
    simpa [Fintype.card_fin] using
      (Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ) (g := idx))
  omega

private def taylorPoly {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k g x₀ (fun _ ↦ y - x₀)

private lemma taylorPoly_mem_totalDegreePolySubmodule {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    taylorPoly g x₀ n ∈ totalDegreePolySubmodule d n := by
  have hfun : taylorPoly g x₀ n = ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ •
      (fun y : EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ k g x₀ (fun _ ↦ y - x₀)) := by
    ext y; simp [taylorPoly, Finset.sum_apply]
  rw [hfun]; refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
  have hbase := totalDegreePolySubmodule_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    (multilinear_diag_mem_totalDegreePolySubmodule (iteratedFDeriv ℝ k g x₀))
  have hshift := comp_axisAffine_mem_totalDegreePolySubmodule (fun i ↦ -x₀ i) (fun _ ↦ 1) hbase
  rwa [show (fun y : EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ k g x₀ (fun _ ↦ y - x₀)) =
      fun y ↦ iteratedFDeriv ℝ k g x₀ (fun _ ↦ WithLp.toLp 2 (fun i ↦ -x₀ i + 1 * y i)) from by
    ext y; congr 1; ext _ i; simp [sub_eq_neg_add]]

private lemma clm_iteratedFDeriv_apply_const {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) (f : E → F)
    {m : ℕ} (hf : ContDiff ℝ (m : ℕ) f) (x : E) (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun y ↦ L (f y)) x w = L (iteratedFDeriv ℝ m f x w) :=
  (L.iteratedFDeriv_comp_left hf.contDiffAt le_rfl (x := x)) ▸ rfl

private lemma iteratedFDeriv_update_const_eq_fderiv {d : ℕ} :
    ∀ (m : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ (m + 1 : ℕ) g →
      ∀ (x₀ z v : EuclideanSpace ℝ (Fin d)) (i : Fin (m + 1)),
        iteratedFDeriv ℝ (m + 1) g x₀ (Function.update (fun _ ↦ z) i v) =
          iteratedFDeriv ℝ m (fderiv ℝ g) x₀ (fun _ ↦ z) v
  | 0, g, _, x₀, z, v, i => by
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [show Function.update (fun _ : Fin 1 ↦ z) 0 v = fun _ ↦ v from by
      ext k; obtain rfl := Fin.eq_zero k; simp, iteratedFDeriv_one_apply, iteratedFDeriv_zero_apply]
  | m + 1, g, hg, x₀, z, v, i => by
    induction i using Fin.lastCases with
    | last =>
      rw [iteratedFDeriv_succ_apply_right, Function.update_self]
      congr 2; ext k; simp [Fin.init, (Fin.castSucc_lt_last k).ne]
    | cast j =>
      rw [iteratedFDeriv_succ_apply_right]
      have hlast : Function.update (fun _ : Fin (m + 2) ↦ z) j.castSucc v (Fin.last (m + 1)) =
          z := by simp [Function.update_of_ne (Fin.castSucc_lt_last j).ne.symm]
      have hinit : Fin.init (Function.update (fun _ : Fin (m + 2) ↦ z) j.castSucc v) =
          Function.update (fun _ : Fin (m + 1) ↦ z) j v := by
        ext k; simp [Fin.init, Function.update_apply, Fin.castSucc_inj]
      rw [hlast, hinit]
      let Lz : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z
      have hfd_cd : ContDiff ℝ ((m + 1 : ℕ) : ℕ) (fderiv ℝ g) := hg.fderiv_right (by simp)
      have hcomm1 : iteratedFDeriv ℝ (m + 1) (fderiv ℝ g) x₀
          (Function.update (fun _ ↦ z) j v) z =
          iteratedFDeriv ℝ (m + 1) (fun y ↦ Lz (fderiv ℝ g y)) x₀
            (Function.update (fun _ ↦ z) j v) :=
        (clm_iteratedFDeriv_apply_const Lz (fderiv ℝ g) hfd_cd x₀ _).symm
      rw [hcomm1]
      change iteratedFDeriv ℝ (m + 1) (Lz ∘ fderiv ℝ g) x₀
          (Function.update (fun _ ↦ z) j v) = _
      rw [iteratedFDeriv_update_const_eq_fderiv m (Lz.contDiff.comp hfd_cd) x₀ z v j]
      have hfd_eq : fderiv ℝ (Lz ∘ fderiv ℝ g) = fun y ↦ fderiv ℝ (fderiv ℝ g) y z := by
        ext y w
        rw [(Lz.hasFDerivAt.comp y (hfd_cd.differentiable (by simp) y).hasFDerivAt).fderiv]
        exact hg.contDiffAt.isSymmSndFDerivAt
          (by rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast (by omega : 2 ≤ m + 1 + 1))
          w z
      rw [hfd_eq]
      let Lz2 : (EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) →L[ℝ]
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
        ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) z
      have hcomm2 := congrArg (fun l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ l v)
        (clm_iteratedFDeriv_apply_const (m := m) Lz2 (fderiv ℝ (fderiv ℝ g))
          (hfd_cd.fderiv_right (by simp)) x₀ (fun _ ↦ z))
      dsimp only [Lz2, ContinuousLinearMap.apply_apply] at hcomm2
      rw [hcomm2, iteratedFDeriv_succ_apply_right]; rfl

private lemma fderiv_taylorPoly {d n : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ (n + 1 : ℕ) g) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (taylorPoly g x₀ n) x =
      ∑ k ∈ Finset.range n,
        (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k (fderiv ℝ g) x₀ (fun _ ↦ x - x₀) := by
  have hterm : ∀ m ∈ Finset.range n,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
        ((m + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (m + 1) g x₀ (fun _ ↦ y - x₀))
        ((m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m (fderiv ℝ g) x₀ (fun _ ↦ x - x₀)) x :=
    fun m hm ↦ by
      have hm_le : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.succ_le_succ (Finset.mem_range.mp hm).le
      have hm_cd : ContDiff ℝ ((m + 1 : ℕ) : ℕ) g := hg.of_le hm_le
      have hsub : ∀ _ : Fin (m + 1), HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
        fun _ ↦ (hasFDerivAt_id x).sub_const x₀
      refine ((HasFDerivAt.multilinear_comp (iteratedFDeriv ℝ (m + 1) g x₀) hsub).const_mul
        ((m + 1).factorial : ℝ)⁻¹).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [FunLike.coe_smul, FunLike.coe_sum, ContinuousLinearMap.coe_comp,
        ContinuousLinearMap.coe_id', Pi.smul_apply, Finset.sum_apply, Function.comp_apply, id_eq,
        smul_eq_mul, ContinuousMultilinearMap.toContinuousLinearMap_apply]
      simp_rw [iteratedFDeriv_update_const_eq_fderiv m hm_cd x₀ (x - x₀) v, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hfac]
  have hfun_eq : taylorPoly g x₀ n = fun y ↦ g x₀ + ∑ m ∈ Finset.range n,
      ((m + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (m + 1) g x₀ (fun _ ↦ y - x₀) := by
    ext y; rw [taylorPoly, Finset.sum_range_succ', add_comm]; simp
  rw [hfun_eq]; simpa using ((HasFDerivAt.fun_sum hterm).const_add (g x₀)).fderiv

private def cellSuperPatchCenter {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (α : CartesianCellIdx M) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ (cellSuperPatchLower a b M α k + cellSuperPatchUpper a b M α k) / 2)

private lemma mem_closure_cellSuperPatch_convex {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (α : CartesianCellIdx M) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (cellSuperPatch a b M α : Set (EuclideanSpace ℝ (Fin d))))
    (hy : y ∈ closure (cellSuperPatch a b M α : Set (EuclideanSpace ℝ (Fin d))))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x + t • (y - x) ∈ closure (cellSuperPatch a b M α : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [cellSuperPatch_def, closure_openBox (cellSuperPatchLower_lt_upper' hab α)] at hx hy ⊢
  intro k
  change cellSuperPatchLower a b M α k ≤ x k + t * (y k - x k) ∧
    x k + t * (y k - x k) ≤ cellSuperPatchUpper a b M α k
  rw [show x k + t * (y k - x k) = (1 - t) * x k + t * y k by ring]
  exact ⟨by nlinarith [ht.1, ht.2, (hx k).1, (hy k).1],
    by nlinarith [ht.1, ht.2, (hx k).2, (hy k).2]⟩

private lemma center_mem_closure_cellSuperPatch {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (α : CartesianCellIdx M) :
    cellSuperPatchCenter a b M α ∈
      closure (cellSuperPatch a b M α : Set (EuclideanSpace ℝ (Fin d))) := by
  have hlt := cellSuperPatchLower_lt_upper' hab α
  rw [cellSuperPatch_def, closure_openBox hlt]
  intro k; dsimp [cellSuperPatchCenter]; exact ⟨by linarith [hlt k], by linarith [hlt k]⟩

private lemma norm_sub_center_le {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (α : CartesianCellIdx M)
    {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ closure (cellSuperPatch a b M α : Set (EuclideanSpace ℝ (Fin d)))) :
    ‖y - cellSuperPatchCenter a b M α‖ ≤ (3 / 2 : ℝ) * √(d : ℝ) * cartesianMeshSize a b M := by
  have hM1 : ∀ k, 1 ≤ M k := fun k ↦ by have := hM2 k; omega
  rw [cellSuperPatch_def, closure_openBox (cellSuperPatchLower_lt_upper' hab α)] at hy
  have hh_nn : 0 ≤ cartesianMeshSize a b M := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [cartesianMeshSize_def, boxMeshSize_def]
    · exact (cartesianMeshSize_pos hd hab hM1).le
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ k : Fin d, ‖(y - cellSuperPatchCenter a b M α) k‖ ^ 2 ≤
      ((3 / 2 : ℝ) * √(d : ℝ) * cartesianMeshSize a b M) ^ 2 := by
    calc ∑ k : Fin d, ‖(y - cellSuperPatchCenter a b M α) k‖ ^ 2
        ≤ ∑ _k : Fin d, ((3 / 2 : ℝ) * cartesianMeshSize a b M) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ by
            have hHk_le : (b k - a k) / (M k : ℝ) ≤ cartesianMeshSize a b M := by
              rw [cartesianMeshSize_def]
              simpa using le_boxMeshSize (fun _ ↦ 0) (fun i ↦ (b i - a i) / (M i : ℝ)) k
            have hw_le : cellSuperPatchUpper a b M α k - cellSuperPatchLower a b M α k ≤
                3 * cartesianMeshSize a b M := by
              rw [cellSuperPatchUpper_sub_cellSuperPatchLower]
              exact (mul_le_mul (Nat.cast_le.mpr (cellSuperPatchWidth1D_le_three _ _)) hHk_le
                (div_nonneg (sub_nonneg.mpr (hab k).le) (Nat.cast_nonneg _))
                (by norm_num)).trans_eq (by ring)
            have habs : |y k - cellSuperPatchCenter a b M α k| ≤
                (3 / 2 : ℝ) * cartesianMeshSize a b M := by
              rw [abs_le]; constructor <;>
                linarith [(hy k).1, (hy k).2, hw_le, show cellSuperPatchCenter a b M α k =
                  (cellSuperPatchLower a b M α k + cellSuperPatchUpper a b M α k) / 2 from rfl]
            simpa [Real.norm_eq_abs, PiLp.sub_apply] using sq_le_sq'
              (by linarith [abs_nonneg (y k - cellSuperPatchCenter a b M α k)]) habs
      _ = ((3 / 2 : ℝ) * √(d : ℝ) * cartesianMeshSize a b M) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

private lemma taylor_rem_bound {d m : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (α : CartesianCellIdx M)
    (φ : EuclideanSpace ℝ (Fin d) → F)
    {B : ℝ} (hB : ∀ z ∈ closure (openBox a b : Set (EuclideanSpace ℝ (Fin d))),
      ‖iteratedFDeriv ℝ (m + 1) φ z‖ ≤ B)
    {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ closure (cellSuperPatch a b M α : Set (EuclideanSpace ℝ (Fin d)))) :
    ‖(m.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) φ (cellSuperPatchCenter a b M α +
          t • (y - cellSuperPatchCenter a b M α)) (fun _ ↦ y - cellSuperPatchCenter a b M α)‖ ≤
      (m.factorial : ℝ)⁻¹ * ((3 / 2 : ℝ) * √(d : ℝ) * cartesianMeshSize a b M) ^ (m + 1) * B := by
  let xc := cellSuperPatchCenter a b M α
  have hcl_sub : closure (cellSuperPatch a b M α : Set (EuclideanSpace ℝ (Fin d))) ⊆
      closure (openBox a b : Set (EuclideanSpace ℝ (Fin d))) :=
    closure_mono (SetLike.coe_subset_coe.mpr (cellSuperPatch_le hab hM2 α))
  have hR_nn : 0 ≤ (3 / 2 : ℝ) * √(d : ℝ) * cartesianMeshSize a b M := by
    have hM1 : ∀ k, 1 ≤ M k := fun k ↦ by have := hM2 k; omega
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have := (cartesianMeshSize_pos hd hab hM1).le; positivity
  have hint : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) φ (xc + t • (y - xc))
        (fun _ ↦ y - xc)‖ ≤
      ((3 / 2 : ℝ) * √(d : ℝ) * cartesianMeshSize a b M) ^ (m + 1) * B := by
    have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - t) ^ m • iteratedFDeriv ℝ (m + 1) φ (xc + t • (y - xc)) (fun _ ↦ y - xc)‖ ≤
          ((3 / 2 : ℝ) * √(d : ℝ) * cartesianMeshSize a b M) ^ (m + 1) * B := fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hseg := hcl_sub (mem_closure_cellSuperPatch_convex hab α
        (center_mem_closure_cellSuperPatch hab α) hy ⟨ht.1.le, ht.2⟩)
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
      have hop : ‖iteratedFDeriv ℝ (m + 1) φ (xc + t • (y - xc)) (fun _ ↦ y - xc)‖ ≤
          ‖iteratedFDeriv ℝ (m + 1) φ (xc + t • (y - xc))‖ *
            ((3 / 2 : ℝ) * √(d : ℝ) * cartesianMeshSize a b M) ^ (m + 1) := by
        refine ((iteratedFDeriv ℝ (m + 1) φ (xc + t • (y - xc))).le_opNorm
          (fun _ ↦ y - xc)).trans ?_
        rw [Finset.prod_const, Finset.card_fin]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_center_le hab hM2 α hy) _) (norm_nonneg _)
      calc (1 - t) ^ m * ‖iteratedFDeriv ℝ (m + 1) φ (xc + t • (y - xc)) (fun _ ↦ y - xc)‖
          ≤ 1 * (B * ((3 / 2 : ℝ) * √(d : ℝ) * cartesianMeshSize a b M) ^ (m + 1)) :=
            mul_le_mul (pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1]))
              (hop.trans (mul_le_mul_of_nonneg_right (hB _ hseg) (by positivity)))
              (norm_nonneg _) zero_le_one
        _ = _ := by ring
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by ring)

private lemma taylorPoly_val_err_le {d r : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (α : CartesianCellIdx M)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ (r + 2 : ℕ) g) {B : ℝ}
    (hB : ∀ x ∈ closure (openBox a b : Set (EuclideanSpace ℝ (Fin d))),
      ‖iteratedFDeriv ℝ (r + 2) g x‖ ≤ B)
    {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ closure (cellSuperPatch a b M α : Set (EuclideanSpace ℝ (Fin d)))) :
    |g y - taylorPoly g (cellSuperPatchCenter a b M α) (r + 1) y| ≤
      ((r + 1).factorial : ℝ)⁻¹ * ((3 / 2 : ℝ) * √(d : ℝ) * cartesianMeshSize a b M) ^ (r + 2) *
        B := by
  let xc := cellSuperPatchCenter a b M α
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (n := r + 1) (f := g) (x := xc)
    (y := y - xc) fun _ _ ↦ (hg.of_le (by exact_mod_cast (by omega : r + 1 + 1 ≤ r + 2))).contDiffAt
  rw [add_sub_cancel] at htay
  have hdiff : g y - taylorPoly g xc (r + 1) y = ((r + 1).factorial : ℝ)⁻¹ •
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (r + 1) •
        iteratedFDeriv ℝ (r + 2) g (xc + t • (y - xc)) (fun _ ↦ y - xc) := by
    rw [htay, taylorPoly]; simp only [smul_eq_mul, add_sub_cancel_left]
  rw [← Real.norm_eq_abs, hdiff]
  exact taylor_rem_bound (m := r + 1) hab hM2 α g hB hy

private lemma taylorPoly_grad_err_le {d r : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k) (α : CartesianCellIdx M)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ (r + 2 : ℕ) g) {B : ℝ}
    (hB : ∀ x ∈ closure (openBox a b : Set (EuclideanSpace ℝ (Fin d))),
      ‖iteratedFDeriv ℝ (r + 2) g x‖ ≤ B)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (cellSuperPatch a b M α : Set (EuclideanSpace ℝ (Fin d)))) :
    ‖∇ g x - ∇ (taylorPoly g (cellSuperPatchCenter a b M α) (r + 1)) x‖ ≤
      (r.factorial : ℝ)⁻¹ * ((3 / 2 : ℝ) * √(d : ℝ) * cartesianMeshSize a b M) ^ (r + 1) * B := by
  let xc := cellSuperPatchCenter a b M α
  have hfd_cd : ContDiff ℝ (r + 1 : ℕ) (fderiv ℝ g) :=
    hg.fderiv_right (by exact_mod_cast (by omega : r + 1 + 1 ≤ r + 2))
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (n := r) (f := fderiv ℝ g) (x := xc)
    (y := x - xc) fun _ _ ↦ hfd_cd.contDiffAt
  rw [add_sub_cancel] at htay
  have hdiff_fd : fderiv ℝ g x - fderiv ℝ (taylorPoly g xc (r + 1)) x =
      (r.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ r • iteratedFDeriv ℝ (r + 1) (fderiv ℝ g) (xc + t • (x - xc))
          (fun _ ↦ x - xc) := by
    rw [htay, fderiv_taylorPoly (n := r + 1) hg xc x]; abel
  have hgrad_norm : ‖∇ g x - ∇ (taylorPoly g xc (r + 1)) x‖ =
      ‖fderiv ℝ g x - fderiv ℝ (taylorPoly g xc (r + 1)) x‖ := by
    simp only [gradient, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [hgrad_norm, hdiff_fd]
  exact taylor_rem_bound (m := r) hab hM2 α (fderiv ℝ g)
    (fun z hz ↦ by rw [norm_iteratedFDeriv_fderiv]; exact hB z hz) hx

/-- Optimal `O(h^{r+1})` consistency of Cartesian degree-`r` PPR gradient recovery for global
`C^{r+2}` functions on aspect-ratio-bounded hyperrectangle meshes in every dimension `d ≥ 1`. -/
theorem exists_cartesianPPR_smooth_consistency_const {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ {a b : Fin d → ℝ} {M : Fin d → ℕ} (hab : ∀ k, a k < b k)
      (hM2 : ∀ k, 2 ≤ M k),
      HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ (r + 2 : ℕ) g) {B : ℝ},
        0 ≤ B →
        (∀ x ∈ closure (openBox a b : Set (EuclideanSpace ℝ (Fin d))),
          ‖iteratedFDeriv ℝ (r + 2) g x‖ ≤ B) →
        ‖TauCeti.Wkp.iteratedGradient 0
            (contDiffToWkp (openBox a b) (isBounded_openBox a b) 1 g
              (hg.of_le (by exact_mod_cast Nat.le_add_left 1 (r + 1)))) -
          cartesianPPRToLpLM a b M r hab hM2 hr
            (fun ν ↦ g (cartesianNode a b M r ν))‖ ≤
          C * ((∏ k, (b k - a k)) ^ ((1 : ℝ) / 2)) *
            (cartesianMeshSize a b M) ^ (r + 1) * B := by
  obtain ⟨C_nod, hC_nod, hnod⟩ := exists_cartesianPPR_local_nodal_sup_const hd hr hγ1
  let K_d : ℝ := (3 / 2 : ℝ) * √(d : ℝ)
  let C : ℝ := C_nod * ((r + 1).factorial : ℝ)⁻¹ * K_d ^ (r + 2) +
    (r.factorial : ℝ)⁻¹ * K_d ^ (r + 1)
  have hKd_pos : 0 < K_d := mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  refine ⟨C, by positivity, fun {a b M} hab hM2 hγ g hg {B} hB_nn hB ↦ ?_⟩
  have hM1 : ∀ k, 1 ≤ M k := fun k ↦ by have := hM2 k; omega
  have hh_pos : 0 < cartesianMeshSize a b M := cartesianMeshSize_pos hd hab hM1
  let Q := openBox a b
  let u₁ := contDiffToWkp Q (isBounded_openBox a b) 1 g
    (hg.of_le (by exact_mod_cast Nat.le_add_left 1 (r + 1)))
  let diff := TauCeti.Wkp.iteratedGradient 0 u₁ -
    cartesianPPRToLpLM a b M r hab hM2 hr (fun ν ↦ g (cartesianNode a b M r ν))
  have hdiff_ae : (diff : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∇ g x - cartesianPPR a b M r hab hM2 hr
        (tensorLagrangeFun a b M r (fun ν ↦ g (cartesianNode a b M r ν))) x := by
    filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.iteratedGradient 0 u₁) _,
      iteratedGradient_zero_contDiffToWkp_ae Q (isBounded_openBox a b) g _,
      coeFn_cartesianPPRToLpLM_ae hab hM2 hr (fun ν ↦ g (cartesianNode a b M r ν))] with
      x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hcell_pt : ∀ (α : CartesianCellIdx M),
      ∀ x ∈ (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d))),
        ‖∇ g x - cartesianPPR a b M r hab hM2 hr
          (tensorLagrangeFun a b M r (fun ν ↦ g (cartesianNode a b M r ν))) x‖ ≤
          C * cartesianMeshSize a b M ^ (r + 1) * B := fun α x hx ↦ by
    let p_α := taylorPoly g (cellSuperPatchCenter a b M α) (r + 1)
    let c_diff : CartesianNodeIdx M r → ℝ := fun ν ↦
      g (cartesianNode a b M r ν) - p_α (cartesianNode a b M r ν)
    let B_nod : ℝ :=
      ((r + 1).factorial : ℝ)⁻¹ * (K_d * cartesianMeshSize a b M) ^ (r + 2) * B
    have hnod_diff : ∀ (v : CartesianVertexIdx M),
        (∀ k, (α k).val ≤ (v k).val ∧ (v k).val ≤ (α k).val + 1) →
        ∀ s : CartesianPatchNodeIdx d r, |c_diff (cartesianPatchNodeIdx M r hM2 v s)| ≤ B_nod :=
      fun v hv s ↦ by
        dsimp only [c_diff]; rw [← cartesianPatchNode_def]
        exact taylorPoly_val_err_le hab hM2 α hg hB
          (cartesianPatchNode_mem_closure_cellSuperPatch hab hM2 hr α hv s)
    have hsup := hnod a b M hab hM2 hγ c_diff α B_nod hnod_diff x (subset_closure hx)
    have hppr_p : cartesianPPR a b M r hab hM2 hr
        (tensorLagrangeFun a b M r (fun ν ↦ p_α (cartesianNode a b M r ν))) x = ∇ p_α x := by
      rw [show tensorLagrangeFun a b M r (fun ν ↦ p_α (cartesianNode a b M r ν)) =
          tensorLagrangeInterp a b M r p_α from
        funext fun y ↦ (tensorLagrangeInterp_apply a b M r p_α y).symm]
      exact cartesianPPR_interp_eq_gradient hab hM2 hr
        (taylorPoly_mem_totalDegreePolySubmodule g _ (r + 1))
        (subset_closure (meshCell_le hab α hx))
    have hlin : cartesianPPR a b M r hab hM2 hr
          (tensorLagrangeFun a b M r (fun ν ↦ g (cartesianNode a b M r ν))) x - ∇ p_α x =
        cartesianPPR a b M r hab hM2 hr (tensorLagrangeFun a b M r c_diff) x := by
      have hc_sub : tensorLagrangeFun a b M r (fun ν ↦ g (cartesianNode a b M r ν)) -
          tensorLagrangeFun a b M r (fun ν ↦ p_α (cartesianNode a b M r ν)) =
          tensorLagrangeFun a b M r c_diff := by
        ext y; simp [c_diff, tensorLagrangeFun_apply, sub_mul, Finset.sum_sub_distrib]
      rw [← hppr_p, ← cartesianPPRLM_apply, ← cartesianPPRLM_apply, ← cartesianPPRLM_apply,
        ← Pi.sub_apply, ← map_sub, hc_sub]
    have hgrad_err := taylorPoly_grad_err_le hab hM2 α hg hB
      (closure_mono (SetLike.coe_subset_coe.mpr (meshCell_le_cellSuperPatch hab α))
        (subset_closure hx))
    have hsup' : C_nod * (cartesianMeshSize a b M)⁻¹ * B_nod =
        C_nod * ((r + 1).factorial : ℝ)⁻¹ * K_d ^ (r + 2) *
          cartesianMeshSize a b M ^ (r + 1) * B := by
      dsimp only [B_nod]; rw [mul_pow, pow_succ _ (r + 1)]; field_simp [hh_pos.ne']; ring
    calc ‖∇ g x - cartesianPPR a b M r hab hM2 hr
            (tensorLagrangeFun a b M r (fun ν ↦ g (cartesianNode a b M r ν))) x‖
        ≤ ‖∇ g x - ∇ p_α x‖ + ‖cartesianPPR a b M r hab hM2 hr
            (tensorLagrangeFun a b M r (fun ν ↦ g (cartesianNode a b M r ν))) x - ∇ p_α x‖ := by
          rw [show ∇ g x - cartesianPPR a b M r hab hM2 hr _ x =
            (∇ g x - ∇ p_α x) - (cartesianPPR a b M r hab hM2 hr _ x - ∇ p_α x) by abel]
          exact norm_sub_le _ _
      _ ≤ (r.factorial : ℝ)⁻¹ * (K_d * cartesianMeshSize a b M) ^ (r + 1) * B +
            C_nod * (cartesianMeshSize a b M)⁻¹ * B_nod := by
          rw [hlin]; exact add_le_add hgrad_err hsup
      _ = C * cartesianMeshSize a b M ^ (r + 1) * B := by
          rw [hsup', mul_pow]; dsimp only [C]; ring
  have hcell_sq : ∀ α : CartesianCellIdx M,
      (eLpNorm diff 2 (volume.restrict (meshCell a b M α : Set _))).toReal ^ 2 ≤
        (C * cartesianMeshSize a b M ^ (r + 1) * B) ^ 2 *
          volume.real (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d))) := fun α ↦ by
    have hto := eLpNorm_two_toReal_le_of_ae_bound (meshCell a b M α)
      (by rw [meshCell_def]; exact volume_openBox_ne_top _ _)
      ((Lp.aestronglyMeasurable diff).mono_measure
        (Measure.restrict_mono (meshCell_le hab α) le_rfl))
      (by positivity : 0 ≤ C * cartesianMeshSize a b M ^ (r + 1) * B) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (SetLike.coe_subset_coe.mpr (meshCell_le hab α)) hdiff_ae,
          ae_restrict_mem (meshCell a b M α).isOpen.measurableSet] with x h1 h2
        rw [h1]; exact hcell_pt α x h2)
    have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hto 2
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm] at hsq; exact hsq
  have hvol_nn : 0 ≤ ∏ k : Fin d, (b k - a k) :=
    Finset.prod_nonneg fun k _ ↦ (sub_pos.mpr (hab k)).le
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [lp_norm_sq_openBox_eq_sum_meshCell hab hM1 diff]
  calc ∑ α, (eLpNorm diff 2 (volume.restrict (meshCell a b M α : Set _))).toReal ^ 2
      ≤ ∑ α, (C * cartesianMeshSize a b M ^ (r + 1) * B) ^ 2 *
          volume.real (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d))) :=
        Finset.sum_le_sum fun α _ ↦ hcell_sq α
    _ = (C * cartesianMeshSize a b M ^ (r + 1) * B) ^ 2 * ∏ k, (b k - a k) := by
        rw [← Finset.mul_sum, sum_meshCell_volume_real hab hM1]
    _ = (C * ((∏ k, (b k - a k)) ^ ((1 : ℝ) / 2)) * cartesianMeshSize a b M ^ (r + 1) * B) ^ 2 := by
        have hrp : ((∏ k : Fin d, (b k - a k)) ^ ((1 : ℝ) / 2)) ^ 2 = ∏ k : Fin d, (b k - a k) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hvol_nn]; norm_num
        simp only [mul_pow, hrp]; ring

end SmoothConsistency

/-! ### 2. Sobolev `H^{r+2}(Ω)` Consistency (`d < 2(r + 2)`) -/

section SobolevHConsistency

private lemma hasBoundedAspectRatio_cellSuperPatch {d : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    {γ : ℝ} (hab : ∀ k, a k < b k)
    (hγ : HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) γ)
    (α : CartesianCellIdx M) :
    boxMeshSize (cellSuperPatchLower a b M α) (cellSuperPatchUpper a b M α) ≤
      3 * cartesianMeshSize a b M ∧
    HasBoundedAspectRatio (cellSuperPatchLower a b M α) (cellSuperPatchUpper a b M α) (3 * γ) := by
  let a' := cellSuperPatchLower a b M α; let b' := cellSuperPatchUpper a b M α
  have hab' := cellSuperPatchLower_lt_upper' hab α
  let H : Fin d → ℝ := fun k ↦ (b k - a k) / (M k : ℝ)
  have hγ' := hasBoundedAspectRatio_iff.mp hγ; rw [← cartesianMeshSize_def] at hγ'
  have hb'_le : boxMeshSize a' b' ≤ 3 * cartesianMeshSize a b M := by
    rw [boxMeshSize_def]; split_ifs with hne
    · refine Finset.sup'_le hne _ fun k _ ↦ ?_
      rw [cellSuperPatchUpper_sub_cellSuperPatchLower]
      have hHk_pos : 0 < H k := by simpa [H] using hγ'.2.1 k
      have hHk_le : H k ≤ cartesianMeshSize a b M := by
        rw [cartesianMeshSize_def]; simpa using le_boxMeshSize (fun _ : Fin d ↦ (0 : ℝ)) H k
      exact mul_le_mul (Nat.cast_le.mpr (cellSuperPatchWidth1D_le_three _ _)) hHk_le hHk_pos.le
        (by norm_num)
    · have : 0 ≤ cartesianMeshSize a b M := by
        rw [cartesianMeshSize_def, boxMeshSize_def]; simp [hne]
      linarith
  refine ⟨hb'_le, hasBoundedAspectRatio_iff.mpr ⟨by have := hγ'.1; positivity, hab', fun k ↦ ?_⟩⟩
  refine hb'_le.trans ?_
  rw [cellSuperPatchUpper_sub_cellSuperPatchLower]
  have hw1 : (1 : ℝ) ≤ cellSuperPatchWidth1D (M k) (α k).val := by
    have := two_le_cellSuperPatchWidth1D (M k) (α k).val; exact_mod_cast (by omega : 1 ≤ _)
  have hHk_pos : 0 < H k := by simpa [H] using hγ'.2.1 k
  have hle_k : cartesianMeshSize a b M ≤ γ * H k := by simpa [H] using hγ'.2.2 k
  nlinarith [mul_le_mul_of_nonneg_right hw1 hHk_pos.le]

private lemma sobolevSeminorm_restrictL_congr {d : ℕ} {U V W : Opens (EuclideanSpace ℝ (Fin d))}
    (hUV : U = V) (hUW : U ≤ W) (hVW : V ≤ W) (k m : ℕ) (hkm : k ≤ m)
    (u : TauCeti.Wkp volume W 2 m) :
    sobolevSeminorm U k m hkm (TauCeti.Wkp.restrictL hUW m u) =
      sobolevSeminorm V k m hkm (TauCeti.Wkp.restrictL hVW m u) := by
  subst hUV; rfl

private lemma sum_cellSuperPatch_sobolevSeminorm_sq_le {d m : ℕ} {a b : Fin d → ℝ}
    {M : Fin d → ℕ} (hab : ∀ k, a k < b k) (hM2 : ∀ k, 2 ≤ M k)
    (U : TauCeti.Wkp volume (openBox a b) 2 m) :
    ∑ α : CartesianCellIdx M,
      sobolevSeminorm (cellSuperPatch a b M α) m m le_rfl
        (TauCeti.Wkp.restrictL (cellSuperPatch_le hab hM2 α) m U) ^ 2 ≤
      (3 : ℝ) ^ d * sobolevSeminorm (openBox a b) m m le_rfl U ^ 2 := by
  classical
  have hM1 : ∀ k, 1 ≤ M k := fun k ↦ by have := hM2 k; omega
  let F : CartesianCellIdx M → ℝ := fun β ↦
    sobolevSeminorm (meshCell a b M β) m m le_rfl
      (TauCeti.Wkp.restrictL (meshCell_le hab β) m U) ^ 2
  have hsuper_sq : ∀ α : CartesianCellIdx M,
      sobolevSeminorm (cellSuperPatch a b M α) m m le_rfl
        (TauCeti.Wkp.restrictL (cellSuperPatch_le hab hM2 α) m U) ^ 2 ≤
        ∑ β ∈ Finset.univ.filter (fun β ↦ meshCell a b M β ≤ cellSuperPatch a b M α), F β :=
    fun α ↦ by
      let a' := cellSuperPatchLower a b M α; let b' := cellSuperPatchUpper a b M α
      let W_α : Fin d → ℕ := fun k ↦ cellSuperPatchWidth1D (M k) (α k).val
      have hab' := cellSuperPatchLower_lt_upper' hab α
      have hW1 : ∀ k, 1 ≤ W_α k := fun k ↦ by
        have := two_le_cellSuperPatchWidth1D (M k) (α k).val; dsimp [W_α]; omega
      have hle_α : openBox a' b' ≤ openBox a b := cellSuperPatch_def a b M α ▸
        cellSuperPatch_le hab hM2 α
      let u_α := TauCeti.Wkp.restrictL hle_α m U
      rw [sobolevSeminorm_restrictL_congr (cellSuperPatch_def a b M α)
        (cellSuperPatch_le hab hM2 α) hle_α m m le_rfl U,
        sobolevSeminorm_sq_eq_sum_meshCell hab' hW1 m m le_rfl u_α]
      let f_idx : CartesianCellIdx W_α → CartesianCellIdx M := fun γ_c k ↦
        ⟨cellSuperPatchStart1D (M k) (α k).val + (γ_c k).val, by
          have := cellSuperPatchStart1D_add_width_le (hM2 k) (α k).isLt
          have h2 := (γ_c k).isLt; dsimp [W_α] at h2; omega⟩
      have hf_inj : Function.Injective f_idx := fun γ₁ γ₂ h ↦ funext fun k ↦ Fin.ext (by
        have hk := congrArg Fin.val (congr_fun h k); dsimp [f_idx] at hk; omega)
      have hsub_cell : ∀ γ_c : CartesianCellIdx W_α,
          meshCell a' b' W_α γ_c ≤ meshCell a b M (f_idx γ_c) := fun γ_c x hx ↦ by
        rw [mem_meshCell_iff] at hx ⊢; intro k
        have hMk : (M k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hM2 k; omega)
        have hWk : (cellSuperPatchWidth1D (M k) (α k).val : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := two_le_cellSuperPatchWidth1D (M k) (α k).val; omega)
        have hlo : cellLower a' b' W_α γ_c k = cellLower a b M (f_idx γ_c) k := by
          dsimp only [a', b', W_α, f_idx]
          rw [cellLower_apply, cellLower_apply, coarseKnot1D_apply, coarseKnot1D_apply,
            Fin.val_castSucc, Fin.val_castSucc, cellSuperPatchUpper_sub_cellSuperPatchLower,
            cellSuperPatchLower_apply]
          push_cast; field_simp [hMk, hWk]; ring
        have hhi : cellUpper a' b' W_α γ_c k = cellUpper a b M (f_idx γ_c) k := by
          dsimp only [a', b', W_α, f_idx]
          rw [cellUpper_apply, cellUpper_apply, coarseKnot1D_apply, coarseKnot1D_apply,
            Fin.val_succ, Fin.val_succ, cellSuperPatchUpper_sub_cellSuperPatchLower,
            cellSuperPatchLower_apply]
          push_cast; field_simp [hMk, hWk]; ring
        exact ⟨hlo ▸ (hx k).1, hhi ▸ (hx k).2⟩
      have hf_mem : ∀ γ_c, f_idx γ_c ∈ Finset.univ.filter
          (fun β ↦ meshCell a b M β ≤ cellSuperPatch a b M α) := fun γ_c ↦ by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
        rw [mem_meshCell_iff] at hx; rw [cellSuperPatch_def, mem_openBox_iff]; intro k
        have hba := (sub_pos.mpr (hab k)).le; have hMk := (Nat.cast_pos (α := ℝ).mpr (hM1 k)).le
        have hidx1 : cellSuperPatchStart1D (M k) (α k).val ≤ (f_idx γ_c k).val := by
          dsimp [f_idx]; omega
        have hidx2 : (f_idx γ_c k).val + 1 ≤ cellSuperPatchStart1D (M k) (α k).val +
            cellSuperPatchWidth1D (M k) (α k).val := by
          have h2 := (γ_c k).isLt; dsimp [W_α] at h2; dsimp [f_idx]; omega
        refine ⟨?_, (hx k).2.trans_le ?_⟩
        · rw [cellSuperPatchLower_apply]
          exact (add_le_add_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr hidx1) hMk) hba) (a k)).trans_lt
            (by simpa only [cellLower_apply, coarseKnot1D_apply, Fin.val_castSucc] using (hx k).1)
        · rw [cellSuperPatchUpper_apply, cellUpper_apply, coarseKnot1D_apply, Fin.val_succ]
          exact add_le_add_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr hidx2) hMk) hba) (a k)
      calc ∑ γ_c, sobolevSeminorm (meshCell a' b' W_α γ_c) m m le_rfl
              (TauCeti.Wkp.restrictL (meshCell_le hab' γ_c) m u_α) ^ 2
          ≤ ∑ γ_c, F (f_idx γ_c) := Finset.sum_le_sum fun γ_c _ ↦ by
            have hres : TauCeti.Wkp.restrictL (meshCell_le hab' γ_c) m u_α =
                TauCeti.Wkp.restrictL (hsub_cell γ_c) m
                  (TauCeti.Wkp.restrictL (meshCell_le hab (f_idx γ_c)) m U) := by
              dsimp only [u_α]
              rw [TauCeti.Wkp.restrictL_restrictL, TauCeti.Wkp.restrictL_restrictL]
            dsimp only [F]; rw [hres]
            exact pow_le_pow_left₀ (sobolevSeminorm_nonneg _ m m le_rfl _)
              (sobolevSeminorm_restrictL_le (hsub_cell γ_c) m m le_rfl _) 2
        _ = ∑ β ∈ Finset.univ.image f_idx, F β :=
            (Finset.sum_image fun _ _ _ _ h ↦ hf_inj h).symm
        _ ≤ ∑ β ∈ Finset.univ.filter (fun β ↦ meshCell a b M β ≤ cellSuperPatch a b M α), F β :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr fun γ_c _ ↦ hf_mem γ_c) fun _ _ _ ↦ sq_nonneg _
  have hswap : (∑ α : CartesianCellIdx M,
      ∑ β ∈ Finset.univ.filter (fun β ↦ meshCell a b M β ≤ cellSuperPatch a b M α), F β) =
      ∑ β : CartesianCellIdx M, ((Finset.univ.filter fun α : CartesianCellIdx M ↦
        meshCell a b M β ≤ cellSuperPatch a b M α).card : ℝ) * F β := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ ↦ by simp [Finset.sum_ite]
  calc ∑ α, sobolevSeminorm (cellSuperPatch a b M α) m m le_rfl
          (TauCeti.Wkp.restrictL (cellSuperPatch_le hab hM2 α) m U) ^ 2
      ≤ ∑ α, ∑ β ∈ Finset.univ.filter (fun β ↦ meshCell a b M β ≤ cellSuperPatch a b M α), F β :=
        Finset.sum_le_sum fun α _ ↦ hsuper_sq α
    _ = ∑ β, ((Finset.univ.filter fun α : CartesianCellIdx M ↦
            meshCell a b M β ≤ cellSuperPatch a b M α).card : ℝ) * F β := hswap
    _ ≤ ∑ β, ((3 : ℝ) ^ d) * F β := Finset.sum_le_sum fun β _ ↦ by
        have hcard : ((Finset.univ.filter fun α : CartesianCellIdx M ↦
            meshCell a b M β ≤ cellSuperPatch a b M α).card : ℝ) ≤ (3 : ℝ) ^ d := by
          exact_mod_cast cellSuperPatch_overlap_card_le hab hM2 β _
            fun α hα ↦ (Finset.mem_filter.mp hα).2
        exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = (3 : ℝ) ^ d * sobolevSeminorm (openBox a b) m m le_rfl U ^ 2 := by
        rw [← Finset.mul_sum, ← sobolevSeminorm_sq_eq_sum_meshCell hab hM1 m m le_rfl U]

/-- Optimal `O(h^{r+1})` consistency of Cartesian degree-`r` PPR gradient recovery in `H^{r+2}(Ω)`
for `d < 2 * (r + 2)` on aspect-ratio-bounded hyperrectangle meshes. -/
theorem exists_cartesianPPR_h_consistency_const {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    (hdim : d < 2 * (r + 2)) {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ {a b : Fin d → ℝ} {M : Fin d → ℕ} (hab : ∀ k, a k < b k)
      (hM2 : ∀ k, 2 ≤ M k),
      HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (u : TauCeti.Wkp volume (openBox a b) 2 (r + 2))
        (f : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn f (closure (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) →
        (TauCeti.Wkp.value (r + 2) u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))] f →
        ‖TauCeti.Wkp.iteratedGradient 0
            (lowerOrderN (openBox a b) (by omega : 1 ≤ r + 2) u) -
          cartesianPPRToLpLM a b M r hab hM2 hr
            (fun ν ↦ f (cartesianNode a b M r ν))‖ ≤
          C * (cartesianMeshSize a b M) ^ (r + 1) *
            sobolevSeminorm (openBox a b) (r + 2) (r + 2) le_rfl u := by
  obtain ⟨C_nod, hC_nod, hnod⟩ := exists_cartesianPPR_local_nodal_sup_const hd hr hγ1
  obtain ⟨C_bh, hC_bh, hbh⟩ := exists_box_poly_approx_const hd (r + 2) (by linarith : 1 ≤ 3 * γ)
  obtain ⟨C_emb, hC_emb, hemb⟩ := exists_unitCube_sup_le_sobolevNorm hd (by omega : 1 ≤ r + 2) hdim
  let C_loc : ℝ := C_bh * (3 : ℝ) ^ (r + 1) +
    C_nod * C_emb * √((r + 3 : ℕ) : ℝ) * C_bh * (3 : ℝ) ^ (r + 2)
  let C : ℝ := √((3 : ℝ) ^ d) * C_loc
  refine ⟨C, by positivity, fun {a b M} hab hM2 hγ u f hf hu ↦ ?_⟩
  have hM1 : ∀ k, 1 ≤ M k := fun k ↦ by have := hM2 k; omega
  have hh_pos : 0 < cartesianMeshSize a b M := cartesianMeshSize_pos hd hab hM1
  let Q := openBox a b
  let Q₀ := openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ)
  let diff := TauCeti.Wkp.iteratedGradient 0 (lowerOrderN Q (by omega : 1 ≤ r + 2) u) -
    cartesianPPRToLpLM a b M r hab hM2 hr (fun ν ↦ f (cartesianNode a b M r ν))
  have hcell_le : ∀ α : CartesianCellIdx M,
      (eLpNorm diff 2 (volume.restrict (meshCell a b M α : Set _))).toReal ≤
        C_loc * cartesianMeshSize a b M ^ (r + 1) *
          sobolevSeminorm (cellSuperPatch a b M α) (r + 2) (r + 2) le_rfl
            (TauCeti.Wkp.restrictL (cellSuperPatch_le hab hM2 α) (r + 2) u) := fun α ↦ by
    let a' := cellSuperPatchLower a b M α; let b' := cellSuperPatchUpper a b M α
    let Ω_α := openBox a' b'
    have hsp_eq : cellSuperPatch a b M α = Ω_α := cellSuperPatch_def a b M α
    obtain ⟨hb'_le, hγ_sp⟩ := hasBoundedAspectRatio_cellSuperPatch hab hγ α
    have hab' : ∀ k, a' k < b' k := (hasBoundedAspectRatio_iff.mp hγ_sp).2.1
    have hbh'_nn : 0 ≤ boxMeshSize a' b' := (boxMeshSize_pos hd hab').le
    have hle_sp : Ω_α ≤ Q := hsp_eq ▸ cellSuperPatch_le hab hM2 α
    have hle_cell_sp : meshCell a b M α ≤ Ω_α := hsp_eq ▸ meshCell_le_cellSuperPatch hab α
    let u_α : TauCeti.Wkp volume Ω_α 2 (r + 2) := TauCeti.Wkp.restrictL hle_sp (r + 2) u
    let S_α : ℝ := sobolevSeminorm Ω_α (r + 2) (r + 2) le_rfl u_α
    have hS_eq : S_α = sobolevSeminorm (cellSuperPatch a b M α) (r + 2) (r + 2) le_rfl
        (TauCeti.Wkp.restrictL (cellSuperPatch_le hab hM2 α) (r + 2) u) :=
      sobolevSeminorm_restrictL_congr hsp_eq.symm hle_sp (cellSuperPatch_le hab hM2 α)
        (r + 2) (r + 2) le_rfl u
    have hS_nn : 0 ≤ S_α := sobolevSeminorm_nonneg _ _ _ _ _
    obtain ⟨q, hq⟩ := hbh a' b' hγ_sp u_α
    let q_coord : coordPolySubmodule (fun _ : Fin d ↦ r + 2 - 1) :=
      ⟨q.val, totalDegreePolySubmodule_le_coordPolySubmodule (fun _ ↦ le_rfl) q.property⟩
    let q_wkp := polyToWkp Ω_α (isBounded_openBox a' b') (r + 2) q_coord
    let V_sp : ℝ := ∏ k : Fin d, (b' k - a' k)
    have hV_sp_pos : 0 < V_sp := Finset.prod_pos fun k _ ↦ sub_pos.mpr (hab' k)
    obtain ⟨w, hw_ae, hfwd_w, -⟩ := exists_pullback_openBox hd hγ_sp (r + 2) (u_α - q_wkp)
    have hw_norm : ‖w‖ ≤ √((r + 3 : ℕ) : ℝ) * C_bh * (3 * cartesianMeshSize a b M) ^ (r + 2) *
        V_sp ^ (-(1 : ℝ) / 2) * S_α := by
      have hterm : ∀ j : Fin (r + 3),
          sobolevSeminorm Q₀ j.val (r + 2) (Nat.le_of_lt_succ j.isLt) w ≤
            C_bh * (3 * cartesianMeshSize a b M) ^ (r + 2) * V_sp ^ (-(1 : ℝ) / 2) * S_α :=
        fun j ↦ by
          have hj : j.val ≤ r + 2 := Nat.le_of_lt_succ j.isLt
          have hpow : boxMeshSize a' b' ^ j.val * boxMeshSize a' b' ^ (r + 2 - j.val) ≤
              (3 * cartesianMeshSize a b M) ^ (r + 2) := by
            rw [← pow_add, Nat.add_sub_of_le hj]; exact pow_le_pow_left₀ hbh'_nn hb'_le _
          calc sobolevSeminorm Q₀ j.val (r + 2) hj w
              ≤ boxMeshSize a' b' ^ j.val * V_sp ^ (-(1 : ℝ) / 2) *
                  (C_bh * boxMeshSize a' b' ^ (r + 2 - j.val) * S_α) :=
                (hfwd_w j.val hj).trans (mul_le_mul_of_nonneg_left (hq j.val hj)
                  (mul_nonneg (pow_nonneg hbh'_nn _) (Real.rpow_nonneg hV_sp_pos.le _)))
            _ = C_bh * (boxMeshSize a' b' ^ j.val * boxMeshSize a' b' ^ (r + 2 - j.val)) *
                  V_sp ^ (-(1 : ℝ) / 2) * S_α := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow hC_bh.le) (Real.rpow_nonneg hV_sp_pos.le _)) hS_nn
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [norm_sq_eq_sum_sobolevSeminorm_sq Q₀ (r + 2) w]
      calc ∑ j : Fin (r + 3), sobolevSeminorm Q₀ j.val (r + 2) (Nat.le_of_lt_succ j.isLt) w ^ 2
          ≤ ∑ _j : Fin (r + 3), (C_bh * (3 * cartesianMeshSize a b M) ^ (r + 2) *
              V_sp ^ (-(1 : ℝ) / 2) * S_α) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _)
              (hterm j) 2
        _ = (√((r + 3 : ℕ) : ℝ) * C_bh * (3 * cartesianMeshSize a b M) ^ (r + 2) *
              V_sp ^ (-(1 : ℝ) / 2) * S_α) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (r + 3))]; ring
    let ghat : EuclideanSpace ℝ (Fin d) → ℝ := fun xhat ↦
      f (boxAffineMap a' b' xhat) - q.val (boxAffineMap a' b' xhat)
    have h01 : Q₀ = openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) := by
      dsimp only [Q₀]; congr 1
    have hghat_cont : ContinuousOn ghat (closure (Q₀ : Set _)) :=
      ((hf.mono (closure_mono (SetLike.coe_subset_coe.mpr hle_sp))).comp
        (boxAffineMap a' b').continuous.continuousOn (fun xhat hxhat ↦ by
          rw [h01, closure_openBox (fun _ ↦ zero_lt_one)] at hxhat
          dsimp only [Ω_α]; rw [closure_openBox hab']
          intro k; have hk := (hab' k).le; rw [boxAffineMap_apply]
          exact ⟨by nlinarith [(hxhat k).1], by nlinarith [(hxhat k).2]⟩)).sub
        ((contDiff_of_mem_totalDegreePolySubmodule q.property).continuous.comp
          (boxAffineMap a' b').continuous).continuousOn
    have hw_ghat_ae : (TauCeti.Wkp.value (r + 2) w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Q₀ : Set _)] ghat := by
      have hfun : ∀ x, boxLinearEquiv hab' x + WithLp.toLp 2 a' = boxAffineMap a' b' x :=
        fun x ↦ (boxAffineMap_eq_boxLinearEquiv_add hab' x).symm
      have hqmp := qmp_affine_restrict (boxLinearEquiv hab') (WithLp.toLp 2 a') (by
        rw [show (fun x ↦ boxLinearEquiv hab' x + WithLp.toLp 2 a') = boxAffineMap a' b' from
          funext hfun]; exact (preimage_boxAffineMap_openBox hab').symm)
      have hsub_ae : (TauCeti.Wkp.value (r + 2) (u_α - q_wkp) : _ → ℝ) =ᵐ[
          volume.restrict (Ω_α : Set _)] fun y ↦ f y - q.val y := by
        rw [show TauCeti.Wkp.value (r + 2) (u_α - q_wkp) = TauCeti.Wkp.value (r + 2) u_α -
            TauCeti.Wkp.value (r + 2) q_wkp from by
          simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL (r + 2)) _ _]
        filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value (r + 2) u_α) _,
          (TauCeti.Wkp.value_restrictL_ae hle_sp (r + 2) u).trans
            (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle_sp) hu),
          value_polyToWkp_ae Ω_α (isBounded_openBox a' b') (r + 2) q_coord] with y hy h1 h2
        rw [hy, Pi.sub_apply, h1, h2]
      refine hw_ae.trans ((hqmp.ae hsub_ae).mono fun xhat hx ↦ ?_)
      dsimp only [ghat]; rw [← hfun xhat]; exact hx
    let B_nod : ℝ := C_emb * (√((r + 3 : ℕ) : ℝ) * C_bh *
      (3 * cartesianMeshSize a b M) ^ (r + 2) * V_sp ^ (-(1 : ℝ) / 2) * S_α)
    let c_diff : CartesianNodeIdx M r → ℝ := fun ν ↦
      f (cartesianNode a b M r ν) - q.val (cartesianNode a b M r ν)
    have hc_patch : ∀ (v : CartesianVertexIdx M),
        (∀ k, (α k).val ≤ (v k).val ∧ (v k).val ≤ (α k).val + 1) →
        ∀ s : CartesianPatchNodeIdx d r, |c_diff (cartesianPatchNodeIdx M r hM2 v s)| ≤ B_nod :=
      fun v hv s ↦ by
        let y := cartesianNode a b M r (cartesianPatchNodeIdx M r hM2 v s)
        have hy : y ∈ closure (Ω_α : Set _) := by
          dsimp only [y]; rw [← cartesianPatchNode_def]
          simpa only [hsp_eq] using cartesianPatchNode_mem_closure_cellSuperPatch hab hM2 hr α hv s
        have hxhat : boxAffineMapInv hab' y ∈ closure (Q₀ : Set _) := by
          rw [h01, closure_openBox (fun _ ↦ zero_lt_one)]
          dsimp only [Ω_α] at hy; rw [closure_openBox hab'] at hy
          intro k; have hpos := sub_pos.mpr (hab' k)
          change 0 ≤ boxAffineMapInv hab' y k ∧ boxAffineMapInv hab' y k ≤ 1
          rw [boxAffineMapInv_apply]
          exact ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (sub_nonneg.mpr (hy k).1),
            (inv_mul_le_iff₀ hpos).mpr (by simpa only [mul_one] using sub_le_sub_right (hy k).2 _)⟩
        have h1 := hemb w hghat_cont hw_ghat_ae (boxAffineMapInv hab' y) hxhat
        dsimp only [ghat] at h1; rw [boxAffineMap_comp_boxAffineMapInv hab' y] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hw_norm hC_emb.le)
    let g₁ := TauCeti.Wkp.iteratedGradient 0
      (lowerOrderN Ω_α (by omega : 1 ≤ r + 2) (u_α - q_wkp))
    let g₂ := cartesianPPRToLpLM a b M r hab hM2 hr c_diff
    let μ_α := volume.restrict (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d)))
    have hdiff_cell_ae : (diff : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ_α]
        fun x ↦ g₁ x - g₂ x := by
      let q_g_c : coordPolySubmodule (fun _ : Fin d ↦ r + 1) :=
        ⟨q.val, totalDegreePolySubmodule_le_coordPolySubmodule (fun _ ↦ le_rfl) q.property⟩
      let q_g1 := polyToWkp Q (isBounded_openBox a b) 1 q_g_c
      have hdiff_eq : diff = (TauCeti.Wkp.iteratedGradient 0 (lowerOrderN Q (by omega : 1 ≤ r + 2)
          u) - TauCeti.Wkp.iteratedGradient 0 q_g1) - g₂ := by
        have hmap : g₂ = cartesianPPRToLpLM a b M r hab hM2 hr
            (fun ν ↦ f (cartesianNode a b M r ν)) -
            cartesianPPRToLpLM a b M r hab hM2 hr (fun ν ↦ q.val (cartesianNode a b M r ν)) := by
          dsimp only [g₂]; rw [← map_sub]; rfl
        rw [hmap, cartesianPPRToLpLM_interp_eq_iteratedGradient hab hM2 hr q.property q_g1
          (value_polyToWkp_ae Q (isBounded_openBox a b) 1 q_g_c)]; dsimp only [diff]; abel
      have hres_eq :
          TauCeti.Wkp.restrictL hle_sp 1 (lowerOrderN Q (by omega : 1 ≤ r + 2) u - q_g1) =
            lowerOrderN Ω_α (by omega : 1 ≤ r + 2) (u_α - q_wkp) := by
        apply TauCeti.Wkp.ext 1; apply Lp.ext; rw [value_lowerOrderN]
        have hs1 : TauCeti.Wkp.value 1 (lowerOrderN Q (by omega : 1 ≤ r + 2) u - q_g1) =
            TauCeti.Wkp.value (r + 2) u - TauCeti.Wkp.value 1 q_g1 := by
          rw [← TauCeti.Wkp.valueL_apply 1, map_sub, TauCeti.Wkp.valueL_apply,
            TauCeti.Wkp.valueL_apply, value_lowerOrderN]
        have hQ_ae : (TauCeti.Wkp.value 1 (lowerOrderN Q (by omega : 1 ≤ r + 2) u - q_g1) :
            EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Q : Set _)]
            fun x ↦ (TauCeti.Wkp.value (r + 2) u : _ → _) x - q.val x := by
          rw [hs1]
          filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value (r + 2) u) _,
            value_polyToWkp_ae Q (isBounded_openBox a b) 1 q_g_c] with x hx hq1
          rw [hx, Pi.sub_apply, hq1]
        have hs2 : TauCeti.Wkp.value (r + 2) (u_α - q_wkp) =
            TauCeti.Wkp.value (r + 2) u_α - TauCeti.Wkp.value (r + 2) q_wkp := by
          simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL (r + 2)) _ _
        rw [hs2]
        filter_upwards [TauCeti.Wkp.value_restrictL_ae (p := (2 : ℝ≥0∞)) hle_sp 1
            (lowerOrderN Q (by omega : 1 ≤ r + 2) u - q_g1),
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle_sp) hQ_ae,
          Lp.coeFn_sub (TauCeti.Wkp.value (r + 2) u_α) (TauCeti.Wkp.value (r + 2) q_wkp),
          TauCeti.Wkp.value_restrictL_ae (p := (2 : ℝ≥0∞)) hle_sp (r + 2) u,
          value_polyToWkp_ae Ω_α (isBounded_openBox a' b') (r + 2) q_coord] with
          x hx1 hx2 hx3 hx4 hx5
        rw [hx1, hx2, hx3, Pi.sub_apply, hx4, hx5]
      have hgrad_sub : TauCeti.Wkp.iteratedGradient 0 (lowerOrderN Q (by omega : 1 ≤ r + 2) u) -
          TauCeti.Wkp.iteratedGradient 0 q_g1 =
          TauCeti.Wkp.iteratedGradient 0 (lowerOrderN Q (by omega : 1 ≤ r + 2) u - q_g1) := by
        rw [← TauCeti.Wkp.iteratedGradientL_apply, ← TauCeti.Wkp.iteratedGradientL_apply, ← map_sub,
          TauCeti.Wkp.iteratedGradientL_apply]
      have hg1_ae : (TauCeti.Wkp.iteratedGradient 0
            (lowerOrderN Q (by omega : 1 ≤ r + 2) u - q_g1) : _ → _) =ᵐ[
          volume.restrict (Ω_α : Set _)] g₁ :=
        (TauCeti.Wkp.iteratedGradient_restrictL_ae hle_sp 0 _).symm.trans (by rw [hres_eq])
      rw [hdiff_eq, hgrad_sub]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (meshCell_le hab α)) (Lp.coeFn_sub _ g₂),
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle_cell_sp) hg1_ae]
        with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    have hg1_bound : (eLpNorm g₁ 2 μ_α).toReal ≤
        C_bh * (3 : ℝ) ^ (r + 1) * cartesianMeshSize a b M ^ (r + 1) * S_α := by
      have htr := ENNReal.toReal_mono (Lp.eLpNorm_ne_top g₁)
        (eLpNorm_mono_measure g₁ (Measure.restrict_mono_set volume
          (SetLike.coe_subset_coe.mpr hle_cell_sp)))
      rw [← Lp.norm_def] at htr
      have hpow1 : boxMeshSize a' b' ^ (r + 2 - 1) ≤ (3 * cartesianMeshSize a b M) ^ (r + 1) := by
        rw [Nat.add_sub_assoc (by decide : 1 ≤ 2)]; exact pow_le_pow_left₀ hbh'_nn hb'_le _
      calc (eLpNorm g₁ 2 μ_α).toReal
          ≤ sobolevSeminorm Ω_α 1 (r + 2) (by omega) (u_α - q_wkp) :=
            htr.trans_eq (sobolevSeminorm_succ_order _ 0 (r + 2) _ _).symm
        _ ≤ C_bh * boxMeshSize a' b' ^ (r + 2 - 1) * S_α := hq 1 (by omega)
        _ ≤ C_bh * (3 * cartesianMeshSize a b M) ^ (r + 1) * S_α :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hC_bh.le) hS_nn
        _ = _ := by rw [mul_pow]; ring
    have hg2_bound : (eLpNorm g₂ 2 μ_α).toReal ≤
        C_nod * C_emb * √((r + 3 : ℕ) : ℝ) * C_bh * (3 : ℝ) ^ (r + 2) *
          cartesianMeshSize a b M ^ (r + 1) * S_α := by
      let M_B : ℝ := C_nod * C_emb * √((r + 3 : ℕ) : ℝ) * C_bh * (3 : ℝ) ^ (r + 2) *
        cartesianMeshSize a b M ^ (r + 1) * V_sp ^ (-(1 : ℝ) / 2) * S_α
      have hMB_eq : C_nod * (cartesianMeshSize a b M)⁻¹ * B_nod = M_B := by
        dsimp only [B_nod, M_B]; rw [mul_pow, pow_succ _ (r + 1)]; field_simp [hh_pos.ne']; ring
      have hto := eLpNorm_two_toReal_le_of_ae_bound (meshCell a b M α)
        (by rw [meshCell_def]; exact volume_openBox_ne_top _ _)
        ((Lp.aestronglyMeasurable g₂).mono_measure
          (Measure.restrict_mono (meshCell_le hab α) le_rfl))
        (by positivity : 0 ≤ M_B) (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
              (SetLike.coe_subset_coe.mpr (meshCell_le hab α)) (coeFn_cartesianPPRToLpLM_ae
                hab hM2 hr c_diff),
            ae_restrict_mem (meshCell a b M α).isOpen.measurableSet] with x hx hmem
          rw [hx, ← hMB_eq]; exact hnod a b M hab hM2 hγ c_diff α B_nod hc_patch x
            (subset_closure hmem))
      have hV_le : volume.real (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d))) ≤ V_sp := by
        have hlt_α : ∀ k, cellLower a b M α k < cellUpper a b M α k := fun k ↦ by
          rw [cellLower_apply, cellUpper_apply]
          exact strictMono_coarseKnot1D (hab k) (M k) (α k).castSucc_lt_succ
        rw [measureReal_def, meshCell_def, volume_openBox_of_le fun k ↦ (hlt_α k).le,
          ENNReal.toReal_ofReal (Finset.prod_nonneg fun k _ ↦ (sub_pos.mpr (hlt_α k)).le)]
        refine Finset.prod_le_prod₀ (fun k _ ↦ (sub_pos.mpr (hlt_α k)).le) fun k _ ↦ ?_
        dsimp only [a', b']
        rw [cellUpper_sub_cellLower, cellSuperPatchUpper_sub_cellSuperPatchLower]
        have hw : (1 : ℝ) ≤ cellSuperPatchWidth1D (M k) (α k).val := by
          have := two_le_cellSuperPatchWidth1D (M k) (α k).val; exact_mod_cast (by omega : 1 ≤ _)
        simpa using mul_le_mul_of_nonneg_right hw
          (div_nonneg (sub_nonneg.mpr (hab k).le) (Nat.cast_nonneg _))
      have hrp : √(volume.real (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d)))) *
          V_sp ^ (-(1 : ℝ) / 2) ≤ 1 := by
        rw [Real.sqrt_eq_rpow]
        exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow measureReal_nonneg hV_le
          (by positivity)) (Real.rpow_nonneg hV_sp_pos.le _)).trans_eq
          ((Real.rpow_add hV_sp_pos _ _).symm.trans (by norm_num))
      have hmul_eq : √(volume.real (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d)))) * M_B =
          (C_nod * C_emb * √((r + 3 : ℕ) : ℝ) * C_bh * (3 : ℝ) ^ (r + 2) *
            cartesianMeshSize a b M ^ (r + 1) * S_α) *
          (√(volume.real (meshCell a b M α : Set (EuclideanSpace ℝ (Fin d)))) *
            V_sp ^ (-(1 : ℝ) / 2)) := by dsimp [M_B]; ring
      exact hto.trans (hmul_eq.trans_le
        ((mul_le_mul_of_nonneg_left hrp (by positivity)).trans_eq (mul_one _)))
    have hg1_mem : MemLp (g₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ_α :=
      (Lp.memLp g₁).mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hle_cell_sp)
        le_rfl)
    have hg2_mem : MemLp (g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ_α :=
      (Lp.memLp g₂).mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr
        (meshCell_le hab α)) le_rfl)
    rw [← hS_eq, eLpNorm_congr_ae hdiff_cell_ae]
    calc (eLpNorm (fun x ↦ g₁ x - g₂ x) 2 μ_α).toReal
        ≤ (eLpNorm g₁ 2 μ_α).toReal + (eLpNorm g₂ 2 μ_α).toReal :=
          eLpNorm_two_toReal_sub_le hg1_mem hg2_mem
      _ ≤ C_loc * cartesianMeshSize a b M ^ (r + 1) * S_α := by
          linarith [hg1_bound, hg2_bound, show C_loc * cartesianMeshSize a b M ^ (r + 1) * S_α =
            C_bh * (3 : ℝ) ^ (r + 1) * cartesianMeshSize a b M ^ (r + 1) * S_α +
            C_nod * C_emb * √((r + 3 : ℕ) : ℝ) * C_bh * (3 : ℝ) ^ (r + 2) *
              cartesianMeshSize a b M ^ (r + 1) * S_α from by dsimp only [C_loc]; ring]
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (by positivity) (sobolevSeminorm_nonneg _ _ _ _ _)) ?_
  rw [lp_norm_sq_openBox_eq_sum_meshCell hab hM1 diff]
  calc ∑ α, (eLpNorm diff 2 (volume.restrict (meshCell a b M α : Set _))).toReal ^ 2
      ≤ ∑ α, (C_loc * cartesianMeshSize a b M ^ (r + 1) *
          sobolevSeminorm (cellSuperPatch a b M α) (r + 2) (r + 2) le_rfl
            (TauCeti.Wkp.restrictL (cellSuperPatch_le hab hM2 α) (r + 2) u)) ^ 2 :=
        Finset.sum_le_sum fun α _ ↦ pow_le_pow_left₀ ENNReal.toReal_nonneg (hcell_le α) 2
    _ = (C_loc * cartesianMeshSize a b M ^ (r + 1)) ^ 2 *
          ∑ α, sobolevSeminorm (cellSuperPatch a b M α) (r + 2) (r + 2) le_rfl
            (TauCeti.Wkp.restrictL (cellSuperPatch_le hab hM2 α) (r + 2) u) ^ 2 := by
        simp_rw [mul_pow]; rw [← Finset.mul_sum]
    _ ≤ (C_loc * cartesianMeshSize a b M ^ (r + 1)) ^ 2 *
          ((3 : ℝ) ^ d * sobolevSeminorm Q (r + 2) (r + 2) le_rfl u ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_cellSuperPatch_sobolevSeminorm_sq_le hab hM2 u) (sq_nonneg _)
    _ = (C * cartesianMeshSize a b M ^ (r + 1) * sobolevSeminorm Q (r + 2) (r + 2) le_rfl u) ^ 2 :=
        by dsimp only [C]; simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 ^ d)]; ring

end SobolevHConsistency

end FiniteElement
end
