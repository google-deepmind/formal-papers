module

public import PaperLib.Analysis.Sobolev.HilbertSpace.Basic
public import PaperLib.Analysis.Sobolev.SupercriticalComposition
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Supercritical Compact $C^2(\overline{\Omega})$ Jet Embeddings for `SobolevHk`

For a bounded Lipschitz domain $\Omega \subset \mathbb{R}^d$ and supercritical Sobolev order
$k \in \mathbb{N}$ ($d < 2(k - 2)$, equivalently implied by $k > \lceil d / 2 \rceil + 2$), this
module constructs the compact $C^2(\overline{\Omega})$ jet evaluations into
$C_b(\overline{\Omega})$ and their ambient zero-extensions on $\mathbb{R}^d$:

* Supercritical ceiling arithmetic:
  `Sobolev.dim_lt_two_mul_sub_two_of_ceil_div_two_add_two_lt`,
  `Sobolev.dim_lt_two_mul_sub_two_of_intCeil_div_two_add_two_lt`.
* Compact bounded-continuous jet operators: `valBCFCLM`, `gradBCFCLM`,
  `hessianEntryBCFCLM`, `laplacianBCFCLM`, with ambient zero-extensions
  `evalOnClosure`, `gradOnClosure`, `hessianEntryOnClosure`, `laplacianOnClosure`.
* Classical $C^k$ agreement up to $\overline{\Omega}$ (`valBCFCLM_ofContDiffOn`,
  `gradBCFCLM_ofContDiffOn`, `hessianEntryBCFCLM_ofContDiffOn`, `laplacianBCFCLM_ofContDiffOn`)
  and for test functions `ofTestFunctionL`.
* Exact $H^1(\Omega)$ integral norm identity (`norm_castLEL_one_sq_eq_integral`) and interior
  $C^2(\Omega)$ regularity for arbitrary $u \in H^k(\Omega)$
  (`contDiffOn_two_evalOnClosure`, `gradient_evalOnClosure_eq_of_mem`,
  `exists_contDiffOn_two_eq_jetBCFCLM`).
* Weak-to-uniform $C^2(\overline{\Omega})$ subsequence extraction on closed $H^k(\Omega)$-balls
  (`exists_subseq_weak_and_c2_jet_tendsto_on_closedBall`).
* Positive witness at $d = 1, k = 3$ on $B(0, 1)$, threshold sharpness at $d = 2, k = 3$, and
  strict $W^{2,2} < H^2$ norm separation on $B(0, 1) \subset \mathbb{R}^2$.

## References

* Huynh P.N. Le, Thuy T. Le, Loc H. Nguyen, *The Carleman convexification method for
  Hamilton-Jacobi equations on the whole space*, arXiv:2206.09824 (2022) (source licensed under
  CC0 1.0).
-/

public section

noncomputable section

namespace Sobolev

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TauCeti
  TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal InnerProductSpace NNReal
  Topology

/-! ### Section 1: Supercritical Ceiling Arithmetic -/

section CeilingArithmetic

/-- If `⌈(d : ℝ) / 2⌉₊ + 2 < k`, then `2 ≤ k` and `d < 2 * (k - 2)`. -/
theorem dim_lt_two_mul_sub_two_of_ceil_div_two_add_two_lt {d k : ℕ}
    (hk : Nat.ceil ((d : ℝ) / 2) + 2 < k) :
    2 ≤ k ∧ d < 2 * (k - 2) := by
  refine ⟨by omega, ?_⟩
  have hceil : Nat.ceil ((d : ℝ) / 2) + 1 ≤ k - 2 := by omega
  have h1 : (d : ℝ) / 2 ≤ (Nat.ceil ((d : ℝ) / 2) : ℝ) := Nat.le_ceil _
  have h2 : ((Nat.ceil ((d : ℝ) / 2) : ℝ) + 1) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast hceil
  have hd_lt : (d : ℝ) < 2 * ((k - 2 : ℕ) : ℝ) := by linarith
  exact_mod_cast hd_lt

/-- Integer-ceiling variant: if `⌈(d : ℝ) / 2⌉ + 2 < (k : ℤ)`, then `2 ≤ k` and `d < 2 * (k - 2)`.
-/
theorem dim_lt_two_mul_sub_two_of_intCeil_div_two_add_two_lt {d k : ℕ}
    (hk : Int.ceil ((d : ℝ) / 2) + 2 < (k : ℤ)) :
    2 ≤ k ∧ d < 2 * (k - 2) := by
  have hceil_nonneg : (0 : ℤ) ≤ Int.ceil ((d : ℝ) / 2) :=
    Int.ceil_nonneg (by positivity)
  have hk2 : 2 ≤ k := by omega
  have h1 : (d : ℝ) / 2 ≤ (Int.ceil ((d : ℝ) / 2) : ℝ) := Int.le_ceil _
  have h2 : (Int.ceil ((d : ℝ) / 2) : ℝ) + 1 ≤ ((k - 2 : ℕ) : ℝ) := by
    have hZ : Int.ceil ((d : ℝ) / 2) + 1 ≤ ((k - 2 : ℕ) : ℤ) := by omega
    exact_mod_cast hZ
  have hd_lt : (d : ℝ) < 2 * ((k - 2 : ℕ) : ℝ) := by linarith
  exact ⟨hk2, by exact_mod_cast hd_lt⟩

end CeilingArithmetic

/-! ### Section 2: Compact $C^2(\overline{\Omega})$ Jet Operators and Classical Agreement -/

namespace SobolevHk

section JetOperators

variable {d k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private def bcfSMulRightCLM {S E : Type*} [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E) :
    (S →ᵇ ℝ) →L[ℝ] (S →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toContinuousMap := ⟨fun x ↦ f x • e, f.continuous.smul continuous_const⟩
          map_bounded' := by
            obtain ⟨C, hC⟩ := f.bounded
            refine ⟨C * ‖e‖, fun x y ↦ ?_⟩
            rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
            exact mul_le_mul_of_nonneg_right (hC x y) (norm_nonneg e) }
      map_add' := fun f g ↦ by ext x; simp [add_smul]
      map_smul' := fun c f ↦ by ext x; simp [mul_smul] }
    ‖e‖ fun f ↦ by
      rw [BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg e) (norm_nonneg f))]
      intro x
      change ‖f x • e‖ ≤ ‖e‖ * ‖f‖
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg e)

private lemma bcfSMulRightCLM_apply {S E : Type*} [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E) (f : S →ᵇ ℝ) (x : S) :
    bcfSMulRightCLM e f x = f x • e := rfl

private lemma isCompactOperator_sum {ι X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : Finset ι) (T : ι → X →L[ℝ] Y) (hT : ∀ i ∈ s, IsCompactOperator (T i)) :
    IsCompactOperator ⇑(∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using isCompactOperator_zero (M₁ := X) (M₂ := Y)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have haK : IsCompactOperator (T a) := hT a (Finset.mem_insert_self a s)
      have hsK : IsCompactOperator ⇑(∑ i ∈ s, T i) :=
        ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
      simpa only [FunLike.coe_add] using haK.add hsK

/-- Compact continuous linear evaluation operator `SobolevHk Ω k →L[ℝ] (closure Ω →ᵇ ℝ)` in the
supercritical regime `d < 2 * k` on a bounded Lipschitz domain `Ω ⊂ ℝ^d`. -/
def valBCFCLM (hdk : d < 2 * k)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    SobolevHk Ω k →L[ℝ] (closure (Ω : Set (EuclideanSpace ℝ (Fin d))) →ᵇ ℝ) :=
  (Wkp.continuousRepresentativeL hdk hΩ).comp (SobolevHk.toWkpCLE Ω k).toContinuousLinearMap

/-- Definitional unfolding of `valBCFCLM`. -/
theorem valBCFCLM_def (hdk : d < 2 * k)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    valBCFCLM hdk hΩ =
      (Wkp.continuousRepresentativeL hdk hΩ).comp (SobolevHk.toWkpCLE Ω k).toContinuousLinearMap :=
  by rfl

/-- `valBCFCLM` is a compact continuous linear operator. -/
theorem isCompactOperator_valBCFCLM (hdk : d < 2 * k)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (valBCFCLM hdk hΩ) :=
  (Wkp.isCompactOperator_continuousRepresentativeL hdk hΩ).comp_clm
    (SobolevHk.toWkpCLE Ω k).toContinuousLinearMap

/-- Almost everywhere on `Ω`, `valBCFCLM hdk hΩ u` agrees with `SobolevHk.valueL u`. -/
theorem valBCFCLM_ae (hdk : d < 2 * k)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) :
    ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      valBCFCLM hdk hΩ u ⟨x, subset_closure hx⟩ = SobolevHk.valueL u x := by
  simpa only [valBCFCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    SobolevHk.toWkpCLE_apply, SobolevHk.valueL_apply] using
    Wkp.continuousRepresentativeL_ae hdk hΩ u.toWkp

/-- Restricted-measure formulation of `valBCFCLM_ae`. -/
theorem valueL_ae_eq_valBCFCLM (hdk : d < 2 * k)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∃ hx : x ∈ Ω,
        SobolevHk.valueL u x = valBCFCLM hdk hΩ u ⟨x, subset_closure hx⟩ := by
  simpa only [valBCFCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    SobolevHk.toWkpCLE_apply, SobolevHk.valueL_apply] using
    Wkp.value_ae_eq_continuousRepresentativeL hdk hΩ u.toWkp

/-- Uniqueness of `valBCFCLM` by a.e. agreement on `Ω` with a continuous function on `closure Ω`.
-/
theorem valBCFCLM_eq_of_ae_eq (hdk : d < 2 * k)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) {f : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) → ℝ}
    (hf : Continuous f)
    (hae : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, f ⟨x, subset_closure hx⟩ = SobolevHk.valueL u x) :
    ∀ y : closure (Ω : Set (EuclideanSpace ℝ (Fin d))), valBCFCLM hdk hΩ u y = f y := by
  have hae' : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      f ⟨x, subset_closure hx⟩ = Wkp.value k u.toWkp x := by
    filter_upwards [hae] with x hx hxΩ
    rw [hx hxΩ, SobolevHk.valueL_apply]
  simpa only [valBCFCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    SobolevHk.toWkpCLE_apply] using
    Wkp.continuousRepresentativeL_eq_of_ae_eq hdk hΩ u.toWkp hf hae'

/-- `valBCFCLM` commutes with order lowering `SobolevHk.castLEL`. -/
theorem valBCFCLM_castLEL {m : ℕ} (hdm : d < 2 * m) (hmk : m ≤ k)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) (y : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    valBCFCLM hdm hΩ (SobolevHk.castLEL hmk u) y =
      valBCFCLM (lt_of_lt_of_le hdm (Nat.mul_le_mul_left 2 hmk)) hΩ u y := by
  refine valBCFCLM_eq_of_ae_eq hdm hΩ (SobolevHk.castLEL hmk u)
    (valBCFCLM (lt_of_lt_of_le hdm (Nat.mul_le_mul_left 2 hmk)) hΩ u).continuous ?_ y
  filter_upwards [valBCFCLM_ae (lt_of_lt_of_le hdm (Nat.mul_le_mul_left 2 hmk)) hΩ u] with x hx hxΩ
  rw [hx hxΩ, SobolevHk.valueL_castLEL]

/-- Compact continuous linear gradient operator
`SobolevHk Ω k →L[ℝ] (closure Ω →ᵇ EuclideanSpace ℝ (Fin d))` when `1 ≤ k` and `d < 2 * (k - 1)`.
-/
def gradBCFCLM (hk1 : 1 ≤ k) (hdk1 : d < 2 * (k - 1))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    SobolevHk Ω k →L[ℝ]
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d))) →ᵇ EuclideanSpace ℝ (Fin d)) :=
  ∑ i : Fin d,
    (bcfSMulRightCLM (EuclideanSpace.single i (1 : ℝ))).comp
      ((valBCFCLM hdk1 hΩ).comp
        ((SobolevHk.partialDerivL i).comp (SobolevHk.castLEL (Nat.sub_add_cancel hk1).le)))

/-- Definitional coordinate expansion of `gradBCFCLM`. -/
theorem gradBCFCLM_apply (hk1 : 1 ≤ k) (hdk1 : d < 2 * (k - 1))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) (y : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    gradBCFCLM hk1 hdk1 hΩ u y =
      ∑ i : Fin d,
        valBCFCLM hdk1 hΩ
          (SobolevHk.partialDerivL i (SobolevHk.castLEL (Nat.sub_add_cancel hk1).le u)) y •
          EuclideanSpace.single i (1 : ℝ) := by
  simp [gradBCFCLM, bcfSMulRightCLM_apply]

/-- Coordinate projection of `gradBCFCLM`. -/
@[simp]
theorem gradBCFCLM_coord (hk1 : 1 ≤ k) (hdk1 : d < 2 * (k - 1))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) (y : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (j : Fin d) :
    gradBCFCLM hk1 hdk1 hΩ u y j =
      valBCFCLM hdk1 hΩ
        (SobolevHk.partialDerivL j (SobolevHk.castLEL (Nat.sub_add_cancel hk1).le u)) y := by
  rw [gradBCFCLM_apply]
  let term : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    valBCFCLM hdk1 hΩ
      (SobolevHk.partialDerivL i (SobolevHk.castLEL (Nat.sub_add_cancel hk1).le u)) y •
      EuclideanSpace.single i (1 : ℝ)
  have hsum : (∑ i : Fin d, term i).ofLp j = ∑ i : Fin d, (term i).ofLp j := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  change (∑ i : Fin d, term i).ofLp j = _
  rw [hsum, Finset.sum_eq_single j]
  · simp [term, EuclideanSpace.single]
  · intro i _ hij
    have hij' : j ≠ i := hij.symm
    simp [term, EuclideanSpace.single, hij']
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- `gradBCFCLM` is a compact continuous linear operator. -/
theorem isCompactOperator_gradBCFCLM (hk1 : 1 ≤ k) (hdk1 : d < 2 * (k - 1))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (gradBCFCLM hk1 hdk1 hΩ) := by
  change IsCompactOperator ⇑(∑ i : Fin d,
    (bcfSMulRightCLM (EuclideanSpace.single i (1 : ℝ))).comp
      ((valBCFCLM hdk1 hΩ).comp
        ((SobolevHk.partialDerivL i).comp (SobolevHk.castLEL (Nat.sub_add_cancel hk1).le))))
  refine isCompactOperator_sum Finset.univ
    (fun i : Fin d ↦ (bcfSMulRightCLM (EuclideanSpace.single i (1 : ℝ))).comp
      ((valBCFCLM hdk1 hΩ).comp
        ((SobolevHk.partialDerivL i).comp (SobolevHk.castLEL (Nat.sub_add_cancel hk1).le))))
    fun i _ ↦ ?_
  exact (((isCompactOperator_valBCFCLM hdk1 hΩ).comp_clm
    ((SobolevHk.partialDerivL i).comp (SobolevHk.castLEL (Nat.sub_add_cancel hk1).le))).clm_comp
    (bcfSMulRightCLM (EuclideanSpace.single i (1 : ℝ))))

/-- Compact continuous linear `(i, j)` Hessian-entry operator
`SobolevHk Ω k →L[ℝ] (closure Ω →ᵇ ℝ)` when `2 ≤ k` and `d < 2 * (k - 2)`. -/
def hessianEntryBCFCLM (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i j : Fin d) :
    SobolevHk Ω k →L[ℝ] (closure (Ω : Set (EuclideanSpace ℝ (Fin d))) →ᵇ ℝ) :=
  (valBCFCLM hdk2 hΩ).comp
    ((SobolevHk.partialDerivL i).comp
      ((SobolevHk.partialDerivL j).comp (SobolevHk.castLEL (Nat.sub_add_cancel hk2).le)))

/-- Definitional unfolding of `hessianEntryBCFCLM`. -/
theorem hessianEntryBCFCLM_apply (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i j : Fin d)
    (u : SobolevHk Ω k) :
    hessianEntryBCFCLM hk2 hdk2 hΩ i j u =
      valBCFCLM hdk2 hΩ (SobolevHk.partialDerivL i
        (SobolevHk.partialDerivL j (SobolevHk.castLEL (Nat.sub_add_cancel hk2).le u))) := by
  rw [hessianEntryBCFCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]

/-- `hessianEntryBCFCLM` is a compact continuous linear operator. -/
theorem isCompactOperator_hessianEntryBCFCLM (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i j : Fin d) :
    IsCompactOperator (hessianEntryBCFCLM hk2 hdk2 hΩ i j) :=
  (isCompactOperator_valBCFCLM hdk2 hΩ).comp_clm _

/-- Symmetry of the continuous Hessian entries:
`hessianEntryBCFCLM i j u = hessianEntryBCFCLM j i u`. -/
theorem hessianEntryBCFCLM_symm (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (i j : Fin d)
    (u : SobolevHk Ω k) :
    hessianEntryBCFCLM hk2 hdk2 hΩ i j u = hessianEntryBCFCLM hk2 hdk2 hΩ j i u := by
  rw [hessianEntryBCFCLM_apply, hessianEntryBCFCLM_apply, SobolevHk.partialDerivL_def,
    SobolevHk.partialDerivL_def, SobolevHk.partialDerivL_def, SobolevHk.partialDerivL_def]
  congr 1
  exact SobolevHk.lineDerivL_comm (Ω := Ω) (EuclideanSpace.single i (1 : ℝ))
    (EuclideanSpace.single j (1 : ℝ)) (SobolevHk.castLEL (Nat.sub_add_cancel hk2).le u)

/-- Compact continuous linear Laplacian evaluation operator
`SobolevHk Ω k →L[ℝ] (closure Ω →ᵇ ℝ)` when `2 ≤ k` and `d < 2 * (k - 2)`. -/
def laplacianBCFCLM (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    SobolevHk Ω k →L[ℝ] (closure (Ω : Set (EuclideanSpace ℝ (Fin d))) →ᵇ ℝ) :=
  ∑ i : Fin d, hessianEntryBCFCLM hk2 hdk2 hΩ i i

/-- Trace formula for `laplacianBCFCLM`. -/
theorem laplacianBCFCLM_eq_sum_diag (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) :
    laplacianBCFCLM hk2 hdk2 hΩ u = ∑ i : Fin d, hessianEntryBCFCLM hk2 hdk2 hΩ i i u := by
  simp [laplacianBCFCLM]

/-- `laplacianBCFCLM` equals `valBCFCLM` composed with `SobolevHk.laplacianL`. -/
theorem laplacianBCFCLM_eq_valBCFCLM_laplacianL (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) :
    laplacianBCFCLM hk2 hdk2 hΩ u =
      valBCFCLM hdk2 hΩ
        (SobolevHk.laplacianL (SobolevHk.castLEL (Nat.sub_add_cancel hk2).le u)) := by
  rw [laplacianBCFCLM_eq_sum_diag, SobolevHk.laplacianL_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hessianEntryBCFCLM_apply]

/-- `laplacianBCFCLM` is a compact continuous linear operator. -/
theorem isCompactOperator_laplacianBCFCLM (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (laplacianBCFCLM hk2 hdk2 hΩ) := by
  change IsCompactOperator ⇑(∑ i : Fin d, hessianEntryBCFCLM hk2 hdk2 hΩ i i)
  exact isCompactOperator_sum Finset.univ (fun i : Fin d ↦ hessianEntryBCFCLM hk2 hdk2 hΩ i i)
    fun i _ ↦ isCompactOperator_hessianEntryBCFCLM hk2 hdk2 hΩ i i

/-- Ambient zero-extension of `valBCFCLM` to `EuclideanSpace ℝ (Fin d)`. -/
def evalOnClosure (hdk : d < 2 * k)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) then
    valBCFCLM hdk hΩ u ⟨x, hx⟩
  else 0

/-- Ambient zero-extension of `gradBCFCLM` to `EuclideanSpace ℝ (Fin d)`. -/
def gradOnClosure (hk1 : 1 ≤ k) (hdk1 : d < 2 * (k - 1))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) then
    gradBCFCLM hk1 hdk1 hΩ u ⟨x, hx⟩
  else 0

/-- Ambient zero-extension of `hessianEntryBCFCLM` to `EuclideanSpace ℝ (Fin d)`. -/
def hessianEntryOnClosure (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (i j : Fin d) (u : SobolevHk Ω k) (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) then
    hessianEntryBCFCLM hk2 hdk2 hΩ i j u ⟨x, hx⟩
  else 0

/-- Ambient zero-extension of `laplacianBCFCLM` to `EuclideanSpace ℝ (Fin d)`. -/
def laplacianOnClosure (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) then
    laplacianBCFCLM hk2 hdk2 hΩ u ⟨x, hx⟩
  else 0

@[simp]
theorem evalOnClosure_eq_of_mem_closure (hdk : d < 2 * k)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    evalOnClosure hdk hΩ u x = valBCFCLM hdk hΩ u ⟨x, hx⟩ := by
  classical
  exact dite_eq_left hx

@[simp]
theorem gradOnClosure_eq_of_mem_closure (hk1 : 1 ≤ k) (hdk1 : d < 2 * (k - 1))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    gradOnClosure hk1 hdk1 hΩ u x = gradBCFCLM hk1 hdk1 hΩ u ⟨x, hx⟩ := by
  classical
  exact dite_eq_left hx

@[simp]
theorem hessianEntryOnClosure_eq_of_mem_closure (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (i j : Fin d) (u : SobolevHk Ω k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    hessianEntryOnClosure hk2 hdk2 hΩ i j u x = hessianEntryBCFCLM hk2 hdk2 hΩ i j u ⟨x, hx⟩ := by
  classical
  exact dite_eq_left hx

@[simp]
theorem laplacianOnClosure_eq_of_mem_closure (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    laplacianOnClosure hk2 hdk2 hΩ u x = laplacianBCFCLM hk2 hdk2 hΩ u ⟨x, hx⟩ := by
  classical
  exact dite_eq_left hx

/-- `evalOnClosure hdk hΩ u` is continuous on `closure Ω`. -/
theorem continuousOn_evalOnClosure (hdk : d < 2 * k)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) :
    ContinuousOn (evalOnClosure hdk hΩ u) (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcon : (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))).domRestrict
      (evalOnClosure hdk hΩ u) = valBCFCLM hdk hΩ u := by
    ext ⟨x, hx⟩
    exact evalOnClosure_eq_of_mem_closure hdk hΩ u hx
  rw [hcon]; exact (valBCFCLM hdk hΩ u).continuous

/-- `gradOnClosure hk1 hdk1 hΩ u` is continuous on `closure Ω`. -/
theorem continuousOn_gradOnClosure (hk1 : 1 ≤ k) (hdk1 : d < 2 * (k - 1))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) :
    ContinuousOn (gradOnClosure hk1 hdk1 hΩ u)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcon : (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))).domRestrict
      (gradOnClosure hk1 hdk1 hΩ u) = gradBCFCLM hk1 hdk1 hΩ u := by
    ext ⟨x, hx⟩ i
    exact congrFun (congrArg WithLp.ofLp (gradOnClosure_eq_of_mem_closure hk1 hdk1 hΩ u hx)) i
  rw [hcon]; exact (gradBCFCLM hk1 hdk1 hΩ u).continuous

/-- `hessianEntryOnClosure hk2 hdk2 hΩ i j u` is continuous on `closure Ω`. -/
theorem continuousOn_hessianEntryOnClosure (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (i j : Fin d) (u : SobolevHk Ω k) :
    ContinuousOn (hessianEntryOnClosure hk2 hdk2 hΩ i j u)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcon : (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))).domRestrict
      (hessianEntryOnClosure hk2 hdk2 hΩ i j u) = hessianEntryBCFCLM hk2 hdk2 hΩ i j u := by
    ext ⟨x, hx⟩
    exact hessianEntryOnClosure_eq_of_mem_closure hk2 hdk2 hΩ i j u hx
  rw [hcon]; exact (hessianEntryBCFCLM hk2 hdk2 hΩ i j u).continuous

/-- `laplacianOnClosure hk2 hdk2 hΩ u` is continuous on `closure Ω`. -/
theorem continuousOn_laplacianOnClosure (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) :
    ContinuousOn (laplacianOnClosure hk2 hdk2 hΩ u)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcon : (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))).domRestrict
      (laplacianOnClosure hk2 hdk2 hΩ u) = laplacianBCFCLM hk2 hdk2 hΩ u := by
    ext ⟨x, hx⟩
    exact laplacianOnClosure_eq_of_mem_closure hk2 hdk2 hΩ u hx
  rw [hcon]; exact (laplacianBCFCLM hk2 hdk2 hΩ u).continuous

/-- Almost everywhere on `Ω`, `evalOnClosure hdk hΩ u` agrees with `SobolevHk.valueL u`. -/
theorem evalOnClosure_ae (hdk : d < 2 * k)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) :
    evalOnClosure hdk hΩ u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (SobolevHk.valueL u : EuclideanSpace ℝ (Fin d) → ℝ) := by
  filter_upwards [valueL_ae_eq_valBCFCLM hdk hΩ u] with x ⟨hxΩ, hxeq⟩
  rw [evalOnClosure_eq_of_mem_closure hdk hΩ u (subset_closure hxΩ), hxeq]

/-- The closure of a bounded Lipschitz domain in `ℝ^d` is compact. -/
theorem isCompact_closure_of_isBoundedLipschitzDomain
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure

/-- For `f ∈ C^k(U)` on an open neighborhood `U` of `closure Ω`, `valBCFCLM` agrees with `f`
everywhere on `closure Ω` (and in particular on `frontier Ω`). -/
theorem valBCFCLM_ofContDiffOn (hdk : d < 2 * k)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {U_open : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U_open)
    (hcl : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U_open)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ k f U_open)
    (y : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    valBCFCLM hdk hΩ (SobolevHk.ofContDiffOn hU
      (isCompact_closure_of_isBoundedLipschitzDomain hΩ) hcl hf) y = f y := by
  refine valBCFCLM_eq_of_ae_eq hdk hΩ _
    ((hf.continuousOn.mono hcl).comp_continuous continuous_subtypeVal fun z ↦ z.property) ?_ y
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp
    (SobolevHk.valueL_ofContDiffOn_ae (Ω := Ω) hU
      (isCompact_closure_of_isBoundedLipschitzDomain hΩ) hcl hf)] with x hx hxΩ
  exact (hx hxΩ).symm

/-- For `f ∈ C^k(U)` on an open neighborhood `U` of `closure Ω`, `gradBCFCLM` agrees with
`gradient f` everywhere on `closure Ω`. -/
theorem gradBCFCLM_ofContDiffOn (hk1 : 1 ≤ k) (hdk1 : d < 2 * (k - 1))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {U_open : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U_open)
    (hcl : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U_open)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ k f U_open)
    (y : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    gradBCFCLM hk1 hdk1 hΩ (SobolevHk.ofContDiffOn hU
      (isCompact_closure_of_isBoundedLipschitzDomain hΩ) hcl hf) y = gradient f y := by
  have hK := isCompact_closure_of_isBoundedLipschitzDomain hΩ
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
  have hf1 : ContDiffOn ℝ ((k - 1 + 1 : ℕ) : WithTop ℕ∞) f U_open := by
    simpa only [← hk_eq] using hf
  ext i
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))
  have hg₁ : ContDiffOn ℝ ((k - 1 : ℕ) : WithTop ℕ∞) g₁ U_open :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn
      (hf1.fderiv_of_isOpen hU (by exact_mod_cast le_rfl))
  rw [gradBCFCLM_coord, SobolevHk.castLEL_ofContDiffOn (Nat.sub_add_cancel hk1).le hU hK hcl hf,
    SobolevHk.partialDerivL_def]
  have hline : SobolevHk.lineDerivL (EuclideanSpace.single i (1 : ℝ))
      (SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hf1) =
      SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hg₁ :=
    SobolevHk.lineDerivL_ofContDiffOn _ hU hK hcl hf1
  rw [hline, valBCFCLM_ofContDiffOn hdk1 hΩ hU hcl hg₁ y]
  have hdual : fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)) =
      ⟪EuclideanSpace.single i (1 : ℝ), gradient f y⟫_ℝ := by
    rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hret : (fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)) : ℝ) = (gradient f y).ofLp i := by
    rw [hdual, EuclideanSpace.inner_single_left]
    simp
  exact hret

/-- For `f ∈ C^k(U)` on an open neighborhood `U` of `closure Ω`, `hessianEntryBCFCLM i j` agrees
with `iteratedFDeriv ℝ 2 f y ![eᵢ, eⱼ]` everywhere on `closure Ω`. -/
theorem hessianEntryBCFCLM_ofContDiffOn (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {U_open : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U_open)
    (hcl : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U_open)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ k f U_open)
    (i j : Fin d) (y : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    hessianEntryBCFCLM hk2 hdk2 hΩ i j (SobolevHk.ofContDiffOn hU
      (isCompact_closure_of_isBoundedLipschitzDomain hΩ) hcl hf) y =
      iteratedFDeriv ℝ 2 f y
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := by
  have hK := isCompact_closure_of_isBoundedLipschitzDomain hΩ
  have hk_eq : k = (k - 2) + 2 := (Nat.sub_add_cancel hk2).symm
  have hf2 : ContDiffOn ℝ (((k - 2 + 1) + 1 : ℕ) : WithTop ℕ∞) f U_open := by
    simpa only [← hk_eq] using hf
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))
  have hg₁ : ContDiffOn ℝ ((k - 2 + 1 : ℕ) : WithTop ℕ∞) g₁ U_open :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp_contDiffOn
      (hf2.fderiv_of_isOpen hU (by exact_mod_cast le_rfl))
  let g₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ fderiv ℝ g₁ x (EuclideanSpace.single i (1 : ℝ))
  have hg₂ : ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) g₂ U_open :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn
      (hg₁.fderiv_of_isOpen hU (by exact_mod_cast le_rfl))
  rw [hessianEntryBCFCLM_apply,
    SobolevHk.castLEL_ofContDiffOn (Nat.sub_add_cancel hk2).le hU hK hcl hf,
    SobolevHk.partialDerivL_def, SobolevHk.partialDerivL_def]
  have hline1 : SobolevHk.lineDerivL (EuclideanSpace.single j (1 : ℝ))
      (SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hf2) =
      SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hg₁ :=
    SobolevHk.lineDerivL_ofContDiffOn _ hU hK hcl hf2
  rw [hline1]
  have hline2 : SobolevHk.lineDerivL (EuclideanSpace.single i (1 : ℝ))
      (SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hg₁) =
      SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hg₂ :=
    SobolevHk.lineDerivL_ofContDiffOn _ hU hK hcl hg₁
  rw [hline2, valBCFCLM_ofContDiffOn hdk2 hΩ hU hcl hg₂ y]
  have hfc : ContDiffAt ℝ (2 : ℕ∞ω) f y :=
    (hf.of_le (by exact_mod_cast hk2)).contDiffAt (hU.mem_nhds (hcl y.property))
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hfc.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hcomp := fderiv_clm_apply hdf (differentiableAt_const (EuclideanSpace.single j (1 : ℝ)))
  have h1 : fderiv ℝ g₁ y (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) := by
    change fderiv ℝ (fun x ↦ fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) y
        (EuclideanSpace.single i (1 : ℝ)) = _
    rw [hcomp, fderiv_const_apply]
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  have hsym : fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) =
      fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) :=
    (_root_.ContDiffAt.isSymmSndFDerivAt hfc (by simp)).eq _ _
  change fderiv ℝ g₁ y (EuclideanSpace.single i (1 : ℝ)) = _
  rw [h1, hsym, iteratedFDeriv_two_apply]
  exact (_root_.ContDiffAt.isSymmSndFDerivAt hfc (by simp)).eq _ _ |>.symm

/-- For `f ∈ C^k(U)` on an open neighborhood `U` of `closure Ω`, `laplacianBCFCLM` agrees with
the classical Laplacian `Δ f` everywhere on `closure Ω`. -/
theorem laplacianBCFCLM_ofContDiffOn (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {U_open : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U_open)
    (hcl : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U_open)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ k f U_open)
    (y : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    laplacianBCFCLM hk2 hdk2 hΩ (SobolevHk.ofContDiffOn hU
      (isCompact_closure_of_isBoundedLipschitzDomain hΩ) hcl hf) y =
      Δ f y := by
  rw [laplacianBCFCLM_eq_sum_diag, FunLike.coe_sum, Finset.sum_apply]
  have hsum : ∑ i : Fin d, hessianEntryBCFCLM hk2 hdk2 hΩ i i
      (SobolevHk.ofContDiffOn hU (isCompact_closure_of_isBoundedLipschitzDomain hΩ) hcl hf) y =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 f y
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] :=
    Finset.sum_congr rfl fun i _ ↦ hessianEntryBCFCLM_ofContDiffOn hk2 hdk2 hΩ hU hcl hf i i y
  rw [hsum, laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [EuclideanSpace.basisFun_apply]

/-- For a whole-space test function `φ : 𝓓(⊤, ℝ)`, `valBCFCLM` agrees with `φ` on `closure Ω`. -/
theorem valBCFCLM_ofTestFunctionL (hdk : d < 2 * k)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (y : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    valBCFCLM hdk hΩ (SobolevHk.ofTestFunctionL φ) y = φ y := by
  rw [SobolevHk.ofTestFunctionL_eq_ofContDiffOn (isCompact_closure_of_isBoundedLipschitzDomain hΩ)]
  exact valBCFCLM_ofContDiffOn hdk hΩ isOpen_univ (subset_univ _) _ y

/-- For a whole-space test function `φ : 𝓓(⊤, ℝ)`, `gradBCFCLM` agrees with `gradient φ` on
`closure Ω`. -/
theorem gradBCFCLM_ofTestFunctionL (hk1 : 1 ≤ k) (hdk1 : d < 2 * (k - 1))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (y : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    gradBCFCLM hk1 hdk1 hΩ (SobolevHk.ofTestFunctionL φ) y = gradient (φ : _ → ℝ) y := by
  rw [SobolevHk.ofTestFunctionL_eq_ofContDiffOn (isCompact_closure_of_isBoundedLipschitzDomain hΩ)]
  exact gradBCFCLM_ofContDiffOn hk1 hdk1 hΩ isOpen_univ (subset_univ _) _ y

/-- For a whole-space test function `φ : 𝓓(⊤, ℝ)`, `hessianEntryBCFCLM` agrees with
`iteratedFDeriv ℝ 2 φ y ![eᵢ, eⱼ]` on `closure Ω`. -/
theorem hessianEntryBCFCLM_ofTestFunctionL (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (i j : Fin d)
    (y : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    hessianEntryBCFCLM hk2 hdk2 hΩ i j (SobolevHk.ofTestFunctionL φ) y =
      iteratedFDeriv ℝ 2 (φ : _ → ℝ) y
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := by
  rw [SobolevHk.ofTestFunctionL_eq_ofContDiffOn (isCompact_closure_of_isBoundedLipschitzDomain hΩ)]
  exact hessianEntryBCFCLM_ofContDiffOn hk2 hdk2 hΩ isOpen_univ (subset_univ _) _ i j y

/-- For a whole-space test function `φ : 𝓓(⊤, ℝ)`, `laplacianBCFCLM` agrees with `Δ φ` on
`closure Ω`. -/
theorem laplacianBCFCLM_ofTestFunctionL (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (y : closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    laplacianBCFCLM hk2 hdk2 hΩ (SobolevHk.ofTestFunctionL φ) y = Δ (φ : _ → ℝ) y := by
  rw [SobolevHk.ofTestFunctionL_eq_ofContDiffOn (isCompact_closure_of_isBoundedLipschitzDomain hΩ)]
  exact laplacianBCFCLM_ofContDiffOn hk2 hdk2 hΩ isOpen_univ (subset_univ _) _ y

end JetOperators

/-! ### Section 3: Exact $H^1(\Omega)$ Norm Identity and Interior $C^2(\Omega)$ Regularity -/

section InteriorAndH1

variable {d k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Exact $H^1(\Omega)$ integral norm identity**: for $1 \le k$ and $d < 2(k - 1)$,
`‖castLEL (1 ≤ k) u‖ ^ 2 = ∫ x in Ω, (|evalOnClosure u x| ^ 2 + ‖gradOnClosure u x‖ ^ 2)`. -/
theorem norm_castLEL_one_sq_eq_integral (hk1 : 1 ≤ k) (hdk1 : d < 2 * (k - 1))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) :
    ‖SobolevHk.castLEL hk1 u‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (|evalOnClosure (lt_of_lt_of_le hdk1 (by omega)) hΩ u x| ^ 2 +
          ‖gradOnClosure hk1 hdk1 hΩ u x‖ ^ 2) := by
  have hdk : d < 2 * k := lt_of_lt_of_le hdk1 (by omega)
  let u₁ : W1p volume Ω 2 := (SobolevHk.castLEL hk1 u).toWkp
  have hnorm1 : ‖SobolevHk.castLEL hk1 u‖ ^ 2 =
      ‖W1p.value u₁‖ ^ 2 + ‖W1p.gradient u₁‖ ^ 2 := by
    rw [← SobolevHk.norm_toWkp_one (SobolevHk.castLEL hk1 u)]
    exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u₁
  have hval_u₁_eq : W1p.value u₁ = SobolevHk.valueL u := by
    calc W1p.value u₁
        = Wkp.value 1 (SobolevHk.castLEL hk1 u).toWkp :=
          (Wkp.value_one (SobolevHk.castLEL hk1 u).toWkp).symm
      _ = SobolevHk.valueL (SobolevHk.castLEL hk1 u) := (SobolevHk.valueL_apply _).symm
      _ = SobolevHk.valueL u := SobolevHk.valueL_castLEL hk1 u
  have hval_ae : evalOnClosure hdk hΩ u =ᵐ[volume.restrict (Ω : Set _)]
      (W1p.value u₁ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [hval_u₁_eq]
    exact evalOnClosure_ae hdk hΩ u
  have hgrad_ae : gradOnClosure hk1 hdk1 hΩ u =ᵐ[volume.restrict (Ω : Set _)]
      (W1p.gradient u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
    have hcoord : ∀ i : Fin d,
        (fun x ↦ gradOnClosure hk1 hdk1 hΩ u x i) =ᵐ[volume.restrict (Ω : Set _)]
          (fun x ↦ W1p.gradient u₁ x i) := fun i ↦ by
      have hweak_u : HasWeakLineDerivOn volume Ω (SobolevHk.valueL u)
          (fun x ↦ gradOnClosure hk1 hdk1 hΩ u x i) (EuclideanSpace.single i (1 : ℝ)) := by
        have hderiv := SobolevHk.hasWeakLineDerivOn_lineDerivL
          (EuclideanSpace.single i (1 : ℝ)) (SobolevHk.castLEL (Nat.sub_add_cancel hk1).le u)
        rw [SobolevHk.valueL_castLEL] at hderiv
        refine hderiv.congr_ae_deriv ?_
        filter_upwards [valueL_ae_eq_valBCFCLM hdk1 hΩ
          (SobolevHk.partialDerivL i (SobolevHk.castLEL (Nat.sub_add_cancel hk1).le u))] with
            x ⟨hxΩ, hxeq⟩
        rw [gradOnClosure_eq_of_mem_closure hk1 hdk1 hΩ u (subset_closure hxΩ),
          gradBCFCLM_coord, ← hxeq, SobolevHk.partialDerivL_def]
      have hweak_w1p : HasWeakLineDerivOn volume Ω (SobolevHk.valueL u)
          (fun x ↦ W1p.gradient u₁ x i) (EuclideanSpace.single i (1 : ℝ)) := by
        have hg := (W1p.hasWeakFDerivOn u₁).hasWeakLineDerivOn
          (EuclideanSpace.single i (1 : ℝ))
        rw [hval_u₁_eq] at hg
        refine hg.congr_ae_deriv ?_
        exact Eventually.of_forall fun x ↦ by
          simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
      exact hweak_u.ae_eq hweak_w1p
    have hcoord' : ∀ᵐ x ∂volume.restrict (Ω : Set _),
        ∀ i : Fin d, gradOnClosure hk1 hdk1 hΩ u x i = W1p.gradient u₁ x i :=
      ae_all_iff.mpr hcoord
    filter_upwards [hcoord'] with x hx
    ext i; exact hx i
  have hval_int : IntegrableOn (fun x ↦ |evalOnClosure hdk hΩ u x| ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    have him : Integrable (fun x ↦ (W1p.value u₁ x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (memLp_two_iff_integrable_sq (Lp.memLp (W1p.value u₁)).aestronglyMeasurable).mp
        (Lp.memLp (W1p.value u₁))
    exact him.congr (hval_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx, sq_abs])
  have hgrad_int : IntegrableOn (fun x ↦ ‖gradOnClosure hk1 hdk1 hΩ u x‖ ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (W1p.gradient u₁)).aestronglyMeasurable).mp
      (Lp.memLp (W1p.gradient u₁))).congr
      (hgrad_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hval_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |evalOnClosure hdk hΩ u x| ^ 2 = ‖W1p.value u₁‖ ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq u₁]
    exact integral_congr_ae (hval_ae.mono fun x hx ↦ by dsimp only; rw [hx, sq_abs])
  have hgrad_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖gradOnClosure hk1 hdk1 hΩ u x‖ ^ 2 = ‖W1p.gradient u₁‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u₁]
    exact integral_congr_ae (hgrad_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hnorm1, integral_add hval_int hgrad_int, hval_eq, hgrad_eq]

/-- **Interior $C^2(\Omega)$ regularity for arbitrary $u \in H^k(\Omega)$**: when `2 ≤ k` and
`d < 2 * (k - 2)`, the ambient continuous closure representative `evalOnClosure u` belongs to
`ContDiffOn ℝ 2 _ Ω`. -/
theorem contDiffOn_two_evalOnClosure (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) :
    ContDiffOn ℝ 2 (evalOnClosure (lt_of_lt_of_le hdk2 (by omega)) hΩ u)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hdk : d < 2 * k := lt_of_lt_of_le hdk2 (by omega)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin d)) < 2 * (k - 2) := by
    simpa [finrank_euclideanSpace_fin] using hdk2
  let w : Wkp volume Ω 2 (k - 2 + 2) := Wkp.toOrderL (Nat.sub_add_cancel hk2).le u.toWkp
  obtain ⟨g, hg, hwg⟩ := Wkp.exists_contDiffOn_ae_eq (Omega := Ω) hfin 2 w
  have hval_eq : (SobolevHk.valueL u : EuclideanSpace ℝ (Fin d) → ℝ) =
      (Wkp.value (k - 2 + 2) w : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [SobolevHk.valueL_apply, Wkp.value_toOrderL]
  have heval_ae : evalOnClosure hdk hΩ u =ᵐ[volume.restrict (Ω : Set _)] g := by
    refine (evalOnClosure_ae hdk hΩ u).trans ?_
    rw [hval_eq]
    exact hwg
  have hcongr : EqOn (evalOnClosure hdk hΩ u) g (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    exact Measure.eqOn_open_of_ae_eq heval_ae Ω.isOpen
      (continuousOn_evalOnClosure hdk hΩ u |>.mono subset_closure) hg.continuousOn hx
  exact hg.congr hcongr

/-- **Interior gradient identity**: on `Ω`, the classical gradient of `evalOnClosure u` equals
`gradOnClosure u` (and `gradBCFCLM u`). -/
theorem gradient_evalOnClosure_eq_of_mem (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    gradient (evalOnClosure (lt_of_lt_of_le hdk2 (by omega)) hΩ u) x =
      gradOnClosure (by omega : 1 ≤ k) (lt_of_lt_of_le hdk2 (by omega)) hΩ u x := by
  have hdk : d < 2 * k := lt_of_lt_of_le hdk2 (by omega)
  have hdk1 : d < 2 * (k - 1) := lt_of_lt_of_le hdk2 (by omega)
  have hk1 : 1 ≤ k := by omega
  have hC2 := contDiffOn_two_evalOnClosure hk2 hdk2 hΩ u
  have hC1 : ContDiffOn ℝ 1 (evalOnClosure hdk hΩ u) (Ω : Set _) := hC2.of_le (by norm_num)
  have hcont_grad : ContinuousOn (gradient (evalOnClosure hdk hΩ u)) (Ω : Set _) := by
    have hfd := hC1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
    exact (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn hfd
  have hcont_g : ContinuousOn (gradOnClosure hk1 hdk1 hΩ u) (Ω : Set _) :=
    (continuousOn_gradOnClosure hk1 hdk1 hΩ u).mono subset_closure
  have hae : gradient (evalOnClosure hdk hΩ u) =ᵐ[volume.restrict (Ω : Set _)]
      gradOnClosure hk1 hdk1 hΩ u := by
    have hcoord : ∀ i : Fin d, (fun y ↦ gradient (evalOnClosure hdk hΩ u) y i) =ᵐ[
        volume.restrict (Ω : Set _)] (fun y ↦ gradOnClosure hk1 hdk1 hΩ u y i) := fun i ↦ by
      have hweak_cl : HasWeakLineDerivOn volume Ω (SobolevHk.valueL u)
          (fun y ↦ gradient (evalOnClosure hdk hΩ u) y i)
          (EuclideanSpace.single i (1 : ℝ)) := by
        have hw1 : HasWeakFDerivOn volume Ω (evalOnClosure hdk hΩ u)
            (fderiv ℝ (evalOnClosure hdk hΩ u)) :=
          hasWeakFDerivOn_of_differentiableOn
            ((hC1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn
              Ω.isOpen.measurableSet)
            fun y hy ↦ (hC1.contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt one_ne_zero
        have hw2 := (hw1.hasWeakLineDerivOn (EuclideanSpace.single i (1 : ℝ))).congr_ae
          (evalOnClosure_ae hdk hΩ u)
        refine hw2.congr_ae_deriv ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y _
        have hdual : fderiv ℝ (evalOnClosure hdk hΩ u) y (EuclideanSpace.single i (1 : ℝ)) =
            ⟪EuclideanSpace.single i (1 : ℝ), gradient (evalOnClosure hdk hΩ u) y⟫_ℝ := by
          rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]
        rw [hdual, EuclideanSpace.inner_single_left]
        simp
      have hweak_jet : HasWeakLineDerivOn volume Ω (SobolevHk.valueL u)
          (fun y ↦ gradOnClosure hk1 hdk1 hΩ u y i) (EuclideanSpace.single i (1 : ℝ)) := by
        have hd := SobolevHk.hasWeakLineDerivOn_lineDerivL (EuclideanSpace.single i (1 : ℝ))
          (SobolevHk.castLEL (Nat.sub_add_cancel hk1).le u)
        rw [SobolevHk.valueL_castLEL] at hd
        refine hd.congr_ae_deriv ?_
        filter_upwards [valueL_ae_eq_valBCFCLM hdk1 hΩ
          (SobolevHk.partialDerivL i (SobolevHk.castLEL (Nat.sub_add_cancel hk1).le u))] with
            y ⟨hyΩ, hyeq⟩
        rw [gradOnClosure_eq_of_mem_closure hk1 hdk1 hΩ u (subset_closure hyΩ),
          gradBCFCLM_coord, ← hyeq, SobolevHk.partialDerivL_def]
      exact hweak_cl.ae_eq hweak_jet
    have hcoord' : ∀ᵐ y ∂volume.restrict (Ω : Set _),
        ∀ i : Fin d, gradient (evalOnClosure hdk hΩ u) y i = gradOnClosure hk1 hdk1 hΩ u y i :=
      ae_all_iff.mpr hcoord
    filter_upwards [hcoord'] with y hy
    ext i; exact hy i
  exact Measure.eqOn_open_of_ae_eq hae Ω.isOpen hcont_grad hcont_g hx

/-- **Interior Hessian-entry and Laplacian identities**: for `2 ≤ k`, `d < 2(k - 2)`, and any
`u : SobolevHk Ω k`, `g := evalOnClosure u` satisfies `g ∈ C²(Ω)`, `g = evalOnClosure u`,
`gradient g x = gradBCFCLM u ⟨x, subset_closure hx⟩`,
`iteratedFDeriv ℝ 2 g x ![eᵢ, eⱼ] = hessianEntryBCFCLM i j u ⟨x, subset_closure hx⟩`, and
`Δ g x = laplacianBCFCLM u ⟨x, subset_closure hx⟩` for every `x ∈ Ω`. -/
theorem exists_contDiffOn_two_eq_jetBCFCLM (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHk Ω k) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiffOn ℝ 2 g (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ y : closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        g y = valBCFCLM (lt_of_lt_of_le hdk2 (by omega)) hΩ u y) ∧
      (∀ x (hx : x ∈ Ω),
        gradient g x =
          gradBCFCLM (by omega : 1 ≤ k) (lt_of_lt_of_le hdk2 (by omega)) hΩ u
            ⟨x, subset_closure hx⟩) ∧
      (∀ i j : Fin d, ∀ x (hx : x ∈ Ω),
        iteratedFDeriv ℝ 2 g x
          ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] =
          hessianEntryBCFCLM hk2 hdk2 hΩ i j u ⟨x, subset_closure hx⟩) ∧
      (∀ x (hx : x ∈ Ω),
        Δ g x = laplacianBCFCLM hk2 hdk2 hΩ u ⟨x, subset_closure hx⟩) := by
  have hdk : d < 2 * k := lt_of_lt_of_le hdk2 (by omega)
  have hdk1 : d < 2 * (k - 1) := lt_of_lt_of_le hdk2 (by omega)
  have hk1 : 1 ≤ k := by omega
  let g := evalOnClosure hdk hΩ u
  have hg2 : ContDiffOn ℝ 2 g (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    contDiffOn_two_evalOnClosure hk2 hdk2 hΩ u
  have hgrad : ∀ x (hx : x ∈ Ω),
      gradient g x = gradBCFCLM hk1 hdk1 hΩ u ⟨x, subset_closure hx⟩ := fun x hx ↦ by
    simpa only [gradOnClosure_eq_of_mem_closure hk1 hdk1 hΩ u (subset_closure hx)] using
      gradient_evalOnClosure_eq_of_mem hk2 hdk2 hΩ u hx
  have hhess : ∀ i j : Fin d, ∀ x (hx : x ∈ Ω),
      iteratedFDeriv ℝ 2 g x
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] =
        hessianEntryBCFCLM hk2 hdk2 hΩ i j u ⟨x, subset_closure hx⟩ := fun i j x hx ↦ by
    let u₁ := SobolevHk.partialDerivL j (SobolevHk.castLEL (Nat.sub_add_cancel hk1).le u)
    let u₂ := SobolevHk.partialDerivL j (SobolevHk.castLEL (Nat.sub_add_cancel hk2).le u)
    have hval_u₁₂ : SobolevHk.valueL u₁ = SobolevHk.valueL u₂ := by
      have hcomm : SobolevHk.castLEL (by omega : k - 2 + 1 ≤ k - 1) u₁ = u₂ := by
        dsimp only [u₁, u₂]
        rw [SobolevHk.partialDerivL_def, SobolevHk.partialDerivL_def,
          SobolevHk.castLEL_lineDerivL]
        congr 1
        exact (ContinuousLinearMap.ext_iff.mp
          (SobolevHk.castLEL_comp (by omega : k - 2 + 1 + 1 ≤ k - 1 + 1)
            (Nat.sub_add_cancel hk1).le) u)
      rw [← hcomm, SobolevHk.valueL_castLEL]
    let g_j : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ gradOnClosure hk1 hdk1 hΩ u y j
    have hgj_pt : ∀ y ∈ (Ω : Set _),
        fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ)) = g_j y := fun y hy ↦ by
      have hgr := hgrad y hy
      have hdual : fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ)) =
          ⟪EuclideanSpace.single j (1 : ℝ), gradient g y⟫_ℝ := by
        rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]
      rw [hdual, hgr, EuclideanSpace.inner_single_left]
      simp [g_j, gradOnClosure_eq_of_mem_closure hk1 hdk1 hΩ u (subset_closure hy)]
    have hC1_df : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ g z (EuclideanSpace.single j (1 : ℝ)))
        (Ω : Set _) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp_contDiffOn
        (hg2.fderiv_of_isOpen Ω.isOpen (by norm_num))
    have hcont_hess_cl : ContinuousOn
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single j (1 : ℝ))) y
          (EuclideanSpace.single i (1 : ℝ))) (Ω : Set _) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
        (hC1_df.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
    have hcont_jet : ContinuousOn (hessianEntryOnClosure hk2 hdk2 hΩ i j u) (Ω : Set _) :=
      (continuousOn_hessianEntryOnClosure hk2 hdk2 hΩ i j u).mono subset_closure
    have hval_ae : (fun z ↦ fderiv ℝ g z (EuclideanSpace.single j (1 : ℝ))) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] (SobolevHk.valueL u₂ : _ → ℝ) := by
      rw [← hval_u₁₂]
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
        valueL_ae_eq_valBCFCLM hdk1 hΩ u₁] with y hyΩ ⟨hyΩ', hyeq⟩
      exact (hgj_pt y hyΩ).trans
        (by simp [g_j, gradOnClosure_eq_of_mem_closure hk1 hdk1 hΩ u (subset_closure hyΩ'),
          gradBCFCLM_coord, ← hyeq, u₁])
    have hweak_cl : HasWeakLineDerivOn volume Ω (SobolevHk.valueL u₂)
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single j (1 : ℝ))) y
          (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i (1 : ℝ)) := by
      have hw := (hasWeakFDerivOn_of_differentiableOn
        ((hC1_df.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn
          (μ := volume) Ω.isOpen.measurableSet)
        fun y hy ↦ (hC1_df.contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt
          one_ne_zero).hasWeakLineDerivOn (EuclideanSpace.single i (1 : ℝ))
      exact hw.congr_ae hval_ae
    have hweak_jet : HasWeakLineDerivOn volume Ω (SobolevHk.valueL u₂)
        (hessianEntryOnClosure hk2 hdk2 hΩ i j u) (EuclideanSpace.single i (1 : ℝ)) := by
      have hd := SobolevHk.hasWeakLineDerivOn_lineDerivL (EuclideanSpace.single i (1 : ℝ)) u₂
      refine hd.congr_ae_deriv ?_
      filter_upwards [valueL_ae_eq_valBCFCLM hdk2 hΩ
        (SobolevHk.partialDerivL i u₂)] with y ⟨hyΩ, hyeq⟩
      rw [hessianEntryOnClosure_eq_of_mem_closure hk2 hdk2 hΩ i j u (subset_closure hyΩ),
        hessianEntryBCFCLM_apply, ← hyeq, SobolevHk.partialDerivL_def]
    have heq_on : fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single j (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) = hessianEntryOnClosure hk2 hdk2 hΩ i j u x :=
      Measure.eqOn_open_of_ae_eq (hweak_cl.ae_eq hweak_jet) Ω.isOpen hcont_hess_cl hcont_jet hx
    have hgc : ContDiffAt ℝ (2 : ℕ∞ω) g x :=
      (hg2.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (by norm_num)
    have hdf : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hgc.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have h1 : fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single j (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) := by
      have hc := fderiv_clm_apply hdf (differentiableAt_const (EuclideanSpace.single j (1 : ℝ)))
      rw [hc, fderiv_const_apply]
      simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) = _
    rw [← h1, heq_on,
      hessianEntryOnClosure_eq_of_mem_closure hk2 hdk2 hΩ i j u (subset_closure hx)]
  have hlap : ∀ x (hx : x ∈ Ω),
      Δ g x = laplacianBCFCLM hk2 hdk2 hΩ u ⟨x, subset_closure hx⟩ := fun x hx ↦ by
    rw [laplacianBCFCLM_eq_sum_diag, FunLike.coe_sum, Finset.sum_apply,
      laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin d) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [EuclideanSpace.basisFun_apply] using hhess i i x hx
  exact ⟨g, hg2, continuousOn_evalOnClosure hdk hΩ u,
    fun y ↦ evalOnClosure_eq_of_mem_closure hdk hΩ u y.property, hgrad, hhess, hlap⟩

end InteriorAndH1

/-! ### Section 4: Weak-to-Uniform $C^2(\overline{\Omega})$ Subsequence Extraction -/

section WeakToUniform

variable {d k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma eq_of_tendsto_toWeakSpace_of_tendsto_map {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) {u : ℕ → X} {x : X} {y : Y}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hy : Tendsto (fun n ↦ T (u n)) atTop (𝓝 y)) :
    T x = y := by
  obtain ⟨g, _, hgnorm⟩ := exists_dual_vector'' ℝ (T x - y)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hgnorm
  have h1 : Tendsto (fun n ↦ g (T (u n))) atTop (𝓝 (g (T x))) := by
    have hlin : Tendsto (fun n ↦ (g.comp T) (u n)) atTop (𝓝 ((g.comp T) x)) :=
      ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ X) (g.comp T)).tendsto
        (toWeakSpace ℝ X x)).comp hweak
    simpa only [ContinuousLinearMap.comp_apply] using hlin
  have h2 : Tendsto (fun n ↦ g (T (u n))) atTop (𝓝 (g y)) :=
    (g.continuous.tendsto y).comp hy
  have heq : g (T x) = g y := tendsto_nhds_unique h1 h2
  exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hgnorm, map_sub, heq, sub_self]))

private lemma exists_subseq_compact_pi {X Y ι : Type*} [Finite ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FirstCountableTopology Y] {K : ι → X →L[ℝ] Y} (hK : ∀ i, IsCompactOperator (K i))
    {u : ℕ → X} {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ (y : ι → Y) (ψ : ℕ → ℕ), StrictMono ψ ∧
      ∀ i, Tendsto (fun n ↦ K i (u (ψ n))) atTop (𝓝 (y i)) := by
  classical
  have := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, ∃ (y : ι → Y) (ψ : ℕ → ℕ), StrictMono ψ ∧
      ∀ i ∈ s, Tendsto (fun n ↦ K i (u (ψ n))) atTop (𝓝 (y i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨fun _ ↦ 0, id, strictMono_id, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | insert a s ha ih =>
        obtain ⟨y₀, ψ₀, hψ₀, hy₀⟩ := ih
        obtain ⟨ya, ψ₁, hψ₁, hya⟩ :=
          (hK a).exists_subseq_tendsto (u := fun n ↦ u (ψ₀ n)) fun n ↦ hu (ψ₀ n)
        refine ⟨Function.update y₀ a ya, ψ₀ ∘ ψ₁, hψ₀.comp hψ₁, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · rw [Function.update_self]; exact hya
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          rw [Function.update_of_ne hne]
          exact (hy₀ i his).comp hψ₁.tendsto_atTop
  simpa using hfin Finset.univ

/-- **Weak-to-uniform $C^2(\overline{\Omega})$ subsequence extraction on closed balls**:
when `2 ≤ k` and `d < 2(k - 2)`, every sequence `(u n)` in `closedBall 0 M ⊆ SobolevHk Ω k` admits
`u_* ∈ closedBall 0 M` and a subsequence `u ∘ φ` (`StrictMono φ`) converging weakly in
`SobolevHk Ω k` (with `‖u_*‖ ≤ liminf ‖u (φ n)‖`) and uniformly on `closure Ω` in value, gradient,
all Hessian entries, and Laplacian. -/
theorem exists_subseq_weak_and_c2_jet_tendsto_on_closedBall
    (hk2 : 2 ≤ k) (hdk2 : d < 2 * (k - 2))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {M : ℝ} {u : ℕ → SobolevHk Ω k}
    (hu : ∀ n, u n ∈ closedBall (0 : SobolevHk Ω k) M) :
    ∃ u_star ∈ closedBall (0 : SobolevHk Ω k) M, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (SobolevHk Ω k) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (SobolevHk Ω k) u_star)) ∧
      ‖u_star‖ ≤ Filter.liminf (fun n ↦ ‖u (φ n)‖) atTop ∧
      Tendsto (fun n ↦
          valBCFCLM (lt_of_lt_of_le hdk2 (by omega)) hΩ (u (φ n)))
        atTop (𝓝 (valBCFCLM (lt_of_lt_of_le hdk2 (by omega)) hΩ u_star)) ∧
      Tendsto (fun n ↦
          gradBCFCLM (by omega : 1 ≤ k) (lt_of_lt_of_le hdk2 (by omega)) hΩ (u (φ n)))
        atTop (𝓝 (gradBCFCLM (by omega : 1 ≤ k) (lt_of_lt_of_le hdk2 (by omega)) hΩ u_star)) ∧
      (∀ i j : Fin d,
        Tendsto (fun n ↦ hessianEntryBCFCLM hk2 hdk2 hΩ i j (u (φ n)))
          atTop (𝓝 (hessianEntryBCFCLM hk2 hdk2 hΩ i j u_star))) ∧
      Tendsto (fun n ↦ laplacianBCFCLM hk2 hdk2 hΩ (u (φ n)))
        atTop (𝓝 (laplacianBCFCLM hk2 hdk2 hΩ u_star)) := by
  have hdk : d < 2 * k := lt_of_lt_of_le hdk2 (by omega)
  have hdk1 : d < 2 * (k - 1) := lt_of_lt_of_le hdk2 (by omega)
  have hk1 : 1 ≤ k := by omega
  have hu_norm : ∀ n, ‖u n‖ ≤ M := fun n ↦ mem_closedBall_zero_iff.mp (hu n)
  obtain ⟨u_star, -, φ₁, hφ₁, hweak₁, -, -⟩ :=
    SobolevHk.exists_subseq_tendsto_toWeakSpace hu
  obtain ⟨f_val, φ₂, hφ₂, hval⟩ :=
    (isCompactOperator_valBCFCLM hdk hΩ).exists_subseq_tendsto
      (u := fun n ↦ u (φ₁ n)) fun n ↦ hu_norm (φ₁ n)
  obtain ⟨f_grad, φ₃, hφ₃, hgrad⟩ :=
    (isCompactOperator_gradBCFCLM hk1 hdk1 hΩ).exists_subseq_tendsto
      (u := fun n ↦ u (φ₁ (φ₂ n))) fun n ↦ hu_norm (φ₁ (φ₂ n))
  obtain ⟨f_hess, φ₄, hφ₄, hhess⟩ :=
    exists_subseq_compact_pi
      (K := fun p : Fin d × Fin d ↦ hessianEntryBCFCLM hk2 hdk2 hΩ p.1 p.2)
      (fun p ↦ isCompactOperator_hessianEntryBCFCLM hk2 hdk2 hΩ p.1 p.2)
      (u := fun n ↦ u (φ₁ (φ₂ (φ₃ n)))) fun n ↦ hu_norm (φ₁ (φ₂ (φ₃ n)))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃ ∘ φ₄
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄))
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ (SobolevHk Ω k) (u (φ n)))
      atTop (𝓝 (toWeakSpace ℝ (SobolevHk Ω k) u_star)) :=
    hweak₁.comp (hφ₂.comp (hφ₃.comp hφ₄)).tendsto_atTop
  have hval' : Tendsto (fun n ↦ valBCFCLM hdk hΩ (u (φ n))) atTop (𝓝 f_val) :=
    hval.comp (hφ₃.comp hφ₄).tendsto_atTop
  have hgrad' : Tendsto (fun n ↦ gradBCFCLM hk1 hdk1 hΩ (u (φ n))) atTop (𝓝 f_grad) :=
    hgrad.comp hφ₄.tendsto_atTop
  have hval_eq : valBCFCLM hdk hΩ u_star = f_val :=
    eq_of_tendsto_toWeakSpace_of_tendsto_map (valBCFCLM hdk hΩ) hweak hval'
  have hgrad_eq : gradBCFCLM hk1 hdk1 hΩ u_star = f_grad :=
    eq_of_tendsto_toWeakSpace_of_tendsto_map (gradBCFCLM hk1 hdk1 hΩ) hweak hgrad'
  have hhess' : ∀ i j : Fin d,
      Tendsto (fun n ↦ hessianEntryBCFCLM hk2 hdk2 hΩ i j (u (φ n)))
        atTop (𝓝 (hessianEntryBCFCLM hk2 hdk2 hΩ i j u_star)) := fun i j ↦ by
    have hij := hhess (i, j)
    have heq : hessianEntryBCFCLM hk2 hdk2 hΩ i j u_star = f_hess (i, j) :=
      eq_of_tendsto_toWeakSpace_of_tendsto_map (hessianEntryBCFCLM hk2 hdk2 hΩ i j) hweak hij
    exact heq ▸ hij
  have hlap' : Tendsto (fun n ↦ laplacianBCFCLM hk2 hdk2 hΩ (u (φ n)))
      atTop (𝓝 (laplacianBCFCLM hk2 hdk2 hΩ u_star)) := by
    simp_rw [laplacianBCFCLM_eq_sum_diag]
    exact tendsto_finsetSum Finset.univ fun i _ ↦ hhess' i i
  have hliminf : ‖u_star‖ ≤ Filter.liminf (fun n ↦ ‖u (φ n)‖) atTop :=
    SobolevHk.norm_le_liminf_of_tendsto_toWeakSpace (fun n ↦ hu_norm (φ n)) hweak
  have hcobdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u (φ n)‖) :=
    Filter.isBoundedUnder_of ⟨(0 : ℝ), fun n ↦ norm_nonneg (u (φ n))⟩
  have hliminf_le : Filter.liminf (fun n ↦ ‖u (φ n)‖) atTop ≤ M :=
    liminf_le_of_frequently_le (Frequently.of_forall fun n ↦ hu_norm (φ n)) hcobdd
  exact ⟨u_star, by rw [mem_closedBall_zero_iff]; exact hliminf.trans hliminf_le, φ, hφ, hweak,
    hliminf, hval_eq ▸ hval', hgrad_eq ▸ hgrad', hhess', hlap'⟩

end WeakToUniform

/-! ### Section 5: Positive and Threshold-Sharpness Witnesses -/

section Witnesses

/-- **Positive supercritical witness (`d = 1, k = 3` on `ball 0 1`)**: the quadratic potential
`x ↦ ‖x‖²` gives a nonzero element `u ∈ SobolevHk (ball 0 1) 3` with `valBCFCLM u 0 = 0`,
`valBCFCLM u (e₀) = 1` on the boundary, and `laplacianBCFCLM u y = 2` everywhere on `closure Ω`.
-/
theorem supercritical_unitIntervalBall_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    ∃ hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 1))),
      ∃ u : SobolevHk Ω 3,
        u ≠ 0 ∧
        valBCFCLM (by omega : 1 < 2 * 3) hΩ u ⟨0, subset_closure (by simp [Ω])⟩ = 0 ∧
        valBCFCLM (by omega : 1 < 2 * 3) hΩ u
          ⟨e₀, by simp [Ω, closure_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero, e₀]⟩ = 1 ∧
        ∀ y : closure (Ω : Set (EuclideanSpace ℝ (Fin 1))),
          laplacianBCFCLM (le_of_lt (by decide : 2 < 3)) (by omega : 1 < 2 * (3 - 2)) hΩ u y =
            2 := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    MeasureTheory.isBoundedLipschitzDomain_ball (by decide) 0 one_pos
  have hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hf : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) f Set.univ :=
    (contDiff_norm_sq ℝ (n := ((3 : ℕ) : ℕ∞ω))).contDiffOn
  let u : SobolevHk Ω 3 := SobolevHk.ofContDiffOn isOpen_univ hK (subset_univ _) hf
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    subset_closure (by simp [Ω])
  have he₀_mem : e₀ ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by
    simp [Ω, closure_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero, e₀]
  have hval0 : valBCFCLM (by omega : 1 < 2 * 3) hΩ u ⟨0, h0_mem⟩ = 0 := by
    rw [valBCFCLM_ofContDiffOn]; simp [f]
  have hval1 : valBCFCLM (by omega : 1 < 2 * 3) hΩ u ⟨e₀, he₀_mem⟩ = 1 := by
    rw [valBCFCLM_ofContDiffOn]; simp [f, e₀]
  have hlap : ∀ y : closure (Ω : Set (EuclideanSpace ℝ (Fin 1))),
      laplacianBCFCLM (le_of_lt (by decide : 2 < 3)) (by omega : 1 < 2 * (3 - 2)) hΩ u y = 2 := by
    intro y
    rw [laplacianBCFCLM_ofContDiffOn]
    simp [f]
  have hne : u ≠ 0 := by
    intro hu0
    have hz : valBCFCLM (by omega : 1 < 2 * 3) hΩ u ⟨e₀, he₀_mem⟩ = 0 := by simp [hu0]
    linarith
  exact ⟨hΩ, u, hne, hval0, hval1, hlap⟩

/-- **Threshold sharpness (`d = 2, k = 3`)**: `d = 2, k = 4` satisfies `⌈2 / 2⌉ + 2 < 4` and
`2 < 2 * (4 - 2)`, whereas `d = 2, k = 3` satisfies neither `⌈2 / 2⌉ + 2 < 3` nor
`2 < 2 * (3 - 2)`. -/
theorem not_supercritical_dim_two_order_three :
    (Nat.ceil ((2 : ℝ) / 2) + 2 < 4 ∧ 2 < 2 * (4 - 2)) ∧
      ¬ (Nat.ceil ((2 : ℝ) / 2) + 2 < 3) ∧ ¬ (2 < 2 * (3 - 2)) := by
  have hceil : Nat.ceil ((2 : ℝ) / 2) = 1 := by norm_num
  omega

/-- **Strict separation `‖u.toWkp‖ < ‖u‖` at order `2` in dimension `2`**: on
`Ω = ball 0 1 ⊂ ℝ²`, the quadratic potential `q(x) = (1/2) ‖x‖²` gives `u ∈ SobolevHk Ω 2`
with `‖u.toWkp‖ < ‖u‖`, showing that the low-order isometry of `k = 0, 1` is sharp. -/
theorem strict_lt_norm_toWkp_two_dim_two :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ u : SobolevHk Ω 2, ‖u.toWkp‖ < ‖u‖ := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    simpa [Ω] using (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset
      isClosed_closure (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2 : ℝ)⁻¹ * ‖x‖ ^ 2
  have hq : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) q Set.univ :=
    (contDiff_const.mul (contDiff_norm_sq ℝ (n := ((2 : ℕ) : ℕ∞ω)))).contDiffOn
  let u : SobolevHk Ω 2 := SobolevHk.ofContDiffOn isOpen_univ hK (subset_univ _) hq
  have hq_val : ∀ x, fderiv ℝ q x = innerSL ℝ x := fun x ↦ by
    have hd : HasFDerivAt q ((2 : ℝ)⁻¹ • ((2 : ℕ) • innerSL ℝ x)) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (2 : ℝ)⁻¹
    rw [hd.fderiv, ← Nat.cast_smul_eq_nsmul ℝ 2 (innerSL ℝ x), Nat.cast_ofNat, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have hweak₁ : HasWeakFDerivOn volume Ω (Wkp.value 2 u.toWkp)
      (fun x ↦ innerSL ℝ (x : EuclideanSpace ℝ (Fin 2))) := by
    have hu_ae := SobolevHk.valueL_ofContDiffOn_ae (Ω := Ω) isOpen_univ hK (subset_univ _) hq
    have hcl : HasWeakFDerivOn volume Ω q (fun x ↦ fderiv ℝ q x) :=
      hasWeakFDerivOn_of_differentiableOn
        (((hq.continuousOn_fderiv_of_isOpen isOpen_univ (by norm_num)).mono
          (subset_univ _)).locallyIntegrableOn Ω.isOpen.measurableSet)
        fun x _ ↦ (hq.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ x))).differentiableAt
          (by norm_num)
    refine (hcl.congr_ae ?_).congr_ae_deriv (ae_of_all _ fun x ↦ hq_val x)
    simpa only [SobolevHk.valueL_apply] using hu_ae.symm
  have hgrad0_ae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.toWkp) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] id := by
    have h1 : HasWeakFDerivOn volume Ω (Wkp.value 2 u.toWkp)
        (fun x ↦ innerSL ℝ (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.toWkp) x)) := by
      simpa only [Wkp.value_succ] using Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 u.toWkp)
    have h2 : (fun x ↦ innerSL ℝ (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.toWkp) x)) =ᵐ[
        volume.restrict (Ω : Set _)] fun x ↦ innerSL ℝ (x : EuclideanSpace ℝ (Fin 2)) :=
      h1.ae_eq hweak₁
    filter_upwards [h2] with x hx
    exact (innerSL_inj (𝕜 := ℝ)).mp hx
  have hweak₂ : HasWeakFDerivOn volume Ω
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.toWkp))
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    have hid_loc : LocallyIntegrableOn
        (fderiv ℝ (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume := by
      rw [show fderiv ℝ (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
          fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) from funext fun _ ↦ fderiv_id]
      exact continuousOn_const.locallyIntegrableOn Ω.isOpen.measurableSet
    have hcl : HasWeakFDerivOn volume Ω (id : EuclideanSpace ℝ (Fin 2) → _)
        (fderiv ℝ (id : EuclideanSpace ℝ (Fin 2) → _)) :=
      hasWeakFDerivOn_of_differentiableOn hid_loc fun _ _ ↦ differentiableAt_id
    exact (hcl.congr_ae hgrad0_ae.symm).congr_ae_deriv (ae_of_all _ fun _ ↦ fderiv_id)
  have hgrad1_ae : (Wkp.iteratedGradient 1 u.toWkp :
      EuclideanSpace ℝ (Fin 2) → IteratedGradient (EuclideanSpace ℝ (Fin 2)) 1) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (Wkp.hasWeakFDerivOn_iteratedGradient 0 u.toWkp).ae_eq hweak₂
  have hid_op : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    ContinuousLinearMap.norm_id
  have hid_hs : ‖IteratedGradientHS.toHS
      (E := EuclideanSpace ℝ (Fin 2)) (j := 1)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))‖ ^ 2 = 2 := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [IteratedGradientHS.norm_toHS_succ_sq_orthonormalBasis b 0
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))]
    have hterm : ∀ i : Fin 2, ‖IteratedGradientHS.toHS (E := EuclideanSpace ℝ (Fin 2)) (j := 0)
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (b i))‖ ^ 2 = 1 := fun i ↦ by
      rw [IteratedGradientHS.norm_toHS_zero, ContinuousLinearMap.id_apply, b.orthonormal.1 i,
        one_pow]
    simp_rw [hterm]
    norm_num
  have hnorm_op_sq : ‖Wkp.iteratedGradient 1 u.toWkp‖ ^ 2 =
      ∫ _x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (1 : ℝ) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.iteratedGradient 1 u.toWkp)]
    refine integral_congr_ae (hgrad1_ae.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, hid_op, one_pow]
  have hnorm_hs_sq : ‖Wkp.iteratedGradientHSL (le_refl 2) u.toWkp‖ ^ 2 =
      ∫ _x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (2 : ℝ) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.iteratedGradientHSL (le_refl 2) u.toWkp)]
    have hae :=
      ((IteratedGradientHS.toHSCLE (EuclideanSpace ℝ (Fin 2)) 1).toContinuousLinearMap
        ).coeFn_compLpL (p := 2) (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (Wkp.iteratedGradient 1 u.toWkp)
    refine integral_congr_ae ?_
    filter_upwards [hae, hgrad1_ae] with x hx1 hx2
    rw [Wkp.iteratedGradientHSL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Wkp.toOrderL_self, ContinuousLinearMap.id_apply, Wkp.iteratedGradientL_apply, hx1, hx2,
      ContinuousLinearEquiv.coe_coe, IteratedGradientHS.toHSCLE_apply, hid_hs]
  have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    Metric.measureReal_ball_pos volume 0 one_pos
  have hlow_eq : ‖SobolevHk.ofWkp (Wkp.lowerOrder 1 u.toWkp)‖ = ‖Wkp.lowerOrder 1 u.toWkp‖ :=
    (SobolevHk.norm_toWkp_one (SobolevHk.ofWkp (Wkp.lowerOrder 1 u.toWkp))).symm
  have hsq_lt : ‖u.toWkp‖ ^ 2 < ‖u‖ ^ 2 := by
    rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u.toWkp,
      SobolevHk.norm_sq_succ, hlow_eq, hnorm_op_sq, hnorm_hs_sq]
    simp only [setIntegral_const, smul_eq_mul, mul_one]
    linarith
  exact ⟨u, lt_of_pow_lt_pow_left₀ 2 (norm_nonneg u) hsq_lt⟩

end Witnesses

end SobolevHk

end Sobolev
