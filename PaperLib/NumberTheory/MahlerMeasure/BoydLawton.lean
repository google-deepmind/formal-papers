module

public import PaperLib.Analysis.MvPolynomial.TorusGelfond.MahlerMeasure
public import PaperLib.NumberTheory.MahlerMeasure.Equidist
public import PaperLib.NumberTheory.MahlerMeasure.Sublevel
public import Mathlib.Topology.Instances.ENat

import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Boyd–Lawton Limits and Generalized Multivariate Mahler Measures

Cleared univariate Kronecker specializations $\widetilde{P}^{(r)}(X) \in \mathbb{C}[X]$ for signed
exponent vectors $r \in \mathbb{Z}^\sigma$, multivariate transfer of Lawton's sparse sublevel
measure bound and logarithmic $L^p$-integrability on `UnitAddTorus σ`, the classical Boyd–Lawton
theorem, the Gon–Oyanagi generalized and Kurokawa–Lalín–Ochiai multiple higher Mahler measures with
the Issa–Lalín integrability and Boyd–Lawton theorems, and sharpness counterexamples along $(k, k)$.

## Main declarations

* `Polynomial.logMahlerMeasure_eq_integral_fourier`, `MvPolynomial.clearedKroneckerShift`,
  `MvPolynomial.clearedKroneckerSubst`, `MvPolynomial.norm_eval_fourier_clearedKroneckerSubst`,
  `MvPolynomial.card_support_clearedKroneckerSubst`, `MvPolynomial.supNorm_clearedKroneckerSubst`,
  `MvPolynomial.clearedKroneckerSubst_ne_zero`: circle-integral formula and cleared Kronecker
  specializations preserving circle norms, sparsity, and coefficient supremum norms.
* `MvPolynomial.volume_real_toUnitAddTorus_le`,
  `MvPolynomial.integrable_abs_log_norm_toUnitAddTorus_pow`,
  `MvPolynomial.integral_abs_log_norm_toUnitAddTorus_pow_le`: multivariate sparse sublevel transfer
  and uniform logarithmic $L^p$-moment bounds on `UnitAddTorus σ`.
* `MvPolynomial.tendsto_boydHeight_top_iff`,
  `MvPolynomial.tendsto_logMahlerMeasure_clearedKroneckerSubst`,
  `MvPolynomial.tendsto_mahlerMeasure_clearedKroneckerSubst`,
  `MvPolynomial.tendsto_logMahlerMeasure_kroneckerSubst`,
  `MvPolynomial.tendsto_mahlerMeasure_kroneckerSubst`: filter bridge and **Boyd–Lawton theorem**.
* `MvPolynomial.genLogMahlerMeasure`, `MvPolynomial.prodLogMahlerMeasure`,
  `Polynomial.genLogMahlerMeasure`, `Polynomial.prodLogMahlerMeasure`,
  `MvPolynomial.genLogMahlerMeasure_eq_integral_sup'_log`,
  `Polynomial.genLogMahlerMeasure_eq_integral_sup'_log`,
  `MvPolynomial.integrable_abs_log_sup_norm_toUnitAddTorus_pow`,
  `MvPolynomial.integrable_abs_prod_log_norm_toUnitAddTorus_pow`,
  `MvPolynomial.tendsto_genLogMahlerMeasure_clearedKroneckerSubst`,
  `MvPolynomial.tendsto_prodLogMahlerMeasure_clearedKroneckerSubst`: **Issa–Lalín theorems**.
* `MvPolynomial.boydHeight_pair_self`, `MvPolynomial.logMahlerMeasure_X_zero_sub_X_one`,
  `MvPolynomial.logMahlerMeasure_two_mul_X_zero_sub_X_one`: sharpness along $r_k = (k, k)$.

## References

* Wayne Aitken, Kimberly Ayers, Hanson Smith, *General Boyd-Lawton Theorems with Multivariable
  Limits*, arXiv:2508.05910 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory AddCircle Real UnitAddTorus
open scoped ENNReal NNReal Topology

namespace Polynomial
/-! ### Univariate Mahler measure on `UnitAddCircle` and generalized univariate Mahler measures -/

/-- Circle-integral representation of `Polynomial.logMahlerMeasure` on `UnitAddCircle`. -/
theorem logMahlerMeasure_eq_integral_fourier (Q : Polynomial ℂ) :
    Q.logMahlerMeasure = ∫ θ : UnitAddCircle, Real.log ‖Q.eval (AddCircle.fourier 1 θ)‖ := by
  rw [← MvPolynomial.logMahlerMeasure_aeval_X () Q, MvPolynomial.logMahlerMeasure_def]
  let eu := (MeasurableEquiv.piUnique (fun _ : Unit ↦ UnitAddCircle)).symm
  have hmp : MeasurePreserving eu (volume : Measure UnitAddCircle)
      (volume : Measure (UnitAddTorus Unit)) :=
    (measurePreserving_piUnique (fun _ : Unit ↦ (volume : Measure UnitAddCircle))).symm
  rw [← hmp.integral_comp']; refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [MvPolynomial.toUnitAddTorus_apply]
  change Real.log ‖MvPolynomial.eval _ (Q.toMvPolynomial ())‖ = _
  rw [MvPolynomial.eval_toMvPolynomial]; rfl

/-- The zero locus on `UnitAddCircle` of a nonzero complex polynomial has Haar `volume` zero. -/
theorem volume_setOfPred_eval_fourier_eq_zero {Q : Polynomial ℂ} (hQ : Q ≠ 0) :
    volume {θ : UnitAddCircle | Q.eval (AddCircle.fourier 1 θ) = 0} = 0 := by
  have hK : 1 ≤ Q.support.card :=
    Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (support_nonempty.mpr hQ))
  have hsup : 0 < Q.supNorm := supNorm_pos_iff.mpr hQ
  simpa only [norm_eq_zero] using MeasureTheory.measure_eq_zero_of_sublevel volume
    (C := lawtonConst Q.support.card / Q.supNorm ^ lawtonExp Q.support.card) (lawtonExp_pos hK)
    fun y hy ↦ (volume_real_eval_fourier_le hK le_rfl hsup hy).trans_eq <| by
      rw [Real.div_rpow hy.le hsup.le]; ring

/-- Univariate Gon–Oyanagi generalized logarithmic Mahler measure on `UnitAddCircle`. -/
def genLogMahlerMeasure {ι : Type*} [Fintype ι] (Q : ι → Polynomial ℂ) : ℝ :=
  ∫ θ : UnitAddCircle,
    Real.log ((Finset.univ.sup fun j ↦ ‖(Q j).eval (AddCircle.fourier 1 θ)‖₊ : ℝ≥0) : ℝ)

theorem genLogMahlerMeasure_def {ι : Type*} [Fintype ι] (Q : ι → Polynomial ℂ) :
    genLogMahlerMeasure Q = ∫ θ : UnitAddCircle,
      Real.log ((Finset.univ.sup fun j ↦ ‖(Q j).eval (AddCircle.fourier 1 θ)‖₊ : ℝ≥0) : ℝ) := rfl

@[simp, grind =] theorem genLogMahlerMeasure_unique {ι : Type*} [Fintype ι] [Unique ι]
    (Q : ι → Polynomial ℂ) : genLogMahlerMeasure Q = (Q default).logMahlerMeasure := by
  rw [genLogMahlerMeasure, logMahlerMeasure_eq_integral_fourier, Finset.univ_unique]; simp

/-- Univariate Kurokawa–Lalín–Ochiai multiple higher Mahler measure on `UnitAddCircle`. -/
def prodLogMahlerMeasure {ι : Type*} [Fintype ι] (Q : ι → Polynomial ℂ) : ℝ :=
  ∫ θ : UnitAddCircle, ∏ j : ι, Real.log ‖(Q j).eval (AddCircle.fourier 1 θ)‖

theorem prodLogMahlerMeasure_def {ι : Type*} [Fintype ι] (Q : ι → Polynomial ℂ) :
    prodLogMahlerMeasure Q =
      ∫ θ : UnitAddCircle, ∏ j : ι, Real.log ‖(Q j).eval (AddCircle.fourier 1 θ)‖ := rfl

@[simp, grind =] theorem prodLogMahlerMeasure_unique {ι : Type*} [Fintype ι] [Unique ι]
    (Q : ι → Polynomial ℂ) : prodLogMahlerMeasure Q = (Q default).logMahlerMeasure := by
  rw [prodLogMahlerMeasure, logMahlerMeasure_eq_integral_fourier]; simp_rw [Fintype.prod_unique]

private lemma log_coe_sup_eq_sup'_log {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ≥0}
    (ha : ∀ j, 0 < (a j : ℝ)) : Real.log ((Finset.univ.sup a : ℝ≥0) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Real.log (a j : ℝ)) := by
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦
    Real.log_le_log (ha j) (NNReal.coe_le_coe.mpr (Finset.le_sup hj)))
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty a
  exact hmax ▸ Finset.le_sup' (fun j ↦ Real.log (a j : ℝ)) hj₀

/-- Almost-everywhere commutation of `Real.log` with `Finset.sup` on `UnitAddCircle` for nonzero
polynomials, bridging `Real.log 0 = 0`. -/
theorem ae_eq_sup'_log_norm_eval_fourier {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : ι → Polynomial ℂ} (hQ : ∀ j, Q j ≠ 0) : ∀ᵐ θ : UnitAddCircle ∂volume,
      Real.log ((Finset.univ.sup fun j ↦ ‖(Q j).eval (AddCircle.fourier 1 θ)‖₊ : ℝ≥0) : ℝ) =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ Real.log ‖(Q j).eval (AddCircle.fourier 1 θ)‖) := by
  have hnull :
      volume (⋃ j : ι, {θ : UnitAddCircle | (Q j).eval (AddCircle.fourier 1 θ) = 0}) = 0 :=
    measure_iUnion_null fun j ↦ volume_setOfPred_eval_fourier_eq_zero (hQ j)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hθ
  exact log_coe_sup_eq_sup'_log fun j ↦ norm_pos_iff.mpr (hθ j)

/-- `Finset.sup'` integral formula for `Polynomial.genLogMahlerMeasure` when `∀ j, Q j ≠ 0`. -/
theorem genLogMahlerMeasure_eq_integral_sup'_log {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : ι → Polynomial ℂ} (hQ : ∀ j, Q j ≠ 0) : genLogMahlerMeasure Q = ∫ θ : UnitAddCircle,
      Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ Real.log ‖(Q j).eval (AddCircle.fourier 1 θ)‖) :=
  integral_congr_ae (ae_eq_sup'_log_norm_eval_fourier hQ)
end Polynomial

namespace MvPolynomial
/-! ### Boyd-height complements and filter bridge -/

/-- Over a 1-element index type `σ`, any vector `r` with `r default ≠ 0` has Boyd height `⊤`. -/
theorem boydHeight_eq_top_of_unique {σ : Type*} [Fintype σ] [Unique σ] {r : σ → ℤ}
    (hr : r default ≠ 0) : boydHeight r = ⊤ := by
  rw [eq_top_iff, le_boydHeight_iff_forall]; intro v hv hdot; rw [Fintype.sum_unique] at hdot
  exact absurd (funext fun i ↦ Unique.eq_default i ▸ (mul_eq_zero.mp hdot).resolve_right hr) hv

/-- The 1-dimensional geometric vector `geomIntVec 1 b` has Boyd height `⊤` for every `b : ℕ`. -/
@[simp, grind =] theorem boydHeight_geomIntVec_one (b : ℕ) : boydHeight (geomIntVec 1 b) = ⊤ :=
  boydHeight_eq_top_of_unique (by simp [geomIntVec_apply])

/-- Equivalence between `boydHeight (r k) → ⊤` in `ℕ∞` and limits along `boydHeightFilter σ`. -/
theorem tendsto_boydHeight_top_iff {α σ : Type*} [Fintype σ] {l : Filter α} {r : α → σ → ℤ} :
    Filter.Tendsto (fun k ↦ boydHeight (r k)) l (𝓝 ⊤) ↔
      Filter.Tendsto r l (boydHeightFilter σ) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt, boydHeightFilter_def, Filter.tendsto_iInf]
  simp only [Filter.tendsto_principal, Set.mem_ofPred_eq]
  refine ⟨fun h N ↦ ?_, fun h N ↦ ?_⟩
  · cases N with
    | zero => simp
    | succ n =>
      filter_upwards [h n] with k hk; cases hbh : boydHeight (r k) with
      | top => exact le_top
      | coe m => rw [hbh] at hk; exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hk))
  · filter_upwards [h (N + 1)] with k hk; exact (Nat.cast_lt.mpr (Nat.lt_succ_self N)).trans_le hk

/-! ### Cleared Kronecker specialization -/

section ClearedKronecker
section CommSemiring
variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- Nonnegative shift $M_P(r) = \sum_{i \in \sigma} \max(0, -r_i) \deg_{X_i}(P)$ clearing negative
powers in the Kronecker specialization of `P` along `r : σ → ℤ`. -/
def clearedKroneckerShift (P : MvPolynomial σ R) (r : σ → ℤ) : ℕ :=
  ∑ i : σ, (-r i).toNat * P.degreeOf i

theorem clearedKroneckerShift_def (P : MvPolynomial σ R) (r : σ → ℤ) :
    clearedKroneckerShift P r = ∑ i : σ, (-r i).toNat * P.degreeOf i := rfl

@[simp, grind =] theorem clearedKroneckerShift_zero (r : σ → ℤ) :
    clearedKroneckerShift (0 : MvPolynomial σ R) r = 0 := by simp [clearedKroneckerShift]

@[simp] theorem clearedKroneckerShift_natCast (P : MvPolynomial σ R) (r : σ → ℕ) :
    clearedKroneckerShift P (fun i ↦ (r i : ℤ)) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    rw [Int.toNat_of_nonpos (neg_nonpos.mpr (Int.natCast_nonneg (r i))), zero_mul]

/-- Cleared univariate Kronecker specialization $\widetilde{P}^{(r)}(X) \in R[X]$. -/
def clearedKroneckerSubst (P : MvPolynomial σ R) (r : σ → ℤ) : Polynomial R :=
  ∑ α ∈ P.support,
    Polynomial.monomial ((∑ i : σ, (α i : ℤ) * r i + (clearedKroneckerShift P r : ℤ)).toNat)
      (P.coeff α)

theorem clearedKroneckerSubst_def (P : MvPolynomial σ R) (r : σ → ℤ) :
    clearedKroneckerSubst P r = ∑ α ∈ P.support,
      Polynomial.monomial ((∑ i : σ, (α i : ℤ) * r i + (clearedKroneckerShift P r : ℤ)).toNat)
        (P.coeff α) := rfl

@[simp, grind =] theorem clearedKroneckerSubst_zero (r : σ → ℤ) :
    clearedKroneckerSubst (0 : MvPolynomial σ R) r = 0 := by simp [clearedKroneckerSubst]

/-- Every `α ∈ P.support` has nonnegative shifted exponent `∑ i, α_i r_i + M_P(r)`. -/
theorem sum_mul_add_clearedKroneckerShift_nonneg {P : MvPolynomial σ R} (r : σ → ℤ)
    {α : σ →₀ ℕ} (hα : α ∈ P.support) :
    0 ≤ ∑ i : σ, (α i : ℤ) * r i + (clearedKroneckerShift P r : ℤ) := by
  rw [clearedKroneckerShift, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hdeg : (α i : ℤ) ≤ (P.degreeOf i : ℤ) := Nat.cast_le.mpr (le_degreeOf_of_mem_support i hα)
  rw [Nat.cast_mul]; rcases le_or_gt 0 (r i) with _ | _
  · positivity
  · rw [Int.toNat_of_nonneg (by omega : 0 ≤ -r i)]; nlinarith

@[simp] theorem clearedKroneckerSubst_natCast (P : MvPolynomial σ R) (r : σ → ℕ) :
    clearedKroneckerSubst P (fun i ↦ (r i : ℤ)) = kroneckerSubst r P := by
  conv_rhs => rw [P.as_sum, map_sum]
  rw [clearedKroneckerSubst]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [clearedKroneckerShift_natCast, Nat.cast_zero, add_zero, kroneckerSubst_monomial_eq_sum]
  congr 1; simp_rw [← Nat.cast_mul, ← Nat.cast_sum, Int.toNat_natCast]

/-- When `∀ i, (P.degreeOf i : ℕ∞) < boydHeight r`, the shifted exponent map is injective on
`P.support`. -/
theorem injOn_support_clearedKroneckerExp {P : MvPolynomial σ R} {r : σ → ℤ}
    (hr : ∀ i, (P.degreeOf i : ℕ∞) < boydHeight r) : Set.InjOn
      (fun α : σ →₀ ℕ ↦ (∑ i : σ, (α i : ℤ) * r i + (clearedKroneckerShift P r : ℤ)).toNat)
      P.support := by
  intro α hα β hβ heq; by_contra hne
  obtain ⟨i₀, hi₀⟩ := DFunLike.ne_iff.mp hne; have _ : Nonempty σ := ⟨i₀⟩
  have heq_int : ∑ i : σ, (α i : ℤ) * r i + (clearedKroneckerShift P r : ℤ) =
      ∑ i : σ, (β i : ℤ) * r i + (clearedKroneckerShift P r : ℤ) := by
    have h := congr_arg (Nat.cast (R := ℤ)) heq; dsimp only at h
    rwa [Int.toNat_of_nonneg (sum_mul_add_clearedKroneckerShift_nonneg r hα),
      Int.toNat_of_nonneg (sum_mul_add_clearedKroneckerShift_nonneg r hβ)] at h
  let v : σ → ℤ := fun i ↦ (α i : ℤ) - (β i : ℤ)
  have hv : v ≠ 0 := fun hv0 ↦ hi₀ (by have := congr_fun hv0 i₀; dsimp [v] at this; omega)
  have hdot : ∑ i : σ, v i * r i = 0 := by simp only [v, sub_mul, Finset.sum_sub_distrib]; linarith
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty fun i : σ ↦ P.degreeOf i
  have hnorm_le : intVecSupNorm v ≤ P.degreeOf j := by
    rw [← hj]; refine intVecSupNorm_le_iff.mpr fun i ↦ ?_
    have hαi := le_degreeOf_of_mem_support i hα; have hβi := le_degreeOf_of_mem_support i hβ
    exact (by dsimp [v]; omega : (v i).natAbs ≤ P.degreeOf i).trans
      (Finset.le_sup (f := fun k : σ ↦ P.degreeOf k) (Finset.mem_univ i))
  exact dot_ne_zero_of_lt_boydHeight hv ((Nat.cast_le.mpr hnorm_le).trans_lt (hr j)) hdot

private lemma coeff_clearedKroneckerSubst_eq_sum (P : MvPolynomial σ R) (r : σ → ℤ) (n : ℕ) :
    (clearedKroneckerSubst P r).coeff n = ∑ α ∈ P.support,
      if (∑ i : σ, (α i : ℤ) * r i + (clearedKroneckerShift P r : ℤ)).toNat = n
      then P.coeff α else 0 := by
  rw [clearedKroneckerSubst, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [Polynomial.coeff_monomial_apply]; exact if_congr eq_comm rfl rfl

/-- Coefficient extraction for `clearedKroneckerSubst` when `∀ i, deg_{X_i}(P) < boydHeight r`. -/
theorem coeff_clearedKroneckerSubst_of_mem_support {P : MvPolynomial σ R} {r : σ → ℤ}
    (hr : ∀ i, (P.degreeOf i : ℕ∞) < boydHeight r) {α : σ →₀ ℕ} (hα : α ∈ P.support) :
    (clearedKroneckerSubst P r).coeff
        ((∑ i : σ, (α i : ℤ) * r i + (clearedKroneckerShift P r : ℤ)).toNat) = P.coeff α := by
  have hinj := injOn_support_clearedKroneckerExp hr
  rw [coeff_clearedKroneckerSubst_eq_sum, Finset.sum_eq_single α
    (fun β hβ hβα ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hinj hβ hα h) hβα)
    (fun habs ↦ absurd hα habs)]; simp

private lemma support_clearedKroneckerSubst_eq_image {P : MvPolynomial σ R} {r : σ → ℤ}
    (hr : ∀ i, (P.degreeOf i : ℕ∞) < boydHeight r) : (clearedKroneckerSubst P r).support =
      P.support.image
        (fun α ↦ (∑ i : σ, (α i : ℤ) * r i + (clearedKroneckerShift P r : ℤ)).toNat) := by
  ext n; simp only [Polynomial.mem_support_iff, Finset.mem_image]
  refine ⟨fun hn ↦ ?_, fun ⟨α, hα, heq⟩ ↦ heq ▸
    coeff_clearedKroneckerSubst_of_mem_support hr hα ▸ mem_support_iff.mp hα⟩
  by_contra hno; push Not at hno; refine hn ?_; rw [coeff_clearedKroneckerSubst_eq_sum]
  exact Finset.sum_eq_zero fun α hα ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hno α hα)

/-- Sparsity preservation for `clearedKroneckerSubst` under `∀ i, deg_{X_i}(P) < boydHeight r`. -/
theorem card_support_clearedKroneckerSubst {P : MvPolynomial σ R} {r : σ → ℤ}
    (hr : ∀ i, (P.degreeOf i : ℕ∞) < boydHeight r) :
    (clearedKroneckerSubst P r).support.card = P.support.card :=
  (support_clearedKroneckerSubst_eq_image hr).symm ▸
    Finset.card_image_of_injOn (injOn_support_clearedKroneckerExp hr)

/-- Non-vanishing of `clearedKroneckerSubst P r` when `∀ i, deg_{X_i}(P) < boydHeight r`. -/
theorem clearedKroneckerSubst_ne_zero {P : MvPolynomial σ R} {r : σ → ℤ}
    (hr : ∀ i, (P.degreeOf i : ℕ∞) < boydHeight r) (hP : P ≠ 0) :
    clearedKroneckerSubst P r ≠ 0 := fun hzero ↦ hP <| by
  simpa [hzero] using (card_support_clearedKroneckerSubst hr).symm

/-- Coordinatewise partial-degree separation from `(sup_i deg_{X_i}(P) + 1 : ℕ∞) ≤ boydHeight r`. -/
theorem degreeOf_lt_boydHeight_of_sup_add_one_le {P : MvPolynomial σ R} {r : σ → ℤ}
    (hr : (((Finset.univ.sup fun i : σ ↦ P.degreeOf i) + 1 : ℕ) : ℕ∞) ≤ boydHeight r) (i : σ) :
    (P.degreeOf i : ℕ∞) < boydHeight r :=
  (Nat.cast_lt.mpr (Nat.lt_succ_of_le
    (Finset.le_sup (f := fun j : σ ↦ P.degreeOf j) (Finset.mem_univ i)))).trans_le hr

/-- Coordinatewise partial-degree separation from `(expDiameter P + 1 : ℕ∞) ≤ boydHeight r`. -/
theorem degreeOf_lt_boydHeight_of_expDiameter_add_one_le {P : MvPolynomial σ R} {r : σ → ℤ}
    (hr : ((expDiameter P + 1 : ℕ) : ℕ∞) ≤ boydHeight r) (i : σ) :
    (P.degreeOf i : ℕ∞) < boydHeight r := by
  have hdeg : P.degreeOf i ≤ expDiameter P := by
    rw [degreeOf_eq_sup, expDiameter_def]
    have hsup : (P.support.sup fun α ↦ α i) ≤ P.support.sup fun α ↦ Finset.univ.sup fun j ↦ α j :=
      Finset.sup_mono_fun fun α _ ↦ Finset.le_sup (f := fun j ↦ α j) (Finset.mem_univ i)
    omega
  exact (Nat.cast_lt.mpr (Nat.lt_succ_of_le hdeg)).trans_le hr
end CommSemiring

/-- Coefficient supremum norm preservation for `clearedKroneckerSubst`. -/
theorem supNorm_clearedKroneckerSubst {σ R : Type*} [Fintype σ] [SeminormedCommRing R]
    {P : MvPolynomial σ R} {r : σ → ℤ} (hr : ∀ i, (P.degreeOf i : ℕ∞) < boydHeight r) :
    (clearedKroneckerSubst P r).supNorm = P.supNorm := by
  rw [Polynomial.supNorm_def, MvPolynomial.supNorm_def, support_clearedKroneckerSubst_eq_image hr,
    Finset.sup_image]
  exact congr_arg NNReal.toReal (Finset.sup_congr rfl fun α hα ↦
    congr_arg nnNorm (coeff_clearedKroneckerSubst_of_mem_support hr hα))

/-- Circle evaluation of `clearedKroneckerSubst P r` along `AddCircle.fourier 1 θ`. -/
theorem eval_fourier_clearedKroneckerSubst {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ)
    (r : σ → ℤ) (θ : UnitAddCircle) : (clearedKroneckerSubst P r).eval (AddCircle.fourier 1 θ) =
      AddCircle.fourier (clearedKroneckerShift P r : ℤ) θ *
        toUnitAddTorus σ P (unitAddCircleCurve r θ) := by
  have hrhs : toUnitAddTorus σ P (unitAddCircleCurve r θ) =
      ∑ α ∈ P.support, P.coeff α * AddCircle.fourier (∑ i : σ, (α i : ℤ) * r i) θ := by
    conv_lhs => rw [P.as_sum]
    simp_rw [map_sum, sum_apply, toUnitAddTorus_monomial, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, mFourier_unitAddCircleCurve_apply]
  rw [hrhs, Finset.mul_sum, clearedKroneckerSubst, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, TauCeti.fourier_one_pow_apply,
    Int.toNat_of_nonneg (sum_mul_add_clearedKroneckerShift_nonneg r hα), AddCircle.fourier_add]
  ring

/-- Modulus equality between `clearedKroneckerSubst P r` on `UnitAddCircle` and `P` along
`unitAddCircleCurve r`. -/
theorem norm_eval_fourier_clearedKroneckerSubst {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (r : σ → ℤ) (θ : UnitAddCircle) :
    ‖(clearedKroneckerSubst P r).eval (AddCircle.fourier 1 θ)‖ =
      ‖toUnitAddTorus σ P (unitAddCircleCurve r θ)‖ := by
  rw [eval_fourier_clearedKroneckerSubst, norm_mul, AddCircle.fourier_apply, Circle.norm_coe,
    one_mul]

/-- Circle-integral identity for the logarithmic Mahler measure of `clearedKroneckerSubst P r`. -/
theorem logMahlerMeasure_clearedKroneckerSubst {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ)
    (r : σ → ℤ) : (clearedKroneckerSubst P r).logMahlerMeasure =
      ∫ θ : UnitAddCircle, Real.log ‖toUnitAddTorus σ P (unitAddCircleCurve r θ)‖ := by
  rw [Polynomial.logMahlerMeasure_eq_integral_fourier]
  simp_rw [norm_eval_fourier_clearedKroneckerSubst]
end ClearedKronecker

/-! ### Multivariate sparse sublevel transfer and logarithmic $L^p$-integrability -/

section MultivariateSublevel
/-- Over a normed commutative ring, `0 < P.supNorm` if and only if `P ≠ 0`. -/
theorem supNorm_pos_iff {σ R : Type*} [NormedCommRing R] {P : MvPolynomial σ R} :
    0 < P.supNorm ↔ P ≠ 0 :=
  ⟨fun h ↦ mt (P.supNorm_eq_zero_iff).mpr h.ne',
    fun h ↦ lt_of_le_of_ne P.supNorm_nonneg (Ne.symm (mt (P.supNorm_eq_zero_iff).mp h))⟩

/-- **Multivariate sparse sublevel measure bound** on `UnitAddTorus σ`. -/
theorem volume_real_toUnitAddTorus_le {σ : Type*} [Fintype σ] {K : ℕ} (hK : 1 ≤ K)
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0) (hcard : P.support.card ≤ K) {y : ℝ} (hy : 0 < y) :
    MeasureTheory.volume.real {θ : UnitAddTorus σ | ‖toUnitAddTorus σ P θ‖ ≤ y} ≤
      Polynomial.lawtonConst K * (y / P.supNorm) ^ Polynomial.lawtonExp K := by
  have hsup : 0 < P.supNorm := supNorm_pos_iff.mpr hP
  let Ey : Set (UnitAddTorus σ) := {θ : UnitAddTorus σ | ‖toUnitAddTorus σ P θ‖ ≤ y}
  have hEy_meas : MeasurableSet Ey :=
    (isClosed_le (toUnitAddTorus σ P).continuous.norm continuous_const).measurableSet
  have hbound_eta : ∀ {η : ℝ}, 0 < η → volume.real Ey ≤
      Polynomial.lawtonConst K * ((y + η) / P.supNorm) ^ Polynomial.lawtonExp K := fun {η} hη ↦ by
    let ψ : ℝ → ℝ := fun t ↦ max 0 (min 1 ((y + η - t) / η))
    let Φ : C(UnitAddTorus σ, ℝ) := ⟨fun θ ↦ ψ ‖toUnitAddTorus σ P θ‖,
      (by dsimp [ψ]; fun_prop : Continuous ψ).comp (toUnitAddTorus σ P).continuous.norm⟩
    have hEy_le_Φ : volume.real Ey ≤ ∫ θ : UnitAddTorus σ, Φ θ := by
      have hind : volume.real Ey = ∫ θ : UnitAddTorus σ, Ey.indicator (fun _ ↦ (1 : ℝ)) θ := by
        rw [integral_indicator_const (1 : ℝ) hEy_meas, smul_eq_mul, mul_one]
      rw [hind]; refine integral_mono ((integrable_const (1 : ℝ)).indicator hEy_meas)
        (Φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) fun θ ↦ ?_
      by_cases hθ : θ ∈ Ey
      · rw [Set.indicator_of_mem hθ]; exact le_max_of_le_right (le_min le_rfl
          ((one_le_div hη).mpr (by have : ‖toUnitAddTorus σ P θ‖ ≤ y := hθ; linarith)))
      · rw [Set.indicator_of_notMem hθ]; exact le_max_left 0 _
    let N₀ : ℕ := (Finset.univ.sup fun i : σ ↦ P.degreeOf i) + 1
    have hev : ∀ᶠ r : σ → ℤ in boydHeightFilter σ,
        ∫ θ : UnitAddCircle, Φ (unitAddCircleCurve r θ) ≤
          Polynomial.lawtonConst K * ((y + η) / P.supNorm) ^ Polynomial.lawtonExp K := by
      filter_upwards [(hasAntitoneBasis_boydHeightFilter σ).mem_of_mem (i := N₀) trivial] with r hr
      have hdeg := degreeOf_lt_boydHeight_of_sup_add_one_le hr
      let Q : Polynomial ℂ := clearedKroneckerSubst P r
      let Ec : Set UnitAddCircle :=
        {θ : UnitAddCircle | ‖Q.eval (AddCircle.fourier 1 θ)‖ ≤ y + η}
      have hEc_meas : MeasurableSet Ec :=
        (isClosed_le (Q.continuous.comp (AddCircle.fourier 1).continuous).norm
          continuous_const).measurableSet
      have hint_le : ∫ θ : UnitAddCircle, Φ (unitAddCircleCurve r θ) ≤ volume.real Ec := by
        refine (integral_mono
          ((Φ.continuous.comp (unitAddCircleCurve r).continuous).integrable_of_hasCompactSupport
            (.of_compactSpace _)) ((integrable_const (1 : ℝ)).indicator hEc_meas) fun θ ↦ ?_
          ).trans_eq (by rw [integral_indicator_const (1 : ℝ) hEc_meas, smul_eq_mul, mul_one])
        change ψ ‖toUnitAddTorus σ P (unitAddCircleCurve r θ)‖ ≤ _
        rw [← norm_eval_fourier_clearedKroneckerSubst]
        by_cases hθ : θ ∈ Ec
        · rw [Set.indicator_of_mem hθ]; exact max_le zero_le_one (min_le_left 1 _)
        · rw [Set.indicator_of_notMem hθ]
          have hgt : y + η < ‖Q.eval (AddCircle.fourier 1 θ)‖ := not_le.mp hθ
          exact max_le le_rfl ((min_le_right 1 _).trans
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le))
      have hQsup := supNorm_clearedKroneckerSubst hdeg
      exact hint_le.trans (hQsup ▸ Polynomial.volume_real_eval_fourier_le hK
        ((card_support_clearedKroneckerSubst hdeg).trans_le hcard) (hQsup.symm ▸ hsup)
        (by positivity))
    exact hEy_le_Φ.trans (le_of_tendsto (tendsto_integral_unitAddCircle_of_continuous_real Φ) hev)
  have htend_eta : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
    (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ)
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hy_eta : Filter.Tendsto (fun m : ℕ ↦ y + ((m : ℝ) + 1)⁻¹) Filter.atTop (𝓝 y) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := y)).add htend_eta
  have hcont : ContinuousAt
      (fun t : ℝ ↦ Polynomial.lawtonConst K * (t / P.supNorm) ^ Polynomial.lawtonExp K) y :=
    continuousAt_const.mul ((continuousAt_id.div_const P.supNorm).rpow continuousAt_const
      (Or.inl (div_pos hy hsup).ne'))
  exact ge_of_tendsto (hcont.tendsto.comp hy_eta)
    (Filter.Eventually.of_forall fun m ↦ hbound_eta (inv_pos.mpr (by positivity)))

private lemma sublevel_toUnitAddTorus {σ : Type*} [Fintype σ] {K : ℕ} (hK : 1 ≤ K)
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0) (hcard : P.support.card ≤ K) :
    ∀ y > 0, volume.real {θ : UnitAddTorus σ | ‖toUnitAddTorus σ P θ‖ ≤ y} ≤
      (Polynomial.lawtonConst K / P.supNorm ^ Polynomial.lawtonExp K) *
        y ^ Polynomial.lawtonExp K := fun y hy ↦
  (volume_real_toUnitAddTorus_le hK hP hcard hy).trans_eq <| by
    rw [Real.div_rpow hy.le P.supNorm_nonneg]; ring

private lemma sublevel_unitAddCircleCurve {σ : Type*} [Fintype σ] {P : MvPolynomial σ ℂ}
    (hP : P ≠ 0) {r : σ → ℤ} (hdeg : ∀ i, (P.degreeOf i : ℕ∞) < boydHeight r) :
    ∀ y > 0, volume.real {θ : UnitAddCircle | ‖toUnitAddTorus σ P (unitAddCircleCurve r θ)‖ ≤ y} ≤
      (Polynomial.lawtonConst P.support.card / P.supNorm ^ Polynomial.lawtonExp P.support.card) *
        y ^ Polynomial.lawtonExp P.support.card := fun y hy ↦ by
  have hK : 1 ≤ P.support.card :=
    Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (support_nonempty.mpr hP))
  rw [show {θ : UnitAddCircle | ‖toUnitAddTorus σ P (unitAddCircleCurve r θ)‖ ≤ y} =
    {θ : UnitAddCircle | ‖(clearedKroneckerSubst P r).eval (AddCircle.fourier 1 θ)‖ ≤ y} by
      ext θ; simp only [Set.mem_ofPred_eq, norm_eval_fourier_clearedKroneckerSubst]]
  exact (Polynomial.volume_real_eval_fourier_le hK (card_support_clearedKroneckerSubst hdeg).le
    ((supNorm_clearedKroneckerSubst hdeg).symm ▸ supNorm_pos_iff.mpr hP) hy).trans_eq <| by
      rw [supNorm_clearedKroneckerSubst hdeg, Real.div_rpow hy.le P.supNorm_nonneg]; ring

/-- **Multivariate logarithmic $L^p$-integrability** on `UnitAddTorus σ`. -/
theorem integrable_abs_log_norm_toUnitAddTorus_pow {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0) (p : ℕ) :
    Integrable (fun θ : UnitAddTorus σ ↦ |Real.log ‖toUnitAddTorus σ P θ‖| ^ p) volume := by
  have hK : 1 ≤ P.support.card :=
    Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (support_nonempty.mpr hP))
  exact MeasureTheory.integrable_abs_log_pow_of_sublevel volume
    (toUnitAddTorus σ P).continuous.norm.measurable (fun _ ↦ norm_nonneg _)
    (fun θ ↦ (norm_toUnitAddTorus_apply_le_l1Norm P θ).trans (le_max_right 1 P.l1Norm))
    (le_max_left 1 P.l1Norm) (div_nonneg (zero_le_one.trans (Polynomial.one_le_lawtonConst _))
      (Real.rpow_nonneg P.supNorm_nonneg _))
    (Polynomial.lawtonExp_pos hK) (sublevel_toUnitAddTorus hK hP le_rfl) p

/-- **Uniform multivariate logarithmic $L^p$-moment bound** on `UnitAddTorus σ`. -/
theorem integral_abs_log_norm_toUnitAddTorus_pow_le {σ : Type*} [Fintype σ] {K : ℕ} (hK : 1 ≤ K)
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0) (hcard : P.support.card ≤ K) (p : ℕ) :
    (∫ θ : UnitAddTorus σ, |Real.log ‖toUnitAddTorus σ P θ‖| ^ p) ≤
      MeasureTheory.sublevelLogLpBound (max 1 P.l1Norm)
        (Polynomial.lawtonConst K / P.supNorm ^ Polynomial.lawtonExp K)
        (Polynomial.lawtonExp K) p :=
  MeasureTheory.integral_abs_log_pow_le_of_sublevel volume
    (toUnitAddTorus σ P).continuous.norm.measurable (fun _ ↦ norm_nonneg _)
    (fun θ ↦ (norm_toUnitAddTorus_apply_le_l1Norm P θ).trans (le_max_right 1 P.l1Norm))
    (le_max_left 1 P.l1Norm) (div_nonneg (zero_le_one.trans (Polynomial.one_le_lawtonConst K))
      (Real.rpow_nonneg P.supNorm_nonneg _))
    (Polynomial.lawtonExp_pos hK) (sublevel_toUnitAddTorus hK hP hcard) p
end MultivariateSublevel

/-! ### Uniform logarithmic product truncation engine -/

section TruncationEngine
private lemma continuous_finset_prod_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℝ} (hg : ∀ j ∈ s, Continuous (g j)) : Continuous fun x : X ↦ ∏ j ∈ s, g j x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t _ ih =>
    simp_rw [Finset.prod_cons]
    exact (hg a (Finset.mem_cons_self a t)).mul (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private lemma prod_pow_le_one_add_sum_pow {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ j ∈ s, 0 ≤ a j) (q : ℕ) : ∏ j ∈ s, a j ^ q ≤ 1 + ∑ j ∈ s, a j ^ (s.card * q) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨j₀, hj₀, hmax⟩ := s.exists_mem_eq_sup' hs a
    have hle := (Finset.prod_le_prod₀ (fun j hj ↦ pow_nonneg (ha j hj) q)
      fun j hj ↦ pow_le_pow_left₀ (ha j hj) (hmax ▸ s.le_sup' a hj) q).trans
      ((by rw [Finset.prod_const, ← pow_mul, mul_comm] :
        ∏ _j ∈ s, a j₀ ^ q = a j₀ ^ (s.card * q)).trans_le
        (Finset.single_le_sum (fun j hj ↦ pow_nonneg (ha j hj) _) hj₀))
    linarith

private lemma abs_log_max_le_and_sub_le {t δ : ℝ} (ht : 0 < t) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    |Real.log (max t δ)| ≤ |Real.log t| ∧
      |Real.log t - Real.log (max t δ)| ≤ {s : ℝ | s < δ}.indicator (fun s ↦ |Real.log s|) t := by
  rcases le_or_gt δ t with hge | hlt
  · rw [max_eq_left hge, sub_self, abs_zero, Set.indicator_of_notMem (not_lt.mpr hge)]
    exact ⟨le_rfl, le_rfl⟩
  · rw [max_eq_right hlt.le, Set.indicator_of_mem hlt]
    have hlog_t : Real.log t < Real.log δ := Real.log_lt_log ht hlt
    have hlog_δ : Real.log δ < 0 := Real.log_neg hδ0 hδ1
    rw [abs_of_neg hlog_δ, abs_of_neg (hlog_t.trans hlog_δ), abs_of_neg (sub_neg.mpr hlog_t)]
    exact ⟨by linarith, by linarith⟩

private lemma abs_log_max_le_bound {t B δ : ℝ} (ht_le : t ≤ B) (hB : 1 ≤ B) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : |Real.log (max t δ)| ≤ max |Real.log δ| (Real.log B) :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le _).trans (Real.log_le_log hδ0 (le_max_right _ _))),
    (Real.log_le_log (hδ0.trans_le (le_max_right _ _))
      (max_le ht_le (hδ1.le.trans hB))).trans (le_max_right _ _)⟩

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {u v w : ι → ℝ}
    (hu : ∀ j ∈ s, |u j| ≤ w j) (hv : ∀ j ∈ s, |v j| ≤ w j) :
    |∏ j ∈ s, u j - ∏ j ∈ s, v j| ≤
      ∑ r ∈ s, |u r - v r| * ∏ j ∈ (let _ := Classical.decEq ι; s.erase r), w j := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hprod_u : |∏ j ∈ t, u j| ≤ ∏ j ∈ t, w j := by
      rw [Finset.abs_prod]; exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        fun j hj ↦ hu j (Finset.mem_cons_of_mem hj)
    have hsplit : ∏ j ∈ Finset.cons a t hat, u j - ∏ j ∈ Finset.cons a t hat, v j =
        (u a - v a) * (∏ j ∈ t, u j) + v a * (∏ j ∈ t, u j - ∏ j ∈ t, v j) := by
      rw [Finset.prod_cons, Finset.prod_cons]; ring
    calc |∏ j ∈ Finset.cons a t hat, u j - ∏ j ∈ Finset.cons a t hat, v j|
      _ ≤ |u a - v a| * |∏ j ∈ t, u j| + |v a| * |∏ j ∈ t, u j - ∏ j ∈ t, v j| := by
          rw [hsplit]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |u a - v a| * (∏ j ∈ t, w j) + w a * ∑ r ∈ t, |u r - v r| * ∏ j ∈ t.erase r, w j :=
          add_le_add (mul_le_mul_of_nonneg_left hprod_u (abs_nonneg _))
            (mul_le_mul (hv a (Finset.mem_cons_self a t))
              (ih (fun j hj ↦ hu j (Finset.mem_cons_of_mem hj))
                (fun j hj ↦ hv j (Finset.mem_cons_of_mem hj)))
              (abs_nonneg _) ((abs_nonneg _).trans (hv a (Finset.mem_cons_self a t))))
      _ = ∑ r ∈ Finset.cons a t hat, |u r - v r| * ∏ j ∈ (Finset.cons a t hat).erase r, w j := by
          rw [Finset.sum_cons, Finset.cons_eq_insert, Finset.erase_insert hat, Finset.mul_sum]
          refine congr_arg (_ + ·) (Finset.sum_congr rfl fun r hr ↦ ?_)
          have hra : r ≠ a := fun h ↦ hat (h ▸ hr)
          have ha_mem : a ∉ t.erase r := fun h ↦ hat (Finset.mem_of_mem_erase h)
          rw [Finset.erase_insert_of_ne hra.symm, Finset.prod_insert ha_mem]; ring

private lemma young_mul_le (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    a * b ≤ a ^ 2 / (2 * c) + c / 2 * b ^ 2 := by
  have hsq : 0 ≤ (a - c * b) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : a ^ 2 / (2 * c) + c / 2 * b ^ 2 - a * b = (a - c * b) ^ 2 / (2 * c) := by
    field_simp [hc.ne']; ring
  linarith

private def prodLogTailDelta {ι : Type*} [Fintype ι] [Nonempty ι] (B C α : ι → ℝ) (ε : ℝ) : ℝ :=
  let Mstar := 1 + ∑ j : ι, MeasureTheory.sublevelLogLpBound (B j) (C j) (α j)
    (2 * (Fintype.card ι - 1))
  let η := 2 * (ε / ((Fintype.card ι : ℝ) * Mstar)) * (ε / (2 * (Fintype.card ι : ℝ)))
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ MeasureTheory.sublevelLogTailDelta (C j) (α j) 2 η

private lemma prodLogTailDelta_mem_Ioo {ι : Type*} [Fintype ι] [Nonempty ι] (B C α : ι → ℝ)
    (ε : ℝ) : prodLogTailDelta B C α ε ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
      (MeasureTheory.sublevelLogTailDelta_mem_Ioo (C j) (α j) 2 _).1,
    (Finset.inf'_lt_iff Finset.univ_nonempty).mpr ⟨Classical.arbitrary ι, Finset.mem_univ _,
      (MeasureTheory.sublevelLogTailDelta_mem_Ioo _ _ 2 _).2⟩⟩

private lemma abs_integral_prod_log_sub_lt {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] (μ : Measure Ω) [IsProbabilityMeasure μ] {B C α : ι → ℝ} (hB : ∀ j, 1 ≤ B j)
    (hC : ∀ j, 0 ≤ C j) (hα : ∀ j, 0 < α j) {ε : ℝ} (hε : 0 < ε) {f : ι → Ω → ℝ}
    (hf_meas : ∀ j, Measurable (f j)) (hf_nn : ∀ j ω, 0 ≤ f j ω) (hf_le : ∀ j ω, f j ω ≤ B j)
    (hsub : ∀ j, ∀ y > 0, μ.real {ω | f j ω ≤ y} ≤ C j * y ^ α j) :
    |(∫ ω, ∏ j : ι, Real.log (f j ω) ∂μ) -
        ∫ ω, ∏ j : ι, Real.log (max (f j ω) (prodLogTailDelta B C α ε)) ∂μ| < ε := by
  classical
  let q : ℕ := 2 * (Fintype.card ι - 1)
  let Mstar : ℝ := 1 + ∑ j : ι, MeasureTheory.sublevelLogLpBound (B j) (C j) (α j) q
  have hMstar_pos : 0 < Mstar := add_pos_of_pos_of_nonneg zero_lt_one <|
    Finset.sum_nonneg fun j _ ↦ MeasureTheory.sublevelLogLpBound_nonneg (hB j) (hC j) (hα j) q
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := ε / ((Fintype.card ι : ℝ) * Mstar)
  have hc_pos : 0 < c := div_pos hε (mul_pos hcard_pos hMstar_pos)
  let η : ℝ := 2 * c * (ε / (2 * (Fintype.card ι : ℝ)))
  set δ : ℝ := prodLogTailDelta B C α ε
  obtain ⟨hδ_pos, hδ_lt⟩ := prodLogTailDelta_mem_Ioo B C α ε
  have hint_pow (j : ι) (p : ℕ) : Integrable (fun ω ↦ |Real.log (f j ω)| ^ p) μ :=
    MeasureTheory.integrable_abs_log_pow_of_sublevel μ (hf_meas j) (hf_nn j) (hf_le j) (hB j)
      (hC j) (hα j) (hsub j) p
  have hint_prod : Integrable (fun ω ↦ ∏ j : ι, Real.log (f j ω)) μ := by
    refine ((integrable_const (1 : ℝ)).add <| integrable_finsetSum Finset.univ fun j _ ↦
        hint_pow j (Fintype.card ι)).mono' (Finset.measurable_prod Finset.univ fun j _ ↦
        Real.measurable_log.comp (hf_meas j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Finset.abs_prod]
    simpa only [pow_one, Finset.card_univ, mul_one] using
      prod_pow_le_one_add_sum_pow Finset.univ (fun j _ ↦ abs_nonneg (Real.log (f j ω))) 1
  have hint_max : Integrable (fun ω ↦ ∏ j : ι, Real.log (max (f j ω) δ)) μ := by
    refine (integrable_const (∏ j : ι, max |Real.log δ| (Real.log (B j)))).mono'
      (Finset.measurable_prod Finset.univ fun j _ ↦
        Real.measurable_log.comp ((hf_meas j).max measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]; exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      fun j _ ↦ abs_log_max_le_bound (hf_le j ω) (hB j) hδ_pos hδ_lt
  have htail (r : ι) : Integrable ({ω | f r ω < δ}.indicator fun ω ↦ |Real.log (f r ω)| ^ 2) μ ∧
      (∫ ω, {ω | f r ω < δ}.indicator (fun ω ↦ |Real.log (f r ω)| ^ 2) ω ∂μ) < η := by
    obtain ⟨hint_r, hlt_r⟩ := MeasureTheory.setIntegral_abs_log_pow_sublevelLogTailDelta_lt μ
      (hC r) (hα r) 2 (by positivity : 0 < η) (hf_meas r) (hf_nn r) (hsub r)
    have hsub_δ : {ω | f r ω < δ} ⊆
        {ω | f r ω < MeasureTheory.sublevelLogTailDelta (C r) (α r) 2 η} :=
      fun _ (hω : f r _ < δ) ↦ hω.trans_le (Finset.inf'_le _ (Finset.mem_univ r))
    have hmeas_δ : MeasurableSet {ω | f r ω < δ} := measurableSet_Iio.preimage (hf_meas r)
    refine ⟨(integrable_indicator_iff hmeas_δ).mpr (hint_r.mono_set hsub_δ), ?_⟩
    rw [integral_indicator hmeas_δ]; exact (setIntegral_mono_set hint_r
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsub_δ.eventuallySubset).trans_lt hlt_r
  let Bfun : Ω → ℝ := fun ω ↦ (1 : ℝ) + ∑ j : ι, |Real.log (f j ω)| ^ q
  have hBfun_int : Integrable Bfun μ :=
    (integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun j _ ↦ hint_pow j q)
  have hBfun_le : ∫ ω, Bfun ω ∂μ ≤ Mstar := by
    dsimp only [Bfun]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ ↦ hint_pow j q),
      integral_const, probReal_univ, one_smul, integral_finsetSum _ fun j _ ↦ hint_pow j q]
    exact add_le_add le_rfl <| Finset.sum_le_sum fun j _ ↦
      MeasureTheory.integral_abs_log_pow_le_of_sublevel μ (hf_meas j) (hf_nn j) (hf_le j)
        (hB j) (hC j) (hα j) (hsub j) q
  let G : ι → Ω → ℝ := fun r ω ↦
    ({ω | f r ω < δ}.indicator (fun ω ↦ |Real.log (f r ω)| ^ 2) ω) / (2 * c) + c / 2 * Bfun ω
  have hG_int (r : ι) : Integrable (G r) μ :=
    ((htail r).1.div_const (2 * c)).add (hBfun_int.const_mul (c / 2))
  have hae_bound : ∀ᵐ ω ∂μ,
      |∏ j : ι, Real.log (f j ω) - ∏ j : ι, Real.log (max (f j ω) δ)| ≤ ∑ r : ι, G r ω := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_iUnion_null fun j ↦
      MeasureTheory.measure_eq_zero_of_sublevel μ (hα j) (hsub j))] with ω hω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hω
    have hpos (j : ι) : 0 < f j ω := lt_of_le_of_ne (hf_nn j ω) (Ne.symm (hω j))
    refine (abs_prod_sub_prod_le Finset.univ (w := fun j ↦ |Real.log (f j ω)|)
      (fun _ _ ↦ le_rfl) (fun j _ ↦ (abs_log_max_le_and_sub_le (hpos j) hδ_pos hδ_lt).1)).trans
      (Finset.sum_le_sum fun r _ ↦ ?_)
    have ha_le : |Real.log (f r ω) - Real.log (max (f r ω) δ)| ≤
        {ω | f r ω < δ}.indicator (fun ω ↦ |Real.log (f r ω)|) ω := by
      simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using
        (abs_log_max_le_and_sub_le (hpos r) hδ_pos hδ_lt).2
    have hb_sq : (∏ j ∈ Finset.univ.erase r, |Real.log (f j ω)|) ^ 2 ≤ Bfun ω := by
      rw [← Finset.prod_pow]; refine (prod_pow_le_one_add_sum_pow (Finset.univ.erase r)
        (fun _ _ ↦ abs_nonneg _) 2).trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, mul_comm]
      exact add_le_add le_rfl (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)
    have hind_sq : ({ω | f r ω < δ}.indicator (fun ω ↦ |Real.log (f r ω)|) ω) ^ 2 =
        {ω | f r ω < δ}.indicator (fun ω ↦ |Real.log (f r ω)| ^ 2) ω := by
      by_cases hr_lt : f r ω < δ <;> simp [hr_lt]
    exact (mul_le_mul_of_nonneg_right ha_le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)).trans
      ((young_mul_le _ _ hc_pos).trans (by
        rw [hind_sq]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb_sq (by positivity))))
  rw [← integral_sub hint_prod hint_max, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_lt
    ((integral_mono_ae (hint_prod.sub hint_max).norm
      (integrable_finsetSum Finset.univ fun r _ ↦ hG_int r) hae_bound).trans_lt ?_)
  rw [integral_finsetSum Finset.univ fun r _ ↦ hG_int r]
  have hsum_lt : ∑ r : ι, ∫ ω, G r ω ∂μ < ∑ _r : ι, (η / (2 * c) + c / 2 * Mstar) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦ by
      dsimp only [G]; rw [integral_add ((htail r).1.div_const _) (hBfun_int.const_mul _),
        integral_div, integral_const_mul]
      exact add_lt_add_of_lt_of_le ((div_lt_div_iff_of_pos_right (by positivity)).mpr (htail r).2)
        (mul_le_mul_of_nonneg_left hBfun_le (by positivity))
  refine hsum_lt.trans_eq ?_; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp only [η, c]; field_simp [hc_pos.ne', hcard_pos.ne', hMstar_pos.ne']; ring

private lemma abs_sub_lt_of_three {x u v y ε : ℝ} (h1 : |x - u| < ε / 3) (h2 : |u - v| < ε / 3)
    (h3 : |y - v| < ε / 3) : |x - y| < ε := by
  have htri := (show x - y = (x - u) + (u - v) + (v - y) by ring) ▸
    abs_add_three (x - u) (u - v) (v - y)
  rw [abs_sub_comm v y] at htri; linarith

private lemma tendsto_integral_prod_log_of_uniform_sublevel {σ ι : Type*} [Fintype σ] [Fintype ι]
    (F : ι → C(UnitAddTorus σ, ℝ)) (hF_nn : ∀ j θ, 0 ≤ F j θ) {C α : ι → ℝ} (hC : ∀ j, 0 ≤ C j)
    (hα : ∀ j, 0 < α j) {N₀ : ℕ}
    (hsub_torus : ∀ j, ∀ y > 0, volume.real {θ : UnitAddTorus σ | F j θ ≤ y} ≤ C j * y ^ α j)
    (hsub_circle : ∀ r : σ → ℤ, (N₀ : ℕ∞) ≤ boydHeight r → ∀ j, ∀ y > 0,
      volume.real {θ : UnitAddCircle | F j (unitAddCircleCurve r θ) ≤ y} ≤ C j * y ^ α j) :
    Filter.Tendsto
      (fun r : σ → ℤ ↦ ∫ θ : UnitAddCircle, ∏ j : ι, Real.log (F j (unitAddCircleCurve r θ)))
      (boydHeightFilter σ) (𝓝 (∫ θ : UnitAddTorus σ, ∏ j : ι, Real.log (F j θ))) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · rw [tendsto_boydHeightFilter_iff]; intro ε hε
    let B : ι → ℝ := fun j ↦ max 1 ‖F j‖
    have hB (j : ι) : 1 ≤ B j := le_max_left 1 _
    have hF_le (j : ι) (θ : UnitAddTorus σ) : F j θ ≤ B j :=
      (le_abs_self (F j θ)).trans (((F j).norm_coe_le_norm θ).trans (le_max_right 1 _))
    let δ : ℝ := prodLogTailDelta B C α (ε / 3)
    obtain ⟨hδ0, _⟩ := prodLogTailDelta_mem_Ioo B C α (ε / 3)
    let g : C(UnitAddTorus σ, ℝ) := ⟨fun θ ↦ ∏ j : ι, Real.log (max (F j θ) δ),
      continuous_finset_prod_real Finset.univ fun j _ ↦
        Continuous.log ((F j).continuous.max continuous_const)
          fun _ ↦ (hδ0.trans_le (le_max_right _ _)).ne'⟩
    have htorus_err : |(∫ θ : UnitAddTorus σ, ∏ j : ι, Real.log (F j θ)) -
        ∫ θ : UnitAddTorus σ, g θ| < ε / 3 :=
      abs_integral_prod_log_sub_lt (f := fun j θ ↦ F j θ) volume hB hC hα
        (by positivity : 0 < ε / 3) (fun j ↦ (F j).continuous.measurable) hF_nn hF_le hsub_torus
    obtain ⟨N₁, hN₁⟩ := tendsto_boydHeightFilter_iff.mp
      (tendsto_integral_unitAddCircle_of_continuous_real g) (ε / 3) (by positivity)
    refine ⟨max N₀ N₁, fun r hr ↦ ?_⟩
    have hr₀ : (N₀ : ℕ∞) ≤ boydHeight r := (Nat.cast_le.mpr (le_max_left N₀ N₁)).trans hr
    have hcircle_err : |(∫ θ : UnitAddCircle, ∏ j : ι, Real.log (F j (unitAddCircleCurve r θ))) -
        ∫ θ : UnitAddCircle, g (unitAddCircleCurve r θ)| < ε / 3 :=
      abs_integral_prod_log_sub_lt
        (f := fun j θ ↦ F j (unitAddCircleCurve r θ)) volume hB hC hα (by positivity : 0 < ε / 3)
        (fun j ↦ ((F j).continuous.comp (unitAddCircleCurve r).continuous).measurable)
        (fun j θ ↦ hF_nn j (unitAddCircleCurve r θ))
        (fun j θ ↦ hF_le j (unitAddCircleCurve r θ)) (hsub_circle r hr₀)
    have hmid := hN₁ r ((Nat.cast_le.mpr (le_max_right N₀ N₁)).trans hr)
    rw [Real.dist_eq] at hmid ⊢; exact abs_sub_lt_of_three hcircle_err hmid htorus_err

private lemma tendsto_integral_log_of_uniform_sublevel {σ : Type*} [Fintype σ]
    (F : C(UnitAddTorus σ, ℝ)) (hF_nn : ∀ θ, 0 ≤ F θ) {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    {N₀ : ℕ} (hsub_torus : ∀ y > 0, volume.real {θ : UnitAddTorus σ | F θ ≤ y} ≤ C * y ^ α)
    (hsub_circle : ∀ r : σ → ℤ, (N₀ : ℕ∞) ≤ boydHeight r → ∀ y > 0,
      volume.real {θ : UnitAddCircle | F (unitAddCircleCurve r θ) ≤ y} ≤ C * y ^ α) :
    Filter.Tendsto (fun r : σ → ℤ ↦ ∫ θ : UnitAddCircle, Real.log (F (unitAddCircleCurve r θ)))
      (boydHeightFilter σ) (𝓝 (∫ θ : UnitAddTorus σ, Real.log (F θ))) := by
  simpa only [Fintype.prod_unique] using
    tendsto_integral_prod_log_of_uniform_sublevel (fun _ : Unit ↦ F) (fun _ ↦ hF_nn)
      (fun _ ↦ hC) (fun _ ↦ hα) (fun _ ↦ hsub_torus) (fun r hr _ ↦ hsub_circle r hr)
end TruncationEngine

/-! ### Classical Boyd–Lawton theorem -/

section ClassicalBoydLawton
variable {σ : Type*} [Fintype σ]

/-- Circle-integral form of the **classical Boyd–Lawton theorem** for `P ≠ 0`. -/
theorem tendsto_integral_log_norm_unitAddCircleCurve {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    Filter.Tendsto
      (fun r : σ → ℤ ↦ ∫ θ : UnitAddCircle, Real.log ‖toUnitAddTorus σ P (unitAddCircleCurve r θ)‖)
      (boydHeightFilter σ) (𝓝 P.logMahlerMeasure) := by
  have hK : 1 ≤ P.support.card :=
    Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (support_nonempty.mpr hP))
  rw [logMahlerMeasure_def]
  exact tendsto_integral_log_of_uniform_sublevel
    ⟨fun θ ↦ ‖toUnitAddTorus σ P θ‖, (toUnitAddTorus σ P).continuous.norm⟩
    (fun θ ↦ norm_nonneg (toUnitAddTorus σ P θ))
    (div_nonneg (zero_le_one.trans (Polynomial.one_le_lawtonConst _))
      (Real.rpow_nonneg P.supNorm_nonneg _))
    (Polynomial.lawtonExp_pos hK) (N₀ := (Finset.univ.sup fun i : σ ↦ P.degreeOf i) + 1)
    (sublevel_toUnitAddTorus hK hP le_rfl)
    fun r hr ↦ sublevel_unitAddCircleCurve hP (degreeOf_lt_boydHeight_of_sup_add_one_le hr)

/-- **Classical Boyd–Lawton theorem** (logarithmic Mahler measure form) for `P ≠ 0`. -/
theorem tendsto_logMahlerMeasure_clearedKroneckerSubst {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    Filter.Tendsto (fun r : σ → ℤ ↦ (clearedKroneckerSubst P r).logMahlerMeasure)
      (boydHeightFilter σ) (𝓝 P.logMahlerMeasure) := by
  simp_rw [logMahlerMeasure_clearedKroneckerSubst]
  exact tendsto_integral_log_norm_unitAddCircleCurve hP

/-- Sequential / general-filter form of the logarithmic Boyd–Lawton theorem. -/
theorem tendsto_logMahlerMeasure_clearedKroneckerSubst_of_tendsto {α : Type*}
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0) {l : Filter α} {r : α → σ → ℤ}
    (hr : Filter.Tendsto (fun k ↦ boydHeight (r k)) l (𝓝 ⊤)) :
    Filter.Tendsto (fun k ↦ (clearedKroneckerSubst P (r k)).logMahlerMeasure)
      l (𝓝 P.logMahlerMeasure) :=
  (tendsto_logMahlerMeasure_clearedKroneckerSubst hP).comp (tendsto_boydHeight_top_iff.mp hr)

/-- **Classical Boyd–Lawton theorem** (exponential Mahler measure form) for all `P`. -/
theorem tendsto_mahlerMeasure_clearedKroneckerSubst (P : MvPolynomial σ ℂ) :
    Filter.Tendsto (fun r : σ → ℤ ↦ (clearedKroneckerSubst P r).mahlerMeasure)
      (boydHeightFilter σ) (𝓝 P.mahlerMeasure) := by
  by_cases hP : P = 0
  · subst hP; simp
  · rw [mahlerMeasure_eq_exp_logMahlerMeasure hP]
    refine ((Real.continuous_exp.tendsto _).comp
      (tendsto_logMahlerMeasure_clearedKroneckerSubst hP)).congr' ?_
    let N₀ : ℕ := (Finset.univ.sup fun i : σ ↦ P.degreeOf i) + 1
    filter_upwards [(hasAntitoneBasis_boydHeightFilter σ).mem_of_mem (i := N₀) trivial] with r hr
    have hne := clearedKroneckerSubst_ne_zero (degreeOf_lt_boydHeight_of_sup_add_one_le hr) hP
    dsimp only [Function.comp_def]; rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      Real.exp_log (Polynomial.mahlerMeasure_pos_of_ne_zero hne)]

/-- Sequential / general-filter form of the exponential Boyd–Lawton theorem. -/
theorem tendsto_mahlerMeasure_clearedKroneckerSubst_of_tendsto {α : Type*} (P : MvPolynomial σ ℂ)
    {l : Filter α} {r : α → σ → ℤ} (hr : Filter.Tendsto (fun k ↦ boydHeight (r k)) l (𝓝 ⊤)) :
    Filter.Tendsto (fun k ↦ (clearedKroneckerSubst P (r k)).mahlerMeasure)
      l (𝓝 P.mahlerMeasure) :=
  (tendsto_mahlerMeasure_clearedKroneckerSubst P).comp (tendsto_boydHeight_top_iff.mp hr)

/-- Nonnegative-exponent `kroneckerSubst` logarithmic Boyd–Lawton limit. -/
theorem tendsto_logMahlerMeasure_kroneckerSubst {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    Filter.Tendsto (fun r : σ → ℕ ↦ (kroneckerSubst r P).logMahlerMeasure)
      (boydHeightNatPosFilter σ) (𝓝 P.logMahlerMeasure) := by
  simpa only [Function.comp_def, clearedKroneckerSubst_natCast] using
    (tendsto_logMahlerMeasure_clearedKroneckerSubst hP).comp tendsto_intCast_boydHeightFilter

/-- Sequential nonnegative-exponent `kroneckerSubst` logarithmic Boyd–Lawton limit. -/
theorem tendsto_logMahlerMeasure_kroneckerSubst_of_tendsto {α : Type*} {P : MvPolynomial σ ℂ}
    (hP : P ≠ 0) {l : Filter α} {r : α → σ → ℕ}
    (hr : Filter.Tendsto (fun k ↦ boydHeight (fun i ↦ (r k i : ℤ))) l (𝓝 ⊤)) :
    Filter.Tendsto (fun k ↦ (kroneckerSubst (r k) P).logMahlerMeasure) l (𝓝 P.logMahlerMeasure) :=
  by simpa only [clearedKroneckerSubst_natCast] using
    tendsto_logMahlerMeasure_clearedKroneckerSubst_of_tendsto hP hr

/-- Nonnegative-exponent `kroneckerSubst` exponential Boyd–Lawton limit. -/
theorem tendsto_mahlerMeasure_kroneckerSubst (P : MvPolynomial σ ℂ) :
    Filter.Tendsto (fun r : σ → ℕ ↦ (kroneckerSubst r P).mahlerMeasure)
      (boydHeightNatPosFilter σ) (𝓝 P.mahlerMeasure) := by
  simpa only [Function.comp_def, clearedKroneckerSubst_natCast] using
    (tendsto_mahlerMeasure_clearedKroneckerSubst P).comp tendsto_intCast_boydHeightFilter

/-- Sequential nonnegative-exponent `kroneckerSubst` exponential Boyd–Lawton limit. -/
theorem tendsto_mahlerMeasure_kroneckerSubst_of_tendsto {α : Type*} (P : MvPolynomial σ ℂ)
    {l : Filter α} {r : α → σ → ℕ}
    (hr : Filter.Tendsto (fun k ↦ boydHeight (fun i ↦ (r k i : ℤ))) l (𝓝 ⊤)) :
    Filter.Tendsto (fun k ↦ (kroneckerSubst (r k) P).mahlerMeasure) l (𝓝 P.mahlerMeasure) := by
  simpa only [clearedKroneckerSubst_natCast] using
    tendsto_mahlerMeasure_clearedKroneckerSubst_of_tendsto P hr
end ClassicalBoydLawton

/-! ### Generalized and multiple higher Mahler measures and the Issa–Lalín theorems -/

section IssaLalin
private lemma continuous_finset_sup_nnreal {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℝ≥0} (hg : ∀ j ∈ s, Continuous (g j)) :
    Continuous fun x : X ↦ s.sup fun j ↦ g j x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t _ ih =>
    simp_rw [Finset.sup_cons]
    exact (hg a (Finset.mem_cons_self a t)).max (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private def torusSupNormMap {σ ι : Type*} [Fintype ι] (P : ι → MvPolynomial σ ℂ) :
    C(UnitAddTorus σ, ℝ) :=
  ⟨fun θ ↦ ((Finset.univ.sup fun j ↦ ‖toUnitAddTorus σ (P j) θ‖₊ : ℝ≥0) : ℝ),
    NNReal.continuous_coe.comp <| continuous_finset_sup_nnreal Finset.univ fun j _ ↦
      continuous_nnNorm.comp (toUnitAddTorus σ (P j)).continuous⟩

section FiniteFamily
variable {σ ι : Type*} [Fintype σ] [Fintype ι]

/-- Gon–Oyanagi generalized logarithmic Mahler measure on `UnitAddTorus σ`. -/
def genLogMahlerMeasure (P : ι → MvPolynomial σ ℂ) : ℝ :=
  ∫ θ : UnitAddTorus σ, Real.log ((Finset.univ.sup fun j ↦ ‖toUnitAddTorus σ (P j) θ‖₊ : ℝ≥0) : ℝ)

theorem genLogMahlerMeasure_def (P : ι → MvPolynomial σ ℂ) :
    genLogMahlerMeasure P = ∫ θ : UnitAddTorus σ,
      Real.log ((Finset.univ.sup fun j ↦ ‖toUnitAddTorus σ (P j) θ‖₊ : ℝ≥0) : ℝ) := rfl

@[simp, grind =] theorem genLogMahlerMeasure_unique [Unique ι] (P : ι → MvPolynomial σ ℂ) :
    genLogMahlerMeasure P = (P default).logMahlerMeasure := by
  rw [genLogMahlerMeasure, logMahlerMeasure_def, Finset.univ_unique]; simp

/-- Kurokawa–Lalín–Ochiai multiple higher Mahler measure on `UnitAddTorus σ`. -/
def prodLogMahlerMeasure (P : ι → MvPolynomial σ ℂ) : ℝ :=
  ∫ θ : UnitAddTorus σ, ∏ j : ι, Real.log ‖toUnitAddTorus σ (P j) θ‖

theorem prodLogMahlerMeasure_def (P : ι → MvPolynomial σ ℂ) :
    prodLogMahlerMeasure P = ∫ θ : UnitAddTorus σ, ∏ j : ι, Real.log ‖toUnitAddTorus σ (P j) θ‖ :=
  rfl

@[simp, grind =] theorem prodLogMahlerMeasure_unique [Unique ι] (P : ι → MvPolynomial σ ℂ) :
    prodLogMahlerMeasure P = (P default).logMahlerMeasure := by
  rw [prodLogMahlerMeasure, logMahlerMeasure_def]; simp_rw [Fintype.prod_unique]

/-- Circle-integral identity for `Polynomial.genLogMahlerMeasure` on cleared specializations. -/
theorem genLogMahlerMeasure_clearedKroneckerSubst (P : ι → MvPolynomial σ ℂ) (r : σ → ℤ) :
    Polynomial.genLogMahlerMeasure (fun j ↦ clearedKroneckerSubst (P j) r) =
      ∫ θ : UnitAddCircle, Real.log ((Finset.univ.sup fun j ↦
        ‖toUnitAddTorus σ (P j) (unitAddCircleCurve r θ)‖₊ : ℝ≥0) : ℝ) := by
  rw [Polynomial.genLogMahlerMeasure_def]; simp_rw [show ∀ (j : ι) (θ : UnitAddCircle),
    ‖(clearedKroneckerSubst (P j) r).eval (AddCircle.fourier 1 θ)‖₊ =
      ‖toUnitAddTorus σ (P j) (unitAddCircleCurve r θ)‖₊ from
    fun j θ ↦ NNReal.eq (norm_eval_fourier_clearedKroneckerSubst (P j) r θ)]

/-- Circle-integral identity for `Polynomial.prodLogMahlerMeasure` on cleared specializations. -/
theorem prodLogMahlerMeasure_clearedKroneckerSubst (P : ι → MvPolynomial σ ℂ) (r : σ → ℤ) :
    Polynomial.prodLogMahlerMeasure (fun j ↦ clearedKroneckerSubst (P j) r) =
      ∫ θ : UnitAddCircle, ∏ j : ι, Real.log ‖toUnitAddTorus σ (P j) (unitAddCircleCurve r θ)‖ := by
  rw [Polynomial.prodLogMahlerMeasure_def]; simp_rw [norm_eval_fourier_clearedKroneckerSubst]

/-- Almost-everywhere commutation of `Real.log` with `Finset.sup` on `UnitAddTorus σ` when
`[Nonempty ι]` and `∀ j, P j ≠ 0`, bridging `Real.log 0 = 0`. -/
theorem ae_eq_sup'_log_norm_toUnitAddTorus [Nonempty ι] {P : ι → MvPolynomial σ ℂ}
    (hP : ∀ j, P j ≠ 0) : ∀ᵐ θ : UnitAddTorus σ ∂volume,
      Real.log ((Finset.univ.sup fun j ↦ ‖toUnitAddTorus σ (P j) θ‖₊ : ℝ≥0) : ℝ) =
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Real.log ‖toUnitAddTorus σ (P j) θ‖) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_iUnion_null fun j ↦
    volume_setOfPred_toUnitAddTorus_eq_zero (hP j))] with θ hθ
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hθ
  exact Polynomial.log_coe_sup_eq_sup'_log fun j ↦ norm_pos_iff.mpr (hθ j)

/-- `Finset.sup'` integral representation of `genLogMahlerMeasure` when `∀ j, P j ≠ 0`. -/
theorem genLogMahlerMeasure_eq_integral_sup'_log [Nonempty ι] {P : ι → MvPolynomial σ ℂ}
    (hP : ∀ j, P j ≠ 0) : genLogMahlerMeasure P = ∫ θ : UnitAddTorus σ,
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Real.log ‖toUnitAddTorus σ (P j) θ‖) :=
  integral_congr_ae (ae_eq_sup'_log_norm_toUnitAddTorus hP)

private lemma sublevel_torusSupNormMap {P : ι → MvPolynomial σ ℂ} {j₀ : ι} (hj₀ : P j₀ ≠ 0) :
    ∀ y > 0, volume.real {θ : UnitAddTorus σ | torusSupNormMap P θ ≤ y} ≤
      (Polynomial.lawtonConst (P j₀).support.card /
        (P j₀).supNorm ^ Polynomial.lawtonExp (P j₀).support.card) *
        y ^ Polynomial.lawtonExp (P j₀).support.card := fun y hy ↦ by
  have hK : 1 ≤ (P j₀).support.card :=
    Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (support_nonempty.mpr hj₀))
  exact (measureReal_mono (s₁ := {θ : UnitAddTorus σ | torusSupNormMap P θ ≤ y})
    (s₂ := {θ : UnitAddTorus σ | ‖toUnitAddTorus σ (P j₀) θ‖ ≤ y}) fun θ hθ ↦
      (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖toUnitAddTorus σ (P j) θ‖₊)
        (Finset.mem_univ j₀))).trans hθ).trans (sublevel_toUnitAddTorus hK hj₀ le_rfl y hy)

/-- $L^p$-integrability of $\log \sup_{j \in \iota} \lVert P_j \rVert$ on `UnitAddTorus σ` whenever
at least one polynomial `P j₀` in the finite family is nonzero. -/
theorem integrable_abs_log_sup_norm_toUnitAddTorus_pow {P : ι → MvPolynomial σ ℂ}
    (hP : ∃ j₀, P j₀ ≠ 0) (p : ℕ) : Integrable (fun θ : UnitAddTorus σ ↦
      |Real.log ((Finset.univ.sup fun j ↦ ‖toUnitAddTorus σ (P j) θ‖₊ : ℝ≥0) : ℝ)| ^ p) volume := by
  obtain ⟨j₀, hj₀⟩ := hP; let F := torusSupNormMap P
  have hK : 1 ≤ (P j₀).support.card :=
    Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (support_nonempty.mpr hj₀))
  exact MeasureTheory.integrable_abs_log_pow_of_sublevel volume F.continuous.measurable
    (fun _ ↦ NNReal.coe_nonneg _)
    (fun θ ↦ (le_abs_self (F θ)).trans ((F.norm_coe_le_norm θ).trans (le_max_right 1 ‖F‖)))
    (le_max_left 1 ‖F‖) (div_nonneg (zero_le_one.trans (Polynomial.one_le_lawtonConst _))
      (Real.rpow_nonneg (P j₀).supNorm_nonneg _))
    (Polynomial.lawtonExp_pos hK) (sublevel_torusSupNormMap hj₀) p

/-- $L^p$-integrability of the pointwise supremum $\sup_{j \in \iota} \log \lVert P_j \rVert$ on
`UnitAddTorus σ` for a nonempty finite family of nonzero polynomials. -/
theorem integrable_abs_sup'_log_norm_toUnitAddTorus_pow [Nonempty ι] {P : ι → MvPolynomial σ ℂ}
    (hP : ∀ j, P j ≠ 0) (p : ℕ) : Integrable (fun θ : UnitAddTorus σ ↦
      |Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Real.log ‖toUnitAddTorus σ (P j) θ‖)| ^ p)
      volume := by
  refine (integrable_abs_log_sup_norm_toUnitAddTorus_pow ⟨Classical.arbitrary ι, hP _⟩ p).congr ?_
  filter_upwards [ae_eq_sup'_log_norm_toUnitAddTorus hP] with θ hθ; rw [hθ]

/-- $L^p$-integrability of the product $\prod_{j \in \iota} \log \lVert P_j \rVert$ on
`UnitAddTorus σ` when every polynomial `P j` in the finite family is nonzero. -/
theorem integrable_abs_prod_log_norm_toUnitAddTorus_pow {P : ι → MvPolynomial σ ℂ}
    (hP : ∀ j, P j ≠ 0) (p : ℕ) :
    Integrable (fun θ : UnitAddTorus σ ↦ |∏ j : ι, Real.log ‖toUnitAddTorus σ (P j) θ‖| ^ p)
      volume := by
  refine ((integrable_const (1 : ℝ)).add <| integrable_finsetSum Finset.univ fun j _ ↦
      integrable_abs_log_norm_toUnitAddTorus_pow (hP j) (Fintype.card ι * p)).mono'
    ((continuous_abs.measurable.comp (Finset.measurable_prod Finset.univ fun j _ ↦
      Real.measurable_log.comp (toUnitAddTorus σ (P j)).continuous.norm.measurable)).pow_const
      p).aestronglyMeasurable (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p),
    Finset.abs_prod, ← Finset.prod_pow]
  simpa only [Finset.card_univ] using
    prod_pow_le_one_add_sum_pow Finset.univ (fun _ _ ↦ abs_nonneg _) p

/-- Integrability of `∏ j, Real.log ‖toUnitAddTorus σ (P j) θ‖` when `∀ j, P j ≠ 0`. -/
theorem integrable_prod_log_norm_toUnitAddTorus {P : ι → MvPolynomial σ ℂ} (hP : ∀ j, P j ≠ 0) :
    Integrable (fun θ : UnitAddTorus σ ↦ ∏ j : ι, Real.log ‖toUnitAddTorus σ (P j) θ‖) volume := by
  have h1 := integrable_abs_prod_log_norm_toUnitAddTorus_pow hP 1; simp only [pow_one] at h1
  exact h1.mono' (Finset.measurable_prod Finset.univ fun j _ ↦
    Real.measurable_log.comp (toUnitAddTorus σ (P j)).continuous.norm.measurable
    ).aestronglyMeasurable (Filter.Eventually.of_forall fun _ ↦ le_rfl)

/-- Convergence of univariate generalized logarithmic Mahler measures of cleared Kronecker
specializations to `genLogMahlerMeasure P` along `boydHeightFilter σ` when `∃ j₀, P j₀ ≠ 0`. -/
theorem tendsto_genLogMahlerMeasure_clearedKroneckerSubst {P : ι → MvPolynomial σ ℂ}
    (hP : ∃ j₀, P j₀ ≠ 0) : Filter.Tendsto
      (fun r : σ → ℤ ↦ Polynomial.genLogMahlerMeasure (fun j ↦ clearedKroneckerSubst (P j) r))
      (boydHeightFilter σ) (𝓝 (genLogMahlerMeasure P)) := by
  obtain ⟨j₀, hj₀⟩ := hP; let F := torusSupNormMap P
  have hK : 1 ≤ (P j₀).support.card :=
    Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (support_nonempty.mpr hj₀))
  simp_rw [genLogMahlerMeasure_clearedKroneckerSubst, genLogMahlerMeasure_def]
  refine tendsto_integral_log_of_uniform_sublevel F (fun _ ↦ NNReal.coe_nonneg _)
    (div_nonneg (zero_le_one.trans (Polynomial.one_le_lawtonConst _))
      (Real.rpow_nonneg (P j₀).supNorm_nonneg _))
    (Polynomial.lawtonExp_pos hK) (N₀ := (Finset.univ.sup fun i : σ ↦ (P j₀).degreeOf i) + 1)
    (sublevel_torusSupNormMap hj₀) fun r hr y hy ↦ ?_
  exact (measureReal_mono (s₁ := {θ : UnitAddCircle | F (unitAddCircleCurve r θ) ≤ y})
    (s₂ := {θ : UnitAddCircle | ‖toUnitAddTorus σ (P j₀) (unitAddCircleCurve r θ)‖ ≤ y})
    fun θ hθ ↦ (NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun j ↦ ‖toUnitAddTorus σ (P j) (unitAddCircleCurve r θ)‖₊)
      (Finset.mem_univ j₀))).trans hθ).trans
    (sublevel_unitAddCircleCurve hj₀ (degreeOf_lt_boydHeight_of_sup_add_one_le hr) y hy)

/-- Filter-limit convergence of univariate generalized logarithmic Mahler measures of cleared
Kronecker specializations along any family `r` with `boydHeight (r m) → ⊤`. -/
theorem tendsto_genLogMahlerMeasure_clearedKroneckerSubst_of_tendsto {α : Type*}
    {P : ι → MvPolynomial σ ℂ} (hP : ∃ j₀, P j₀ ≠ 0) {l : Filter α} {r : α → σ → ℤ}
    (hr : Filter.Tendsto (fun m ↦ boydHeight (r m)) l (𝓝 ⊤)) : Filter.Tendsto
      (fun m ↦ Polynomial.genLogMahlerMeasure (fun j ↦ clearedKroneckerSubst (P j) (r m)))
      l (𝓝 (genLogMahlerMeasure P)) :=
  (tendsto_genLogMahlerMeasure_clearedKroneckerSubst hP).comp (tendsto_boydHeight_top_iff.mp hr)

/-- Convergence of univariate generalized logarithmic Mahler measures of nonnegative Kronecker
substitutions to `genLogMahlerMeasure P` along `boydHeightNatPosFilter σ`. -/
theorem tendsto_genLogMahlerMeasure_kroneckerSubst {P : ι → MvPolynomial σ ℂ}
    (hP : ∃ j₀, P j₀ ≠ 0) : Filter.Tendsto
      (fun r : σ → ℕ ↦ Polynomial.genLogMahlerMeasure (fun j ↦ kroneckerSubst r (P j)))
      (boydHeightNatPosFilter σ) (𝓝 (genLogMahlerMeasure P)) := by
  simpa only [Function.comp_def, clearedKroneckerSubst_natCast] using
    (tendsto_genLogMahlerMeasure_clearedKroneckerSubst hP).comp tendsto_intCast_boydHeightFilter

/-- Filter-limit convergence of univariate generalized logarithmic Mahler measures of nonnegative
Kronecker substitutions along any family `r : α → σ → ℕ` with Boyd heights diverging to `⊤`. -/
theorem tendsto_genLogMahlerMeasure_kroneckerSubst_of_tendsto {α : Type*}
    {P : ι → MvPolynomial σ ℂ} (hP : ∃ j₀, P j₀ ≠ 0) {l : Filter α} {r : α → σ → ℕ}
    (hr : Filter.Tendsto (fun m ↦ boydHeight (fun i ↦ (r m i : ℤ))) l (𝓝 ⊤)) :
    Filter.Tendsto (fun m ↦ Polynomial.genLogMahlerMeasure (fun j ↦ kroneckerSubst (r m) (P j)))
      l (𝓝 (genLogMahlerMeasure P)) := by
  simpa only [clearedKroneckerSubst_natCast] using
    tendsto_genLogMahlerMeasure_clearedKroneckerSubst_of_tendsto hP hr

private lemma degreeOf_family_lt_boydHeight (P : ι → MvPolynomial σ ℂ) {r : σ → ℤ}
    (hr : (((Finset.univ.sup fun j : ι ↦ Finset.univ.sup fun i : σ ↦ (P j).degreeOf i) + 1 : ℕ) :
      ℕ∞) ≤ boydHeight r) (j : ι) (i : σ) : ((P j).degreeOf i : ℕ∞) < boydHeight r :=
  (Nat.cast_lt.mpr (Nat.lt_succ_of_le
    ((Finset.le_sup (f := fun l : σ ↦ (P j).degreeOf l) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun k : ι ↦ Finset.univ.sup fun l : σ ↦ (P k).degreeOf l)
        (Finset.mem_univ j))))).trans_le hr

/-- Pointwise `Finset.sup'` circle-to-torus integral convergence when `∀ j, P j ≠ 0`. -/
theorem tendsto_integral_sup'_log_norm_unitAddCircleCurve [Nonempty ι] {P : ι → MvPolynomial σ ℂ}
    (hP : ∀ j, P j ≠ 0) : Filter.Tendsto
      (fun r : σ → ℤ ↦ ∫ θ : UnitAddCircle, Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ Real.log ‖toUnitAddTorus σ (P j) (unitAddCircleCurve r θ)‖))
      (boydHeightFilter σ) (𝓝 (∫ θ : UnitAddTorus σ, Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ Real.log ‖toUnitAddTorus σ (P j) θ‖))) := by
  rw [← genLogMahlerMeasure_eq_integral_sup'_log hP]
  refine (tendsto_genLogMahlerMeasure_clearedKroneckerSubst
    ⟨Classical.arbitrary ι, hP _⟩).congr' ?_
  let N₀ : ℕ := (Finset.univ.sup fun j : ι ↦ Finset.univ.sup fun i : σ ↦ (P j).degreeOf i) + 1
  filter_upwards [(hasAntitoneBasis_boydHeightFilter σ).mem_of_mem (i := N₀) trivial] with r hr
  have hne (j : ι) : clearedKroneckerSubst (P j) r ≠ 0 :=
    clearedKroneckerSubst_ne_zero (degreeOf_family_lt_boydHeight P hr j) (hP j)
  rw [Polynomial.genLogMahlerMeasure_eq_integral_sup'_log hne]
  simp_rw [norm_eval_fourier_clearedKroneckerSubst]

/-- Convergence of circle integrals of $\prod_{j \in \iota} \log \lVert P_j \rVert$ along
`unitAddCircleCurve r` to `prodLogMahlerMeasure P` along `boydHeightFilter σ` for nonzero `P`. -/
theorem tendsto_integral_prod_log_norm_unitAddCircleCurve {P : ι → MvPolynomial σ ℂ}
    (hP : ∀ j, P j ≠ 0) : Filter.Tendsto
      (fun r : σ → ℤ ↦
        ∫ θ : UnitAddCircle, ∏ j : ι, Real.log ‖toUnitAddTorus σ (P j) (unitAddCircleCurve r θ)‖)
      (boydHeightFilter σ) (𝓝 (prodLogMahlerMeasure P)) := by
  have hK (j : ι) : 1 ≤ (P j).support.card :=
    Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (support_nonempty.mpr (hP j)))
  rw [prodLogMahlerMeasure_def]
  exact tendsto_integral_prod_log_of_uniform_sublevel
    (fun j ↦ ⟨fun θ ↦ ‖toUnitAddTorus σ (P j) θ‖, (toUnitAddTorus σ (P j)).continuous.norm⟩)
    (fun j θ ↦ norm_nonneg (toUnitAddTorus σ (P j) θ))
    (fun j ↦ div_nonneg (zero_le_one.trans (Polynomial.one_le_lawtonConst _))
      (Real.rpow_nonneg (P j).supNorm_nonneg _))
    (fun j ↦ Polynomial.lawtonExp_pos (hK j))
    (N₀ := (Finset.univ.sup fun j : ι ↦ Finset.univ.sup fun i : σ ↦ (P j).degreeOf i) + 1)
    (fun j ↦ sublevel_toUnitAddTorus (hK j) (hP j) le_rfl)
    fun r hr j ↦ sublevel_unitAddCircleCurve (hP j) (degreeOf_family_lt_boydHeight P hr j)

/-- Convergence of univariate multiple higher Mahler measures of cleared Kronecker specializations
to `prodLogMahlerMeasure P` along `boydHeightFilter σ` when `∀ j, P j ≠ 0`. -/
theorem tendsto_prodLogMahlerMeasure_clearedKroneckerSubst {P : ι → MvPolynomial σ ℂ}
    (hP : ∀ j, P j ≠ 0) : Filter.Tendsto
      (fun r : σ → ℤ ↦ Polynomial.prodLogMahlerMeasure (fun j ↦ clearedKroneckerSubst (P j) r))
      (boydHeightFilter σ) (𝓝 (prodLogMahlerMeasure P)) := by
  simp_rw [prodLogMahlerMeasure_clearedKroneckerSubst]
  exact tendsto_integral_prod_log_norm_unitAddCircleCurve hP

/-- Filter-limit convergence of univariate multiple higher Mahler measures of cleared Kronecker
specializations along any family `r` with `boydHeight (r m) → ⊤` when `∀ j, P j ≠ 0`. -/
theorem tendsto_prodLogMahlerMeasure_clearedKroneckerSubst_of_tendsto {α : Type*}
    {P : ι → MvPolynomial σ ℂ} (hP : ∀ j, P j ≠ 0) {l : Filter α} {r : α → σ → ℤ}
    (hr : Filter.Tendsto (fun m ↦ boydHeight (r m)) l (𝓝 ⊤)) : Filter.Tendsto
      (fun m ↦ Polynomial.prodLogMahlerMeasure (fun j ↦ clearedKroneckerSubst (P j) (r m)))
      l (𝓝 (prodLogMahlerMeasure P)) :=
  (tendsto_prodLogMahlerMeasure_clearedKroneckerSubst hP).comp (tendsto_boydHeight_top_iff.mp hr)

/-- Convergence of univariate multiple higher Mahler measures of nonnegative Kronecker
substitutions to `prodLogMahlerMeasure P` along `boydHeightNatPosFilter σ` when `∀ j, P j ≠ 0`. -/
theorem tendsto_prodLogMahlerMeasure_kroneckerSubst {P : ι → MvPolynomial σ ℂ}
    (hP : ∀ j, P j ≠ 0) : Filter.Tendsto
      (fun r : σ → ℕ ↦ Polynomial.prodLogMahlerMeasure (fun j ↦ kroneckerSubst r (P j)))
      (boydHeightNatPosFilter σ) (𝓝 (prodLogMahlerMeasure P)) := by
  simpa only [Function.comp_def, clearedKroneckerSubst_natCast] using
    (tendsto_prodLogMahlerMeasure_clearedKroneckerSubst hP).comp tendsto_intCast_boydHeightFilter

/-- Filter-limit convergence of univariate multiple higher Mahler measures of nonnegative Kronecker
substitutions along any family `r : α → σ → ℕ` whose lattice Boyd heights diverge to `⊤`. -/
theorem tendsto_prodLogMahlerMeasure_kroneckerSubst_of_tendsto {α : Type*}
    {P : ι → MvPolynomial σ ℂ} (hP : ∀ j, P j ≠ 0) {l : Filter α} {r : α → σ → ℕ}
    (hr : Filter.Tendsto (fun m ↦ boydHeight (fun i ↦ (r m i : ℤ))) l (𝓝 ⊤)) :
    Filter.Tendsto (fun m ↦ Polynomial.prodLogMahlerMeasure (fun j ↦ kroneckerSubst (r m) (P j)))
      l (𝓝 (prodLogMahlerMeasure P)) := by
  simpa only [clearedKroneckerSubst_natCast] using
    tendsto_prodLogMahlerMeasure_clearedKroneckerSubst_of_tendsto hP hr
end FiniteFamily
end IssaLalin

/-! ### Sharpness of the divergence condition $\beta(r_k) \to \top$ -/

section Sharpness
/-- Every diagonal exponent vector `![k, k] : Fin 2 → ℕ` has lattice Boyd height `1`. -/
theorem boydHeight_pair_self (k : ℕ) :
    boydHeight (fun i : Fin 2 ↦ ((![k, k] i : ℕ) : ℤ)) = 1 := by
  refine le_antisymm ?_ (one_le_boydHeight _)
  let v : Fin 2 → ℤ := ![1, -1]
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congr_fun h 0
  have hdot : ∑ i : Fin 2, v i * ((![k, k] i : ℕ) : ℤ) = 0 := by rw [Fin.sum_univ_two]; simp [v]
  have hnorm : intVecSupNorm v ≤ 1 := intVecSupNorm_le_iff.mpr fun i ↦ by fin_cases i <;> simp [v]
  exact (boydHeight_le_of_dot_eq_zero hv hdot).trans (Nat.cast_le.mpr hnorm)

/-- Along `r_k = ![k, k]`, `max k k → +∞` while `boydHeight` remains identically `1`. -/
theorem tendsto_max_and_boydHeight_pair_eq_one :
    Filter.Tendsto (fun k : ℕ ↦ max (![k, k] (0 : Fin 2)) (![k, k] 1)) Filter.atTop Filter.atTop ∧
      ∀ k : ℕ, boydHeight (fun i : Fin 2 ↦ ((![k, k] i : ℕ) : ℤ)) = 1 :=
  ⟨Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by simpa using ha⟩, boydHeight_pair_self⟩

private lemma logMahlerMeasure_C_mul_X_zero_sub_X_one {a : ℂ} (ha : 1 ≤ ‖a‖) :
    (C a * X 0 - X 1 : MvPolynomial (Fin 2) ℂ).logMahlerMeasure = Real.log ‖a‖ := by
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le ha).ne'
  have hP_ne : (C a * X 0 - X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 := fun h ↦ by
    have hev := congr_arg (eval ![0, 1]) h; simp at hev
  rw [logMahlerMeasure_eq_integral_finSuccEquiv hP_ne]
  have hslice (θ' : UnitAddTorus (Fin 1)) :
      (Polynomial.map (eval fun j : Fin 1 ↦ AddCircle.fourier 1 (θ' j))
        (finSuccEquiv ℂ 1 (C a * X 0 - X 1 : MvPolynomial (Fin 2) ℂ))).logMahlerMeasure =
        Real.log ‖a‖ := by
    have h1_succ : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    have hCa : finSuccEquiv ℂ 1 (C a : MvPolynomial (Fin 2) ℂ) = Polynomial.C (C a) := by
      change (finSuccEquiv ℂ 1) ((algebraMap ℂ _) a) = _; rw [AlgEquiv.commutes]; rfl
    rw [h1_succ, map_sub, map_mul, finSuccEquiv_X_zero, finSuccEquiv_X_succ, hCa,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C,
      eval_C, eval_X, sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.logMahlerMeasure_C_mul_X_add_C
      ha_ne, norm_mul, norm_neg, AddCircle.fourier_apply, Circle.norm_coe, mul_one, norm_inv]
    have hpos : Real.posLog ‖a‖⁻¹ = 0 := by
      change max 0 (Real.log ‖a‖⁻¹) = 0
      rw [Real.log_inv, max_eq_left (neg_nonpos.mpr (Real.log_nonneg ha))]
    rw [hpos, add_zero]
  simp_rw [hslice]; simp

/-- The bivariate linear polynomial `X 0 - X 1` has logarithmic Mahler measure `0`. -/
theorem logMahlerMeasure_X_zero_sub_X_one :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℂ).logMahlerMeasure = 0 := by
  simpa using logMahlerMeasure_C_mul_X_zero_sub_X_one (a := 1) (by simp)

/-- The bivariate linear polynomial `X 0 - X 1` has exponential Mahler measure `1`. -/
theorem mahlerMeasure_X_zero_sub_X_one :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℂ).mahlerMeasure = 1 := by
  have hP_ne : (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 := fun h ↦ by
    have hev := congr_arg (eval ![0, 1]) h; simp at hev
  rw [mahlerMeasure_eq_exp_logMahlerMeasure hP_ne, logMahlerMeasure_X_zero_sub_X_one, Real.exp_zero]

/-- Diagonal Kronecker specialization `kroneckerSubst ![k, k] (X 0 - X 1)` vanishes identically. -/
theorem kroneckerSubst_pair_self_X_zero_sub_X_one (k : ℕ) :
    kroneckerSubst ![k, k] (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) = 0 := by simp

/-- Along `r_k = ![k, k]`, `kroneckerSubst ![k, k] (X 0 - X 1)` has Mahler measure `0 ≠ 1`. -/
theorem mahlerMeasure_kroneckerSubst_pair_self_X_zero_sub_X_one (k : ℕ) :
    (kroneckerSubst ![k, k] (X 0 - X 1 : MvPolynomial (Fin 2) ℂ)).mahlerMeasure = 0 ∧
      (kroneckerSubst ![k, k] (X 0 - X 1 : MvPolynomial (Fin 2) ℂ)).mahlerMeasure ≠
        (X 0 - X 1 : MvPolynomial (Fin 2) ℂ).mahlerMeasure := by
  rw [kroneckerSubst_pair_self_X_zero_sub_X_one, mahlerMeasure_X_zero_sub_X_one]
  simp

/-- Diagonal Kronecker specialization `kroneckerSubst ![k, k] (2 * X 0 - X 1)` equals `X ^ k`. -/
theorem kroneckerSubst_pair_self_two_mul_X_zero_sub_X_one (k : ℕ) :
    kroneckerSubst ![k, k] (2 * X 0 - X 1 : MvPolynomial (Fin 2) ℂ) = Polynomial.X ^ k := by
  rw [map_sub, map_mul, map_ofNat, kroneckerSubst_X, kroneckerSubst_X]; simp [two_mul]

/-- Every diagonal specialization `kroneckerSubst ![k, k] (2 * X 0 - X 1) = X ^ k` has logarithmic
Mahler measure `0`. -/
theorem logMahlerMeasure_kroneckerSubst_pair_self_two_mul_X_zero_sub_X_one
    (k : ℕ) :
    (kroneckerSubst ![k, k] (2 * X 0 - X 1 : MvPolynomial (Fin 2) ℂ)).logMahlerMeasure = 0 := by
  rw [kroneckerSubst_pair_self_two_mul_X_zero_sub_X_one, ← Polynomial.monomial_one_right_eq_X_pow,
    Polynomial.logMahlerMeasure_monomial, norm_one, Real.log_one]

/-- Every diagonal specialization `kroneckerSubst ![k, k] (2 * X 0 - X 1) = X ^ k` has exponential
Mahler measure `1`. -/
theorem mahlerMeasure_kroneckerSubst_pair_self_two_mul_X_zero_sub_X_one (k : ℕ) :
    (kroneckerSubst ![k, k] (2 * X 0 - X 1 : MvPolynomial (Fin 2) ℂ)).mahlerMeasure = 1 := by
  have hne : (Polynomial.X ^ k : Polynomial ℂ) ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
  have hlog := logMahlerMeasure_kroneckerSubst_pair_self_two_mul_X_zero_sub_X_one k
  rw [kroneckerSubst_pair_self_two_mul_X_zero_sub_X_one] at hlog ⊢
  rw [← Real.exp_log (Polynomial.mahlerMeasure_pos_of_ne_zero hne),
    ← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, hlog, Real.exp_zero]

/-- The bivariate linear polynomial `2 * X 0 - X 1` has logarithmic Mahler measure `Real.log 2`. -/
theorem logMahlerMeasure_two_mul_X_zero_sub_X_one :
    (2 * X 0 - X 1 : MvPolynomial (Fin 2) ℂ).logMahlerMeasure = Real.log 2 := by
  rw [← map_ofNat C 2, logMahlerMeasure_C_mul_X_zero_sub_X_one (by norm_num)]; norm_num

/-- The bivariate linear polynomial `2 * X 0 - X 1` has exponential Mahler measure `2`. -/
theorem mahlerMeasure_two_mul_X_zero_sub_X_one :
    (2 * X 0 - X 1 : MvPolynomial (Fin 2) ℂ).mahlerMeasure = 2 := by
  have hQ_ne : (2 * X 0 - X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 := fun h ↦ by
    have hev := congr_arg (eval ![0, 1]) h; simp at hev
  rw [mahlerMeasure_eq_exp_logMahlerMeasure hQ_ne, logMahlerMeasure_two_mul_X_zero_sub_X_one,
    Real.exp_log two_pos]
end Sharpness
end MvPolynomial
end
