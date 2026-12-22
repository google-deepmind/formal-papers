module

public import PaperLib.Analysis.Toeplitz.Circulant
public import PaperLib.Analysis.Toeplitz.Distribution
public import PaperLib.Analysis.Toeplitz.Matrix
public import PaperLib.Analysis.Toeplitz.TorusFourier

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# The Multilevel Szegő Distribution Theorem

This module proves complex and real-valued $L^1$ trigonometric polynomial approximation on
`MeasureTheory.symmPiBox k` (`[-π, π]^k`), together with the generalized multilevel Szegő
singular-value and eigenvalue distribution theorems for `Matrix.multilevelToeplitz n f`.

## Main declarations

* **$L^1$ trigonometric approximation (`MeasureTheory`)**:
  `MeasureTheory.exists_trigPoly_tendsto_L1` and
  `MeasureTheory.exists_trigPoly_realValued_tendsto_L1`.
* **Multilevel Szegő theorems (`Matrix`)**:
  `Matrix.hasSymbolSingularValueDist_multilevelToeplitz_of_isTrigPolyDeg`,
  `Matrix.hasSymbolEigenvalueDist_multilevelToeplitz_of_isTrigPolyDeg`,
  `Matrix.hasSymbolSingularValueDist_multilevelToeplitz`, and
  `Matrix.hasSymbolEigenvalueDist_multilevelToeplitz`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix

/-! ### 1. Complex $L^1$ and Real-Valued Trigonometric Polynomial Approximation -/

namespace MeasureTheory

section GeneralTrigApprox

private noncomputable def torusLiftGeneral {k : ℕ} (f : (Fin k → ℝ) → ℂ)
    (z : UnitAddTorus (Fin k)) : ℂ :=
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  f (fun i ↦ 2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (z i) : ℝ))

private lemma torusLiftGeneral_comp_ae_eq {k : ℕ} (f : (Fin k → ℝ) → ℂ) :
    (fun θ ↦ torusLiftGeneral f (boxToUnitAddTorus k θ)) =ᵐ[volume.restrict (symmPiBox k)] f := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  rw [Measure.restrict_congr_set (symmPiBox_ae_eq_torusIocBox k)]
  refine (ae_restrict_mem (measurableSet_torusIocBox k)).mono fun θ hθ ↦ ?_
  dsimp only [torusLiftGeneral, boxToUnitAddTorus_apply]; congr 1; ext i
  have hmem := (mem_torusIocBox_iff.mp hθ) i
  have hdiv : θ i / (2 * Real.pi) ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    ⟨(lt_div_iff₀ Real.two_pi_pos).mpr (by linarith [hmem.1]),
     (div_le_iff₀ Real.two_pi_pos).mpr (by linarith [hmem.2])⟩
  rw [AddCircle.equivIoc_coe_of_mem hdiv]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'; field_simp

private lemma exists_mFourier_L1_approx_general {k : ℕ} {H : UnitAddTorus (Fin k) → ℂ}
    (hH_int : Integrable H volume) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Finset (Fin k → ℤ)) (c : (Fin k → ℤ) → ℂ),
      ∫ z : UnitAddTorus (Fin k), ‖H z - ∑ j ∈ F, c j * UnitAddTorus.mFourier j z‖ < ε := by
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨_, ⟨f₀, rfl⟩, hf₀_dist⟩ := Metric.mem_closure_iff.mp
    ((ContinuousMap.toLp_denseRange ℂ (volume : Measure (UnitAddTorus (Fin k)))
      ℂ ENNReal.one_ne_top) (hH_int.toL1 H)) (ε / 2) hhalf
  have hf₀_int : Integrable (fun z ↦ f₀ z) volume :=
    f₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdist1 : ∫ z : UnitAddTorus (Fin k), ‖H z - f₀ z‖ < ε / 2 := by
    have hcoe_f0 : ⇑(ContinuousMap.toLp (E := ℂ) (p := 1) volume ℂ f₀) =ᵐ[volume] f₀ :=
      ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (𝕜 := ℂ) volume f₀
    have hae : ⇑(hH_int.toL1 H - ContinuousMap.toLp 1 volume ℂ f₀) =ᵐ[volume]
        fun z ↦ H z - f₀ z := by
      filter_upwards [Lp.coeFn_sub (hH_int.toL1 H) (ContinuousMap.toLp 1 volume ℂ f₀),
        hH_int.coeFn_toL1, hcoe_f0] with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [dist_eq_norm, L1.norm_eq_integral_norm] at hf₀_dist
    have hint_eq : ∫ z : UnitAddTorus (Fin k),
        ‖⇑(hH_int.toL1 H - ContinuousMap.toLp 1 volume ℂ f₀) z‖ =
        ∫ z : UnitAddTorus (Fin k), ‖H z - f₀ z‖ :=
      integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
    rwa [hint_eq] at hf₀_dist
  have hdense_span := Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (UnitAddTorus.span_mFourier_closure_eq_top (d := Fin k))
  obtain ⟨u, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.mp (hdense_span f₀) (ε / 2) hhalf
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hu_mem
  obtain ⟨g, rfl⟩ := hu_mem
  let q : C(UnitAddTorus (Fin k), ℂ) := g.sum fun j a ↦ a • UnitAddTorus.mFourier j
  have hq_int : Integrable (fun z ↦ q z) volume :=
    q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq_unif (z : UnitAddTorus (Fin k)) : ‖f₀ z - q z‖ < ε / 2 :=
    (ContinuousMap.norm_coe_le_norm (f₀ - q) z).trans_lt (by simpa [q, dist_eq_norm] using hu_dist)
  have hdist2 : ∫ z : UnitAddTorus (Fin k), ‖f₀ z - q z‖ ≤ ε / 2 := by
    calc ∫ z : UnitAddTorus (Fin k), ‖f₀ z - q z‖
        ≤ ∫ _ : UnitAddTorus (Fin k), ε / 2 :=
          integral_mono (hf₀_int.sub hq_int).norm (integrable_const (ε / 2))
            fun z ↦ (hq_unif z).le
      _ = ε / 2 := by simp
  have htri : ∫ z : UnitAddTorus (Fin k), ‖H z - q z‖ ≤
      (∫ z : UnitAddTorus (Fin k), ‖H z - f₀ z‖) +
        ∫ z : UnitAddTorus (Fin k), ‖f₀ z - q z‖ := by
    calc ∫ z : UnitAddTorus (Fin k), ‖H z - q z‖
        ≤ ∫ z : UnitAddTorus (Fin k), (‖H z - f₀ z‖ + ‖f₀ z - q z‖) :=
          integral_mono (hH_int.sub hq_int).norm
            ((hH_int.sub hf₀_int).norm.add (hf₀_int.sub hq_int).norm)
            fun z ↦ norm_sub_le_norm_sub_add_norm_sub (H z) (f₀ z) (q z)
      _ = (∫ z : UnitAddTorus (Fin k), ‖H z - f₀ z‖) +
            ∫ z : UnitAddTorus (Fin k), ‖f₀ z - q z‖ :=
          integral_add (hH_int.sub hf₀_int).norm (hf₀_int.sub hq_int).norm
  refine ⟨g.support, fun j ↦ g j, ?_⟩
  have hq_pt (z : UnitAddTorus (Fin k)) :
      ∑ j ∈ g.support, (fun j ↦ g j) j * UnitAddTorus.mFourier j z = q z := by
    simp [q, Finsupp.sum]
  simp_rw [hq_pt]; linarith

private lemma mFourier_boxToUnitAddTorus_general {k : ℕ} (j : Fin k → ℤ) (θ : Fin k → ℝ) :
    UnitAddTorus.mFourier j (boxToUnitAddTorus k θ) =
      Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i) := by
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [boxToUnitAddTorus_apply, AddCircle.fourier_coe_apply]; congr 1
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast; field_simp

/-- Every complex-valued integrable function on `MeasureTheory.symmPiBox k` can be approximated in
$L^1(\mathrm{symmPiBox}\ k)$ by multivariate trigonometric polynomials. -/
theorem exists_trigPoly_tendsto_L1 {k : ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (symmPiBox k) volume) :
    ∃ (r : ℕ → Fin k → ℕ) (p : ℕ → (Fin k → ℝ) → ℂ),
      (∀ m, IsTrigPolyDeg (r m) (p m)) ∧
      Tendsto (fun m ↦ ∫ θ in symmPiBox k, ‖f θ - p m θ‖) atTop (𝓝 0) := by
  let H := torusLiftGeneral f
  have hcomp_ae : (fun θ ↦ H (boxToUnitAddTorus k θ)) =ᵐ[volume.restrict (symmPiBox k)] f :=
    torusLiftGeneral_comp_ae_eq f
  have hH_int : Integrable H volume :=
    (integrableOn_symmPiBox_comp_boxToUnitAddTorus_iff H).mp (hf.congr_fun_ae hcomp_ae.symm)
  have happrox : ∀ m : ℕ, ∃ (F : Finset (Fin k → ℤ)) (c : (Fin k → ℤ) → ℂ),
      ∫ z : UnitAddTorus (Fin k),
        ‖H z - ∑ j ∈ F, c j * UnitAddTorus.mFourier j z‖ < 1 / ((m : ℝ) + 1) :=
    fun m ↦ exists_mFourier_L1_approx_general hH_int (1 / ((m : ℝ) + 1)) (by positivity)
  choose F c hF using happrox
  let r : ℕ → Fin k → ℕ := fun m i ↦ (F m).sup fun j ↦ (j i).natAbs
  let c' : ℕ → (Fin k → ℤ) → ℂ := fun m j ↦ if j ∈ F m then c m j else 0
  let p : ℕ → (Fin k → ℝ) → ℂ := fun m θ ↦
    ∑ j ∈ boxFreqSet (r m), c' m j * Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)
  refine ⟨r, p, fun m ↦ ⟨c' m, fun _ ↦ rfl⟩, ?_⟩
  have htend : Tendsto (fun m : ℕ ↦ (2 * Real.pi) ^ k * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((2 * Real.pi) ^ k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
  have hsub : F m ⊆ boxFreqSet (r m) := fun j hj ↦ mem_boxFreqSet_iff.mpr fun i ↦ by
    have hle : ((j i).natAbs : ℤ) ≤ (r m i : ℤ) :=
      Int.ofNat_le.mpr (@Finset.le_sup _ _ _ _ (F m) (fun j ↦ (j i).natAbs) j hj)
    exact abs_le.mp ((Int.natCast_natAbs (j i)).symm ▸ hle)
  let pTilde : UnitAddTorus (Fin k) → ℂ :=
    fun z ↦ ∑ j ∈ F m, c m j * UnitAddTorus.mFourier j z
  have hp_comp (θ : Fin k → ℝ) : p m θ = pTilde (boxToUnitAddTorus k θ) := by
    simp only [p, pTilde, c', ite_mul, zero_mul, ← Finset.sum_filter]
    have hfilt : (boxFreqSet (r m)).filter (· ∈ F m) = F m := by
      ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hj ↦ hsub hj
    rw [hfilt]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mFourier_boxToUnitAddTorus_general]
  have hae : (fun θ ↦ ‖f θ - p m θ‖) =ᵐ[volume.restrict (symmPiBox k)]
      fun θ ↦ ‖H (boxToUnitAddTorus k θ) - pTilde (boxToUnitAddTorus k θ)‖ :=
    hcomp_ae.mono fun θ hθ ↦ by dsimp only at hθ ⊢; rw [hθ, hp_comp θ]
  rw [integral_congr_ae hae,
    integral_symmPiBox_comp_boxToUnitAddTorus (fun z ↦ ‖H z - pTilde z‖), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hF m).le (by positivity)

/-- Every real-valued integrable function on `MeasureTheory.symmPiBox k` can be approximated in
$L^1(\mathrm{symmPiBox}\ k)$ by real-valued multivariate trigonometric polynomials. -/
theorem exists_trigPoly_realValued_tendsto_L1 {k : ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (symmPiBox k) volume)
    (hf_real : ∀ θ ∈ symmPiBox k, (f θ).im = 0) :
    ∃ (r : ℕ → Fin k → ℕ) (p : ℕ → (Fin k → ℝ) → ℂ),
      (∀ m, IsTrigPolyDeg (r m) (p m) ∧ ∀ θ : Fin k → ℝ, (p m θ).im = 0) ∧
      Tendsto (fun m ↦ ∫ θ in symmPiBox k, ‖f θ - p m θ‖) atTop (𝓝 0) := by
  obtain ⟨r, q, hq_poly, hq_tendsto⟩ := exists_trigPoly_tendsto_L1 hf
  choose c hc using fun m ↦ hq_poly m
  let d : ℕ → (Fin k → ℤ) → ℂ := fun m j ↦ (1 / 2 : ℂ) * (c m j + star (c m (-j)))
  let p : ℕ → (Fin k → ℝ) → ℂ := fun m θ ↦
    ∑ j ∈ boxFreqSet (r m), d m j * Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)
  have hp_eq (m : ℕ) (θ : Fin k → ℝ) : p m θ = (((q m θ).re : ℝ) : ℂ) := by
    have hq_conj : star (q m θ) =
        ∑ j ∈ boxFreqSet (r m),
          star (c m (-j)) * Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i) := by
      rw [hc m θ, star_sum]
      have hbij : ∑ x ∈ boxFreqSet (r m),
          star (c m (-x) * Complex.exp (Complex.I * ∑ i : Fin k, ((-x) i : ℂ) * θ i)) =
          ∑ j ∈ boxFreqSet (r m),
            star (c m j * Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)) := by
        refine Finset.sum_nbij' (fun x ↦ -x) (fun x ↦ -x) ?_ ?_ (fun _ _ ↦ neg_neg _)
          (fun _ _ ↦ neg_neg _) (fun _ _ ↦ rfl)
        · intro x hx
          rw [mem_boxFreqSet_iff] at hx ⊢
          intro i; have hxi := hx i; simp only [Pi.neg_apply]; omega
        · intro x hx
          rw [mem_boxFreqSet_iff] at hx ⊢
          intro i; have hxi := hx i; simp only [Pi.neg_apply]; omega
      rw [← hbij]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul']
      congr 1
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [Pi.neg_apply, Int.cast_neg, map_mul, Complex.conj_I, map_sum,
        Complex.conj_ofReal, map_intCast, map_neg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum : p m θ = (1 / 2 : ℂ) * (q m θ + star (q m θ)) := by
      have hrhs : (1 / 2 : ℂ) * (q m θ + star (q m θ)) = p m θ := by
        rw [hq_conj, hc m θ, ← Finset.sum_add_distrib, Finset.mul_sum]
        dsimp only [p, d]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      exact hrhs.symm
    rw [hsum]
    apply Complex.ext
    · simp only [one_div, Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
        div_self_mul_self', Complex.add_re, Complex.star_def, Complex.conj_re, Complex.inv_im,
        Complex.im_ofNat, neg_zero, zero_div, Complex.add_im, Complex.conj_im, add_neg_cancel,
        mul_zero, sub_zero, Complex.ofReal_re]
      ring
    · simp [Complex.add_im]
  refine ⟨r, p, fun m ↦ ⟨⟨d m, fun _ ↦ rfl⟩, fun θ ↦ by simp [hp_eq]⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq_tendsto
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
  have hpt : ∀ θ ∈ symmPiBox k, ‖f θ - p m θ‖ ≤ ‖f θ - q m θ‖ := fun θ hθ ↦ by
    rw [hp_eq m θ]
    have hfθ : f θ = ((f θ).re : ℂ) := Complex.ext rfl (by simp [hf_real θ hθ])
    have hdiff : f θ - ((q m θ).re : ℂ) = (((f θ - q m θ).re : ℝ) : ℂ) := by
      conv_lhs => rw [hfθ]
      simp [Complex.sub_re]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have hp_int : IntegrableOn (p m) (symmPiBox k) volume :=
    (IsTrigPolyDeg.continuous ⟨d m, fun _ ↦ rfl⟩).continuousOn.integrableOn_compact
      (isCompact_symmPiBox k)
  have hq_int : IntegrableOn (q m) (symmPiBox k) volume := (hq_poly m).integrableOn_symmPiBox
  exact setIntegral_mono_on (hf.sub hp_int).norm (hf.sub hq_int).norm
    (measurableSet_symmPiBox k) hpt

end GeneralTrigApprox

end MeasureTheory

/-! ### 2. Multilevel Szegő Theorems -/

namespace Matrix

section Szego

private lemma hasSymbolEigenvalueDist_multilevelCirculant {k : ℕ} {r : Fin k → ℕ}
    {f : (Fin k → ℝ) → ℂ} (hf : IsTrigPolyDeg r f) :
    HasSymbolEigenvalueDist (multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun n ↦ multilevelCirculant n r f) (symmPiBox k) f := by
  intro F hFc hFs
  have hev_pos : ∀ᶠ n in multiIndexAtTop k, ∀ i : Fin k, 0 < n i :=
    eventually_multiIndexAtTop_iff.mpr ⟨1, fun n hn i ↦ lt_of_lt_of_le Nat.zero_lt_one (hn i)⟩
  have hchar_eq : ∀ᶠ n in multiIndexAtTop k,
      (∏ i, n i : ℂ)⁻¹ * ((multilevelCirculant n r f).charpoly.roots.map F).sum =
        (∏ i, n i : ℂ)⁻¹ *
          ∑ a : ∀ i : Fin k, Fin (n i), F (f (MeasureTheory.torusGridPt n a)) := by
    filter_upwards [hev_pos] with n hn
    congr 1
    let U := kronUnitaryDFT n
    let D : Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ :=
      Matrix.diagonal (fun x ↦ f (MeasureTheory.torusGridPt n ((multiIdxEquivFin n).symm x)))
    have hconj := conjTranspose_kronUnitaryDFT_mul_multilevelCirculant_mul_kronUnitaryDFT hn hf
    have hchar : (multilevelCirculant n r f).charpoly = D.charpoly := by
      have hU : U * Uᴴ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using
          Unitary.mul_star_self_of_mem (kronUnitaryDFT_mem_unitaryGroup hn)
      calc (multilevelCirculant n r f).charpoly
          = (1 * multilevelCirculant n r f).charpoly := by rw [Matrix.one_mul]
        _ = (U * (Uᴴ * multilevelCirculant n r f)).charpoly := by
            rw [← hU, Matrix.mul_assoc]
        _ = (Uᴴ * multilevelCirculant n r f * U).charpoly :=
            Matrix.charpoly_mul_comm _ _
        _ = D.charpoly := by exact congrArg Matrix.charpoly hconj
    rw [hchar, Matrix.charpoly_diagonal]
    have hne0 : (∏ x : Fin (∏ i, n i),
        (Polynomial.X -
          Polynomial.C (f (MeasureTheory.torusGridPt n ((multiIdxEquivFin n).symm x))))) ≠
        0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_prod _ Finset.univ hne0]
    have hbind (g : Fin (∏ i, n i) → ℂ) :
        ((Finset.univ : Finset (Fin (∏ i, n i))).val.bind fun x ↦ {g x}) =
          (Finset.univ : Finset (Fin (∏ i, n i))).val.map g := by
      induction (Finset.univ : Finset (Fin (∏ i, n i))).val using Multiset.induction_on with
      | empty => simp
      | cons a s ih => rw [Multiset.cons_bind, Multiset.map_cons, ih, Multiset.singleton_add]
    simp only [Polynomial.roots_X_sub_C, hbind, Multiset.map_map, Function.comp_def,
      ← Finset.sum_eq_multiset_sum]
    exact ((multiIdxEquivFin n).sum_comp fun x ↦
      F (f (MeasureTheory.torusGridPt n ((multiIdxEquivFin n).symm x)))).symm.trans
      (Finset.sum_congr rfl fun a _ ↦ by simp)
  have hlim : Tendsto
      (fun n : Fin k → ℕ ↦
        (∏ i, n i : ℂ)⁻¹ *
          ∑ a : ∀ i : Fin k, Fin (n i), F (f (MeasureTheory.torusGridPt n a)))
      (multiIndexAtTop k)
      (𝓝 (((2 * Real.pi) ^ k : ℂ)⁻¹ * ∫ θ in posPiBox k, F (f θ))) :=
    MeasureTheory.tendsto_avg_torusGridPt_posPiBox (hFc.comp hf.continuous)
  have hper_Ff : IsPeriodPi2 (fun θ ↦ F (f θ)) := fun θ m ↦ by
    dsimp only; rw [hf.isPeriodPi2 θ m]
  have hsym_eq : ((2 * Real.pi) ^ k : ℂ)⁻¹ * ∫ θ in posPiBox k, F (f θ) =
      symbolIntegralFunctional (symmPiBox k) f F := by
    rw [integral_posPiBox_eq_symmPiBox hper_Ff, symbolIntegralFunctional_apply,
      volume_real_symmPiBox]
    push_cast; rfl
  rw [hsym_eq] at hlim
  exact hlim.congr' (hchar_eq.mono fun n h ↦ by simpa using h.symm)

private lemma hasSymbolSingularValueDist_multilevelCirculant {k : ℕ} {r : Fin k → ℕ}
    {f : (Fin k → ℝ) → ℂ} (hf : IsTrigPolyDeg r f) :
    HasSymbolSingularValueDist (multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun n ↦ multilevelCirculant n r f) (symmPiBox k) f := by
  intro F hFc hFs
  have hev_pos : ∀ᶠ n in multiIndexAtTop k, ∀ i : Fin k, 0 < n i :=
    eventually_multiIndexAtTop_iff.mpr ⟨1, fun n hn i ↦ lt_of_lt_of_le Nat.zero_lt_one (hn i)⟩
  have hsv_eq : ∀ᶠ n in multiIndexAtTop k,
      (∏ i, n i : ℂ)⁻¹ *
          ∑ j : Fin (∏ i, n i), F ((multilevelCirculant n r f).toEuclideanLin.singularValues j) =
        (∏ i, n i : ℂ)⁻¹ *
          ∑ a : ∀ i : Fin k, Fin (n i), F ‖f (MeasureTheory.torusGridPt n a)‖ := by
    filter_upwards [hev_pos] with n hn
    congr 1
    let U : unitaryGroup (Fin (∏ i, n i)) ℂ :=
      ⟨kronUnitaryDFT n, kronUnitaryDFT_mem_unitaryGroup hn⟩
    let d : Fin (∏ i, n i) → ℂ :=
      fun x ↦ f (MeasureTheory.torusGridPt n ((multiIdxEquivFin n).symm x))
    have hC : multilevelCirculant n r f =
        (U : Matrix _ _ ℂ) * Matrix.diagonal d * ((star U : unitaryGroup _ ℂ) : Matrix _ _ ℂ) := by
      have hconj := conjTranspose_kronUnitaryDFT_mul_multilevelCirculant_mul_kronUnitaryDFT hn hf
      have h1 : kronUnitaryDFT n * (kronUnitaryDFT n)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Unitary.mul_star_self_of_mem (kronUnitaryDFT_mem_unitaryGroup hn)
      have hU_coe : (U : Matrix _ _ ℂ) = kronUnitaryDFT n := rfl
      have hU_star : ((star U : unitaryGroup _ ℂ) : Matrix _ _ ℂ) = (kronUnitaryDFT n)ᴴ := rfl
      rw [hU_coe, hU_star]
      calc multilevelCirculant n r f
          = (kronUnitaryDFT n * (kronUnitaryDFT n)ᴴ) * multilevelCirculant n r f *
              (kronUnitaryDFT n * (kronUnitaryDFT n)ᴴ) := by
            rw [h1, Matrix.one_mul, Matrix.mul_one]
        _ = kronUnitaryDFT n * ((kronUnitaryDFT n)ᴴ * multilevelCirculant n r f *
              kronUnitaryDFT n) * (kronUnitaryDFT n)ᴴ := by simp only [Matrix.mul_assoc]
        _ = kronUnitaryDFT n * Matrix.diagonal d * (kronUnitaryDFT n)ᴴ := by rw [hconj]
    let π : Equiv.Perm (Fin (∏ i, n i)) := Tuple.sortDesc (fun x ↦ ‖d x‖)
    have hanti : Antitone fun j : Fin (∏ i, n i) ↦ ‖d (π j)‖ :=
      Tuple.antitone_sortDesc (fun x ↦ ‖d x‖)
    have hsv (j : Fin (∏ i, n i)) :
        (multilevelCirculant n r f).toEuclideanLin.singularValues j = ‖d (π j)‖ := by
      conv_lhs => rw [hC]
      rw [singularValues_toEuclideanLin_mul_unitary _ (star U),
        singularValues_toEuclideanLin_unitary_mul _ U]
      simpa only [toEuclideanLin_eq_toLin_orthonormal] using
        Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin (∏ i, n i)) ℂ)
          d π hanti j
    calc ∑ j : Fin (∏ i, n i),
            F ((multilevelCirculant n r f).toEuclideanLin.singularValues j)
        = ∑ j : Fin (∏ i, n i), F ‖d (π j)‖ := Finset.sum_congr rfl fun j _ ↦ by rw [hsv j]
      _ = ∑ x : Fin (∏ i, n i), F ‖d x‖ := Equiv.sum_comp π (fun x ↦ F ‖d x‖)
      _ = ∑ a : ∀ i : Fin k, Fin (n i), F ‖f (MeasureTheory.torusGridPt n a)‖ :=
          ((multiIdxEquivFin n).sum_comp fun x ↦ F ‖d x‖).symm.trans
            (Finset.sum_congr rfl fun a _ ↦ by simp [d])
  have hlim : Tendsto
      (fun n : Fin k → ℕ ↦
        (∏ i, n i : ℂ)⁻¹ *
          ∑ a : ∀ i : Fin k, Fin (n i), F ‖f (MeasureTheory.torusGridPt n a)‖)
      (multiIndexAtTop k)
      (𝓝 (((2 * Real.pi) ^ k : ℂ)⁻¹ * ∫ θ in posPiBox k, F ‖f θ‖)) :=
    MeasureTheory.tendsto_avg_torusGridPt_posPiBox (hFc.comp (continuous_norm.comp hf.continuous))
  have hper_Fnorm : IsPeriodPi2 (fun θ ↦ F ‖f θ‖) := fun θ m ↦ by
    dsimp only; rw [hf.isPeriodPi2 θ m]
  have hsym_eq : ((2 * Real.pi) ^ k : ℂ)⁻¹ * ∫ θ in posPiBox k, F ‖f θ‖ =
      symbolIntegralFunctional (symmPiBox k) (fun θ ↦ ‖f θ‖) F := by
    rw [integral_posPiBox_eq_symmPiBox hper_Fnorm, symbolIntegralFunctional_apply,
      volume_real_symmPiBox]
    push_cast; rfl
  rw [hsym_eq] at hlim
  exact hlim.congr' (hsv_eq.mono fun n h ↦ by simpa using h.symm)

private lemma isApproxClassOfSeq_toeplitz_circulant {k : ℕ} {r : Fin k → ℕ}
    {f : (Fin k → ℝ) → ℂ} (hf : IsTrigPolyDeg r f) :
    IsApproxClassOfSeq (multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun _ n ↦ multilevelCirculant n r f) (fun n ↦ multilevelToeplitz n f) := by
  let S : ℝ := ∑ i : Fin k, (r i : ℝ)
  refine ⟨fun m ↦ 1 / ((m : ℝ) + 1), fun _ ↦ 0,
    tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun m ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * S * ((m : ℝ) + 1))
  refine eventually_multiIndexAtTop_iff.mpr ⟨max M 1, fun n hn ↦ ?_⟩
  have hn_pos : ∀ i, 0 < n i :=
    fun i ↦ lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M 1).trans (hn i))
  refine ⟨multilevelToeplitz n f - multilevelCirculant n r f, 0, by simp, ?_, by simp⟩
  have hrank := rank_multilevelToeplitz_sub_multilevelCirculant_le hn_pos hf
  have hsum_le : ∑ i : Fin k, 2 * (r i : ℝ) / (n i : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
    have hterm_le (i : Fin k) : 2 * (r i : ℝ) / (n i : ℝ) ≤
        2 * (r i : ℝ) / (max M 1 : ℕ) := by
      have hni : (0 : ℝ) < (max M 1 : ℕ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1))
      gcongr; exact Nat.cast_le.mpr (hn i)
    have hsum1 : ∑ i : Fin k, 2 * (r i : ℝ) / (n i : ℝ) ≤ (2 * S) / ((max M 1 : ℕ) : ℝ) := by
      calc ∑ i : Fin k, 2 * (r i : ℝ) / (n i : ℝ)
          ≤ ∑ i : Fin k, 2 * (r i : ℝ) / ((max M 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (2 * S) / ((max M 1 : ℕ) : ℝ) := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
    have hM_le : 2 * S * ((m : ℝ) + 1) ≤ ((max M 1 : ℕ) : ℝ) :=
      hM.le.trans (Nat.cast_le.mpr (le_max_left M 1))
    have hpos_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hpos_max : (0 : ℝ) < ((max M 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1))
    refine hsum1.trans ?_
    rw [div_le_div_iff₀ hpos_max hpos_m]
    linarith
  have hprod_nn : (0 : ℝ) ≤ ∏ i : Fin k, (n i : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  calc ((multilevelToeplitz n f - multilevelCirculant n r f).rank : ℝ)
      ≤ (∑ i : Fin k, 2 * (r i : ℝ) / (n i : ℝ)) * (∏ i, n i : ℝ) := hrank
    _ ≤ (1 / ((m : ℝ) + 1)) * (∏ i, n i : ℝ) :=
        mul_le_mul_of_nonneg_right hsum_le hprod_nn
    _ = (1 / ((m : ℝ) + 1)) * ((∏ i, n i : ℕ) : ℝ) := by push_cast; rfl

/-- **Multilevel Szegő singular-value theorem for trigonometric polynomials**: for any
trigonometric polynomial `f` of degree `r`, `{T_n(f)}_n ~_σ f` over `[-\pi, \pi]^k`. -/
theorem hasSymbolSingularValueDist_multilevelToeplitz_of_isTrigPolyDeg {k : ℕ}
    {r : Fin k → ℕ} {f : (Fin k → ℝ) → ℂ} (hf : IsTrigPolyDeg r f) :
    HasSymbolSingularValueDist (multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun n ↦ multilevelToeplitz n f) (symmPiBox k) f := by
  have hpos_dim : ∀ᶠ n in multiIndexAtTop k, 0 < ∏ i : Fin k, n i :=
    eventually_multiIndexAtTop_iff.mpr
      ⟨1, fun n hn ↦ Finset.prod_pos fun i _ ↦ lt_of_lt_of_le Nat.zero_lt_one (hn i)⟩
  have : IsFiniteMeasure (volume.restrict (symmPiBox k)) :=
    ⟨by simpa using (symmPiBox_pos_ne_top k).2.lt_top⟩
  exact hasSymbolSingularValueDist_of_isApproxClassOfSeq hpos_dim
    (symmPiBox_pos_ne_top k).1 (symmPiBox_pos_ne_top k).2
    hf.continuous.aestronglyMeasurable (fun _ ↦ hf.continuous.aestronglyMeasurable)
    (tendstoInMeasure_of_tendsto_ae (fun _ ↦ hf.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ tendsto_const_nhds))
    (isApproxClassOfSeq_toeplitz_circulant hf)
    fun _ ↦ hasSymbolSingularValueDist_multilevelCirculant hf

/-- **Multilevel Szegő eigenvalue theorem for real-valued trigonometric polynomials**: for any
real-valued trigonometric polynomial `f` of degree `r`, `{T_n(f)}_n ~_λ f` over `[-\pi, \pi]^k`. -/
theorem hasSymbolEigenvalueDist_multilevelToeplitz_of_isTrigPolyDeg {k : ℕ}
    {r : Fin k → ℕ} {f : (Fin k → ℝ) → ℂ} (hf : IsTrigPolyDeg r f)
    (hf_real : ∀ θ ∈ symmPiBox k, (f θ).im = 0) :
    HasSymbolEigenvalueDist (multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun n ↦ multilevelToeplitz n f) (symmPiBox k) f := by
  have hev_pos : ∀ᶠ n in multiIndexAtTop k, ∀ i : Fin k, 0 < n i :=
    eventually_multiIndexAtTop_iff.mpr ⟨1, fun n hn i ↦ lt_of_lt_of_le Nat.zero_lt_one (hn i)⟩
  have hpos_dim : ∀ᶠ n in multiIndexAtTop k, 0 < ∏ i : Fin k, n i :=
    hev_pos.mono fun n hn ↦ Finset.prod_pos fun i _ ↦ hn i
  have : IsFiniteMeasure (volume.restrict (symmPiBox k)) :=
    ⟨by simpa using (symmPiBox_pos_ne_top k).2.lt_top⟩
  let B : ℕ → ∀ n : Fin k → ℕ, Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ := fun _ n ↦
    if ∀ i, 0 < n i then multilevelCirculant n r f else 0
  have hB_herm (m : ℕ) (n : Fin k → ℕ) : (B m n).IsHermitian := by
    dsimp only [B]; split_ifs with hn
    · exact isHermitian_multilevelCirculant_of_real hn hf hf_real
    · exact isHermitian_zero
  have hB_dist (m : ℕ) :
      HasSymbolEigenvalueDist (multiIndexAtTop k) (fun n ↦ ∏ i, n i) (B m) (symmPiBox k) f := by
    intro F hFc hFs
    refine (hasSymbolEigenvalueDist_multilevelCirculant hf F hFc hFs).congr' ?_
    filter_upwards [hev_pos] with n hn
    simp [B, hn]
  have hacs : IsApproxClassOfSeq (multiIndexAtTop k) (fun n ↦ ∏ i, n i) B
      (fun n ↦ multilevelToeplitz n f) := by
    obtain ⟨c, ω, hc, hω, happrox⟩ := isApproxClassOfSeq_toeplitz_circulant hf
    refine ⟨c, ω, hc, hω, fun m ↦ ?_⟩
    filter_upwards [hev_pos, happrox m] with n hn h
    simpa [B, hn] using h
  exact hasSymbolEigenvalueDist_of_isApproxClassOfSeq_hermitian hpos_dim
    (symmPiBox_pos_ne_top k).1 (symmPiBox_pos_ne_top k).2
    hf.continuous.aestronglyMeasurable (fun _ ↦ hf.continuous.aestronglyMeasurable)
    (tendstoInMeasure_of_tendsto_ae (fun _ ↦ hf.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ tendsto_const_nhds))
    hacs (fun n ↦ isHermitian_multilevelToeplitz_of_real n hf_real) hB_herm hB_dist

private lemma tendstoInMeasure_of_tendsto_L1_on {k : ℕ} {D : Set (Fin k → ℝ)}
    (hD_top : volume D ≠ ⊤) {f : (Fin k → ℝ) → ℂ} {p : ℕ → (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f D volume) (hp : ∀ m, IntegrableOn (p m) D volume)
    (htend : Tendsto (fun m ↦ ∫ θ in D, ‖f θ - p m θ‖) atTop (𝓝 0)) :
    TendstoInMeasure (volume.restrict D) p atTop f := by
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hD_top.lt_top⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using htend.div_const ε) (fun _ ↦ measureReal_nonneg) fun m ↦ ?_
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict D)
    (f := fun θ ↦ ‖f θ - p m θ‖) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hf.sub (hp m)).norm ε
  have hset : {θ | ε ≤ ‖p m θ - f θ‖} = {θ | ε ≤ ‖f θ - p m θ‖} := by
    ext θ; simp [norm_sub_rev]
  rw [hset]
  exact (le_div_iff₀' hε).mpr hmarkov

/-- **Multilevel Szegő singular-value distribution theorem**: for every `k : ℕ` and
`f ∈ L¹([-π, π]^k)`, `{T_n(f)}_n ~_σ f` over `[-\pi, \pi]^k`. -/
theorem hasSymbolSingularValueDist_multilevelToeplitz {k : ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (symmPiBox k) volume) :
    HasSymbolSingularValueDist (multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun n ↦ multilevelToeplitz n f) (symmPiBox k) f := by
  obtain ⟨r, p, hp_poly, hp_tendsto⟩ := exists_trigPoly_tendsto_L1 hf
  have hpos_dim : ∀ᶠ n in multiIndexAtTop k, 0 < ∏ i : Fin k, n i :=
    eventually_multiIndexAtTop_iff.mpr
      ⟨1, fun n hn ↦ Finset.prod_pos fun i _ ↦ lt_of_lt_of_le Nat.zero_lt_one (hn i)⟩
  have hacs : IsApproxClassOfSeq (multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun m n ↦ multilevelToeplitz n (p m)) (fun n ↦ multilevelToeplitz n f) := by
    refine isApproxClassOfSeq_of_schattenNorm_one (ε := fun m ↦
        (2 * Real.pi) ^ (-((k : ℤ))) * ∫ θ in symmPiBox k, ‖f θ - p m θ‖) ?_ fun m ↦ ?_
    · simpa using hp_tendsto.const_mul ((2 * Real.pi) ^ (-((k : ℤ))))
    · refine Eventually.of_forall fun n ↦ ?_
      rw [← multilevelToeplitz_sub n hf (hp_poly m).integrableOn_symmPiBox]
      refine (schattenNorm_one_multilevelToeplitz_le n
        (hf.sub (hp_poly m).integrableOn_symmPiBox)).trans_eq ?_
      simp [zpow_natCast, div_eq_mul_inv]; ring
  exact hasSymbolSingularValueDist_of_isApproxClassOfSeq hpos_dim
    (symmPiBox_pos_ne_top k).1 (symmPiBox_pos_ne_top k).2
    hf.aestronglyMeasurable (fun m ↦ (hp_poly m).continuous.aestronglyMeasurable)
    (tendstoInMeasure_of_tendsto_L1_on (symmPiBox_pos_ne_top k).2 hf
      (fun m ↦ (hp_poly m).integrableOn_symmPiBox) hp_tendsto)
    hacs fun m ↦ hasSymbolSingularValueDist_multilevelToeplitz_of_isTrigPolyDeg (hp_poly m)

/-- **Multilevel Szegő eigenvalue distribution theorem**: for every `k : ℕ` and every
real-valued `f ∈ L¹([-π, π]^k)`, `{T_n(f)}_n ~_λ f` over `[-\pi, \pi]^k`. -/
theorem hasSymbolEigenvalueDist_multilevelToeplitz {k : ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (symmPiBox k) volume)
    (hf_real : ∀ θ ∈ symmPiBox k, (f θ).im = 0) :
    HasSymbolEigenvalueDist (multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun n ↦ multilevelToeplitz n f) (symmPiBox k) f := by
  obtain ⟨r, p, hp_poly, hp_tendsto⟩ := exists_trigPoly_realValued_tendsto_L1 hf hf_real
  have hpos_dim : ∀ᶠ n in multiIndexAtTop k, 0 < ∏ i : Fin k, n i :=
    eventually_multiIndexAtTop_iff.mpr
      ⟨1, fun n hn ↦ Finset.prod_pos fun i _ ↦ lt_of_lt_of_le Nat.zero_lt_one (hn i)⟩
  have hacs : IsApproxClassOfSeq (multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun m n ↦ multilevelToeplitz n (p m)) (fun n ↦ multilevelToeplitz n f) := by
    refine isApproxClassOfSeq_of_schattenNorm_one (ε := fun m ↦
        (2 * Real.pi) ^ (-((k : ℤ))) * ∫ θ in symmPiBox k, ‖f θ - p m θ‖) ?_ fun m ↦ ?_
    · simpa using hp_tendsto.const_mul ((2 * Real.pi) ^ (-((k : ℤ))))
    · refine Eventually.of_forall fun n ↦ ?_
      rw [← multilevelToeplitz_sub n hf (hp_poly m).1.integrableOn_symmPiBox]
      refine (schattenNorm_one_multilevelToeplitz_le n
        (hf.sub (hp_poly m).1.integrableOn_symmPiBox)).trans_eq ?_
      simp [zpow_natCast, div_eq_mul_inv]; ring
  exact hasSymbolEigenvalueDist_of_isApproxClassOfSeq_hermitian hpos_dim
    (symmPiBox_pos_ne_top k).1 (symmPiBox_pos_ne_top k).2
    hf.aestronglyMeasurable (fun m ↦ (hp_poly m).1.continuous.aestronglyMeasurable)
    (tendstoInMeasure_of_tendsto_L1_on (symmPiBox_pos_ne_top k).2 hf
      (fun m ↦ (hp_poly m).1.integrableOn_symmPiBox) hp_tendsto)
    hacs (fun n ↦ isHermitian_multilevelToeplitz_of_real n hf_real)
    (fun m n ↦ isHermitian_multilevelToeplitz_of_real n fun θ _ ↦ (hp_poly m).2 θ)
    fun m ↦ hasSymbolEigenvalueDist_multilevelToeplitz_of_isTrigPolyDeg
      (hp_poly m).1 fun θ _ ↦ (hp_poly m).2 θ

end Szego

end Matrix
