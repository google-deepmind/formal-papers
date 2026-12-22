module

public import PaperLib.Analysis.Complex.RationalApproximation
public import PaperLib.Analysis.CrouzeixPalencia.Basic
public import PaperLib.Analysis.Matrix.HolomorphicMatrix.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Compact Spectral Sets, Optimal Spectral Constants, and Runge Characterizations

For finite complex square matrices $A \in M_n(\mathbb{C})$ (`Matrix n n ℂ` with the Euclidean
spectral operator norm `Matrix.Norms.L2Operator`), this module develops compact $C$-spectral sets,
the optimal spectral constant $\mathcal{M}_K(A)$, similarity amplification bounds, and Runge /
disk-algebra characterizations on convex planar domains:

1. **Compact $C$-spectral sets and optimal spectral constant**: `Matrix.IsCSpectralSet` (over
   `Complex.rationalSubalgebraWithPoles Kᶜ`), `Matrix.optimalSpectralConst`, attainment
   `Matrix.isCSpectralSet_optimalSpectralConst_of_exists`, and the condition-number similarity
   bound `Matrix.optimalSpectralConst_conj_le`.
2. **Runge and Mergelyan characterizations**: `Matrix.isCSpectralSet_iff_holoCalc`,
   `Matrix.isCSpectralSet_iff_polynomial`,
   `Matrix.isCSpectralSet_iff_polynomial_of_isConnected_compl`, and
   `Matrix.isCSpectralSet_iff_polynomial_of_convex` via polynomial division by `A.charpoly`.
3. **Bounded convex open domain theory**: existence and attainment on `closure D`
   (`Matrix.exists_isCSpectralSet_closure`, `Matrix.one_le_optimalSpectralConst_closure`,
   `Matrix.isCSpectralSet_optimalSpectralConst_closure`), the disk-algebra supremum identity
   `Matrix.optimalSpectralConst_closure_eq_sSup`, and
   `Matrix.norm_holoCalc_le_optimalSpectralConst_closure`.

## Main declarations

- `Matrix.IsCSpectralSet`, `Matrix.isCSpectralSet_def`, `Matrix.isCSpectralSet_iff`,
  `Matrix.optimalSpectralConst`, `Matrix.optimalSpectralConst_def`,
  `Matrix.one_le_optimalSpectralConst_of_exists`,
  `Matrix.optimalSpectralConst_le_of_isCSpectralSet`,
  `Matrix.isCSpectralSet_optimalSpectralConst_of_exists`, `Matrix.optimalSpectralConst_conj_le`.
- `Matrix.charpoly_eq_list_prod`, `Matrix.isCSpectralSet_iff_holoCalc`,
  `Matrix.isCSpectralSet_iff_polynomial`,
  `Matrix.isCSpectralSet_iff_polynomial_of_isConnected_compl`,
  `Matrix.isCSpectralSet_iff_polynomial_of_convex`.
- `Matrix.nonempty_of_spectrum_subset`, `Matrix.exists_isCSpectralSet_closure`,
  `Matrix.one_le_optimalSpectralConst_closure`,
  `Matrix.isCSpectralSet_optimalSpectralConst_closure`,
  `Matrix.norm_holoCalc_le_optimalSpectralConst_closure`,
  `Matrix.optimalSpectralConst_closure_eq_sSup`, `Matrix.nontrivial_of_one_lt_optimalSpectralConst`.

## References

* Mohamed Amine Aouichaoui, Ryan O'Loughlin, *Sharp spectral constants for scaled $q$-numerical
  ranges*, arXiv:2608.09866 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Interval Matrix.Norms.L2Operator Polynomial

namespace Matrix

open PaperLib.Matrix

section SpectralSetDefs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A compact planar set `K` is a **$C$-spectral set** for a complex matrix `A : Matrix n n ℂ`
(with respect to the `L2Operator` norm) if `IsCompact K`, `spectrum ℂ A ⊆ K`, `1 ≤ C`, and
`‖PaperLib.Matrix.analyticCalc f A‖ ≤ C * Complex.uniformNormOn f K` for every rational
function `f` with poles off `K`. -/
def IsCSpectralSet (K : Set ℂ) (C : ℝ) (A : Matrix n n ℂ) : Prop :=
  IsCompact K ∧ spectrum ℂ A ⊆ K ∧ 1 ≤ C ∧
    ∀ f ∈ Complex.rationalSubalgebraWithPoles Kᶜ,
      ‖analyticCalc f A‖ ≤ C * Complex.uniformNormOn f K

/-- Definitional expansion of `Matrix.IsCSpectralSet`. -/
theorem isCSpectralSet_def (K : Set ℂ) (C : ℝ) (A : Matrix n n ℂ) :
    IsCSpectralSet K C A =
      (IsCompact K ∧ spectrum ℂ A ⊆ K ∧ 1 ≤ C ∧
        ∀ f ∈ Complex.rationalSubalgebraWithPoles Kᶜ,
          ‖analyticCalc f A‖ ≤ C * Complex.uniformNormOn f K) := by
  rw [IsCSpectralSet]

/-- Characterization of `Matrix.IsCSpectralSet`. -/
@[simp, grind =]
theorem isCSpectralSet_iff {K : Set ℂ} {C : ℝ} {A : Matrix n n ℂ} :
    IsCSpectralSet K C A ↔
      IsCompact K ∧ spectrum ℂ A ⊆ K ∧ 1 ≤ C ∧
        ∀ f ∈ Complex.rationalSubalgebraWithPoles Kᶜ,
          ‖analyticCalc f A‖ ≤ C * Complex.uniformNormOn f K := by
  rw [IsCSpectralSet]

/-- The **optimal spectral constant** $\mathcal{M}_K(A)$ of a compact set `K ⊆ ℂ` for a matrix
`A`, defined as the infimum of all `C` for which `K` is a $C$-spectral set for `A`. -/
def optimalSpectralConst (K : Set ℂ) (A : Matrix n n ℂ) : ℝ :=
  sInf {C : ℝ | IsCSpectralSet K C A}

/-- Definitional expansion of `Matrix.optimalSpectralConst`. -/
theorem optimalSpectralConst_def (K : Set ℂ) (A : Matrix n n ℂ) :
    optimalSpectralConst K A = sInf {C : ℝ | IsCSpectralSet K C A} := by
  rw [optimalSpectralConst]

/-- If `K` admits a finite spectral constant for `A`, then `1 ≤ optimalSpectralConst K A`. -/
theorem one_le_optimalSpectralConst_of_exists {K : Set ℂ} {A : Matrix n n ℂ}
    (hne : ∃ C : ℝ, IsCSpectralSet K C A) : 1 ≤ optimalSpectralConst K A := by
  rw [optimalSpectralConst_def]
  exact le_csInf hne fun _ hC ↦ (isCSpectralSet_iff.mp hC).2.2.1

/-- Upper bound for `optimalSpectralConst K A` from an explicit `IsCSpectralSet` witness. -/
theorem optimalSpectralConst_le_of_isCSpectralSet {K : Set ℂ} {C : ℝ} {A : Matrix n n ℂ}
    (hC : IsCSpectralSet K C A) : optimalSpectralConst K A ≤ C := by
  rw [optimalSpectralConst_def]
  exact csInf_le ⟨1, fun _ h ↦ (isCSpectralSet_iff.mp h).2.2.1⟩ hC

/-- **Attainment of the optimal spectral constant**: whenever `{C | IsCSpectralSet K C A}` is
nonempty, `optimalSpectralConst K A` is itself an admissible spectral constant. -/
theorem isCSpectralSet_optimalSpectralConst_of_exists {K : Set ℂ} {A : Matrix n n ℂ}
    (hne : ∃ C : ℝ, IsCSpectralSet K C A) :
    IsCSpectralSet K (optimalSpectralConst K A) A := by
  obtain ⟨C₀, hC₀⟩ := hne
  have h0 := isCSpectralSet_iff.mp hC₀
  refine isCSpectralSet_iff.mpr ⟨h0.1, h0.2.1, one_le_optimalSpectralConst_of_exists ⟨C₀, hC₀⟩,
    fun f hf ↦ ?_⟩
  rcases (Complex.uniformNormOn_nonneg f K).eq_or_lt with hu0 | hu_pos
  · have hbound := h0.2.2.2 f hf
    rw [← hu0, mul_zero] at hbound; simpa [← hu0] using hbound
  · rw [← div_le_iff₀ hu_pos, optimalSpectralConst_def]
    exact le_csInf ⟨C₀, hC₀⟩ fun C hC ↦
      (div_le_iff₀ hu_pos).mpr ((isCSpectralSet_iff.mp hC).2.2.2 f hf)

private lemma spectrum_conj_eq {P A : Matrix n n ℂ} (hP : IsUnit P.det) :
    spectrum ℂ (P * A * P⁻¹) = spectrum ℂ A := by
  ext μ; simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
  have hmul : μ • (1 : Matrix n n ℂ) - P * A * P⁻¹ = P * (μ • 1 - A) * P⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      mul_nonsing_inv P hP]
  rw [hmul, det_mul, det_mul, det_nonsing_inv, mul_right_comm, Ring.mul_inverse_cancel _ hP,
    one_mul]

/-- **Condition-number similarity bound**: for any invertible matrix `S` (`IsUnit S.det`) on a
nonempty index type `[Nonempty n]`, if `K` admits a finite spectral constant for `A`, then
`optimalSpectralConst K (S⁻¹ * A * S) ≤ (‖S‖ * ‖S⁻¹‖) * optimalSpectralConst K A`. -/
theorem optimalSpectralConst_conj_le [Nonempty n] {K : Set ℂ} {A S : Matrix n n ℂ}
    (hS : IsUnit S.det) (hne : ∃ C : ℝ, IsCSpectralSet K C A) :
    optimalSpectralConst K (S⁻¹ * A * S) ≤ (‖S‖ * ‖S⁻¹‖) * optimalSpectralConst K A := by
  have hopt := isCSpectralSet_iff.mp (isCSpectralSet_optimalSpectralConst_of_exists hne)
  have hSinv_det : IsUnit (S⁻¹).det := by rw [det_nonsing_inv]; exact hS.ringInverse
  let P : Matrix n n ℂ := S⁻¹
  have hP_inv : P⁻¹ = S := nonsing_inv_nonsing_inv S hS
  have h1S : 1 ≤ ‖S‖ * ‖S⁻¹‖ := by
    have hone : ‖(1 : Matrix n n ℂ)‖ = 1 := by rw [← diagonal_one, l2_opNorm_diagonal]; simp
    calc (1 : ℝ) = ‖S * S⁻¹‖ := by rw [mul_nonsing_inv S hS, hone]
      _ ≤ ‖S‖ * ‖S⁻¹‖ := norm_mul_le S S⁻¹
  have hspec : spectrum ℂ (S⁻¹ * A * S) ⊆ K := by
    rw [show S⁻¹ * A * S = P * A * P⁻¹ from by rw [hP_inv], spectrum_conj_eq hSinv_det]
    exact hopt.2.1
  refine optimalSpectralConst_le_of_isCSpectralSet (isCSpectralSet_iff.mpr
    ⟨hopt.1, hspec, one_le_mul_of_one_le_of_one_le h1S hopt.2.2.1, fun f hf ↦ ?_⟩)
  have hfan : ∀ μ ∈ spectrum ℂ A, AnalyticAt ℂ f μ := fun μ hμ ↦
    Complex.analyticOnNhd_of_mem_rationalSubalgebraWithPoles hf μ (by simpa using hopt.2.1 hμ)
  rw [show S⁻¹ * A * S = P * A * P⁻¹ from by rw [hP_inv], analyticCalc_conj hSinv_det hfan, hP_inv]
  calc ‖S⁻¹ * analyticCalc f A * S‖
      ≤ (‖S⁻¹‖ * ‖analyticCalc f A‖) * ‖S‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg S))
    _ = (‖S‖ * ‖S⁻¹‖) * ‖analyticCalc f A‖ := by ring
    _ ≤ ((‖S‖ * ‖S⁻¹‖) * optimalSpectralConst K A) * Complex.uniformNormOn f K :=
        (mul_le_mul_of_nonneg_left (hopt.2.2.2 f hf)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

end SpectralSetDefs

section RungeAndMergelyan

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma tendstoUniformlyOn_of_norm_sub_lt {Φ : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {L V : Set ℂ}
    (hVL : V ⊆ L) (hlt : ∀ k : ℕ, ∀ z ∈ L, ‖f z - Φ k z‖ < 1 / ((k : ℝ) + 1)) :
    ∀ C₀ ⊆ V, IsCompact C₀ → TendstoUniformlyOn Φ f atTop C₀ := by
  intro C₀ hC₀V _; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk z hz ↦ ?_⟩
  rw [dist_eq_norm]
  exact (hlt k z (hVL (hC₀V hz))).trans ((one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hN)

private lemma uniformNormOn_le_add_of_norm_sub_lt {f g : ℂ → ℂ} {K L : Set ℂ} (hK : IsCompact K)
    (hKL : K ⊆ L) (hfc : ContinuousOn f K) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlt : ∀ z ∈ L, ‖f z - g z‖ < δ) :
    Complex.uniformNormOn g K ≤ Complex.uniformNormOn f K + δ := by
  refine Complex.uniformNormOn_le_of_forall_le
    (add_nonneg (Complex.uniformNormOn_nonneg f K) hδ) fun z hz ↦ ?_
  have hfz := Complex.norm_le_uniformNormOn_of_isCompact hK hfc hz
  have hdiff : ‖g z - f z‖ ≤ δ := by rw [norm_sub_rev]; exact (hlt z (hKL hz)).le
  linarith [norm_sub_norm_le (g z) (f z)]

private lemma isConnected_compl_of_convex_of_isBounded {K : Set ℂ} (hK_conv : Convex ℝ K)
    (hK_bdd : Bornology.IsBounded K) : IsConnected Kᶜ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simpa using isConnected_univ
  obtain ⟨R₀, hR₀⟩ := hK_bdd.subset_closedBall z₀
  set R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hsph_sub : sphere z₀ R ⊆ Kᶜ := fun w hw hwK ↦ by
    linarith [mem_sphere.mp hw, mem_closedBall.mp (hR₀ hwK), le_max_left R₀ 0]
  have hw₀_sph : z₀ + (R : ℂ) ∈ sphere z₀ R := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_of_nonneg hR_pos.le]
  have hsph_pc : IsPathConnected (sphere z₀ R) :=
    isPathConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) z₀ hR_pos.le
  refine IsPathConnected.isConnected ⟨z₀ + (R : ℂ), hsph_sub hw₀_sph, fun w hw ↦ ?_⟩
  have hd_pos : 0 < ‖w - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hw (h ▸ hz₀))
  set s : ℝ := R / ‖w - z₀‖
  have hs_pos : 0 < s := div_pos hR_pos hd_pos
  set w₁ : ℂ := z₀ + s • (w - z₀)
  have hw₁_sph : w₁ ∈ sphere z₀ R := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
    dsimp only [s]; rw [div_mul_cancel₀ _ hd_pos.ne']
  have hseg : segment ℝ w w₁ ⊆ Kᶜ := by
    rintro x ⟨a, b, ha, hb, hab, rfl⟩ hxK
    have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have hxt : a • w + b • w₁ = z₀ + (a + b * s) • (w - z₀) := by
      simp only [w₁, smul_add, Complex.real_smul]; push_cast
      calc (a : ℂ) * w + ((b : ℂ) * z₀ + (b : ℂ) * ((s : ℂ) * (w - z₀)))
          = ((a : ℂ) + (b : ℂ)) * z₀ + ((a : ℂ) + (b : ℂ) * (s : ℂ)) * (w - z₀) := by ring
        _ = z₀ + ((a : ℂ) + (b : ℂ) * (s : ℂ)) * (w - z₀) := by rw [habc, one_mul]
    rw [hxt] at hxK; set t : ℝ := a + b * s
    rcases le_or_gt 1 s with hs1 | hs1
    · have ht1 : 1 ≤ t := by nlinarith
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have hconv_w : (1 - t⁻¹) • z₀ + t⁻¹ • (z₀ + t • (w - z₀)) = w := by
        simp only [smul_add, Complex.real_smul]; push_cast
        rw [← mul_assoc ((t : ℂ)⁻¹), inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne')]; ring
      exact hw (hconv_w ▸ hK_conv hz₀ hxK (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht1))
        (inv_nonneg.mpr ht_pos.le) (by ring))
    · have hts : s ≤ t := by nlinarith
      have hdist_ge : R ≤ dist (z₀ + t • (w - z₀)) z₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hs_pos.trans_le hts).le]
        calc R = s * ‖w - z₀‖ := by dsimp only [s]; rw [div_mul_cancel₀ _ hd_pos.ne']
          _ ≤ t * ‖w - z₀‖ := mul_le_mul_of_nonneg_right hts hd_pos.le
      linarith [mem_closedBall.mp (hR₀ hxK), le_max_left R₀ 0]
  exact ((hsph_pc.joinedIn (z₀ + (R : ℂ)) hw₀_sph w₁ hw₁_sph).mono hsph_sub).trans
    (JoinedIn.of_segment_subset hseg).symm

private lemma filledHull_eq_self_of_isCompact_of_convex {K : Set ℂ} (hK : IsCompact K)
    (hK_conv : Convex ℝ K) : TauCeti.filledHull K = K :=
  TauCeti.filledHull_eq_self
    (isConnected_compl_of_convex_of_isBounded hK_conv hK.isBounded).isPreconnected
    fun hb ↦ NormedSpace.unbounded_univ ℝ ℂ (union_compl_self K ▸ hK.isBounded.union hb)

private lemma exists_poly_add_prod_mul_holo {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (L : List ℂ) (hL : ∀ a ∈ L, a ∈ U) :
    ∃ (q : ℂ[X]) (g : ℂ → ℂ), DifferentiableOn ℂ g U ∧
      ∀ z ∈ U, f z = q.eval z + (L.map fun a ↦ z - a).prod * g z := by
  induction L with
  | nil => exact ⟨0, f, hf, fun z _ ↦ by simp⟩
  | cons a as ih =>
    obtain ⟨q₀, g₀, hg₀, hEq⟩ := ih fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    let P : ℂ[X] := (as.map fun x ↦ Polynomial.X - Polynomial.C x).prod
    have hP_eval : ∀ z : ℂ, P.eval z = (as.map fun x ↦ z - x).prod := fun z ↦ by
      dsimp [P]; rw [Polynomial.eval_list_prod, List.map_map]; congr 1; ext x; simp
    refine ⟨q₀ + Polynomial.C (g₀ a) * P, dslope g₀ a,
      (Complex.differentiableOn_dslope (hU.mem_nhds (hL a List.mem_cons_self))).mpr hg₀,
      fun z hz ↦ ?_⟩
    have hslope := sub_smul_dslope g₀ a z; rw [smul_eq_mul] at hslope
    have hg₀z : g₀ z = g₀ a + (z - a) * dslope g₀ a z := by linear_combination -hslope
    rw [hEq z hz, hg₀z, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hP_eval z]
    simp only [List.map_cons, List.prod_cons]; ring

/-- Characteristic polynomial of `A` as a list product over its spectrum. -/
theorem charpoly_eq_list_prod (A : Matrix n n ℂ) :
    ∃ L : List ℂ, (∀ a ∈ L, a ∈ spectrum ℂ A) ∧
      ∀ z : ℂ, A.charpoly.eval z = (L.map fun a ↦ z - a).prod := by
  refine ⟨A.charpoly.roots.toList, fun a ha ↦ ?_, fun z ↦ ?_⟩
  · have ha_eval : A.charpoly.eval a = 0 := Polynomial.IsRoot.eq_zero
      ((Polynomial.mem_roots (charpoly_monic A).ne_zero).mp (Multiset.mem_toList.mp ha))
    rw [eval_charpoly] at ha_eval
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
    have hdiag : a • (1 : Matrix n n ℂ) = diagonal (fun _ ↦ a) := by
      ext i j; simp [Matrix.one_apply, diagonal_apply]
    exact fun hu ↦ hu.ne_zero (by rw [hdiag]; exact ha_eval)
  · have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := A.charpoly))
    have hroots : (A.charpoly.roots.toList : Multiset ℂ) = A.charpoly.roots := Multiset.coe_toList _
    rw [(charpoly_monic A).leadingCoeff, map_one, one_mul, ← hroots] at hfac
    have hev := congrArg (Polynomial.eval z) hfac
    simp only [Multiset.map_coe, Multiset.prod_coe, Polynomial.eval_list_prod, List.map_map,
      Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
    exact hev.symm

/-- **Holomorphic neighborhood characterization of $C$-spectral sets**: `K` is a $C$-spectral set
for `A` iff `K` is compact, `spectrum ℂ A ⊆ K`, `1 ≤ C`, and
`‖holoCalc U f A‖ ≤ C * uniformNormOn f K` for every open neighborhood `U ⊇ K` and every
holomorphic `f` on `U`. -/
theorem isCSpectralSet_iff_holoCalc (K : Set ℂ) (C : ℝ) (A : Matrix n n ℂ) :
    IsCSpectralSet K C A ↔
      IsCompact K ∧ spectrum ℂ A ⊆ K ∧ 1 ≤ C ∧
        ∀ (U : Set ℂ), IsOpen U → K ⊆ U → ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f U →
          ‖holoCalc U f A‖ ≤ C * Complex.uniformNormOn f K := by
  classical
  constructor
  · rintro ⟨hK, hAK, hC, hrat⟩; refine ⟨hK, hAK, hC, fun U hU hKU f hf ↦ ?_⟩
    have hrad : ∀ z : ℂ, ∃ r : ℝ, 0 < r ∧ (z ∈ K → closedBall z r ⊆ U) := fun z ↦
      if hz : z ∈ K then
        let ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hU z (hKU hz)
        ⟨δ / 2, half_pos hδ, fun _ ↦ (closedBall_subset_ball (half_lt_self hδ)).trans hb⟩
      else ⟨1, one_pos, fun h ↦ absurd h hz⟩
    choose r hr_pos hr_sub using hrad
    obtain ⟨t, htK, ht_fin, htcov⟩ := hK.elim_finite_subcover_image
      (fun z _ ↦ isOpen_ball) (fun z hz ↦ mem_biUnion hz (mem_ball_self (hr_pos z)))
    let tF := ht_fin.toFinset; let L : Set ℂ := ⋃ z ∈ tF, closedBall z (r z)
    have hLU : L ⊆ U := iUnion₂_subset fun z hz ↦ hr_sub z (htK (ht_fin.mem_toFinset.mp hz))
    have hK_ball : K ⊆ ⋃ z ∈ tF, ball z (r z) := fun z hz ↦ by
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (htcov hz)
      exact mem_biUnion (ht_fin.mem_toFinset.mpr hw) hzw
    have hKV : K ⊆ interior L := hK_ball.trans (interior_maximal
      (iUnion₂_mono fun z _ ↦ ball_subset_closedBall) (isOpen_biUnion fun z _ ↦ isOpen_ball))
    let V : Set ℂ := interior L
    have hVL : V ⊆ L := interior_subset; have hKL : K ⊆ L := hKV.trans hVL
    have hseq : ∀ k : ℕ, ∃ g ∈ Complex.rationalSubalgebraWithPoles (Lᶜ \ L),
        ∀ z ∈ L, ‖f z - g z‖ < 1 / ((k : ℝ) + 1) := fun k ↦
      Complex.runge_rational_approx (tF.isCompact_biUnion fun z _ ↦ isCompact_closedBall _ _)
        hU hLU hf (fun x hx ↦ ⟨x, mem_connectedComponentIn hx.2, hx.2⟩) (by positivity)
    choose g hg_mem hg_lt using hseq
    have hg_diffV : ∀ k : ℕ, DifferentiableOn ℂ (g k) V := fun k ↦
      Complex.differentiableOn_of_mem_rationalSubalgebraWithPoles (hg_mem k)
        (Set.disjoint_left.mpr fun z hzV hzL ↦ hzL.1 (hVL hzV))
    have htend_norm : Tendsto (fun k ↦ ‖holoCalc V (g k) A‖) atTop (𝓝 ‖holoCalc U f A‖) := by
      rw [← holoCalc_domain_indep isOpen_interior hU (hAK.trans hKV) (hAK.trans hKU)
        (hf.mono (hVL.trans hLU)) hf]
      exact continuous_norm.continuousAt.tendsto.comp
        (tendsto_holoCalc_of_tendstoUniformlyOn isOpen_interior (hAK.trans hKV)
          (Eventually.of_forall hg_diffV) (hf.mono (hVL.trans hLU))
          (tendstoUniformlyOn_of_norm_sub_lt hVL hg_lt))
    have hbound_k : ∀ k : ℕ, ‖holoCalc V (g k) A‖ ≤
        C * (Complex.uniformNormOn f K + 1 / ((k : ℝ) + 1)) := fun k ↦ by
      rw [← analyticCalc_eq_holoCalc isOpen_interior (hAK.trans hKV) (hg_diffV k)]
      exact (hrat (g k) (Complex.rationalSubalgebraWithPoles_mono
          (sdiff_subset.trans (compl_subset_compl.mpr hKL)) (hg_mem k))).trans
        (mul_le_mul_of_nonneg_left (uniformNormOn_le_add_of_norm_sub_lt hK hKL
          (hf.continuousOn.mono hKU) (by positivity) (hg_lt k)) (zero_le_one.trans hC))
    have htend_rhs : Tendsto (fun k : ℕ ↦ C * (Complex.uniformNormOn f K + 1 / ((k : ℝ) + 1)))
        atTop (𝓝 (C * Complex.uniformNormOn f K)) := by
      simpa only [one_div, add_zero] using (tendsto_const_nhds (x := C)).mul
        ((tendsto_const_nhds (x := Complex.uniformNormOn f K)).add
          tendsto_one_div_add_atTop_nhds_zero_nat)
    exact le_of_tendsto_of_tendsto htend_norm htend_rhs (Eventually.of_forall hbound_k)
  · rintro ⟨hK, hAK, hC, hhol⟩; refine isCSpectralSet_iff.mpr ⟨hK, hAK, hC, fun f hf ↦ ?_⟩
    have hfan : AnalyticOnNhd ℂ f K := by
      simpa using Complex.analyticOnNhd_of_mem_rationalSubalgebraWithPoles hf
    rw [analyticCalc_def]
    exact hhol _ (isOpen_analyticAt ℂ f) (fun z hz ↦ hfan z hz) f
      fun _ hz ↦ hz.differentiableAt.differentiableWithinAt

/-- **Runge polynomial characterization of $C$-spectral sets**: when `TauCeti.filledHull K = K`,
`K` is a $C$-spectral set for `A` if and only if `K` is compact, `spectrum ℂ A ⊆ K`, `1 ≤ C`, and
`‖Polynomial.aeval A p‖ ≤ C * uniformNormOn p.eval K` for every complex polynomial `p`. -/
theorem isCSpectralSet_iff_polynomial {K : Set ℂ} (hK_fill : TauCeti.filledHull K = K)
    (C : ℝ) (A : Matrix n n ℂ) :
    IsCSpectralSet K C A ↔
      IsCompact K ∧ spectrum ℂ A ⊆ K ∧ 1 ≤ C ∧
        ∀ p : ℂ[X], ‖Polynomial.aeval A p‖ ≤ C * Complex.uniformNormOn (fun z ↦ p.eval z) K := by
  constructor
  · intro h; obtain ⟨hK, hAK, hC, hrat⟩ := isCSpectralSet_iff.mp h
    exact ⟨hK, hAK, hC, fun p ↦ by
      rw [← analyticCalc_polynomial p A]
      exact hrat _ (Complex.mem_rationalSubalgebraWithPoles_eval Kᶜ p)⟩
  · rintro ⟨hK, hAK, hC, hpoly⟩
    refine (isCSpectralSet_iff_holoCalc K C A).mpr ⟨hK, hAK, hC, fun U hU hKU f hf ↦ ?_⟩
    obtain ⟨L, hL_spec, hL_eval⟩ := charpoly_eq_list_prod A
    obtain ⟨q, g, hg, hEq⟩ := exists_poly_add_prod_mul_holo hU hf L
      (fun a ha ↦ hKU (hAK (hL_spec a ha)))
    have hcalc_q : holoCalc U f A = Polynomial.aeval A q := by
      have heq_f : Set.EqOn f (fun z ↦ q.eval z + A.charpoly.eval z * g z) U := fun z hz ↦ by
        rw [hEq z hz, ← hL_eval z]
      rw [holoCalc_congr hU (hAK.trans hKU) heq_f,
        holoCalc_add hU (hAK.trans hKU) q.differentiable.differentiableOn
          (A.charpoly.differentiable.differentiableOn.fun_mul hg),
        holoCalc_mul hU (hAK.trans hKU) A.charpoly.differentiable.differentiableOn hg,
        holoCalc_polynomial hU (hAK.trans hKU) q, holoCalc_polynomial hU (hAK.trans hKU) A.charpoly,
        Matrix.aeval_self_charpoly A, zero_mul, add_zero]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set MP : ℝ := Complex.uniformNormOn (fun z ↦ A.charpoly.eval z) K
    have hMP_nn : 0 ≤ MP := Complex.uniformNormOn_nonneg _ K
    have hMP1_ne : MP + 1 ≠ 0 := by linarith
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    set δ : ℝ := ε / (2 * C * (MP + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨r, hr⟩ := Complex.runge_polynomial_approx hK hK_fill hU hKU hg hδ_pos
    let p : ℂ[X] := q + A.charpoly * r
    have hp_aeval : Polynomial.aeval A p = Polynomial.aeval A q := by
      simp [p, map_add, map_mul, Matrix.aeval_self_charpoly]
    have hp_unif : Complex.uniformNormOn (fun z ↦ p.eval z) K ≤
        Complex.uniformNormOn f K + ε / (2 * C) := by
      refine Complex.uniformNormOn_le_of_forall_le
        (add_nonneg (Complex.uniformNormOn_nonneg f K) (by positivity)) fun z hz ↦ ?_
      have hfz := Complex.norm_le_uniformNormOn_of_isCompact hK (hf.continuousOn.mono hKU) hz
      have hPz : ‖A.charpoly.eval z‖ ≤ MP :=
        Complex.norm_le_uniformNormOn_of_isCompact hK A.charpoly.continuous.continuousOn hz
      have hpz : p.eval z = f z - A.charpoly.eval z * (g z - r.eval z) := by
        have h1 := hEq z (hKU hz); rw [← hL_eval z] at h1
        simp only [p, Polynomial.eval_add, Polynomial.eval_mul]; linear_combination -h1
      have hprod : ‖A.charpoly.eval z‖ * ‖g z - r.eval z‖ ≤ ε / (2 * C) := by
        calc ‖A.charpoly.eval z‖ * ‖g z - r.eval z‖
            ≤ MP * δ := mul_le_mul hPz (hr z hz).le (norm_nonneg _) hMP_nn
          _ ≤ (MP + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
          _ = ε / (2 * C) := by dsimp only [δ]; field_simp [hC_pos.ne', hMP1_ne]
      calc ‖p.eval z‖ = ‖f z - A.charpoly.eval z * (g z - r.eval z)‖ := by rw [hpz]
        _ ≤ ‖f z‖ + ‖A.charpoly.eval z‖ * ‖g z - r.eval z‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ Complex.uniformNormOn f K + ε / (2 * C) := add_le_add hfz hprod
    calc ‖holoCalc U f A‖ = ‖Polynomial.aeval A p‖ := by rw [hcalc_q, hp_aeval]
      _ ≤ C * Complex.uniformNormOn (fun z ↦ p.eval z) K := hpoly p
      _ ≤ C * (Complex.uniformNormOn f K + ε / (2 * C)) :=
          mul_le_mul_of_nonneg_left hp_unif hC_pos.le
      _ < C * Complex.uniformNormOn f K + ε := by
          have : C * (Complex.uniformNormOn f K + ε / (2 * C)) =
              C * Complex.uniformNormOn f K + ε / 2 := by field_simp [hC_pos.ne']
          linarith

/-- **Runge polynomial characterization of $C$-spectral sets (connected-complement form)**: when
`IsConnected Kᶜ`, `K` is a $C$-spectral set for `A` iff `K` is compact, `spectrum ℂ A ⊆ K`,
`1 ≤ C`, and `‖Polynomial.aeval A p‖ ≤ C * uniformNormOn p.eval K` for all `p : ℂ[X]`. -/
theorem isCSpectralSet_iff_polynomial_of_isConnected_compl {K : Set ℂ} (hKc : IsConnected Kᶜ)
    (C : ℝ) (A : Matrix n n ℂ) :
    IsCSpectralSet K C A ↔
      IsCompact K ∧ spectrum ℂ A ⊆ K ∧ 1 ≤ C ∧
        ∀ p : ℂ[X], ‖Polynomial.aeval A p‖ ≤ C * Complex.uniformNormOn (fun z ↦ p.eval z) K := by
  have hfill : IsCompact K → TauCeti.filledHull K = K := fun hK ↦
    TauCeti.filledHull_eq_self hKc.isPreconnected fun hb ↦
      NormedSpace.unbounded_univ ℝ ℂ (union_compl_self K ▸ hK.isBounded.union hb)
  exact ⟨fun h ↦ (isCSpectralSet_iff_polynomial (hfill (isCSpectralSet_iff.mp h).1) C A).mp h,
    fun h ↦ (isCSpectralSet_iff_polynomial (hfill h.1) C A).mpr h⟩

/-- **Runge polynomial characterization of $C$-spectral sets (convex form)**: when `Convex ℝ K`,
`K` is a $C$-spectral set for `A` iff `K` is compact, `spectrum ℂ A ⊆ K`, `1 ≤ C`, and
`‖Polynomial.aeval A p‖ ≤ C * uniformNormOn p.eval K` for all `p : ℂ[X]`. -/
theorem isCSpectralSet_iff_polynomial_of_convex {K : Set ℂ} (hK_conv : Convex ℝ K)
    (C : ℝ) (A : Matrix n n ℂ) :
    IsCSpectralSet K C A ↔
      IsCompact K ∧ spectrum ℂ A ⊆ K ∧ 1 ≤ C ∧
        ∀ p : ℂ[X], ‖Polynomial.aeval A p‖ ≤ C * Complex.uniformNormOn (fun z ↦ p.eval z) K :=
  ⟨fun h ↦ (isCSpectralSet_iff_polynomial
      (filledHull_eq_self_of_isCompact_of_convex (isCSpectralSet_iff.mp h).1 hK_conv) C A).mp h,
    fun h ↦ (isCSpectralSet_iff_polynomial
      (filledHull_eq_self_of_isCompact_of_convex h.1 hK_conv) C A).mpr h⟩

end RungeAndMergelyan

section ConvexOptimalConstant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Nonemptiness of any open domain containing the spectrum of a nonempty square matrix. -/
theorem nonempty_of_spectrum_subset [Nonempty n] {D : Set ℂ} {A : Matrix n n ℂ}
    (hAD : spectrum ℂ A ⊆ D) : D.Nonempty := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty n)
  have hnt : Nontrivial (EuclideanSpace ℂ n) := ⟨⟨EuclideanSpace.single i₀ 1, 0, fun h ↦ by
    simpa using congrFun (congrArg WithLp.ofLp h) i₀⟩⟩
  let T := toEuclideanCLM (n := n) (𝕜 := ℂ) A
  have hspec_T : spectrum ℂ T = spectrum ℂ A :=
    AlgEquiv.spectrum_eq (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv A
  obtain ⟨μ, hμ⟩ := spectrum.nonempty T
  exact ⟨μ, hAD (hspec_T ▸ hμ)⟩

/-- **Existence of a finite spectral constant on `closure D`**: if `D ⊆ ℂ` is open and bounded
with `spectrum ℂ A ⊆ D`, then `closure D` is a $C$-spectral set for `A` for some `C ≥ 1`, via the
Cauchy spectral-cycle bound `ContinuousLinearMap.norm_holoCalc_le_of_isSpectralCycle`. -/
theorem exists_isCSpectralSet_closure {D : Set ℂ} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) {A : Matrix n n ℂ} (hAD : spectrum ℂ A ⊆ D) :
    ∃ C : ℝ, IsCSpectralSet (closure D) C A := by
  let T := toEuclideanCLM (n := n) (𝕜 := ℂ) A
  have hTD : spectrum ℂ T ⊆ D := by
    have hspec_T : spectrum ℂ T = spectrum ℂ A :=
      AlgEquiv.spectrum_eq (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv A
    exact hspec_T.symm ▸ hAD
  obtain ⟨Γ, hΓ, hΓD, hΓnull⟩ := ContinuousLinearMap.exists_isSpectralCycle_spectrum hD_open hTD
  have hres_cont : ContinuousOn (fun s ↦ _root_.resolvent T s) Γ.trace :=
    ((T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
      (TauCeti.Contour.Cycle.isIn_iff.mp hΓ.isIn_resolventSet)).congr fun s hs ↦
      (T.resolvent_toPMap_top ((T.mem_continuousResolventSet_toPMap_top_iff s).mp
        (TauCeti.Contour.Cycle.isIn_iff.mp hΓ.isIn_resolventSet hs))).symm
  obtain ⟨MR, hMR⟩ :=
    (TauCeti.Contour.Cycle.isCompact_trace Γ).exists_bound_of_continuousOn hres_cont
  let MR' : ℝ := max MR 0
  let LΓ : ℝ := (2 * Real.pi)⁻¹ * (∑ γ ∈ FreeAddCommGroup.support Γ,
    |(FreeAddCommGroup.coeff γ Γ : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖)
  refine ⟨max 1 (LΓ * MR'), isCSpectralSet_iff.mpr ⟨hD_bdd.isCompact_closure,
    hAD.trans subset_closure, le_max_left 1 _, fun f hf ↦ ?_⟩⟩
  have hfD : DifferentiableOn ℂ f D :=
    Complex.differentiableOn_of_mem_rationalSubalgebraWithPoles hf
      (Set.disjoint_left.mpr fun z hzD hzcl ↦ hzcl (subset_closure hzD))
  rw [analyticCalc_eq_holoCalc hD_open hAD hfD, ← l2_opNorm_toEuclideanCLM, toEuclideanCLM_holoCalc]
  have hM : ∀ s ∈ Γ.trace, ‖f s‖ * ‖_root_.resolvent T s‖ ≤
      Complex.uniformNormOn f (closure D) * MR' := fun s hs ↦
    mul_le_mul (Complex.norm_le_uniformNormOn_of_isCompact hD_bdd.isCompact_closure
        ((Complex.analyticOnNhd_of_mem_rationalSubalgebraWithPoles hf).continuousOn.mono (by simp))
        (subset_closure (TauCeti.Contour.Cycle.isIn_iff.mp hΓD hs)))
      ((hMR s hs).trans (le_max_left MR 0)) (norm_nonneg _)
      (Complex.uniformNormOn_nonneg f (closure D))
  calc ‖ContinuousLinearMap.holoCalc D f T‖
      ≤ LΓ * (Complex.uniformNormOn f (closure D) * MR') :=
        ContinuousLinearMap.norm_holoCalc_le_of_isSpectralCycle hD_open hfD hΓ hΓD hΓnull hM
    _ = (LΓ * MR') * Complex.uniformNormOn f (closure D) := by ring
    _ ≤ max 1 (LΓ * MR') * Complex.uniformNormOn f (closure D) :=
        mul_le_mul_of_nonneg_right (le_max_right 1 _) (Complex.uniformNormOn_nonneg f _)

/-- For any bounded open set `D ⊆ ℂ` containing `spectrum ℂ A`,
`1 ≤ optimalSpectralConst (closure D) A`. -/
theorem one_le_optimalSpectralConst_closure {D : Set ℂ} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) {A : Matrix n n ℂ} (hAD : spectrum ℂ A ⊆ D) :
    1 ≤ optimalSpectralConst (closure D) A :=
  one_le_optimalSpectralConst_of_exists (exists_isCSpectralSet_closure hD_open hD_bdd hAD)

/-- For any bounded open set `D ⊆ ℂ` containing `spectrum ℂ A`, `closure D` is an
`optimalSpectralConst (closure D) A`-spectral set for `A`. -/
theorem isCSpectralSet_optimalSpectralConst_closure {D : Set ℂ} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) {A : Matrix n n ℂ} (hAD : spectrum ℂ A ⊆ D) :
    IsCSpectralSet (closure D) (optimalSpectralConst (closure D) A) A :=
  isCSpectralSet_optimalSpectralConst_of_exists (exists_isCSpectralSet_closure hD_open hD_bdd hAD)

private lemma exists_polynomial_approx_closure_of_convex {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f D) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ z ∈ closure D, ‖f z - p.eval z‖ < ε := by
  have hcomp : IsCompact (closure D) := hD_bdd.isCompact_closure
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hf.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨R₀, hR₀⟩ := hD_bdd.closure.subset_closedBall z₀
  set R : ℝ := max R₀ 0 + 1; have hR_pos : 0 < R := by positivity
  set r : ℝ := max (1 / 2) (1 - δ / (2 * R))
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_lt1 : r < 1 :=
    max_lt (by norm_num) (by linarith [div_pos hδ_pos (by positivity : 0 < 2 * R)])
  let Tmap : ℂ → ℂ := fun z ↦ z₀ + (r : ℂ) * (z - z₀)
  have hT_cont : Continuous Tmap := by fun_prop
  have hT_maps : MapsTo Tmap (closure D) D := fun z hz ↦ by
    have hcombo : Tmap z = (1 - r) • z₀ + r • z := by
      simp only [Tmap, Complex.real_smul]; push_cast; ring
    rw [hcombo]
    exact interior_subset (hD_conv.combo_interior_closure_mem_interior
      (by rwa [hD_open.interior_eq]) hz (sub_pos.mpr hr_lt1) hr_pos.le (by ring))
  obtain ⟨p, hp⟩ := Complex.runge_polynomial_approx hcomp
    (filledHull_eq_self_of_isCompact_of_convex hcomp hD_conv.closure)
    (hD_open.preimage hT_cont) hT_maps
    (hf.differentiableOn.comp (by fun_prop : Differentiable ℂ Tmap).differentiableOn
      (mapsTo_preimage Tmap D)) (half_pos hε)
  refine ⟨p, fun z hz ↦ ?_⟩
  have hdist : dist z (Tmap z) < δ := by
    have hsub : z - Tmap z = ((1 - r : ℝ) : ℂ) * (z - z₀) := by dsimp [Tmap]; push_cast; ring
    rw [dist_eq_norm, hsub, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hr_lt1.le),
      ← dist_eq_norm]
    calc (1 - r) * dist z z₀ ≤ (δ / (2 * R)) * R :=
          mul_le_mul (by linarith [le_max_right (1 / 2) (1 - δ / (2 * R))])
            ((mem_closedBall.mp (hR₀ hz)).trans (by linarith [le_max_left R₀ 0]))
            dist_nonneg (by positivity)
      _ < δ := by have : (δ / (2 * R)) * R = δ / 2 := by field_simp [hR_pos.ne']
                  linarith
  have hfg : ‖f z - f (Tmap z)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ z hz (Tmap z) (subset_closure (hT_maps hz)) hdist
  calc ‖f z - p.eval z‖ ≤ ‖f z - f (Tmap z)‖ + ‖f (Tmap z) - p.eval z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfg (hp z hz)
    _ = ε := add_halves ε

/-- **Disk-algebra spectral bound**: on any bounded convex open domain `D ⊆ ℂ` containing
`spectrum ℂ A`, every `f` holomorphic on `D` and continuous on `closure D` satisfies
`‖holoCalc D f A‖ ≤ optimalSpectralConst (closure D) A * uniformNormOn f (closure D)`. -/
theorem norm_holoCalc_le_optimalSpectralConst_closure {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) {A : Matrix n n ℂ}
    (hAD : spectrum ℂ A ⊆ D) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f D) :
    ‖holoCalc D f A‖ ≤
      optimalSpectralConst (closure D) A * Complex.uniformNormOn f (closure D) := by
  rcases isEmpty_or_nonempty n with hem | hne
  · have h0 : holoCalc D f A = 0 := by ext i; exact isEmptyElim i
    rw [h0, norm_zero]
    exact mul_nonneg (zero_le_one.trans (one_le_optimalSpectralConst_closure hD_open hD_bdd hAD))
      (Complex.uniformNormOn_nonneg f (closure D))
  · obtain ⟨z₀, hz₀⟩ := nonempty_of_spectrum_subset hAD
    have hopt := isCSpectralSet_iff.mp
      (isCSpectralSet_optimalSpectralConst_closure hD_open hD_bdd hAD)
    have hseq : ∀ k : ℕ, ∃ p : ℂ[X], ∀ z ∈ closure D, ‖f z - p.eval z‖ < 1 / ((k : ℝ) + 1) :=
      fun k ↦ exists_polynomial_approx_closure_of_convex hD_open hD_conv hD_bdd hz₀ hf
        (by positivity)
    choose p hp_lt using hseq
    have htend_norm : Tendsto (fun k ↦ ‖holoCalc D (fun z ↦ (p k).eval z) A‖) atTop
        (𝓝 ‖holoCalc D f A‖) :=
      continuous_norm.continuousAt.tendsto.comp
        (tendsto_holoCalc_of_tendstoUniformlyOn hD_open hAD
          (Eventually.of_forall fun k ↦ (p k).differentiable.differentiableOn)
          hf.differentiableOn (tendstoUniformlyOn_of_norm_sub_lt subset_closure hp_lt))
    have hbound_k : ∀ k : ℕ, ‖holoCalc D (fun z ↦ (p k).eval z) A‖ ≤
        optimalSpectralConst (closure D) A *
          (Complex.uniformNormOn f (closure D) + 1 / ((k : ℝ) + 1)) := fun k ↦ by
      rw [holoCalc_polynomial hD_open hAD (p k), ← analyticCalc_polynomial (p k) A]
      exact (hopt.2.2.2 _ (Complex.mem_rationalSubalgebraWithPoles_eval (closure D)ᶜ (p k))).trans
        (mul_le_mul_of_nonneg_left (uniformNormOn_le_add_of_norm_sub_lt hD_bdd.isCompact_closure
          Subset.rfl hf.continuousOn (by positivity) (hp_lt k)) (zero_le_one.trans hopt.2.2.1))
    have htend_rhs : Tendsto (fun k : ℕ ↦ optimalSpectralConst (closure D) A *
          (Complex.uniformNormOn f (closure D) + 1 / ((k : ℝ) + 1))) atTop
        (𝓝 (optimalSpectralConst (closure D) A * Complex.uniformNormOn f (closure D))) := by
      simpa only [one_div, add_zero] using
        (tendsto_const_nhds (x := optimalSpectralConst (closure D) A)).mul
          ((tendsto_const_nhds (x := Complex.uniformNormOn f (closure D))).add
            tendsto_one_div_add_atTop_nhds_zero_nat)
    exact le_of_tendsto_of_tendsto htend_norm htend_rhs (Eventually.of_forall hbound_k)

/-- **Mergelyan disk-algebra supremum characterization**: for `[Nontrivial n]` and any bounded
convex open domain `D ⊆ ℂ` containing `spectrum ℂ A`, `optimalSpectralConst (closure D) A`
equals the supremum of `‖holoCalc D f A‖` over all `f ∈ A(D)` with
`uniformNormOn f (closure D) ≤ 1`. -/
theorem optimalSpectralConst_closure_eq_sSup [Nontrivial n] {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) {A : Matrix n n ℂ}
    (hAD : spectrum ℂ A ⊆ D) :
    optimalSpectralConst (closure D) A =
      sSup {r : ℝ | ∃ f : ℂ → ℂ, DiffContOnCl ℂ f D ∧
        Complex.uniformNormOn f (closure D) ≤ 1 ∧ r = ‖holoCalc D f A‖} := by
  let S : Set ℝ := {r : ℝ | ∃ f : ℂ → ℂ, DiffContOnCl ℂ f D ∧
    Complex.uniformNormOn f (closure D) ≤ 1 ∧ r = ‖holoCalc D f A‖}
  have h1_mem : (1 : ℝ) ∈ S := ⟨fun _ ↦ 1, diffContOnCl_const,
    by rw [Complex.uniformNormOn_const (1 : ℂ) (nonempty_of_spectrum_subset hAD).closure, norm_one],
    by rw [holoCalc_one hD_open hAD, ← diagonal_one, l2_opNorm_diagonal]; simp⟩
  have hM_nn : 0 ≤ optimalSpectralConst (closure D) A :=
    zero_le_one.trans (one_le_optimalSpectralConst_closure hD_open hD_bdd hAD)
  have hS_le : ∀ r ∈ S, r ≤ optimalSpectralConst (closure D) A := by
    rintro r ⟨f, hf_dc, hf_u, rfl⟩
    exact (norm_holoCalc_le_optimalSpectralConst_closure hD_open hD_conv hD_bdd hAD hf_dc).trans
      (mul_le_of_le_one_right hM_nn hf_u)
  have hS_bdd : BddAbove S := ⟨optimalSpectralConst (closure D) A, hS_le⟩
  refine le_antisymm ?_ (csSup_le ⟨1, h1_mem⟩ hS_le)
  refine optimalSpectralConst_le_of_isCSpectralSet
    ((isCSpectralSet_iff_polynomial_of_convex hD_conv.closure (sSup S) A).mpr
      ⟨hD_bdd.isCompact_closure, hAD.trans subset_closure, le_csSup hS_bdd h1_mem, fun p ↦ ?_⟩)
  set u : ℝ := Complex.uniformNormOn (fun z ↦ p.eval z) (closure D)
  rcases (Complex.uniformNormOn_nonneg (fun z ↦ p.eval z) _).eq_or_lt with hu0 | hu_pos
  · have hu0' : u = 0 := hu0.symm
    have hp0 : Set.EqOn (fun z ↦ p.eval z) (fun _ ↦ 0) D := fun z hz ↦
      norm_le_zero_iff.mp ((Complex.norm_le_uniformNormOn_of_isCompact hD_bdd.isCompact_closure
        p.continuous.continuousOn (subset_closure hz)).trans hu0'.le)
    rw [hu0', mul_zero, ← holoCalc_polynomial hD_open hAD p,
      holoCalc_congr hD_open hAD hp0, holoCalc_const 0 hD_open hAD, zero_smul, norm_zero]
  · let f : ℂ → ℂ := fun z ↦ ((u⁻¹ : ℝ) : ℂ) * p.eval z
    have hf_u : Complex.uniformNormOn f (closure D) ≤ 1 :=
      Complex.uniformNormOn_le_of_forall_le zero_le_one fun z hz ↦ by
        have hle := Complex.norm_le_uniformNormOn_of_isCompact hD_bdd.isCompact_closure
          p.continuous.continuousOn hz
        dsimp only [f]; rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
        exact (inv_mul_le_iff₀ hu_pos).mpr (by linarith)
    have hle_sup : ‖holoCalc D f A‖ ≤ sSup S :=
      le_csSup hS_bdd ⟨f, (p.differentiable.const_mul _).diffContOnCl, hf_u, rfl⟩
    have hcalc : holoCalc D f A = ((u⁻¹ : ℝ) : ℂ) • Polynomial.aeval A p := by
      dsimp only [f]; rw [holoCalc_smul, holoCalc_polynomial hD_open hAD p]
    rw [hcalc, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)] at hle_sup
    rw [mul_comm]; exact (inv_mul_le_iff₀ hu_pos).mp hle_sup

/-- A compact spectral set with optimal spectral constant `> 1` forces `Nontrivial n`. -/
theorem nontrivial_of_one_lt_optimalSpectralConst {K : Set ℂ} (hK : IsCompact K)
    {A : Matrix n n ℂ} (hAK : spectrum ℂ A ⊆ K) (hM : 1 < optimalSpectralConst K A) :
    Nontrivial n := by
  by_contra hnot; have hsub : Subsingleton n := not_nontrivial_iff_subsingleton.mp hnot
  have h1 : IsCSpectralSet K 1 A := by
    refine isCSpectralSet_iff.mpr ⟨hK, hAK, le_rfl, fun f hf ↦ ?_⟩
    rcases isEmpty_or_nonempty n with hem | ⟨⟨i₀⟩⟩
    · have h0 : analyticCalc f A = 0 := by ext i; exact isEmptyElim i
      rw [h0, norm_zero, one_mul]; exact Complex.uniformNormOn_nonneg f K
    · have hA_diag : A = diagonal (fun _ ↦ A i₀ i₀) := by
        ext i j; rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀, diagonal_apply_eq]
      have hspec_mem : A i₀ i₀ ∈ spectrum ℂ A := by
        rw [spectrum.mem_iff]
        have hzero : algebraMap ℂ (Matrix n n ℂ) (A i₀ i₀) - A = 0 := by
          ext i j; rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀]
          simp [Algebra.algebraMap_eq_smul_one]
        rw [hzero]; rintro ⟨u, hu⟩
        have h1 := congrFun (congrFun (hu ▸ u.mul_inv) i₀) i₀; simp at h1
      have hcalc_diag : analyticCalc f A = diagonal (fun _ ↦ f (A i₀ i₀)) := by
        conv_lhs => rw [hA_diag]
        exact analyticCalc_diagonal fun _ ↦
          Complex.analyticOnNhd_of_mem_rationalSubalgebraWithPoles hf _
            (by simpa using hAK hspec_mem)
      rw [hcalc_diag, l2_opNorm_diagonal, one_mul]
      have hnorm_pi : ‖fun _ : n ↦ f (A i₀ i₀)‖ = ‖f (A i₀ i₀)‖ :=
        le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ le_rfl)
          (norm_le_pi_norm (fun _ : n ↦ f (A i₀ i₀)) i₀)
      rw [hnorm_pi]
      exact Complex.norm_le_uniformNormOn_of_isCompact hK
        ((Complex.analyticOnNhd_of_mem_rationalSubalgebraWithPoles hf).continuousOn.mono (by simp))
        (hAK hspec_mem)
  linarith [optimalSpectralConst_le_of_isCSpectralSet h1]

end ConvexOptimalConstant

end Matrix

end
