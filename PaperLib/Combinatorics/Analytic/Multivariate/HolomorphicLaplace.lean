module

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Combinatorics.Analytic.Multivariate.LaplaceMethod
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.Polynomial.SymmetricPower
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Sym.Basic

/-!
# Spectral Square-Root Homotopy and Cube Contour Deformation

Principal square-root eigenvalue products for complex matrices, slit-plane spectral confinement
under positive-semidefinite real parts, homotopy evaluation of complex symmetric Gaussian
integrals, and holomorphic contour deformation on real coordinate cubes.

## Main declarations

- `Matrix.principalEigSqrtProd`, `Matrix.principalEigSqrtProd_def`,
  `Matrix.sq_principalEigSqrtProd`, `Matrix.principalEigSqrtProd_ne_zero`: product of principal
  complex square roots of characteristic-polynomial roots and its determinant square identity.
- `Matrix.mem_slitPlane_of_mem_charpoly_roots_of_re_posSemidef`,
  `Matrix.continuousOn_principalEigSqrtProd`: slit-plane confinement for non-singular complex
  symmetric matrices with positive-semidefinite real part and continuity of
  `Matrix.principalEigSqrtProd` on the slit-plane spectral locus.
- `Matrix.posDef_lower_quad`, `Matrix.complexGaussianIntegral_eq_div_principalEigSqrtProd`:
  positive-definite quadratic lower bound and evaluation of `Matrix.complexGaussianIntegral` in
  terms of `Matrix.principalEigSqrtProd` for complex symmetric matrices with positive-definite real
  part.
- `Complex.eq_of_continuousOn_Icc_of_sq_eq`, `Complex.integral_cube_contour_deform_eq`:
  continuous square-root branch sign locking on compact intervals and Stokes contour deformation for
  holomorphic integrands on coordinate cubes.

## Formalization notes

None.

## References

* Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, Vlady Ravelomanana, *Probability
  of a Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*,
  arXiv:2505.06028 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Asymptotics Set Metric
open scoped Topology Matrix

namespace Complex

/-- A continuous function on $[a, b]$ with $q(t)^2 = c^2 \neq 0$ throughout and $q(a) = c$
satisfies $q(t) = c$ for every $t \in [a, b]$. -/
theorem eq_of_continuousOn_Icc_of_sq_eq {a b : ℝ} {q : ℝ → ℂ} {c : ℂ}
    (hc : c ≠ 0) (hcont : ContinuousOn q (Set.Icc a b))
    (hsq : ∀ t ∈ Set.Icc a b, q t ^ 2 = c ^ 2) (hqa : q a = c)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : q t = c := by
  by_contra hqt
  have hpm : ∀ s ∈ Set.Icc a b, q s = c ∨ q s = -c :=
    fun s hs ↦ sq_eq_sq_iff_eq_or_eq_neg.mp (hsq s hs)
  have hqt_neg : q t = -c := (hpm t ht).resolve_left hqt
  let f : ℝ → ℝ := fun s ↦ ‖q s - c‖
  have hf_cont : ContinuousOn f (Set.Icc a t) :=
    continuous_norm.comp_continuousOn
      ((hcont.mono (Set.Icc_subset_Icc_right ht.2)).sub continuousOn_const)
  have hfa : f a = 0 := by simp [f, hqa]
  have hft : f t = 2 * ‖c‖ := by
    simp only [f, hqt_neg, show -c - c = (-2 : ℂ) * c by ring, norm_mul]
    norm_num
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hmem : ‖c‖ ∈ Set.Icc (f a) (f t) := by
    rw [hfa, hft]; exact ⟨hc_pos.le, by linarith⟩
  obtain ⟨s, hs_at, hfs⟩ := intermediate_value_Icc ht.1 hf_cont hmem
  have hs_ab : s ∈ Set.Icc a b := ⟨hs_at.1, hs_at.2.trans ht.2⟩
  rcases hpm s hs_ab with hsc | hsneg
  · have : f s = 0 := by simp [f, hsc]
    linarith
  · have : f s = 2 * ‖c‖ := by
      simp only [f, hsneg, show -c - c = (-2 : ℂ) * c by ring, norm_mul]
      norm_num
    linarith

end Complex

namespace Matrix

/-! ### Principal Eigenvalue Square-Root Product and Slit-Plane Continuity -/

/-- Product of the principal complex square roots $z^{1 / 2}$ over the roots $z$ of the
characteristic polynomial of $H \in \mathbb{C}^{d \times d}$, counted with multiplicity. -/
noncomputable def principalEigSqrtProd {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  (H.charpoly.roots.map (fun z : ℂ ↦ z ^ (1 / 2 : ℂ))).prod

/-- Unfolding definition of `Matrix.principalEigSqrtProd`. -/
theorem principalEigSqrtProd_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) :
    H.principalEigSqrtProd = (H.charpoly.roots.map (fun z : ℂ ↦ z ^ (1 / 2 : ℂ))).prod := by
  rfl

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; rw [Complex.zero_cpow (by norm_num), zero_pow two_ne_zero]
  · rw [sq, ← Complex.cpow_add _ _ hz, add_halves, Complex.cpow_one]

private lemma multiset_map_cpow_half_prod_sq (m : Multiset ℂ) :
    ((m.map (fun z : ℂ ↦ z ^ (1 / 2 : ℂ))).prod) ^ 2 = m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons, mul_pow, cpow_half_sq, ih]

/-- For every complex matrix $H \in \mathbb{C}^{d \times d}$, the square of
`Matrix.principalEigSqrtProd` equals $\det H$. -/
theorem sq_principalEigSqrtProd {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) :
    H.principalEigSqrtProd ^ 2 = H.det := by
  rw [principalEigSqrtProd_def, multiset_map_cpow_half_prod_sq,
    ← Matrix.det_eq_prod_roots_charpoly H]

/-- Non-vanishing of `Matrix.principalEigSqrtProd` when $\det H \neq 0$. -/
theorem principalEigSqrtProd_ne_zero {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.det ≠ 0) :
    H.principalEigSqrtProd ≠ 0 :=
  fun h0 ↦ hH (by rw [← sq_principalEigSqrtProd H, h0, zero_pow two_ne_zero])

/-- Every root of the characteristic polynomial of a non-singular complex symmetric matrix $H$
whose entrywise real part $\mathrm{Re}\,H$ is positive semidefinite lies in `Complex.slitPlane`. -/
theorem mem_slitPlane_of_mem_charpoly_roots_of_re_posSemidef {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH_symm : H.IsSymm)
    (hP : (H.map Complex.re).PosSemidef) (hdet : H.det ≠ 0)
    {z : ℂ} (hz : z ∈ H.charpoly.roots) : z ∈ Complex.slitPlane := by
  have hz_ne : z ≠ 0 := fun h0 ↦ hdet <| by
    rw [Matrix.det_eq_prod_roots_charpoly H]
    exact Multiset.prod_eq_zero (h0 ▸ hz)
  have hz_root : Polynomial.IsRoot H.charpoly z :=
    (Polynomial.mem_roots H.charpoly_monic.ne_zero).mp hz
  have hdet_sub : (Matrix.diagonal (fun _ : Fin d ↦ z) - H).det = 0 := by
    simpa [Polynomial.IsRoot, Matrix.eval_charpoly] using hz_root
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_sub
  have hv_eig : H *ᵥ v = z • v := by
    have hsub : Matrix.diagonal (fun _ : Fin d ↦ z) *ᵥ v - H *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hv_ker
    have hdiag : Matrix.diagonal (fun _ : Fin d ↦ z) *ᵥ v = z • v := by
      ext j; simp [Matrix.mulVec_diagonal]
    exact (sub_eq_zero.mp (hdiag ▸ hsub)).symm
  let x : Fin d → ℝ := fun j ↦ (v j).re
  let y : Fin d → ℝ := fun j ↦ (v j).im
  let P : Matrix (Fin d) (Fin d) ℝ := H.map Complex.re
  let Q : Matrix (Fin d) (Fin d) ℝ := H.map Complex.im
  have hQ_symm : ∀ j k : Fin d, Q j k = Q k j := fun j k ↦
    congr_arg Complex.im (congr_fun (congr_fun hH_symm.symm j) k)
  have hnorm_pos : 0 < ∑ j : Fin d, (x j ^ 2 + y j ^ 2) := by
    have hex : ∃ j₀ : Fin d, v j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hj₀_pos : 0 < x j₀ ^ 2 + y j₀ ^ 2 := by
      have hre_im : x j₀ ≠ 0 ∨ y j₀ ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact hj₀ (Complex.ext hboth.1 hboth.2)
      rcases hre_im with hx0 | hy0
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy0)
    exact lt_of_lt_of_le hj₀_pos
      (Finset.single_le_sum (fun j _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ j₀))
  let S : ℂ := ∑ j : Fin d, star (v j) * (H *ᵥ v) j
  have hS_eig : S.re = z.re * ∑ j : Fin d, (x j ^ 2 + y j ^ 2) := by
    have hS_eq : S = z * ((∑ j : Fin d, (x j ^ 2 + y j ^ 2) : ℝ) : ℂ) := by
      simp only [S, hv_eig, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hvj : v j = (x j : ℂ) + Complex.I * (y j : ℂ) := by
        rw [mul_comm Complex.I]; exact (Complex.re_add_im (v j)).symm
      have hsvj : star (v j) = (x j : ℂ) - Complex.I * (y j : ℂ) := by
        rw [hvj]; simp [sub_eq_add_neg, mul_comm]
      rw [hsvj, hvj]
      calc ((x j : ℂ) - Complex.I * (y j : ℂ)) * (z * ((x j : ℂ) + Complex.I * (y j : ℂ)))
          = z * ((x j : ℂ) ^ 2 - Complex.I * Complex.I * (y j : ℂ) ^ 2) := by ring
        _ = z * ↑(x j ^ 2 + y j ^ 2) := by
              rw [Complex.I_mul_I]; push_cast; ring
    rw [hS_eq, mul_comm z, Complex.re_ofReal_mul, mul_comm]
  have hS_quad : S.re = x ⬝ᵥ (P *ᵥ x) + y ⬝ᵥ (P *ᵥ y) := by
    have hS_sum : S.re = ∑ j : Fin d, ∑ k : Fin d,
        (P j k * x j * x k + P j k * y j * y k +
          (Q j k * y j * x k - Q j k * x j * y k)) := by
      simp only [S, Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [P, Q, Matrix.map_apply, x, y, Complex.star_def, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have hQ_cancel : (∑ j : Fin d, ∑ k : Fin d, (Q j k * y j * x k - Q j k * x j * y k)) = 0 := by
      simp_rw [Finset.sum_sub_distrib, sub_eq_zero]
      nth_rw 1 [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hQ_symm k j]; ring
    have hP_x : (∑ j : Fin d, ∑ k : Fin d, P j k * x j * x k) = x ⬝ᵥ (P *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hP_y : (∑ j : Fin d, ∑ k : Fin d, P j k * y j * y k) = y ⬝ᵥ (P *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hS_sum]
    simp_rw [Finset.sum_add_distrib]
    rw [hQ_cancel, add_zero, hP_x, hP_y]
  have hS_nonneg : 0 ≤ S.re := by
    rw [hS_quad]
    have hx_nn : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by simpa using hP.dotProduct_mulVec_nonneg x
    have hy_nn : 0 ≤ y ⬝ᵥ (P *ᵥ y) := by simpa using hP.dotProduct_mulVec_nonneg y
    linarith
  have hz_re_nonneg : 0 ≤ z.re :=
    nonneg_of_mul_nonneg_left (hS_eig ▸ hS_nonneg) hnorm_pos
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · refine Or.inl (lt_of_le_of_ne hz_re_nonneg fun hre ↦ hz_ne ?_)
    exact Complex.ext hre.symm him
  · exact Or.inr him

private lemma continuous_sym_prod (d : ℕ) :
    Continuous (fun s : Sym ℂ d ↦ (s : Multiset ℂ).prod) := by
  rw [Sym.continuous_iff_comp_ofFn]
  have heq : ((fun s : Sym ℂ d ↦ (s : Multiset ℂ).prod) ∘ Sym.ofFn) =
      fun f : Fin d → ℂ ↦ ∏ i : Fin d, f i := by
    ext f
    simp [Sym.coe_ofFn, List.prod_ofFn]
  rw [heq]
  exact continuous_finsetProd Finset.univ fun i _ ↦ continuous_apply i

/-- `Matrix.principalEigSqrtProd` is continuous on the open set of matrices whose characteristic
roots all lie in `Complex.slitPlane`. -/
theorem continuousOn_principalEigSqrtProd (d : ℕ) :
    ContinuousOn (principalEigSqrtProd (d := d))
      {H : Matrix (Fin d) (Fin d) ℂ | ∀ z ∈ H.charpoly.roots, z ∈ Complex.slitPlane} := by
  classical
  let S : Set (Matrix (Fin d) (Fin d) ℂ) :=
    {H | ∀ z ∈ H.charpoly.roots, z ∈ Complex.slitPlane}
  let rMap : Matrix (Fin d) (Fin d) ℂ → Sym ℂ d :=
    fun M ↦ (Sym.coeffHomeomorph ℂ d).symm (fun i : Fin d ↦ M.charpoly.coeff i)
  have hrMap_cont : Continuous rMap :=
    (Sym.coeffHomeomorph ℂ d).symm.continuous.comp
      (continuous_pi fun i ↦ Matrix.continuous_charpoly_coeff (k := (i : ℕ)))
  have hrMap_coe : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      ((rMap M : Sym ℂ d) : Multiset ℂ) = M.charpoly.roots := fun M ↦ by
    simp only [rMap, Sym.coeffHomeomorph_symm_apply]
    exact Sym.coeffEquiv_symm_coeff_of_monic M.charpoly_monic (by simp [Fintype.card_fin])
  let ι : ↥Complex.slitPlane → ℂ := Subtype.val
  have hemb : Topology.IsOpenEmbedding (Sym.map ι : Sym ↥Complex.slitPlane d → Sym ℂ d) :=
    Sym.isOpenEmbedding_map Complex.isOpen_slitPlane.isOpenEmbedding_subtypeVal
  have hmem_range : ∀ H : S,
      rMap H.val ∈ Set.range (Sym.map ι : Sym ↥Complex.slitPlane d → Sym ℂ d) :=
    fun H ↦ (Sym.mem_range_map ι).mpr fun z hz ↦ by
      have hz' : z ∈ H.val.charpoly.roots := by
        rw [← hrMap_coe H.val]; exact hz
      exact ⟨⟨z, H.property z hz'⟩, rfl⟩
  let lift : S → Sym ↥Complex.slitPlane d := fun H ↦ (hmem_range H).choose
  have hlift_spec : ∀ H : S, Sym.map ι (lift H) = rMap H.val :=
    fun H ↦ (hmem_range H).choose_spec
  have hlift_cont : Continuous lift := by
    rw [hemb.isInducing.continuous_iff]
    have hcomp : (Sym.map ι ∘ lift) = rMap ∘ Subtype.val := funext hlift_spec
    rw [hcomp]
    exact hrMap_cont.comp continuous_subtypeVal
  let σ : ↥Complex.slitPlane → ℂ := fun w ↦ (w : ℂ) ^ (1 / 2 : ℂ)
  have hσ_cont : Continuous σ :=
    continuousOn_iff_continuous_domRestrict.mp
      (fun z hz ↦ (continuousAt_cpow_const hz).continuousWithinAt)
  have hcomp_cont : Continuous (fun H : S ↦ ((Sym.map σ (lift H) : Sym ℂ d) : Multiset ℂ).prod) :=
    (continuous_sym_prod d).comp ((Sym.continuous_map hσ_cont).comp hlift_cont)
  rw [continuousOn_iff_continuous_domRestrict]
  refine hcomp_cont.congr fun H ↦ ?_
  have hmap_eq : ((Sym.map σ (lift H) : Sym ℂ d) : Multiset ℂ) =
      H.val.charpoly.roots.map (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) := by
    calc ((Sym.map σ (lift H) : Sym ℂ d) : Multiset ℂ)
        = ((lift H : Sym ↥Complex.slitPlane d) : Multiset ↥Complex.slitPlane).map σ := rfl
      _ = (((lift H : Sym ↥Complex.slitPlane d) : Multiset ↥Complex.slitPlane).map ι).map
            (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) :=
          (Multiset.map_map (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) ι
            (lift H : Sym ↥Complex.slitPlane d)).symm
      _ = ((Sym.map ι (lift H) : Sym ℂ d) : Multiset ℂ).map (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) := rfl
      _ = H.val.charpoly.roots.map (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) := by
            rw [hlift_spec H, hrMap_coe H.val]
  simp only [Set.domRestrict_apply, principalEigSqrtProd_def, hmap_eq]

/-! ### Homotopy Evaluation of Complex Symmetric Gaussian Integrals -/

private lemma principalEigSqrtProd_one (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℂ).principalEigSqrtProd = 1 := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal (fun _ : Fin d ↦ (1 : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hcp : (1 : Matrix (Fin d) (Fin d) ℂ).charpoly = (Polynomial.X - 1) ^ d := by
    rw [h1, Matrix.charpoly_diagonal]; simp
  rw [principalEigSqrtProd_def, hcp, Polynomial.roots_pow,
    show (1 : Polynomial ℂ) = Polynomial.C 1 by simp, Polynomial.roots_X_sub_C,
    Multiset.map_nsmul, Multiset.map_singleton, Multiset.prod_nsmul]
  simp

/-- Uniform quadratic lower bound $c \sum_j x_j^2 \le x^{\mathsf{T}} P x$ for a real symmetric
positive-definite matrix $P \in \mathbb{R}^{d \times d}$. -/
theorem posDef_lower_quad {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) :
    ∃ c > 0, ∀ x : Fin d → ℝ, c * ∑ j : Fin d, x j ^ 2 ≤ x ⬝ᵥ (P *ᵥ x) := by
  by_cases hd : d = 0
  · subst hd; exact ⟨1, zero_lt_one, fun _ ↦ by simp [dotProduct]⟩
  · have hne : (Metric.sphere (0 : Fin d → ℝ) 1).Nonempty := by
      have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
      refine ⟨fun _ ↦ 1, ?_⟩
      simp
    have hcont : Continuous (fun x : Fin d → ℝ ↦ x ⬝ᵥ (P *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_apply i).mul (continuous_const.mul (continuous_apply j))
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn hne hcont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀_mem
    have hα_pos : 0 < x₀ ⬝ᵥ (P *ᵥ x₀) := by simpa using hP.dotProduct_mulVec_pos hx₀_ne
    let c : ℝ := (x₀ ⬝ᵥ (P *ᵥ x₀)) / (d : ℝ)
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    refine ⟨c, div_pos hα_pos hd_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [dotProduct]
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : Fin d → ℝ := ‖x‖⁻¹ • x
      have hu_sph : u ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hnx_pos.ne']
      have hmin_u : x₀ ⬝ᵥ (P *ᵥ x₀) ≤ u ⬝ᵥ (P *ᵥ u) := hx₀_min hu_sph
      have hu_quad : u ⬝ᵥ (P *ᵥ u) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ (P *ᵥ x)) := by
        simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      have hx_quad : (x₀ ⬝ᵥ (P *ᵥ x₀)) * ‖x‖ ^ 2 ≤ x ⬝ᵥ (P *ᵥ x) := by
        have hmul := mul_le_mul_of_nonneg_right hmin_u (sq_nonneg ‖x‖)
        rw [hu_quad, mul_right_comm, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hnx_pos.ne'),
          one_mul] at hmul
        exact hmul
      have hsum_le : ∑ j : Fin d, x j ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
        calc ∑ j : Fin d, x j ^ 2 ≤ ∑ _ : Fin d, ‖x‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                have hj := norm_le_pi_norm x j
                rw [Real.norm_eq_abs] at hj
                exact (sq_abs (x j)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hj 2)
          _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
      calc c * ∑ j : Fin d, x j ^ 2
          ≤ c * ((d : ℝ) * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (div_nonneg hα_pos.le hd_pos.le)
        _ = (x₀ ⬝ᵥ (P *ᵥ x₀)) * ‖x‖ ^ 2 := by simp only [c]; field_simp [hd_pos.ne']
        _ ≤ x ⬝ᵥ (P *ᵥ x) := hx_quad

/-- For a complex symmetric matrix $H \in \mathbb{C}^{d \times d}$ with positive-definite real part
$\mathrm{Re}\,H$, the complex Gaussian integral equals
$(2\pi)^{d / 2} / \mathrm{principalEigSqrtProd}(H)$. -/
theorem complexGaussianIntegral_eq_div_principalEigSqrtProd {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH_symm : H.IsSymm)
    (hP : (H.map Complex.re).PosDef) :
    H.complexGaussianIntegral =
      (2 * Real.pi : ℂ) ^ ((d : ℝ) / 2 : ℂ) / H.principalEigSqrtProd := by
  let P : Matrix (Fin d) (Fin d) ℝ := H.map Complex.re
  obtain ⟨c_P, hcP_pos, hP_low⟩ := posDef_lower_quad hP
  let c : ℝ := min 1 c_P
  have hc_pos : 0 < c := lt_min zero_lt_one hcP_pos
  let γ : ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun t ↦ ((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (t : ℂ) • H
  have hγ_cont : Continuous γ :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
      continuous_const).add (Complex.continuous_ofReal.smul continuous_const)
  have hγ_symm : ∀ t : ℝ, (γ t).IsSymm := fun t ↦ by
    change (γ t)ᵀ = γ t
    simp [γ, Matrix.transpose_add, Matrix.transpose_smul, hH_symm.eq]
  have hγ_re_eq : ∀ t : ℝ,
      (γ t).map Complex.re = (1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ) + t • P :=
    fun t ↦ by
      ext j k
      by_cases hjk : j = k <;> simp [γ, P, hjk]
  have hγ_quad_low : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : Fin d → ℝ,
      c * ∑ j : Fin d, u j ^ 2 ≤ u ⬝ᵥ (((γ t).map Complex.re) *ᵥ u) := fun t ht u ↦ by
    rw [hγ_re_eq t, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hu1 : u ⬝ᵥ u = ∑ j : Fin d, u j ^ 2 := by simp [dotProduct, sq]
    rw [hu1]
    have hc1 : c ≤ 1 := min_le_left 1 c_P
    have hc2 : c ≤ c_P := min_le_right 1 c_P
    have hsum_nn : 0 ≤ ∑ j : Fin d, u j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : (1 - t) * (c * ∑ j, u j ^ 2) ≤ (1 - t) * ∑ j, u j ^ 2 :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hc1 hsum_nn).trans_eq (one_mul _)) (sub_nonneg.mpr ht.2)
    have h2 : t * (c * ∑ j, u j ^ 2) ≤ t * (u ⬝ᵥ (P *ᵥ u)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hc2 hsum_nn).trans (hP_low u)) ht.1
    linarith
  have hγ_posDef : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((γ t).map Complex.re).PosDef := fun t ht ↦ by
    have hherm : ((γ t).map Complex.re).IsHermitian := by
      rw [hγ_re_eq t]
      exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (1 - t))).add
        (hP.isHermitian.smul (IsSelfAdjoint.all t))
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun u hu ↦ ?_
    have hex : ∃ j₀ : Fin d, u j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hpos_sum : 0 < ∑ j : Fin d, u j ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
    exact lt_of_lt_of_le (mul_pos hc_pos hpos_sum) (by simpa using hγ_quad_low t ht u)
  have hG_cont : ContinuousOn (fun t : ℝ ↦ (γ t).complexGaussianIntegral) (Set.Icc 0 1) := by
    let F : ℝ → (Fin d → ℝ) → ℂ := fun t u ↦
      Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, γ t j k * (u j : ℂ) * (u k : ℂ))
    let bound : (Fin d → ℝ) → ℝ := fun u ↦ Real.exp (-(c / 2) * ∑ j : Fin d, u j ^ 2)
    have hbound_int : Integrable bound := by
      rw [show bound = fun u : Fin d → ℝ ↦ ∏ j : Fin d, Real.exp (-(c / 2) * u j ^ 2) by
        ext u; simp only [bound, ← Real.exp_sum, Finset.mul_sum]]
      exact Integrable.fintype_prod (f := fun (_ : Fin d) (s : ℝ) ↦ Real.exp (-(c / 2) * s ^ 2))
        fun _ ↦ integrable_exp_neg_mul_sq (by positivity)
    have hF_cont_u : ∀ t : ℝ, Continuous (F t) := fun t ↦
      Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
          ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))).mul
            (Complex.continuous_ofReal.comp (continuous_apply k)))))
    have hF_cont_t : ∀ u : Fin d → ℝ, Continuous (fun t : ℝ ↦ F t u) := fun u ↦
      Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
          ((((continuous_apply k).comp ((continuous_apply j).comp hγ_cont)).mul
            continuous_const).mul continuous_const)))
    have hF_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : Fin d → ℝ, ‖F t u‖ ≤ bound u := fun t ht u ↦ by
      simp only [F, bound, Complex.norm_exp, Real.exp_le_exp]
      have hre : (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, γ t j k * (u j : ℂ) * (u k : ℂ)).re =
          -(1 / 2 : ℝ) * (u ⬝ᵥ (((γ t).map Complex.re) *ᵥ u)) := by
        rw [show (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, γ t j k * (u j : ℂ) * (u k : ℂ)) =
          ((-(1 / 2 : ℝ) : ℝ) : ℂ) * ∑ j : Fin d, ∑ k : Fin d, γ t j k * (u j : ℂ) * (u k : ℂ) by
            push_cast; ring, Complex.re_ofReal_mul]
        congr 1
        simp only [Complex.re_sum, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.ofReal_im, mul_zero, sub_zero, mul_zero, sub_zero]
        ring
      rw [hre]
      linarith [hγ_quad_low t ht u]
    intro t₀ _
    rw [ContinuousWithinAt]
    simp_rw [Matrix.complexGaussianIntegral_def]
    exact tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun t ↦ (hF_cont_u t).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun t ht ↦ Eventually.of_forall (hF_le t ht))
      hbound_int
      (Eventually.of_forall fun u ↦ (hF_cont_t u).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hγ_slit : Set.MapsTo γ (Set.Icc 0 1)
      {M : Matrix (Fin d) (Fin d) ℂ | ∀ z ∈ M.charpoly.roots, z ∈ Complex.slitPlane} :=
    fun t ht _ hz ↦ mem_slitPlane_of_mem_charpoly_roots_of_re_posSemidef (hγ_symm t)
      (hγ_posDef t ht).posSemidef
      (complexGaussianIntegral_ne_zero_of_re_posDef (hγ_symm t) (hγ_posDef t ht)).2 hz
  have hE_cont : ContinuousOn (fun t : ℝ ↦ (γ t).principalEigSqrtProd) (Set.Icc 0 1) :=
    (continuousOn_principalEigSqrtProd d).comp hγ_cont.continuousOn hγ_slit
  let c₂pi : ℂ := (2 * Real.pi : ℂ) ^ ((d : ℝ) / 2 : ℂ)
  have hc₂pi_ne : c₂pi ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hc₂pi_sq : c₂pi ^ 2 = (2 * Real.pi : ℂ) ^ d := by
    have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := mul_nonneg zero_le_two Real.pi_pos.le
    rw [show c₂pi = ((2 * Real.pi : ℝ) : ℂ) ^ (((d : ℝ) / 2 : ℝ) : ℂ) by
          simp [c₂pi, Complex.ofReal_mul],
      ← Complex.ofReal_cpow h2pi_nn, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul h2pi_nn, show (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) by push_cast; ring,
      Real.rpow_natCast, Complex.ofReal_pow]; simp
  let q : ℝ → ℂ := fun t ↦ (γ t).complexGaussianIntegral * (γ t).principalEigSqrtProd / c₂pi
  have hq_cont : ContinuousOn q (Set.Icc 0 1) :=
    (hG_cont.mul hE_cont).div_const c₂pi
  have hq_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, q t ^ 2 = (1 : ℂ) ^ 2 := fun t ht ↦ by
    have hdet_ne : (γ t).det ≠ 0 :=
      (complexGaussianIntegral_ne_zero_of_re_posDef (hγ_symm t) (hγ_posDef t ht)).2
    simp only [q, div_pow, mul_pow,
      sq_complexGaussianIntegral_of_re_posDef (hγ_symm t) (hγ_posDef t ht),
      sq_principalEigSqrtProd (γ t), hc₂pi_sq, one_pow]
    have h2pi_pow_ne : (2 * Real.pi : ℂ) ^ d ≠ 0 := hc₂pi_sq ▸ pow_ne_zero 2 hc₂pi_ne
    field_simp [hdet_ne, h2pi_pow_ne]
  have hq0 : q 0 = 1 := by
    have hγ0 : γ 0 = (1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal := by
      ext j k; by_cases hjk : j = k <;> simp [γ, hjk]
    have hone_posDef : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef :=
      Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun u hu ↦ by
        have hex : ∃ j₀ : Fin d, u j₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hu (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        simpa [dotProduct] using lt_of_lt_of_le (mul_self_pos.mpr hj₀)
          (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ j₀))
    have hG0 : (γ 0).complexGaussianIntegral = c₂pi := by
      rw [hγ0, complexGaussianIntegral_map_ofReal hone_posDef, Matrix.det_one, div_one]
      have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := mul_nonneg zero_le_two Real.pi_pos.le
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2pi_nn,
        show (d : ℝ) * (1 / 2 : ℝ) = (d : ℝ) / 2 by ring,
        Complex.ofReal_cpow h2pi_nn]
      simp [c₂pi]
    have hE0 : (γ 0).principalEigSqrtProd = 1 := by
      have hγ0' : γ 0 = 1 := by simp [γ]
      rw [hγ0', principalEigSqrtProd_one]
    simp [q, hG0, hE0, div_self hc₂pi_ne]
  have hq1 : q 1 = 1 :=
    Complex.eq_of_continuousOn_Icc_of_sq_eq one_ne_zero hq_cont hq_sq hq0 ⟨zero_le_one, le_refl 1⟩
  have hγ1 : γ 1 = H := by simp [γ]
  have hE1_ne : H.principalEigSqrtProd ≠ 0 :=
    principalEigSqrtProd_ne_zero (complexGaussianIntegral_ne_zero_of_re_posDef hH_symm hP).2
  simp only [q, hγ1] at hq1
  rw [div_eq_one_iff_eq hc₂pi_ne] at hq1
  exact eq_div_of_mul_eq hE1_ne hq1

end Matrix

namespace Complex

/-! ### Holomorphic Contour Deformation on Coordinate Cubes -/

private lemma det_updateRow_eq_sum_adjugate {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (b : Fin d) (v : Fin d → ℂ) :
    (A.updateRow b v).det = ∑ c : Fin d, A.adjugate c b * v c := by
  let B : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ if i = b then v j else 0
  have hsum : ∑ i : Fin d, (A.updateRow i (B i)).det = (A.updateRow b v).det := by
    rw [Finset.sum_eq_single b]
    · congr 1; ext i j; by_cases hi : i = b <;> simp [B, Matrix.updateRow_apply, hi]
    · intro i _ hi
      have hBi : B i = 0 := funext fun j ↦ by simp [B, hi]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [Matrix.updateRow_apply, hBi]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  rw [← hsum, Matrix.sum_det_updateRow_eq_trace_adjugate_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single b]
  · simp [B]
  · intro i _ hi; simp [B, hi]
  · intro hb; exact (hb (Finset.mem_univ b)).elim

private lemma sum_mul_det_updateRow_eq_mul_det {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℂ) (a : Fin d) :
    ∑ b : Fin d, A b a * (A.updateRow b v).det = v a * A.det := by
  simp_rw [det_updateRow_eq_sum_adjugate, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ c : Fin d,
      ∑ b : Fin d, A b a * (A.adjugate c b * v c) = v c * (A.adjugate * A) c a := fun c ↦ by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [h1, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hca; simp [hca]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f f' : ι → ℝ → ℂ} {t₀ : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i t₀) t₀) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t)
      (∑ i ∈ s, f' i t₀ * ∏ j ∈ s.erase i, f j t₀) t₀ := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s ha ih =>
    have hf_s : ∀ i ∈ s, HasDerivAt (f i) (f' i t₀) t₀ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := (hf a (Finset.mem_insert_self a s)).fun_mul (ih hf_s)
    have hfn : (fun t ↦ f a t * ∏ i ∈ s, f i t) = fun t ↦ ∏ i ∈ insert a s, f i t := by
      ext t; rw [Finset.prod_insert ha]
    rw [hfn] at hmul
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm,
      Finset.prod_insert (fun h ↦ ha (Finset.erase_subset i s h)), mul_left_comm]

private lemma hasDerivAt_det_of_rows {d : ℕ} {M M' : ℝ → Matrix (Fin d) (Fin d) ℂ} {s : ℝ}
    (hM : ∀ i j : Fin d, HasDerivAt (fun t ↦ M t i j) (M' s i j) s) :
    HasDerivAt (fun t ↦ (M t).det) (∑ i : Fin d, ((M s).updateRow i (M' s i)).det) s := by
  classical
  have hdet_eq : ∀ N : Matrix (Fin d) (Fin d) ℂ,
      N.det = ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ k : Fin d, N k (σ k) := fun N ↦ by
    rw [← Matrix.det_transpose N, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      HasDerivAt (fun t ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Fin d, M t k (σ k))
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ i : Fin d,
          M' s i (σ i) * ∏ k ∈ Finset.univ.erase i, M s k (σ k)) s := fun σ ↦
    (hasDerivAt_finset_prod Finset.univ (f := fun k t ↦ M t k (σ k))
      (f' := fun k t ↦ M' t k (σ k)) (fun k _ ↦ hM k (σ k))).const_mul
      ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hsum : HasDerivAt (fun t ↦ ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Fin d, M t k (σ k))
      (∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∑ i : Fin d,
        M' s i (σ i) * ∏ k ∈ Finset.univ.erase i, M s k (σ k)) s := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun σ t ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Fin d, M t k (σ k))
      (fun σ _ ↦ hterm σ)
  have hdet_fun : (fun t ↦ ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Fin d, M t k (σ k)) = fun t ↦ (M t).det := by
    ext t; exact (hdet_eq (M t)).symm
  rw [hdet_fun] at hsum
  refine hsum.congr_deriv ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hdet_eq ((M s).updateRow i (M' s i))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ
    (fun k ↦ ((M s).updateRow i (M' s i)) k (σ k)) (Finset.mem_univ i),
    Matrix.updateRow_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Matrix.updateRow_ne (Finset.mem_erase.mp hk).1]

private lemma insertNth_mem_Icc_cube {m : ℕ} {b : Fin (m + 1)} {u r : ℝ}
    {y : Fin m → ℝ} (hu : u ∈ Set.Icc (-r) r)
    (hy : y ∈ Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-r) r)) :
    (b.insertNth u y : Fin (m + 1) → ℝ) ∈
      Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Icc (-r) r) :=
  fun k _ ↦ by
    rcases eq_or_ne k b with rfl | hkb
    · simpa using hu
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkb
      simpa using hy j (Set.mem_univ j)

private lemma continuous_insertNth_prod {m : ℕ} (t : ℝ) (b : Fin (m + 1)) :
    Continuous (fun p : ℝ × (Fin m → ℝ) ↦ (t, (b.insertNth p.1 p.2 : Fin (m + 1) → ℝ))) := by
  refine continuous_const.prodMk (continuous_pi fun k ↦ ?_)
  rcases eq_or_ne k b with rfl | hkb
  · have heq : (fun p : ℝ × (Fin m → ℝ) ↦ (k.insertNth p.1 p.2 : Fin (m + 1) → ℝ) k) =
        Prod.fst := by ext p; simp [Fin.insertNth_apply_same]
    rw [heq]; exact continuous_fst
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkb
    have heq : (fun p : ℝ × (Fin m → ℝ) ↦
        (b.insertNth p.1 p.2 : Fin (m + 1) → ℝ) (b.succAbove j)) = fun p ↦ p.2 j := by
      ext p; simp [Fin.insertNth_apply_succAbove]
    rw [heq]; exact (continuous_apply j).comp continuous_snd

private lemma hasDerivAt_insertNth_pair {m : ℕ} (t : ℝ) (b : Fin (m + 1))
    (y : Fin m → ℝ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (t, (b.insertNth u y : Fin (m + 1) → ℝ)))
      ((0 : ℝ), (Pi.single b (1 : ℝ) : Fin (m + 1) → ℝ)) s := by
  have hcoord : ∀ k : Fin (m + 1),
      HasDerivAt (fun u : ℝ ↦ (b.insertNth u y : Fin (m + 1) → ℝ) k)
        ((Pi.single b (1 : ℝ) : Fin (m + 1) → ℝ) k) s := by
    intro k
    rcases eq_or_ne k b with rfl | hkb
    · have heq : (fun u : ℝ ↦ (k.insertNth u y : Fin (m + 1) → ℝ) k) = id := by
        ext u; simp [Fin.insertNth_apply_same]
      rw [heq]; exact (hasDerivAt_id s).congr_deriv (by simp)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkb
      have heq : (fun u : ℝ ↦ (b.insertNth u y : Fin (m + 1) → ℝ) (b.succAbove j)) =
          fun _ ↦ y j := by ext u; simp [Fin.insertNth_apply_succAbove]
      rw [heq]; exact (hasDerivAt_const s (y j)).congr_deriv (by simp [Fin.succAbove_ne b j])
  have hpi : HasDerivAt (fun u : ℝ ↦ (b.insertNth u y : Fin (m + 1) → ℝ))
      (Pi.single b (1 : ℝ)) s := by
    refine (hasFDerivAt_pi.mpr fun k ↦ (hcoord k).hasFDerivAt).hasDerivAt.congr_deriv ?_
    ext k; simp
  exact (hasDerivAt_const s t).prodMk hpi

/-- Stokes contour deformation on a real coordinate cube $[-r, r]^{m+1}$: if $F$ is holomorphic on
an open neighborhood $U$ containing a $C^2$ homotopy $\Phi([0, \varepsilon] \times [-r, r]^{m+1})$
from the real slice $\Phi(0, x) = x$ whose boundary faces satisfy $\partial_t \Phi(t, x) = 0$,
then $\int_{[-r, r]^{m+1}} F(\Phi(\varepsilon, x)) \det(\partial_x \Phi(\varepsilon, x)) \, dx =
\int_{[-r, r]^{m+1}} F(x) \, dx$. -/
theorem integral_cube_contour_deform_eq {m : ℕ} {U : Set (Fin (m + 1) → ℂ)}
    (hU : IsOpen U) {F : (Fin (m + 1) → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F U)
    {Φ : ℝ × (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℂ)} (hΦ : ContDiff ℝ 2 Φ)
    {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hΦ_mem : ∀ t ∈ Set.Icc (0 : ℝ) ε,
      ∀ x ∈ Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Icc (-r) r), Φ (t, x) ∈ U)
    (hΦ_zero : ∀ x : Fin (m + 1) → ℝ, Φ (0, x) = ofRealPi x)
    (hΦ_bdry : ∀ t ∈ Set.Icc (0 : ℝ) ε,
      ∀ x ∈ Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Icc (-r) r),
      ∀ b : Fin (m + 1), (x b = -r ∨ x b = r) → fderiv ℝ Φ (t, x) (1, 0) = 0) :
    ∫ x in Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Icc (-r) r),
        F (Φ (ε, x)) *
          (Matrix.of fun b a : Fin (m + 1) ↦ fderiv ℝ Φ (ε, x) (0, Pi.single b 1) a).det =
      ∫ x in Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Icc (-r) r),
        F (ofRealPi x) := by
  let d := m + 1
  let Qr : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-r) r
  let A : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℂ :=
    fun p ↦ Matrix.of fun b a ↦ fderiv ℝ Φ p (0, Pi.single b 1) a
  let v : ℝ × (Fin d → ℝ) → (Fin d → ℂ) := fun p ↦ fderiv ℝ Φ p (1, 0)
  let D : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun b p ↦ ((A p).updateRow b (v p)).det
  let G : ℝ × (Fin d → ℝ) → ℂ := fun p ↦ F (Φ p) * (A p).det
  let W : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun b p ↦ F (Φ p) * D b p
  let A_t : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℂ :=
    fun p ↦ Matrix.of fun c a ↦ fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, Pi.single c 1) a
  let dtG : ℝ × (Fin d → ℝ) → ℂ := fun p ↦
    fderiv ℂ F (Φ p) (v p) * (A p).det +
      F (Φ p) * ∑ c : Fin d, ((A p).updateRow c (A_t p c)).det
  let dxW : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun b p ↦
    fderiv ℂ F (Φ p) (A p b) * D b p +
      F (Φ p) * ∑ c : Fin d,
        (((A p).updateRow b (v p)).updateRow c
          (if c = b then A_t p b
           else fderiv ℝ (fderiv ℝ Φ) p (0, Pi.single b 1) (0, Pi.single c 1))).det
  have hΦ_diff : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hΦ_fderiv_cd : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (m := 1) (by norm_num)
  have hΦ_fderiv_diff : Differentiable ℝ (fderiv ℝ Φ) := hΦ_fderiv_cd.differentiable (by norm_num)
  have hΦ_fderiv_cont : Continuous (fderiv ℝ Φ) := hΦ_fderiv_cd.continuous
  have hΦ_snd_cont : Continuous (fderiv ℝ (fderiv ℝ Φ)) :=
    hΦ_fderiv_cd.continuous_fderiv (by norm_num)
  have hsymm : ∀ p : ℝ × (Fin d → ℝ), IsSymmSndFDerivAt ℝ Φ p :=
    fun p ↦ hΦ.contDiffAt.isSymmSndFDerivAt (by simp)
  have hF_diff : ∀ z ∈ U, DifferentiableAt ℂ F z :=
    fun z hz ↦ (hF z hz).differentiableAt
  have hF_fderiv_cont : ContinuousOn (fderiv ℂ F) U :=
    ((hF.contDiffOn (n := 2) hU.uniqueDiffOn).continuousOn_fderiv_of_isOpen hU (by norm_num))
  have hF_cont : ContinuousOn F U := hF.continuousOn
  have hG_hasDeriv_t : ∀ p : ℝ × (Fin d → ℝ), Φ p ∈ U →
      HasDerivAt (fun s : ℝ ↦ G (s, p.2)) (dtG p) p.1 := fun p hp ↦ by
    have hp_t : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : Fin d → ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hΦ_t : HasDerivAt (fun s : ℝ ↦ Φ (s, p.2)) (v p) p.1 :=
      (hΦ_diff p).hasFDerivAt.comp_hasDerivAt p.1 hp_t
    have hFΦ_t : HasDerivAt (fun s : ℝ ↦ F (Φ (s, p.2))) (fderiv ℂ F (Φ p) (v p)) p.1 := by
      have h1 :=
        (HasFDerivAt.restrictScalars ℝ (hF_diff (Φ p) hp).hasFDerivAt).comp_hasDerivAt p.1 hΦ_t
      simpa [Function.comp_def, Prod.eta] using h1
    have hA_t : ∀ c a : Fin d, HasDerivAt (fun s : ℝ ↦ A (s, p.2) c a) (A_t p c a) p.1 := by
      intro c a
      let ev₁ : ((ℝ × (Fin d → ℝ)) →L[ℝ] (Fin d → ℂ)) →L[ℝ] (Fin d → ℂ) :=
        ContinuousLinearMap.apply ℝ (Fin d → ℂ) (0, Pi.single c 1)
      let ev₂ : (Fin d → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj a
      exact (ev₂.hasFDerivAt.comp _ (ev₁.hasFDerivAt.comp _
        ((hΦ_fderiv_diff p).hasFDerivAt))).comp_hasDerivAt p.1 hp_t
    have hdet_t : HasDerivAt (fun s : ℝ ↦ (A (s, p.2)).det)
        (∑ c : Fin d, ((A p).updateRow c (A_t p c)).det) p.1 :=
      hasDerivAt_det_of_rows (M := fun s ↦ A (s, p.2)) (M' := fun s ↦ A_t (s, p.2)) hA_t
    exact hFΦ_t.mul hdet_t
  have hW_hasDeriv_x : ∀ (b : Fin d) (t : ℝ) (y : Fin m → ℝ) (s : ℝ),
      Φ (t, b.insertNth s y) ∈ U →
      HasDerivAt (fun u : ℝ ↦ W b (t, b.insertNth u y)) (dxW b (t, b.insertNth s y)) s := by
    intro b t y s hp
    let p : ℝ × (Fin d → ℝ) := (t, b.insertNth s y)
    have hp_x : HasDerivAt (fun u : ℝ ↦ (t, b.insertNth u y))
        ((0 : ℝ), (Pi.single b (1 : ℝ) : Fin d → ℝ)) s := hasDerivAt_insertNth_pair t b y s
    have hΦ_x : HasDerivAt (fun u : ℝ ↦ Φ (t, b.insertNth u y)) (A p b) s :=
      (hΦ_diff p).hasFDerivAt.comp_hasDerivAt s hp_x
    have hFΦ_x : HasDerivAt (fun u : ℝ ↦ F (Φ (t, b.insertNth u y)))
        (fderiv ℂ F (Φ p) (A p b)) s := by
      have h1 :=
        (HasFDerivAt.restrictScalars ℝ (hF_diff (Φ p) hp).hasFDerivAt).comp_hasDerivAt s hΦ_x
      simpa [Function.comp_def, p] using h1
    let M' : ℝ → Matrix (Fin d) (Fin d) ℂ := fun u ↦
      Matrix.of fun c a ↦
        if c = b then A_t (t, b.insertNth u y) b a
        else fderiv ℝ (fderiv ℝ Φ) (t, b.insertNth u y) (0, Pi.single b 1) (0, Pi.single c 1) a
    have hM_x : ∀ c a : Fin d,
        HasDerivAt (fun u : ℝ ↦ ((A (t, b.insertNth u y)).updateRow b (v (t, b.insertNth u y))) c a)
          (M' s c a) s := fun c a ↦ by
      by_cases hcb : c = b
      · simp only [hcb, Matrix.updateRow_self, M', Matrix.of_apply, ↓reduceIte, A_t]
        let ev₁ : ((ℝ × (Fin d → ℝ)) →L[ℝ] (Fin d → ℂ)) →L[ℝ] (Fin d → ℂ) :=
          ContinuousLinearMap.apply ℝ (Fin d → ℂ) (1, 0)
        let ev₂ : (Fin d → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj a
        have h1 := (ev₂.hasFDerivAt.comp _ (ev₁.hasFDerivAt.comp _
          ((hΦ_fderiv_diff p).hasFDerivAt))).comp_hasDerivAt s hp_x
        have hsym : fderiv ℝ (fderiv ℝ Φ) p (0, Pi.single b 1) (1, 0) a =
            fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, Pi.single b 1) a :=
          congr_fun (hsymm p (0, Pi.single b 1) (1, 0)) a
        exact h1.congr_deriv (by
          change fderiv ℝ (fderiv ℝ Φ) p (0, Pi.single b 1) (1, 0) a =
            fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, Pi.single b 1) a
          exact hsym)
      · simp only [Matrix.updateRow_ne hcb, M', Matrix.of_apply, hcb, ↓reduceIte, A]
        let ev₁ : ((ℝ × (Fin d → ℝ)) →L[ℝ] (Fin d → ℂ)) →L[ℝ] (Fin d → ℂ) :=
          ContinuousLinearMap.apply ℝ (Fin d → ℂ) (0, Pi.single c 1)
        let ev₂ : (Fin d → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj a
        exact (ev₂.hasFDerivAt.comp _ (ev₁.hasFDerivAt.comp _
          ((hΦ_fderiv_diff p).hasFDerivAt))).comp_hasDerivAt s hp_x
    have hdet_x := hasDerivAt_det_of_rows
      (M := fun u ↦ (A (t, b.insertNth u y)).updateRow b (v (t, b.insertNth u y)))
      (M' := M') hM_x
    have hM_row : ∀ c : Fin d, M' s c = if c = b then A_t p b else
        fderiv ℝ (fderiv ℝ Φ) p (0, Pi.single b 1) (0, Pi.single c 1) := fun c ↦ by
      funext a
      by_cases hcb : c = b <;> simp [M', Matrix.of_apply, p, hcb]
    exact (hFΦ_x.mul hdet_x).congr_deriv (by
      change _ = dxW b p
      dsimp only [dxW, D]
      simp only [hM_row, p])
  have hdiv_eq : ∀ p : ℝ × (Fin d → ℝ), dtG p = ∑ b : Fin d, dxW b p := fun p ↦ by
    simp only [dtG, dxW, Finset.sum_add_distrib]
    congr 1
    · let g : (Fin d → ℂ) →L[ℂ] ℂ := fderiv ℂ F (Φ p)
      have hg_expand : ∀ w : Fin d → ℂ, g w = ∑ a : Fin d, w a * g (Pi.single a 1) := fun w ↦ by
        have hw : w = ∑ a : Fin d, w a • Pi.single a (1 : ℂ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw]
        simp [map_sum, map_smul, smul_eq_mul]
      have hsum_b : ∀ b : Fin d,
          fderiv ℂ F (Φ p) (A p b) * D b p =
            ∑ a : Fin d, A p b a * fderiv ℂ F (Φ p) (Pi.single a 1) * D b p := fun b ↦ by
        change g (A p b) * D b p = _
        rw [hg_expand (A p b), Finset.sum_mul]
      rw [show fderiv ℂ F (Φ p) (v p) = g (v p) from rfl, hg_expand (v p), Finset.sum_mul]
      simp_rw [hsum_b]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsum_a : ∑ b : Fin d, A p b a * g (Pi.single a 1) * D b p =
          g (Pi.single a 1) * ∑ b : Fin d, A p b a * ((A p).updateRow b (v p)).det := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by simp only [D]; ring
      rw [hsum_a, sum_mul_det_updateRow_eq_mul_det]
      ring
    · rw [← Finset.mul_sum]; congr 1
      let T : Fin d → Fin d → ℂ := fun b c ↦
        (((A p).updateRow b (v p)).updateRow c
          (fderiv ℝ (fderiv ℝ Φ) p (0, Pi.single b 1) (0, Pi.single c 1))).det
      have hsplit : ∀ b : Fin d,
          (∑ c : Fin d, (((A p).updateRow b (v p)).updateRow c
            (if c = b then A_t p b
             else fderiv ℝ (fderiv ℝ Φ) p (0, Pi.single b 1) (0, Pi.single c 1))).det) =
          ((A p).updateRow b (A_t p b)).det + ∑ c ∈ Finset.univ.erase b, T b c := fun b ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
        congr 1
        · simp [Matrix.updateRow_idem]
        · refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
          simp [T, hcb]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hT_skew : ∀ b c : Fin d, b ≠ c → T b c = -T c b := fun b c hbc ↦ by
        have hsym : fderiv ℝ (fderiv ℝ Φ) p (0, Pi.single b 1) (0, Pi.single c 1) =
            fderiv ℝ (fderiv ℝ Φ) p (0, Pi.single c 1) (0, Pi.single b 1) :=
          hsymm p (0, Pi.single b 1) (0, Pi.single c 1)
        simp only [T, hsym]
        exact Matrix.det_updateRow_updateRow_swap (A p) b c (v p)
          (fderiv ℝ (fderiv ℝ Φ) p (0, Pi.single c 1) (0, Pi.single b 1)) hbc
      have hT_sum_zero : (∑ b : Fin d, ∑ c ∈ Finset.univ.erase b, T b c) = 0 := by
        have hsum_add : (∑ b : Fin d, ∑ c ∈ Finset.univ.erase b, T b c) +
            (∑ b : Fin d, ∑ c ∈ Finset.univ.erase b, T b c) = 0 := by
          have hfilter : ∀ f : Fin d → Fin d → ℂ,
              (∑ b : Fin d, ∑ c ∈ Finset.univ.erase b, f b c) =
              ∑ b : Fin d, ∑ c : Fin d, if b = c then 0 else f b c := fun f ↦
            Finset.sum_congr rfl fun b _ ↦ by
              rw [← Finset.add_sum_erase Finset.univ (fun c ↦ if b = c then (0 : ℂ) else f b c)
                (Finset.mem_univ b)]
              simp only [↓reduceIte, zero_add]
              exact Finset.sum_congr rfl fun c hc ↦
                (ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_erase.mp hc).1).symm
          rw [hfilter T]
          nth_rw 2 [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          by_cases hbc : b = c
          · subst hbc; simp
          · have hcb : c ≠ b := Ne.symm hbc
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbc),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hcb), hT_skew b c hbc, neg_add_cancel]
        have h2 : (2 : ℂ) * (∑ b : Fin d, ∑ c ∈ Finset.univ.erase b, T b c) = 0 := by
          linear_combination hsum_add
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [hT_sum_zero, add_zero]
  have hbox_compact : IsCompact (Set.Icc (0 : ℝ) ε ×ˢ Qr) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hΦ_maps : Set.MapsTo Φ (Set.Icc (0 : ℝ) ε ×ˢ Qr) U :=
    fun p hp ↦ hΦ_mem p.1 hp.1 p.2 hp.2
  have hA_cont : Continuous A :=
    continuous_pi fun b ↦ continuous_pi fun a ↦
      (continuous_apply a).comp
        (((ContinuousLinearMap.apply ℝ (Fin d → ℂ) (0, Pi.single b 1)).continuous).comp
          hΦ_fderiv_cont)
  have hA_row : ∀ i : Fin d, Continuous (fun p ↦ A p i) :=
    fun i ↦ (continuous_apply i).comp hA_cont
  have hv_cont : Continuous v :=
    ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) (1, 0)).continuous).comp hΦ_fderiv_cont
  have hAt_cont : Continuous A_t :=
    continuous_pi fun c ↦ continuous_pi fun a ↦
      (continuous_apply a).comp
        (((ContinuousLinearMap.apply ℝ (Fin d → ℂ) (0, Pi.single c 1)).continuous).comp
          (((ContinuousLinearMap.apply ℝ
            ((ℝ × (Fin d → ℝ)) →L[ℝ] (Fin d → ℂ)) (1, 0)).continuous).comp hΦ_snd_cont))
  have hAt_row : ∀ i : Fin d, Continuous (fun p ↦ A_t p i) :=
    fun i ↦ (continuous_apply i).comp hAt_cont
  have hFΦ_cont : ContinuousOn (fun p ↦ F (Φ p)) (Set.Icc (0 : ℝ) ε ×ˢ Qr) :=
    hF_cont.comp hΦ.continuous.continuousOn hΦ_maps
  have hdtG_cont : ContinuousOn dtG (Set.Icc (0 : ℝ) ε ×ˢ Qr) := by
    have h1 : ContinuousOn (fun p ↦ fderiv ℂ F (Φ p) (v p)) (Set.Icc (0 : ℝ) ε ×ˢ Qr) :=
      (hF_fderiv_cont.comp hΦ.continuous.continuousOn hΦ_maps).clm_apply hv_cont.continuousOn
    have h2 : Continuous (fun p ↦ (A p).det) :=
      (Matrix.differentiable_det (𝕜 := ℂ)).continuous.comp hA_cont
    have h3 : Continuous (fun p ↦ ∑ c : Fin d, ((A p).updateRow c (A_t p c)).det) :=
      continuous_finsetSum _ fun c _ ↦
        (Matrix.differentiable_det (𝕜 := ℂ)).continuous.comp
          (continuous_pi fun i ↦ by
            by_cases hic : i = c
            · subst hic; simpa [Matrix.updateRow_self] using hAt_row i
            · simpa [Matrix.updateRow_ne hic] using hA_row i)
    exact (h1.mul h2.continuousOn).add (hFΦ_cont.mul h3.continuousOn)
  have hdxW_cont : ∀ b : Fin d, ContinuousOn (dxW b) (Set.Icc (0 : ℝ) ε ×ˢ Qr) := fun b ↦ by
    have h1 : ContinuousOn (fun p ↦ fderiv ℂ F (Φ p) (A p b)) (Set.Icc (0 : ℝ) ε ×ˢ Qr) :=
      (hF_fderiv_cont.comp hΦ.continuous.continuousOn hΦ_maps).clm_apply
        (hA_row b).continuousOn
    have hD_cont : Continuous (D b) :=
      (Matrix.differentiable_det (𝕜 := ℂ)).continuous.comp
        (continuous_pi fun i ↦ by
          by_cases hib : i = b
          · subst hib; simpa [Matrix.updateRow_self] using hv_cont
          · simpa [Matrix.updateRow_ne hib] using hA_row i)
    have h3 : Continuous (fun p ↦ ∑ c : Fin d,
        (((A p).updateRow b (v p)).updateRow c
          (if c = b then A_t p b
           else fderiv ℝ (fderiv ℝ Φ) p (0, Pi.single b 1) (0, Pi.single c 1))).det) :=
      continuous_finsetSum _ fun c _ ↦
        (Matrix.differentiable_det (𝕜 := ℂ)).continuous.comp
          (continuous_pi fun i ↦ by
            by_cases hic : i = c
            · subst hic
              simp only [Matrix.updateRow_self]
              by_cases hcb : i = b
              · subst hcb; simpa using hAt_row i
              · simp only [hcb, ↓reduceIte]
                exact ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) (0, Pi.single i 1)).continuous).comp
                  (((ContinuousLinearMap.apply ℝ ((ℝ × (Fin d → ℝ)) →L[ℝ] (Fin d → ℂ))
                    (0, Pi.single b 1)).continuous).comp hΦ_snd_cont)
            · simp only [Matrix.updateRow_ne hic]
              by_cases hib : i = b
              · subst hib; simpa [Matrix.updateRow_self] using hv_cont
              · simpa [Matrix.updateRow_ne hib] using hA_row i)
    exact (h1.mul hD_cont.continuousOn).add (hFΦ_cont.mul h3.continuousOn)
  have hspatial_zero : ∀ t ∈ Set.Icc (0 : ℝ) ε, ∫ x in Qr, dtG (t, x) = 0 := fun t ht ↦ by
    have hint_b : ∀ b : Fin d, IntegrableOn (fun x ↦ dxW b (t, x)) Qr := fun b ↦
      ((hdxW_cont b).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx ↦ ⟨ht, hx⟩)).integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hsum_int : ∀ s : Finset (Fin d),
        IntegrableOn (fun x ↦ ∑ b ∈ s, dxW b (t, x)) Qr ∧
          ∫ x in Qr, (∑ b ∈ s, dxW b (t, x)) = ∑ b ∈ s, ∫ x in Qr, dxW b (t, x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have h_add : (fun x ↦ ∑ b ∈ insert a s, dxW b (t, x)) =
            fun x ↦ dxW a (t, x) + ∑ b ∈ s, dxW b (t, x) := by
          ext x; exact Finset.sum_insert ha
        rw [h_add]
        refine ⟨(hint_b a).add ih.1, ?_⟩
        rw [integral_add (hint_b a) ih.1, ih.2, Finset.sum_insert ha]
    have hdtG_eq : (fun x ↦ dtG (t, x)) = fun x ↦ ∑ b ∈ Finset.univ, dxW b (t, x) :=
      funext fun x ↦ hdiv_eq (t, x)
    have hsum_int' : ∫ x in Qr, dtG (t, x) = ∑ b : Fin d, ∫ x in Qr, dxW b (t, x) := by
      rw [hdtG_eq]; exact (hsum_int Finset.univ).2
    rw [hsum_int']
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin d ↦ ℝ) b).symm
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin d ↦ ℝ) b).symm
    let Qm : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-r) r
    have he_eq : ∀ p : ℝ × (Fin m → ℝ), e p = b.insertNth p.1 p.2 := fun p ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hpre : e ⁻¹' Qr = Set.Icc (-r) r ×ˢ Qm := by
      ext p
      simp only [Set.mem_preimage, he_eq, Set.mem_prod, Qm, Qr, Set.mem_pi, Set.mem_univ,
        forall_const]
      rw [b.forall_iff_succAbove]
      simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hcov : ∫ x in Qr, dxW b (t, x) =
        ∫ p in Set.Icc (-r) r ×ˢ Qm, dxW b (t, b.insertNth p.1 p.2) := by
      have h := (hmp.setIntegral_preimage_emb e.measurableEmbedding
        (fun x ↦ dxW b (t, x)) Qr).symm
      rw [hpre] at h
      simpa [he_eq] using h
    rw [hcov]
    have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ dxW b (t, b.insertNth p.1 p.2))
        ((volume.restrict (Set.Icc (-r) r)).prod (volume.restrict Qm)) := by
      rw [Measure.prod_restrict]
      have hcont_ins : Continuous (fun p : ℝ × (Fin m → ℝ) ↦
          (t, (b.insertNth p.1 p.2 : Fin (m + 1) → ℝ))) :=
        continuous_insertNth_prod t b
      have hmaps_ins : Set.MapsTo (fun p : ℝ × (Fin m → ℝ) ↦
          (t, (b.insertNth p.1 p.2 : Fin (m + 1) → ℝ)))
          (Set.Icc (-r) r ×ˢ Qm) (Set.Icc (0 : ℝ) ε ×ˢ Qr) := fun p hp ↦
        ⟨ht, insertNth_mem_Icc_cube hp.1 hp.2⟩
      exact ((hdxW_cont b).comp hcont_ins.continuousOn hmaps_ins).integrableOn_compact
        (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
    change ∫ p : ℝ × (Fin m → ℝ), dxW b (t, b.insertNth p.1 p.2)
      ∂(volume.restrict (Set.Icc (-r) r ×ˢ Qm)) = 0
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint_prod]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hneg_le : -r ≤ r := by linarith
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hneg_le]
    have hcont_s : ContinuousOn (fun u : ℝ ↦ dxW b (t, b.insertNth u y)) (Set.Icc (-r) r) := by
      have hci : Continuous (fun u : ℝ ↦ (t, (b.insertNth u y : Fin (m + 1) → ℝ))) :=
        (continuous_insertNth_prod t b).comp (continuous_id.prodMk continuous_const)
      refine (hdxW_cont b).comp hci.continuousOn fun u hu ↦
        ⟨ht, insertNth_mem_Icc_cube hu hy⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -r) (b := r)
      (f := fun u : ℝ ↦ W b (t, b.insertNth u y))
      (f' := fun u : ℝ ↦ dxW b (t, b.insertNth u y))
      (fun u hu ↦ by
        rw [Set.uIcc_of_le hneg_le] at hu
        exact hW_hasDeriv_x b t y u (hΦ_mem t ht _ (insertNth_mem_Icc_cube hu hy)))
      (hcont_s.intervalIntegrable_of_Icc hneg_le)
    rw [hftc]
    have hv_r : v (t, b.insertNth r y) = 0 :=
      hΦ_bdry t ht (b.insertNth r y)
        (insertNth_mem_Icc_cube ⟨hneg_le, le_refl r⟩ hy) b (Or.inr (by simp))
    have hv_nr : v (t, b.insertNth (-r) y) = 0 :=
      hΦ_bdry t ht (b.insertNth (-r) y)
        (insertNth_mem_Icc_cube ⟨le_refl (-r), hneg_le⟩ hy) b (Or.inl (by simp))
    have hD_zero : ∀ u : ℝ, v (t, b.insertNth u y) = 0 → D b (t, b.insertNth u y) = 0 :=
      fun u hu ↦ Matrix.det_eq_zero_of_row_eq_zero b fun a ↦ by simp [hu]
    simp [W, hD_zero r hv_r, hD_zero (-r) hv_nr]
  have hint_box :
      Integrable dtG ((volume.restrict (Set.Icc (0 : ℝ) ε)).prod (volume.restrict Qr)) := by
    rw [Measure.prod_restrict]
    exact hdtG_cont.integrableOn_compact hbox_compact
  have hlhs_zero :
      ∫ p, dtG p ∂((volume.restrict (Set.Icc (0 : ℝ) ε)).prod (volume.restrict Qr)) = 0 := by
    rw [integral_prod _ hint_box]
    exact setIntegral_eq_zero_of_forall_eq_zero hspatial_zero
  have hrhs_eq :
      ∫ p, dtG p ∂((volume.restrict (Set.Icc (0 : ℝ) ε)).prod (volume.restrict Qr)) =
        ∫ x in Qr, (G (ε, x) - G (0, x)) := by
    rw [integral_prod_symm _ hint_box]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x hx ↦ ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hε]
    have hcont_t : ContinuousOn (fun s : ℝ ↦ dtG (s, x)) (Set.Icc (0 : ℝ) ε) :=
      hdtG_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, hx⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ε)
      (f := fun s : ℝ ↦ G (s, x)) (f' := fun s : ℝ ↦ dtG (s, x))
      (fun s hs ↦ by
        rw [Set.uIcc_of_le hε] at hs
        exact hG_hasDeriv_t (s, x) (hΦ_mem s hs x hx))
      (hcont_t.intervalIntegrable_of_Icc hε)
  have hsub_zero : ∫ x in Qr, (G (ε, x) - G (0, x)) = 0 := hrhs_eq.symm.trans hlhs_zero
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) ε ×ˢ Qr) :=
    hFΦ_cont.mul ((Matrix.differentiable_det (𝕜 := ℂ)).continuous.comp hA_cont).continuousOn
  have hGε_int : IntegrableOn (fun x ↦ G (ε, x)) Qr :=
    (hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨⟨hε, le_refl ε⟩, hx⟩).integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hG0_int : IntegrableOn (fun x ↦ G (0, x)) Qr :=
    (hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨⟨le_refl 0, hε⟩, hx⟩).integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hG_eq : ∫ x in Qr, G (ε, x) = ∫ x in Qr, G (0, x) :=
    sub_eq_zero.mp ((integral_sub hGε_int hG0_int).symm.trans hsub_zero)
  have hG0_eval : ∀ x : Fin d → ℝ, G (0, x) = F (ofRealPi x) := fun x ↦ by
    have hA0 : A (0, x) = 1 := by
      ext b a
      have hslice : (fun y : Fin d → ℝ ↦ Φ (0, y)) = ofRealPi := funext hΦ_zero
      have hofReal : ofRealPi (d := d) = fun y i ↦ (y i : ℂ) :=
        funext fun y ↦ funext fun i ↦ ofRealPi_apply y i
      have hlin : HasFDerivAt (ofRealPi (d := d))
          (ContinuousLinearMap.pi fun i ↦
            Complex.ofRealCLM.comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)) x := by
        rw [hofReal]
        exact hasFDerivAt_pi.mpr fun i ↦
          Complex.ofRealCLM.hasFDerivAt.comp x
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt
      have hcomp := (hΦ_diff (0, x)).hasFDerivAt.comp x
        ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x))
      rw [show (Φ ∘ fun y ↦ (0, y)) = ofRealPi from hslice] at hcomp
      have huniq := hcomp.unique hlin
      have heval := congr_fun (ContinuousLinearMap.ext_iff.mp huniq (Pi.single b 1)) a
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.pi_apply,
        Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply] at heval
      simp only [A, Matrix.of_apply, heval, Pi.single_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    simp [G, hΦ_zero, hA0]
  rw [show (fun x ↦ G (0, x)) = fun x ↦ F (ofRealPi x) from funext hG0_eval] at hG_eq
  exact hG_eq

end Complex

end
