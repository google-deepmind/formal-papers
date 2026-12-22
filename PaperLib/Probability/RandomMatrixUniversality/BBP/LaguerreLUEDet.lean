module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.FredholmKernel
public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreEdge
public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerrePoly
public import PaperLib.Probability.RandomMatrixUniversality.BBP.SkewOrthogonalPfaffian
public import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartEigenvalueLaw

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exact Finite-`N` LUE Fredholm Determinant Identity and Finite-Rank Fredholm Algebra

This module proves the general Andréief integral identity, the exact finite-rank Fredholm
determinant identity `bbpFredDet (∑ r, f r · g r) s = det(1 - G_s)`, unconditional affine
rescaling and transpose invariance of `bbpFredDet`, the Vandermonde--Laguerre determinant
factorizations for `laguerrePhi` and `laguerrePsi`, and the exact finite-`N` Laguerre Unitary
Ensemble (`β = 2`, LUE) largest-eigenvalue Fredholm determinant identity together with its
soft-edge Tracy--Widom `F₂` convergence.

## Main declarations

* `ProbabilityTheory.andreief_integral_eq_det`: general Andréief identity on a measurable set `s`.
* `ProbabilityTheory.fredholmTerm_finiteRank_eq_sum_minors`,
  `ProbabilityTheory.fredholmDet_finiteRank_eq_det_one_sub`: finite-rank Fredholm determinant
  identity `bbpFredDet K s = (1 - G_s).det`.
* `ProbabilityTheory.fredholmTerm_affine_rescaling`,
  `ProbabilityTheory.fredholmDet_affine_rescaling`,
  `ProbabilityTheory.fredholmDet_transpose`: affine rescaling and transpose invariance.
* `ProbabilityTheory.laguerrePolyDetConst`, `ProbabilityTheory.det_laguerrePhi_eq`,
  `ProbabilityTheory.det_laguerrePsi_eq`: Laguerre--Vandermonde determinant factorizations.
* `ProbabilityTheory.laguerreLUE_ratio_eq_fredholmDet`,
  `ProbabilityTheory.stdComplexMatrixMeasure_eigenvalues₀_max_le_eq_fredholmDet`,
  `ProbabilityTheory.tendsto_laguerreLUE_ratio_edge`: exact LUE Fredholm determinant identity and
  edge convergence to `tracyWidomGUECdf`.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology

namespace ProbabilityTheory

/-! ### General Andréief identity and finite-rank Fredholm determinant algebra -/

/-- **Andréief's integral identity**: for measurable `s ⊆ ℝ` and functions `f, g : Fin N → ℝ → ℝ`
such that every product `f i * g j` is integrable on `s`, the integral over `s^N` of the product
of Slater determinants equals `N! * det(∫_s f_i g_j)`. -/
theorem andreief_integral_eq_det {N : ℕ} {s : Set ℝ} (hs : MeasurableSet s)
    {f g : Fin N → ℝ → ℝ} (hfg : ∀ i j, IntegrableOn (fun t ↦ f i t * g j t) s volume) :
    ∫ x in Set.univ.pi (fun _ : Fin N ↦ s),
        (Matrix.of fun i j ↦ f i (x j)).det * (Matrix.of fun i j ↦ g i (x j)).det ∂volume =
      (N.factorial : ℝ) *
        (Matrix.of fun i j ↦ ∫ t in s, f i t * g j t ∂volume).det := by
  have hpi :
      (volume : Measure (Fin N → ℝ)).restrict (Set.univ.pi (fun _ : Fin N ↦ s)) =
        Measure.pi (fun _ : Fin N ↦ (volume : Measure ℝ).restrict s) := by
    change (Measure.pi (fun _ : Fin N ↦ (volume : Measure ℝ))).restrict
        (Set.univ.pi (fun _ : Fin N ↦ s)) = _
    exact Measure.restrict_pi_pi (μ := fun _ : Fin N ↦ (volume : Measure ℝ)) (fun _ ↦ s)
  have hexp (x : Fin N → ℝ) :
      (Matrix.of fun i j ↦ f i (x j)).det * (Matrix.of fun i j ↦ g i (x j)).det =
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ j : Fin N, (f (σ j) (x j) * g (τ j) (x j)) := by
    rw [Matrix.det_apply, Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib]
    ring
  have hint (σ τ : Equiv.Perm (Fin N)) :
      IntegrableOn (fun x : Fin N → ℝ ↦
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ j : Fin N, (f (σ j) (x j) * g (τ j) (x j)))
        (Set.univ.pi (fun _ : Fin N ↦ s)) volume := by
    rw [IntegrableOn, hpi]
    exact (Integrable.fintype_prod fun j ↦ hfg (σ j) (τ j)).const_mul _
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ hs) fun x _ ↦ hexp x,
    integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint σ τ]
  have hterm (σ : Equiv.Perm (Fin N)) :
      ∫ x in Set.univ.pi (fun _ : Fin N ↦ s),
          (∑ τ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
              ∏ j : Fin N, (f (σ j) (x j) * g (τ j) (x j))) ∂volume =
        (Matrix.of fun i j ↦ ∫ t in s, f i t * g j t ∂volume).det := by
    rw [integral_finsetSum _ fun τ _ ↦ hint σ τ]
    have hinner (τ : Equiv.Perm (Fin N)) :
        ∫ x in Set.univ.pi (fun _ : Fin N ↦ s),
            (((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
              ∏ j : Fin N, (f (σ j) (x j) * g (τ j) (x j))) ∂volume =
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ∏ j : Fin N, ∫ t in s, f (σ j) t * g (τ j) t ∂volume := by
      rw [integral_const_mul, hpi,
        MeasureTheory.integral_fintype_prod_eq_prod
          (f := fun (j : Fin N) (t : ℝ) ↦ f (σ j) t * g (τ j) t)]
    simp_rw [hinner]
    have hdet :
        (Matrix.of fun i j ↦ ∫ t in s, f i t * g j t ∂volume).det =
          (Matrix.of fun i j ↦ ∫ t in s, f i t * g j t ∂volume)ᵀ.det :=
      (Matrix.det_transpose _).symm
    rw [hdet, Matrix.det_apply]
    refine Fintype.sum_equiv (Equiv.mulRight σ).symm _ _ fun τ ↦ ?_
    simp only [Equiv.mulRight_symm_apply, Matrix.transpose_apply, Matrix.of_apply,
      Units.smul_def, zsmul_eq_mul]
    have hsign : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) =
        (Equiv.Perm.sign (τ * σ⁻¹) : ℝ) := by
      rw [map_mul, map_inv, Units.val_mul, Int.cast_mul, mul_comm]
      have hinv : ((Equiv.Perm.sign σ)⁻¹ : ℤˣ) = Equiv.Perm.sign σ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hinv]
    rw [hsign]
    congr 1
    refine Fintype.prod_equiv σ _ _ fun j ↦ ?_
    simp [Equiv.Perm.mul_apply]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

private lemma det_submatrix_eq_zero_of_not_injective {k N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {r : Fin k → Fin N} (hr : ¬ Function.Injective r) :
    (M.submatrix r r).det = 0 := by
  unfold Function.Injective at hr
  push Not at hr
  obtain ⟨i, j, hij, hne⟩ := hr
  exact Matrix.det_zero_of_column_eq hne fun a ↦ by simp [Matrix.submatrix_apply, hij]

private lemma sum_det_submatrix_eq_factorial_mul_powersetCard {k N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) :
    ∑ r : Fin k → Fin N, (M.submatrix r r).det =
      (k.factorial : ℝ) *
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
          (M.submatrix (fun i : S ↦ (i : Fin N)) (fun j : S ↦ (j : Fin N))).det := by
  classical
  have hzero :
      ∑ r : Fin k → Fin N, (M.submatrix r r).det =
        ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin N ↦ Function.Injective r),
          (M.submatrix r r).det := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : Function.Injective r
    · simp [hr]
    · simp [hr, det_submatrix_eq_zero_of_not_injective M hr]
  rw [hzero]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun r : Fin k → Fin N ↦ Function.Injective r))
    (t := Finset.powersetCard k (Finset.univ : Finset (Fin N)))
    (g := fun r : Fin k → Fin N ↦ Finset.univ.image r)
    (f := fun r : Fin k → Fin N ↦ (M.submatrix r r).det)
    (fun r hr ↦ by
      rw [Finset.mem_filter] at hr
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ hr.2, Finset.card_univ, Fintype.card_fin])
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  let e : Fin k ≃ S := (S.orderIsoOfFin hcard).toEquiv
  let emb : Fin k → Fin N := fun i ↦ (e i : Fin N)
  have hemb_inj : Function.Injective emb := Subtype.val_injective.comp e.injective
  let F : Finset (Fin k → Fin N) :=
    (Finset.univ.filter (fun r : Fin k → Fin N ↦ Function.Injective r)).filter
      (fun r ↦ Finset.univ.image r = S)
  change ∑ r ∈ F, (M.submatrix r r).det = _
  have hbij :
      ∑ r ∈ F, (M.submatrix r r).det =
        ∑ p : Equiv.Perm (Fin k), (M.submatrix (emb ∘ p) (emb ∘ p)).det := by
    refine (Finset.sum_nbij (fun p : Equiv.Perm (Fin k) ↦ emb ∘ p) ?_ ?_ ?_ ?_).symm
    · intro p _
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hemb_inj.comp p.injective, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, emb]
      constructor
      · rintro ⟨i, rfl⟩; exact (e (p i)).property
      · intro hx
        refine ⟨p.symm (e.symm ⟨x, hx⟩), ?_⟩
        simp
    · intro p₁ _ p₂ _ h
      exact Equiv.ext fun i ↦ hemb_inj (congr_fun h i)
    · intro r hr
      simp only [Finset.mem_coe, F, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨hr_inj, hr_img⟩ := hr
      have hmem (i : Fin k) : r i ∈ S := by
        rw [← hr_img]; exact Finset.mem_image_of_mem r (Finset.mem_univ i)
      let f_perm : Fin k → Fin k := fun i ↦ e.symm ⟨r i, hmem i⟩
      have hf_inj : Function.Injective f_perm := fun i j hij ↦ by
        have h1 := congrArg (fun a ↦ (e a : Fin N)) hij
        simp only [f_perm, Equiv.apply_symm_apply] at h1
        exact hr_inj h1
      let p : Equiv.Perm (Fin k) :=
        Equiv.ofBijective f_perm (Finite.injective_iff_bijective.mp hf_inj)
      refine ⟨p, Finset.mem_coe.mpr (Finset.mem_univ p), ?_⟩
      funext i
      simp [emb, p, f_perm]
    · intro _ _; rfl
  rw [hbij]
  have hperm (p : Equiv.Perm (Fin k)) :
      (M.submatrix (emb ∘ p) (emb ∘ p)).det =
        (M.submatrix (fun i : S ↦ (i : Fin N)) (fun j : S ↦ (j : Fin N))).det := by
    have hsub : M.submatrix (emb ∘ p) (emb ∘ p) =
        ((M.submatrix (fun i : S ↦ (i : Fin N)) (fun j : S ↦ (j : Fin N))).reindex
          e.symm e.symm).reindex p.symm p.symm := by
      ext i j; simp [emb, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hsub, Matrix.det_reindex_self, Matrix.det_reindex_self]
  simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- Exact finite-rank expansion of the `k`-th Fredholm term in terms of principal minors of the
Gram matrix `G_{i, j} = ∫_{t > s} f_i(t) g_j(t) dt`. -/
theorem fredholmTerm_finiteRank_eq_sum_minors {N : ℕ} {f g : Fin N → ℝ → ℝ} {s : ℝ}
    (hfg : ∀ i j, IntegrableOn (fun t ↦ f i t * g j t) (Set.Ioi s) volume) (k : ℕ) :
    bbpFredholmT (fun x y ↦ ∑ r : Fin N, f r x * g r y) s k =
      (k.factorial : ℝ) *
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
          ((Matrix.of fun i j : Fin N ↦ ∫ t in Set.Ioi s, f i t * g j t ∂volume).submatrix
            (fun i : S ↦ (i : Fin N)) (fun j : S ↦ (j : Fin N))).det := by
  let M : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ ∫ t in Set.Ioi s, f i t * g j t ∂volume
  rw [bbp_fhTerm_def, ← sum_det_submatrix_eq_factorial_mul_powersetCard M]
  have hpi :
      (volume : Measure (Fin k → ℝ)).restrict (Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s)) =
        Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Set.Ioi s)) := by
    change (Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))).restrict
        (Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s)) = _
    exact Measure.restrict_pi_pi (μ := fun _ : Fin k ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ioi s)
  have hexp (x : Fin k → ℝ) :
      (Matrix.of fun i j : Fin k ↦ ∑ r : Fin N, f r (x i) * g r (x j)).det =
        ∑ r : Fin k → Fin N, ∑ τ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign τ : ℝ) *
            ∏ j : Fin k, (f (r (τ⁻¹ j)) (x j) * g (r j) (x j)) := by
    rw [Matrix.det_apply]
    have hprod_sum (τ : Equiv.Perm (Fin k)) :
        ∏ i : Fin k, (∑ r : Fin N, f r (x (τ i)) * g r (x i)) =
          ∑ r : Fin k → Fin N, ∏ j : Fin k, (f (r (τ⁻¹ j)) (x j) * g (r j) (x j)) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      refine Fintype.prod_equiv τ _ _ fun i ↦ ?_
      simp
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    simp_rw [hprod_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hint (r : Fin k → Fin N) (τ : Equiv.Perm (Fin k)) :
      IntegrableOn (fun x : Fin k → ℝ ↦
          (Equiv.Perm.sign τ : ℝ) *
            ∏ j : Fin k, (f (r (τ⁻¹ j)) (x j) * g (r j) (x j)))
        (Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s)) volume := by
    rw [IntegrableOn, hpi]
    exact (Integrable.fintype_prod fun j ↦ hfg (r (τ⁻¹ j)) (r j)).const_mul _
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun x _ ↦ hexp x,
    integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun τ _ ↦ hint r τ]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ fun τ _ ↦ hint r τ]
  have hinner (τ : Equiv.Perm (Fin k)) :
      ∫ x in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi s),
          ((Equiv.Perm.sign τ : ℝ) *
            ∏ j : Fin k, (f (r (τ⁻¹ j)) (x j) * g (r j) (x j))) ∂volume =
        (Equiv.Perm.sign τ : ℝ) * ∏ j : Fin k, M (r (τ⁻¹ j)) (r j) := by
    rw [integral_const_mul, hpi,
      MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (j : Fin k) (t : ℝ) ↦ f (r (τ⁻¹ j)) t * g (r j) t)]
    rfl
  simp_rw [hinner]
  rw [Matrix.det_apply]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun τ ↦ ?_
  simp only [Equiv.inv_apply, Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
  have hsign : ((Equiv.Perm.sign τ⁻¹ : ℤˣ) : ℝ) = (Equiv.Perm.sign τ : ℝ) := by
    rw [map_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  rw [hsign]

/-- **Finite-rank Fredholm determinant identity**: for any `f, g : Fin N → ℝ → ℝ` with `f_i * g_j`
integrable on `(s, ∞)`, the Fredholm determinant of `K(x, y) = ∑ r, f_r(x) g_r(y)` on `(s, ∞)`
equals `(1 - G_s).det`, where `(G_s)_{i, j} = ∫_{t > s} f_i(t) g_j(t) dt`. -/
theorem fredholmDet_finiteRank_eq_det_one_sub {N : ℕ} {f g : Fin N → ℝ → ℝ} {s : ℝ}
    (hfg : ∀ i j, IntegrableOn (fun t ↦ f i t * g j t) (Set.Ioi s) volume) :
    bbpFredDet (fun x y ↦ ∑ r : Fin N, f r x * g r y) s =
      (1 - Matrix.of fun i j : Fin N ↦ ∫ t in Set.Ioi s, f i t * g j t ∂volume).det := by
  let M : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ ∫ t in Set.Ioi s, f i t * g j t ∂volume
  rw [bbpFredDet_def]
  have hvanish : ∀ k ∉ Finset.range (N + 1),
      (-1 : ℝ) ^ k / (k.factorial : ℝ) *
        bbpFredholmT (fun x y ↦ ∑ r : Fin N, f r x * g r y) s k = 0 := by
    intro k hk
    rw [fredholmTerm_finiteRank_eq_sum_minors hfg k]
    have hgt : N < k := by rw [Finset.mem_range] at hk; omega
    have hempty : Finset.powersetCard k (Finset.univ : Finset (Fin N)) = ∅ := by
      rw [Finset.powersetCard_eq_empty]
      simpa using hgt
    rw [hempty, Finset.sum_empty, mul_zero, mul_zero]
  rw [tsum_eq_sum hvanish]
  have hterm (k : ℕ) :
      (-1 : ℝ) ^ k / (k.factorial : ℝ) *
          bbpFredholmT (fun x y ↦ ∑ r : Fin N, f r x * g r y) s k =
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
          (-1 : ℝ) ^ S.card *
            (M.submatrix (fun i : S ↦ (i : Fin N)) (fun j : S ↦ (j : Fin N))).det := by
    rw [fredholmTerm_finiteRank_eq_sum_minors hfg k]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← mul_assoc, div_mul_cancel₀ _ hfac, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
  simp_rw [hterm]
  rw [det_one_sub_eq_sum_principal_minors M]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (Fin N))))
    (t := Finset.range (N + 1))
    (g := Finset.card)
    (f := fun S : Finset (Fin N) ↦
      (-1 : ℝ) ^ S.card *
        (M.submatrix (fun i : S ↦ (i : Fin N)) (fun j : S ↦ (j : Fin N))).det)
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp [Finset.mem_powersetCard]

/-- Unconditional affine rescaling of `bbpFredholmT`: for any kernel `K`, center `c`, scale
`σ > 0`, threshold `s`, and order `k`,
`bbpFredholmT K (c + σ * s) k = bbpFredholmT (fun u v ↦ σ * K (c + σ * u) (c + σ * v)) s k`. -/
theorem fredholmTerm_affine_rescaling (K : ℝ → ℝ → ℝ) (c : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (s : ℝ) (k : ℕ) :
    bbpFredholmT K (c + σ * s) k =
      bbpFredholmT (fun u v ↦ σ * K (c + σ * u) (c + σ * v)) s k := by
  rw [fredholmTerm_shift K (c + σ * s) k,
    fredholmTerm_shift (fun u v ↦ σ * K (c + σ * u) (c + σ * v)) s k]
  rw [bbp_fhTerm_def, bbp_fhTerm_def]
  have hdet (x : Fin k → ℝ) :
      (Matrix.of fun i j : Fin k ↦ σ * K (c + σ * (x i + s)) (c + σ * (x j + s))).det =
        σ ^ k * (Matrix.of fun i j : Fin k ↦ K (σ * x i + (c + σ * s))
          (σ * x j + (c + σ * s))).det := by
    have hsmul :
        (Matrix.of fun i j : Fin k ↦ σ * K (c + σ * (x i + s)) (c + σ * (x j + s))) =
          σ • Matrix.of fun i j : Fin k ↦ K (σ * x i + (c + σ * s))
            (σ * x j + (c + σ * s)) := by
      ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      congr 1; congr 1 <;> ring
    rw [hsmul, Matrix.det_smul, Fintype.card_fin]
  simp_rw [hdet, integral_const_mul]
  let P : Set (Fin k → ℝ) := Set.univ.pi (fun _ : Fin k ↦ Set.Ioi (0 : ℝ))
  have hP : MeasurableSet P := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  rw [← MeasureTheory.integral_indicator hP, ← MeasureTheory.integral_indicator hP]
  let F : (Fin k → ℝ) → ℝ := P.indicator fun x ↦
    (Matrix.of fun i j : Fin k ↦ K (x i + (c + σ * s)) (x j + (c + σ * s))).det
  have hind (x : Fin k → ℝ) :
      P.indicator (fun x : Fin k → ℝ ↦
        (Matrix.of fun i j : Fin k ↦ K (σ * x i + (c + σ * s))
          (σ * x j + (c + σ * s))).det) x = F (σ • x) := by
    have hmem : σ • x ∈ P ↔ x ∈ P := by
      simp only [P, Set.mem_univ_pi, Set.mem_Ioi, Pi.smul_apply, smul_eq_mul]
      exact ⟨fun h i ↦ pos_of_mul_pos_right (h i) hσ.le, fun h i ↦ mul_pos hσ (h i)⟩
    by_cases hx : x ∈ P
    · dsimp only [F]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx)]; rfl
    · dsimp only [F]
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mp hx)]
  simp_rw [hind]
  have hfr : Module.finrank ℝ (Fin k → ℝ) = k := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_self, smul_eq_mul, mul_one]
  rw [MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume) F σ (hR := hσ.le), hfr,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hσ.ne'), one_mul]

/-- Unconditional affine rescaling of `bbpFredDet`: for any kernel `K`, center `c`, scale
`σ > 0`, and threshold `s`,
`bbpFredDet K (c + σ * s) = bbpFredDet (fun u v ↦ σ * K (c + σ * u) (c + σ * v)) s`. -/
theorem fredholmDet_affine_rescaling (K : ℝ → ℝ → ℝ) (c : ℝ) {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    bbpFredDet K (c + σ * s) =
      bbpFredDet (fun u v ↦ σ * K (c + σ * u) (c + σ * v)) s := by
  rw [bbpFredDet_def, bbpFredDet_def]
  congr 1; ext k
  rw [fredholmTerm_affine_rescaling K c hσ s k]

/-- Transpose invariance of `bbpFredDet`: `bbpFredDet (fun x y ↦ K y x) s = bbpFredDet K s`. -/
theorem fredholmDet_transpose (K : ℝ → ℝ → ℝ) (s : ℝ) :
    bbpFredDet (fun x y ↦ K y x) s = bbpFredDet K s := by
  rw [bbpFredDet_def, bbpFredDet_def]
  congr 1; ext k; congr 1
  rw [bbp_fhTerm_def, bbp_fhTerm_def]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun x _ ↦ ?_
  exact Matrix.det_transpose (Matrix.of fun i j : Fin k ↦ K (x i) (x j))

/-! ### Vandermonde--Laguerre determinant factorizations -/

/-- Exact nonzero normalization constant relating `det(φ_i(x_j))` (and `det(ψ_i(x_j))`) to the
Vandermonde determinant `∏_{i < j} (x_j - x_i)`. -/
def laguerrePolyDetConst (d N : ℕ) : ℝ :=
  ∏ k : Fin N,
    Real.sqrt ((k.val.factorial : ℝ) / ((k.val + d).factorial : ℝ)) *
      ((-1 : ℝ) ^ k.val / (k.val.factorial : ℝ))

/-- Definitional expansion of `ProbabilityTheory.laguerrePolyDetConst`. -/
theorem laguerrePolyDetConst_def (d N : ℕ) :
    laguerrePolyDetConst d N =
      ∏ k : Fin N,
        Real.sqrt ((k.val.factorial : ℝ) / ((k.val + d).factorial : ℝ)) *
          ((-1 : ℝ) ^ k.val / (k.val.factorial : ℝ)) := (rfl)

/-- `laguerrePolyDetConst d N` is nonzero for all `d, N : ℕ`. -/
theorem laguerrePolyDetConst_ne_zero (d N : ℕ) : laguerrePolyDetConst d N ≠ 0 := by
  rw [laguerrePolyDetConst_def]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ mul_ne_zero ?_ ?_
  · refine (Real.sqrt_pos.mpr ?_).ne'
    exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _))
  · exact div_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma det_laguerrePoly_eq (d N : ℕ) (x : Fin N → ℝ) :
    (Matrix.of fun i j : Fin N ↦ laguerrePoly d i.val (x j)).det =
      (∏ k : Fin N, (-1 : ℝ) ^ k.val / (k.val.factorial : ℝ)) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  let L : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i r : Fin N ↦ (laguerrePolynomial d i.val).coeff r.val
  have hfac :
      (Matrix.of fun i j : Fin N ↦ laguerrePoly d i.val (x j)) = L * (Matrix.vandermonde x)ᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
      L, laguerrePoly_def]
    rw [Fin.sum_univ_eq_sum_range (f := fun r : ℕ ↦
      (laguerrePolynomial d i.val).coeff r * x j ^ r)]
    have hsub : Finset.range (i.val + 1) ⊆ Finset.range N := Finset.range_mono i.isLt
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hle : r ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [coeff_laguerrePolynomial, ite_eq_left_iff.mpr fun h ↦ (h hle).elim]; ring
    · intro r _ hnot
      have hgt : ¬ r ≤ i.val := by rw [Finset.mem_range] at hnot; omega
      rw [coeff_laguerrePolynomial, ite_eq_right_iff.mpr fun h ↦ (hgt h).elim, zero_mul]
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i r hir
    simp only [L, Matrix.of_apply, coeff_laguerrePolynomial]
    have hlt : i.val < r.val := hir
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hL_det : L.det = ∏ k : Fin N, (-1 : ℝ) ^ k.val / (k.val.factorial : ℝ) := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [L, coeff_laguerrePolynomial]
  rw [hfac, Matrix.det_mul, hL_det, Matrix.det_transpose, Matrix.det_vandermonde]

/-- Determinant factorization for `laguerrePhi`:
`det(φ_i(x_j))` equals `laguerrePolyDetConst d N` times the weight product and Vandermonde. -/
theorem det_laguerrePhi_eq (d N : ℕ) (x : Fin N → ℝ) :
    (Matrix.of fun i j : Fin N ↦ laguerrePhi d i.val (x j)).det =
      laguerrePolyDetConst d N *
        (∏ j : Fin N, (x j) ^ ((d : ℝ) / 2) * Real.exp (-(x j) / 2)) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  let c : Fin N → ℝ := fun i ↦
    Real.sqrt ((i.val.factorial : ℝ) / ((i.val + d).factorial : ℝ))
  let w : Fin N → ℝ := fun j ↦ (x j) ^ ((d : ℝ) / 2) * Real.exp (-(x j) / 2)
  have hmat :
      (Matrix.of fun i j : Fin N ↦ laguerrePhi d i.val (x j)) =
        Matrix.diagonal c * (Matrix.of fun i j : Fin N ↦ laguerrePoly d i.val (x j)) *
          Matrix.diagonal w := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, laguerrePhi_def, c, w]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    det_laguerrePoly_eq, laguerrePolyDetConst_def]
  have hprod :
      (∏ i : Fin N, c i) * (∏ k : Fin N, (-1 : ℝ) ^ k.val / (k.val.factorial : ℝ)) =
        ∏ k : Fin N, Real.sqrt ((k.val.factorial : ℝ) / ((k.val + d).factorial : ℝ)) *
          ((-1 : ℝ) ^ k.val / (k.val.factorial : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
  calc (∏ i : Fin N, c i) *
          ((∏ k : Fin N, (-1 : ℝ) ^ k.val / (k.val.factorial : ℝ)) *
            ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) * (∏ j : Fin N, w j)
      = ((∏ i : Fin N, c i) * (∏ k : Fin N, (-1 : ℝ) ^ k.val / (k.val.factorial : ℝ))) *
          (∏ j : Fin N, w j) * (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) := by ring
    _ = _ := by rw [hprod]

/-- Determinant factorization for `laguerrePsi`:
`det(ψ_i(x_j))` equals `laguerrePolyDetConst d N` times the weight product and Vandermonde. -/
theorem det_laguerrePsi_eq (d N : ℕ) (x : Fin N → ℝ) :
    (Matrix.of fun i j : Fin N ↦ laguerrePsi d i.val (x j)).det =
      laguerrePolyDetConst d N *
        (∏ j : Fin N, (x j) ^ (((d : ℝ) - 1) / 2) * Real.exp (-(x j) / 2)) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  let c : Fin N → ℝ := fun i ↦
    Real.sqrt ((i.val.factorial : ℝ) / ((i.val + d).factorial : ℝ))
  let w : Fin N → ℝ := fun j ↦ (x j) ^ (((d : ℝ) - 1) / 2) * Real.exp (-(x j) / 2)
  have hmat :
      (Matrix.of fun i j : Fin N ↦ laguerrePsi d i.val (x j)) =
        Matrix.diagonal c * (Matrix.of fun i j : Fin N ↦ laguerrePoly d i.val (x j)) *
          Matrix.diagonal w := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, laguerrePsi_def, c, w]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    det_laguerrePoly_eq, laguerrePolyDetConst_def]
  have hprod :
      (∏ i : Fin N, c i) * (∏ k : Fin N, (-1 : ℝ) ^ k.val / (k.val.factorial : ℝ)) =
        ∏ k : Fin N, Real.sqrt ((k.val.factorial : ℝ) / ((k.val + d).factorial : ℝ)) *
          ((-1 : ℝ) ^ k.val / (k.val.factorial : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
  calc (∏ i : Fin N, c i) *
          ((∏ k : Fin N, (-1 : ℝ) ^ k.val / (k.val.factorial : ℝ)) *
            ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) * (∏ j : Fin N, w j)
      = ((∏ i : Fin N, c i) * (∏ k : Fin N, (-1 : ℝ) ^ k.val / (k.val.factorial : ℝ))) *
          (∏ j : Fin N, w j) * (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) := by ring
    _ = _ := by rw [hprod]

/-- Pointwise identity linking `det(φ_i(x_j))^2` to `laguerreLUEWeight d x` on `posOrthant N`. -/
theorem det_laguerrePhi_sq_eq_laguerreLUEWeight (d N : ℕ) {x : Fin N → ℝ}
    (hx : x ∈ posOrthant N) :
    (Matrix.of fun i j : Fin N ↦ laguerrePhi d i.val (x j)).det ^ 2 =
      (laguerrePolyDetConst d N) ^ 2 * laguerreLUEWeight d x := by
  rw [det_laguerrePhi_eq, laguerreLUEWeight_def]
  have hw : (∏ j : Fin N, (x j) ^ ((d : ℝ) / 2) * Real.exp (-(x j) / 2)) ^ 2 =
      ∏ j : Fin N, (x j) ^ d * Real.exp (-(x j)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : 0 < x j := mem_posOrthant.mp hx j
    rw [mul_pow, sq, ← Real.rpow_add hj, add_halves, Real.rpow_natCast,
      sq, ← Real.exp_add, show -(x j) / 2 + -(x j) / 2 = -(x j) by ring]
  have hv : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2 =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_pow _ _ _).symm
  calc (laguerrePolyDetConst d N *
          (∏ j : Fin N, (x j) ^ ((d : ℝ) / 2) * Real.exp (-(x j) / 2)) *
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2
      = (laguerrePolyDetConst d N) ^ 2 *
          ((∏ j : Fin N, (x j) ^ ((d : ℝ) / 2) * Real.exp (-(x j) / 2)) ^ 2 *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2) := by ring
    _ = _ := by rw [hw, hv]

/-- Pointwise identity linking `det(ψ_i(x_j)) * ∏_{i < j} realSign(x_j - x_i)` to
`laguerreLOEWeight d x` on `posOrthant N`. -/
theorem det_laguerrePsi_mul_realSign_eq_laguerreLOEWeight (d N : ℕ) (x : Fin N → ℝ) :
    (Matrix.of fun i j : Fin N ↦ laguerrePsi d i.val (x j)).det *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) =
      laguerrePolyDetConst d N * laguerreLOEWeight d x := by
  rw [det_laguerrePsi_eq, laguerreLOEWeight_def]
  have hv :
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) =
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x j - x i| := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [realSign_def]
    rcases lt_trichotomy (x j - x i) 0 with h | h | h
    · simp [h, not_lt.mpr h.le, abs_of_neg h]
    · simp [h]
    · simp [h, abs_of_pos h]
  calc laguerrePolyDetConst d N *
          (∏ j : Fin N, (x j) ^ (((d : ℝ) - 1) / 2) * Real.exp (-(x j) / 2)) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i))
      = laguerrePolyDetConst d N *
          ((∏ j : Fin N, (x j) ^ (((d : ℝ) - 1) / 2) * Real.exp (-(x j) / 2)) *
          ((∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i)))) := by ring
    _ = _ := by rw [hv]

/-! ### Exact finite-`N` LUE (`β = 2`) Fredholm determinant identity -/

private lemma integral_Ioo_eq_Ioi_sub_Ioi {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg : IntegrableOn g (Set.Ioi 0) volume) :
    ∫ u in Set.Ioo 0 t, g u ∂volume =
      (∫ u in Set.Ioi 0, g u ∂volume) - ∫ u in Set.Ioi t, g u ∂volume := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 t ∪ Set.Ici t :=
      (Set.Ioo_union_Ici_eq_Ioi ht_pos).symm
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) t) (Set.Ici t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
    have hsub1 : Set.Ioo (0 : ℝ) t ⊆ Set.Ioi 0 := Set.Ioo_subset_Ioi_self
    have hsub2 : Set.Ici t ⊆ Set.Ioi 0 := Set.Ici_subset_Ioi.mpr ht_pos
    have hadd : ∫ u in Set.Ioi 0, g u ∂volume =
        (∫ u in Set.Ioo 0 t, g u ∂volume) + ∫ u in Set.Ici t, g u ∂volume := by
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ici
        (hg.mono_set hsub1) (hg.mono_set hsub2)]
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi] at hadd
    linarith

/-- **Exact finite-`N` LUE (`β = 2`) Fredholm determinant identity**: for all `m, d : ℕ` and
`0 ≤ t`, the largest-eigenvalue CDF ratio of `laguerreLUEWeight d` equals the Fredholm determinant
of the Laguerre Christoffel--Darboux kernel `laguerreCDKernel d (m + 1)` on `(t, ∞)`. -/
theorem laguerreLUE_ratio_eq_fredholmDet (m d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioo 0 t),
        laguerreLUEWeight d x ∂volume) /
      (∫ x in posOrthant (m + 1), laguerreLUEWeight d x ∂volume) =
      bbpFredDet (laguerreCDKernel d (m + 1)) t := by
  let N := m + 1
  let φ : Fin N → ℝ → ℝ := fun k x ↦ laguerrePhi d k.val x
  have hint_all (i j : Fin N) : IntegrableOn (fun u ↦ φ i u * φ j u) (Set.Ioi 0) volume :=
    integrableOn_laguerrePhi_mul_Ioi d i.val j.val
  have hint_box (i j : Fin N) : IntegrableOn (fun u ↦ φ i u * φ j u) (Set.Ioo 0 t) volume :=
    (hint_all i j).mono_set Set.Ioo_subset_Ioi_self
  have hint_tail (i j : Fin N) : IntegrableOn (fun u ↦ φ i u * φ j u) (Set.Ioi t) volume :=
    (hint_all i j).mono_set (Set.Ioi_subset_Ioi ht)
  have hpos_eq : posOrthant N = Set.univ.pi (fun _ : Fin N ↦ Set.Ioi (0 : ℝ)) := by
    ext x; simp [mem_posOrthant]
  have hand_all := andreief_integral_eq_det (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint_all
  have hand_box := andreief_integral_eq_det (s := Set.Ioo (0 : ℝ) t) measurableSet_Ioo hint_box
  have hlhs_all :
      ∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioi (0 : ℝ)),
          (Matrix.of fun i j : Fin N ↦ φ i (x j)).det *
            (Matrix.of fun i j : Fin N ↦ φ i (x j)).det ∂volume =
        (laguerrePolyDetConst d N) ^ 2 *
          ∫ x in posOrthant N, laguerreLUEWeight d x ∂volume := by
    rw [← hpos_eq, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_posOrthant N) fun x hx ↦ ?_
    rw [← sq]
    exact det_laguerrePhi_sq_eq_laguerreLUEWeight d N hx
  have hlhs_box :
      ∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioo 0 t),
          (Matrix.of fun i j : Fin N ↦ φ i (x j)).det *
            (Matrix.of fun i j : Fin N ↦ φ i (x j)).det ∂volume =
        (laguerrePolyDetConst d N) ^ 2 *
          ∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioo 0 t), laguerreLUEWeight d x ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun x hx ↦ ?_
    rw [← sq]
    have hxpos : x ∈ posOrthant N := mem_posOrthant.mpr fun i ↦ (hx i (Set.mem_univ i)).1
    exact det_laguerrePhi_sq_eq_laguerreLUEWeight d N hxpos
  have hgram_all :
      (Matrix.of fun i j : Fin N ↦ ∫ u in Set.Ioi (0 : ℝ), φ i u * φ j u ∂volume) = 1 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply, φ]
    rw [integral_laguerrePhi_mul_Ioi]
    by_cases hij : i = j
    · simp [hij]
    · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      simp [hij, hval]
  have hgram_box :
      (Matrix.of fun i j : Fin N ↦ ∫ u in Set.Ioo 0 t, φ i u * φ j u ∂volume) =
        1 - Matrix.of fun i j : Fin N ↦ ∫ u in Set.Ioi t, φ i u * φ j u ∂volume := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply]
    rw [integral_Ioo_eq_Ioi_sub_Ioi ht (hint_all i j)]
    have h1 := congrFun (congrFun hgram_all i) j
    simp only [Matrix.of_apply, Matrix.one_apply] at h1
    rw [h1]
  rw [hlhs_all, hgram_all, Matrix.det_one, mul_one] at hand_all
  rw [hlhs_box, hgram_box] at hand_box
  have hcd_eq : laguerreCDKernel d N = fun x y ↦ ∑ r : Fin N, φ r x * φ r y := by
    ext x y
    rw [laguerreCDKernel_def, ← Fin.sum_univ_eq_sum_range]
  rw [hcd_eq, fredholmDet_finiteRank_eq_det_one_sub hint_tail]
  have hc_ne : (laguerrePolyDetConst d N) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (laguerrePolyDetConst_ne_zero d N)
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hden_ne : ∫ x in posOrthant N, laguerreLUEWeight d x ∂volume ≠ 0 :=
    (integral_laguerreLUEWeight_pos m d).ne'
  rw [div_eq_iff hden_ne]
  have h1 : (laguerrePolyDetConst d N) ^ 2 *
      ∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioo 0 t), laguerreLUEWeight d x ∂volume =
      (laguerrePolyDetConst d N) ^ 2 *
        ((1 - Matrix.of fun i j : Fin N ↦ ∫ u in Set.Ioi t, φ i u * φ j u ∂volume).det *
          ∫ x in posOrthant N, laguerreLUEWeight d x ∂volume) := by
    calc _ = (N.factorial : ℝ) *
            (1 - Matrix.of fun i j : Fin N ↦ ∫ u in Set.Ioi t, φ i u * φ j u ∂volume).det :=
          hand_box
      _ = (1 - Matrix.of fun i j : Fin N ↦ ∫ u in Set.Ioi t, φ i u * φ j u ∂volume).det *
            (N.factorial : ℝ) := mul_comm _ _
      _ = (1 - Matrix.of fun i j : Fin N ↦ ∫ u in Set.Ioi t, φ i u * φ j u ∂volume).det *
            ((laguerrePolyDetConst d N) ^ 2 *
              ∫ x in posOrthant N, laguerreLUEWeight d x ∂volume) := by rw [← hand_all]
      _ = _ := by ring
  exact mul_left_cancel₀ hc_ne h1

/-- Exact complex Wishart largest-eigenvalue CDF in terms of the Laguerre Christoffel--Darboux
Fredholm determinant for all `m, d : ℕ` and `0 ≤ t`. -/
theorem stdComplexMatrixMeasure_eigenvalues₀_max_le_eq_fredholmDet (m d : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    (stdComplexMatrixMeasure (m + 1) (d + (m + 1))).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ 2 * t} =
      bbpFredDet (laguerreCDKernel d (m + 1)) t := by
  rw [stdComplexMatrixMeasure_eigenvalues₀_max_le, laguerreLUE_ratio_eq_fredholmDet m d ht]

/-- **standard Lean axioms LUE / complex Wishart soft-edge CDF convergence**: for any `N n ≥ 1`
with
`N n → ∞` and `N n / (N n + d n) → γ > 0`, the exact LUE largest-eigenvalue CDF ratio at
`edgeCenter (N n) (d n) + edgeScale (N n) (d n) * s` converges to `tracyWidomGUECdf s`. -/
theorem tendsto_laguerreLUE_ratio_edge {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ)) (s : ℝ) :
    Tendsto (fun n ↦
        (∫ x in Set.univ.pi (fun _ : Fin (N n) ↦
            Set.Ioo 0 (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * s)),
          laguerreLUEWeight (d n) x ∂volume) /
        (∫ x in posOrthant (N n), laguerreLUEWeight (d n) x ∂volume))
      atTop (nhds (tracyWidomGUECdf s)) := by
  have hlim := tendsto_fredholmDet_scaled_laguerreCDKernel hγ0 0 hN hratio s
  have hs1 : Tendsto (fun n ↦ edgeScale (N n) (d n) / edgeCenter (N n) (d n)) atTop (nhds 0) := by
    have hN1 : ∀ᶠ n in atTop, 1 ≤ N n := hN.eventually (eventually_ge_atTop 1)
    have hbound : ∀ᶠ n in atTop,
        0 ≤ edgeScale (N n) (d n) / edgeCenter (N n) (d n) ∧
          edgeScale (N n) (d n) / edgeCenter (N n) (d n) ≤
            (2 : ℝ) ^ (1 / 3 : ℝ) * (N n : ℝ) ^ (-(2 / 3 : ℝ)) := by
      filter_upwards [hN1] with n hn
      have hmu := edgeCenter_pos (d := d n) hn
      have hsig := edgeScale_pos (d := d n) hn
      refine ⟨div_nonneg hsig.le hmu.le, ?_⟩
      have hNpos : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast hn
      have hNdge : (N n : ℝ) ≤ ((N n + d n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
      have hNdpos : (0 : ℝ) < ((N n + d n : ℕ) : ℝ) := lt_of_lt_of_le hNpos hNdge
      rw [edgeScale_def, edgeCenter_def, sq, mul_div_mul_left _ _ (by positivity)]
      have h1 : ((N n + d n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hNdpos.le, Real.rpow_neg hNpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hNpos _)
          (Real.rpow_le_rpow hNpos.le hNdge (by norm_num))
      have hnum : (((N n + d n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + (N n : ℝ) ^ (-(1 / 2 : ℝ))) ^
          (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * (N n : ℝ) ^ (-(1 / 6 : ℝ)) := by
        calc _ ≤ (2 * (N n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ = (2 : ℝ) ^ (1 / 3 : ℝ) * ((N n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / 3 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ (1 / 3 : ℝ) * (N n : ℝ) ^ (-(1 / 6 : ℝ)) := by
              rw [← Real.rpow_mul hNpos.le]; norm_num
      have hden : (N n : ℝ) ^ (1 / 2 : ℝ) ≤
          Real.sqrt ((N n + d n : ℕ) : ℝ) + Real.sqrt (N n : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        linarith [Real.sqrt_nonneg ((N n + d n : ℕ) : ℝ)]
      calc _ ≤ ((2 : ℝ) ^ (1 / 3 : ℝ) * (N n : ℝ) ^ (-(1 / 6 : ℝ))) /
            (N n : ℝ) ^ (1 / 2 : ℝ) :=
          div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hNpos _) hden
        _ = (2 : ℝ) ^ (1 / 3 : ℝ) * (N n : ℝ) ^ (-(2 / 3 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_sub hNpos]; norm_num
    have hzero : Tendsto (fun n ↦ (2 : ℝ) ^ (1 / 3 : ℝ) * (N n : ℝ) ^ (-(2 / 3 : ℝ)))
        atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        (tendsto_natCast_atTop_atTop.comp hN)).const_mul ((2 : ℝ) ^ (1 / 3 : ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  have hs1s : Tendsto (fun n ↦ edgeScale (N n) (d n) / edgeCenter (N n) (d n) * |s|)
      atTop (nhds 0) := by simpa using hs1.mul_const |s|
  refine hlim.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 1),
    hs1s.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hs_le
  have hmu := edgeCenter_pos (d := d n) hn
  have hsig := edgeScale_pos (d := d n) hn
  have ht_nonneg : 0 ≤ edgeCenter (N n) (d n) + edgeScale (N n) (d n) * s := by
    have h1 : edgeScale (N n) (d n) / edgeCenter (N n) (d n) * (-s) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (neg_le_abs s) (div_nonneg hsig.le hmu.le)).trans hs_le
    rw [div_mul_eq_mul_div, div_le_iff₀ hmu] at h1; linarith
  have hsub : N n - 0 = N n := Nat.sub_zero _
  rw [hsub, ← fredholmDet_affine_rescaling (laguerreCDKernel (d n) (N n))
    (edgeCenter (N n) (d n)) hsig s]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N n ≠ 0)
  rw [hm]
  exact (laguerreLUE_ratio_eq_fredholmDet m (d n) (by simpa [hm] using ht_nonneg)).symm

end ProbabilityTheory
