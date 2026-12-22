module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Unitary Spectral Theorem, Hoffman–Wielandt Inequality, and Arc-Distance Metric

Over a finite-dimensional complex inner product space, this module establishes the spectral
decomposition of unitary operators (`LinearIsometryEquiv` over `ℂ`), basis invariance of the
Hilbert–Schmidt (Frobenius) norm, the unitary Hoffman–Wielandt eigenvalue matching inequality via
Birkhoff's doubly stochastic polytope theorem, a circle chord-to-arc eigenangle perturbation bound,
and the unitary eigenangle $\ell^2$ (arc-distance) triangle inequality.

All results are proved directly from Mathlib under standard Lean axioms.

## Main declarations

* `LinearIsometryEquiv.exists_orthonormalBasis_eigenvector_unitary`: every unitary operator
  `U : E ≃ₗᵢ[ℂ] E` on a finite-dimensional complex inner product space admits an orthonormal
  eigenbasis with unit-modulus eigenvalues.
* `LinearIsometryEquiv.sum_norm_apply_sq_eq`: basis-invariance of the squared Hilbert–Schmidt
  norm `∑ j, ‖T (b₁ j)‖ ^ 2 = ∑ k, ‖T (b₂ k)‖ ^ 2`.
* `LinearIsometryEquiv.exists_perm_sum_sq_sub_eigenvalue_le`: unitary Hoffman–Wielandt
  inequality via Birkhoff's theorem.
* `LinearIsometryEquiv.sqrt_sum_sq_arg_sub_le_of_frobenius_le`: eigenangle $\ell^2$ perturbation
  bound under Frobenius perturbation `ε < 2`.
* `LinearIsometryEquiv.sqrt_sum_sq_arg_trans_le`: unitary arc-distance triangle inequality
  `√(∑ j, arg (lam₁₂ j) ^ 2) ≤ √(∑ j, arg (lam₁ j) ^ 2) + √(∑ j, arg (lam₂ j) ^ 2)`.

## References

* Alberto Padoan, Jeremy Coulson, *Distances between finite-horizon linear behaviors*,
  arXiv:2503.22849 (2025) (source licensed under CC BY 4.0).
-/

public section

open Module Set Topology
open scoped InnerProductSpace Matrix

namespace LinearIsometryEquiv

noncomputable section

private theorem exists_orthonormalBasis_eigenvector_unitary_aux :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (_hn : finrank ℂ E = n) (U : E ≃ₗᵢ[ℂ] E),
      ∃ (b : OrthonormalBasis (Fin n) ℂ E) (μ : Fin n → ℂ),
        (∀ i, U (b i) = μ i • b i) ∧ (∀ i, ‖μ i‖ = 1)
  | 0, E, _, _, _, hn, _ => by
    have : Subsingleton E := Module.finrank_zero_iff.1 hn
    exact ⟨(stdOrthonormalBasis ℂ E).reindex (finCongr hn), Fin.elim0,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | n + 1, E, _, _, _, hn, U => by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ E)
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (U.toLinearMap : Module.End ℂ E)
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hUv : U v = c • v := by simpa using hv.apply_eq_smul
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv.2
    let e₀ : E := ((‖v‖ : ℂ)⁻¹) • v
    have he₀ : ‖e₀‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
        inv_mul_cancel₀ hv_pos.ne']
    have hUe₀ : U e₀ = c • e₀ := by
      dsimp only [e₀]
      rw [U.map_smul, hUv, smul_comm]
    have hc_norm : ‖c‖ = 1 := by
      have h1 := U.norm_map e₀
      rwa [hUe₀, norm_smul, he₀, mul_one] at h1
    have hc_ne : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc_norm]; norm_num)
    have hUinv_e₀ : U.symm e₀ = c⁻¹ • e₀ := U.injective (by
      rw [U.apply_symm_apply, U.map_smul, hUe₀, smul_smul, inv_mul_cancel₀ hc_ne, one_smul])
    let K : Submodule ℂ E := (Submodule.span ℂ ({e₀} : Set E))ᗮ
    have hU_K : ∀ x ∈ K, U x ∈ K := fun x hx ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx ⊢
      calc ⟪U x, e₀⟫_ℂ = ⟪U x, U (U.symm e₀)⟫_ℂ := by rw [U.apply_symm_apply]
        _ = ⟪x, U.symm e₀⟫_ℂ := U.inner_map_map _ _
        _ = ⟪x, c⁻¹ • e₀⟫_ℂ := by rw [hUinv_e₀]
        _ = 0 := by rw [inner_smul_right, hx, mul_zero]
    have hUinv_K : ∀ x ∈ K, U.symm x ∈ K := fun x hx ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx ⊢
      calc ⟪U.symm x, e₀⟫_ℂ = ⟪U (U.symm x), U e₀⟫_ℂ := (U.inner_map_map _ _).symm
        _ = ⟪x, c • e₀⟫_ℂ := by rw [U.apply_symm_apply, hUe₀]
        _ = 0 := by rw [inner_smul_right, hx, mul_zero]
    let UK : K ≃ₗᵢ[ℂ] K :=
      { toFun := fun x ↦ ⟨U x.val, hU_K x.val x.property⟩
        invFun := fun x ↦ ⟨U.symm x.val, hUinv_K x.val x.property⟩
        left_inv := fun x ↦ Subtype.ext (U.symm_apply_apply x.val)
        right_inv := fun x ↦ Subtype.ext (U.apply_symm_apply x.val)
        map_add' := fun x y ↦ Subtype.ext (U.map_add x.val y.val)
        map_smul' := fun a x ↦ Subtype.ext (U.map_smul a x.val)
        norm_map' := fun x ↦ U.norm_map x.val }
    have hK_dim : finrank ℂ K = n := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ ({e₀} : Set E))
      have hspan : finrank ℂ (Submodule.span ℂ ({e₀} : Set E)) = 1 :=
        finrank_span_singleton (norm_ne_zero_iff.1 (by rw [he₀]; norm_num))
      change finrank ℂ (Submodule.span ℂ ({e₀} : Set E))ᗮ = n
      omega
    obtain ⟨bK, μK, hbK, hμK⟩ := exists_orthonormalBasis_eigenvector_unitary_aux n hK_dim UK
    let f : Fin (n + 1) → E := Fin.cons e₀ (fun i ↦ (bK i : E))
    have hf : Orthonormal ℂ f := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [f, inner_self_eq_norm_sq_to_K, he₀]
      · simp only [f, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (bK j').property
      · simp only [f, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (bK i').property
      · simpa [f] using (orthonormal_iff_ite.1 bK.orthonormal) i' j'
    let b : OrthonormalBasis (Fin (n + 1)) ℂ E :=
      (basisOfLinearIndependentOfCardEqFinrank hf.linearIndependent
        (by simp [hn])).toOrthonormalBasis
        (by rwa [coe_basisOfLinearIndependentOfCardEqFinrank])
    have hb_apply (i : Fin (n + 1)) : b i = f i := by
      simp [b, Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
    refine ⟨b, Fin.cons c μK, fun i ↦ ?_, fun i ↦ Fin.cases hc_norm hμK i⟩
    rw [hb_apply]
    refine Fin.cases (by simpa [f] using hUe₀) (fun i' ↦ ?_) i
    have hi' : U (bK i').val = μK i' • (bK i').val := congrArg Subtype.val (hbK i')
    simpa only [f, Fin.cons_succ] using hi'

/-- Unitary spectral theorem: every `U : E ≃ₗᵢ[ℂ] E` on a finite-dimensional complex inner
product space with `Module.finrank ℂ E = n` admits an orthonormal eigenbasis with unit-modulus
eigenvalues. -/
theorem exists_orthonormalBasis_eigenvector_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {n : ℕ} (hn : Module.finrank ℂ E = n)
    (U : E ≃ₗᵢ[ℂ] E) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ E) (μ : Fin n → ℂ),
      (∀ i, U (b i) = μ i • b i) ∧ (∀ i, ‖μ i‖ = 1) :=
  exists_orthonormalBasis_eigenvector_unitary_aux n hn U

/-- Basis-invariance of the squared Hilbert–Schmidt (Frobenius) norm of an endomorphism on
`EuclideanSpace ℂ (Fin N)`. -/
theorem sum_norm_apply_sq_eq {N : ℕ}
    (T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N))
    (b₁ b₂ : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    ∑ j : Fin N, ‖T (b₁ j)‖ ^ 2 = ∑ k : Fin N, ‖T (b₂ k)‖ ^ 2 := by
  have haux (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
      ∑ j : Fin N, ‖T (b j)‖ ^ 2 = ∑ k : Fin N, ‖LinearMap.adjoint T (b₂ k)‖ ^ 2 := by
    calc ∑ j : Fin N, ‖T (b j)‖ ^ 2
        = ∑ j : Fin N, ∑ k : Fin N, ‖⟪b₂ k, T (b j)⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            simpa using (b₂.sum_sq_norm_inner_right (T (b j))).symm
      _ = ∑ k : Fin N, ∑ j : Fin N, ‖⟪LinearMap.adjoint T (b₂ k), b j⟫_ℂ‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [LinearMap.adjoint_inner_left]
      _ = ∑ k : Fin N, ‖LinearMap.adjoint T (b₂ k)‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by simpa using b.sum_sq_norm_inner_left _
  rw [haux b₁, haux b₂]

/-- Hoffman–Wielandt inequality for unitary operators via Birkhoff's theorem: given unitary
operators `A, B` with orthonormal eigenbases `u, v` and eigenvalues `lam, mu`, there is a
permutation `σ` matching their spectra within the Hilbert–Schmidt distance. -/
theorem exists_perm_sum_sq_sub_eigenvalue_le {N : ℕ}
    (A B : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    (u v : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (lam mu : Fin N → ℂ)
    (hA : ∀ j, A (u j) = lam j • u j) (hB : ∀ k, B (v k) = mu k • v k) :
    ∃ σ : Equiv.Perm (Fin N),
      ∑ j : Fin N, ‖lam j - mu (σ j)‖ ^ 2 ≤ ∑ j : Fin N, ‖A (u j) - B (u j)‖ ^ 2 := by
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j k ↦ ‖⟪v k, u j⟫_ℂ‖ ^ 2
  have hD_hull : D ∈ convexHull ℝ {σ.permMatrix ℝ | σ : Equiv.Perm (Fin N)} := by
    rw [← doublyStochastic_eq_convexHull_permMatrix]
    refine mem_doublyStochastic.2 ⟨fun _ _ ↦ sq_nonneg _, ?_, ?_⟩
    · ext j
      simpa [Matrix.mulVec, dotProduct, D, u.orthonormal.1 j] using v.sum_sq_norm_inner_right (u j)
    · ext k
      simpa [Matrix.vecMul, dotProduct, D, v.orthonormal.1 k] using u.sum_sq_norm_inner_left (v k)
  let L : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ ∑ j : Fin N, ∑ k : Fin N, ‖lam j - mu k‖ ^ 2 * M j k
      map_add' := fun _ _ ↦ by simp [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm] }
  have hL_perm (σ : Equiv.Perm (Fin N)) :
      L (σ.permMatrix ℝ) = ∑ j : Fin N, ‖lam j - mu (σ j)‖ ^ 2 := by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Equiv.Perm.permMatrix]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  obtain ⟨σ₀, -, hσ₀_min⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Equiv.Perm (Fin N))) (fun σ ↦ L (σ.permMatrix ℝ)) ⟨1, Finset.mem_univ _⟩
  have hconv : Convex ℝ {M : Matrix (Fin N) (Fin N) ℝ | L (σ₀.permMatrix ℝ) ≤ L M} := by
    intro M₁ hM₁ M₂ hM₂ a b ha hb hab
    change L (σ₀.permMatrix ℝ) ≤ L (a • M₁ + b • M₂)
    rw [L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : a * L (σ₀.permMatrix ℝ) ≤ a * L M₁ := mul_le_mul_of_nonneg_left hM₁ ha
    have h2 : b * L (σ₀.permMatrix ℝ) ≤ b * L M₂ := mul_le_mul_of_nonneg_left hM₂ hb
    have h3 : a * L (σ₀.permMatrix ℝ) + b * L (σ₀.permMatrix ℝ) = L (σ₀.permMatrix ℝ) := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hle_LD : L (σ₀.permMatrix ℝ) ≤ L D :=
    convexHull_min (by rintro _ ⟨σ, rfl⟩; exact hσ₀_min σ (Finset.mem_univ σ)) hconv hD_hull
  have hLD_eq : L D = ∑ j : Fin N, ‖A (u j) - B (u j)‖ ^ 2 := by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, D, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← v.sum_sq_norm_inner_right (A (u j) - B (u j))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmu_norm : ‖mu k‖ = 1 := by
      have h1 := B.norm_map (v k)
      rwa [hB k, norm_smul, v.orthonormal.1 k, mul_one] at h1
    have hmu_ne : mu k ≠ 0 := norm_ne_zero_iff.1 (by rw [hmu_norm]; norm_num)
    have hBinv : B.symm (v k) = (mu k)⁻¹ • v k := B.injective (by
      rw [B.apply_symm_apply, B.map_smul, hB k, smul_smul, inv_mul_cancel₀ hmu_ne, one_smul])
    have hstar : (starRingEnd ℂ) (mu k)⁻¹ = mu k := by
      rw [map_inv₀]
      have hmul : (starRingEnd ℂ) (mu k) * mu k = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hmu_norm]; norm_num
      exact inv_eq_of_mul_eq_one_right hmul
    have hBk : ⟪v k, B (u j)⟫_ℂ = mu k * ⟪v k, u j⟫_ℂ := by
      calc ⟪v k, B (u j)⟫_ℂ = ⟪B (B.symm (v k)), B (u j)⟫_ℂ := by rw [B.apply_symm_apply]
        _ = ⟪B.symm (v k), u j⟫_ℂ := B.inner_map_map _ _
        _ = mu k * ⟪v k, u j⟫_ℂ := by rw [hBinv, inner_smul_left, hstar]
    have hcoeff : ⟪v k, A (u j) - B (u j)⟫_ℂ = (lam j - mu k) * ⟪v k, u j⟫_ℂ := by
      rw [inner_sub_right, hA j, inner_smul_right, hBk]; ring
    rw [hcoeff, norm_mul, mul_pow]
  exact ⟨σ₀, by simpa only [hL_perm, hLD_eq] using hle_LD⟩

private theorem norm_exp_mul_I_sub_exp_mul_I (α β : ℝ) :
    ‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((α - β) / 2)| := by
  have h1 : (((α + β) / 2 : ℝ) : ℂ) * Complex.I + (((α - β) / 2 : ℝ) : ℂ) * Complex.I =
      (α : ℂ) * Complex.I := by push_cast; ring
  have h2 : (((α + β) / 2 : ℝ) : ℂ) * Complex.I + -((((α - β) / 2 : ℝ) : ℂ) * Complex.I) =
      (β : ℂ) * Complex.I := by push_cast; ring
  have hsin : Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) =
      2 * Complex.I * (Real.sin ((α - β) / 2) : ℂ) := by
    rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have hfac : Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I) =
      Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * Complex.I) *
        (2 * Complex.I * (Real.sin ((α - β) / 2) : ℂ)) := by
    rw [← hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add, h1, h2]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem arcsin_le_div_sqrt_one_sub_sq {u c : ℝ} (hu : 0 ≤ u) (huc : u ≤ c) (hc : c < 1) :
    Real.arcsin u ≤ u / √(1 - c ^ 2) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  have h1c_pos : 0 < 1 - c ^ 2 := by nlinarith
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope Real.arcsin
    (fun x ↦ 1 / √(1 - x ^ 2)) hu_pos Real.continuous_arcsin.continuousOn
    (fun x hx ↦ Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2]))
  rw [Real.arcsin_zero, sub_zero, sub_zero] at hslope
  have hdiv_le : 1 / √(1 - t ^ 2) ≤ 1 / √(1 - c ^ 2) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.2 h1c_pos)
      (Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2]))
  have harcsin : Real.arcsin u = u * (1 / √(1 - t ^ 2)) := by
    rw [hslope]; field_simp [hu_pos.ne']
  rw [harcsin, div_eq_mul_one_div u]
  exact mul_le_mul_of_nonneg_left hdiv_le hu_pos.le

private theorem abs_abs_arg_sub_abs_arg_le {z w : ℂ} {c : ℝ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hc1 : c < 1) (hzw : ‖z - w‖ ≤ 2 * c) :
    |(|Complex.arg z| - |Complex.arg w|)| ≤ ‖z - w‖ / √(1 - c ^ 2) := by
  set α := Complex.arg z
  set β := Complex.arg w
  have hα : |α| ≤ Real.pi := Complex.abs_arg_le_pi z
  have hβ : |β| ≤ Real.pi := Complex.abs_arg_le_pi w
  set δ := min |α - β| (2 * Real.pi - |α - β|)
  have hab_le : |α - β| ≤ 2 * Real.pi := (abs_sub α β).trans (by linarith)
  have hδ_le_pi : δ ≤ Real.pi := by
    rcases le_total |α - β| (2 * Real.pi - |α - β|) with h | h
    · rw [show δ = |α - β| from min_eq_left h]; linarith
    · rw [show δ = 2 * Real.pi - |α - β| from min_eq_right h]; linarith
  have hsin_eq : ‖z - w‖ = 2 * Real.sin (δ / 2) := by
    have hz_exp : Complex.exp ((α : ℂ) * Complex.I) = z := by
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
    have hw_exp : Complex.exp ((β : ℂ) * Complex.I) = w := by
      simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
    rw [← hz_exp, ← hw_exp, norm_exp_mul_I_sub_exp_mul_I]
    have hsin_abs : |Real.sin ((α - β) / 2)| = Real.sin (|α - β| / 2) := by
      rcases le_total 0 (α - β) with h | h
      · rw [abs_of_nonneg h]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by rw [abs_of_nonneg h] at hab_le; linarith))
      · rw [abs_of_nonpos h, show -(α - β) / 2 = -((α - β) / 2) by ring, Real.sin_neg,
          abs_of_nonpos]
        have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (x := -((α - β) / 2)) (by linarith)
          (by rw [abs_of_nonpos h] at hab_le; linarith)
        rw [Real.sin_neg] at hpos; linarith
    rw [hsin_abs]
    congr 1
    rcases le_total |α - β| (2 * Real.pi - |α - β|) with h | h
    · rw [show δ = |α - β| from min_eq_left h]
    · rw [show δ = 2 * Real.pi - |α - β| from min_eq_right h,
        show (2 * Real.pi - |α - β|) / 2 = Real.pi - |α - β| / 2 by ring, Real.sin_pi_sub]
  have htri : |(|α| - |β|)| ≤ δ :=
    le_min (abs_abs_sub_abs_le_abs_sub α β) (abs_le.2 ⟨by linarith [abs_sub α β],
      by linarith [abs_sub α β]⟩)
  have harc := arcsin_le_div_sqrt_one_sub_sq (show 0 ≤ ‖z - w‖ / 2 by positivity)
    (by linarith) hc1
  have hδ_nn : 0 ≤ δ := le_min (abs_nonneg (α - β)) (by linarith)
  have hδ_half : Real.arcsin (‖z - w‖ / 2) = δ / 2 := by
    rw [show ‖z - w‖ / 2 = Real.sin (δ / 2) by linarith]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)
  rw [hδ_half] at harc
  linarith [show 2 * (‖z - w‖ / 2 / √(1 - c ^ 2)) = ‖z - w‖ / √(1 - c ^ 2) by ring]

/-- Eigenangle `ℓ²` perturbation bound for unitary operators under Frobenius perturbation
`ε < 2`. -/
theorem sqrt_sum_sq_arg_sub_le_of_frobenius_le {N : ℕ}
    (A B : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    (u v : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (lam mu : Fin N → ℂ)
    (hA : ∀ j, A (u j) = lam j • u j) (hB : ∀ k, B (v k) = mu k • v k)
    (hlam : ∀ j, ‖lam j‖ = 1) (hmu : ∀ k, ‖mu k‖ = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε < 2)
    (hfrob : ∑ j : Fin N, ‖A (u j) - B (u j)‖ ^ 2 ≤ ε ^ 2) :
    √(∑ j : Fin N, Complex.arg (lam j) ^ 2) - √(∑ k : Fin N, Complex.arg (mu k) ^ 2) ≤
      ε / √(1 - (ε / 2) ^ 2) := by
  obtain ⟨σ, hσ⟩ := exists_perm_sum_sq_sub_eigenvalue_le A B u v lam mu hA hB
  have hsum_le : ∑ j : Fin N, ‖lam j - mu (σ j)‖ ^ 2 ≤ ε ^ 2 := hσ.trans hfrob
  have hden_pos : 0 < 1 - (ε / 2) ^ 2 := by nlinarith
  have harg_pt (j : Fin N) :
      |(|Complex.arg (lam j)| - |Complex.arg (mu (σ j))|)| ≤
        ‖lam j - mu (σ j)‖ / √(1 - (ε / 2) ^ 2) := by
    have hj : ‖lam j - mu (σ j)‖ ≤ ε := (sq_le_sq₀ (norm_nonneg _) hε0).1
      ((Finset.single_le_sum (f := fun i ↦ ‖lam i - mu (σ i)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hsum_le)
    exact abs_abs_arg_sub_abs_arg_le (hlam j) (hmu (σ j)) (by linarith) (by linarith)
  let a : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j ↦ |Complex.arg (lam j)|
  let b : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j ↦ |Complex.arg (mu (σ j))|
  have ha : ‖a‖ = √(∑ j : Fin N, Complex.arg (lam j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [a]
  have hb : ‖b‖ = √(∑ k : Fin N, Complex.arg (mu k) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simpa [b] using congrArg Real.sqrt (Equiv.sum_comp σ fun k ↦ Complex.arg (mu k) ^ 2)
  have hab : ‖a - b‖ ≤ ε / √(1 - (ε / 2) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (div_nonneg hε0 (Real.sqrt_nonneg _))).1 ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), div_pow, Real.sq_sqrt hden_pos.le]
    calc ∑ j : Fin N, ‖(a - b).ofLp j‖ ^ 2
        ≤ ∑ j : Fin N, (‖lam j - mu (σ j)‖ / √(1 - (ε / 2) ^ 2)) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by
            simpa [a, b, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (harg_pt j) 2
      _ = (∑ j : Fin N, ‖lam j - mu (σ j)‖ ^ 2) / (1 - (ε / 2) ^ 2) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [div_pow, Real.sq_sqrt hden_pos.le]
      _ ≤ ε ^ 2 / (1 - (ε / 2) ^ 2) := div_le_div_of_nonneg_right hsum_le hden_pos.le
  have hrev : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := by
    have := norm_add_le (a - b) b; simp only [sub_add_cancel] at this; linarith
  rw [← ha, ← hb]
  exact hrev.trans hab

private def diagUnitary {N : ℕ} (θ : Fin N → ℝ) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) where
  toFun x := WithLp.toLp 2 fun j ↦ Complex.exp ((θ j : ℂ) * Complex.I) * x.ofLp j
  invFun x := WithLp.toLp 2 fun j ↦ Complex.exp (-((θ j : ℂ) * Complex.I)) * x.ofLp j
  left_inv x := by ext j; simp [← mul_assoc, ← Complex.exp_add]
  right_inv x := by ext j; simp [← mul_assoc, ← Complex.exp_add]
  map_add' x y := by ext j; simp [mul_add]
  map_smul' c x := by
    ext j; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.norm_exp_ofReal_mul_I]

/-- Unitary arc-distance triangle inequality via discrete eigenbasis-path telescoping: the
`ℓ²` eigenangle norm of the composition `Q₂.trans Q₁` is bounded by the sum of the `ℓ²`
eigenangle norms of `Q₁` and `Q₂`. -/
theorem sqrt_sum_sq_arg_trans_le {N : ℕ}
    (Q₁ Q₂ : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    (u₁ u₂ u₁₂ : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (lam₁ lam₂ lam₁₂ : Fin N → ℂ)
    (hQ₁ : ∀ j, Q₁ (u₁ j) = lam₁ j • u₁ j)
    (hQ₂ : ∀ j, Q₂ (u₂ j) = lam₂ j • u₂ j)
    (hQ₁₂ : ∀ j, (Q₂.trans Q₁) (u₁₂ j) = lam₁₂ j • u₁₂ j)
    (hlam₁ : ∀ j, ‖lam₁ j‖ = 1) (hlam₂ : ∀ j, ‖lam₂ j‖ = 1) (hlam₁₂ : ∀ j, ‖lam₁₂ j‖ = 1) :
    √(∑ j : Fin N, Complex.arg (lam₁₂ j) ^ 2) ≤
      √(∑ j : Fin N, Complex.arg (lam₁ j) ^ 2) + √(∑ j : Fin N, Complex.arg (lam₂ j) ^ 2) := by
  set L : ℝ := √(∑ j : Fin N, Complex.arg (lam₂ j) ^ 2)
  have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
  set step : ℝ → (EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)) := fun t ↦
    u₂.repr.trans ((diagUnitary fun j ↦ t * Complex.arg (lam₂ j)).trans u₂.repr.symm)
  have hstep_apply (t : ℝ) (j : Fin N) :
      step t (u₂ j) = Complex.exp (((t * Complex.arg (lam₂ j) : ℝ) : ℂ) * Complex.I) • u₂ j := by
    have hdiag : diagUnitary (fun i ↦ t * Complex.arg (lam₂ i)) (u₂.repr (u₂ j)) =
        Complex.exp (((t * Complex.arg (lam₂ j) : ℝ) : ℂ) * Complex.I) • u₂.repr (u₂ j) := by
      ext i
      simp only [diagUnitary, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, OrthonormalBasis.repr_self, WithLp.ofLp_toLp, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
      split_ifs with hij
      · subst hij; simp
      · simp
    simp only [step, LinearIsometryEquiv.trans_apply, hdiag, map_smul,
      LinearIsometryEquiv.symm_apply_apply]
  have hstep0 : step 0 = LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin N)) := by
    apply LinearIsometryEquiv.ext
    intro x
    have hlin : (step 0).toLinearMap = LinearMap.id :=
      u₂.toBasis.ext fun j ↦ by
        change step 0 (u₂ j) = u₂ j
        simp [hstep_apply 0 j]
    exact LinearMap.congr_fun hlin x
  have hstep1 : step 1 = Q₂ := by
    apply LinearIsometryEquiv.ext
    intro x
    have hlin : (step 1).toLinearMap = Q₂.toLinearMap :=
      u₂.toBasis.ext fun j ↦ by
        change step 1 (u₂ j) = Q₂ (u₂ j)
        rw [hstep_apply 1 j, one_mul, hQ₂ j]
        rw [show Complex.exp ((Complex.arg (lam₂ j) : ℂ) * Complex.I) = lam₂ j by
          simpa [hlam₂ j] using Complex.norm_mul_exp_arg_mul_I (lam₂ j)]
    exact LinearMap.congr_fun hlin x
  have hbound_n : ∀ n : ℕ, L / 2 < (n : ℝ) →
      √(∑ j : Fin N, Complex.arg (lam₁₂ j) ^ 2) - √(∑ j : Fin N, Complex.arg (lam₁ j) ^ 2) ≤
        L / √(1 - (L / (2 * (n : ℝ))) ^ 2) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    let U : ℕ → (EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)) :=
      fun k ↦ (step ((k : ℝ) / (n : ℝ))).trans Q₁
    have hU0 : U 0 = Q₁ := by simp [U, hstep0]
    have hUn : U n = Q₂.trans Q₁ := by simp [U, div_self hn_ne, hstep1]
    have hex (k : ℕ) :=
      exists_orthonormalBasis_eigenvector_unitary finrank_euclideanSpace_fin (U k)
    classical
    let b : ℕ → OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) := fun k ↦
      if k = 0 then u₁ else if k = n then u₁₂ else (hex k).choose
    let ν : ℕ → Fin N → ℂ := fun k ↦
      if k = 0 then lam₁ else if k = n then lam₁₂ else (hex k).choose_spec.choose
    have hb_eig (k : ℕ) (j : Fin N) : U k (b k j) = ν k j • b k j := by
      simp only [b, ν]
      split_ifs with h0 h1
      · subst h0; simpa [hU0] using hQ₁ j
      · subst h1; simpa [hUn] using hQ₁₂ j
      · exact (hex k).choose_spec.choose_spec.1 j
    have hν_norm (k : ℕ) (j : Fin N) : ‖ν k j‖ = 1 := by
      simp only [ν]
      split_ifs with h0 h1
      · exact hlam₁ j
      · exact hlam₁₂ j
      · exact (hex k).choose_spec.choose_spec.2 j
    let g : ℕ → ℝ := fun k ↦ √(∑ j : Fin N, Complex.arg (ν k j) ^ 2)
    have hstep_le (k : ℕ) :
        g (k + 1) - g k ≤ (L / (n : ℝ)) / √(1 - (L / (2 * (n : ℝ))) ^ 2) := by
      have hfrob : ∑ j : Fin N, ‖U (k + 1) (b (k + 1) j) - U k (b (k + 1) j)‖ ^ 2 ≤
          (L / (n : ℝ)) ^ 2 := by
        have hch := sum_norm_apply_sq_eq ((U (k + 1)).toLinearMap - (U k).toLinearMap)
          (b (k + 1)) u₂
        have hch' : ∑ j : Fin N, ‖U (k + 1) (b (k + 1) j) - U k (b (k + 1) j)‖ ^ 2 =
            ∑ j : Fin N, ‖U (k + 1) (u₂ j) - U k (u₂ j)‖ ^ 2 := hch
        rw [hch']
        calc ∑ j : Fin N, ‖U (k + 1) (u₂ j) - U k (u₂ j)‖ ^ 2
            = ∑ j : Fin N, ‖Complex.exp (((((k + 1 : ℕ) : ℝ) / (n : ℝ) *
                Complex.arg (lam₂ j) : ℝ) : ℂ) * Complex.I) -
                Complex.exp ((((k : ℝ) / (n : ℝ) *
                Complex.arg (lam₂ j) : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [U, LinearIsometryEquiv.trans_apply, ← map_sub, Q₁.norm_map,
                hstep_apply, ← sub_smul, norm_smul, u₂.orthonormal.1 j, mul_one]
          _ ≤ ∑ j : Fin N, (Complex.arg (lam₂ j) / (n : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_exp_mul_I_sub_exp_mul_I, show (((k + 1 : ℕ) : ℝ) / (n : ℝ) *
                Complex.arg (lam₂ j) - (k : ℝ) / (n : ℝ) * Complex.arg (lam₂ j)) / 2 =
                Complex.arg (lam₂ j) / (2 * (n : ℝ)) by push_cast; field_simp [hn_ne]; ring]
              have hsin_le : 2 * |Real.sin (Complex.arg (lam₂ j) / (2 * (n : ℝ)))| ≤
                  |Complex.arg (lam₂ j) / (n : ℝ)| := by
                have h1 := Real.abs_sin_le_abs (x := Complex.arg (lam₂ j) / (2 * (n : ℝ)))
                have h2 : 2 * |Complex.arg (lam₂ j) / (2 * (n : ℝ))| =
                    |Complex.arg (lam₂ j) / (n : ℝ)| := by
                  rw [abs_div, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                    abs_of_pos hn_pos]
                  field_simp [hn_ne]
                linarith
              simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hsin_le 2
          _ = (L / (n : ℝ)) ^ 2 := by
              rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_div]
              exact Finset.sum_congr rfl fun j _ ↦ div_pow _ _ 2
      simpa only [g, show (L / (n : ℝ)) / 2 = L / (2 * (n : ℝ)) by ring] using
        sqrt_sum_sq_arg_sub_le_of_frobenius_le (U (k + 1)) (U k) (b (k + 1)) (b k)
          (ν (k + 1)) (ν k) (hb_eig (k + 1)) (hb_eig k) (hν_norm (k + 1)) (hν_norm k)
          (div_nonneg hL_nn hn_pos.le) ((div_lt_iff₀ hn_pos).2 (by linarith)) hfrob
    have htele : g n - g 0 ≤
        ∑ _k ∈ Finset.range n, (L / (n : ℝ)) / √(1 - (L / (2 * (n : ℝ))) ^ 2) := by
      rw [← Finset.sum_range_sub g n]; exact Finset.sum_le_sum fun k _ ↦ hstep_le k
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn_pos
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htele
    have hsimp : (n : ℝ) * ((L / (n : ℝ)) / √(1 - (L / (2 * (n : ℝ))) ^ 2)) =
        L / √(1 - (L / (2 * (n : ℝ))) ^ 2) := by field_simp [hn_ne]
    simpa only [g, ν, ↓reduceIte, hn0, hsimp] using htele
  have htend : Filter.Tendsto (fun n : ℕ ↦ L / √(1 - (L / (2 * (n : ℝ))) ^ 2))
      Filter.atTop (nhds L) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ L / (2 * (n : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
    have hden : Filter.Tendsto (fun n : ℕ ↦ √(1 - (L / (2 * (n : ℝ))) ^ 2))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (L / (2 * (n : ℝ))) ^ 2)
          Filter.atTop (nhds (1 - 0 ^ 2)) := tendsto_const_nhds.sub (h0.pow 2)
      rw [show (1 : ℝ) - 0 ^ 2 = 1 by norm_num] at h1
      have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
      simpa only [Function.comp_def, Real.sqrt_one] using h2
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ L / √(1 - (L / (2 * (n : ℝ))) ^ 2))
        Filter.atTop (nhds (L / 1)) :=
      Filter.Tendsto.div tendsto_const_nhds hden one_ne_zero
    simpa only [div_one] using hdiv
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      √(∑ j : Fin N, Complex.arg (lam₁₂ j) ^ 2) - √(∑ j : Fin N, Complex.arg (lam₁ j) ^ 2) ≤
        L / √(1 - (L / (2 * (n : ℝ))) ^ 2) := by
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (L / 2))] with n hn
    exact hbound_n n ((Nat.le_ceil (L / 2)).trans_lt (Nat.cast_lt.2 hn))
  linarith [ge_of_tendsto htend hev]

end

end LinearIsometryEquiv
