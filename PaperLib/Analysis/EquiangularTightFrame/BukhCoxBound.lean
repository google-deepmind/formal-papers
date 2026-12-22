module

public import PaperLib.Analysis.EquiangularTightFrame.BukhCox

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# General Bukh–Cox Coherence Lower Bound

Full unconditional proof under standard Lean axioms of the Bukh–Cox worst-case pairwise coherence
lower bound (Boris Bukh and Christopher Cox, *Israel Journal of Mathematics* 238(1):359–388, 2020,
Theorem 2) for any `n > d > 0` unit vectors in a `d`-dimensional inner product space `H` over an
`RCLike` scalar field `𝕜` (`ℝ` or `ℂ`).

## Main declarations

- `InnerProductSpace.bukh_cox_bound`: full general Bukh–Cox coherence lower bound for all
  `0 < Module.finrank 𝕜 H < n` under standard Lean axioms.
-/

public section
noncomputable section

open Matrix Module WithLp
open scoped ComplexConjugate InnerProductSpace

namespace InnerProductSpace

private lemma rcLike_finrank_cases (𝕜 : Type*) [RCLike 𝕜] :
    Module.finrank ℝ 𝕜 = 1 ∨ Module.finrank ℝ 𝕜 = 2 := by
  have := Module.finrank_pos (R := ℝ) (M := 𝕜); have := RCLike.finrank_le_two 𝕜; omega

private lemma rcLike_im_zero_of_finrank_one {𝕜 : Type*} [RCLike 𝕜]
    (h : Module.finrank ℝ 𝕜 = 1) (z : 𝕜) : RCLike.im z = 0 := by
  have hI : (RCLike.I : 𝕜) = 0 := by
    by_contra hI
    have hli : LinearIndependent ℝ ![1, (RCLike.I : 𝕜)] := by
      rw [LinearIndependent.pair_iff]; intro a b hab
      have ha : a = 0 := by
        simpa [RCLike.real_smul_eq_coe_mul, RCLike.I_re_ax] using congrArg RCLike.re hab
      subst ha; simp only [zero_smul, zero_add, smul_eq_zero, or_iff_left hI] at hab
      exact ⟨rfl, hab⟩
    have := hli.fintype_card_le_finrank; simp [h] at this
  have hz := RCLike.re_add_im z; rw [hI, mul_zero, add_zero] at hz; rw [← hz, RCLike.ofReal_im]

private lemma rcLike_mul_conj_sq {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    z * conj z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by rw [RCLike.mul_conj, ← RCLike.ofReal_pow]

private lemma continuous_sum_aux {ι X Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] (s : Finset ι) (f : ι → X → Y)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_aux {ι X Y : Type*} [TopologicalSpace X] [CommMonoid Y]
    [TopologicalSpace Y] [ContinuousMul Y] (s : Finset ι) (f : ι → X → Y)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    rw [show (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x from
      funext fun _ ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_le_pow_card_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (R : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ R) : ∏ i ∈ s, f i ≤ R ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hR : 0 ≤ R :=
      (h0 a (Finset.mem_insert_self a s)).trans (hle a (Finset.mem_insert_self a s))
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)) hR

/-! ### Step 1: Dual Parseval frame from the synthesis kernel -/

private lemma exists_dual_parseval_frame {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H] {n : ℕ}
    (hnd : Module.finrank 𝕜 H < n) (τ : Fin n → H) :
    let q := n - Module.finrank 𝕜 H
    ∃ v : Fin n → EuclideanSpace 𝕜 (Fin q),
      (∀ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_𝕜 • v k = 0) ∧
      (∀ x : EuclideanSpace 𝕜 (Fin q), ∑ k : Fin n, ‖⟪v k, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2) := by
  intro q
  let U : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] H :=
    { toFun := fun x ↦ ∑ k : Fin n, x k • τ k
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hker_dim : q ≤ Module.finrank 𝕜 (LinearMap.ker U) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker U
    rw [finrank_euclideanSpace_fin] at hrn
    have := Submodule.finrank_le (LinearMap.range U); omega
  let e := stdOrthonormalBasis 𝕜 (LinearMap.ker U)
  let b : Fin q → EuclideanSpace 𝕜 (Fin n) := fun i ↦
    (e ⟨i.val, lt_of_lt_of_le i.isLt hker_dim⟩ : EuclideanSpace 𝕜 (Fin n))
  have hb_ker : ∀ i : Fin q, ∑ k : Fin n, b i k • τ k = 0 := fun i ↦
    LinearMap.mem_ker.mp (e ⟨i.val, lt_of_lt_of_le i.isLt hker_dim⟩).property
  have hb_orth : ∀ i i' : Fin q, ⟪b i, b i'⟫_𝕜 = if i = i' then 1 else 0 := fun i i' ↦ by
    simpa [b, Fin.ext_iff] using (orthonormal_iff_ite.mp e.orthonormal)
      ⟨i.val, lt_of_lt_of_le i.isLt hker_dim⟩ ⟨i'.val, lt_of_lt_of_le i'.isLt hker_dim⟩
  let v : Fin n → EuclideanSpace 𝕜 (Fin q) := fun k ↦ toLp 2 fun i ↦ b i k
  refine ⟨v, fun j ↦ ?_, fun x ↦ ?_⟩
  · ext i; simp only [PiLp.zero_apply]
    have hcoord : ∀ s : Finset (Fin n),
        (∑ k ∈ s, ⟪τ j, τ k⟫_𝕜 • v k) i = ∑ k ∈ s, ⟪τ j, τ k⟫_𝕜 * b i k := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, v, ih]
    rw [hcoord Finset.univ, show ∑ k : Fin n, ⟪τ j, τ k⟫_𝕜 * b i k =
        ⟪τ j, ∑ k : Fin n, b i k • τ k⟫_𝕜 by
      rw [inner_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, mul_comm],
      hb_ker i, inner_zero_right]
  · have hnorm_sq : ∀ z : 𝕜, ‖z‖ ^ 2 = RCLike.re (z * conj z) := fun z ↦ by
      rw [rcLike_mul_conj_sq, RCLike.ofReal_re]
    have hsum_k : ∑ k : Fin n, ⟪v k, x⟫_𝕜 * conj ⟪v k, x⟫_𝕜 = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
      have h1 : ∀ k : Fin n, ⟪v k, x⟫_𝕜 * conj ⟪v k, x⟫_𝕜 =
          ∑ i : Fin q, ∑ i' : Fin q, (x i * conj (x i')) * (b i' k * conj (b i k)) := fun k ↦ by
        rw [show ⟪v k, x⟫_𝕜 = ∑ i : Fin q, x i * conj (b i k) by
          simp [v, PiLp.inner_apply, RCLike.inner_apply], map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i' _ ↦ by
          simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
      simp_rw [h1]; rw [Finset.sum_comm]
      calc
        ∑ i : Fin q, ∑ k : Fin n, ∑ i' : Fin q, (x i * conj (x i')) * (b i' k * conj (b i k))
          = ∑ i : Fin q, ∑ i' : Fin q, (x i * conj (x i')) * ⟪b i, b i'⟫_𝕜 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [← Finset.mul_sum]; simp [PiLp.inner_apply, RCLike.inner_apply]
        _ = ∑ i : Fin q, x i * conj (x i) := Finset.sum_congr rfl fun i _ ↦ by simp [hb_orth]
        _ = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
            rw [EuclideanSpace.norm_sq_eq, RCLike.ofReal_sum]
            exact Finset.sum_congr rfl fun i _ ↦ rcLike_mul_conj_sq (x i)
    simp_rw [hnorm_sq, ← map_sum, hsum_k, RCLike.ofReal_re]

/-! ### Step 2: Matrix spectral helpers, determinant derivative, and `L¹`-isotropic position -/

private lemma toEuclideanLin_coord {𝕜 : Type*} [RCLike 𝕜] {q : ℕ}
    (A : Matrix (Fin q) (Fin q) 𝕜) (u : EuclideanSpace 𝕜 (Fin q)) (i : Fin q) :
    A.toEuclideanLin u i = ∑ j : Fin q, A i j * u j := rfl

private lemma toEuclideanLin_mul_apply {𝕜 : Type*} [RCLike 𝕜] {q : ℕ}
    (A B : Matrix (Fin q) (Fin q) 𝕜) (u : EuclideanSpace 𝕜 (Fin q)) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  ext i; simp only [toEuclideanLin_coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private lemma toEuclideanLin_one_apply {𝕜 : Type*} [RCLike 𝕜] {q : ℕ}
    (u : EuclideanSpace 𝕜 (Fin q)) : (1 : Matrix (Fin q) (Fin q) 𝕜).toEuclideanLin u = u := by
  ext i; rw [toEuclideanLin_coord]; simp [Matrix.one_apply]

private lemma toEuclideanLin_eigenvectorBasis {𝕜 : Type*} [RCLike 𝕜] {q : ℕ}
    {A : Matrix (Fin q) (Fin q) 𝕜} (hA : A.IsHermitian) (i : Fin q) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = (hA.eigenvalues i : 𝕜) • hA.eigenvectorBasis i := by
  ext j
  simpa [toEuclideanLin_coord, Matrix.mulVec, dotProduct, RCLike.real_smul_eq_coe_mul] using
    congrFun (hA.mulVec_eigenvectorBasis i) j

private lemma toEuclideanLin_spectral_decomp {𝕜 : Type*} [RCLike 𝕜] {q : ℕ}
    {A : Matrix (Fin q) (Fin q) 𝕜} (hA : A.IsHermitian) (u : EuclideanSpace 𝕜 (Fin q)) :
    A.toEuclideanLin u = ∑ i : Fin q,
      (⟪hA.eigenvectorBasis i, u⟫_𝕜 * (hA.eigenvalues i : 𝕜)) • hA.eigenvectorBasis i := by
  conv_lhs => rw [← hA.eigenvectorBasis.sum_repr' u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, toEuclideanLin_eigenvectorBasis hA i, smul_smul]

private lemma re_inner_toEuclideanLin_eq_sum_eigenvalues {𝕜 : Type*} [RCLike 𝕜] {q : ℕ}
    {A : Matrix (Fin q) (Fin q) 𝕜} (hA : A.IsHermitian) (u : EuclideanSpace 𝕜 (Fin q)) :
    RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 =
      ∑ i : Fin q, hA.eigenvalues i * ‖⟪hA.eigenvectorBasis i, u⟫_𝕜‖ ^ 2 := by
  have hinner : ⟪u, A.toEuclideanLin u⟫_𝕜 =
      ∑ i : Fin q, ((hA.eigenvalues i * ‖⟪hA.eigenvectorBasis i, u⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [toEuclideanLin_spectral_decomp hA u, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm u (hA.eigenvectorBasis i)]
    calc
      ⟪hA.eigenvectorBasis i, u⟫_𝕜 * (hA.eigenvalues i : 𝕜) * conj ⟪hA.eigenvectorBasis i, u⟫_𝕜
        = (hA.eigenvalues i : 𝕜) * (⟪hA.eigenvectorBasis i, u⟫_𝕜 *
            conj ⟪hA.eigenvectorBasis i, u⟫_𝕜) := by ring
      _ = ((hA.eigenvalues i * ‖⟪hA.eigenvectorBasis i, u⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
          rw [rcLike_mul_conj_sq, ← RCLike.ofReal_mul]
  rw [hinner, map_sum]; simp

private lemma norm_sq_toEuclideanLin_eq_sum_eigenvalues {𝕜 : Type*} [RCLike 𝕜] {q : ℕ}
    {A : Matrix (Fin q) (Fin q) 𝕜} (hA : A.IsHermitian) (u : EuclideanSpace 𝕜 (Fin q)) :
    ‖A.toEuclideanLin u‖ ^ 2 =
      ∑ i : Fin q, (hA.eigenvalues i) ^ 2 * ‖⟪hA.eigenvectorBasis i, u⟫_𝕜‖ ^ 2 := by
  rw [← hA.eigenvectorBasis.sum_sq_norm_inner_right (A.toEuclideanLin u)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanLin_spectral_decomp hA u, inner_sum]
  have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal
  have hterm : ∑ j : Fin q, ⟪hA.eigenvectorBasis i,
      (⟪hA.eigenvectorBasis j, u⟫_𝕜 * (hA.eigenvalues j : 𝕜)) • hA.eigenvectorBasis j⟫_𝕜 =
      ⟪hA.eigenvectorBasis i, u⟫_𝕜 * (hA.eigenvalues i : 𝕜) := by simp [inner_smul_right, horth]
  rw [hterm, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs, mul_comm]

private lemma hasDerivAt_finset_prod {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜]
    (s : Finset ι) (f : ι → ℝ → 𝕜) (f' : ι → 𝕜) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t) (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) x := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    rw [show (fun t ↦ ∏ i ∈ insert a s, f i t) = fun t ↦ f a t * ∏ i ∈ s, f i t from
      funext fun _ ↦ Finset.prod_insert ha]
    convert (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a), Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hai, Finset.prod_insert (by simp [ha]), mul_assoc]

private lemma hasDerivAt_re_det_one_add_smul {𝕜 : Type*} [RCLike 𝕜] {q : ℕ}
    (K : Matrix (Fin q) (Fin q) 𝕜) :
    HasDerivAt (fun t : ℝ ↦ RCLike.re (1 + (t : 𝕜) • K).det) (RCLike.re K.trace) 0 := by
  have hterm : ∀ σ : Equiv.Perm (Fin q),
      HasDerivAt (fun t : ℝ ↦ ∏ i : Fin q, (1 + (t : 𝕜) • K) (σ i) i)
        (if σ = 1 then K.trace else 0) 0 := fun σ ↦ by
    have hfac : ∀ i ∈ (Finset.univ : Finset (Fin q)),
        HasDerivAt (fun t : ℝ ↦ (1 + (t : 𝕜) • K) (σ i) i) (K (σ i) i) 0 := fun i _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : 𝕜)) (1 : 𝕜) 0 := by
        simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := (0 : ℝ))
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul,
        RCLike.real_smul_eq_coe_mul] using
          (h1.mul_const (K (σ i) i)).const_add ((1 : Matrix (Fin q) (Fin q) 𝕜) (σ i) i)
    convert hasDerivAt_finset_prod Finset.univ (fun i t ↦ (1 + (t : 𝕜) • K) (σ i) i)
      (fun i ↦ K (σ i) i) 0 hfac using 1
    split_ifs with hσ
    · subst hσ; simp [Matrix.trace, Matrix.diag]
    · symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have ⟨i₁, hi₁⟩ : ∃ i₁ : Fin q, σ i₁ ≠ i₁ := by
        by_contra h; push Not at h; exact hσ (Equiv.ext h)
      have hi₂ : σ (σ i₁) ≠ σ i₁ := fun h ↦ hi₁ (σ.injective h)
      have hzero : ∏ j ∈ Finset.univ.erase i, (1 + ((0 : ℝ) : 𝕜) • K) (σ j) j = 0 := by
        by_cases h1 : i₁ = i
        · subst h1
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi₁, Finset.mem_univ _⟩)
            (by simp [hi₂])
        · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩) (by simp [hi₁])
      rw [hzero, zero_mul]
  have hdet : HasDerivAt (fun t : ℝ ↦ (1 + (t : 𝕜) • K).det) K.trace 0 := by
    rw [show (fun t : ℝ ↦ (1 + (t : 𝕜) • K).det) = fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin q),
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : Fin q, (1 + (t : 𝕜) • K) (σ i) i from
      funext fun t ↦ by
        rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]]
    convert HasDerivAt.fun_sum fun σ _ ↦ (hterm σ).const_mul ((Equiv.Perm.sign σ : ℤ) : 𝕜)
      using 1
    simp
  exact RCLike.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdet

private lemma herm_pos_det_pos {𝕜 : Type*} [RCLike 𝕜] {q : ℕ}
    {A : Matrix (Fin q) (Fin q) 𝕜} (hA : A.IsHermitian) (hpos : ∀ i, 0 < hA.eigenvalues i) :
    0 < RCLike.re A.det ∧ A.det = (RCLike.re A.det : 𝕜) := by
  have hreal : A.det = ((∏ i : Fin q, hA.eigenvalues i : ℝ) : 𝕜) := by
    rw [hA.det_eq_prod_eigenvalues, RCLike.ofReal_prod]
  exact ⟨by rw [hreal, RCLike.ofReal_re]; exact Finset.prod_pos fun i _ ↦ hpos i,
    by rw [hreal, RCLike.ofReal_re]⟩

private lemma exists_hermitian_sqrt {𝕜 : Type*} [RCLike 𝕜] {q : ℕ}
    {A : Matrix (Fin q) (Fin q) 𝕜} (hA : A.IsHermitian) (hpos : ∀ i, 0 < hA.eigenvalues i) :
    ∃ B : Matrix (Fin q) (Fin q) 𝕜,
      B.IsHermitian ∧ B * B = A ∧ Function.Injective B.toEuclideanLin := by
  let U : Matrix (Fin q) (Fin q) 𝕜 := hA.eigenvectorUnitary
  let D : Matrix (Fin q) (Fin q) 𝕜 := Matrix.diagonal fun i ↦ (Real.sqrt (hA.eigenvalues i) : 𝕜)
  let B : Matrix (Fin q) (Fin q) 𝕜 := U * D * Uᴴ
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  have hD_herm : Dᴴ = D := by
    ext i j; simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hB_herm : B.IsHermitian := by
    change Bᴴ = B
    simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm,
      Matrix.mul_assoc]
  have hB_sq : B * B = A := by
    have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      simp only [Matrix.diagonal_apply, Function.comp_apply]
      split_ifs with h
      · rw [← map_mul, Real.mul_self_sqrt (hpos i).le]
      · rfl
    calc
      B * B = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [B, Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = A := by
        rw [hDD]
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hA.spectral_theorem.symm
  refine ⟨B, hB_herm, hB_sq, fun x y hxy ↦ ?_⟩
  have hAxy : A.toEuclideanLin (x - y) = 0 := by
    rw [← hB_sq, toEuclideanLin_mul_apply, map_sub, hxy, sub_self, map_zero]
  have h0 : ∑ i : Fin q, hA.eigenvalues i * ‖⟪hA.eigenvectorBasis i, x - y⟫_𝕜‖ ^ 2 = 0 := by
    rw [← re_inner_toEuclideanLin_eq_sum_eigenvalues hA, hAxy, inner_zero_right, map_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (hpos j).le (sq_nonneg _)).mp h0
  have hnorm : ‖x - y‖ ^ 2 = 0 := by
    rw [← hA.eigenvectorBasis.sum_sq_norm_inner_right]
    exact Finset.sum_eq_zero fun i _ ↦
      (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left (hpos i).ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

private lemma l1_sublevel_compact {𝕜 : Type*} [RCLike 𝕜] {n q : ℕ}
    (v : Fin n → EuclideanSpace 𝕜 (Fin q)) {r R c : ℝ} (hr : 0 < r) (hR : 0 < R) :
    let E := EuclideanSpace 𝕜 (Fin q)
    let F : Matrix (Fin q) (Fin q) 𝕜 → ℝ := fun A ↦
      ∑ k : Fin n, Real.sqrt (RCLike.re ⟪v k, A.toEuclideanLin (v k)⟫_𝕜)
    Continuous F ∧
      IsCompact { A : Matrix (Fin q) (Fin q) 𝕜 | A.IsHermitian ∧
        (∀ u : E, r * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜) ∧
        (∀ u : E, RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 ≤ R * ‖u‖ ^ 2) ∧
        RCLike.re A.det = 1 ∧ F A ≤ c } := by
  intro E F
  have hcont_lin : ∀ u : E, Continuous (fun A : Matrix (Fin q) (Fin q) 𝕜 ↦ A.toEuclideanLin u) :=
    fun u ↦ by
      rw [show (fun A : Matrix (Fin q) (Fin q) 𝕜 ↦ A.toEuclideanLin u) =
          fun A ↦ toLp 2 fun i ↦ ∑ j : Fin q, A i j * u j from
        funext fun A ↦ by ext i; exact toEuclideanLin_coord A u i]
      refine (PiLp.continuous_toLp (p := 2) (β :=
        fun _ : Fin q ↦ 𝕜)).comp (continuous_pi fun i ↦ ?_)
      exact continuous_sum_aux Finset.univ (fun j (A : Matrix (Fin q) (Fin q) 𝕜) ↦ A i j * u j)
        fun j _ ↦ Continuous.mul (f := fun A : Matrix (Fin q) (Fin q) 𝕜 ↦ A i j)
          ((continuous_apply j).comp (continuous_apply i)) continuous_const
  have hcont_re : ∀ u : E,
      Continuous (fun A : Matrix (Fin q) (Fin q) 𝕜 ↦ RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜) :=
    fun u ↦ RCLike.continuous_re.comp (continuous_const.inner (hcont_lin u))
  have hcont_F : Continuous F :=
    continuous_sum_aux Finset.univ _ fun k _ ↦ Real.continuous_sqrt.comp (hcont_re (v k))
  have hcont_det : Continuous (fun A : Matrix (Fin q) (Fin q) 𝕜 ↦ RCLike.re A.det) := by
    refine RCLike.continuous_re.comp ?_
    change Continuous fun A : Matrix (Fin q) (Fin q) 𝕜 ↦ A.det
    rw [show (fun A : Matrix (Fin q) (Fin q) 𝕜 ↦ A.det) = fun A ↦ ∑ σ : Equiv.Perm (Fin q),
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : Fin q, A (σ i) i from
      funext fun A ↦ by
        rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]]
    exact continuous_sum_aux Finset.univ _ fun σ _ ↦ continuous_const.mul
      (continuous_prod_aux Finset.univ _ fun i _ ↦
        (continuous_apply i).comp (continuous_apply (σ i)))
  have hS_closed : IsClosed { A : Matrix (Fin q) (Fin q) 𝕜 | A.IsHermitian ∧
      (∀ u : E, r * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜) ∧
      (∀ u : E, RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 ≤ R * ‖u‖ ^ 2) ∧
      RCLike.re A.det = 1 ∧ F A ≤ c } := by
    have hc1 : IsClosed { A : Matrix (Fin q) (Fin q) 𝕜 | A.IsHermitian } := by
      have hct : Continuous (fun A : Matrix (Fin q) (Fin q) 𝕜 ↦ Aᴴ) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦
          continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
      exact isClosed_eq hct continuous_id
    have hc2 : IsClosed { A : Matrix (Fin q) (Fin q) 𝕜 |
        ∀ u : E, r * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 } := by
      rw [show { A : Matrix (Fin q) (Fin q) 𝕜 |
          ∀ u : E, r * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 } =
        ⋂ u : E, { A | r * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 } by ext; simp]
      exact isClosed_iInter fun u ↦ isClosed_le continuous_const (hcont_re u)
    have hc3 : IsClosed { A : Matrix (Fin q) (Fin q) 𝕜 |
        ∀ u : E, RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 ≤ R * ‖u‖ ^ 2 } := by
      rw [show { A : Matrix (Fin q) (Fin q) 𝕜 |
          ∀ u : E, RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 ≤ R * ‖u‖ ^ 2 } =
        ⋂ u : E, { A | RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 ≤ R * ‖u‖ ^ 2 } by ext; simp]
      exact isClosed_iInter fun u ↦ isClosed_le (hcont_re u) continuous_const
    exact hc1.inter (hc2.inter (hc3.inter
      ((isClosed_eq hcont_det continuous_const).inter (isClosed_le hcont_F continuous_const))))
  have hS_sub : { A : Matrix (Fin q) (Fin q) 𝕜 | A.IsHermitian ∧
      (∀ u : E, r * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜) ∧
      (∀ u : E, RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 ≤ R * ‖u‖ ^ 2) ∧
      RCLike.re A.det = 1 ∧ F A ≤ c } ⊆
      Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : 𝕜) R := by
    intro A ⟨hA, hlo, hhi, _, _⟩ i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have heig : ∀ l : Fin q, r ≤ hA.eigenvalues l ∧ hA.eigenvalues l ≤ R := fun l ↦ by
      have hnorm1 := hA.eigenvectorBasis.orthonormal.1 l
      have heval : RCLike.re ⟪hA.eigenvectorBasis l,
          A.toEuclideanLin (hA.eigenvectorBasis l)⟫_𝕜 = hA.eigenvalues l := by
        rw [toEuclideanLin_eigenvectorBasis hA l, inner_smul_right, inner_self_eq_norm_sq_to_K,
          hnorm1]; simp
      have h1 := hlo (hA.eigenvectorBasis l); have h2 := hhi (hA.eigenvectorBasis l)
      rw [hnorm1, one_pow, mul_one, heval] at h1 h2; exact ⟨h1, h2⟩
    let ej : E := EuclideanSpace.basisFun (Fin q) 𝕜 j
    have hej : ‖ej‖ = 1 := (EuclideanSpace.basisFun (Fin q) 𝕜).orthonormal.1 j
    have hsq : ‖A i j‖ ^ 2 ≤ R ^ 2 := by
      calc
        ‖A i j‖ ^ 2 = ‖A.toEuclideanLin ej i‖ ^ 2 := by
          rw [toEuclideanLin_coord]; simp [ej, EuclideanSpace.basisFun_apply]
        _ ≤ ‖A.toEuclideanLin ej‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.single_le_sum (f := fun l ↦ ‖A.toEuclideanLin ej l‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        _ = ∑ l : Fin q, (hA.eigenvalues l) ^ 2 * ‖⟪hA.eigenvectorBasis l, ej⟫_𝕜‖ ^ 2 :=
            norm_sq_toEuclideanLin_eq_sum_eigenvalues hA ej
        _ ≤ ∑ l : Fin q, R ^ 2 * ‖⟪hA.eigenvectorBasis l, ej⟫_𝕜‖ ^ 2 :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (hr.le.trans (heig l).1) (heig l).2 2) (sq_nonneg _)
        _ = R ^ 2 := by
            rw [← Finset.mul_sum, hA.eigenvectorBasis.sum_sq_norm_inner_right, hej, one_pow,
              mul_one]
    nlinarith [norm_nonneg (A i j), hR]
  exact ⟨hcont_F, (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_closedBall (0 : 𝕜) R).of_isClosed_subset hS_closed hS_sub⟩

private lemma l1_objective_minimizer_exists {𝕜 : Type*} [RCLike 𝕜] {n q : ℕ}
    (hq : 0 < q) (v : Fin n → EuclideanSpace 𝕜 (Fin q))
    (hv : ∀ x : EuclideanSpace 𝕜 (Fin q), ∑ k : Fin n, ‖⟪v k, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2) :
    let F : Matrix (Fin q) (Fin q) 𝕜 → ℝ := fun A ↦
      ∑ k : Fin n, Real.sqrt (RCLike.re ⟪v k, A.toEuclideanLin (v k)⟫_𝕜)
    ∃ A₀ : Matrix (Fin q) (Fin q) 𝕜, ∃ hA₀ : A₀.IsHermitian,
      (∀ i : Fin q, 0 < hA₀.eigenvalues i) ∧ RCLike.re A₀.det = 1 ∧ 0 < F A₀ ∧
      (∀ B : Matrix (Fin q) (Fin q) 𝕜, ∀ hB : B.IsHermitian,
        (∀ i : Fin q, 0 < hB.eigenvalues i) →
        F A₀ ≤ F B * (RCLike.re B.det) ^ (-(1 : ℝ) / (2 * (q : ℝ)))) := by
  intro F; let E := EuclideanSpace 𝕜 (Fin q)
  have hunit_l1 : ∀ u : E, ‖u‖ = 1 → (1 : ℝ) ≤ ∑ k : Fin n, ‖⟪v k, u⟫_𝕜‖ := fun u hu ↦ by
    have hsq : (1 : ℝ) ≤ (∑ k : Fin n, ‖⟪v k, u⟫_𝕜‖) ^ 2 := by
      have hle : ∑ k : Fin n, ‖⟪v k, u⟫_𝕜‖ ^ 2 ≤ (∑ k : Fin n, ‖⟪v k, u⟫_𝕜‖) ^ 2 := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_; rw [sq, Finset.mul_sum]
        exact Finset.single_le_sum (f := fun j ↦ ‖⟪v k, u⟫_𝕜‖ * ‖⟪v j, u⟫_𝕜‖)
          (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ k)
      rwa [hv u, hu, one_pow] at hle
    have hnn : 0 ≤ ∑ k : Fin n, ‖⟪v k, u⟫_𝕜‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith
  have hF1_eq : ∀ k, Real.sqrt (RCLike.re ⟪v k,
    (1 : Matrix (Fin q) (Fin q) 𝕜).toEuclideanLin (v k)⟫_𝕜)
      = ‖v k‖ := fun k ↦ by
    rw [toEuclideanLin_one_apply, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
      Real.sqrt_sq (norm_nonneg _)]
  have hF1_ge1 : (1 : ℝ) ≤ F 1 := by
    let e0 : E := EuclideanSpace.basisFun (Fin q) 𝕜 ⟨0, hq⟩
    have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin q) 𝕜).orthonormal.1 ⟨0, hq⟩
    refine (hunit_l1 e0 he0).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [hF1_eq k]; exact (norm_inner_le_norm (v k) e0).trans_eq (by rw [he0, mul_one])
  let R : ℝ := (F 1) ^ 2; have hR_ge1 : (1 : ℝ) ≤ R := by nlinarith
  have hR_pos : 0 < R := by linarith
  let r : ℝ := (R ^ (q - 1))⁻¹; have hr_pos : 0 < r := inv_pos.mpr (pow_pos hR_pos _)
  have hr_le1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR_ge1)
  have hspec : ∀ {A : Matrix (Fin q) (Fin q) 𝕜} (hA : A.IsHermitian),
      (∀ i, 0 < hA.eigenvalues i) → RCLike.re A.det = 1 → F A ≤ F 1 →
      ∀ i : Fin q, r ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ R := fun {A} hA hpos hdet hFA ↦ by
    have hupper : ∀ i : Fin q, hA.eigenvalues i ≤ R := fun i ↦ by
      have hle : Real.sqrt (hA.eigenvalues i) ≤ F A := by
        calc
          Real.sqrt (hA.eigenvalues i) ≤ Real.sqrt (hA.eigenvalues i) *
              ∑ k : Fin n, ‖⟪v k, hA.eigenvectorBasis i⟫_𝕜‖ := by
            simpa using mul_le_mul_of_nonneg_left
              (hunit_l1 _ (hA.eigenvectorBasis.orthonormal.1 i)) (Real.sqrt_nonneg _)
          _ = ∑ k : Fin n, Real.sqrt (hA.eigenvalues i) * ‖⟪v k, hA.eigenvectorBasis i⟫_𝕜‖ :=
              Finset.mul_sum _ _ _
          _ ≤ F A := Finset.sum_le_sum fun k _ ↦ by
              rw [re_inner_toEuclideanLin_eq_sum_eigenvalues hA]
              have hsq := Real.sqrt_le_sqrt (Finset.single_le_sum
                (f := fun j ↦ hA.eigenvalues j * ‖⟪hA.eigenvectorBasis j, v k⟫_𝕜‖ ^ 2)
                (fun j _ ↦ mul_nonneg (hpos j).le (sq_nonneg _)) (Finset.mem_univ i))
              rwa [Real.sqrt_mul (hpos i).le, Real.sqrt_sq (norm_nonneg _), norm_inner_symm] at hsq
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hle.trans hFA) 2
      rwa [Real.sq_sqrt (hpos i).le] at hsq
    intro i; refine ⟨?_, hupper i⟩
    have hprod_eq : ∏ j : Fin q, hA.eigenvalues j = 1 := by
      have h := hA.det_eq_prod_eigenvalues; rw [← RCLike.ofReal_prod] at h
      have hre := congrArg RCLike.re h; rw [RCLike.ofReal_re, hdet] at hre; exact hre.symm
    have hprod_er : ∏ j ∈ Finset.univ.erase i, hA.eigenvalues j ≤ R ^ (q - 1) := by
      simpa using prod_le_pow_card_nonneg (Finset.univ.erase i) hA.eigenvalues R
        (fun j _ ↦ (hpos j).le) (fun j _ ↦ hupper j)
    have h1 : 1 ≤ hA.eigenvalues i * R ^ (q - 1) := by
      rw [← hprod_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      exact mul_le_mul_of_nonneg_left hprod_er (hpos i).le
    calc
      r = (R ^ (q - 1))⁻¹ * 1 := (mul_one _).symm
      _ ≤ (R ^ (q - 1))⁻¹ * (hA.eigenvalues i * R ^ (q - 1)) :=
        mul_le_mul_of_nonneg_left h1 hr_pos.le
      _ = hA.eigenvalues i := by field_simp [(pow_pos hR_pos (q - 1)).ne']
  let S : Set (Matrix (Fin q) (Fin q) 𝕜) :=
    { A | A.IsHermitian ∧ (∀ u : E, r * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜) ∧
      (∀ u : E, RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 ≤ R * ‖u‖ ^ 2) ∧ RCLike.re A.det = 1 ∧
        F A ≤ F 1 }
  have h1_mem : (1 : Matrix (Fin q) (Fin q) 𝕜) ∈ S := by
    refine ⟨Matrix.isHermitian_one, fun u ↦ ?_, fun u ↦ ?_, by simp, le_rfl⟩
    · rw [toEuclideanLin_one_apply, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
      exact mul_le_of_le_one_left (sq_nonneg _) hr_le1
    · rw [toEuclideanLin_one_apply, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
      exact le_mul_of_one_le_left (sq_nonneg _) hR_ge1
  obtain ⟨hcont_F, hS_compact⟩ := l1_sublevel_compact v (c := F 1) hr_pos hR_pos
  obtain ⟨A₀, hA₀_mem, hA₀_min⟩ := hS_compact.exists_isMinOn ⟨1, h1_mem⟩ hcont_F.continuousOn
  have hA₀_pos : ∀ i : Fin q, 0 < hA₀_mem.1.eigenvalues i := fun i ↦ by
    have h1 := hA₀_mem.2.1 (hA₀_mem.1.eigenvectorBasis i)
    have hn1 := hA₀_mem.1.eigenvectorBasis.orthonormal.1 i
    have hev : RCLike.re ⟪hA₀_mem.1.eigenvectorBasis i,
        A₀.toEuclideanLin (hA₀_mem.1.eigenvectorBasis i)⟫_𝕜 = hA₀_mem.1.eigenvalues i := by
      rw [toEuclideanLin_eigenvectorBasis hA₀_mem.1 i, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hn1]; simp
    rw [hn1, one_pow, mul_one, hev] at h1; exact hr_pos.trans_le h1
  have hFA₀_pos : 0 < F A₀ := by
    have hge : Real.sqrt r * F 1 ≤ F A₀ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hsq := Real.sqrt_le_sqrt (hA₀_mem.2.1 (v k))
      rw [Real.sqrt_mul hr_pos.le, Real.sqrt_sq (norm_nonneg _)] at hsq; rwa [hF1_eq k]
    have := Real.sqrt_pos.mpr hr_pos; nlinarith
  refine ⟨A₀, hA₀_mem.1, hA₀_pos, hA₀_mem.2.2.2.1, hFA₀_pos, fun B hB hBpos ↦ ?_⟩
  have hdetB := herm_pos_det_pos hB hBpos; set dB := RCLike.re B.det
  have hdB_pos : 0 < dB := hdetB.1
  set c : ℝ := dB ^ (-(1 : ℝ) / (q : ℝ)); have hc_pos : 0 < c := Real.rpow_pos_of_pos hdB_pos _
  let B' : Matrix (Fin q) (Fin q) 𝕜 := (c : 𝕜) • B
  have hB'_herm : B'.IsHermitian := by
    change ((c : 𝕜) • B)ᴴ = (c : 𝕜) • B
    rw [Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, hB.eq]
  have hB'_smul : ∀ u : E, RCLike.re ⟪u, B'.toEuclideanLin u⟫_𝕜 =
      c * RCLike.re ⟪u, B.toEuclideanLin u⟫_𝕜 := fun u ↦ by
    rw [show B'.toEuclideanLin u = (c : 𝕜) • B.toEuclideanLin u by rw [map_smul]; rfl,
      inner_smul_right, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
  have hB'_pos : ∀ i : Fin q, 0 < hB'_herm.eigenvalues i := fun i ↦ by
    let u := hB'_herm.eigenvectorBasis i; have hu1 := hB'_herm.eigenvectorBasis.orthonormal.1 i
    have hev : hB'_herm.eigenvalues i = RCLike.re ⟪u, B'.toEuclideanLin u⟫_𝕜 := by
      rw [toEuclideanLin_eigenvectorBasis hB'_herm i, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hu1]; simp
    rw [hev, hB'_smul u, re_inner_toEuclideanLin_eq_sum_eigenvalues hB]
    refine mul_pos hc_pos ?_
    have hu_ne : ‖u‖ ^ 2 ≠ 0 := by rw [hu1]; norm_num
    rw [← hB.eigenvectorBasis.sum_sq_norm_inner_right u] at hu_ne
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_ne
    exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hBpos l).le (sq_nonneg _))
      ⟨j, Finset.mem_univ j, mul_pos (hBpos j) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hj))⟩
  have hB'_det : RCLike.re B'.det = 1 := by
    rw [show B'.det = (c : 𝕜) ^ q * B.det by
        rw [show B' = (c : 𝕜) • B from rfl, Matrix.det_smul, Fintype.card_fin],
      hdetB.2, ← map_pow, ← map_mul, RCLike.ofReal_re,
      show c ^ q = dB ^ (-(1 : ℝ)) by
        rw [← Real.rpow_natCast, show c = dB ^ (-(1 : ℝ) / (q : ℝ)) from rfl,
          ← Real.rpow_mul hdB_pos.le]; congr 1; field_simp [Nat.cast_ne_zero.mpr hq.ne'],
      Real.rpow_neg_one, inv_mul_cancel₀ hdB_pos.ne']
  have hFB' : F B' = F B * dB ^ (-(1 : ℝ) / (2 * (q : ℝ))) := by
    rw [show dB ^ (-(1 : ℝ) / (2 * (q : ℝ))) = Real.sqrt c by
        rw [Real.sqrt_eq_rpow, show c = dB ^ (-(1 : ℝ) / (q : ℝ)) from rfl,
          ← Real.rpow_mul hdB_pos.le]; congr 1; ring,
      mul_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hB'_smul (v k), Real.sqrt_mul hc_pos.le]
  rw [← hFB']
  by_cases hle1 : F B' ≤ F 1
  · have hbd := hspec hB'_herm hB'_pos hB'_det hle1
    refine hA₀_min ⟨hB'_herm, fun u ↦ ?_, fun u ↦ ?_, hB'_det, hle1⟩
    · rw [re_inner_toEuclideanLin_eq_sum_eigenvalues hB'_herm,
        ← hB'_herm.eigenvectorBasis.sum_sq_norm_inner_right u, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hbd i).1 (sq_nonneg _)
    · rw [re_inner_toEuclideanLin_eq_sum_eigenvalues hB'_herm,
        ← hB'_herm.eigenvectorBasis.sum_sq_norm_inner_right u, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hbd i).2 (sq_nonneg _)
  · push Not at hle1; exact hA₀_mem.2.2.2.2.trans hle1.le

private lemma l1_minimizer_first_order_condition {𝕜 : Type*} [RCLike 𝕜] {n q : ℕ}
    (hq : 0 < q) (v : Fin n → EuclideanSpace 𝕜 (Fin q))
    {A₀ B₀ : Matrix (Fin q) (Fin q) 𝕜} (hA₀ : A₀.IsHermitian)
    (hA₀_pos : ∀ i : Fin q, 0 < hA₀.eigenvalues i) (hA₀_det : RCLike.re A₀.det = 1)
    (hB₀_herm : B₀.IsHermitian) (hB₀_sq : B₀ * B₀ = A₀)
    (hB₀_inj : Function.Injective B₀.toEuclideanLin)
    (hA₀_global : ∀ B : Matrix (Fin q) (Fin q) 𝕜, ∀ hB : B.IsHermitian,
      (∀ i : Fin q, 0 < hB.eigenvalues i) →
      (∑ k : Fin n, Real.sqrt (RCLike.re ⟪v k, A₀.toEuclideanLin (v k)⟫_𝕜)) ≤
        (∑ k : Fin n, Real.sqrt (RCLike.re ⟪v k, B.toEuclideanLin (v k)⟫_𝕜)) *
          (RCLike.re B.det) ^ (-(1 : ℝ) / (2 * (q : ℝ))))
    (K : Matrix (Fin q) (Fin q) 𝕜) (hK : K.IsHermitian) :
    let w : Fin n → EuclideanSpace 𝕜 (Fin q) := fun k ↦ B₀.toEuclideanLin (v k)
    let FA₀ : ℝ := ∑ k : Fin n, Real.sqrt (RCLike.re ⟪v k, A₀.toEuclideanLin (v k)⟫_𝕜)
    (∑ k : Fin n, if w k = 0 then (0 : ℝ)
      else RCLike.re ⟪w k, K.toEuclideanLin (w k)⟫_𝕜 / ‖w k‖) =
    (FA₀ / (q : ℝ)) * RCLike.re K.trace := by
  intro w FA₀; let E := EuclideanSpace 𝕜 (Fin q)
  let F : Matrix (Fin q) (Fin q) 𝕜 → ℝ := fun A ↦
    ∑ k : Fin n, Real.sqrt (RCLike.re ⟪v k, A.toEuclideanLin (v k)⟫_𝕜)
  have hB₀_adj : ∀ x y : E, ⟪x, B₀.toEuclideanLin y⟫_𝕜 = ⟪B₀.toEuclideanLin x, y⟫_𝕜 := fun x y ↦ by
    have h1 := LinearMap.adjoint_inner_left B₀.toEuclideanLin y x
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hB₀_herm.eq] at h1; exact h1.symm
  let MK : ℝ → Matrix (Fin q) (Fin q) 𝕜 := fun t ↦ 1 + (t : 𝕜) • K
  let BK : ℝ → Matrix (Fin q) (Fin q) 𝕜 := fun t ↦ B₀ * MK t * B₀
  let g : ℝ → ℝ := fun t ↦ F (BK t) * (RCLike.re (MK t).det) ^ (-(1 : ℝ) / (2 * (q : ℝ)))
  have hMK_apply : ∀ (t : ℝ) (u : E), (MK t).toEuclideanLin u = u + (t : 𝕜) • K.toEuclideanLin u :=
    fun t u ↦ by rw [show MK t = 1 + (t : 𝕜) • K from rfl, map_add, map_smul]; simp
  have hBK_inner : ∀ (t : ℝ) (k : Fin n), RCLike.re ⟪v k, (BK t).toEuclideanLin (v k)⟫_𝕜 =
      ‖w k‖ ^ 2 + t * RCLike.re ⟪w k, K.toEuclideanLin (w k)⟫_𝕜 := fun t k ↦ by
    rw [show (BK t).toEuclideanLin (v k) = B₀.toEuclideanLin ((MK t).toEuclideanLin (w k)) by
        rw [show BK t =
          B₀ * MK t * B₀ from rfl, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply],
      hB₀_adj, hMK_apply, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, map_add, RCLike.ofReal_re, RCLike.mul_re, RCLike.ofReal_re,
      RCLike.ofReal_im, zero_mul, sub_zero]
  have hlocal_min : IsLocalMin g 0 := by
    let CK : ℝ := 1 + ∑ i : Fin q, ∑ j : Fin q, ‖K i j‖
    have hCK_pos : 0 < CK := by
      have : 0 ≤ ∑ i : Fin q, ∑ j : Fin q, ‖K i j‖ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff, Metric.mem_nhds_iff]
    refine ⟨CK⁻¹, inv_pos.mpr hCK_pos, fun t ht ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hMK_herm : (MK t).IsHermitian := by
      change (1 + (t : 𝕜) • K)ᴴ = 1 + (t : 𝕜) • K
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        RCLike.star_def, RCLike.conj_ofReal, hK.eq]
    have hMK_pos : ∀ u : E, u ≠ 0 → 0 < RCLike.re ⟪u, (MK t).toEuclideanLin u⟫_𝕜 := fun u hu ↦ by
      have heval : RCLike.re ⟪u, (MK t).toEuclideanLin u⟫_𝕜 =
          ‖u‖ ^ 2 + t * RCLike.re ⟪u, K.toEuclideanLin u⟫_𝕜 := by
        rw [hMK_apply, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
          ← RCLike.ofReal_pow, map_add, RCLike.ofReal_re, RCLike.mul_re, RCLike.ofReal_re,
          RCLike.ofReal_im, zero_mul, sub_zero]
      have hKbd : |RCLike.re ⟪u, K.toEuclideanLin u⟫_𝕜| ≤ CK * ‖u‖ ^ 2 := by
        refine (RCLike.abs_re_le_norm _).trans ?_
        rw [show ⟪u, K.toEuclideanLin u⟫_𝕜 = ∑ a : Fin q, ∑ b : Fin q, K a b * u b * conj (u a) by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [RCLike.inner_apply, toEuclideanLin_coord, Finset.sum_mul]]
        calc
          ‖∑ a : Fin q, ∑ b : Fin q, K a b * u b * conj (u a)‖
            ≤ ∑ a : Fin q, ∑ b : Fin q, ‖K a b * u b * conj (u a)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
          _ ≤ ∑ a : Fin q, ∑ b : Fin q, ‖K a b‖ * ‖u‖ ^ 2 := Finset.sum_le_sum fun a _ ↦
              Finset.sum_le_sum fun b _ ↦ by
                simp only [norm_mul, RCLike.norm_conj, mul_assoc]
                exact (mul_le_mul_of_nonneg_left (mul_le_mul (PiLp.norm_apply_le u b)
                  (PiLp.norm_apply_le u a) (norm_nonneg _) (norm_nonneg _))
                    (norm_nonneg _)).trans_eq
                  (by ring)
          _ = (∑ a : Fin q, ∑ b : Fin q, ‖K a b‖) * ‖u‖ ^ 2 := by simp_rw [← Finset.sum_mul]
          _ ≤ CK * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [CK]; linarith) (sq_nonneg _)
      have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
      have htabs : |t * RCLike.re ⟪u, K.toEuclideanLin u⟫_𝕜| < ‖u‖ ^ 2 := by
        rw [abs_mul]
        calc
          |t| * |RCLike.re ⟪u, K.toEuclideanLin u⟫_𝕜| ≤ (|t| * CK) * ‖u‖ ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hKbd (abs_nonneg t)]
          _ < (CK⁻¹ * CK) * ‖u‖ ^ 2 :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ht hCK_pos) hu2
          _ = ‖u‖ ^ 2 := by rw [inv_mul_cancel₀ hCK_pos.ne', one_mul]
      rw [heval]; linarith [(abs_lt.mp htabs).1]
    have hBK_herm : (BK t).IsHermitian := by
      change (B₀ * MK t * B₀)ᴴ = B₀ * MK t * B₀
      simp only [Matrix.conjTranspose_mul, hB₀_herm.eq, hMK_herm.eq, Matrix.mul_assoc]
    have hBK_pos : ∀ i : Fin q, 0 < hBK_herm.eigenvalues i := fun i ↦ by
      let u := hBK_herm.eigenvectorBasis i
      have hu1 : ‖u‖ = 1 := hBK_herm.eigenvectorBasis.orthonormal.1 i
      have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu1; norm_num at hu1
      have hB₀u_ne : B₀.toEuclideanLin u ≠ 0 := fun h ↦
        hu_ne (hB₀_inj (h.trans (map_zero B₀.toEuclideanLin).symm))
      have hev : hBK_herm.eigenvalues i =
          RCLike.re ⟪B₀.toEuclideanLin u, (MK t).toEuclideanLin (B₀.toEuclideanLin u)⟫_𝕜 := by
        rw [show hBK_herm.eigenvalues i = RCLike.re ⟪u, (BK t).toEuclideanLin u⟫_𝕜 by
            rw [toEuclideanLin_eigenvectorBasis hBK_herm i, inner_smul_right,
              inner_self_eq_norm_sq_to_K, hu1]; simp,
          show (BK t).toEuclideanLin u =
            B₀.toEuclideanLin ((MK t).toEuclideanLin (B₀.toEuclideanLin u)) by
              rw [show BK t = B₀ * MK t * B₀ from rfl, toEuclideanLin_mul_apply,
                toEuclideanLin_mul_apply], hB₀_adj]
      rw [hev]; exact hMK_pos _ hB₀u_ne
    have hBK_det : (BK t).det = (MK t).det := by
      have hA₀_det_eq : A₀.det = 1 := by
        rw [(herm_pos_det_pos hA₀ hA₀_pos).2, hA₀_det, RCLike.ofReal_one]
      calc
        (BK t).det = (B₀ * B₀).det * (MK t).det := by simp [BK, Matrix.det_mul]; ring
        _ = (MK t).det := by rw [hB₀_sq, hA₀_det_eq, one_mul]
    change g 0 ≤ g t
    rw [show g 0 = F A₀ by simp [g, BK, MK, hB₀_sq]]
    have hopt := hA₀_global (BK t) hBK_herm hBK_pos; rwa [hBK_det] at hopt
  have hderiv_F : HasDerivAt (fun t : ℝ ↦ F (BK t))
      (∑ k : Fin n, if w k = 0 then (0 : ℝ)
        else RCLike.re ⟪w k, K.toEuclideanLin (w k)⟫_𝕜 / (2 * ‖w k‖)) 0 := by
    rw [show (fun t : ℝ ↦ F (BK t)) =
        fun t ↦ ∑ k : Fin n, Real.sqrt (‖w k‖ ^ 2 + t * RCLike.re ⟪w k, K.toEuclideanLin (w k)⟫_𝕜)
      from funext fun t ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hBK_inner t k]]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    by_cases hwk : w k = 0
    · simp only [hwk, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, inner_zero_left, map_zero, mul_zero, add_zero, Real.sqrt_zero]
      exact hasDerivAt_const 0 (0 : ℝ)
    · simp only [hwk, ↓reduceIte]
      have hlin : HasDerivAt (fun t : ℝ ↦ ‖w k‖ ^ 2 + t * RCLike.re ⟪w k, K.toEuclideanLin (w k)⟫_𝕜)
          (RCLike.re ⟪w k, K.toEuclideanLin (w k)⟫_𝕜) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          (RCLike.re ⟪w k, K.toEuclideanLin (w k)⟫_𝕜)).const_add (‖w k‖ ^ 2)
      simpa [Real.sqrt_sq (norm_nonneg (w k))] using hlin.sqrt (by simp [hwk])
  have hderiv_det : HasDerivAt (fun t : ℝ ↦ (RCLike.re (MK t).det) ^ (-(1 : ℝ) / (2 * (q : ℝ))))
      (RCLike.re K.trace * (-(1 : ℝ) / (2 * (q : ℝ)))) 0 := by
    have hd0 : RCLike.re (MK 0).det = 1 := by simp [MK]
    simpa [MK, hd0] using (hasDerivAt_re_det_one_add_smul K).rpow_const
      (p := -(1 : ℝ) / (2 * (q : ℝ))) (Or.inl (by rw [hd0]; norm_num))
  have hzero := hlocal_min.hasDerivAt_eq_zero (hderiv_F.mul hderiv_det)
  rw [show F (BK 0) = FA₀ by simp [F, FA₀, BK, MK, hB₀_sq],
    show RCLike.re (MK 0).det = 1 by simp [MK], Real.one_rpow, mul_one,
    show (∑ k : Fin n, if w k = 0 then (0 : ℝ)
        else RCLike.re ⟪w k, K.toEuclideanLin (w k)⟫_𝕜 / (2 * ‖w k‖)) =
      (1 / 2) * ∑ k : Fin n, if w k = 0 then (0 : ℝ)
        else RCLike.re ⟪w k, K.toEuclideanLin (w k)⟫_𝕜 / ‖w k‖ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring] at hzero
  have hrhs : FA₀ * (RCLike.re K.trace * (-(1 : ℝ) / (2 * (q : ℝ)))) =
      -((1 / 2) * ((FA₀ / (q : ℝ)) * RCLike.re K.trace)) := by
    field_simp [Nat.cast_ne_zero.mpr hq.ne']
  linarith

private lemma exists_l1_isotropic_matrix {𝕜 : Type*} [RCLike 𝕜] {n q : ℕ}
    (hq : 0 < q) (v : Fin n → EuclideanSpace 𝕜 (Fin q))
    (hv : ∀ x : EuclideanSpace 𝕜 (Fin q), ∑ k : Fin n, ‖⟪v k, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2) :
    ∃ B : Matrix (Fin q) (Fin q) 𝕜,
      ∀ i j : Fin q,
        ∑ k : Fin n,
          (if B.toEuclideanLin (v k) = 0 then (0 : 𝕜)
           else ((‖B.toEuclideanLin (v k)‖⁻¹ : ℝ) : 𝕜) *
             (B.toEuclideanLin (v k) i * conj (B.toEuclideanLin (v k) j))) =
        (1 : Matrix (Fin q) (Fin q) 𝕜) i j := by
  obtain ⟨A₀, hA₀, hA₀_pos, hA₀_det, hFA₀_pos, hA₀_global⟩ := l1_objective_minimizer_exists hq v hv
  obtain ⟨B₀, hB₀_herm, hB₀_sq, hB₀_inj⟩ := exists_hermitian_sqrt hA₀ hA₀_pos
  let w : Fin n → EuclideanSpace 𝕜 (Fin q) := fun k ↦ B₀.toEuclideanLin (v k)
  let FA₀ : ℝ := ∑ k : Fin n, Real.sqrt (RCLike.re ⟪v k, A₀.toEuclideanLin (v k)⟫_𝕜)
  have hFA₀_pos' : 0 < FA₀ := hFA₀_pos
  let M : Matrix (Fin q) (Fin q) 𝕜 := Matrix.of fun i j ↦
    ∑ k : Fin n, if w k = 0 then (0 : 𝕜) else ((‖w k‖⁻¹ : ℝ) : 𝕜) * (w k i * conj (w k j))
  have hM_herm : M.IsHermitian := by
    ext i j; simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · simp
    · simp only [map_mul, RCLike.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  have hM_trace : ∀ K : Matrix (Fin q) (Fin q) 𝕜, RCLike.re (M * K).trace =
      ∑ k : Fin n, if w k = 0 then (0 : ℝ) else RCLike.re ⟪w k, K.toEuclideanLin (w k)⟫_𝕜 / ‖w k‖ :=
    fun K ↦ by
      have htr : (M * K).trace = ∑ k : Fin n, if w k = 0 then (0 : 𝕜)
          else ((‖w k‖⁻¹ : ℝ) : 𝕜) * ⟪w k, K.toEuclideanLin (w k)⟫_𝕜 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, M, Matrix.of_apply]
        simp_rw [Finset.sum_mul]
        trans ∑ k : Fin n, ∑ i : Fin q, ∑ j : Fin q,
            (if w k = 0 then (0 : 𝕜) else ((‖w k‖⁻¹ : ℝ) : 𝕜) * (w k i * conj (w k j))) * K j i
        · trans ∑ i : Fin q, ∑ k : Fin n, ∑ j : Fin q,
              (if w k = 0 then (0 : 𝕜) else ((‖w k‖⁻¹ : ℝ) : 𝕜) * (w k i * conj (w k j))) * K j i
          · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          exact Finset.sum_comm
        refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs with h
        · simp
        · simp only [PiLp.inner_apply, RCLike.inner_apply, toEuclideanLin_coord,
            Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [htr, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs with h
      · simp
      · rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]
  let α : ℝ := FA₀ / (q : ℝ); let K₀ : Matrix (Fin q) (Fin q) 𝕜 := M - (α : 𝕜) • 1
  have hK₀_herm : K₀.IsHermitian := by
    change (M - (α : 𝕜) • 1)ᴴ = M - (α : 𝕜) • 1
    rw [Matrix.conjTranspose_sub, hM_herm.eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, RCLike.star_def, RCLike.conj_ofReal]
  have hK₀_tr : RCLike.re (K₀ * K₀).trace = 0 := by
    rw [show K₀ * K₀ = M * K₀ - (α : 𝕜) • K₀ by simp [K₀, sub_mul], Matrix.trace_sub,
      Matrix.trace_smul, map_sub, smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
      zero_mul, sub_zero, hM_trace K₀,
      l1_minimizer_first_order_condition hq v hA₀ hA₀_pos hA₀_det hB₀_herm hB₀_sq hB₀_inj
        hA₀_global K₀ hK₀_herm, sub_self]
  have hM_eq : M = (α : 𝕜) • 1 := sub_eq_zero.mp <| by
    have hsum_sq : RCLike.re (K₀ * K₀).trace = ∑ i : Fin q, ∑ j : Fin q, ‖K₀ i j‖ ^ 2 := by
      rw [show (K₀ * K₀).trace = ∑ i : Fin q, ∑ j : Fin q, ((‖K₀ i j‖ ^ 2 : ℝ) : 𝕜) by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hji : K₀ j i = conj (K₀ i j) := by
          simpa [Matrix.conjTranspose_apply, RCLike.star_def] using
            (congrFun (congrFun hK₀_herm.eq j) i).symm
        rw [hji, rcLike_mul_conj_sq], map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_sum]; simp
    rw [hsum_sq] at hK₀_tr
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hK₀_tr
    ext i j
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ sq_nonneg _).mp (hall i (Finset.mem_univ i)) j (Finset.mem_univ j)))
  let s : ℝ := (q : ℝ) / FA₀; have hs_pos : 0 < s := div_pos (Nat.cast_pos.mpr hq) hFA₀_pos'
  refine ⟨(s : 𝕜) • B₀, fun i j ↦ ?_⟩
  have hscale : ∀ k, ((s : 𝕜) • B₀).toEuclideanLin (v k) = (s : 𝕜) • w k := fun k ↦ by
    rw [map_smul]; rfl
  simp_rw [hscale]
  have hscaled_M : ∑ k : Fin n, (if (s : 𝕜) • w k = 0 then (0 : 𝕜)
      else ((‖(s : 𝕜) • w k‖⁻¹ : ℝ) : 𝕜) * (((s : 𝕜) • w k) i * conj (((s : 𝕜) • w k) j))) =
      (s : 𝕜) * M i j := by
    rw [show M i j = ∑ k : Fin n, if w k = 0 then (0 : 𝕜)
        else ((‖w k‖⁻¹ : ℝ) : 𝕜) * (w k i * conj (w k j)) from rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hz : (s : 𝕜) • w k = 0 ↔ w k = 0 := by simp [hs_pos.ne']
    by_cases hwk : w k = 0
    · simp [hwk]
    · have hne : (s : 𝕜) • w k ≠ 0 := mt hz.mp hwk
      simp only [hne, hwk, ↓reduceIte, norm_smul, RCLike.norm_ofReal, abs_of_pos hs_pos, mul_inv,
        map_mul, PiLp.smul_apply, smul_eq_mul, RCLike.conj_ofReal]
      have hsc : ((s⁻¹ : ℝ) : 𝕜) * (s : 𝕜) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hs_pos.ne', map_one]
      linear_combination ((s : 𝕜) * ((‖w k‖⁻¹ : ℝ) : 𝕜) * (w k i * conj (w k j))) * hsc
  have hs_mul : (s : 𝕜) * (α : 𝕜) = 1 := by
    rw [← map_mul, show s * α = 1 by
      dsimp [s, α]; field_simp [hFA₀_pos'.ne', (Nat.cast_pos.mpr hq).ne'], map_one]
  rw [hscaled_M, congrFun (congrFun hM_eq i) j]
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hs_mul, one_mul]

/-! ### Step 4: Fourth-moment bound on traceless Hermitian matrices -/

private abbrev UpperPair (q : ℕ) := { p : Fin q × Fin q // p.1 < p.2 }

private lemma sum_sq_split_upperPair {q : ℕ} (f : Fin q → Fin q → ℝ)
    (hsym : ∀ a b, f a b = f b a) :
    ∑ a : Fin q, ∑ b : Fin q, f a b =
      (∑ a : Fin q, f a a) + 2 * ∑ p : UpperPair q, f p.val.1 p.val.2 := by
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ show f a b =
    (if a = b then f a b else 0) + (if a < b then f a b else 0) + (if b < a then f b a else 0) by
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, h.ne, not_lt.mpr h.le]
      · simp
      · simp [h, h.ne', not_lt.mpr h.le, hsym a b]]
  simp_rw [Finset.sum_add_distrib]
  have hdiag : ∑ a : Fin q, ∑ b : Fin q, (if a = b then f a b else 0) = ∑ a : Fin q, f a a := by
    simp
  have hlow : ∑ a : Fin q, ∑ b : Fin q, (if b < a then f b a else 0) =
      ∑ a : Fin q, ∑ b : Fin q, (if a < b then f a b else 0) := Finset.sum_comm
  have hup : ∑ p : UpperPair q, f p.val.1 p.val.2 =
      ∑ a : Fin q, ∑ b : Fin q, (if a < b then f a b else 0) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 < p.2)
      (fun _ ↦ by simp) (fun p ↦ f p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]
  linarith

private lemma exists_hermitian_traceless_embedding {𝕜 : Type*} [RCLike 𝕜] {q : ℕ} (hq : 2 ≤ q) :
    ∃ (N : ℕ) (Ψ : EuclideanSpace 𝕜 (Fin q) → EuclideanSpace ℝ (Fin N)),
      N = gerzonBound 𝕜 q - 1 ∧
      ∀ x y : EuclideanSpace 𝕜 (Fin q),
        ⟪Ψ x, Ψ y⟫_ℝ = ‖⟪x, y⟫_𝕜‖ ^ 2 - (‖x‖ ^ 2 * ‖y‖ ^ 2) / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  let ImagIdx := { _p : UpperPair q // Module.finrank ℝ 𝕜 = 2 }
  let W := WithLp 2 (EuclideanSpace ℝ (Fin q) ×
    WithLp 2 (EuclideanSpace ℝ (UpperPair q) × EuclideanSpace ℝ ImagIdx))
  have hcard : 2 * Fintype.card (UpperPair q) + q = q ^ 2 := by
    have h := sum_sq_split_upperPair (q := q) (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact_mod_cast (show (2 * Fintype.card (UpperPair q) + q : ℝ) = ((q ^ 2 : ℕ) : ℝ) by
      push_cast; linarith)
  have hW_dim : Module.finrank ℝ W = gerzonBound 𝕜 q := by
    have hdim : Module.finrank ℝ W = q + (Fintype.card (UpperPair q) + Fintype.card ImagIdx) := by
      rw [(WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toLinearEquiv.finrank_eq, Module.finrank_prod,
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toLinearEquiv.finrank_eq, Module.finrank_prod,
        finrank_euclideanSpace_fin, finrank_euclideanSpace, finrank_euclideanSpace]
    rcases rcLike_finrank_cases 𝕜 with hfin1 | hfin2
    · have : IsEmpty ImagIdx := ⟨fun r ↦ absurd r.property (by omega)⟩
      rw [hdim, Fintype.card_eq_zero (α := ImagIdx), add_zero, gerzonBound_def]
      simp only [hfin1, OfNat.one_ne_ofNat, ↓reduceIte]
      symm; exact Nat.div_eq_of_eq_mul_left zero_lt_two (by nlinarith)
    · rw [hdim, Fintype.card_congr (Equiv.subtypeUnivEquiv (α := UpperPair q) fun _ ↦ hfin2),
        gerzonBound_def]
      simp only [hfin2, ↓reduceIte]; omega
  let Φ : EuclideanSpace 𝕜 (Fin q) → W := fun x ↦
    toLp 2 (toLp 2 (fun a ↦ ‖x a‖ ^ 2),
      toLp 2 (toLp 2 (fun r ↦ Real.sqrt 2 * RCLike.re (x r.val.1 * conj (x r.val.2))),
              toLp 2 (fun r ↦ Real.sqrt 2 * RCLike.im (x r.val.val.1 * conj (x r.val.val.2)))))
  let uI : W := toLp 2 (toLp 2 (fun _ ↦ 1 / Real.sqrt (q : ℝ)), 0)
  have huI : ‖uI‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp only [uI, inner_zero_right, add_zero, real_inner_self_eq_norm_sq,
      EuclideanSpace.norm_sq_eq]
    simp [Real.sq_sqrt hq_pos.le, hq_pos.ne']
  have hΦuI : ∀ x : EuclideanSpace 𝕜 (Fin q), ⟪Φ x, uI⟫_ℝ = ‖x‖ ^ 2 / Real.sqrt (q : ℝ) :=
    fun x ↦ by
    rw [WithLp.prod_inner_apply]
    simp only [Φ, uI, inner_zero_right, add_zero, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]; ring
  have hre_cm : ∀ a b : 𝕜, RCLike.re (conj a * b) =
    RCLike.re a * RCLike.re b + RCLike.im a * RCLike.im b :=
    fun a b ↦ by rw [RCLike.mul_re, RCLike.conj_re, RCLike.conj_im]; ring
  have hΦ_inner : ∀ x y : EuclideanSpace 𝕜 (Fin q), ⟪Φ x, Φ y⟫_ℝ = ‖⟪x, y⟫_𝕜‖ ^ 2 := fun x y ↦ by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    have him_sum : ∑ r : ImagIdx, Real.sqrt 2 * RCLike.im (y r.val.val.1 * conj (y r.val.val.2)) *
          (Real.sqrt 2 * RCLike.im (x r.val.val.1 * conj (x r.val.val.2))) =
        ∑ r : UpperPair q, Real.sqrt 2 * RCLike.im (y r.val.1 * conj (y r.val.2)) *
          (Real.sqrt 2 * RCLike.im (x r.val.1 * conj (x r.val.2))) := by
      rcases rcLike_finrank_cases 𝕜 with hfin1 | hfin2
      · have : IsEmpty ImagIdx := ⟨fun r ↦ absurd r.property (by omega)⟩
        simp [rcLike_im_zero_of_finrank_one hfin1]
      · exact (Equiv.subtypeUnivEquiv (α := UpperPair q) (fun _ ↦ hfin2)).sum_comp
          (fun r ↦ Real.sqrt 2 * RCLike.im (y r.val.1 * conj (y r.val.2)) *
            (Real.sqrt 2 * RCLike.im (x r.val.1 * conj (x r.val.2))))
    have hstep1 : ⟪(Φ x).ofLp.1, (Φ y).ofLp.1⟫_ℝ +
        (⟪(Φ x).ofLp.2.ofLp.1, (Φ y).ofLp.2.ofLp.1⟫_ℝ +
          ⟪(Φ x).ofLp.2.ofLp.2, (Φ y).ofLp.2.ofLp.2⟫_ℝ) =
        (∑ a : Fin q, ‖y a‖ ^ 2 * ‖x a‖ ^ 2) + ∑ r : UpperPair q,
          (Real.sqrt 2 * RCLike.re (y r.val.1 * conj (y r.val.2)) *
            (Real.sqrt 2 * RCLike.re (x r.val.1 * conj (x r.val.2))) +
          Real.sqrt 2 * RCLike.im (y r.val.1 * conj (y r.val.2)) *
            (Real.sqrt 2 * RCLike.im (x r.val.1 * conj (x r.val.2)))) := by
      simp only [Φ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [him_sum, ← Finset.sum_add_distrib]
    rw [hstep1]
    let g : Fin q → Fin q → ℝ := fun a b ↦ RCLike.re ((conj (x a) * y a) * conj (conj (x b) * y b))
    have hpair : ∀ r : UpperPair q,
        Real.sqrt 2 * RCLike.re (y r.val.1 * conj (y r.val.2)) *
          (Real.sqrt 2 * RCLike.re (x r.val.1 * conj (x r.val.2))) +
        Real.sqrt 2 * RCLike.im (y r.val.1 * conj (y r.val.2)) *
          (Real.sqrt 2 * RCLike.im (x r.val.1 * conj (x r.val.2))) = 2 * g r.val.1 r.val.2 :=
              fun r ↦ by
      have hfac : Real.sqrt 2 * RCLike.re (y r.val.1 * conj (y r.val.2)) *
            (Real.sqrt 2 * RCLike.re (x r.val.1 * conj (x r.val.2))) +
          Real.sqrt 2 * RCLike.im (y r.val.1 * conj (y r.val.2)) *
            (Real.sqrt 2 * RCLike.im (x r.val.1 * conj (x r.val.2))) =
          (Real.sqrt 2 * Real.sqrt 2) *
            RCLike.re (conj (x r.val.1 * conj (x r.val.2)) * (y r.val.1 * conj (y r.val.2))) := by
        rw [hre_cm]; ring
      rw [hfac, Real.mul_self_sqrt (by norm_num)]
      congr 2; simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    have hgsym : ∀ a b : Fin q, g a b = g b a := fun a b ↦ by
      dsimp [g]; rw [← RCLike.conj_re ((conj (x a) * y a) * conj (conj (x b) * y b))]
      congr 1; simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    have hgdiag : ∀ a : Fin q, ‖y a‖ ^ 2 * ‖x a‖ ^ 2 = g a a := fun a ↦ by
      dsimp [g]; rw [show (conj (x a) * y a) * conj (conj (x a) * y a) =
        (x a * conj (x a)) * (y a * conj (y a)) by
          simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring,
        rcLike_mul_conj_sq, rcLike_mul_conj_sq, ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_comm]
    simp_rw [hpair, ← Finset.mul_sum, hgdiag]; rw [← sum_sq_split_upperPair g hgsym]
    have hinner : ⟪x, y⟫_𝕜 = ∑ a : Fin q, conj (x a) * y a := by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    rw [show ‖⟪x, y⟫_𝕜‖ ^ 2 = RCLike.re (⟪x, y⟫_𝕜 * conj ⟪x, y⟫_𝕜) by
        rw [rcLike_mul_conj_sq, RCLike.ofReal_re], hinner, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_sum]; rfl
  let K : Submodule ℝ W := (ℝ ∙ uI)ᗮ
  have huI_ne : uI ≠ 0 := by
    intro h; rw [h, norm_zero, zero_pow (by decide)] at huI; norm_num at huI
  have hK_dim : Module.finrank ℝ K = gerzonBound 𝕜 q - 1 := by
    have hsum : Module.finrank ℝ (ℝ ∙ uI) + Module.finrank ℝ K = Module.finrank ℝ W :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ uI)
    rw [finrank_span_singleton huI_ne, hW_dim] at hsum; omega
  let e := stdOrthonormalBasis ℝ K
  let proj : EuclideanSpace 𝕜 (Fin q) → K := fun x ↦
    ⟨Φ x - (‖x‖ ^ 2 / Real.sqrt (q : ℝ)) • uI, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, hΦuI, real_inner_self_eq_norm_sq, huI, mul_one, sub_self]⟩
  refine ⟨Module.finrank ℝ K, fun x ↦ e.repr (proj x), hK_dim, fun x y ↦ ?_⟩
  rw [LinearIsometryEquiv.inner_map_map]; change ⟪(proj x : W), (proj y : W)⟫_ℝ = _
  simp only [proj, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hΦ_inner, hΦuI]
  rw [real_inner_comm (Φ y) uI, hΦuI, real_inner_self_eq_norm_sq, huI, mul_one]
  have hsq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  field_simp [hq_pos.ne', (Real.sqrt_pos.mpr hq_pos).ne']
  linear_combination (‖x‖ ^ 2 * ‖y‖ ^ 2) * hsq

private lemma fourth_moment_weighted_bound {𝕜 : Type*} [RCLike 𝕜] {n q : ℕ}
    (hq : 2 ≤ q) (p : Fin n → ℝ) (u : Fin n → EuclideanSpace 𝕜 (Fin q))
    (hu : ∀ k, p k ≠ 0 → ‖u k‖ = 1) (hsum_p : ∑ k : Fin n, p k = (q : ℝ))
    (hS2 : ∑ j : Fin n, ∑ k : Fin n, p j * p k * ‖⟪u j, u k⟫_𝕜‖ ^ 2 = (q : ℝ)) :
    1 + ((q : ℝ) - 1) ^ 2 / ((gerzonBound 𝕜 q : ℝ) - 1) ≤
      ∑ j : Fin n, ∑ k : Fin n, p j * p k * ‖⟪u j, u k⟫_𝕜‖ ^ 4 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  obtain ⟨N, Ψ, hN_eq, hΨ_inner⟩ := exists_hermitian_traceless_embedding (𝕜 := 𝕜) hq
  have hgerz_gt1 : 1 < gerzonBound 𝕜 q := by have := self_le_gerzonBound 𝕜 q; omega
  have hZ1_pos : (0 : ℝ) < (gerzonBound 𝕜 q : ℝ) - 1 := by
    have : (1 : ℝ) < (gerzonBound 𝕜 q : ℝ) := by exact_mod_cast hgerz_gt1
    linarith
  have hΨ_coord : ∀ x y : EuclideanSpace 𝕜 (Fin q), ∑ a : Fin N, (Ψ x) a * (Ψ y) a = ⟪Ψ x, Ψ y⟫_ℝ :=
    fun x y ↦ by simp [PiLp.inner_apply, mul_comm]
  have hy_inner : ∀ j k : Fin n, p j ≠ 0 → p k ≠ 0 →
      ⟪Ψ (u j), Ψ (u k)⟫_ℝ = ‖⟪u j, u k⟫_𝕜‖ ^ 2 - 1 / (q : ℝ) := fun j k hj hk ↦ by
    rw [hΨ_inner, hu j hj, hu k hk, one_pow, mul_one]
  let C : Fin N → Fin N → ℝ := fun a b ↦ ∑ j : Fin n, p j * (Ψ (u j)) a * (Ψ (u j)) b
  have htrC : ∑ a : Fin N, C a a = (q : ℝ) - 1 := by
    simp only [C]; rw [Finset.sum_comm]
    calc
      ∑ j : Fin n, ∑ a : Fin N, p j * (Ψ (u j)) a * (Ψ (u j)) a
        = ∑ j : Fin n, p j * ⟪Ψ (u j), Ψ (u j)⟫_ℝ := Finset.sum_congr rfl fun j _ ↦ by
          rw [← hΨ_coord, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      _ = ∑ j : Fin n, p j * (1 - 1 / (q : ℝ)) := Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : p j = 0
          · simp [hj]
          · rw [hy_inner j j hj hj, inner_self_eq_norm_sq_to_K, hu j hj]; simp
      _ = (q : ℝ) - 1 := by rw [← Finset.sum_mul, hsum_p]; field_simp [hq_pos.ne']
  have hfroC : ∑ a : Fin N, ∑ b : Fin N, C a b ^ 2 =
      (∑ j : Fin n, ∑ k : Fin n, p j * p k * ‖⟪u j, u k⟫_𝕜‖ ^ 4) - 1 := by
    simp_rw [show ∀ a b : Fin N, C a b ^ 2 = ∑ j : Fin n, ∑ k : Fin n,
        (p j * p k) * ((Ψ (u j)) a * (Ψ (u k)) a) * ((Ψ (u j)) b * (Ψ (u k)) b) from fun a b ↦ by
      simp only [C, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hswap : ∑ a : Fin N, ∑ b : Fin N, ∑ j : Fin n, ∑ k : Fin n,
          (p j * p k) * ((Ψ (u j)) a * (Ψ (u k)) a) * ((Ψ (u j)) b * (Ψ (u k)) b) =
        ∑ j : Fin n, ∑ k : Fin n, (p j * p k) *
          (∑ a : Fin N, (Ψ (u j)) a * (Ψ (u k)) a) * (∑ b : Fin N, (Ψ (u j)) b * (Ψ (u k)) b) := by
      simp_rw [show ∀ a : Fin N, ∑ b : Fin N, ∑ j : Fin n, ∑ k : Fin n,
            (p j * p k) * ((Ψ (u j)) a * (Ψ (u k)) a) * ((Ψ (u j)) b * (Ψ (u k)) b) =
          ∑ j : Fin n, ∑ k : Fin n, ∑ b : Fin N,
            (p j * p k) * ((Ψ (u j)) a * (Ψ (u k)) a) * ((Ψ (u j)) b * (Ψ (u k)) b) from fun a ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hswap]
    calc
      ∑ j : Fin n, ∑ k : Fin n, (p j * p k) * (∑ a : Fin N, (Ψ (u j)) a * (Ψ (u k)) a) *
          (∑ b : Fin N, (Ψ (u j)) b * (Ψ (u k)) b)
        = ∑ j : Fin n, ∑ k : Fin n, p j * p k * (‖⟪u j, u k⟫_𝕜‖ ^ 2 - 1 / (q : ℝ)) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [hΨ_coord, sq, mul_assoc]
            by_cases hj : p j = 0
            · simp [hj]
            · by_cases hk : p k = 0
              · simp [hk]
              · rw [hy_inner j k hj hk]
      _ = (∑ j : Fin n, ∑ k : Fin n, p j * p k * ‖⟪u j, u k⟫_𝕜‖ ^ 4) -
          (2 / (q : ℝ)) * (∑ j : Fin n, ∑ k : Fin n, p j * p k * ‖⟪u j, u k⟫_𝕜‖ ^ 2) +
          (1 / (q : ℝ) ^ 2) * (∑ j : Fin n, ∑ k : Fin n, p j * p k) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ j : Fin n, ∑ k : Fin n, p j * p k * ‖⟪u j, u k⟫_𝕜‖ ^ 4) - 1 := by
          rw [hS2, show ∑ j : Fin n, ∑ k : Fin n, p j * p k = (q : ℝ) ^ 2 by
            simp_rw [← Finset.mul_sum, hsum_p, ← Finset.sum_mul, hsum_p, sq]]
          field_simp [hq_pos.ne']; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ))
    (fun a ↦ C a a)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, htrC, show (N : ℝ) = (gerzonBound 𝕜 q : ℝ) - 1 by
      rw [hN_eq, Nat.cast_sub (by omega)]; simp] at hcs
  have hdiag : ∑ a : Fin N, C a a ^ 2 ≤
    (∑ j : Fin n, ∑ k : Fin n, p j * p k * ‖⟪u j, u k⟫_𝕜‖ ^ 4) - 1 := by
    rw [← hfroC]
    exact Finset.sum_le_sum fun a _ ↦
      Finset.single_le_sum (f := fun b ↦ C a b ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
  have hcomb := hcs.trans (mul_le_mul_of_nonneg_left hdiag hZ1_pos.le)
  have hdiv := (div_le_iff₀ hZ1_pos).mpr (by linarith : ((q : ℝ) - 1) ^ 2 ≤
    ((∑ j : Fin n, ∑ k : Fin n, p j * p k * ‖⟪u j, u k⟫_𝕜‖ ^ 4) - 1) * ((gerzonBound 𝕜 q : ℝ) - 1))
  linarith

/-! ### Step 5: Quartic polynomial majorant and general Bukh–Cox theorem -/

private lemma quartic_moment_bound {n : ℕ} {q m Z : ℝ}
    (hq : 2 ≤ q) (hm : 0 < m) (hZ : Z = q + m * q * (q - 1))
    (p : Fin n → ℝ) (hp : ∀ k, 0 ≤ p k) (t : Fin n → Fin n → ℝ)
    (ht0 : ∀ j k, 0 ≤ t j k) (ht1 : ∀ j k, t j k ≤ 1)
    (hsum_p : ∑ k : Fin n, p k = q)
    (hS2 : ∑ j : Fin n, ∑ k : Fin n, p j * p k * t j k ^ 2 = q)
    (hS4 : 1 + (q - 1) ^ 2 / (Z - 1) ≤ ∑ j : Fin n, ∑ k : Fin n, p j * p k * t j k ^ 4) :
    ∑ j : Fin n, ∑ k : Fin n, p j * p k * t j k ≤
      (q ^ 2 / Z) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) := by
  have hmq_pos : 0 < m⁻¹ + q := by positivity
  let α : ℝ := (Real.sqrt (m⁻¹ + q))⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (Real.sqrt_pos.mpr hmq_pos)
  have hα2 : α ^ 2 * (1 + m * q) = m := by
    rw [show α ^ 2 = (m⁻¹ + q)⁻¹ by dsimp [α]; rw [inv_pow, Real.sq_sqrt hmq_pos.le]]
    field_simp [hm.ne', hmq_pos.ne']
  have hZ_pos : 0 < Z := by rw [hZ]; nlinarith
  have h1mq_pos : 0 < 1 + m * q := by positivity
  have hS4' : (m + 1) * q / (1 + m * q) ≤ ∑ j : Fin n, ∑ k : Fin n, p j * p k * t j k ^ 4 := by
    rwa [show 1 + (q - 1) ^ 2 / (Z - 1) = (m + 1) * q / (1 + m * q) by
      rw [show Z - 1 = (q - 1) * (1 + m * q) by rw [hZ]; ring]
      field_simp [(show q - 1 ≠ 0 by linarith), h1mq_pos.ne']; ring] at hS4
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ show
      2 * α * (1 + α) ^ 2 * (p j * p k * t j k) ≤
        p j * p k * (α ^ 2 * (1 + 2 * α) + (1 + 2 * α + 3 * α ^ 2) * t j k ^ 2 - t j k ^ 4) by
      have hmul := mul_nonneg (mul_nonneg (hp j) (hp k)) (mul_nonneg (mul_nonneg
        (sub_nonneg.mpr (ht1 j k)) (sq_nonneg (t j k - α))) (by linarith [ht0 j k] : 0 ≤
          t j k + 1 + 2 * α))
      linarith [show p j * p k * ((1 - t j k) * (t j k - α) ^ 2 * (t j k + 1 + 2 * α)) =
        p j * p k * (α ^ 2 * (1 + 2 * α) + (1 + 2 * α + 3 * α ^ 2) * t j k ^ 2 - t j k ^ 4) -
          2 * α * (1 + α) ^ 2 * (p j * p k * t j k) by ring]
  simp_rw [← Finset.mul_sum] at hsum
  have hrhs : ∑ j : Fin n, ∑ k : Fin n,
      p j * p k * (α ^ 2 * (1 + 2 * α) + (1 + 2 * α + 3 * α ^ 2) * t j k ^ 2 - t j k ^ 4) =
      α ^ 2 * (1 + 2 * α) * q ^ 2 + (1 + 2 * α + 3 * α ^ 2) * q -
        ∑ j : Fin n, ∑ k : Fin n, p j * p k * t j k ^ 4 := by
    rw [← show ∑ j : Fin n, ∑ k : Fin n, p j * p k = q ^ 2 by
        simp_rw [← Finset.mul_sum, hsum_p, ← Finset.sum_mul, hsum_p, sq], ← hS2]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfac : α ^ 2 * (1 + 2 * α) * q ^ 2 + (1 + 2 * α + 3 * α ^ 2) * q -
      (m + 1) * q / (1 + m * q) = 2 * α * (1 + α) * q * (1 + α * q) := by
    rw [show (m + 1) * q / (1 + m * q) = q - q * (q - 1) * α ^ 2 by
      rw [div_eq_iff h1mq_pos.ne']; linear_combination q * (q - 1) * hα2]; ring
  have htarget : (q ^ 2 / Z) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) =
      q * (1 + α * q) / (1 + α) := by
    rw [show Real.sqrt (m⁻¹ + q) = α⁻¹ from (inv_inv _).symm, div_mul_eq_mul_div,
      div_eq_div_iff hZ_pos.ne' (by positivity : 1 + α ≠ 0)]
    have hmul_α : (q ^ 2 * (1 + m * (q - 1) * α⁻¹) * (1 + α) - q * (1 + α * q) * Z) * α = 0 := by
      rw [hZ]
      linear_combination q ^ 2 * m * (q - 1) * (1 + α) * (inv_mul_cancel₀ hα_pos.ne') -
        q ^ 2 * (q - 1) * hα2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_α).resolve_right hα_pos.ne')
  rw [htarget, le_div_iff₀ (by positivity : 0 < 1 + α)]
  have hpos_fac : 0 < 2 * α * (1 + α) := by positivity
  nlinarith

/-- **General Bukh–Cox Coherence Lower Bound** under standard Lean axioms: for any `n > d > 0`
unit vectors `τ : Fin n → H` in a `d`-dimensional inner product space `H` over an `RCLike` scalar
field `𝕜` (`ℝ` or `ℂ`), with excess `q = n - d`, `m = (Module.finrank ℝ 𝕜) / 2`, and
`Z = gerzonBound 𝕜 (n - d)`, the worst-case pairwise coherence satisfies
`Z / (n * (1 + m * (q - 1) * √(m⁻¹ + q)) - Z) ≤ maxCoherence 𝕜 _ τ`. -/
theorem bukh_cox_bound {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H] {n : ℕ}
    (hd : 0 < Module.finrank 𝕜 H) (hnd : Module.finrank 𝕜 H < n)
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    let d := Module.finrank 𝕜 H
    let q : ℝ := (n : ℝ) - (d : ℝ)
    let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
    let Z : ℝ := (gerzonBound 𝕜 (n - d) : ℝ)
    Z / ((n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) - Z) ≤
      maxCoherence 𝕜 (by omega) τ := by
  intro d q m Z
  by_cases hn1 : n = d + 1
  · exact (bukh_cox_bound_succ_finrank hd hn1 τ hunit).2
  set qNat : ℕ := n - d; have hqNat_ge2 : 2 ≤ qNat := by omega
  have hq_cast : (qNat : ℝ) = q := by dsimp [qNat, q, d]; rw [Nat.cast_sub (by omega)]
  have hq_ge2 : (2 : ℝ) ≤ q := by rw [← hq_cast]; exact_mod_cast hqNat_ge2
  have hq_pos : 0 < q := by linarith
  have hm_pos : 0 < m := by
    rcases rcLike_finrank_cases 𝕜 with h1 | h2
    · simp [m, h1]
    · simp [m, h2]
  have hZ_eq : Z = q + m * q * (q - 1) := by dsimp [Z, m]; rw [cast_gerzonBound, hq_cast]
  have hZ_pos : 0 < Z := by
    have : 0 ≤ m * q * (q - 1) := mul_nonneg (mul_nonneg hm_pos.le hq_pos.le) (by linarith)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set ε : ℝ := maxCoherence 𝕜 (by omega : 1 < n) τ
  have hε_nn : 0 ≤ ε := maxCoherence_nonneg 𝕜 (by omega) τ
  obtain ⟨v, hv_rel, hv_parseval⟩ := exists_dual_parseval_frame hnd τ
  obtain ⟨B, hB_iso⟩ := exists_l1_isotropic_matrix (by omega : 0 < qNat) v hv_parseval
  let w : Fin n → EuclideanSpace 𝕜 (Fin qNat) := fun k ↦ B.toEuclideanLin (v k)
  let p : Fin n → ℝ := fun k ↦ ‖w k‖
  let u : Fin n → EuclideanSpace 𝕜 (Fin qNat) := fun k ↦
    if w k = 0 then 0 else ((‖w k‖⁻¹ : ℝ) : 𝕜) • w k
  have hp_nn : ∀ k, 0 ≤ p k := fun k ↦ norm_nonneg (w k)
  have hu_norm : ∀ k, p k ≠ 0 → ‖u k‖ = 1 := fun k hk ↦ by
    have hwk : w k ≠ 0 := fun h ↦ hk (by simp [p, h]); simp [u, hwk, norm_smul]
  have hu_le1 : ∀ k, ‖u k‖ ≤ 1 := fun k ↦ by
    by_cases hk : p k = 0
    · simp [u, norm_eq_zero.mp hk]
    · exact (hu_norm k hk).le
  have hw_eq : ∀ k, w k = (p k : 𝕜) • u k := fun k ↦ by
    by_cases hwk : w k = 0
    · simp [p, u, hwk]
    · simp only [p, u, hwk, ↓reduceIte, smul_smul, ← map_mul,
        mul_inv_cancel₀ (norm_pos_iff.mpr hwk).ne', map_one, one_smul]
  have hpu_iso : ∀ i j : Fin qNat, ∑ k : Fin n, (p k : 𝕜) * (u k i * conj (u k j)) =
      (1 : Matrix (Fin qNat) (Fin qNat) 𝕜) i j := fun i j ↦ by
    rw [← hB_iso i j]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hwk : w k = 0
    · simp [p, u, w, hwk]
    · simp only [p, u, w, hwk, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, map_mul,
      RCLike.conj_ofReal]
      have hc : (‖B.toEuclideanLin (v k)‖ : 𝕜) * ((‖B.toEuclideanLin (v k)‖⁻¹ : ℝ) : 𝕜) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ (norm_pos_iff.mpr hwk).ne', map_one]
      linear_combination (((‖B.toEuclideanLin (v k)‖⁻¹ : ℝ) : 𝕜) *
        (B.toEuclideanLin (v k) i * conj (B.toEuclideanLin (v k) j))) * hc
  have hsum_p : ∑ k : Fin n, p k = q := by
    have htr : ∑ i : Fin qNat, ∑ k : Fin n, (p k : 𝕜) * (u k i * conj (u k i)) = (qNat : 𝕜) := by
      simp_rw [hpu_iso]; simp
    rw [Finset.sum_comm] at htr
    have hre := congrArg RCLike.re htr; rw [map_sum, RCLike.natCast_re, hq_cast] at hre
    rw [← hre]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero,
      show RCLike.re (∑ i : Fin qNat, u k i * conj (u k i)) = ‖u k‖ ^ 2 by
        rw [EuclideanSpace.norm_sq_eq, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [rcLike_mul_conj_sq, RCLike.ofReal_re]]
    by_cases hk : p k = 0
    · simp [hk]
    · rw [hu_norm k hk, one_pow, mul_one]
  have hS2 : ∑ j : Fin n, ∑ k : Fin n, p j * p k * ‖⟪u j, u k⟫_𝕜‖ ^ 2 = q := by
    have hsq : ∀ j k : Fin n, ((‖⟪u j, u k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) =
        ∑ i : Fin qNat, ∑ l : Fin qNat, (u j l * conj (u j i)) * (u k i * conj (u k l)) :=
          fun j k ↦ by
      rw [← rcLike_mul_conj_sq]
      simp only [PiLp.inner_apply, RCLike.inner_apply, map_sum, Finset.sum_mul, Finset.mul_sum,
        map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_k : ∑ j : Fin n, ∑ k : Fin n, ((p j * p k * ‖⟪u j, u k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) =
      (qNat : 𝕜) := by
      simp_rw [map_mul, hsq, Finset.mul_sum]
      trans ∑ i : Fin qNat, ∑ l : Fin qNat, (∑ j : Fin n, (p j : 𝕜) * (u j l * conj (u j i))) *
          (∑ k : Fin n, (p k : 𝕜) * (u k i * conj (u k l)))
      · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        trans ∑ k : Fin n, ∑ i : Fin qNat, ∑ l : Fin qNat, ∑ j : Fin n,
            (p j : 𝕜) * (p k : 𝕜) * ((u j l * conj (u j i)) * (u k i * conj (u k l)))
        · refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp_rw [hpu_iso]; simp [Matrix.one_apply]
    simpa [map_sum, RCLike.ofReal_re, RCLike.natCast_re, hq_cast] using congrArg RCLike.re hsum_k
  have hw_rel : ∀ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_𝕜 • w k = 0 := fun j ↦ by
    simpa [w, map_sum, map_smul] using congrArg B.toEuclideanLin (hv_rel j)
  have hS1_lower : (1 + ε) * (q ^ 2 / (n : ℝ)) ≤
      ε * ∑ j : Fin n, ∑ k : Fin n, p j * p k * ‖⟪u j, u k⟫_𝕜‖ := by
    have hpt : ∀ j : Fin n, (1 + ε) * p j ≤ ε * ∑ k : Fin n, p k * ‖⟪u j, u k⟫_𝕜‖ := fun j ↦ by
      have hsp := hw_rel j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), inner_self_eq_norm_sq_to_K] at hsp
      simp only [hunit j, map_one, one_pow, one_smul] at hsp
      have hpj : p j = ‖⟪u j, w j⟫_𝕜‖ := by
        by_cases hj : p j = 0
        · simp [p, u, norm_eq_zero.mp hj]
        · rw [hw_eq j, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm j hj]
          simp only [one_pow, map_one, mul_one,
            RCLike.norm_ofReal]; exact (abs_of_nonneg (hp_nn j)).symm
      have hle : p j ≤ ε * ∑ k ∈ Finset.univ.erase j, p k * ‖⟪u j, u k⟫_𝕜‖ := by
        rw [hpj, eq_neg_of_add_eq_zero_left hsp, inner_neg_right, norm_neg, inner_sum,
          Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        rw [hw_eq k, inner_smul_right, inner_smul_right, norm_mul, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (hp_nn k)]
        exact mul_le_mul_of_nonneg_right
          (norm_inner_le_maxCoherence (by omega) τ (Finset.ne_of_mem_erase hk).symm)
          (mul_nonneg (hp_nn k) (norm_nonneg _))
      have hd_term : p j * ‖⟪u j, u j⟫_𝕜‖ = p j := by
        by_cases hj : p j = 0
        · simp [hj]
        · rw [inner_self_eq_norm_sq_to_K, hu_norm j hj]; simp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hd_term]; linarith
    have hp2 : q ^ 2 / (n : ℝ) ≤ ∑ j : Fin n, p j ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ)) p
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum_p] at hcs
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
    calc
      (1 + ε) * (q ^ 2 / (n : ℝ)) ≤ ∑ j : Fin n, p j * ((1 + ε) * p j) := by
        rw [← show (1 + ε) * ∑ j : Fin n, p j ^ 2 = ∑ j : Fin n, p j * ((1 + ε) * p j) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        exact mul_le_mul_of_nonneg_left hp2 (by linarith)
      _ ≤ ε * ∑ j : Fin n, ∑ k : Fin n, p j * p k * ‖⟪u j, u k⟫_𝕜‖ := by
        refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hpt j) (hp_nn j)).trans_eq ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS4 := fourth_moment_weighted_bound hqNat_ge2 p u hu_norm (by rwa [hq_cast])
    (by rwa [hq_cast])
  rw [hq_cast] at hS4
  have hS1_upper := quartic_moment_bound hq_ge2 hm_pos hZ_eq p hp_nn (fun j k ↦ ‖⟪u j, u k⟫_𝕜‖)
    (fun _ _ ↦ norm_nonneg _) (fun j k ↦ (norm_inner_le_norm (u j) (u k)).trans
      (by nlinarith [hu_le1 j, hu_le1 k, norm_nonneg (u j), norm_nonneg (u k)])) hsum_p hS2 hS4
  have hcomb := hS1_lower.trans (mul_le_mul_of_nonneg_left hS1_upper hε_nn)
  have hcomb' : (1 + ε) / (n : ℝ) ≤ (ε / Z) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) := by
    have h1 : q ^ 2 * ((1 + ε) / (n : ℝ)) = (1 + ε) * (q ^ 2 / (n : ℝ)) := by ring
    have h2 : q ^ 2 * ((ε / Z) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q))) =
        ε * ((q ^ 2 / Z) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q))) := by ring
    exact le_of_mul_le_mul_left (by linarith) (sq_pos_of_pos hq_pos)
  have hcross : Z * (1 + ε) ≤ ε * ((n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q))) := by
    have h1 := mul_le_mul_of_nonneg_left hcomb' (mul_pos hn_pos hZ_pos).le
    have hl : (n : ℝ) * Z * ((1 + ε) / (n : ℝ)) = Z * (1 + ε) := by field_simp [hn_pos.ne']
    have hr : (n : ℝ) * Z * ((ε / Z) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q))) =
        ε * ((n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q))) := by field_simp [hZ_pos.ne']
    linarith
  have hden_pos : 0 < (n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) - Z := by
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m⁻¹ + q) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [inv_pos.mpr hm_pos]
    have hmul_ge :=
      le_mul_of_one_le_right (mul_nonneg hm_pos.le (by linarith : 0 ≤ q - 1)) hsqrt_ge1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [show (n : ℝ) = q + (d : ℝ) by dsimp [q]; ring, hZ_eq]; nlinarith
  exact (div_le_iff₀ hden_pos).mpr (by linarith)

end InnerProductSpace
