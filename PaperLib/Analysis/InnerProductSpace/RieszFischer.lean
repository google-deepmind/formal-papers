module

public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import PaperLib.Analysis.Matrix.Interlacing

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax

/-!
# Riesz–Fischer Sequences, Strong Minimality, and Boas's Moment Theorem

Hermitian Gram matrix Rayleigh lower bounds over `𝕜` (`[RCLike 𝕜]`), Riesz–Fischer families
(`InnerProductSpace.IsRieszFischer`), minimal Gram eigenvalues
(`InnerProductSpace.gramMinEigenvalue`), strongly minimal sequences
(`InnerProductSpace.IsStronglyMinimal`), Boas's $\ell^2$-moment surjectivity characterization
(`InnerProductSpace.boas_rieszFischer_iff_moment`), one-vector adjunction outside the closed span,
Paley–Wiener synthesis perturbation stability, and separating positive and negative witnesses.

## Main declarations

- Hermitian Rayleigh & Gram bounds (`Matrix`):
  `Matrix.IsHermitian.eigenvaluesInc_zero_mul_sum_norm_sq_le`,
  `Matrix.re_star_dotProduct_gram_mulVec_self`,
  `Matrix.eigenvaluesInc_zero_gram_mul_sum_norm_sq_le`.
- Riesz–Fischer families (`InnerProductSpace`): `IsRieszFischer`, `isRieszFischer_def`,
  `isRieszFischer_iff`, `IsRieszFischer.of_isRieszSequence`, `IsRieszFischer.isMinimalFamily`,
  `IsRieszFischer.linearIndependent`, `IsRieszFischer.injective`, `IsRieszFischer.ne_zero`,
  `isRieszFischer_comp_equiv_iff`, `isRieszFischer_map_linearIsometryEquiv_iff`.
- Minimal Gram eigenvalues & strong minimality (`InnerProductSpace`): `gramMinEigenvalue`,
  `gramMinEigenvalue_def`, `gramMinEigenvalue_nonneg`, `gramMinEigenvalue_antitone`,
  `gramMinEigenvalue_le_norm_sq`, `gramMinEigenvalue_le_norm_sq_self`,
  `tendsto_gramMinEigenvalue_atTop`, `IsStronglyMinimal`, `isStronglyMinimal_def`,
  `isStronglyMinimal_iff`,
  `isStronglyMinimal_iff_exists_pos_forall_le_gramMinEigenvalue`,
  `isStronglyMinimal_iff_exists_pos_fin_bound`, `isStronglyMinimal_iff_isRieszFischer`.
- Boas's moment characterization (`InnerProductSpace`):
  `IsRieszFischer.exists_moment_norm_sq_le`, `boas_rieszFischer_iff_moment`,
  `boas_rieszFischer_iff_moment_right`, `boas_rieszFischer_iff_summable_moment`,
  `boas_isStronglyMinimal_iff_summable_moment`.
- Extension, perturbation & witnesses (`InnerProductSpace`):
  `IsRieszFischer.add_vector_of_notMem_closure`, `IsStronglyMinimal.cons_of_notMem_closure`,
  `IsRieszFischer.of_perturbation_synthesis_bound`,
  `IsRieszFischer.perturbation_of_synthesis_bound`,
  `IsStronglyMinimal.of_perturbation_synthesis_bound`,
  `IsStronglyMinimal.perturbation_of_synthesis_bound`, `Orthonormal.isRieszFischer`,
  `Orthonormal.isStronglyMinimal`, `harmonicScaledLpBasis`,
  `isMinimalFamily_harmonicScaledLpBasis`, `not_isRieszFischer_harmonicScaledLpBasis`,
  `not_isStronglyMinimal_harmonicScaledLpBasis`,
  `exists_isRieszFischer_and_not_isRieszFischer_euclideanFinTwo`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp Matrix

/-! ### Hermitian Rayleigh lower bound and Gram quadratic form -/

namespace Matrix

section HermitianRayleigh

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

private lemma re_star_dotProduct_mulVec_eq_re_inner_toEuclideanLin [DecidableEq n]
    (A : Matrix n n 𝕜) (c : n → 𝕜) :
    RCLike.re (star c ⬝ᵥ A *ᵥ c) =
      RCLike.re ⟪A.toEuclideanLin (WithLp.toLp 2 c), WithLp.toLp 2 c⟫_𝕜 := by
  let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 c
  have h1 : ⟪x, A.toEuclideanLin x⟫_𝕜 = star c ⬝ᵥ A *ᵥ c := by
    rw [PiLp.inner_apply]
    simp only [toLpLin_apply, mulVec, dotProduct, RCLike.inner_apply,
      Pi.star_apply, RCLike.star_def, mul_comm, x]
  rw [inner_re_symm, h1]

/-- **Hermitian Rayleigh lower bound**: for any Hermitian matrix `A : Matrix n n 𝕜` on a nonempty
finite index type and any vector `c : n → 𝕜`,
`λ_min(A) * ∑ i, ‖c i‖ ^ 2 ≤ RCLike.re (star c ⬝ᵥ A *ᵥ c)`. -/
theorem IsHermitian.eigenvaluesInc_zero_mul_sum_norm_sq_le [DecidableEq n] [Nonempty n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : n → 𝕜) :
    hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ * (∑ i, ‖c i‖ ^ 2) ≤
      RCLike.re (star c ⬝ᵥ A *ᵥ c) := by
  let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 c
  have hx_norm : ∑ i, ‖c i‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hsum : ∑ i : Fin (Fintype.card n), ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    have hsq := b.sum_sq_norm_inner_right x
    simp_rw [← b.repr_apply_apply] at hsq
    exact hsq
  rw [hx_norm, re_star_dotProduct_mulVec_eq_re_inner_toEuclideanLin A c,
    hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x,
    IsHermitian.eigenvaluesInc_def]
  set lam := hA.eigenvalues₀ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)).rev
  calc lam * ‖x‖ ^ 2
      = ∑ i : Fin (Fintype.card n), lam * ‖b.repr x i‖ ^ 2 := by
        rw [← Finset.mul_sum, hsum]
    _ ≤ ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * ‖b.repr x i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (hA.eigenvalues₀_antitone (by rw [Fin.le_def, Fin.val_rev]; have := i.isLt; dsimp; omega))
          (sq_nonneg _)

/-- Exact quadratic-form identity for the Gram matrix `Matrix.gram 𝕜 u`:
`RCLike.re (star c ⬝ᵥ Matrix.gram 𝕜 u *ᵥ c) = ‖∑ i, c i • u i‖ ^ 2`. -/
theorem re_star_dotProduct_gram_mulVec_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (u : n → H) (c : n → 𝕜) :
    RCLike.re (star c ⬝ᵥ (Matrix.gram 𝕜 u) *ᵥ c) = ‖∑ i, c i • u i‖ ^ 2 := by
  rw [Matrix.star_dotProduct_gram_mulVec, inner_self_eq_norm_sq]

/-- Combining the Hermitian Rayleigh lower bound with `re_star_dotProduct_gram_mulVec_self` gives
`λ_min(gram 𝕜 u) * ∑ i, ‖c i‖ ^ 2 ≤ ‖∑ i, c i • u i‖ ^ 2`. -/
theorem eigenvaluesInc_zero_gram_mul_sum_norm_sq_le [DecidableEq n] [Nonempty n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (u : n → H) (c : n → 𝕜) :
    (Matrix.isHermitian_gram 𝕜 u).eigenvaluesInc ⟨0, Fintype.card_pos⟩ * (∑ i, ‖c i‖ ^ 2) ≤
      ‖∑ i, c i • u i‖ ^ 2 := by
  rw [← re_star_dotProduct_gram_mulVec_self u c]
  exact (Matrix.isHermitian_gram 𝕜 u).eigenvaluesInc_zero_mul_sum_norm_sq_le c

end HermitianRayleigh

end Matrix

/-! ### Riesz–Fischer families and strong minimality -/

namespace InnerProductSpace

section RieszFischer

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is a *Riesz–Fischer family* if there exists `γ > 0`
such that `γ * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2` for every finite subset
`s : Finset ι` and every scalar family `c : ι → 𝕜`. -/
def IsRieszFischer (v : ι → H) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ (s : Finset ι) (c : ι → 𝕜),
    γ * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsRieszFischer`. -/
theorem isRieszFischer_def (v : ι → H) :
    IsRieszFischer 𝕜 v =
      (∃ γ : ℝ, 0 < γ ∧ ∀ (s : Finset ι) (c : ι → 𝕜),
        γ * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2) := by rfl

/-- Characterization of `InnerProductSpace.IsRieszFischer`. -/
@[simp, grind =]
theorem isRieszFischer_iff {v : ι → H} :
    IsRieszFischer 𝕜 v ↔
      ∃ γ : ℝ, 0 < γ ∧ ∀ (s : Finset ι) (c : ι → 𝕜),
        γ * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2 := by rfl

/-- Every `(A, B)`-Riesz sequence is a Riesz–Fischer family. -/
theorem IsRieszFischer.of_isRieszSequence {v : ι → H} {A B : ℝ}
    (hr : IsRieszSequence 𝕜 v A B) : IsRieszFischer 𝕜 v :=
  ⟨A, (isRieszSequence_iff.mp hr).1, fun s c ↦ hr.le_norm_sum_sq s c⟩

/-- Every Riesz–Fischer family is minimal. -/
theorem IsRieszFischer.isMinimalFamily {v : ι → H} (hv : IsRieszFischer 𝕜 v) :
    IsMinimalFamily 𝕜 v := by
  classical
  obtain ⟨γ, hγ, hlow⟩ := isRieszFischer_iff.mp hv
  refine isMinimalFamily_iff.mpr fun i hmem ↦ ?_
  have hdist : ∀ x ∈ Submodule.span 𝕜 (v '' {j : ι | j ≠ i}), √γ ≤ dist (v i) x := by
    intro x hx
    have hrng : Set.range (fun j : {j : ι // j ≠ i} ↦ v j.val) = v '' {j : ι | j ≠ i} := by
      ext y; simp
    rw [← hrng] at hx
    obtain ⟨c₀, hc₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    let F : Finset ι := c₀.support.map ⟨Subtype.val, Subtype.val_injective⟩
    have hiF : i ∉ F := by
      intro hi
      obtain ⟨⟨j, hj⟩, _, hji⟩ := Finset.mem_map.mp hi
      exact hj hji
    let d : ι → 𝕜 := fun j ↦ if hj : j = i then 1 else -c₀ ⟨j, hj⟩
    have hvx : v i - x = ∑ j ∈ insert i F, d j • v j := by
      rw [Finset.sum_insert hiF, ← hc₀, Finsupp.sum]
      simp only [d, ↓reduceDIte, one_smul]
      have hrest : ∑ j ∈ F, (if hj : j = i then (1 : 𝕜) else -c₀ ⟨j, hj⟩) • v j =
          -(∑ j ∈ c₀.support, c₀ j • v j.val) := by
        rw [Finset.sum_map, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [j.property]
      rw [hrest, sub_eq_add_neg]
    have hlow' := hlow (insert i F) d
    rw [← hvx] at hlow'
    have hone : 1 ≤ ∑ j ∈ insert i F, ‖d j‖ ^ 2 := by
      have hle := Finset.single_le_sum (f := fun j ↦ ‖d j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_insert_self i F)
      simpa [d] using hle
    have hγsq : γ ≤ ‖v i - x‖ ^ 2 := (by linarith : γ ≤ γ * 1).trans
      ((mul_le_mul_of_nonneg_left hone hγ.le).trans hlow')
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (v i - x))]
    exact Real.sqrt_le_sqrt hγsq
  obtain ⟨x, hx, hlt⟩ := Metric.mem_closure_iff.mp hmem (√γ) (Real.sqrt_pos.mpr hγ)
  linarith [hdist x hx]

/-- Every Riesz–Fischer family is `𝕜`-linearly independent. -/
theorem IsRieszFischer.linearIndependent {v : ι → H} (hv : IsRieszFischer 𝕜 v) :
    LinearIndependent 𝕜 v :=
  hv.isMinimalFamily.linearIndependent

/-- Every Riesz–Fischer family is injective. -/
theorem IsRieszFischer.injective {v : ι → H} (hv : IsRieszFischer 𝕜 v) :
    Function.Injective v :=
  hv.isMinimalFamily.injective

/-- Every vector in a Riesz–Fischer family is nonzero. -/
theorem IsRieszFischer.ne_zero {v : ι → H} (hv : IsRieszFischer 𝕜 v) (i : ι) : v i ≠ 0 :=
  hv.isMinimalFamily.ne_zero i

/-- Equivalence of `IsRieszFischer` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isRieszFischer_comp_equiv_iff {ι' : Type*} {v : ι → H} (σ : ι' ≃ ι) :
    IsRieszFischer 𝕜 (v ∘ σ) ↔ IsRieszFischer 𝕜 v := by
  classical
  simp only [isRieszFischer_iff, Function.comp_apply]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h s c ↦ by simpa [Finset.sum_map] using h (s.map σ.symm.toEmbedding) (c ∘ σ),
      fun h s c ↦ by simpa [Finset.sum_map] using h (s.map σ.toEmbedding) (c ∘ σ.symm)⟩

/-- Invariance of `IsRieszFischer` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isRieszFischer_map_linearIsometryEquiv_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {v : ι → H} (e : H ≃ₗᵢ[𝕜] H') :
    IsRieszFischer 𝕜 (fun i ↦ e (v i)) ↔ IsRieszFischer 𝕜 v := by
  simp only [isRieszFischer_iff]
  have hnorm : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • e (v i)‖ = ‖∑ i ∈ s, c i • v i‖ := fun s c ↦ by
    rw [← e.norm_map (∑ i ∈ s, c i • v i), map_sum]; simp
  simp_rw [hnorm]

end RieszFischer

/-! ### Minimal Gram eigenvalues and strongly minimal sequences -/

section StronglyMinimal

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- Smallest ascending eigenvalue of the finite Gram matrix
`Matrix.gram 𝕜 (fun i : Fin (n + 1) ↦ v i)` of the first `n + 1` vectors of `v : ℕ → H`. -/
def gramMinEigenvalue (v : ℕ → H) (n : ℕ) : ℝ :=
  (Matrix.isHermitian_gram 𝕜 (fun i : Fin (n + 1) ↦ v i)).eigenvaluesInc ⟨0, Fintype.card_pos⟩

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.gramMinEigenvalue`. -/
theorem gramMinEigenvalue_def (v : ℕ → H) (n : ℕ) :
    gramMinEigenvalue 𝕜 v n =
      (Matrix.isHermitian_gram 𝕜 (fun i : Fin (n + 1) ↦ v i)).eigenvaluesInc
        ⟨0, Fintype.card_pos⟩ := by rfl

private lemma gramMinEigenvalue_le_of_fin_bound {v : ℕ → H} {n : ℕ} {γ : ℝ}
    (hfin : ∀ (c : Fin (n + 1) → 𝕜), γ * ∑ i, ‖c i‖ ^ 2 ≤ ‖∑ i, c i • v i‖ ^ 2) :
    γ ≤ gramMinEigenvalue 𝕜 v n := by
  let G := Matrix.gram 𝕜 (fun i : Fin (n + 1) ↦ v i)
  let hG := Matrix.isHermitian_gram 𝕜 (fun i : Fin (n + 1) ↦ v i)
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let i0 : Fin (Fintype.card (Fin (n + 1))) :=
    (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin (n + 1)))).rev
  let u := b i0
  have hu_norm : ∑ j : Fin (n + 1), ‖u j‖ ^ 2 = 1 := by
    have h1 := b.orthonormal.1 i0
    rw [EuclideanSpace.norm_eq] at h1
    have hsq : √(∑ j : Fin (n + 1), ‖u j‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
    exact hsq
  have hu_eig : G.toEuclideanLin u = (gramMinEigenvalue 𝕜 v n : 𝕜) • u := by
    have h := hT.apply_eigenvectorBasis finrank_euclideanSpace i0
    change G.toEuclideanLin u = (hT.eigenvalues finrank_euclideanSpace i0 : 𝕜) • u at h
    simpa only [gramMinEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def,
      Matrix.IsHermitian.eigenvalues₀, i0] using h
  have hinner_eq : RCLike.re ⟪G.toEuclideanLin u, u⟫_𝕜 = gramMinEigenvalue 𝕜 v n := by
    rw [hu_eig, inner_smul_left, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one i0]
    simp [RCLike.conj_ofReal]
  have hquad : RCLike.re (star u.ofLp ⬝ᵥ G *ᵥ u.ofLp) = RCLike.re ⟪G.toEuclideanLin u, u⟫_𝕜 := by
    have h1 : ⟪u, G.toEuclideanLin u⟫_𝕜 = star u.ofLp ⬝ᵥ G *ᵥ u.ofLp := by
      rw [PiLp.inner_apply]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
        Pi.star_apply, RCLike.star_def, mul_comm]
    rw [inner_re_symm, h1]
  have hgram_eq : gramMinEigenvalue 𝕜 v n = ‖∑ j : Fin (n + 1), u j • v j‖ ^ 2 := by
    rw [← hinner_eq, ← hquad, Matrix.re_star_dotProduct_gram_mulVec_self]
  have hlow := hfin u.ofLp
  rw [hu_norm, mul_one, ← hgram_eq] at hlow
  exact hlow

variable (𝕜) in
/-- Nonnegativity of `gramMinEigenvalue 𝕜 v n`. -/
theorem gramMinEigenvalue_nonneg (v : ℕ → H) (n : ℕ) : 0 ≤ gramMinEigenvalue 𝕜 v n :=
  (Matrix.posSemidef_gram 𝕜 (fun i : Fin (n + 1) ↦ v i)).eigenvaluesInc_nonneg ⟨0, Fintype.card_pos⟩

variable (𝕜) in
/-- Antitonicity of `n ↦ gramMinEigenvalue 𝕜 v n` by Cauchy eigenvalue interlacing on principal
submatrices of the Gram matrix. -/
theorem gramMinEigenvalue_antitone (v : ℕ → H) : Antitone (gramMinEigenvalue 𝕜 v) := by
  intro m n hmn
  let f : Fin (m + 1) ↪ Fin (n + 1) := Fin.castLEEmb (Nat.succ_le_succ hmn)
  let vn : Fin (n + 1) → H := fun i ↦ v i
  have hinter := Matrix.Interlaces.submatrix (Matrix.isHermitian_gram 𝕜 vn) f
  have hle := hinter.le_eigenvaluesInc ⟨0, Fintype.card_pos⟩
  have hsub : (Matrix.gram 𝕜 vn).submatrix f f = Matrix.gram 𝕜 (vn ∘ f) := rfl
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hsub
    ((Matrix.isHermitian_gram 𝕜 vn).submatrix f) (Matrix.isHermitian_gram 𝕜 (vn ∘ f))
  have hle' : (Matrix.isHermitian_gram 𝕜 vn).eigenvaluesInc
        (Fin.castLE hinter.card_le ⟨0, Fintype.card_pos⟩) ≤
      (Matrix.isHermitian_gram 𝕜 (vn ∘ f)).eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
    rw [← hcongr]
    exact hle
  have hlhs : gramMinEigenvalue 𝕜 v n =
      (Matrix.isHermitian_gram 𝕜 vn).eigenvaluesInc
        (Fin.castLE hinter.card_le ⟨0, Fintype.card_pos⟩) := by
    rw [gramMinEigenvalue_def]
    congr 1
  have hrhs : (Matrix.isHermitian_gram 𝕜 (vn ∘ f)).eigenvaluesInc ⟨0, Fintype.card_pos⟩ =
      gramMinEigenvalue 𝕜 v m := by
    rw [gramMinEigenvalue_def]
    rfl
  exact hlhs ▸ hrhs ▸ hle'

variable (𝕜) in
/-- Upper bound `gramMinEigenvalue 𝕜 v n ≤ ‖v i‖ ^ 2` for every index `i ≤ n`. -/
theorem gramMinEigenvalue_le_norm_sq (v : ℕ → H) {i n : ℕ} (hin : i ≤ n) :
    gramMinEigenvalue 𝕜 v n ≤ ‖v i‖ ^ 2 := by
  classical
  let k : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hin⟩
  let c : Fin (n + 1) → 𝕜 := Pi.single k (1 : 𝕜)
  have hray := Matrix.eigenvaluesInc_zero_gram_mul_sum_norm_sq_le (𝕜 := 𝕜)
    (fun j : Fin (n + 1) ↦ v j) c
  have hsum : ∑ j : Fin (n + 1), ‖c j‖ ^ 2 = 1 := by
    have heq : ∑ j : Fin (n + 1), ‖c j‖ ^ 2 = ∑ j : Fin (n + 1), if j = k then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp [c]
      · simp [c, hjk]
    rw [heq, Finset.sum_ite_eq']
    simp
  have hvec : ∑ j : Fin (n + 1), c j • v j = v i := by
    simp [c, k]
  rw [hsum, mul_one, hvec] at hray
  exact hray

variable (𝕜) in
/-- Diagonal upper bound `gramMinEigenvalue 𝕜 v n ≤ ‖v n‖ ^ 2`. -/
theorem gramMinEigenvalue_le_norm_sq_self (v : ℕ → H) (n : ℕ) :
    gramMinEigenvalue 𝕜 v n ≤ ‖v n‖ ^ 2 :=
  gramMinEigenvalue_le_norm_sq 𝕜 v le_rfl

variable (𝕜) in
/-- Convergence of `gramMinEigenvalue 𝕜 v n` to `⨅ n, gramMinEigenvalue 𝕜 v n` as `n → ∞`. -/
theorem tendsto_gramMinEigenvalue_atTop (v : ℕ → H) :
    Tendsto (gramMinEigenvalue 𝕜 v) atTop (𝓝 (⨅ n, gramMinEigenvalue 𝕜 v n)) :=
  tendsto_atTop_ciInf (gramMinEigenvalue_antitone 𝕜 v) ⟨0, Set.forall_mem_range.mpr
    (gramMinEigenvalue_nonneg 𝕜 v)⟩

variable (𝕜) in
/-- A sequence `v : ℕ → H` is *strongly minimal* if the infimum of the minimal eigenvalues of its
leading finite Gram matrices is strictly positive: `0 < ⨅ n, gramMinEigenvalue 𝕜 v n`. -/
def IsStronglyMinimal (v : ℕ → H) : Prop :=
  0 < ⨅ n, gramMinEigenvalue 𝕜 v n

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsStronglyMinimal`. -/
theorem isStronglyMinimal_def (v : ℕ → H) :
    IsStronglyMinimal 𝕜 v = (0 < ⨅ n, gramMinEigenvalue 𝕜 v n) := by rfl

/-- Characterization of `InnerProductSpace.IsStronglyMinimal`. -/
@[simp, grind =]
theorem isStronglyMinimal_iff {v : ℕ → H} :
    IsStronglyMinimal 𝕜 v ↔ 0 < ⨅ n, gramMinEigenvalue 𝕜 v n := by rfl

/-- Characterization of `IsStronglyMinimal 𝕜 v` via a uniform positive lower bound on all finite
Gram minimal eigenvalues `gramMinEigenvalue 𝕜 v n`. -/
theorem isStronglyMinimal_iff_exists_pos_forall_le_gramMinEigenvalue {v : ℕ → H} :
    IsStronglyMinimal 𝕜 v ↔ ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, γ ≤ gramMinEigenvalue 𝕜 v n := by
  have hbdd : BddBelow (Set.range (gramMinEigenvalue 𝕜 v)) :=
    ⟨0, Set.forall_mem_range.mpr (gramMinEigenvalue_nonneg 𝕜 v)⟩
  refine ⟨fun h ↦ ⟨⨅ n, gramMinEigenvalue 𝕜 v n, h, fun n ↦ ciInf_le hbdd n⟩,
    fun ⟨γ, hγ, hle⟩ ↦ hγ.trans_le (le_ciInf hle)⟩

/-- Characterization of `IsStronglyMinimal 𝕜 v` via uniform positive lower bounds on finite
linear combinations `∑ i : Fin n, c i • v i`. -/
theorem isStronglyMinimal_iff_exists_pos_fin_bound {v : ℕ → H} :
    IsStronglyMinimal 𝕜 v ↔
      ∃ γ : ℝ, 0 < γ ∧ ∀ (n : ℕ) (c : Fin n → 𝕜),
        γ * ∑ i, ‖c i‖ ^ 2 ≤ ‖∑ i, c i • v i‖ ^ 2 := by
  rw [isStronglyMinimal_iff_exists_pos_forall_le_gramMinEigenvalue]
  refine ⟨fun ⟨γ, hγ, hgram⟩ ↦ ⟨γ, hγ, fun n c ↦ ?_⟩,
    fun ⟨γ, hγ, hfin⟩ ↦ ⟨γ, hγ, fun n ↦ gramMinEigenvalue_le_of_fin_bound (hfin (n + 1))⟩⟩
  cases n with
  | zero => simp
  | succ n =>
    have h1 : γ * ∑ i : Fin (n + 1), ‖c i‖ ^ 2 ≤
        gramMinEigenvalue 𝕜 v n * ∑ i : Fin (n + 1), ‖c i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hgram n)
        (Finset.sum_nonneg fun (i : Fin (n + 1)) _ ↦ sq_nonneg ‖c i‖)
    exact h1.trans (Matrix.eigenvaluesInc_zero_gram_mul_sum_norm_sq_le
      (fun i : Fin (n + 1) ↦ v i) c)

/-- Equivalence between strong minimality and the Riesz–Fischer property for `ℕ`-indexed
sequences. -/
theorem isStronglyMinimal_iff_isRieszFischer {v : ℕ → H} :
    IsStronglyMinimal 𝕜 v ↔ IsRieszFischer 𝕜 v := by
  classical
  rw [isStronglyMinimal_iff_exists_pos_fin_bound, isRieszFischer_iff]
  refine ⟨fun ⟨γ, hγ, hfin⟩ ↦ ⟨γ, hγ, fun s c ↦ ?_⟩,
    fun ⟨γ, hγ, hs⟩ ↦ ⟨γ, hγ, fun n c ↦ ?_⟩⟩
  · let n : ℕ := s.sup id + 1
    let c' : Fin n → 𝕜 := fun i ↦ if (i : ℕ) ∈ s then c i else 0
    have hs_lt : ∀ i ∈ s, i < n := fun i hi ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hsub : s ⊆ Finset.range n := fun i hi ↦ Finset.mem_range.mpr (hs_lt i hi)
    have hsum_norm : ∑ i : Fin n, ‖c' i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
      rw [Finset.sum_fin_eq_sum_range]
      have heq : ∑ i ∈ Finset.range n, (if h : i < n then ‖c' ⟨i, h⟩‖ ^ 2 else 0) =
          ∑ i ∈ Finset.range n, if i ∈ s then ‖c i‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i < n := Finset.mem_range.mp hi
        by_cases his : i ∈ s <;> simp [c', hin, his]
      rw [heq, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    have hsum_vec : ∑ i : Fin n, c' i • v i = ∑ i ∈ s, c i • v i := by
      rw [Finset.sum_fin_eq_sum_range]
      have heq : ∑ i ∈ Finset.range n, (if h : i < n then c' ⟨i, h⟩ • v i else 0) =
          ∑ i ∈ Finset.range n, if i ∈ s then c i • v i else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i < n := Finset.mem_range.mp hi
        by_cases his : i ∈ s <;> simp [c', hin, his]
      rw [heq, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    simpa only [hsum_norm, hsum_vec] using hfin n c'
  · let s : Finset ℕ := Finset.range n
    let c' : ℕ → 𝕜 := fun i ↦ if hi : i < n then c ⟨i, hi⟩ else 0
    have hsum_norm : ∑ i ∈ s, ‖c' i‖ ^ 2 = ∑ i : Fin n, ‖c i‖ ^ 2 := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [c', Finset.mem_range.mp hi]
    have hsum_vec : ∑ i ∈ s, c' i • v i = ∑ i : Fin n, c i • v i := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [c', Finset.mem_range.mp hi]
    simpa only [hsum_norm, hsum_vec] using hs s c'

end StronglyMinimal

/-! ### Boas's moment-problem characterization -/

section BoasMoment

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Forward direction of Boas's theorem with optimal norm bound: if `v : ι → H` satisfies the
Riesz–Fischer lower bound with constant `γ > 0`, then every `c : lp (fun _ : ι ↦ 𝕜) 2` is realized
as `⟪v i, g⟫_𝕜 = c i` by a vector `g` in the closed span of `v` with `‖g‖ ^ 2 ≤ γ⁻¹ * ‖c‖ ^ 2`. -/
theorem IsRieszFischer.exists_moment_norm_sq_le [CompleteSpace H] {v : ι → H} {γ : ℝ}
    (hγ : 0 < γ)
    (hv : ∀ (s : Finset ι) (c : ι → 𝕜), γ * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2)
    (c : lp (fun _ : ι ↦ 𝕜) 2) :
    ∃ g : H, (∀ i : ι, ⟪v i, g⟫_𝕜 = c i) ∧ ‖g‖ ^ 2 ≤ γ⁻¹ * ‖c‖ ^ 2 := by
  classical
  let S : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range v)
  let V : Submodule 𝕜 H := S.topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure S).completeSpace_coe
  let e : S →ₗ[𝕜] V := Submodule.inclusion S.le_topologicalClosure
  have hdense : DenseRange e := by
    rw [denseRange_iff_closure_range]
    apply Set.eq_univ_of_forall
    rintro ⟨y, hy⟩
    have hy' : y ∈ closure (S : Set H) := by rwa [← Submodule.topologicalClosure_coe]
    rw [Metric.mem_closure_iff] at hy' ⊢
    intro ε hε
    obtain ⟨z, hzS, hzdist⟩ := hy' ε hε
    exact ⟨e ⟨z, hzS⟩, ⟨⟨z, hzS⟩, rfl⟩, hzdist⟩
  let f₀ : (ι →₀ 𝕜) →ₗ[𝕜] 𝕜 :=
    Finsupp.linearCombination 𝕜 (fun i ↦ conj ((c : ι → 𝕜) i))
  let lc : (ι →₀ 𝕜) →ₗ[𝕜] S :=
    (Finsupp.linearCombination 𝕜 v).codRestrict S fun a ↦ by
      rw [Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hnorm_bound : ∀ a : ι →₀ 𝕜, ‖f₀ a‖ ≤ (√(γ⁻¹) * ‖c‖) * ‖e (lc a)‖ := by
    intro a
    have he_val : ‖e (lc a)‖ = ‖∑ i ∈ a.support, a i • v i‖ := by
      change ‖(Finsupp.linearCombination 𝕜 v a : H)‖ = _
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hlow : γ * (∑ i ∈ a.support, ‖a i‖ ^ 2) ≤ ‖e (lc a)‖ ^ 2 := by
      rw [he_val]
      exact hv a.support a
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hc_tsum : ∑' i : ι, ‖(c : ι → 𝕜) i‖ ^ 2 = ‖c‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
      rw [h2] at hn
      simpa [Real.rpow_two] using hn.symm
    have hc_sum : ∑ i ∈ a.support, ‖(c : ι → 𝕜) i‖ ^ 2 ≤ ‖c‖ ^ 2 := by
      have hsumm : Summable (fun i : ι ↦ ‖(c : ι → 𝕜) i‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using (lp.memℓp c).summable (by rw [h2]; positivity)
      exact (hsumm.sum_le_tsum a.support fun _ _ ↦ sq_nonneg _).trans_eq hc_tsum
    have hcs : ‖f₀ a‖ ^ 2 ≤
        (∑ i ∈ a.support, ‖a i‖ ^ 2) * (∑ i ∈ a.support, ‖(c : ι → 𝕜) i‖ ^ 2) := by
      have hf0 : f₀ a = ∑ i ∈ a.support, a i * conj ((c : ι → 𝕜) i) := by
        simp [f₀, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
      calc ‖f₀ a‖ ^ 2
          ≤ (∑ i ∈ a.support, ‖a i‖ * ‖(c : ι → 𝕜) i‖) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            rw [hf0]
            refine (norm_sum_le _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, RCLike.norm_conj]
        _ ≤ (∑ i ∈ a.support, ‖a i‖ ^ 2) * (∑ i ∈ a.support, ‖(c : ι → 𝕜) i‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hsq : ‖f₀ a‖ ^ 2 ≤ ((√(γ⁻¹) * ‖c‖) * ‖e (lc a)‖) ^ 2 := by
      calc ‖f₀ a‖ ^ 2
          ≤ (∑ i ∈ a.support, ‖a i‖ ^ 2) * ‖c‖ ^ 2 :=
            hcs.trans (mul_le_mul_of_nonneg_left hc_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        _ ≤ (γ⁻¹ * ‖e (lc a)‖ ^ 2) * ‖c‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hγ).mpr hlow) (sq_nonneg _)
        _ = ((√(γ⁻¹) * ‖c‖) * ‖e (lc a)‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hγ.le)]
            ring
    have hrhs_nonneg : 0 ≤ (√(γ⁻¹) * ‖c‖) * ‖e (lc a)‖ := by positivity
    exact (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).mp hsq
  have hlc_surj : Function.Surjective lc := by
    rintro ⟨x, hxS⟩
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxS
    exact ⟨a, Subtype.ext ha⟩
  let e_range : S ≃ₗ[𝕜] LinearMap.range lc :=
    LinearEquiv.ofTop (LinearMap.range lc) (LinearMap.range_eq_top.mpr hlc_surj) |>.symm
  have hker : LinearMap.ker lc ≤ LinearMap.ker f₀ := fun a ha ↦ by
    rw [LinearMap.mem_ker] at ha ⊢
    have h := hnorm_bound a
    rw [ha, map_zero, norm_zero, mul_zero, norm_le_zero_iff] at h
    exact h
  let φ₀ : S →ₗ[𝕜] 𝕜 :=
    ((LinearMap.ker lc).liftQ f₀ hker) ∘ₗ
      (LinearMap.quotKerEquivRange lc).symm.toLinearMap ∘ₗ e_range.toLinearMap
  have hφ₀_apply : ∀ a : ι →₀ 𝕜, φ₀ (lc a) = f₀ a := by
    intro a
    change (LinearMap.ker lc).liftQ f₀ hker
      ((LinearMap.quotKerEquivRange lc).symm (e_range (lc a))) = f₀ a
    have hq : (LinearMap.quotKerEquivRange lc).symm (e_range (lc a)) =
        Submodule.Quotient.mk a := by
      apply (LinearMap.quotKerEquivRange lc).injective
      rw [LinearEquiv.apply_symm_apply]
      ext
      rfl
    rw [hq, Submodule.liftQ_apply]
  have hφ₀_bound : ∀ y : S, ‖φ₀ y‖ ≤ (√(γ⁻¹) * ‖c‖) * ‖e y‖ := by
    intro y
    obtain ⟨a, rfl⟩ := hlc_surj y
    rw [hφ₀_apply a]
    exact hnorm_bound a
  let φ : StrongDual 𝕜 V := φ₀.extendOfNorm e
  let g₀ : V := (InnerProductSpace.toDual 𝕜 V).symm φ
  refine ⟨(g₀ : H), fun i ↦ ?_, ?_⟩
  · have hvi : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hφ_vi : φ (e ⟨v i, hvi⟩) = conj ((c : ι → 𝕜) i) := by
      have h1 : φ (e ⟨v i, hvi⟩) = φ₀ ⟨v i, hvi⟩ :=
        LinearMap.extendOfNorm_eq hdense ⟨√(γ⁻¹) * ‖c‖, hφ₀_bound⟩ ⟨v i, hvi⟩
      have hlc_single : lc (Finsupp.single i 1) = ⟨v i, hvi⟩ :=
        Subtype.ext (by simp [lc, Finsupp.linearCombination_single])
      have h2 : φ₀ ⟨v i, hvi⟩ = f₀ (Finsupp.single i 1) := by
        rw [← hlc_single, hφ₀_apply]
      rw [h1, h2]
      simp [f₀, Finsupp.linearCombination_single]
    have hinner : ⟪g₀, e ⟨v i, hvi⟩⟫_𝕜 = φ (e ⟨v i, hvi⟩) :=
      InnerProductSpace.toDual_symm_apply
    have hcoe : ⟪(g₀ : H), v i⟫_𝕜 = ⟪g₀, e ⟨v i, hvi⟩⟫_𝕜 := rfl
    rw [← inner_conj_symm, hcoe, hinner, hφ_vi]
    exact RCLike.conj_conj ((c : ι → 𝕜) i)
  · have hφ_norm : ‖φ‖ ≤ √(γ⁻¹) * ‖c‖ :=
      LinearMap.opNorm_extendOfNorm_le hdense (by positivity) hφ₀_bound
    have hg₀_norm : ‖(g₀ : H)‖ = ‖φ‖ := by
      change ‖g₀‖ = ‖φ‖
      rw [show g₀ = (InnerProductSpace.toDual 𝕜 V).symm φ from rfl, LinearIsometryEquiv.norm_map]
    calc ‖(g₀ : H)‖ ^ 2 = ‖φ‖ ^ 2 := by rw [hg₀_norm]
      _ ≤ (√(γ⁻¹) * ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hφ_norm 2
      _ = γ⁻¹ * ‖c‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hγ.le)]

/-- **Boas's moment characterization**: in a complete Hilbert space `H`, an indexed family
`v : ι → H` is a Riesz–Fischer family if and only if for every `c : lp (fun _ : ι ↦ 𝕜) 2` there
exists `g : H` satisfying the moment equations `⟪v i, g⟫_𝕜 = c i` for all `i : ι`. -/
theorem boas_rieszFischer_iff_moment [CompleteSpace H] {v : ι → H} :
    IsRieszFischer 𝕜 v ↔ ∀ c : lp (fun _ : ι ↦ 𝕜) 2, ∃ g : H, ∀ i : ι, ⟪v i, g⟫_𝕜 = c i := by
  classical
  refine ⟨fun ⟨γ, hγ, hv⟩ c ↦ ?_, fun hmom ↦ ?_⟩
  · obtain ⟨g, hg, _⟩ := IsRieszFischer.exists_moment_norm_sq_le hγ hv c
    exact ⟨g, hg⟩
  · let V : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
    have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have huniq : ∀ g₁ g₂ : V, (∀ i : ι, ⟪v i, (g₁ : H)⟫_𝕜 = ⟪v i, (g₂ : H)⟫_𝕜) → g₁ = g₂ := by
      intro g₁ g₂ heq
      have hsub : (g₁ : H) - (g₂ : H) ∈ (Submodule.span 𝕜 (Set.range v))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by
            change ⟪a, (g₁ : H) - g₂⟫_𝕜 = 0 at ha
            change ⟪b, (g₁ : H) - g₂⟫_𝕜 = 0 at hb
            rw [inner_add_left, ha, hb, add_zero])
          (fun r a _ ha ↦ by
            change ⟪a, (g₁ : H) - g₂⟫_𝕜 = 0 at ha
            change ⟪r • a, (g₁ : H) - g₂⟫_𝕜 = 0
            rw [inner_smul_left, ha, mul_zero]) hu
        rintro _ ⟨i, rfl⟩
        rw [inner_sub_right, heq i, sub_self]
      rw [← Submodule.orthogonal_closure] at hsub
      have hmemV : (g₁ : H) - (g₂ : H) ∈ V := V.sub_mem g₁.property g₂.property
      have hzero : (g₁ : H) - (g₂ : H) = 0 :=
        Submodule.disjoint_def.mp V.orthogonal_disjoint ((g₁ : H) - g₂) hmemV hsub
      exact Subtype.ext (sub_eq_zero.mp hzero)
    have hexistsV : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, ∃ u : V, ∀ i : ι, ⟪v i, (u : H)⟫_𝕜 = c i := by
      intro c
      obtain ⟨g, hg⟩ := hmom c
      refine ⟨V.orthogonalProjectionOnto g, fun i ↦ ?_⟩
      have hvi : v i ∈ V := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
      have horth := V.starProjection_inner_eq_zero g (v i) hvi
      rw [← inner_conj_symm] at horth
      have hconj0 : ⟪v i, g - V.starProjection g⟫_𝕜 = 0 := by
        simpa using congrArg conj horth
      rw [inner_sub_right, sub_eq_zero] at hconj0
      rw [Submodule.coe_orthogonalProjectionOnto_apply, ← hconj0, hg i]
    choose Tfun hTfun using hexistsV
    let T : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] V :=
      { toFun := Tfun
        map_add' := fun c₁ c₂ ↦ huniq _ _ fun i ↦ by
          simp only [hTfun, FunLike.coe_add, Pi.add_apply, Submodule.coe_add, inner_add_right]
        map_smul' := fun r c ↦ huniq _ _ fun i ↦ by
          simp only [hTfun, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Submodule.coe_smul, inner_smul_right] }
    have hgraph : IsClosed (T.graph : Set (lp (fun _ : ι ↦ 𝕜) 2 × V)) := by
      have hset : (T.graph : Set (lp (fun _ : ι ↦ 𝕜) 2 × V)) =
          ⋂ i : ι, {p : lp (fun _ : ι ↦ 𝕜) 2 × V |
            ⟪v i, (p.2 : H)⟫_𝕜 = (p.1 : ι → 𝕜) i} := by
        ext ⟨c, u⟩
        simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter,
          Set.mem_ofPred_eq]
        refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
        · have hi : ⟪v i, (u : H)⟫_𝕜 = ⟪v i, (T c : H)⟫_𝕜 :=
            congrArg (fun z : V ↦ ⟪v i, (z : H)⟫_𝕜) h
          have hTc : ⟪v i, (T c : H)⟫_𝕜 = (c : ι → 𝕜) i := hTfun c i
          exact hi.trans hTc
        · exact huniq u (T c) fun i ↦ (h i).trans (hTfun c i).symm
      rw [hset]
      refine isClosed_iInter fun i ↦ isClosed_eq ?_ ?_
      · exact (continuous_const.inner (continuous_subtypeVal.comp continuous_snd))
      · have heval : Continuous fun c : lp (fun _ : ι ↦ 𝕜) 2 ↦ (c : ι → 𝕜) i := by
          refine continuous_iff_continuousAt.mpr fun c ↦
            Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {c'} hc' ↦ ?_⟩
          rw [dist_eq_norm] at hc' ⊢
          rw [← Pi.sub_apply, ← FunLike.coe_sub]
          exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (c' - c) i).trans_lt hc'
        exact heval.comp continuous_fst
    let Tclm : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] V := ContinuousLinearMap.ofIsClosedGraph hgraph
    let C : ℝ := max ‖Tclm‖ 1
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hγ : 0 < C⁻¹ ^ 2 := by positivity
    refine isRieszFischer_iff.mpr ⟨C⁻¹ ^ 2, hγ, fun s b ↦ ?_⟩
    let c : lp (fun _ : ι ↦ 𝕜) 2 := ∑ i ∈ s, lp.single 2 i (b i)
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hc_norm : ‖c‖ ^ 2 = ∑ i ∈ s, ‖b i‖ ^ 2 := by
      have hn := lp.norm_sum_single (E := fun _ : ι ↦ 𝕜) (p := 2) (by rw [h2]; positivity) b s
      rw [h2] at hn
      simpa [c, Real.rpow_two] using hn
    by_cases hc0 : ‖c‖ ^ 2 = 0
    · rw [← hc_norm, hc0, mul_zero]; exact sq_nonneg _
    have hc_pos : 0 < ‖c‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hc0)
    let w : H := ∑ i ∈ s, b i • v i
    have hinner_wc : ⟪w, (Tclm c : H)⟫_𝕜 = ((‖c‖ ^ 2 : ℝ) : 𝕜) := by
      have hTclm_c : Tclm c = Tfun c := rfl
      have hsum_w : ⟪w, (Tclm c : H)⟫_𝕜 = ∑ i ∈ s, conj (b i) * ⟪v i, (Tfun c : H)⟫_𝕜 := by
        rw [hTclm_c]
        simp [w, sum_inner, inner_smul_left]
      rw [hsum_w]
      have hterm : ∀ i ∈ s, conj (b i) * ⟪v i, (Tfun c : H)⟫_𝕜 = ((‖b i‖ ^ 2 : ℝ) : 𝕜) := by
        intro i hi
        have hci : (c : ι → 𝕜) i = b i := by
          have hcoe : (c : ι → 𝕜) = ∑ j ∈ s, Pi.single j (b j) := by
            simp only [c, FunLike.coe_sum, lp.coeFn_single]
          rw [hcoe, Finset.sum_apply]
          simp [Pi.single_apply, hi]
        rw [hTfun c i, hci, RCLike.conj_mul, RCLike.ofReal_pow]
      rw [Finset.sum_congr rfl hterm, ← RCLike.ofReal_sum, hc_norm]
    have hre_wc : ‖c‖ ^ 2 = RCLike.re ⟪w, (Tclm c : H)⟫_𝕜 := by
      rw [hinner_wc, RCLike.ofReal_re]
    have hle1 : ‖c‖ ^ 2 ≤ ‖w‖ * ‖Tclm c‖ :=
      hre_wc ▸ (RCLike.re_le_norm _).trans (norm_inner_le_norm w (Tclm c : H))
    have hTclm_le : ‖Tclm c‖ ≤ C * ‖c‖ :=
      (Tclm.le_opNorm c).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg c))
    have hle2 : ‖c‖ ^ 2 ≤ ‖w‖ * (C * ‖c‖) :=
      hle1.trans (mul_le_mul_of_nonneg_left hTclm_le (norm_nonneg w))
    have hcsq : (‖c‖ ^ 2) * (‖c‖ ^ 2) ≤ (‖w‖ ^ 2 * C ^ 2) * (‖c‖ ^ 2) := by
      calc (‖c‖ ^ 2) * (‖c‖ ^ 2) = (‖c‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ (‖w‖ * (C * ‖c‖)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle2 2
        _ = (‖w‖ ^ 2 * C ^ 2) * (‖c‖ ^ 2) := by ring
    have hcancel : ‖c‖ ^ 2 ≤ ‖w‖ ^ 2 * C ^ 2 := le_of_mul_le_mul_right hcsq hc_pos
    rw [← hc_norm]
    calc C⁻¹ ^ 2 * ‖c‖ ^ 2 ≤ C⁻¹ ^ 2 * (‖w‖ ^ 2 * C ^ 2) :=
          mul_le_mul_of_nonneg_left hcancel (sq_nonneg _)
      _ = ‖w‖ ^ 2 := by field_simp [hC.ne']

/-- Conjugate-slot variant of Boas's moment characterization: `IsRieszFischer 𝕜 v` holds if and
only if every `c : lp (fun _ : ι ↦ 𝕜) 2` is realized as `⟪g, v i⟫_𝕜 = c i` for all `i : ι`. -/
theorem boas_rieszFischer_iff_moment_right [CompleteSpace H] {v : ι → H} :
    IsRieszFischer 𝕜 v ↔ ∀ c : lp (fun _ : ι ↦ 𝕜) 2, ∃ g : H, ∀ i : ι, ⟪g, v i⟫_𝕜 = c i := by
  rw [boas_rieszFischer_iff_moment]
  have hconj : ∀ c : lp (fun _ : ι ↦ 𝕜) 2, Memℓp (fun i ↦ conj ((c : ι → 𝕜) i)) 2 := fun c ↦ by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    refine memℓp_gen ?_
    simpa [h2, Real.rpow_two, RCLike.norm_conj] using (lp.memℓp c).summable (by rw [h2]; positivity)
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h ⟨fun i ↦ conj ((c : ι → 𝕜) i), hconj c⟩
    refine ⟨g, fun i ↦ ?_⟩
    rw [← inner_conj_symm, hg i]
    exact RCLike.conj_conj (c i)
  · obtain ⟨g, hg⟩ := h ⟨fun i ↦ conj ((c : ι → 𝕜) i), hconj c⟩
    refine ⟨g, fun i ↦ ?_⟩
    rw [← inner_conj_symm, hg i]
    exact RCLike.conj_conj (c i)

/-- Summability-form variant of Boas's moment characterization: in a complete Hilbert space `H`,
`IsRieszFischer 𝕜 v` holds if and only if every `c : ι → 𝕜` with `Summable (fun i ↦ ‖c i‖ ^ 2)` is
realized as `⟪v i, g⟫_𝕜 = c i` for all `i : ι`. -/
theorem boas_rieszFischer_iff_summable_moment [CompleteSpace H] {v : ι → H} :
    IsRieszFischer 𝕜 v ↔
      ∀ c : ι → 𝕜, Summable (fun i ↦ ‖c i‖ ^ 2) → ∃ g : H, ∀ i : ι, ⟪v i, g⟫_𝕜 = c i := by
  rw [boas_rieszFischer_iff_moment]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine ⟨fun h c hc ↦ ?_, fun h c ↦ ?_⟩
  · exact h ⟨c, memℓp_gen (by simpa [h2, Real.rpow_two] using hc)⟩
  · exact h c (by simpa [h2, Real.rpow_two] using (lp.memℓp c).summable (by rw [h2]; positivity))

/-- Sequence-indexed Boas characterization: in a complete Hilbert space `H`, a sequence
`v : ℕ → H` is strongly minimal if and only if every square-summable scalar sequence `c : ℕ → 𝕜`
admits a vector `g : H` with `⟪v n, g⟫_𝕜 = c n` for all `n : ℕ`. -/
theorem boas_isStronglyMinimal_iff_summable_moment [CompleteSpace H] {v : ℕ → H} :
    IsStronglyMinimal 𝕜 v ↔
      ∀ c : ℕ → 𝕜, Summable (fun n ↦ ‖c n‖ ^ 2) → ∃ g : H, ∀ n : ℕ, ⟪v n, g⟫_𝕜 = c n := by
  rw [isStronglyMinimal_iff_isRieszFischer, boas_rieszFischer_iff_summable_moment]

end BoasMoment

/-! ### One-vector adjunction and perturbation stability -/

section AdjunctionAndPerturbation

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **One-vector adjunction**: if `v : ι → H` is a Riesz–Fischer family in a complete Hilbert space
`H` and `x₀` does not lie in the closed `𝕜`-linear span of `v`, then extending `v` by `x₀`
(`Option.elim · x₀ v`) remains a Riesz–Fischer family. -/
theorem IsRieszFischer.add_vector_of_notMem_closure [CompleteSpace H] {v : ι → H} {x₀ : H}
    (hv : IsRieszFischer 𝕜 v)
    (hx₀ : x₀ ∉ (Submodule.span 𝕜 (Set.range v)).topologicalClosure) :
    IsRieszFischer 𝕜 (Option.elim · x₀ v) := by
  rw [boas_rieszFischer_iff_moment] at hv ⊢
  let V : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let p : H := x₀ - V.starProjection x₀
  have hp_orth : p ∈ Vᗮ := V.sub_starProjection_mem_orthogonal x₀
  have hp_ne : p ≠ 0 := fun h ↦ by
    have hx_eq : x₀ = V.starProjection x₀ := sub_eq_zero.mp h
    exact hx₀ (hx_eq ▸ V.starProjection_apply_mem x₀)
  have hpp : ⟪p, p⟫_𝕜 ≠ 0 := inner_self_ne_zero.mpr hp_ne
  intro c
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  let c' : lp (fun _ : ι ↦ 𝕜) 2 :=
    ⟨fun i ↦ (c : Option ι → 𝕜) (some i), memℓp_gen <| by
      have hsum : Summable (fun a : Option ι ↦ ‖(c : Option ι → 𝕜) a‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using (lp.memℓp c).summable (by rw [h2]; positivity)
      have hcomp := hsum.comp_injective (Option.some_injective ι)
      simpa [h2, Real.rpow_two, Function.comp_def] using hcomp⟩
  obtain ⟨g₀, hg₀⟩ := hv c'
  let α : 𝕜 := ((c : Option ι → 𝕜) none - ⟪x₀, g₀⟫_𝕜) / ⟪p, p⟫_𝕜
  refine ⟨g₀ + α • p, fun a ↦ ?_⟩
  cases a with
  | none =>
    have hx₀p : ⟪x₀, p⟫_𝕜 = ⟪p, p⟫_𝕜 := by
      have hproj : ⟪V.starProjection x₀, p⟫_𝕜 = 0 :=
        Submodule.inner_right_of_mem_orthogonal (V.starProjection_apply_mem x₀) hp_orth
      have hsplit : x₀ = V.starProjection x₀ + p := by simp [p]
      conv_lhs => rw [hsplit]
      rw [inner_add_left, hproj, zero_add]
    change ⟪x₀, g₀ + α • p⟫_𝕜 = (c : Option ι → 𝕜) none
    rw [inner_add_right, inner_smul_right, hx₀p]
    calc ⟪x₀, g₀⟫_𝕜 + α * ⟪p, p⟫_𝕜
        = ⟪x₀, g₀⟫_𝕜 + ((c : Option ι → 𝕜) none - ⟪x₀, g₀⟫_𝕜) := by
          rw [div_mul_cancel₀ _ hpp]
      _ = (c : Option ι → 𝕜) none := add_sub_cancel _ _
  | some i =>
    change ⟪v i, g₀ + α • p⟫_𝕜 = (c : Option ι → 𝕜) (some i)
    have hvp : ⟪v i, p⟫_𝕜 = 0 := by
      have hvi_V : v i ∈ V :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
      exact Submodule.inner_right_of_mem_orthogonal hvi_V hp_orth
    rw [inner_add_right, inner_smul_right, hvp, mul_zero, add_zero]
    exact hg₀ i

/-- Prepending a vector `x₀` outside the closed `𝕜`-linear span of a strongly minimal sequence
`v : ℕ → H` yields a strongly minimal sequence `Nat.casesOn · x₀ v`. -/
theorem IsStronglyMinimal.cons_of_notMem_closure [CompleteSpace H] {v : ℕ → H} {x₀ : H}
    (hv : IsStronglyMinimal 𝕜 v)
    (hx₀ : x₀ ∉ (Submodule.span 𝕜 (Set.range v)).topologicalClosure) :
    IsStronglyMinimal 𝕜 (fun n : ℕ ↦ Nat.casesOn (motive := fun _ ↦ H) n x₀ v) := by
  rw [isStronglyMinimal_iff_isRieszFischer] at hv ⊢
  let σ : ℕ ≃ Option ℕ :=
    { toFun := fun n ↦ match n with | 0 => none | n + 1 => some n
      invFun := fun o ↦ match o with | none => 0 | some n => n + 1
      left_inv := fun n ↦ by cases n <;> rfl
      right_inv := fun o ↦ by cases o <;> rfl }
  let w : Option ℕ → H := fun o ↦ Option.elim o x₀ v
  have hcomp : (fun n : ℕ ↦ Nat.casesOn (motive := fun _ ↦ H) n x₀ v) = w ∘ σ := by
    funext n
    cases n <;> rfl
  rw [hcomp, isRieszFischer_comp_equiv_iff (𝕜 := 𝕜) σ]
  exact hv.add_vector_of_notMem_closure hx₀

/-- **Paley–Wiener / Christensen synthesis perturbation bound**: if `v` satisfies the
`γ`-Riesz–Fischer lower bound and `w` satisfies
`‖∑ i ∈ s, c i • (v i - w i)‖ ≤ q * ‖∑ i ∈ s, c i • v i‖` with `0 ≤ q < 1`, then `w` satisfies
the lower bound with `γ * (1 - q) ^ 2`. -/
theorem IsRieszFischer.of_perturbation_synthesis_bound {v w : ι → H} {γ q : ℝ} (_hγ : 0 < γ)
    (hv : ∀ (s : Finset ι) (c : ι → 𝕜), γ * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2)
    (_hq0 : 0 ≤ q) (hq1 : q < 1)
    (hpert : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • (v i - w i)‖ ≤ q * ‖∑ i ∈ s, c i • v i‖) :
    ∀ (s : Finset ι) (c : ι → 𝕜),
      γ * (1 - q) ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ s, c i • w i‖ ^ 2 := by
  intro s c
  set u : H := ∑ i ∈ s, c i • v i
  set z : H := ∑ i ∈ s, c i • w i
  have hdiff : u - z = ∑ i ∈ s, c i • (v i - w i) := by
    simp only [u, z, ← Finset.sum_sub_distrib, smul_sub]
  have hrev : ‖u‖ - ‖u - z‖ ≤ ‖z‖ := by
    have htri : ‖u‖ ≤ ‖z‖ + ‖u - z‖ := by
      calc ‖u‖ = ‖z + (u - z)‖ := by rw [add_sub_cancel]
        _ ≤ ‖z‖ + ‖u - z‖ := norm_add_le z (u - z)
    linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hlow_norm : (1 - q) * ‖u‖ ≤ ‖z‖ := by
    have hp := hpert s c
    rw [← hdiff] at hp
    linarith
  have hlow_sq : (1 - q) ^ 2 * ‖u‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    calc (1 - q) ^ 2 * ‖u‖ ^ 2 = ((1 - q) * ‖u‖) ^ 2 := by ring
      _ ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlow_norm 2
  calc γ * (1 - q) ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2
      = (1 - q) ^ 2 * (γ * ∑ i ∈ s, ‖c i‖ ^ 2) := by ring
    _ ≤ (1 - q) ^ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left (hv s c) (sq_nonneg _)
    _ ≤ ‖z‖ ^ 2 := hlow_sq

/-- Predicate-level stability of `IsRieszFischer` under a synthesis perturbation with
`0 ≤ q < 1`. -/
theorem IsRieszFischer.perturbation_of_synthesis_bound {v w : ι → H} {q : ℝ}
    (hv : IsRieszFischer 𝕜 v) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hpert : ∀ (s : Finset ι) (c : ι → 𝕜),
      ‖∑ i ∈ s, c i • (v i - w i)‖ ≤ q * ‖∑ i ∈ s, c i • v i‖) :
    IsRieszFischer 𝕜 w := by
  obtain ⟨γ, hγ, hbound⟩ := isRieszFischer_iff.mp hv
  exact ⟨γ * (1 - q) ^ 2, mul_pos hγ (sq_pos_of_pos (sub_pos.mpr hq1)),
    IsRieszFischer.of_perturbation_synthesis_bound hγ hbound hq0 hq1 hpert⟩

/-- Quantitative perturbation bound for strong minimality: if `v` is strongly minimal and `w`
satisfies `‖∑ i ∈ s, c i • (v i - w i)‖ ≤ q * ‖∑ i ∈ s, c i • v i‖` with `0 ≤ q < 1`, then
`(⨅ n, gramMinEigenvalue 𝕜 v n) * (1 - q) ^ 2 ≤ ⨅ n, gramMinEigenvalue 𝕜 w n`. -/
theorem IsStronglyMinimal.of_perturbation_synthesis_bound {v w : ℕ → H} {q : ℝ}
    (hv : IsStronglyMinimal 𝕜 v) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hpert : ∀ (s : Finset ℕ) (c : ℕ → 𝕜),
      ‖∑ i ∈ s, c i • (v i - w i)‖ ≤ q * ‖∑ i ∈ s, c i • v i‖) :
    (⨅ n, gramMinEigenvalue 𝕜 v n) * (1 - q) ^ 2 ≤ ⨅ n, gramMinEigenvalue 𝕜 w n := by
  classical
  set γ : ℝ := ⨅ n, gramMinEigenvalue 𝕜 v n
  have hγ : 0 < γ := isStronglyMinimal_iff.mp hv
  have hbdd_v : BddBelow (Set.range (gramMinEigenvalue 𝕜 v)) :=
    ⟨0, Set.forall_mem_range.mpr (gramMinEigenvalue_nonneg 𝕜 v)⟩
  have hγ_le : ∀ n : ℕ, γ ≤ gramMinEigenvalue 𝕜 v n := fun n ↦ ciInf_le hbdd_v n
  have hfin_v : ∀ (s : Finset ℕ) (c : ℕ → 𝕜),
      γ * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2 := by
    intro s c
    by_cases hs : s = ∅
    · subst hs; simp
    let n : ℕ := s.sup id
    let c' : Fin (n + 1) → 𝕜 := fun i ↦ if (i : ℕ) ∈ s then c i else 0
    have hs_le : ∀ i ∈ s, i < n + 1 := fun i hi ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hsub : s ⊆ Finset.range (n + 1) := fun i hi ↦ Finset.mem_range.mpr (hs_le i hi)
    have hsum_norm : ∑ i : Fin (n + 1), ‖c' i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
      rw [Finset.sum_fin_eq_sum_range]
      have heq : ∑ i ∈ Finset.range (n + 1), (if h : i < n + 1 then ‖c' ⟨i, h⟩‖ ^ 2 else 0) =
          ∑ i ∈ Finset.range (n + 1), if i ∈ s then ‖c i‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i < n + 1 := Finset.mem_range.mp hi
        by_cases his : i ∈ s <;> simp [c', hin, his]
      rw [heq, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    have hsum_vec : ∑ i : Fin (n + 1), c' i • v i = ∑ i ∈ s, c i • v i := by
      rw [Finset.sum_fin_eq_sum_range]
      have heq : ∑ i ∈ Finset.range (n + 1), (if h : i < n + 1 then c' ⟨i, h⟩ • v i else 0) =
          ∑ i ∈ Finset.range (n + 1), if i ∈ s then c i • v i else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i < n + 1 := Finset.mem_range.mp hi
        by_cases his : i ∈ s <;> simp [c', hin, his]
      rw [heq, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    have hray := Matrix.eigenvaluesInc_zero_gram_mul_sum_norm_sq_le (𝕜 := 𝕜)
      (fun i : Fin (n + 1) ↦ v i) c'
    change gramMinEigenvalue 𝕜 v n * ∑ i : Fin (n + 1), ‖c' i‖ ^ 2 ≤
      ‖∑ i : Fin (n + 1), c' i • v i‖ ^ 2 at hray
    rw [hsum_norm, hsum_vec] at hray
    exact (mul_le_mul_of_nonneg_right (hγ_le n)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖c i‖)).trans hray
  have hfin_w := IsRieszFischer.of_perturbation_synthesis_bound hγ hfin_v hq0 hq1 hpert
  refine le_ciInf fun n ↦ gramMinEigenvalue_le_of_fin_bound fun c ↦ ?_
  let s : Finset ℕ := Finset.range (n + 1)
  let c' : ℕ → 𝕜 := fun i ↦ if hi : i < n + 1 then c ⟨i, hi⟩ else 0
  have hsn : ∑ i ∈ s, ‖c' i‖ ^ 2 = ∑ i : Fin (n + 1), ‖c i‖ ^ 2 := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n + 1 := Finset.mem_range.mp hi
    simp [c', hin, show i ≤ n from Nat.lt_succ_iff.mp hin]
  have hsv : ∑ i ∈ s, c' i • w i = ∑ i : Fin (n + 1), c i • w i := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n + 1 := Finset.mem_range.mp hi
    simp [c', hin, show i ≤ n from Nat.lt_succ_iff.mp hin]
  simpa only [hsn, hsv] using hfin_w s c'

/-- Predicate-level stability of `IsStronglyMinimal` under a synthesis perturbation with
`0 ≤ q < 1`. -/
theorem IsStronglyMinimal.perturbation_of_synthesis_bound {v w : ℕ → H} {q : ℝ}
    (hv : IsStronglyMinimal 𝕜 v) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hpert : ∀ (s : Finset ℕ) (c : ℕ → 𝕜),
      ‖∑ i ∈ s, c i • (v i - w i)‖ ≤ q * ‖∑ i ∈ s, c i • v i‖) :
    IsStronglyMinimal 𝕜 w := by
  have hγ : 0 < ⨅ n, gramMinEigenvalue 𝕜 v n := isStronglyMinimal_iff.mp hv
  exact isStronglyMinimal_iff.mpr
    ((mul_pos hγ (sq_pos_of_pos (sub_pos.mpr hq1))).trans_le
      (hv.of_perturbation_synthesis_bound hq0 hq1 hpert))

end AdjunctionAndPerturbation

end InnerProductSpace

namespace Orthonormal

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every orthonormal family is a Riesz–Fischer family. -/
theorem isRieszFischer {v : ι → H} (hv : Orthonormal 𝕜 v) :
    InnerProductSpace.IsRieszFischer 𝕜 v :=
  InnerProductSpace.IsRieszFischer.of_isRieszSequence hv.isRieszSequence

/-- Every orthonormal sequence `ℕ → H` is strongly minimal. -/
theorem isStronglyMinimal {v : ℕ → H} (hv : Orthonormal 𝕜 v) :
    InnerProductSpace.IsStronglyMinimal 𝕜 v :=
  InnerProductSpace.isStronglyMinimal_iff_isRieszFischer.mpr hv.isRieszFischer

end Orthonormal

namespace InnerProductSpace

section Witnesses

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Minimal but non-strongly-minimal sequence `v n = (n + 1)⁻¹ • e_n` in `ℓ²(ℕ, ℂ)`. -/
def harmonicScaledLpBasis (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  (((n : ℂ) + 1)⁻¹) • lp.single 2 n (1 : ℂ)

/-- `harmonicScaledLpBasis` is a minimal family in `ℓ²(ℕ, ℂ)`. -/
theorem isMinimalFamily_harmonicScaledLpBasis :
    IsMinimalFamily ℂ harmonicScaledLpBasis := by
  refine isMinimalFamily_iff.mpr fun n hmem ↦ ?_
  let f : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
    { toFun := fun x ↦ (x : ℕ → ℂ) n
      map_add' := fun x y ↦ rfl
      map_smul' := fun r x ↦ rfl
      cont := by
        refine continuous_iff_continuousAt.mpr fun x ↦
          Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {y} hy ↦ ?_⟩
        rw [dist_eq_norm] at hy ⊢
        rw [← Pi.sub_apply, ← FunLike.coe_sub]
        exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (y - x) n).trans_lt hy }
  have hzero : ∀ x ∈ (Submodule.span ℂ
      (harmonicScaledLpBasis '' {j : ℕ | j ≠ n})).topologicalClosure, f x = 0 := by
    have hclosed : IsClosed {x : lp (fun _ : ℕ ↦ ℂ) 2 | f x = 0} :=
      isClosed_eq f.continuous continuous_const
    have hsub : (Submodule.span ℂ
        (harmonicScaledLpBasis '' {j : ℕ | j ≠ n}) : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ⊆
        {x | f x = 0} := by
      intro x hx
      refine Submodule.span_induction ?_ (by simp [f])
        (fun a b _ _ ha hb ↦ by
          change f a = 0 at ha; change f b = 0 at hb
          change f (a + b) = 0; rw [map_add, ha, hb, add_zero])
        (fun r a _ ha ↦ by
          change f a = 0 at ha
          change f (r • a) = 0; rw [map_smul, ha, smul_zero]) hx
      rintro _ ⟨j, hj, rfl⟩
      have hjn : n ≠ j := Ne.symm (Set.mem_ofPred_eq.mp hj)
      change (((((j : ℂ) + 1)⁻¹ • lp.single 2 j (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) n) = 0
      simp [hjn]
    exact fun x hx ↦ closure_minimal hsub hclosed hx
  have hfn : f (harmonicScaledLpBasis n) = 0 := hzero _ hmem
  have hval : f (harmonicScaledLpBasis n) = ((n : ℂ) + 1)⁻¹ := by
    change (((((n : ℂ) + 1)⁻¹ • lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) n) = _
    simp
  rw [hval] at hfn
  exact inv_ne_zero (by exact_mod_cast (Nat.succ_ne_zero n)) hfn

/-- `harmonicScaledLpBasis` is not strongly minimal because its norms tend to `0`. -/
theorem not_isStronglyMinimal_harmonicScaledLpBasis :
    ¬ IsStronglyMinimal ℂ harmonicScaledLpBasis := by
  rw [isStronglyMinimal_iff_exists_pos_forall_le_gramMinEigenvalue]
  rintro ⟨γ, hγ, hle⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / √γ)
  have hnorm : ‖harmonicScaledLpBasis N‖ = ((N : ℝ) + 1)⁻¹ := by
    rw [harmonicScaledLpBasis, norm_smul, lp.norm_single (by norm_num), norm_one, mul_one, norm_inv]
    have hcast : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hleN := (hle N).trans (gramMinEigenvalue_le_norm_sq_self ℂ harmonicScaledLpBasis N)
  rw [hnorm, inv_pow] at hleN
  have hsqrt_pos : 0 < √γ := Real.sqrt_pos.mpr hγ
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hmul : 1 < √γ * ((N : ℝ) + 1) := by
    have h1 : 1 / √γ < (N : ℝ) + 1 := hN.trans (by linarith)
    rwa [div_lt_iff₀ hsqrt_pos, mul_comm] at h1
  have hsq : 1 < γ * ((N : ℝ) + 1) ^ 2 := by
    have h := pow_lt_pow_left₀ hmul zero_le_one (n := 2) (by norm_num)
    rw [one_pow, mul_pow, Real.sq_sqrt hγ.le] at h
    exact h
  have hinv : γ * ((N : ℝ) + 1) ^ 2 ≤ 1 := by
    have hpos : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := pow_pos hN_pos 2
    have hleN' : γ ≤ (((N : ℝ) + 1) ^ 2)⁻¹ * 1 := by simpa [mul_one] using hleN
    have hmul' := (le_inv_mul_iff₀ hpos).mp hleN'
    linarith
  linarith

/-- `harmonicScaledLpBasis` is a minimal family that is not a Riesz–Fischer family. -/
theorem not_isRieszFischer_harmonicScaledLpBasis :
    ¬ IsRieszFischer ℂ harmonicScaledLpBasis := by
  rw [← isStronglyMinimal_iff_isRieszFischer]
  exact not_isStronglyMinimal_harmonicScaledLpBasis

/-- Concrete non-vacuity and separation witness on `EuclideanSpace ℂ (Fin 2)`: the standard basis
is Riesz–Fischer, while the collinear pair `(e₀, 2 e₀)` is neither minimal nor Riesz–Fischer. -/
theorem exists_isRieszFischer_and_not_isRieszFischer_euclideanFinTwo :
    (∃ v : Fin 2 → EuclideanSpace ℂ (Fin 2), IsRieszFischer ℂ v) ∧
    (∃ w : Fin 2 → EuclideanSpace ℂ (Fin 2), ¬ IsMinimalFamily ℂ w ∧ ¬ IsRieszFischer ℂ w) := by
  refine ⟨⟨EuclideanSpace.basisFun (Fin 2) ℂ,
      (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.isRieszFischer⟩, ?_⟩
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let w : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ match i with | 0 => e₀ | 1 => (2 : ℂ) • e₀
  have hnot_rf : ¬ IsRieszFischer ℂ w := by
    intro hrf
    have hli := hrf.linearIndependent
    have hdep : (2 : ℂ) • w 0 + (-1 : ℂ) • w 1 = 0 := by
      ext i
      fin_cases i <;> simp [w, e₀]
    have h0 := linearIndependent_iff'.mp hli Finset.univ (fun i ↦ match i with | 0 => 2 | 1 => -1)
      (by simpa [Fin.sum_univ_two] using hdep) 0 (Finset.mem_univ 0)
    norm_num at h0
  have hnot_min : ¬ IsMinimalFamily ℂ w := by
    intro hm
    have hli := hm.linearIndependent
    have hdep : (2 : ℂ) • w 0 + (-1 : ℂ) • w 1 = 0 := by
      ext i
      fin_cases i <;> simp [w, e₀]
    have h0 := linearIndependent_iff'.mp hli Finset.univ (fun i ↦ match i with | 0 => 2 | 1 => -1)
      (by simpa [Fin.sum_univ_two] using hdep) 0 (Finset.mem_univ 0)
    norm_num at h0
  exact ⟨w, hnot_min, hnot_rf⟩

end Witnesses

end InnerProductSpace
