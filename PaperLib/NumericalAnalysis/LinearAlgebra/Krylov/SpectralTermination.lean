module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ClusteredCG
import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RestartedGMRES

/-!
# Distinct Eigenvalue Counts, Spectral Multiplicities, and Exact CG Termination

This module develops domain-agnostic spectral termination theory for Conjugate Gradients (CG) and
rank-perturbation eigenvalue multiplicity formulas for Hermitian matrices under standard Lean
axioms:

1. **Distinct eigenvalue count, minimal polynomial degree, and rank-perturbation multiplicities**:
   for a Hermitian matrix $A \in M_{I \times I}(\mathbb{K})$ over `[RCLike 𝕜]`, we define
   `Matrix.IsHermitian.distinctEigenvalueCount` as the cardinality of the image of its eigenvalues,
   prove that $\deg(\mu_A)$ equals this distinct eigenvalue count, relate the rank of $A - c I$ to
   the eigenvalue multiplicities at and away from $c$, establish shift identities for the
   eigenvalue multisets of $I + X$ and $I - Y$, and tie `A.charpoly.rootMultiplicity 1` to the
   eigenvalue-`1` multiplicity.
2. **Exact CG finite termination**: we prove that Conjugate Gradients reaches $A^{-1} b$ in at most
   `k` iterations whenever `A` is annihilated by a polynomial `p` of degree `≤ k` with `p(0) ≠ 0`,
   and derive termination in at most `distinctEigenvalueCount` steps from minimal-polynomial CG
   termination (`Matrix.cgIterate_eq_of_natDegree_minpoly_le`).
3. **Concrete `[Nontrivial]` witnesses**: explicit `Fin 2` witnesses separating distinct eigenvalue
   counts `1` vs `2`.

## Main declarations

- `Matrix.IsHermitian.distinctEigenvalueCount`, `Matrix.IsHermitian.distinctEigenvalueCount_def`,
  `Matrix.IsHermitian.distinctEigenvalueCount_congr_eq`,
  `Matrix.IsHermitian.distinctEigenvalueCount_le_card`,
  `Matrix.IsHermitian.distinctEigenvalueCount_pos`,
  `Matrix.IsHermitian.distinctEigenvalueCount_one`,
  `Matrix.IsHermitian.distinctEigenvalueCount_eq_zero_of_isEmpty`.
- `Matrix.IsHermitian.aeval_prod_distinct_eigenvalues_eq_zero`,
  `Matrix.IsHermitian.natDegree_minpoly_eq_distinctEigenvalueCount`,
  `Matrix.IsHermitian.card_eigenvalues_ne_eq_rank_sub_smul`,
  `Matrix.IsHermitian.card_eigenvalues_eq_sub_rank_sub_smul`,
  `Matrix.IsHermitian.distinctEigenvalueCount_le_rank_sub_smul_add_one`,
  `Matrix.IsHermitian.card_eigenvalues_eq_one_ge_of_rank_sub_one_le`,
  `Matrix.IsHermitian.multiset_eigenvalues_one_add`,
  `Matrix.IsHermitian.multiset_eigenvalues_one_sub`,
  `Matrix.IsHermitian.rootMultiplicity_charpoly_one_eq_card_eigenvalues_eq_one`.
- `Matrix.cgIterate_eq_of_aeval_eq_zero`, `Matrix.cgIterate_eq_of_distinctEigenvalueCount_le`.
- `Matrix.exists_distinctEigenvalueCount_one_and_two_fin_two`.

## References

* Samah Karim, Edgar Solomonik, *Efficient Preconditioners for Interior Point Methods via a New
  Schur Complement-Based Strategy*, arXiv:2104.12916 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace Matrix

open scoped InnerProductSpace Matrix ComplexOrder

/-! ### 1. Distinct Eigenvalue Count, Minimal Polynomial, and Spectral Multiplicities -/

section DistinctEigenvalueCount

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- The number of distinct real eigenvalues of a Hermitian matrix $A \in M_{I \times I}(\mathbb{K})$
defined as the cardinality of the image of `hA.eigenvalues` on `Finset.univ`. -/
noncomputable def IsHermitian.distinctEigenvalueCount {A : Matrix I I 𝕜} (hA : A.IsHermitian) :
    ℕ :=
  (Finset.image hA.eigenvalues Finset.univ).card

/-- Definitional expansion of `Matrix.IsHermitian.distinctEigenvalueCount`. -/
theorem IsHermitian.distinctEigenvalueCount_def {A : Matrix I I 𝕜} (hA : A.IsHermitian) :
    hA.distinctEigenvalueCount = (Finset.image hA.eigenvalues Finset.univ).card := by
  rfl

/-- `IsHermitian.distinctEigenvalueCount` depends only on the matrix, not on the Hermiticity
proof. -/
theorem IsHermitian.distinctEigenvalueCount_congr_eq {A B : Matrix I I 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.distinctEigenvalueCount = hB.distinctEigenvalueCount := by
  subst h; rfl

/-- The number of distinct eigenvalues of a Hermitian matrix never exceeds `Fintype.card I`. -/
theorem IsHermitian.distinctEigenvalueCount_le_card {A : Matrix I I 𝕜} (hA : A.IsHermitian) :
    hA.distinctEigenvalueCount ≤ Fintype.card I := by
  rw [distinctEigenvalueCount_def]
  exact Finset.card_image_le.trans (by simp)

/-- On a nonempty finite index type, every Hermitian matrix has at least one distinct eigenvalue. -/
theorem IsHermitian.distinctEigenvalueCount_pos [Nonempty I] {A : Matrix I I 𝕜}
    (hA : A.IsHermitian) : 0 < hA.distinctEigenvalueCount := by
  rw [distinctEigenvalueCount_def]
  exact Finset.card_pos.mpr (Finset.univ_nonempty.image hA.eigenvalues)

/-- On a nonempty finite index type, the identity matrix has exactly one distinct eigenvalue. -/
@[simp, grind =]
theorem IsHermitian.distinctEigenvalueCount_one [Nonempty I] :
    (isHermitian_one : (1 : Matrix I I 𝕜).IsHermitian).distinctEigenvalueCount = 1 := by
  rw [distinctEigenvalueCount_def]
  have heig : ∀ i : I, (isHermitian_one : (1 : Matrix I I 𝕜).IsHermitian).eigenvalues i = 1 := by
    intro i
    have h1 := (isHermitian_one : (1 : Matrix I I 𝕜).IsHermitian).eigenvalues_eq i
    rw [one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K,
      (isHermitian_one : (1 : Matrix I I 𝕜).IsHermitian).eigenvectorBasis.orthonormal.1 i,
      RCLike.ofReal_one, one_pow, RCLike.one_re] at h1
    exact h1
  have himg : Finset.image (isHermitian_one : (1 : Matrix I I 𝕜).IsHermitian).eigenvalues
      Finset.univ = {1} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, heig i], fun hx ↦ ⟨Classical.arbitrary I, by rw [heig, hx]⟩⟩
  rw [himg, Finset.card_singleton]

/-- On an empty index type, every Hermitian matrix has `0` distinct eigenvalues. -/
@[simp, grind =]
theorem IsHermitian.distinctEigenvalueCount_eq_zero_of_isEmpty [IsEmpty I] {A : Matrix I I 𝕜}
    (hA : A.IsHermitian) : hA.distinctEigenvalueCount = 0 := by
  rw [distinctEigenvalueCount_def]
  simp [Finset.univ_eq_empty]

private lemma aeval_hermitian_eq_zero_iff {A : Matrix I I 𝕜} (hA : A.IsHermitian) (p : 𝕜[X]) :
    Polynomial.aeval A p = 0 ↔ ∀ i : I, p.eval (hA.eigenvalues i : 𝕜) = 0 := by
  have haeval : Polynomial.aeval A p =
      Unitary.conjStarAlgAut 𝕜 (Matrix I I 𝕜) hA.eigenvectorUnitary
        (diagonal fun i ↦ p.eval (hA.eigenvalues i : 𝕜)) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [aeval_algHom_apply, aeval_diagonal]
    rfl
  rw [haeval, EmbeddingLike.map_eq_zero_iff]
  constructor
  · intro h0 i
    simpa using congrFun (congrFun h0 i) i
  · intro hev
    ext i j
    by_cases hij : i = j <;> simp [hij, hev]

/-- The product of linear factors over the distinct eigenvalues of a Hermitian matrix `A`
annihilates `A`. -/
theorem IsHermitian.aeval_prod_distinct_eigenvalues_eq_zero {A : Matrix I I 𝕜}
    (hA : A.IsHermitian) :
    Polynomial.aeval A
      (∏ μ ∈ Finset.image hA.eigenvalues Finset.univ, (X - C (μ : 𝕜))) = 0 := by
  rw [aeval_hermitian_eq_zero_iff hA]
  intro i
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_image_of_mem hA.eigenvalues (Finset.mem_univ i)) (by simp)

/-- **Hermitian minimal polynomial degree equals distinct eigenvalue count**: for every Hermitian
matrix `A` over `[RCLike 𝕜]`, `(minpoly 𝕜 A).natDegree = hA.distinctEigenvalueCount`. -/
theorem IsHermitian.natDegree_minpoly_eq_distinctEigenvalueCount {A : Matrix I I 𝕜}
    (hA : A.IsHermitian) :
    (minpoly 𝕜 A).natDegree = hA.distinctEigenvalueCount := by
  classical
  let s : Finset ℝ := Finset.image hA.eigenvalues Finset.univ
  let q : 𝕜[X] := ∏ μ ∈ s, (X - C (μ : 𝕜))
  have hq_monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hq_deg : q.natDegree = s.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp
  have hmin_dvd_q : minpoly 𝕜 A ∣ q :=
    minpoly.dvd 𝕜 A hA.aeval_prod_distinct_eigenvalues_eq_zero
  have hmin_root : ∀ μ ∈ s, (minpoly 𝕜 A).IsRoot (μ : 𝕜) := by
    intro μ hμ
    rcases Finset.mem_image.mp hμ with ⟨i, -, rfl⟩
    exact (aeval_hermitian_eq_zero_iff hA (minpoly 𝕜 A)).mp (minpoly.aeval 𝕜 A) i
  have hq_dvd_min : q ∣ minpoly 𝕜 A := by
    refine Finset.prod_dvd_of_coprime ?_ fun μ hμ ↦
      Polynomial.dvd_iff_isRoot.mpr (hmin_root μ hμ)
    intro μ _ ν _ hne
    exact Polynomial.pairwise_coprime_X_sub_C (RCLike.ofReal_injective (K := 𝕜)) hne
  have hmin_monic : (minpoly 𝕜 A).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral A)
  have heq : minpoly 𝕜 A = q := Polynomial.eq_of_monic_of_associated hmin_monic hq_monic
    (associated_of_dvd_dvd hmin_dvd_q hq_dvd_min)
  rw [heq, hq_deg, distinctEigenvalueCount_def]

omit [Fintype I] [DecidableEq I] in
private lemma isHermitian_real_smul {A : Matrix I I 𝕜} (hA : A.IsHermitian) (r : ℝ) :
    ((r : 𝕜) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, hA.eq]

private lemma multiset_eigenvalues_linear_shift {A B : Matrix I I 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (a b : ℝ)
    (hAB : B = (a : 𝕜) • (1 : Matrix I I 𝕜) + (b : 𝕜) • A) :
    Multiset.map hB.eigenvalues Finset.univ.val =
      Multiset.map (fun μ : ℝ ↦ a + b * μ) (Multiset.map hA.eigenvalues Finset.univ.val) := by
  let p : ℝ[X] := C a + C b * X
  have hpA : Polynomial.aeval A p = B := by
    rw [hAB]
    simp only [p, map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul]
    ext i j; simp
  have hdiag : B = (hA.eigenvectorUnitary : Matrix I I 𝕜) *
      diagonal (fun i ↦ ((a + b * hA.eigenvalues i : ℝ) : 𝕜)) *
      (hA.eigenvectorUnitary : Matrix I I 𝕜)ᴴ := by
    rw [← hpA, hA.aeval_eq_conj_diagonal p]
    congr 2; ext i; simp [p]
  have hchar : B.charpoly = ∏ i : I, (X - C ((a + b * hA.eigenvalues i : ℝ) : 𝕜)) := by
    have hU : (hA.eigenvectorUnitary : Matrix I I 𝕜)ᴴ *
        (hA.eigenvectorUnitary : Matrix I I 𝕜) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [hdiag, charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, charpoly_diagonal]
  have hroots : B.charpoly.roots =
      Multiset.map (fun i : I ↦ ((a + b * hA.eigenvalues i : ℝ) : 𝕜)) Finset.univ.val := by
    let d : I → 𝕜 := fun i ↦ ((a + b * hA.eigenvalues i : ℝ) : 𝕜)
    have hchar' : B.charpoly = ∏ i : I, (X - C (d i)) := hchar
    rw [hchar', Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Polynomial.X_sub_C_ne_zero (d i))]
    change (Finset.univ.val.bind fun i ↦ (X - C (d i)).roots) = _
    simp_rw [Polynomial.roots_X_sub_C]
    rw [Multiset.bind_singleton]
  have hmap := congrArg (Multiset.map (RCLike.re (K := 𝕜)))
    (hB.roots_charpoly_eq_eigenvalues.symm.trans hroots)
  simpa only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] using hmap

/-- For a Hermitian matrix $A$ and real shift $c$, the number of eigenvalues of $A$ different
from $c$ equals $\mathrm{rank}(A - c I)$. -/
theorem IsHermitian.card_eigenvalues_ne_eq_rank_sub_smul {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    (c : ℝ) :
    (Finset.univ.filter fun i : I ↦ hA.eigenvalues i ≠ c).card =
      (A - (c : 𝕜) • (1 : Matrix I I 𝕜)).rank := by
  have hshift : (A - (c : 𝕜) • (1 : Matrix I I 𝕜)).IsHermitian :=
    hA.sub (isHermitian_real_smul isHermitian_one c)
  have hmult := multiset_eigenvalues_linear_shift hA hshift (-c) 1 (by
    simp only [RCLike.ofReal_neg, RCLike.ofReal_one, one_smul, neg_smul, sub_eq_add_neg, add_comm])
  have hcard := congrArg (fun m ↦ Multiset.card (Multiset.filter (fun x : ℝ ↦ x ≠ 0) m)) hmult
  simp only [Multiset.filter_map, Multiset.card_map, Function.comp_def, one_mul] at hcard
  rw [hshift.rank_eq_card_non_zero_eigs, Fintype.card_subtype, Finset.card_def, Finset.card_def,
    Finset.filter_val, Finset.filter_val, hcard]
  congr 1; apply Multiset.filter_congr; intro i _
  constructor <;> intro h h0 <;> apply h <;> linarith

/-- For a Hermitian matrix $A$ and real shift $c$, the multiplicity of eigenvalue $c$ equals
$|I| - \mathrm{rank}(A - c I)$. -/
theorem IsHermitian.card_eigenvalues_eq_sub_rank_sub_smul {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    (c : ℝ) :
    (Finset.univ.filter fun i : I ↦ hA.eigenvalues i = c).card =
      Fintype.card I - (A - (c : 𝕜) • (1 : Matrix I I 𝕜)).rank := by
  rw [← hA.card_eigenvalues_ne_eq_rank_sub_smul c]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset I)) (p := fun i : I ↦ hA.eigenvalues i = c)
  rw [Finset.card_univ] at hsum
  have hneq : (Finset.univ.filter fun i : I ↦ ¬ hA.eigenvalues i = c) =
      (Finset.univ.filter fun i : I ↦ hA.eigenvalues i ≠ c) := rfl
  rw [hneq] at hsum
  omega

/-- For any Hermitian matrix $A$ and real shift $c$, the number of distinct eigenvalues of $A$
is at most $\mathrm{rank}(A - c I) + 1$. -/
theorem IsHermitian.distinctEigenvalueCount_le_rank_sub_smul_add_one {A : Matrix I I 𝕜}
    (hA : A.IsHermitian) (c : ℝ) :
    hA.distinctEigenvalueCount ≤ (A - (c : 𝕜) • (1 : Matrix I I 𝕜)).rank + 1 := by
  rw [← hA.natDegree_minpoly_eq_distinctEigenvalueCount]
  exact natDegree_minpoly_le_rank_sub_smul_add_one A (c : 𝕜)

/-- Low-rank perturbation spectral multiplicity bound at eigenvalue `1`: if
`(A - 1).rank ≤ r`, then at least `|I| - r` eigenvalues of `A` equal `1` and at most `r`
eigenvalues differ from `1`. -/
theorem IsHermitian.card_eigenvalues_eq_one_ge_of_rank_sub_one_le {A : Matrix I I 𝕜}
    (hA : A.IsHermitian) {r : ℕ} (hr : (A - 1).rank ≤ r) :
    Fintype.card I - r ≤ (Finset.univ.filter fun i : I ↦ hA.eigenvalues i = 1).card ∧
      (Finset.univ.filter fun i : I ↦ hA.eigenvalues i ≠ 1).card ≤ r := by
  have hne : (Finset.univ.filter fun i : I ↦ hA.eigenvalues i ≠ 1).card = (A - 1).rank := by
    simpa using hA.card_eigenvalues_ne_eq_rank_sub_smul 1
  have heq : (Finset.univ.filter fun i : I ↦ hA.eigenvalues i = 1).card =
      Fintype.card I - (A - 1).rank := by
    simpa using hA.card_eigenvalues_eq_sub_rank_sub_smul 1
  exact ⟨by rw [heq]; omega, by rw [hne]; exact hr⟩

/-- Eigenvalue multiset shift identity for $I + X$: the eigenvalues of $I + X$ (with multiplicity)
are obtained from those of $X$ by $\mu \mapsto 1 + \mu$. -/
theorem IsHermitian.multiset_eigenvalues_one_add {X : Matrix I I 𝕜} (hX : X.IsHermitian) :
    Multiset.map (isHermitian_one.add hX).eigenvalues Finset.univ.val =
      Multiset.map (fun μ : ℝ ↦ 1 + μ) (Multiset.map hX.eigenvalues Finset.univ.val) := by
  have hmult := multiset_eigenvalues_linear_shift hX (isHermitian_one.add hX) 1 1 (by
    simp only [RCLike.ofReal_one, one_smul])
  simpa only [one_mul] using hmult

/-- Eigenvalue multiset shift identity for $I - Y$: the eigenvalues of $I - Y$ (with multiplicity)
are obtained from those of $Y$ by $\mu \mapsto 1 - \mu$. -/
theorem IsHermitian.multiset_eigenvalues_one_sub {Y : Matrix I I 𝕜} (hY : Y.IsHermitian) :
    Multiset.map (isHermitian_one.sub hY).eigenvalues Finset.univ.val =
      Multiset.map (fun μ : ℝ ↦ 1 - μ) (Multiset.map hY.eigenvalues Finset.univ.val) := by
  have hmult := multiset_eigenvalues_linear_shift hY (isHermitian_one.sub hY) 1 (-1) (by
    simp only [RCLike.ofReal_one, RCLike.ofReal_neg, one_smul, neg_smul, sub_eq_add_neg])
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hmult

/-- For any Hermitian matrix $A$, the algebraic multiplicity of `1` as a root of `A.charpoly`
equals the number of eigenvalues of `A` equal to `1`. -/
theorem IsHermitian.rootMultiplicity_charpoly_one_eq_card_eigenvalues_eq_one
    {A : Matrix I I 𝕜} (hA : A.IsHermitian) :
    A.charpoly.rootMultiplicity (1 : 𝕜) =
      (Finset.univ.filter fun i : I ↦ hA.eigenvalues i = 1).card := by
  have hne : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  rw [← Polynomial.count_roots, hA.roots_charpoly_eq_eigenvalues, Multiset.count_map]
  simp only [Function.comp_def, Finset.card_def, Finset.filter_val]
  congr 1
  apply Multiset.filter_congr
  intro i _
  exact ⟨fun h ↦ by simpa [RCLike.ofReal_injective.eq_iff] using h.symm,
    fun h ↦ by rw [h]; simp⟩

/-! ### 2. Exact CG Termination via Annihilating Polynomials and Spectrum -/

/-- Exact Conjugate Gradient termination from any annihilating polynomial `p` with
`p.natDegree ≤ k` and `p.eval 0 ≠ 0`. -/
theorem cgIterate_eq_of_aeval_eq_zero {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ} {p : 𝕜[X]} (hdeg : p.natDegree ≤ k)
    (hp0 : p.eval 0 ≠ 0) (haeval : Polynomial.aeval A p = 0) :
    A.cgIterate b x₀ k = A⁻¹.toEuclideanLin b := by
  let q : 𝕜[X] := C (p.eval 0)⁻¹ * p
  have hq_mem : q ∈ Polynomial.residualPolySet 𝕜 k := Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans hdeg)),
      by simp [q, inv_mul_cancel₀ hp0]⟩
  have hle : A.energyNorm (A.cgIterate b x₀ k - A⁻¹.toEuclideanLin b) ≤
      A.energyNorm ((aeval A.toEuclideanLin q) (x₀ - A⁻¹.toEuclideanLin b)) :=
    (isLeast_energyNorm_cgIterate_sub hA b x₀ k).2 ⟨q, hq_mem, rfl⟩
  rw [aeval_toEuclideanLin_eq, show aeval A q = 0 by simp [q, haeval], map_zero,
    LinearMap.zero_apply, energyNorm_zero_right] at hle
  exact sub_eq_zero.mp ((energyNorm_eq_zero_iff hA).mp (le_antisymm hle (A.energyNorm_nonneg _)))

/-- Exact Conjugate Gradient termination in at most `hA.isHermitian.distinctEigenvalueCount`
steps. -/
theorem cgIterate_eq_of_distinctEigenvalueCount_le {A : Matrix I I 𝕜} (hA : A.PosDef)
    (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : hA.isHermitian.distinctEigenvalueCount ≤ k) :
    A.cgIterate b x₀ k = A⁻¹.toEuclideanLin b :=
  cgIterate_eq_of_natDegree_minpoly_le hA b x₀
    (hA.isHermitian.natDegree_minpoly_eq_distinctEigenvalueCount.le.trans hk)

end DistinctEigenvalueCount

/-! ### 3. Concrete `[Nontrivial]` Witnesses on `Fin 2` -/

section ConcreteWitnesses

/-- Concrete `Fin 2` witnesses separating `distinctEigenvalueCount = 1` (the identity matrix)
from `distinctEigenvalueCount = 2` (`diagonal ![1, 2]`). -/
theorem exists_distinctEigenvalueCount_one_and_two_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian),
      hA.distinctEigenvalueCount = 1) ∧
    (∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.IsHermitian),
      hB.distinctEigenvalueCount = 2) := by
  refine ⟨⟨1, isHermitian_one, IsHermitian.distinctEigenvalueCount_one⟩, ?_⟩
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  have hB : B.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hrank : (B - (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank = 1 := by
    have hdiff : B - (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]; norm_num
    rw [hdiff, Matrix.rank_diagonal]
    have hcard : Fintype.card {i : Fin 2 // (![(0 : ℝ), 1] : Fin 2 → ℝ) i ≠ 0} = 1 := by
      rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (![(0 : ℝ), 1] : Fin 2 → ℝ) i ≠ 0) =
          {1} := by
        ext i; fin_cases i <;> simp
      rw [hfilt, Finset.card_singleton]
    exact hcard
  have hle : hB.distinctEigenvalueCount ≤ 2 := by
    have h := hB.distinctEigenvalueCount_le_rank_sub_smul_add_one 1
    simp only [RCLike.ofReal_one, one_smul] at h
    omega
  have hge : 2 ≤ hB.distinctEigenvalueCount := by
    have h1 : (Finset.univ.filter fun i : Fin 2 ↦ hB.eigenvalues i = 1).card = 1 := by
      have h := hB.card_eigenvalues_eq_sub_rank_sub_smul 1
      simp only [RCLike.ofReal_one, one_smul] at h
      rw [h, hrank]; simp
    have hne : (Finset.univ.filter fun i : Fin 2 ↦ hB.eigenvalues i ≠ 1).card = 1 := by
      have h := hB.card_eigenvalues_ne_eq_rank_sub_smul 1
      simp only [RCLike.ofReal_one, one_smul] at h
      rw [h, hrank]
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 <
      (Finset.univ.filter fun i : Fin 2 ↦ hB.eigenvalues i = 1).card)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 <
      (Finset.univ.filter fun i : Fin 2 ↦ hB.eigenvalues i ≠ 1).card)
    rw [Finset.mem_filter] at hi hj
    have hsub : ({hB.eigenvalues i, hB.eigenvalues j} : Finset ℝ) ⊆
        Finset.image hB.eigenvalues Finset.univ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hpair : ({hB.eigenvalues i, hB.eigenvalues j} : Finset ℝ).card = 2 := by
      rw [Finset.card_pair]
      exact fun heq ↦ hj.2 (heq.symm.trans hi.2)
    rw [IsHermitian.distinctEigenvalueCount_def]
    exact hpair.symm.le.trans (Finset.card_le_card hsub)
  exact ⟨B, hB, le_antisymm hle hge⟩

end ConcreteWitnesses

end Matrix
