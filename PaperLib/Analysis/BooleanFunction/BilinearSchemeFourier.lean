module

public import PaperLib.Analysis.BooleanFunction.SpectralDecomposition
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basis
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Bilinear Scheme Walsh–Fourier Analysis and Level-1 Projections over $\mathbb{F}_2$

This module develops Walsh–Fourier analysis on matrix spaces $M_{n \times \ell}(\mathbb{F}_2)$
(viewed as bilinear schemes over $\mathbb{F}_2$), establishes the outer-product parameterization of
rank-1 matrices, proves Parseval and orthogonality identities for the level-1 Fourier projection
$P_{=1} f$, and derives the Khot–Minzer–Safra hyperplane and fourth-moment column-margin bounds
for basis-invariant $(1, \eta)$-pseudorandom Boolean functions.

## Main declarations

- `BooleanFunction.matrixDotEquiv`, `BooleanFunction.rankOneMatrix`,
  `BooleanFunction.rank_rankOneMatrix_eq_one`,
  `BooleanFunction.rank_eq_one_iff_exists_rankOneMatrix`,
  `BooleanFunction.rankOneMatrix_injective`, `BooleanFunction.rankOneMatrix_eq_iff`,
  `BooleanFunction.rankOneMatrix_dot_mul_right`,
  `BooleanFunction.matrixDotEquiv_rankOneMatrix_eq_dotProduct`,
  `BooleanFunction.sum_rankOne_eq_subtype`:
  canonical duality pairing on $M_{n \times \ell}(\mathbb{F}_2)$ and parameterization of rank-1
  matrices as outer products $u \otimes v$ ($u \neq 0$, $v \neq 0$).
- `BooleanFunction.bilinExpect`, `BooleanFunction.bilinearLevelOneProj`,
  `BooleanFunction.IsBasisInvariant`, `BooleanFunction.IsLevelOnePseudorandom`:
  expectation on $M_{n \times \ell}(\mathbb{F}_2)$, the level-1 Fourier projection $P_{=1} f$,
  right $\mathrm{GL}_\ell(\mathbb{F}_2)$-invariance, and $(1, \eta)$-pseudorandomness with
  respect to single columns and column-in-hyperplane subcodes.
- `BooleanFunction.bilinExpect_bilinearLevelOneProj_sq`,
  `BooleanFunction.bilinExpect_mul_bilinearLevelOneProj`,
  `BooleanFunction.bilinExpect_bilinearLevelOneProj_sq_le`,
  `BooleanFunction.bilinExpect_bilinearLevelOneProj_sq_le_expect`,
  `BooleanFunction.walshFourier_rankOne_eq_of_isBasisInvariant`:
  Parseval/orthogonality identities and invariance of rank-1 Walsh–Fourier coefficients.
- `BooleanFunction.bilinExpect_le_of_isLevelOnePseudorandom`,
  `BooleanFunction.mul_abs_walshFourier_rankOne_le_of_isLevelOnePseudorandom`,
  `BooleanFunction.bilinear_rankOne_col_fourth_moment_le`:
  global expectation bound $\mathbb{E}[f] \le \eta$, hyperplane coefficient bound
  $(2^\ell - 1)|\widehat{f}(u \otimes v)| \le \eta$, and single-column fourth-moment bound.

## References

* Yuval Filmus, Anqi Li, Dor Minzer, *An FKN Theorem for the Binary Grassmann Scheme*,
  arXiv:2608.11320 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace BooleanFunction

open scoped BigOperators

private lemma zmod2_eq_zero_or_one' : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma add_self_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  simpa [add_smul] using h

private lemma eq_of_add_eq_zero_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    {x y : G} (h : x + y = 0) : x = y := by
  simpa [add_assoc, add_self_zmod2] using congrArg (· + y) h

private lemma card_matrix_zmod2 (n ℓ : ℕ) :
    Fintype.card (Matrix (Fin n) (Fin ℓ) (ZMod 2)) = 2 ^ (n * ℓ) := by
  rw [Fintype.card_congr Matrix.of.symm]
  simp [ZMod.card, ← pow_mul, mul_comm]

private lemma card_fin_fun_zmod2 (k : ℕ) : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

@[instance_reducible]
private def fintypeDualZMod2 (G : Type*) [AddCommGroup G] [Module (ZMod 2) G] [Finite G] :
    Fintype (Module.Dual (ZMod 2) G) :=
  @Fintype.ofFinite _ (Finite.of_injective (DFunLike.coe : Module.Dual (ZMod 2) G → G → ZMod 2)
    DFunLike.coe_injective)

private lemma sum_ne_zero_subtype {G : Type*} [AddCommMonoid G] [Fintype G] [DecidableEq G]
    (g : G → ℝ) (hg : g 0 = 0) :
    ∑ x : {x : G // x ≠ 0}, g x.val = ∑ x : G, g x := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ 0), hg, zero_add]
  refine Finset.sum_bij (fun x _ ↦ x.val)
    (fun x _ ↦ Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-! ### 1. Matrix Dual Pairing and Rank-One Parameterization -/

section MatrixDualAndRankOne

/-- Canonical $\mathbb{F}_2$-linear isomorphism identifying $M_{n \times \ell}(\mathbb{F}_2)$ with
its dual space via $\alpha \mapsto \bigl(M \mapsto \sum_{i, j} \alpha_{i j} M_{i j}\bigr)$. -/
def matrixDotEquiv (n ℓ : ℕ) :
    Matrix (Fin n) (Fin ℓ) (ZMod 2) ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) (Matrix (Fin n) (Fin ℓ) (ZMod 2)) where
  toFun α :=
    { toFun := fun M ↦ ∑ i : Fin n, ∑ j : Fin ℓ, α i j * M i j
      map_add' := fun M N ↦ by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm (α _ _) c, ← Finset.mul_sum] }
  map_add' α β := LinearMap.ext fun M ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' c α := LinearMap.ext fun M ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  invFun γ i j := γ (Matrix.single i j 1)
  left_inv α := by ext i j; simp [Matrix.single_apply, ite_and]
  right_inv γ := LinearMap.ext fun M ↦ by
    change ∑ i : Fin n, ∑ j : Fin ℓ, γ (Matrix.single i j 1) * M i j = γ M
    have hM : M = ∑ i : Fin n, ∑ j : Fin ℓ, M i j • Matrix.single i j (1 : ZMod 2) := by
      ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    conv_rhs => rw [hM, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Definitional expansion of `BooleanFunction.matrixDotEquiv`. -/
lemma matrixDotEquiv_def (n ℓ : ℕ) (α : Matrix (Fin n) (Fin ℓ) (ZMod 2)) :
    matrixDotEquiv n ℓ α =
      { toFun := fun M ↦ ∑ i : Fin n, ∑ j : Fin ℓ, α i j * M i j
        map_add' := fun M N ↦ by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c M ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
          simp_rw [mul_left_comm (α _ _) c, ← Finset.mul_sum] } := by rfl

/-- Evaluation of `BooleanFunction.matrixDotEquiv` on matrices. -/
@[simp, grind =]
lemma matrixDotEquiv_apply (n ℓ : ℕ) (α M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) :
    matrixDotEquiv n ℓ α M = ∑ i : Fin n, ∑ j : Fin ℓ, α i j * M i j := by rfl

/-- Evaluation of the inverse of `BooleanFunction.matrixDotEquiv`. -/
@[simp, grind =]
lemma matrixDotEquiv_symm_apply (n ℓ : ℕ)
    (γ : Module.Dual (ZMod 2) (Matrix (Fin n) (Fin ℓ) (ZMod 2))) (i : Fin n) (j : Fin ℓ) :
    (matrixDotEquiv n ℓ).symm γ i j = γ (Matrix.single i j 1) := by rfl

/-- Rank-1 outer product matrix $u \otimes v \in M_{n \times \ell}(\mathbb{F}_2)$ given by
$(u \otimes v)_{i j} = u_i v_j$. -/
def rankOneMatrix {n ℓ : ℕ} (u : Fin n → ZMod 2) (v : Fin ℓ → ZMod 2) :
    Matrix (Fin n) (Fin ℓ) (ZMod 2) :=
  Matrix.vecMulVec u v

/-- Definitional expansion of `BooleanFunction.rankOneMatrix`. -/
lemma rankOneMatrix_def {n ℓ : ℕ} (u : Fin n → ZMod 2) (v : Fin ℓ → ZMod 2) :
    rankOneMatrix u v = Matrix.vecMulVec u v := by rfl

/-- Entrywise evaluation of `BooleanFunction.rankOneMatrix`. -/
@[simp, grind =]
lemma rankOneMatrix_apply {n ℓ : ℕ} (u : Fin n → ZMod 2) (v : Fin ℓ → ZMod 2)
    (i : Fin n) (j : Fin ℓ) :
    rankOneMatrix u v i j = u i * v j := by rfl

/-- Outer product with a zero left factor vanishes. -/
@[simp, grind =]
lemma rankOneMatrix_zero_left {n ℓ : ℕ} (v : Fin ℓ → ZMod 2) :
    rankOneMatrix (0 : Fin n → ZMod 2) v = 0 := by ext i j; simp

/-- Outer product with a zero right factor vanishes. -/
@[simp, grind =]
lemma rankOneMatrix_zero_right {n ℓ : ℕ} (u : Fin n → ZMod 2) :
    rankOneMatrix u (0 : Fin ℓ → ZMod 2) = 0 := by ext i j; simp

/-- Left additivity of `BooleanFunction.rankOneMatrix`. -/
lemma rankOneMatrix_add_left {n ℓ : ℕ} (u₁ u₂ : Fin n → ZMod 2) (v : Fin ℓ → ZMod 2) :
    rankOneMatrix (u₁ + u₂) v = rankOneMatrix u₁ v + rankOneMatrix u₂ v := by
  ext i j; simp [add_mul]

/-- Right additivity of `BooleanFunction.rankOneMatrix`. -/
lemma rankOneMatrix_add_right {n ℓ : ℕ} (u : Fin n → ZMod 2) (v₁ v₂ : Fin ℓ → ZMod 2) :
    rankOneMatrix u (v₁ + v₂) = rankOneMatrix u v₁ + rankOneMatrix u v₂ := by
  ext i j; simp [mul_add]

/-- Characterization of when an outer product `rankOneMatrix u v` vanishes. -/
lemma rankOneMatrix_eq_zero_iff {n ℓ : ℕ} {u : Fin n → ZMod 2} {v : Fin ℓ → ZMod 2} :
    rankOneMatrix u v = 0 ↔ u = 0 ∨ v = 0 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  by_contra hne; push Not at hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne.1
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne.2
  have h0 : rankOneMatrix u v i j = 0 := by rw [h]; rfl
  exact (mul_eq_zero.mp (by simpa using h0)).elim hi hj

/-- Every outer product `rankOneMatrix u v` with nonzero `u` and `v` has matrix rank `1`. -/
theorem rank_rankOneMatrix_eq_one {n ℓ : ℕ} {u : Fin n → ZMod 2} {v : Fin ℓ → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) : (rankOneMatrix u v).rank = 1 := by
  refine le_antisymm (Matrix.rank_vecMulVec_le u v) ?_
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  have hj1 : v j₀ = 1 := (zmod2_eq_zero_or_one' (v j₀)).resolve_left hj₀
  have hmul : (rankOneMatrix u v).mulVecLin (Pi.single j₀ 1) = u := by
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rankOneMatrix_apply]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
    simp [hj1]
  have hmem : u ∈ LinearMap.range (rankOneMatrix u v).mulVecLin := ⟨Pi.single j₀ 1, hmul⟩
  have hne : LinearMap.range (rankOneMatrix u v).mulVecLin ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hmem; exact hu hmem
  rw [← Matrix.finrank_range_mulVecLin]; exact Submodule.one_le_finrank_iff.mpr hne

/-- Characterization of rank-1 matrices over $\mathbb{F}_2$ as nonzero outer products
$u \otimes v$. -/
theorem rank_eq_one_iff_exists_rankOneMatrix {n ℓ : ℕ} (α : Matrix (Fin n) (Fin ℓ) (ZMod 2)) :
    α.rank = 1 ↔ ∃ (u : Fin n → ZMod 2) (v : Fin ℓ → ZMod 2),
      u ≠ 0 ∧ v ≠ 0 ∧ α = rankOneMatrix u v := by
  classical
  constructor
  · intro h
    have hne_bot : LinearMap.range α.mulVecLin ≠ ⊥ := fun hbot ↦ by
      rw [← Matrix.finrank_range_mulVecLin, hbot, finrank_bot] at h
      omega
    obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hspan_eq : (ZMod 2 ∙ u) = LinearMap.range α.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
        (by rw [finrank_span_singleton hu0, Matrix.finrank_range_mulVecLin, h])
    let v : Fin ℓ → ZMod 2 := fun j ↦ if (fun i ↦ α i j) = 0 then 0 else 1
    have hcol : ∀ j : Fin ℓ, (fun i ↦ α i j) ∈ ZMod 2 ∙ u := fun j ↦ by
      rw [hspan_eq]
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hα : α = rankOneMatrix u v := by
      ext i j
      rw [rankOneMatrix_apply]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hcol j)
      have hcol_eq : (fun i ↦ α i j) = c • u := hc.symm
      rcases zmod2_eq_zero_or_one' c with rfl | rfl
      · have h0 : (fun i ↦ α i j) = 0 := by rw [zero_smul] at hcol_eq; exact hcol_eq
        simp [v, h0, congrFun h0 i]
      · have hu_eq : (fun i ↦ α i j) = u := by rw [one_smul] at hcol_eq; exact hcol_eq
        have hvj : v j = 1 := by simp [v, hu_eq, hu0]
        simp [hvj, congrFun hu_eq i]
    have hv0 : v ≠ 0 := fun hv ↦ by
      rw [hv, rankOneMatrix_zero_right] at hα
      rw [hα, Matrix.rank_zero] at h
      omega
    exact ⟨u, v, hu0, hv0, hα⟩
  · rintro ⟨u, v, hu, hv, rfl⟩; exact rank_rankOneMatrix_eq_one hu hv

/-- Uniqueness of the outer-product factorization $u \otimes v$ over $\mathbb{F}_2$ for nonzero
factors $u \neq 0$, $v \neq 0$. -/
theorem rankOneMatrix_injective {n ℓ : ℕ} :
    Function.Injective
      (fun p : {u : Fin n → ZMod 2 // u ≠ 0} × {v : Fin ℓ → ZMod 2 // v ≠ 0} ↦
        rankOneMatrix p.1.val p.2.val) := by
  rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ h
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu₁
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv₁
  have hu1 : u₁ i₀ = 1 := (zmod2_eq_zero_or_one' (u₁ i₀)).resolve_left hi₀
  have hv1 : v₁ j₀ = 1 := (zmod2_eq_zero_or_one' (v₁ j₀)).resolve_left hj₀
  have h1 : u₂ i₀ * v₂ j₀ = 1 := by
    simpa [hu1, hv1] using (congrFun (congrFun h i₀) j₀).symm
  have hu2 : u₂ i₀ = 1 := by
    rcases zmod2_eq_zero_or_one' (u₂ i₀) with h0 | h1' <;> [simp [h0] at h1; exact h1']
  have hv2 : v₂ j₀ = 1 := by
    rcases zmod2_eq_zero_or_one' (v₂ j₀) with h0 | h1' <;> [simp [h0] at h1; exact h1']
  exact Prod.ext
    (Subtype.ext (funext fun i ↦ by simpa [hv1, hv2] using congrFun (congrFun h i) j₀))
    (Subtype.ext (funext fun j ↦ by simpa [hu1, hu2] using congrFun (congrFun h i₀) j))

/-- Equivalence form of `BooleanFunction.rankOneMatrix_injective`. -/
theorem rankOneMatrix_eq_iff {n ℓ : ℕ} {u₁ u₂ : Fin n → ZMod 2} {v₁ v₂ : Fin ℓ → ZMod 2}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0) :
    rankOneMatrix u₁ v₁ = rankOneMatrix u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hinj := @rankOneMatrix_injective n ℓ ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ h
  exact ⟨congrArg (fun p ↦ p.1.val) hinj, congrArg (fun p ↦ p.2.val) hinj⟩

/-- Adjoint identity for right matrix multiplication in `BooleanFunction.matrixDotEquiv`:
$\langle u \otimes v, M B \rangle = \langle u \otimes (B v), M \rangle$. -/
theorem rankOneMatrix_dot_mul_right {n ℓ : ℕ} (u : Fin n → ZMod 2) (v : Fin ℓ → ZMod 2)
    (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) (B : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2)) :
    matrixDotEquiv n ℓ (rankOneMatrix u v) (M * B) =
      matrixDotEquiv n ℓ (rankOneMatrix u (B.mulVec v)) M := by
  simp only [matrixDotEquiv_apply, rankOneMatrix_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ j : Fin ℓ, u i * v j * ∑ k : Fin ℓ, M i k * B k j
      = ∑ j : Fin ℓ, ∑ k : Fin ℓ, u i * v j * (M i k * B k j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ k : Fin ℓ, ∑ j : Fin ℓ, u i * v j * (M i k * B k j) := Finset.sum_comm
    _ = ∑ k : Fin ℓ, u i * (∑ j : Fin ℓ, B k j * v j) * M i k :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bilinear factorization of the matrix pairing on rank-1 matrices:
$\langle u \otimes v, M \rangle = v \cdot (u^{\top} M)$. -/
lemma matrixDotEquiv_rankOneMatrix_eq_dotProduct {n ℓ : ℕ}
    (u : Fin n → ZMod 2) (v : Fin ℓ → ZMod 2) (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) :
    matrixDotEquiv n ℓ (rankOneMatrix u v) M =
      dotProduct v (fun j ↦ dotProduct u (fun i ↦ M i j)) := by
  simp only [matrixDotEquiv_apply, rankOneMatrix_apply, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Reindexing a sum over rank-1 matrices in $M_{n \times \ell}(\mathbb{F}_2)$ as a sum over
pairs of nonzero vectors $(u, v)$. -/
lemma sum_rankOne_eq_subtype {n ℓ : ℕ} (g : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) :
    (∑ α : Matrix (Fin n) (Fin ℓ) (ZMod 2), if α.rank = 1 then g α else 0) =
      ∑ p : {u : Fin n → ZMod 2 // u ≠ 0} × {v : Fin ℓ → ZMod 2 // v ≠ 0},
        g (rankOneMatrix p.1.val p.2.val) := by
  classical
  rw [← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun p _ ↦ rankOneMatrix p.1.val p.2.val)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rank_rankOneMatrix_eq_one p.1.property
        p.2.property⟩)
    (fun _ _ _ _ h ↦ rankOneMatrix_injective h)
    (fun α hα ↦ by
      obtain ⟨u, v, hu, hv, rfl⟩ :=
        (rank_eq_one_iff_exists_rankOneMatrix α).mp (Finset.mem_filter.mp hα).2
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

end MatrixDualAndRankOne

/-! ### 2. Expectation, Level-1 Projection, Basis Invariance, and Pseudorandomness -/

section BilinearDefsAndParseval

/-- Uniform expectation $\mathbb{E}_{M}[f(M)] = 2^{-n\ell} \sum_{M} f(M)$ on
$M_{n \times \ell}(\mathbb{F}_2)$. -/
def bilinExpect {n ℓ : ℕ} (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) : ℝ :=
  (Fintype.card (Matrix (Fin n) (Fin ℓ) (ZMod 2)) : ℝ)⁻¹ * ∑ M, f M

/-- Definitional expansion of `BooleanFunction.bilinExpect`. -/
lemma bilinExpect_def {n ℓ : ℕ} (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) :
    bilinExpect f =
      (Fintype.card (Matrix (Fin n) (Fin ℓ) (ZMod 2)) : ℝ)⁻¹ * ∑ M, f M := by rfl

/-- Expectation of the zero function is `0`. -/
@[simp, grind =]
lemma bilinExpect_zero {n ℓ : ℕ} :
    bilinExpect (0 : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) = 0 := by simp [bilinExpect_def]

/-- Expectation of a constant function equals that constant. -/
lemma bilinExpect_const {n ℓ : ℕ} (c : ℝ) :
    bilinExpect (fun _ : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ c) = c := by
  simp [bilinExpect_def, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- Additivity of `BooleanFunction.bilinExpect`. -/
lemma bilinExpect_add {n ℓ : ℕ} (f g : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) :
    bilinExpect (f + g) = bilinExpect f + bilinExpect g := by
  simp [bilinExpect_def, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of `BooleanFunction.bilinExpect`. -/
lemma bilinExpect_sub {n ℓ : ℕ} (f g : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) :
    bilinExpect (f - g) = bilinExpect f - bilinExpect g := by
  simp [bilinExpect_def, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `BooleanFunction.bilinExpect`. -/
lemma bilinExpect_smul {n ℓ : ℕ} (c : ℝ) (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) :
    bilinExpect (c • f) = c * bilinExpect f := by
  simp [bilinExpect_def, ← Finset.mul_sum, mul_left_comm]

/-- Negation pulls out of `BooleanFunction.bilinExpect`. -/
@[simp, grind =]
lemma bilinExpect_neg {n ℓ : ℕ} (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) :
    bilinExpect (-f) = -bilinExpect f := by
  simp [bilinExpect_def, Finset.sum_neg_distrib]

/-- Nonnegativity of `BooleanFunction.bilinExpect` for nonnegative functions. -/
lemma bilinExpect_nonneg {n ℓ : ℕ} {f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ}
    (hf : ∀ M, 0 ≤ f M) : 0 ≤ bilinExpect f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun M _ ↦ hf M)

/-- Monotonicity of `BooleanFunction.bilinExpect`. -/
lemma bilinExpect_mono {n ℓ : ℕ} {f g : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ}
    (hfg : ∀ M, f M ≤ g M) : bilinExpect f ≤ bilinExpect g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun M _ ↦ hfg M)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Upper bound `bilinExpect f ≤ 1` when `f ≤ 1` pointwise. -/
lemma bilinExpect_le_of_le_one {n ℓ : ℕ} {f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ}
    (hf : ∀ M, f M ≤ 1) : bilinExpect f ≤ 1 :=
  (bilinExpect_mono hf).trans_eq (bilinExpect_const 1)

/-- Expectation equals the zero-frequency Walsh–Fourier coefficient $\widehat{f}(0)$. -/
lemma bilinExpect_eq_walshFourier_zero {n ℓ : ℕ}
    (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) :
    bilinExpect f = walshFourier f 0 := by simp [bilinExpect_def, walshFourier_apply]

/-- Level-1 Walsh–Fourier projection $P_{=1} f$ onto rank-1 characters:
$(P_{=1} f)(M) = \sum_{\mathrm{rank}(\alpha) = 1} \widehat{f}(\alpha)\,\sigma(\langle \alpha, M
\rangle)$. -/
def bilinearLevelOneProj {n ℓ : ℕ} (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ)
    (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) : ℝ :=
  ∑ α : Matrix (Fin n) (Fin ℓ) (ZMod 2),
    if α.rank = 1 then
      walshFourier f (matrixDotEquiv n ℓ α) * zmod2Sign (matrixDotEquiv n ℓ α M)
    else 0

/-- Definitional expansion of `BooleanFunction.bilinearLevelOneProj`. -/
lemma bilinearLevelOneProj_def {n ℓ : ℕ} (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ)
    (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) :
    bilinearLevelOneProj f M =
      ∑ α : Matrix (Fin n) (Fin ℓ) (ZMod 2),
        if α.rank = 1 then
          walshFourier f (matrixDotEquiv n ℓ α) * zmod2Sign (matrixDotEquiv n ℓ α M)
        else 0 := by rfl

/-- The level-1 projection of the zero function vanishes. -/
@[simp, grind =]
lemma bilinearLevelOneProj_zero_left {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) :
    bilinearLevelOneProj (0 : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) M = 0 := by
  simp [bilinearLevelOneProj_def]

private lemma walshFourier_bilinearLevelOneProj {n ℓ : ℕ}
    (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ)
    (γ : Module.Dual (ZMod 2) (Matrix (Fin n) (Fin ℓ) (ZMod 2))) :
    walshFourier (bilinearLevelOneProj f) γ =
      if ((matrixDotEquiv n ℓ).symm γ).rank = 1 then walshFourier f γ else 0 := by
  classical
  rw [walshFourier_apply]
  simp_rw [bilinearLevelOneProj_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have heach : ∀ α : Matrix (Fin n) (Fin ℓ) (ZMod 2),
      (∑ M : Matrix (Fin n) (Fin ℓ) (ZMod 2),
        (Fintype.card (Matrix (Fin n) (Fin ℓ) (ZMod 2)) : ℝ)⁻¹ *
          ((if α.rank = 1 then
            walshFourier f (matrixDotEquiv n ℓ α) * zmod2Sign (matrixDotEquiv n ℓ α M)
            else 0) * zmod2Sign (γ M))) =
      if α = (matrixDotEquiv n ℓ).symm γ then
        if ((matrixDotEquiv n ℓ).symm γ).rank = 1 then walshFourier f γ else 0
      else 0 := fun α ↦ by
    by_cases hα : α = (matrixDotEquiv n ℓ).symm γ
    · subst hα
      have hdot : matrixDotEquiv n ℓ ((matrixDotEquiv n ℓ).symm γ) = γ :=
        (matrixDotEquiv n ℓ).apply_symm_apply γ
      by_cases hr : ((matrixDotEquiv n ℓ).symm γ).rank = 1
      · simp only [hr, ↓reduceIte, hdot, mul_assoc, zmod2Sign_mul_self, mul_one, ← Finset.mul_sum]
        simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
      · simp [hr]
    · have hne : matrixDotEquiv n ℓ α + γ ≠ 0 := fun h0 ↦ hα (by
        have h1 := eq_of_add_eq_zero_zmod2 h0
        rw [← (matrixDotEquiv n ℓ).symm_apply_apply α, h1])
      by_cases hr : α.rank = 1
      · simp only [hr, ↓reduceIte, mul_assoc, ← zmod2Sign_add, ← LinearMap.add_apply,
          ← Finset.mul_sum, sum_zmod2Sign_eq_zero_of_ne hne, mul_zero]
        simp [hα]
      · simp [hr, hα]
  simp_rw [heach]; simp

/-- Parseval identity for the level-1 projection `BooleanFunction.bilinearLevelOneProj`. -/
theorem bilinExpect_bilinearLevelOneProj_sq {n ℓ : ℕ}
    (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) :
    bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 2) =
      ∑ α : Matrix (Fin n) (Fin ℓ) (ZMod 2),
        if α.rank = 1 then (walshFourier f (matrixDotEquiv n ℓ α)) ^ 2 else 0 := by
  classical
  let _ := fintypeDualZMod2 (Matrix (Fin n) (Fin ℓ) (ZMod 2))
  rw [bilinExpect_def, ← sum_walshFourier_sq (bilinearLevelOneProj f),
    (Fintype.sum_equiv (matrixDotEquiv n ℓ).toEquiv _ (fun γ ↦
      (walshFourier (bilinearLevelOneProj f) γ) ^ 2) (fun _ ↦ rfl)).symm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  dsimp only [LinearEquiv.coe_toEquiv]
  rw [walshFourier_bilinearLevelOneProj, LinearEquiv.symm_apply_apply]
  split_ifs <;> simp

/-- Orthogonality of $f - P_{=1} f$ and $P_{=1} f$:
$\mathbb{E}[f \cdot P_{=1} f] = \mathbb{E}[(P_{=1} f)^2]$. -/
theorem bilinExpect_mul_bilinearLevelOneProj {n ℓ : ℕ}
    (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) :
    bilinExpect (fun M ↦ f M * bilinearLevelOneProj f M) =
      bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 2) := by
  classical
  let _ := fintypeDualZMod2 (Matrix (Fin n) (Fin ℓ) (ZMod 2))
  rw [bilinExpect_bilinearLevelOneProj_sq, bilinExpect_def,
    ← sum_walshFourier_mul_walshFourier f (bilinearLevelOneProj f),
    (Fintype.sum_equiv (matrixDotEquiv n ℓ).toEquiv _ (fun γ ↦
      walshFourier f γ * walshFourier (bilinearLevelOneProj f) γ) (fun _ ↦ rfl)).symm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  dsimp only [LinearEquiv.coe_toEquiv]
  rw [walshFourier_bilinearLevelOneProj, LinearEquiv.symm_apply_apply]
  split_ifs <;> simp [sq]

/-- Level-1 projection energy never exceeds total second moment:
$\mathbb{E}[(P_{=1} f)^2] \le \mathbb{E}[f^2]$. -/
theorem bilinExpect_bilinearLevelOneProj_sq_le {n ℓ : ℕ}
    (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) :
    bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 2) ≤ bilinExpect (fun M ↦ (f M) ^ 2) := by
  classical
  let _ := fintypeDualZMod2 (Matrix (Fin n) (Fin ℓ) (ZMod 2))
  rw [bilinExpect_bilinearLevelOneProj_sq, bilinExpect_def, ← sum_walshFourier_sq f,
    (Fintype.sum_equiv (matrixDotEquiv n ℓ).toEquiv _ (fun γ ↦
      (walshFourier f γ) ^ 2) (fun _ ↦ rfl)).symm]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- For a Boolean-valued function, level-1 energy never exceeds the expectation:
$\mathbb{E}[(P_{=1} f)^2] \le \mathbb{E}[f]$. -/
lemma bilinExpect_bilinearLevelOneProj_sq_le_expect {n ℓ : ℕ}
    {f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ} (hf : IsBooleanValued f) :
    bilinExpect (fun M ↦ (bilinearLevelOneProj f M) ^ 2) ≤ bilinExpect f := by
  refine (bilinExpect_bilinearLevelOneProj_sq_le f).trans_eq ?_
  simp only [bilinExpect_def]; congr 1
  exact Finset.sum_congr rfl fun M _ ↦ hf.sq_eq_self M

/-- A function $f \colon M_{n \times \ell}(\mathbb{F}_2) \to \mathbb{R}$ is *basis-invariant* if
$f(M B) = f(M)$ for all $M \in M_{n \times \ell}(\mathbb{F}_2)$ and
$B \in \mathrm{GL}_\ell(\mathbb{F}_2)$. -/
def IsBasisInvariant {n ℓ : ℕ} (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) : Prop :=
  ∀ (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) (B : Matrix.GeneralLinearGroup (Fin ℓ) (ZMod 2)),
    f (M * B.val) = f M

/-- Definitional expansion of `BooleanFunction.IsBasisInvariant`. -/
lemma isBasisInvariant_def {n ℓ : ℕ} (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) :
    IsBasisInvariant f =
      (∀ (M : Matrix (Fin n) (Fin ℓ) (ZMod 2))
        (B : Matrix.GeneralLinearGroup (Fin ℓ) (ZMod 2)), f (M * B.val) = f M) := by rfl

/-- Characterization of `BooleanFunction.IsBasisInvariant`. -/
@[simp, grind =]
lemma isBasisInvariant_iff {n ℓ : ℕ} {f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ} :
    IsBasisInvariant f ↔
      ∀ (M : Matrix (Fin n) (Fin ℓ) (ZMod 2))
        (B : Matrix.GeneralLinearGroup (Fin ℓ) (ZMod 2)), f (M * B.val) = f M := by rfl

private lemma exists_gl_mulVec_eq {ℓ : ℕ} {v₁ v₂ : Fin ℓ → ZMod 2}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    ∃ B : Matrix.GeneralLinearGroup (Fin ℓ) (ZMod 2), B.val.mulVec v₁ = v₂ := by
  classical
  have hs₁ : LinearIndepOn (ZMod 2) id ({v₁} : Set (Fin ℓ → ZMod 2)) :=
    LinearIndepOn.singleton hv₁
  have hs₂ : LinearIndepOn (ZMod 2) id ({v₂} : Set (Fin ℓ → ZMod 2)) :=
    LinearIndepOn.singleton hv₂
  let b₁ := Module.Basis.extend hs₁
  let b₂ := Module.Basis.extend hs₂
  let I₁ := hs₁.extend (Set.subset_univ _)
  let I₂ := hs₂.extend (Set.subset_univ _)
  let _ : Fintype I₁ := Fintype.ofFinite I₁
  let _ : Fintype I₂ := Fintype.ofFinite I₂
  let p₁ : I₁ := ⟨v₁, hs₁.subset_extend _ rfl⟩
  let p₂ : I₂ := ⟨v₂, hs₂.subset_extend _ rfl⟩
  have hcard : Fintype.card I₁ = Fintype.card I₂ := by
    rw [← Module.finrank_eq_card_basis b₁, ← Module.finrank_eq_card_basis b₂]
  let σ₀ := Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hcard] :
    Fintype.card {x : I₁ // x ≠ p₁} = Fintype.card {y : I₂ // y ≠ p₂})
  let σ : I₁ ≃ I₂ :=
    { toFun := fun x ↦ if hx : x = p₁ then p₂ else (σ₀ ⟨x, hx⟩).val
      invFun := fun y ↦ if hy : y = p₂ then p₁ else (σ₀.symm ⟨y, hy⟩).val
      left_inv := fun x ↦ by
        by_cases hx : x = p₁ <;> [simp [hx]; simp [hx, (σ₀ ⟨x, hx⟩).property]]
      right_inv := fun y ↦ by
        by_cases hy : y = p₂ <;> [simp [hy]; simp [hy, (σ₀.symm ⟨y, hy⟩).property]] }
  let e : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] (Fin ℓ → ZMod 2) := b₁.equiv b₂ σ
  let B := Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  refine ⟨B, ?_⟩
  change (Matrix.GeneralLinearGroup.toLin B : (Fin ℓ → ZMod 2) → (Fin ℓ → ZMod 2)) v₁ = v₂
  rw [MulEquiv.apply_symm_apply]
  change e ↑p₁ = ↑p₂
  rw [← Module.Basis.extend_apply_self hs₁ p₁, ← Module.Basis.extend_apply_self hs₂ p₂,
    Module.Basis.equiv_apply]
  congr 1; simp [σ]

/-- Basis invariance forces all rank-1 Walsh–Fourier coefficients with fixed left factor $u$ to
be independent of the nonzero right factor $v \neq 0$. -/
theorem walshFourier_rankOne_eq_of_isBasisInvariant {n ℓ : ℕ}
    {f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ} (hf : IsBasisInvariant f)
    (u : Fin n → ZMod 2) {v₁ v₂ : Fin ℓ → ZMod 2} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u v₁)) =
      walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u v₂)) := by
  obtain ⟨B, hB⟩ := exists_gl_mulVec_eq hv₁ hv₂
  let eqv : Matrix (Fin n) (Fin ℓ) (ZMod 2) ≃ Matrix (Fin n) (Fin ℓ) (ZMod 2) :=
    { toFun := fun M ↦ M * B.val, invFun := fun M ↦ M * (B⁻¹).val
      left_inv := fun M ↦ by
        dsimp only
        rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      right_inv := fun M ↦ by
        dsimp only
        rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one] }
  rw [← hB, walshFourier_apply, walshFourier_apply]
  congr 1
  rw [← Fintype.sum_equiv eqv (fun M ↦
    f (M * B.val) * zmod2Sign (matrixDotEquiv n ℓ (rankOneMatrix u v₁) (M * B.val))) _
    (fun _ ↦ rfl)]
  exact Finset.sum_congr rfl fun M _ ↦ by rw [hf M B, rankOneMatrix_dot_mul_right]

/-- A function $f \colon M_{n \times \ell}(\mathbb{F}_2) \to \mathbb{R}$ is
*$(1, \eta)$-pseudorandom* if its indicator fraction $\{M : f(M) = 1\}$ is at most $\eta$ on
every single-column affine slice $\{M : \mathrm{col}_{j_0}(M) = x\}$ and on every
column-in-hyperplane subcode $\{M : \forall j, \mathrm{col}_j(M) \in W\}$ with
$\dim_{\mathbb{F}_2}(W) + 1 = n$. -/
def IsLevelOnePseudorandom {n ℓ : ℕ} (η : ℝ)
    (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) : Prop :=
  (∀ (j₀ : Fin ℓ) (x : Fin n → ZMod 2),
    ((Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
      (∀ i, M i j₀ = x i) ∧ f M = 1).card : ℝ) /
    ((Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
      ∀ i, M i j₀ = x i).card : ℝ) ≤ η) ∧
  (∀ W : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) W + 1 = n →
    ((@Finset.filter (Matrix (Fin n) (Fin ℓ) (ZMod 2))
      (fun M ↦ (∀ j, (fun i ↦ M i j) ∈ W) ∧ f M = 1)
      (Classical.decPred _) Finset.univ).card : ℝ) /
    ((@Finset.filter (Matrix (Fin n) (Fin ℓ) (ZMod 2))
      (fun M ↦ ∀ j, (fun i ↦ M i j) ∈ W)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤ η)

/-- Definitional expansion of `BooleanFunction.IsLevelOnePseudorandom`. -/
lemma isLevelOnePseudorandom_def {n ℓ : ℕ} (η : ℝ)
    (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) :
    IsLevelOnePseudorandom η f =
      ((∀ (j₀ : Fin ℓ) (x : Fin n → ZMod 2),
        ((Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
          (∀ i, M i j₀ = x i) ∧ f M = 1).card : ℝ) /
        ((Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
          ∀ i, M i j₀ = x i).card : ℝ) ≤ η) ∧
      (∀ W : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) W + 1 = n →
        ((@Finset.filter (Matrix (Fin n) (Fin ℓ) (ZMod 2))
          (fun M ↦ (∀ j, (fun i ↦ M i j) ∈ W) ∧ f M = 1)
          (Classical.decPred _) Finset.univ).card : ℝ) /
        ((@Finset.filter (Matrix (Fin n) (Fin ℓ) (ZMod 2))
          (fun M ↦ ∀ j, (fun i ↦ M i j) ∈ W)
          (Classical.decPred _) Finset.univ).card : ℝ) ≤ η)) := by rfl

/-- Characterization of `BooleanFunction.IsLevelOnePseudorandom`. -/
@[simp, grind =]
lemma isLevelOnePseudorandom_iff {n ℓ : ℕ} {η : ℝ}
    {f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ} :
    IsLevelOnePseudorandom η f ↔
      (∀ (j₀ : Fin ℓ) (x : Fin n → ZMod 2),
        ((Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
          (∀ i, M i j₀ = x i) ∧ f M = 1).card : ℝ) /
        ((Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
          ∀ i, M i j₀ = x i).card : ℝ) ≤ η) ∧
      (∀ W : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) W + 1 = n →
        ((@Finset.filter (Matrix (Fin n) (Fin ℓ) (ZMod 2))
          (fun M ↦ (∀ j, (fun i ↦ M i j) ∈ W) ∧ f M = 1)
          (Classical.decPred _) Finset.univ).card : ℝ) /
        ((@Finset.filter (Matrix (Fin n) (Fin ℓ) (ZMod 2))
          (fun M ↦ ∀ j, (fun i ↦ M i j) ∈ W)
          (Classical.decPred _) Finset.univ).card : ℝ) ≤ η) := by rfl

end BilinearDefsAndParseval

/-! ### 3. Column Margins, Hyperplane Bound, and Fourth-Moment Column-Margin Bound -/

section BilinearColumnAndHyperplane

private lemma sum_filter_eq_card_of_isBooleanValued {n ℓ : ℕ}
    {f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ} (hf : IsBooleanValued f)
    (p : Matrix (Fin n) (Fin ℓ) (ZMod 2) → Prop) [DecidablePred p]
    [DecidablePred fun M ↦ p M ∧ f M = 1] :
    (∑ M ∈ Finset.univ.filter p, f M) =
      ((Finset.univ.filter fun M ↦ p M ∧ f M = 1).card : ℝ) := by
  classical
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hp : p M <;> by_cases hf1 : f M = 1 <;> simp [hp, hf1, (hf M).resolve_right]

private def colSplitEquiv (n ℓ : ℕ) (j₀ : Fin ℓ) :
    Matrix (Fin n) (Fin ℓ) (ZMod 2) ≃
      (Fin n → ZMod 2) × (Fin n → {j : Fin ℓ // j ≠ j₀} → ZMod 2) where
  toFun M := (fun i ↦ M i j₀, fun i j ↦ M i j.val)
  invFun p i j := if h : j = j₀ then p.1 i else p.2 i ⟨j, h⟩
  left_inv M := by ext i j; by_cases h : j = j₀ <;> simp [h]
  right_inv p := Prod.ext (by ext i; simp) (by ext i j; simp [j.property])

private def colFilter {n ℓ : ℕ} (j₀ : Fin ℓ) (x : Fin n → ZMod 2) :
    Finset (Matrix (Fin n) (Fin ℓ) (ZMod 2)) :=
  Finset.univ.filter fun M ↦ ∀ i, M i j₀ = x i

private def colMargin {n ℓ : ℕ} (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ)
    (j₀ : Fin ℓ) (x : Fin n → ZMod 2) : ℝ :=
  ((colFilter j₀ x).card : ℝ)⁻¹ * ∑ M ∈ colFilter j₀ x, f M

private lemma card_colFilter {n ℓ : ℕ} (j₀ : Fin ℓ) (x : Fin n → ZMod 2) :
    (colFilter j₀ x).card = Fintype.card (Fin n → {j : Fin ℓ // j ≠ j₀} → ZMod 2) := by
  classical
  rw [colFilter, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun M i j ↦ (M.val : Matrix (Fin n) (Fin ℓ) (ZMod 2)) i j.val
      invFun := fun y ↦ ⟨Matrix.of fun i j ↦ if h : j = j₀ then x i else y i ⟨j, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by simp⟩⟩
      left_inv := fun M ↦ Subtype.ext (Matrix.ext fun i j ↦ by
        have hM : ∀ k, M.val k j₀ = x k := (Finset.mem_filter.mp M.property).2
        by_cases h : j = j₀
        · subst h; simp [hM i]
        · simp [h])
      right_inv := fun y ↦ by ext i j; simp [j.property] }

private lemma card_matrix_eq_card_fin_mul_colFilter {n ℓ : ℕ} (j₀ : Fin ℓ)
    (x : Fin n → ZMod 2) :
    Fintype.card (Matrix (Fin n) (Fin ℓ) (ZMod 2)) =
      Fintype.card (Fin n → ZMod 2) * (colFilter j₀ x).card := by
  rw [Fintype.card_congr (colSplitEquiv n ℓ j₀), Fintype.card_prod, card_colFilter]

private lemma sum_colMargin_eq {n ℓ : ℕ} (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ)
    (j₀ : Fin ℓ) :
    (Fintype.card (Fin n → ZMod 2) : ℝ)⁻¹ * ∑ x : Fin n → ZMod 2, colMargin f j₀ x =
      bilinExpect f := by
  classical
  have hconst : ∀ x : Fin n → ZMod 2, (colFilter j₀ x).card = (colFilter j₀ 0).card := fun x ↦ by
    rw [card_colFilter, card_colFilter]
  have hsplit : ∑ x : Fin n → ZMod 2, ∑ M ∈ colFilter j₀ x, f M =
      ∑ M : Matrix (Fin n) (Fin ℓ) (ZMod 2), f M := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Matrix (Fin n) (Fin ℓ) (ZMod 2)))
      (fun M i ↦ M i j₀) f]
    exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr (by ext M; simp [colFilter, funext_iff]) fun _ _ ↦ rfl
  simp_rw [colMargin, hconst]
  rw [← Finset.mul_sum, hsplit, bilinExpect_def, card_matrix_eq_card_fin_mul_colFilter j₀ 0]
  push_cast; rw [mul_inv, mul_assoc]

/-- When $\ell \ge 1$, $(1, \eta)$-pseudorandomness of a Boolean function forces
$\mathbb{E}[f] \le \eta$. -/
theorem bilinExpect_le_of_isLevelOnePseudorandom {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {η : ℝ}
    {f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ} (hf_bool : IsBooleanValued f)
    (hf_pr : IsLevelOnePseudorandom η f) : bilinExpect f ≤ η := by
  let j₀ : Fin ℓ := ⟨0, hℓ⟩
  rw [← sum_colMargin_eq f j₀]
  have hpos : (0 : ℝ) < Fintype.card (Fin n → ZMod 2) := Nat.cast_pos.mpr Fintype.card_pos
  have hm : ∀ x : Fin n → ZMod 2, colMargin f j₀ x ≤ η := fun x ↦ by
    rw [colMargin, colFilter, sum_filter_eq_card_of_isBooleanValued hf_bool, inv_mul_eq_div]
    exact hf_pr.1 j₀ x
  calc (Fintype.card (Fin n → ZMod 2) : ℝ)⁻¹ * ∑ x : Fin n → ZMod 2, colMargin f j₀ x
      ≤ (Fintype.card (Fin n → ZMod 2) : ℝ)⁻¹ * ∑ _x : Fin n → ZMod 2, η :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hm x) (inv_nonneg.mpr hpos.le)
    _ = η := by simp

private lemma walshFourier_colMargin {n ℓ : ℕ}
    (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) (j₀ : Fin ℓ) (u : Fin n → ZMod 2) :
    walshFourier (colMargin f j₀) (dotProductDualEquiv n u) =
      walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u (Pi.single j₀ 1))) := by
  classical
  have hconst : ∀ x : Fin n → ZMod 2, (colFilter j₀ x).card = (colFilter j₀ 0).card := fun x ↦ by
    rw [card_colFilter, card_colFilter]
  have hdot : ∀ (x : Fin n → ZMod 2) (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)),
      M ∈ colFilter j₀ x →
      matrixDotEquiv n ℓ (rankOneMatrix u (Pi.single j₀ 1)) M = dotProductDualEquiv n u x := by
    intro x M hM
    rw [matrixDotEquiv_rankOneMatrix_eq_dotProduct, dotProductDualEquiv_apply]
    simp only [dotProduct]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ (h (Finset.mem_univ j₀)).elim), Pi.single_eq_same, one_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(Finset.mem_filter.mp hM).2 i]
  rw [walshFourier_apply, walshFourier_apply]
  have hterm : ∀ x : Fin n → ZMod 2,
      colMargin f j₀ x * zmod2Sign (dotProductDualEquiv n u x) =
        ((colFilter j₀ 0).card : ℝ)⁻¹ *
          ((∑ M ∈ colFilter j₀ x, f M) * zmod2Sign (dotProductDualEquiv n u x)) := fun x ↦ by
    rw [colMargin, hconst, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum]
  have hcard_inv : (Fintype.card (Fin n → ZMod 2) : ℝ)⁻¹ *
      ((colFilter (n := n) j₀ 0).card : ℝ)⁻¹ =
      (Fintype.card (Matrix (Fin n) (Fin ℓ) (ZMod 2)) : ℝ)⁻¹ := by
    rw [card_matrix_eq_card_fin_mul_colFilter j₀ 0]
    push_cast
    rw [mul_inv, mul_comm]
  rw [← mul_assoc, hcard_inv]
  congr 1
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Matrix (Fin n) (Fin ℓ) (ZMod 2)))
    (fun M i ↦ M i j₀) (fun M ↦ f M * zmod2Sign (matrixDotEquiv n ℓ
      (rankOneMatrix u (Pi.single j₀ 1)) M))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_mul]
  have hfib : (Finset.univ.filter fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦
      (fun i ↦ M i j₀) = x) = colFilter j₀ x := by ext M; simp [colFilter, funext_iff]
  rw [hfib]
  exact Finset.sum_congr rfl fun M hM ↦ by rw [hdot x M hM]

private lemma sum_zmod2Sign_dot_col_eq {n ℓ : ℕ} (u : Fin n → ZMod 2)
    (M : Matrix (Fin n) (Fin ℓ) (ZMod 2)) :
    ∑ v : Fin ℓ → ZMod 2, zmod2Sign (matrixDotEquiv n ℓ (rankOneMatrix u v) M) =
      @ite ℝ (∀ j, (fun i ↦ M i j) ∈ LinearMap.ker (dotProductDualEquiv n u))
        (Classical.propDecidable _) (Fintype.card (Fin ℓ → ZMod 2) : ℝ) 0 := by
  classical
  let c : Fin ℓ → ZMod 2 := fun j ↦ dotProduct u (fun i ↦ M i j)
  have hmem : (∀ j, (fun i ↦ M i j) ∈ LinearMap.ker (dotProductDualEquiv n u)) ↔ c = 0 := by
    simp only [LinearMap.mem_ker, dotProductDualEquiv_apply, funext_iff, Pi.zero_apply, c]
  have hdot : ∀ v : Fin ℓ → ZMod 2,
      matrixDotEquiv n ℓ (rankOneMatrix u v) M = dotProductDualEquiv ℓ c v := fun v ↦ by
    rw [matrixDotEquiv_rankOneMatrix_eq_dotProduct, dotProductDualEquiv_apply, dotProduct_comm]
  simp_rw [hdot]
  by_cases hc : c = 0
  · have hmem' := hmem.mpr hc; rw [hc]; simp [hmem']
  · have hne : ¬∀ j, (fun i ↦ M i j) ∈ LinearMap.ker (dotProductDualEquiv n u) := mt hmem.mp hc
    simp only [hne, ↓reduceIte]
    exact sum_zmod2Sign_eq_zero_of_ne
      (by simpa using (dotProductDualEquiv ℓ).map_ne_zero_iff.mpr hc)

private def hyperFilter {n ℓ : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Finset (Matrix (Fin n) (Fin ℓ) (ZMod 2)) :=
  @Finset.filter (Matrix (Fin n) (Fin ℓ) (ZMod 2))
    (fun M ↦ ∀ j, (fun i ↦ M i j) ∈ W) (fun _ ↦ Classical.propDecidable _) Finset.univ

private lemma mem_hyperFilter {n ℓ : ℕ} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {M : Matrix (Fin n) (Fin ℓ) (ZMod 2)} :
    M ∈ hyperFilter (ℓ := ℓ) W ↔ ∀ j, (fun i ↦ M i j) ∈ W := by
  unfold hyperFilter
  rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)]
  exact and_iff_right (Finset.mem_univ M)

private lemma card_hyperFilter {n ℓ : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hW : Module.finrank (ZMod 2) W + 1 = n) :
    (hyperFilter (ℓ := ℓ) W).card = 2 ^ ((n - 1) * ℓ) := by
  classical
  let eqv : ↥(hyperFilter (ℓ := ℓ) W) ≃ (Fin ℓ → W) :=
    { toFun := fun M j ↦ ⟨fun i ↦ M.val i j, mem_hyperFilter.mp M.property j⟩
      invFun := fun p ↦ ⟨Matrix.of fun i j ↦ (p j).val i,
        mem_hyperFilter.mpr fun j ↦ (p j).property⟩
      left_inv := fun _ ↦ Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
      right_inv := fun _ ↦ rfl }
  have hdim : Module.finrank (ZMod 2) W = n - 1 := by omega
  rw [← Fintype.card_coe, Fintype.card_congr eqv, Fintype.card_fun, card_eq_two_pow_finrank,
    Fintype.card_fin, ← pow_mul, hdim]

private lemma card_matrix_eq_two_pow_mul_hyperFilter {n ℓ : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (hW : Module.finrank (ZMod 2) W + 1 = n) :
    Fintype.card (Matrix (Fin n) (Fin ℓ) (ZMod 2)) =
      2 ^ ℓ * (hyperFilter (ℓ := ℓ) W).card := by
  rw [card_matrix_zmod2, card_hyperFilter W hW, ← pow_add]
  congr 1; have hn : 1 ≤ n := by omega
  calc n * ℓ = (n - 1 + 1) * ℓ := by congr 1; omega
    _ = ℓ + (n - 1) * ℓ := by ring

private lemma sum_walshFourier_rankOne_col_eq_hyperplane {n ℓ : ℕ}
    (f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ) (u : Fin n → ZMod 2) :
    ∑ v : Fin ℓ → ZMod 2, walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u v)) =
      (2 : ℝ) ^ ℓ *
        bilinExpect (fun M ↦
          @ite ℝ (∀ j, (fun i ↦ M i j) ∈ LinearMap.ker (dotProductDualEquiv n u))
            (Classical.propDecidable _) (f M) 0) := by
  simp_rw [walshFourier_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_zmod2Sign_dot_col_eq, card_fin_fun_zmod2]
  rw [bilinExpect_def, mul_left_comm]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun M _ ↦ by split_ifs <;> push_cast <;> ring

/-- Hyperplane bound on level-1 Walsh–Fourier coefficients: for any $(1, \eta)$-pseudorandom
basis-invariant Boolean function ($0 \le \eta$) and any nonzero $u$, $v$,
$(2^\ell - 1)\,|\widehat{f}(u \otimes v)| \le \eta$. -/
theorem mul_abs_walshFourier_rankOne_le_of_isLevelOnePseudorandom {n ℓ : ℕ} {η : ℝ}
    (_hη : 0 ≤ η) {f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ}
    (hf_bool : IsBooleanValued f) (hf_inv : IsBasisInvariant f)
    (hf_pr : IsLevelOnePseudorandom η f) {u : Fin n → ZMod 2} (hu : u ≠ 0)
    {v : Fin ℓ → ZMod 2} (hv : v ≠ 0) :
    ((2 : ℝ) ^ ℓ - 1) * |walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u v))| ≤ η := by
  classical
  have hℓ : 1 ≤ ℓ := by
    by_contra h0; have hℓ0 : ℓ = 0 := by omega
    subst hℓ0; exact hv (Subsingleton.elim v 0)
  let W := LinearMap.ker (dotProductDualEquiv n u)
  have hφ : dotProductDualEquiv n u ≠ 0 := (dotProductDualEquiv n).map_ne_zero_iff.mpr hu
  have hW : Module.finrank (ZMod 2) W + 1 = n := by
    simpa using Module.Dual.finrank_ker_add_one_of_ne_zero hφ
  let a := walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u v))
  have hsplit : ∑ w : Fin ℓ → ZMod 2, walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u w)) =
      bilinExpect f + ((2 : ℝ) ^ ℓ - 1) * a := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin ℓ → ZMod 2))]
    have h0 : walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u 0)) = bilinExpect f := by
      simp [bilinExpect_eq_walshFourier_zero]
    have hrest : ∑ w ∈ Finset.univ.erase (0 : Fin ℓ → ZMod 2),
        walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u w)) = ((2 : ℝ) ^ ℓ - 1) * a := by
      have hconst : ∀ w ∈ Finset.univ.erase (0 : Fin ℓ → ZMod 2),
          walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u w)) = a := fun w hw ↦
        walshFourier_rankOne_eq_of_isBasisInvariant hf_inv u (Finset.mem_erase.mp hw).1 hv
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_fin_fun_zmod2,
        nsmul_eq_mul, Nat.cast_sub (Nat.one_le_pow ℓ 2 (by norm_num))]
      simp
    rw [h0, hrest]
  have hid := sum_walshFourier_rankOne_col_eq_hyperplane f u
  rw [hsplit] at hid
  let term := bilinExpect (fun M ↦
    @ite ℝ (∀ j, (fun i ↦ M i j) ∈ W) (Classical.propDecidable _) (f M) 0)
  have hRHS_nn : 0 ≤ term := bilinExpect_nonneg fun M ↦ by
    by_cases hM : ∀ j, (fun i ↦ M i j) ∈ W <;> simp [hM, hf_bool.nonneg M]
  have hRHS_le : (2 : ℝ) ^ ℓ * term ≤ η := by
    have hterm : term = (Fintype.card (Matrix (Fin n) (Fin ℓ) (ZMod 2)) : ℝ)⁻¹ *
        ∑ M ∈ hyperFilter (ℓ := ℓ) W, f M := by
      dsimp only [term]; rw [bilinExpect_def]; congr 1; rw [hyperFilter, Finset.sum_filter]
    rw [hterm, card_matrix_eq_two_pow_mul_hyperFilter W hW,
      show ∑ M ∈ hyperFilter (ℓ := ℓ) W, f M =
        ((@Finset.filter (Matrix (Fin n) (Fin ℓ) (ZMod 2))
          (fun M ↦ (∀ j, (fun i ↦ M i j) ∈ W) ∧ f M = 1)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) by
        simpa [hyperFilter] using @sum_filter_eq_card_of_isBooleanValued n ℓ f hf_bool
          (fun M : Matrix (Fin n) (Fin ℓ) (ZMod 2) ↦ ∀ j, (fun i ↦ M i j) ∈ W)
          (fun _ ↦ Classical.propDecidable _) (fun _ ↦ Classical.propDecidable _)]
    have hpos2 : (2 : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (by norm_num)
    push_cast
    rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos2, one_mul, inv_mul_eq_div]
    exact hf_pr.2 W hW
  have hE_nn : 0 ≤ bilinExpect f := bilinExpect_nonneg hf_bool.nonneg
  have hE_le : bilinExpect f ≤ η := bilinExpect_le_of_isLevelOnePseudorandom hℓ hf_bool hf_pr
  have h0_le : 0 ≤ (2 : ℝ) ^ ℓ * term := mul_nonneg (by positivity) hRHS_nn
  have hpow_ge : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num); linarith
  rw [← abs_of_nonneg hpow_ge, ← abs_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Fourth-moment bound for the rank-1 Walsh–Fourier coefficients along a single standard basis
column vector `Pi.single j₀ 1`: for any $(1, \eta)$-pseudorandom Boolean function on
$M_{n \times \ell}(\mathbb{F}_2)$, the $4$-tuple additive energy at column $j_0$ is bounded by
$\eta^2$ times the $L^2$ energy. -/
theorem bilinear_rankOne_col_fourth_moment_le {n ℓ : ℕ} {η : ℝ}
    {f : Matrix (Fin n) (Fin ℓ) (ZMod 2) → ℝ}
    (hf_bool : IsBooleanValued f) (hf_pr : IsLevelOnePseudorandom η f) (j₀ : Fin ℓ) :
    (∑ u : Fin 4 → {u : Fin n → ZMod 2 // u ≠ 0},
      if (u 0).val + (u 1).val + (u 2).val + (u 3).val = 0 then
        ∏ k : Fin 4,
          walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix (u k).val (Pi.single j₀ 1)))
      else 0) ≤
      η ^ 2 * ∑ u : {u : Fin n → ZMod 2 // u ≠ 0},
        (walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u.val (Pi.single j₀ 1)))) ^ 2 := by
  classical
  have hℓ : 1 ≤ ℓ := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt)
  let v₀ : Fin ℓ → ZMod 2 := Pi.single j₀ 1
  let a : (Fin n → ZMod 2) → ℝ :=
    fun u ↦ walshFourier f (matrixDotEquiv n ℓ (rankOneMatrix u v₀))
  let g : (Fin n → ZMod 2) → ℝ := fun x ↦ colMargin f j₀ x - bilinExpect f
  have hwf : ∀ u : Fin n → ZMod 2,
      walshFourier g (dotProductDualEquiv n u) = if u = 0 then 0 else a u := fun u ↦ by
    change walshFourier (colMargin f j₀ - fun _ ↦ bilinExpect f) (dotProductDualEquiv n u) = _
    rw [walshFourier_sub, walshFourier_colMargin]
    by_cases hu : u = 0
    · subst hu
      rw [show dotProductDualEquiv n 0 = 0 from map_zero _, walshFourier_const_zero]
      simp [bilinExpect_eq_walshFourier_zero]
    · have hne : dotProductDualEquiv n u ≠ 0 :=
        (LinearEquiv.map_ne_zero_iff (dotProductDualEquiv n)).mpr hu
      rw [walshFourier_const_of_ne _ hne, sub_zero]
      dsimp only [a, v₀]; simp [hu]
  have hg_inv : ∀ x : Fin n → ZMod 2,
      g x = ∑ u : {u : Fin n → ZMod 2 // u ≠ 0},
        a u.val * zmod2Sign (dotProductDualEquiv n u.val x) := fun x ↦ by
    let _ := fintypeDualZMod2 (Fin n → ZMod 2)
    have hg0 : walshFourier g (dotProductDualEquiv n 0) *
        zmod2Sign (dotProductDualEquiv n 0 x) = 0 := by rw [hwf 0]; simp
    rw [← sum_walshFourier_mul_zmod2Sign g x,
      (Fintype.sum_equiv (dotProductDualEquiv n).toEquiv _ (fun γ ↦
        walshFourier g γ * zmod2Sign (γ x)) (fun _ ↦ rfl)).symm]
    dsimp only [LinearEquiv.coe_toEquiv]
    rw [← sum_ne_zero_subtype (fun u ↦ walshFourier g (dotProductDualEquiv n u) *
      zmod2Sign (dotProductDualEquiv n u x)) hg0]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [hwf, u.property]
  have hpi : (Fintype.piFinset fun _ : Fin 4 ↦
      (Finset.univ : Finset {u : Fin n → ZMod 2 // u ≠ 0})) = Finset.univ := by ext p; simp
  have hpow4 : ∀ x : Fin n → ZMod 2,
      (g x) ^ 4 = ∑ u : Fin 4 → {u : Fin n → ZMod 2 // u ≠ 0}, (∏ k : Fin 4, a (u k).val) *
        zmod2Sign (dotProductDualEquiv n ((u 0).val + (u 1).val + (u 2).val + (u 3).val) x) :=
    fun x ↦ by
      rw [hg_inv x, Finset.sum_pow', hpi]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      simp only [Fin.prod_univ_four, map_add, LinearMap.add_apply, zmod2Sign_add]
  have hmoment : ∑ u : Fin 4 → {u : Fin n → ZMod 2 // u ≠ 0},
      (if (u 0).val + (u 1).val + (u 2).val + (u 3).val = 0 then ∏ k : Fin 4, a (u k).val else 0) =
      (Fintype.card (Fin n → ZMod 2) : ℝ)⁻¹ * ∑ x : Fin n → ZMod 2, (g x) ^ 4 := by
    simp_rw [hpow4]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hprod_mul : (Fintype.card (Fin n → ZMod 2) : ℝ)⁻¹ *
        ∑ x : Fin n → ZMod 2, (∏ k : Fin 4, a (u k).val) *
          zmod2Sign (dotProductDualEquiv n ((u 0).val + (u 1).val + (u 2).val + (u 3).val) x) =
        (∏ k : Fin 4, a (u k).val) * ((Fintype.card (Fin n → ZMod 2) : ℝ)⁻¹ *
          ∑ x : Fin n → ZMod 2,
            zmod2Sign (dotProductDualEquiv n ((u 0).val + (u 1).val + (u 2).val +
                (u 3).val) x)) := by
      rw [← Finset.mul_sum, mul_left_comm]
    rw [hprod_mul]
    by_cases h0 : (u 0).val + (u 1).val + (u 2).val + (u 3).val = 0
    · rw [h0, map_zero]
      simp
    · have hne : dotProductDualEquiv n ((u 0).val + (u 1).val + (u 2).val + (u 3).val) ≠ 0 :=
        (LinearEquiv.map_ne_zero_iff (dotProductDualEquiv n)).mpr h0
      have hsum : ∑ x : Fin n → ZMod 2,
          zmod2Sign (dotProductDualEquiv n ((u 0).val + (u 1).val + (u 2).val + (u 3).val) x) = 0 :=
        sum_zmod2Sign_eq_zero_of_ne hne
      rw [hsum]
      simp [h0]
  have h2nd : (Fintype.card (Fin n → ZMod 2) : ℝ)⁻¹ * ∑ x : Fin n → ZMod 2, (g x) ^ 2 =
      ∑ u : {u : Fin n → ZMod 2 // u ≠ 0}, (a u.val) ^ 2 := by
    let _ := fintypeDualZMod2 (Fin n → ZMod 2)
    have h0 : (walshFourier g (dotProductDualEquiv n 0)) ^ 2 = 0 := by
      rw [hwf 0]; simp
    rw [← sum_walshFourier_sq g, (Fintype.sum_equiv (dotProductDualEquiv n).toEquiv _ (fun γ ↦
        (walshFourier g γ) ^ 2) (fun _ ↦ rfl)).symm]
    dsimp only [LinearEquiv.coe_toEquiv]
    rw [← sum_ne_zero_subtype (fun u ↦ (walshFourier g (dotProductDualEquiv n u)) ^ 2) h0]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [hwf, u.property]
  change (∑ u : Fin 4 → {u : Fin n → ZMod 2 // u ≠ 0},
      if (u 0).val + (u 1).val + (u 2).val + (u 3).val = 0 then ∏ k : Fin 4, a (u k).val else 0) ≤
    η ^ 2 * ∑ u : {u : Fin n → ZMod 2 // u ≠ 0}, (a u.val) ^ 2
  rw [hmoment, ← h2nd, ← mul_assoc, mul_comm (η ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
  have h1 : 0 ≤ colMargin f j₀ x :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun M _ ↦ hf_bool.nonneg M)
  have h2 : colMargin f j₀ x ≤ η := by
    rw [colMargin, colFilter, sum_filter_eq_card_of_isBooleanValued hf_bool, inv_mul_eq_div]
    exact hf_pr.1 j₀ x
  have h3 : 0 ≤ bilinExpect f := bilinExpect_nonneg hf_bool.nonneg
  have h4 : bilinExpect f ≤ η := bilinExpect_le_of_isLevelOnePseudorandom hℓ hf_bool hf_pr
  have hsq_le : (g x) ^ 2 ≤ η ^ 2 := by
    rw [← sq_abs (g x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
  calc (g x) ^ 4 = (g x) ^ 2 * (g x) ^ 2 := by ring
    _ ≤ η ^ 2 * (g x) ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)

end BilinearColumnAndHyperplane

end BooleanFunction
