module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Full Block S-Procedure and Compact Finsler Lemma

This module establishes the finite-dimensional Full Block S-Procedure (Scherer 1999, 2001) and its
underlying compact Finsler elimination lemma over `ℝ`, proved constructively under standard Lean
axioms without Hahn–Banach separation.

## Main declarations

- `RobustControl.exists_finsler_compact`: compact Finsler lemma for continuous functions on a
  compact topological space.
- `RobustControl.fullBlockSProcedure_sufficiency`: sufficiency of a symmetric block multiplier
  `(Q, S, R)` for strict quadratic negativity on a linear fractional subspace family.
- `RobustControl.fullBlockSProcedure_necessity`: necessity of a symmetric block multiplier
  `(Q, S, R)` for a nonempty compact uncertainty set `Hset`, proved via kernel–orthogonal
  decomposition, Schur complement elimination, pseudoinverse projector construction, and the
  compact Finsler lemma.
- `RobustControl.fullBlockSProcedure`: equivalence between constrained strict quadratic
  negativity and feasibility of the symmetric full-block multiplier linear matrix inequality.
- `RobustControl.fullBlockSProcedure_empty_sharpness`,
  `RobustControl.fullBlockSProcedure_noncompact_sharpness`: sharpness counterexamples showing that
  both nonemptiness and compactness of `Hset` are essential.

## References

- C. W. Scherer (1999), *A full block S-procedure with applications*, in *Advances in Linear
  Matrix Inequality Methods in Control*, SIAM, pp. 187–207.
- C. W. Scherer (2001), *LPV control and full block multipliers*, *Automatica* 37(3), 361–375.
* Andrej Jokić, Ivica Nakić, *On Structured Lyapunov Functions and Dissipativity in
  Interconnected LTI Systems*, arXiv:1905.05854 (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix RealInnerProductSpace

namespace RobustControl

/-! ## Section 1: Compact Finsler Lemma -/

section CompactFinsler

private lemma isCompact_sep_of_continuousOn {K : Type*} [TopologicalSpace K] {S : Set K}
    (hS : IsCompact S) {φ : K → ℝ} (hφ : ContinuousOn φ S) {C : Set ℝ} (hC : IsClosed C) :
    IsCompact {x ∈ S | φ x ∈ C} := by
  have hT : IsCompact ((S.domRestrict φ) ⁻¹' C) :=
    (isCompact_iff_isCompact_univ.mp hS).of_isClosed_subset
      (hC.preimage (continuousOn_iff_continuous_domRestrict.mp hφ)) (Set.subset_univ _)
  have heq : Subtype.val '' ((S.domRestrict φ) ⁻¹' C) = {x ∈ S | φ x ∈ C} := by
    ext x
    simp [and_comm]
  rw [← heq]
  exact hT.image continuous_subtypeVal

/-- **Compact Finsler Lemma**: if `f`, `g`, `h` are continuous on a compact set `S`, with
`g ≥ 0` and `h ≥ 0` on `S`, and `f > 0` wherever `g = 0` on `S`, then there exist `ε > 0` and
`γ ≥ 0` such that `f x - ε * h x + γ * g x ≥ 0` for all `x ∈ S`. -/
theorem exists_finsler_compact {K : Type*} [TopologicalSpace K] {S : Set K}
    (hS : IsCompact S) {f g h : K → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hh : ContinuousOn h S)
    (hg_nonneg : ∀ x ∈ S, 0 ≤ g x) (hh_nonneg : ∀ x ∈ S, 0 ≤ h x)
    (hpos : ∀ x ∈ S, g x = 0 → 0 < f x) :
    ∃ ε > 0, ∃ γ ≥ 0, ∀ x ∈ S, 0 ≤ f x - ε * h x + γ * g x := by
  let S₀ : Set K := {x ∈ S | g x = 0}
  have hS₀_sub : S₀ ⊆ S := fun _ hx ↦ hx.1
  have hS₀_comp : IsCompact S₀ :=
    isCompact_sep_of_continuousOn hS hg isClosed_singleton
  have hε_exists : ∃ ε > 0, ∀ x ∈ S₀, 0 < f x - ε * h x := by
    by_cases hS₀ne : S₀.Nonempty
    · obtain ⟨x₀, hx₀, hmin_f⟩ := hS₀_comp.exists_isMinOn hS₀ne (hf.mono hS₀_sub)
      obtain ⟨x₁, hx₁, hmax_h⟩ := hS₀_comp.exists_isMaxOn hS₀ne (hh.mono hS₀_sub)
      have hδ : 0 < f x₀ := hpos x₀ hx₀.1 hx₀.2
      let M : ℝ := h x₁ + 1
      have hM_pos : 0 < M := by linarith [hh_nonneg x₁ hx₁.1]
      refine ⟨f x₀ / (2 * M), by positivity, fun x hx ↦ ?_⟩
      have hfx : f x₀ ≤ f x := hmin_f hx
      have hhx_le : h x ≤ h x₁ := hmax_h hx
      have hhx : h x ≤ M := by dsimp [M]; linarith
      have hprod : f x₀ / (2 * M) * h x ≤ f x₀ / 2 := by
        calc
          f x₀ / (2 * M) * h x ≤ f x₀ / (2 * M) * M :=
            mul_le_mul_of_nonneg_left hhx (by positivity)
          _ = f x₀ / 2 := by field_simp [hM_pos.ne']
      linarith
    · refine ⟨1, zero_lt_one, fun x hx ↦ False.elim (hS₀ne ⟨x, hx⟩)⟩
  obtain ⟨ε, hε_pos, hF_pos_S₀⟩ := hε_exists
  let F : K → ℝ := fun x ↦ f x - ε * h x
  have hF_cont : ContinuousOn F S := hf.sub (continuousOn_const.mul hh)
  let S₁ : Set K := {x ∈ S | F x ≤ 0}
  have hS₁_sub : S₁ ⊆ S := fun _ hx ↦ hx.1
  have hS₁_comp : IsCompact S₁ :=
    isCompact_sep_of_continuousOn hS hF_cont isClosed_Iic
  have hg_pos_S₁ : ∀ x ∈ S₁, 0 < g x := by
    intro x hx
    refine lt_of_le_of_ne (hg_nonneg x hx.1) fun h0 ↦ ?_
    have hgt : 0 < F x := hF_pos_S₀ x ⟨hx.1, h0.symm⟩
    linarith [hx.2]
  by_cases hS₁ne : S₁.Nonempty
  · obtain ⟨y₀, hy₀, hmin_g⟩ := hS₁_comp.exists_isMinOn hS₁ne (hg.mono hS₁_sub)
    obtain ⟨y₁, hy₁, hmin_F⟩ := hS₁_comp.exists_isMinOn hS₁ne (hF_cont.mono hS₁_sub)
    have hmg_pos : 0 < g y₀ := hg_pos_S₁ y₀ hy₀
    have hmF_nonpos : F y₁ ≤ 0 := hy₁.2
    let γ : ℝ := -F y₁ / g y₀
    have hγ_nonneg : 0 ≤ γ := div_nonneg (neg_nonneg.mpr hmF_nonpos) hmg_pos.le
    refine ⟨ε, hε_pos, γ, hγ_nonneg, fun x hx ↦ ?_⟩
    by_cases hFx : F x ≤ 0
    · have hx₁ : x ∈ S₁ := ⟨hx, hFx⟩
      have hgx : g y₀ ≤ g x := hmin_g hx₁
      have hFx_ge : F y₁ ≤ F x := hmin_F hx₁
      have hγg : -F y₁ ≤ γ * g x := by
        calc
          -F y₁ = γ * g y₀ := by dsimp [γ]; field_simp [hmg_pos.ne']
          _ ≤ γ * g x := mul_le_mul_of_nonneg_left hgx hγ_nonneg
      change 0 ≤ F x + γ * g x
      linarith
    · push Not at hFx
      have hγg : 0 ≤ γ * g x := mul_nonneg hγ_nonneg (hg_nonneg x hx)
      change 0 ≤ F x + γ * g x
      linarith
  · refine ⟨ε, hε_pos, 0, le_refl 0, fun x hx ↦ ?_⟩
    have hnot : ¬ F x ≤ 0 := fun hle ↦ hS₁ne ⟨x, hx, hle⟩
    push Not at hnot
    change 0 ≤ F x + 0 * g x
    linarith

end CompactFinsler

/-! ## Section 2: Matrix, Schur Complement, and Orthogonal Decomposition Helpers -/

section Helpers

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hsum : ∑ j : ι, v j * v j = 0 := h
    have hi : v i * v i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (v j))).mp hsum i
        (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl
    simp

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dotProduct_self_nonneg v) (Ne.symm (mt (dotProduct_self_eq_zero_iff v).mp hv))

private lemma fromRows_one_mulVec {p q : Type*} [Fintype q] [DecidableEq q]
    (H : Matrix p q ℝ) (w : q → ℝ) :
    Matrix.fromRows H 1 *ᵥ w = Sum.elim (H *ᵥ w) w := by
  ext x
  cases x with
  | inl i => simp [Matrix.mulVec, dotProduct]
  | inr j =>
    simp only [Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inr, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Sum.elim_inr]

private lemma mulVec_eq_fromRows_one_mulVec {m p q : Type*} [Fintype m] [Fintype q]
    [DecidableEq q] {U : Matrix (p ⊕ q) m ℝ} {H : Matrix p q ℝ} {ξ : m → ℝ}
    (hU : (U *ᵥ ξ) ∘ Sum.inl = H *ᵥ ((U *ᵥ ξ) ∘ Sum.inr)) :
    U *ᵥ ξ = Matrix.fromRows H 1 *ᵥ ((U *ᵥ ξ) ∘ Sum.inr) := by
  rw [fromRows_one_mulVec]
  ext x
  cases x with
  | inl i => exact congrFun hU i
  | inr j => rfl

private lemma dotProduct_transpose_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (P : Matrix n n ℝ) (x : m → ℝ) :
    x ⬝ᵥ ((Aᵀ * P * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_transpose_mul_mulVec_gen {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix n m₁ ℝ) (P : Matrix n n ℝ) (C : Matrix n m₂ ℝ)
    (x : m₁ → ℝ) (y : m₂ → ℝ) :
    x ⬝ᵥ ((Aᵀ * P * C) *ᵥ y) = (A *ᵥ x) ⬝ᵥ (P *ᵥ (C *ᵥ y)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma continuous_finset_sum_real {α X : Type*} [TopologicalSpace X]
    (s : Finset α) {φ : α → X → ℝ} (hφ : ∀ i ∈ s, Continuous (φ i)) :
    Continuous (fun x ↦ ∑ i ∈ s, φ i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have h1 : Continuous (φ a) := hφ a (Finset.mem_cons_self a s)
    have h2 : Continuous (fun x ↦ ∑ i ∈ s, φ i x) :=
      ih fun i hi ↦ hφ i (Finset.mem_cons_of_mem hi)
    have hadd : Continuous (fun x ↦ φ a x + ∑ i ∈ s, φ i x) := h1.add h2
    simpa only [Finset.sum_cons] using hadd

private lemma continuous_mulVec_real {α β : Type*} [Fintype β] (A : Matrix α β ℝ) :
    Continuous (fun v : β → ℝ ↦ A *ᵥ v) :=
  continuous_pi fun _ ↦ continuous_finset_sum_real Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)

private lemma continuous_dotProduct_real {α X : Type*} [Fintype α] [TopologicalSpace X]
    {u v : X → (α → ℝ)} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ u x ⬝ᵥ v x) :=
  continuous_finset_sum_real Finset.univ fun i _ ↦
    ((continuous_apply i).comp hu).mul ((continuous_apply i).comp hv)

private lemma posDef_fromBlocks₁₁_real {m n : Type*} [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m ℝ} (B : Matrix m n ℝ) {D : Matrix n n ℝ}
    (hA : A.PosDef) (hS : (D - Bᵀ * A⁻¹ * B).PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef := by
  classical
  have := Fintype.ofFinite n
  let _ : Invertible A := hA.isUnit.invertible
  have hB : Bᴴ = Bᵀ := rfl
  have hpsd : (Matrix.fromBlocks A B Bᵀ D).PosSemidef := by
    rw [← hB]
    exact (Matrix.PosDef.fromBlocks₁₁ B D hA).mpr (by simpa [hB] using hS.posSemidef)
  have hunit : IsUnit (Matrix.fromBlocks A B Bᵀ D) := by
    rw [Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
    simpa [Matrix.invOf_eq_nonsing_inv] using hS.isUnit
  exact hpsd.posDef_iff_isUnit.mpr hunit

private lemma posDef_smul_one_real {n : Type*} [Finite n] [DecidableEq n]
    {ε : ℝ} (hε : 0 < ε) :
    (ε • (1 : Matrix n n ℝ)).PosDef := by
  have := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp [Matrix.one_apply, eq_comm]
  · simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    exact mul_pos hε (dotProduct_self_pos_of_ne_zero hx)

private lemma isCompact_unitSphere_fun (q : Type*) [Fintype q] :
    IsCompact {w : q → ℝ | w ⬝ᵥ w = 1} := by
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ q) 1) :=
    isCompact_sphere 0 1
  have hcont : Continuous (fun v : EuclideanSpace ℝ q ↦ (v.ofLp : q → ℝ)) :=
    continuous_pi fun j ↦ (EuclideanSpace.proj j).continuous
  have himg :
      (fun v : EuclideanSpace ℝ q ↦ (v.ofLp : q → ℝ)) ''
        Metric.sphere (0 : EuclideanSpace ℝ q) 1 = {w : q → ℝ | w ⬝ᵥ w = 1} := by
    ext w
    simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, pow_two] using hsq
    · intro hw
      refine ⟨WithLp.toLp 2 w, ?_, rfl⟩
      have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, pow_two] using hw
      nlinarith [norm_nonneg (WithLp.toLp 2 w)]
  rw [← himg]
  exact hcomp.image hcont

private lemma exists_ker_orthogonal_basis {m p q : Type*}
    [Fintype m] [DecidableEq m] (U : Matrix (p ⊕ q) m ℝ) :
    ∃ (k₀ k₁ : ℕ) (B₀ : Matrix m (Fin k₀) ℝ) (B₁ : Matrix m (Fin k₁) ℝ),
      B₀ᵀ * B₀ = 1 ∧ B₁ᵀ * B₁ = 1 ∧ B₀ᵀ * B₁ = 0 ∧ B₁ᵀ * B₀ = 0 ∧
      B₀ * B₀ᵀ + B₁ * B₁ᵀ = 1 ∧ U * B₀ = 0 ∧ Function.Injective (U * B₁).mulVec := by
  classical
  let V₀ : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.ker U.toEuclideanLin
  let V₁ : Submodule ℝ (EuclideanSpace ℝ m) := V₀ᗮ
  let k₀ : ℕ := Module.finrank ℝ V₀
  let k₁ : ℕ := Module.finrank ℝ V₁
  let b₀ : OrthonormalBasis (Fin k₀) ℝ V₀ := stdOrthonormalBasis ℝ V₀
  let b₁ : OrthonormalBasis (Fin k₁) ℝ V₁ := stdOrthonormalBasis ℝ V₁
  let bVec : Fin k₀ ⊕ Fin k₁ → EuclideanSpace ℝ m :=
    Sum.elim (fun i ↦ (b₀ i : EuclideanSpace ℝ m)) (fun j ↦ (b₁ j : EuclideanSpace ℝ m))
  have hbVec_ortho : Orthonormal ℝ bVec := by
    rw [orthonormal_iff_ite]
    intro x y
    cases x with
    | inl i =>
      cases y with
      | inl i' =>
        simp only [bVec, Sum.elim_inl, Sum.inl.injEq]
        exact (orthonormal_iff_ite.mp b₀.orthonormal) i i'
      | inr j =>
        simp only [bVec, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        exact (b₁ j).property (b₀ i) (b₀ i).property
    | inr j =>
      cases y with
      | inl i =>
        simp only [bVec, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
        exact inner_eq_zero_symm.mp ((b₁ j).property (b₀ i) (b₀ i).property)
      | inr j' =>
        simp only [bVec, Sum.elim_inr, Sum.inr.injEq]
        exact (orthonormal_iff_ite.mp b₁.orthonormal) j j'
  have hbVec_orth : (Submodule.span ℝ (Set.range bVec))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx_V₀ : x ∈ V₁ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu' : (⟨u, hu⟩ : V₀) = ∑ i, b₀.repr ⟨u, hu⟩ i • b₀ i := (b₀.sum_repr ⟨u, hu⟩).symm
      have hu_eq : u = ∑ i : Fin k₀, b₀.repr ⟨u, hu⟩ i • (b₀ i : EuclideanSpace ℝ m) := by
        simpa using congrArg Subtype.val hu'
      have hmem_span : u ∈ Submodule.span ℝ (Set.range bVec) := by
        rw [hu_eq]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      exact (Submodule.mem_orthogonal _ _).mp hx u hmem_span
    have hx_V₁ : x ∈ V₁ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu' : (⟨u, hu⟩ : V₁) = ∑ j, b₁.repr ⟨u, hu⟩ j • b₁ j := (b₁.sum_repr ⟨u, hu⟩).symm
      have hu_eq : u = ∑ j : Fin k₁, b₁.repr ⟨u, hu⟩ j • (b₁ j : EuclideanSpace ℝ m) := by
        simpa using congrArg Subtype.val hu'
      have hmem_span : u ∈ Submodule.span ℝ (Set.range bVec) := by
        rw [hu_eq]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      exact (Submodule.mem_orthogonal _ _).mp hx u hmem_span
    exact (Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint V₁)) x hx_V₀ hx_V₁
  let b : OrthonormalBasis (Fin k₀ ⊕ Fin k₁) ℝ (EuclideanSpace ℝ m) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hbVec_ortho hbVec_orth
  have hb_apply : ∀ z, b z = bVec z := fun z ↦
    congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hbVec_ortho hbVec_orth) z
  let B : Matrix m (Fin k₀ ⊕ Fin k₁) ℝ :=
    (EuclideanSpace.basisFun m ℝ).toBasis.toMatrix b.toBasis
  have hBtB : Bᵀ * B = 1 := by
    simpa [B] using
      (EuclideanSpace.basisFun m ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self b
  have hBBt : B * Bᵀ = 1 := by
    simpa [B] using
      (EuclideanSpace.basisFun m ℝ).toMatrix_orthonormalBasis_self_mul_conjTranspose b
  let B₀ : Matrix m (Fin k₀) ℝ := B.submatrix id Sum.inl
  let B₁ : Matrix m (Fin k₁) ℝ := B.submatrix id Sum.inr
  have hB₀tB₀ : B₀ᵀ * B₀ = 1 := by
    ext i j
    have h := congrFun (congrFun hBtB (Sum.inl i)) (Sum.inl j)
    simpa [B₀, Matrix.mul_apply, Matrix.one_apply] using h
  have hB₁tB₁ : B₁ᵀ * B₁ = 1 := by
    ext i j
    have h := congrFun (congrFun hBtB (Sum.inr i)) (Sum.inr j)
    simpa [B₁, Matrix.mul_apply, Matrix.one_apply] using h
  have hB₀tB₁ : B₀ᵀ * B₁ = 0 := by
    ext i j
    have h := congrFun (congrFun hBtB (Sum.inl i)) (Sum.inr j)
    simpa [B₀, B₁, Matrix.mul_apply, Matrix.one_apply] using h
  have hB₁tB₀ : B₁ᵀ * B₀ = 0 := by
    ext i j
    have h := congrFun (congrFun hBtB (Sum.inr i)) (Sum.inl j)
    simpa [B₀, B₁, Matrix.mul_apply, Matrix.one_apply] using h
  have hBBt_sum : B₀ * B₀ᵀ + B₁ * B₁ᵀ = 1 := by
    ext i j
    have h := congrFun (congrFun hBBt i) j
    simpa [B₀, B₁, Matrix.mul_apply, Fintype.sum_sum_type] using h
  have hB_entry : ∀ (i : m) (z : Fin k₀ ⊕ Fin k₁), B i z = (bVec z).ofLp i := by
    intro i z
    rw [← hb_apply z]
    simp [B, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  have hUB₀ : U * B₀ = 0 := by
    ext r i
    have hker : U.toEuclideanLin (b₀ i : EuclideanSpace ℝ m) = 0 := (b₀ i).property
    have hcoord : (U *ᵥ (b₀ i : EuclideanSpace ℝ m).ofLp) r = 0 :=
      congrFun (congrArg WithLp.ofLp hker) r
    simpa [Matrix.mul_apply, B₀, hB_entry, bVec, Matrix.mulVec, dotProduct] using hcoord
  have hUB₁_inj : Function.Injective (U * B₁).mulVec := by
    intro c₁ c₂ hc
    suffices h0 : ∀ c : Fin k₁ → ℝ, (U * B₁) *ᵥ c = 0 → c = 0 by
      have hsub : (U * B₁) *ᵥ (c₁ - c₂) = 0 := by
        rw [Matrix.mulVec_sub, hc, sub_self]
      exact sub_eq_zero.mp (h0 (c₁ - c₂) hsub)
    intro c hc0
    let v : EuclideanSpace ℝ m := WithLp.toLp 2 (B₁ *ᵥ c)
    have hv_V₀ : v ∈ V₀ := by
      change U.toEuclideanLin v = 0
      ext r
      have hr : (U *ᵥ (B₁ *ᵥ c)) r = 0 := by
        rw [Matrix.mulVec_mulVec]
        exact congrFun hc0 r
      exact hr
    have hv_eq_sum : v = ∑ j : Fin k₁, c j • (b₁ j : EuclideanSpace ℝ m) := by
      ext i
      change (B₁ *ᵥ c) i = (∑ j : Fin k₁, c j • (b₁ j : EuclideanSpace ℝ m)).ofLp i
      rw [WithLp.ofLp_sum]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm]
      have hBj : B₁ i j = (b₁ j : EuclideanSpace ℝ m).ofLp i := by
        simpa [B₁, bVec] using hB_entry i (Sum.inr j)
      rw [hBj]
    have hv_V₁ : v ∈ V₁ := by
      rw [hv_eq_sum]
      exact Submodule.sum_mem V₁ fun j _ ↦ Submodule.smul_mem V₁ (c j) (b₁ j).property
    have hv_zero : v = 0 := by
      have hdisj : Disjoint V₀ V₁ := Submodule.orthogonal_disjoint V₀
      exact (Submodule.disjoint_def.mp hdisj) v hv_V₀ hv_V₁
    have hB₁c : B₁ *ᵥ c = 0 := by
      ext i
      exact congrFun (congrArg WithLp.ofLp hv_zero) i
    calc
      c = (1 : Matrix (Fin k₁) (Fin k₁) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
      _ = (B₁ᵀ * B₁) *ᵥ c := by rw [hB₁tB₁]
      _ = B₁ᵀ *ᵥ (B₁ *ᵥ c) := (Matrix.mulVec_mulVec c B₁ᵀ B₁).symm
      _ = 0 := by rw [hB₁c, Matrix.mulVec_zero]
  exact ⟨k₀, k₁, B₀, B₁, hB₀tB₀, hB₁tB₁, hB₀tB₁, hB₁tB₀, hBBt_sum, hUB₀, hUB₁_inj⟩

end Helpers

/-! ## Section 3: Full Block S-Procedure (Sufficiency, Necessity, and Equivalence) -/

section FullBlockSProcedure

/-- **Full Block S-Procedure (Sufficiency)**: if there exists a block multiplier
`P = fromBlocks Q S Sᵀ R` that is positive semidefinite along every uncertainty block
`fromRows H 1` for `H ∈ Hset` and makes `-(M₀ + Uᵀ * P * U)` positive definite, then
`ξ ⬝ᵥ (M₀ *ᵥ ξ) < 0` for every `H ∈ Hset` and every nonzero `ξ` satisfying the linear fractional
subspace constraint `(U *ᵥ ξ) ∘ Sum.inl = H *ᵥ ((U *ᵥ ξ) ∘ Sum.inr)`. -/
theorem fullBlockSProcedure_sufficiency {m p q : Type*}
    [Fintype m] [Fintype p] [Fintype q] [DecidableEq q]
    {M₀ : Matrix m m ℝ} {U : Matrix (p ⊕ q) m ℝ} {Hset : Set (Matrix p q ℝ)}
    {Q : Matrix p p ℝ} {S : Matrix p q ℝ} {R : Matrix q q ℝ}
    (hH : ∀ H ∈ Hset, ((Matrix.fromRows H 1)ᵀ *
      Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows H 1).PosSemidef)
    (hLMI : (-(M₀ + Uᵀ * Matrix.fromBlocks Q S Sᵀ R * U)).PosDef) :
    ∀ H ∈ Hset, ∀ ξ : m → ℝ, ξ ≠ 0 →
      (U *ᵥ ξ) ∘ Sum.inl = H *ᵥ ((U *ᵥ ξ) ∘ Sum.inr) →
      ξ ⬝ᵥ (M₀ *ᵥ ξ) < 0 := by
  intro H hHmem ξ hξ hU
  let P : Matrix (p ⊕ q) (p ⊕ q) ℝ := Matrix.fromBlocks Q S Sᵀ R
  let w : q → ℝ := (U *ᵥ ξ) ∘ Sum.inr
  have hpos : 0 < ξ ⬝ᵥ ((-(M₀ + Uᵀ * P * U)) *ᵥ ξ) := by
    simpa [star_trivial] using hLMI.dotProduct_mulVec_pos hξ
  have hUξ : U *ᵥ ξ = Matrix.fromRows H 1 *ᵥ w := mulVec_eq_fromRows_one_mulVec hU
  have hnonneg : 0 ≤ ξ ⬝ᵥ ((Uᵀ * P * U) *ᵥ ξ) := by
    rw [dotProduct_transpose_mul_mulVec, hUξ, ← dotProduct_transpose_mul_mulVec]
    simpa [star_trivial] using (hH H hHmem).dotProduct_mulVec_nonneg w
  rw [Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add] at hpos
  linarith

/-- **Full Block S-Procedure (Necessity)**: if `M₀` is symmetric, `Hset` is nonempty and compact,
and `ξ ⬝ᵥ (M₀ *ᵥ ξ) < 0` holds for all `H ∈ Hset` and all nonzero `ξ` satisfying the subspace
constraint `(U *ᵥ ξ) ∘ Sum.inl = H *ᵥ ((U *ᵥ ξ) ∘ Sum.inr)`, then there exists a symmetric
block multiplier `P = fromBlocks Q S Sᵀ R` (`Q.IsSymm`, `R.IsSymm`) satisfying both the
uncertainty-block positive semidefiniteness condition on `Hset` and the strict LMI
`(-(M₀ + Uᵀ * P * U)).PosDef`. -/
theorem fullBlockSProcedure_necessity {m p q : Type*}
    [Fintype m] [Fintype p] [Fintype q] [DecidableEq q]
    {M₀ : Matrix m m ℝ} (hM₀ : M₀.IsSymm) (U : Matrix (p ⊕ q) m ℝ)
    {Hset : Set (Matrix p q ℝ)} (hHne : Hset.Nonempty) (hHcomp : IsCompact Hset)
    (hneg : ∀ H ∈ Hset, ∀ ξ : m → ℝ, ξ ≠ 0 →
      (U *ᵥ ξ) ∘ Sum.inl = H *ᵥ ((U *ᵥ ξ) ∘ Sum.inr) →
      ξ ⬝ᵥ (M₀ *ᵥ ξ) < 0) :
    ∃ (Q : Matrix p p ℝ) (S : Matrix p q ℝ) (R : Matrix q q ℝ),
      Q.IsSymm ∧ R.IsSymm ∧
      (∀ H ∈ Hset, ((Matrix.fromRows H 1)ᵀ *
        Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows H 1).PosSemidef) ∧
      (-(M₀ + Uᵀ * Matrix.fromBlocks Q S Sᵀ R * U)).PosDef := by
  classical
  -- Step 1: Orthogonal kernel–range decomposition of `ℝ^m` for `U`.
  obtain ⟨k₀, k₁, B₀, B₁, hB₀tB₀, hB₁tB₁, hB₀tB₁, hB₁tB₀, hBBt_sum, hUB₀, hU₁_inj⟩ :=
    exists_ker_orthogonal_basis U
  let B : Matrix m (Fin k₀ ⊕ Fin k₁) ℝ := Matrix.fromCols B₀ B₁
  have hBt : Bᵀ = Matrix.fromRows B₀ᵀ B₁ᵀ := by
    ext x y
    cases x <;> rfl
  have hBBt : B * Bᵀ = 1 := by
    rw [hBt]
    ext i j
    have hsum := congrFun (congrFun hBBt_sum i) j
    simpa [B, Matrix.mul_apply, Fintype.sum_sum_type] using hsum
  let U₁ : Matrix (p ⊕ q) (Fin k₁) ℝ := U * B₁
  -- Step 2: Block decomposition of `Bᵀ * M₀ * B` and negative definiteness of `M₀₀`.
  let M₀₀ : Matrix (Fin k₀) (Fin k₀) ℝ := B₀ᵀ * M₀ * B₀
  let M₀₁ : Matrix (Fin k₀) (Fin k₁) ℝ := B₀ᵀ * M₀ * B₁
  let M₁₁ : Matrix (Fin k₁) (Fin k₁) ℝ := B₁ᵀ * M₀ * B₁
  have hM₀₀_symm : M₀₀.IsSymm := by
    simp [M₀₀, Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, hM₀.eq]
  have hM₁₁_symm : M₁₁.IsSymm := by
    simp [M₁₁, Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, hM₀.eq]
  have hM₀₁_t : M₀₁ᵀ = B₁ᵀ * M₀ * B₀ := by
    simp [M₀₁, Matrix.transpose_mul, Matrix.mul_assoc, hM₀.eq]
  have hnegM₀₀ : (-M₀₀).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      simp [Matrix.IsSymm, hM₀₀_symm.eq]
    · obtain ⟨H₀, hH₀⟩ := hHne
      let ξ : m → ℝ := B₀ *ᵥ c
      have hξ : ξ ≠ 0 := fun h0 ↦ hc <| by
        calc
          c = (1 : Matrix (Fin k₀) (Fin k₀) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
          _ = (B₀ᵀ * B₀) *ᵥ c := by rw [hB₀tB₀]
          _ = B₀ᵀ *ᵥ ξ := (Matrix.mulVec_mulVec c B₀ᵀ B₀).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hUξ_zero : U *ᵥ ξ = 0 := by
        rw [Matrix.mulVec_mulVec, hUB₀, Matrix.zero_mulVec]
      have hUξ : (U *ᵥ ξ) ∘ Sum.inl = H₀ *ᵥ ((U *ᵥ ξ) ∘ Sum.inr) := by
        simp [hUξ_zero]
      have hlt : ξ ⬝ᵥ (M₀ *ᵥ ξ) < 0 := hneg H₀ hH₀ ξ hξ hUξ
      have heq : c ⬝ᵥ ((-M₀₀) *ᵥ c) = -(ξ ⬝ᵥ (M₀ *ᵥ ξ)) := by
        rw [Matrix.neg_mulVec, dotProduct_neg, dotProduct_transpose_mul_mulVec]
      simpa [star_trivial, heq] using neg_pos.mpr hlt
  have hnegM₀₀_unit : IsUnit (-M₀₀) := hnegM₀₀.isUnit
  have hM₀₀_unit : IsUnit M₀₀ := by
    simpa using hnegM₀₀_unit.neg
  have hM₀₀_mul_inv : M₀₀ * M₀₀⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M₀₀ ((Matrix.isUnit_iff_isUnit_det M₀₀).mp hM₀₀_unit)
  have hnegM₀₀_inv : (-M₀₀)⁻¹ = -M₀₀⁻¹ := by
    have hdet : IsUnit (-M₀₀).det := (Matrix.isUnit_iff_isUnit_det (-M₀₀)).mp hnegM₀₀_unit
    have hmul : (-M₀₀) * (-M₀₀⁻¹) = 1 := by simp [hM₀₀_mul_inv]
    calc
      (-M₀₀)⁻¹ = (-M₀₀)⁻¹ * ((-M₀₀) * (-M₀₀⁻¹)) := by rw [hmul, Matrix.mul_one]
      _ = ((-M₀₀)⁻¹ * (-M₀₀)) * (-M₀₀⁻¹) := by rw [Matrix.mul_assoc]
      _ = -M₀₀⁻¹ := by rw [Matrix.nonsing_inv_mul (-M₀₀) hdet, Matrix.one_mul]
  have hM₀₀_inv_symm : M₀₀⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM₀₀_symm.eq]
  -- Schur complement `Mtilde`.
  let Mtilde : Matrix (Fin k₁) (Fin k₁) ℝ := M₁₁ - M₀₁ᵀ * M₀₀⁻¹ * M₀₁
  have hMtilde_symm : Mtilde.IsSymm := by
    simp [Mtilde, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc,
      hM₁₁_symm.eq, hM₀₀_inv_symm.eq]
  -- Step 3: Left pseudoinverse `U₁pinv` and orthogonal projector `Pperp`.
  have hGram_pos : (U₁ᵀ * U₁).PosDef := by
    simpa using Matrix.PosDef.conjTranspose_mul_self U₁ hU₁_inj
  have hGram_unit : IsUnit (U₁ᵀ * U₁) := hGram_pos.isUnit
  have hGram_det : IsUnit (U₁ᵀ * U₁).det :=
    (Matrix.isUnit_iff_isUnit_det (U₁ᵀ * U₁)).mp hGram_unit
  let U₁pinv : Matrix (Fin k₁) (p ⊕ q) ℝ := (U₁ᵀ * U₁)⁻¹ * U₁ᵀ
  let Pperp : Matrix (p ⊕ q) (p ⊕ q) ℝ := 1 - U₁ * U₁pinv
  have hU₁pinv_mul : U₁pinv * U₁ = 1 := by
    rw [show U₁pinv * U₁ = (U₁ᵀ * U₁)⁻¹ * (U₁ᵀ * U₁) by simp [U₁pinv, Matrix.mul_assoc]]
    exact Matrix.nonsing_inv_mul (U₁ᵀ * U₁) hGram_det
  have hGram_inv_symm : (U₁ᵀ * U₁)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hPperp_symm : Pperp.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one]
    congr 1
    simp [U₁pinv, Matrix.transpose_mul, Matrix.mul_assoc, hGram_inv_symm.eq]
  have hPperp_U₁ : Pperp * U₁ = 0 := by
    simp [Pperp, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU₁pinv_mul]
  have hU₁t_Pperp : U₁ᵀ * Pperp = 0 := by
    have h := congrArg Matrix.transpose hPperp_U₁
    simpa [Matrix.transpose_mul, hPperp_symm.eq] using h
  have hPperp_idem : Pperp * Pperp = Pperp := by
    have hsq : (U₁ * U₁pinv) * (U₁ * U₁pinv) = U₁ * U₁pinv := by
      calc
        (U₁ * U₁pinv) * (U₁ * U₁pinv) = U₁ * (U₁pinv * U₁) * U₁pinv := by
          simp [Matrix.mul_assoc]
        _ = U₁ * U₁pinv := by rw [hU₁pinv_mul, Matrix.mul_one]
    calc
      Pperp * Pperp = (1 - U₁ * U₁pinv) - ((U₁ * U₁pinv) - (U₁ * U₁pinv) * (U₁ * U₁pinv)) := by
        simp [Pperp, Matrix.sub_mul, Matrix.mul_sub]
      _ = Pperp := by rw [hsq, sub_self, sub_zero]
  have hPperp_t_mul : Pperpᵀ * Pperp = Pperp := by
    rw [hPperp_symm.eq, hPperp_idem]
  -- Step 4: Parameterized multiplier `mult(ε, γ)` and unconditional strict LMI for `ε > 0`.
  let mult : ℝ → ℝ → Matrix (p ⊕ q) (p ⊕ q) ℝ := fun ε γ ↦
    U₁pinvᵀ * (-Mtilde - ε • (1 : Matrix (Fin k₁) (Fin k₁) ℝ)) * U₁pinv + γ • Pperp
  have hmult_symm : ∀ ε γ, (mult ε γ).IsSymm := fun ε γ ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hPperp_symm.eq]
    congr 1
    simp [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_neg,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_assoc, hMtilde_symm.eq]
  have hU₁tMultU₁ : ∀ ε γ, U₁ᵀ * mult ε γ * U₁ = -Mtilde - ε • 1 := fun ε γ ↦ by
    have h1 : U₁ᵀ * (U₁pinvᵀ * (-Mtilde - ε • 1) * U₁pinv) * U₁ = -Mtilde - ε • 1 := by
      have hL : U₁ᵀ * U₁pinvᵀ = 1 := by
        rw [← Matrix.transpose_mul, hU₁pinv_mul, Matrix.transpose_one]
      calc
        U₁ᵀ * (U₁pinvᵀ * (-Mtilde - ε • 1) * U₁pinv) * U₁
            = (U₁ᵀ * U₁pinvᵀ) * (-Mtilde - ε • 1) * (U₁pinv * U₁) := by
              simp [Matrix.mul_assoc]
        _ = -Mtilde - ε • 1 := by rw [hL, hU₁pinv_mul, Matrix.one_mul, Matrix.mul_one]
    have h2 : U₁ᵀ * (γ • Pperp) * U₁ = 0 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hU₁t_Pperp, Matrix.zero_mul, smul_zero]
    rw [Matrix.mul_add, Matrix.add_mul, h1, h2, add_zero]
  have hLMI_of_pos : ∀ ε γ, 0 < ε → (-(M₀ + Uᵀ * mult ε γ * U)).PosDef := by
    intro ε γ hε
    let X : Matrix m m ℝ := M₀ + Uᵀ * mult ε γ * U
    have hBtXB :
        -(Bᵀ * X * B) =
          Matrix.fromBlocks (-M₀₀) (-M₀₁) (-M₀₁)ᵀ (-(M₁₁ + (-Mtilde - ε • 1))) := by
      have hBM₀B : Bᵀ * M₀ * B = Matrix.fromBlocks M₀₀ M₀₁ M₀₁ᵀ M₁₁ := by
        ext x y
        cases x <;> cases y <;>
          simp [B, Matrix.fromBlocks, Matrix.mul_apply, M₀₀, M₀₁, M₁₁, hM₀₁_t]
      have hBUMultUB : Bᵀ * (Uᵀ * mult ε γ * U) * B =
          Matrix.fromBlocks 0 0 0 (-Mtilde - ε • 1) := by
        have hUB : U * B = Matrix.fromCols 0 U₁ := by
          ext r z
          cases z with
          | inl i =>
            have h := congrFun (congrFun hUB₀ r) i
            simpa [B, Matrix.mul_apply] using h
          | inr j =>
            simp [B, U₁, Matrix.mul_apply]
        have hBtUt : Bᵀ * Uᵀ = Matrix.fromRows 0 U₁ᵀ := by
          rw [← Matrix.transpose_mul, hUB]
          ext x y
          cases x <;> simp
        calc
          Bᵀ * (Uᵀ * mult ε γ * U) * B = (Bᵀ * Uᵀ) * mult ε γ * (U * B) := by
            simp [Matrix.mul_assoc]
          _ = Matrix.fromRows 0 U₁ᵀ * mult ε γ * Matrix.fromCols 0 U₁ := by rw [hBtUt, hUB]
          _ = Matrix.fromBlocks 0 0 0 (U₁ᵀ * mult ε γ * U₁) := by
            ext x y
            cases x <;> cases y <;>
              simp [Matrix.fromBlocks, Matrix.mul_apply]
          _ = Matrix.fromBlocks 0 0 0 (-Mtilde - ε • 1) := by rw [hU₁tMultU₁ ε γ]
      calc
        -(Bᵀ * X * B) = -(Bᵀ * M₀ * B + Bᵀ * (Uᵀ * mult ε γ * U) * B) := by
          simp [X, Matrix.mul_add, Matrix.add_mul]
        _ = -(Matrix.fromBlocks M₀₀ M₀₁ M₀₁ᵀ M₁₁ +
              Matrix.fromBlocks 0 0 0 (-Mtilde - ε • 1)) := by
          rw [hBM₀B, hBUMultUB]
        _ = Matrix.fromBlocks (-M₀₀) (-M₀₁) (-M₀₁)ᵀ (-(M₁₁ + (-Mtilde - ε • 1))) := by
          rw [Matrix.fromBlocks_add, Matrix.fromBlocks_neg]
          simp [Matrix.transpose_neg]
    have hSchur_eq :
        -(M₁₁ + (-Mtilde - ε • 1)) - (-M₀₁)ᵀ * (-M₀₀)⁻¹ * (-M₀₁) = ε • 1 := by
      rw [hnegM₀₀_inv, Matrix.transpose_neg]
      simp only [Mtilde, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      abel
    have hBtXB_pos : (-(Bᵀ * X * B)).PosDef := by
      rw [hBtXB]
      refine posDef_fromBlocks₁₁_real (-M₀₁) hnegM₀₀ ?_
      rw [hSchur_eq]
      exact posDef_smul_one_real hε
    have hBt_inj : Function.Injective Bᵀ.mulVec := by
      intro x₁ x₂ hx
      calc
        x₁ = (1 : Matrix m m ℝ) *ᵥ x₁ := (Matrix.one_mulVec x₁).symm
        _ = (B * Bᵀ) *ᵥ x₁ := by rw [hBBt]
        _ = B *ᵥ (Bᵀ *ᵥ x₁) := (Matrix.mulVec_mulVec x₁ B Bᵀ).symm
        _ = B *ᵥ (Bᵀ *ᵥ x₂) := by rw [hx]
        _ = (B * Bᵀ) *ᵥ x₂ := Matrix.mulVec_mulVec x₂ B Bᵀ
        _ = x₂ := by rw [hBBt, Matrix.one_mulVec]
    have hconj := hBtXB_pos.conjTranspose_mul_mul_same hBt_inj
    have hconj_eq : Bᵀᴴ * (-(Bᵀ * X * B)) * Bᵀ = -X := by
      have hBth : Bᵀᴴ = B := by
        ext i j
        simp [Matrix.conjTranspose]
      rw [hBth, Matrix.mul_neg, Matrix.neg_mul]
      congr 1
      calc
        B * (Bᵀ * X * B) * Bᵀ = (B * Bᵀ) * X * (B * Bᵀ) := by simp [Matrix.mul_assoc]
        _ = X := by rw [hBBt, Matrix.one_mul, Matrix.mul_one]
    rw [hconj_eq] at hconj
    exact hconj
  -- Step 5: Apply the Compact Finsler Lemma on `Hset ×ˢ sphere_q`.
  let sphere_q : Set (q → ℝ) := {w : q → ℝ | w ⬝ᵥ w = 1}
  let Scomp : Set (Matrix p q ℝ × (q → ℝ)) := Hset ×ˢ sphere_q
  have hScomp : IsCompact Scomp := hHcomp.prod (isCompact_unitSphere_fun q)
  let y : Matrix p q ℝ × (q → ℝ) → (p ⊕ q → ℝ) := fun Hw ↦ Matrix.fromRows Hw.1 1 *ᵥ Hw.2
  let f : Matrix p q ℝ × (q → ℝ) → ℝ := fun Hw ↦
    -((U₁pinv *ᵥ y Hw) ⬝ᵥ (Mtilde *ᵥ (U₁pinv *ᵥ y Hw)))
  let g : Matrix p q ℝ × (q → ℝ) → ℝ := fun Hw ↦
    (Pperp *ᵥ y Hw) ⬝ᵥ (Pperp *ᵥ y Hw)
  let h : Matrix p q ℝ × (q → ℝ) → ℝ := fun Hw ↦
    (U₁pinv *ᵥ y Hw) ⬝ᵥ (U₁pinv *ᵥ y Hw)
  have hy_cont : Continuous y := by
    refine continuous_pi fun z ↦ ?_
    cases z with
    | inl i =>
      have hcoord : (fun Hw : Matrix p q ℝ × (q → ℝ) ↦ y Hw (Sum.inl i)) =
          fun Hw ↦ ∑ j : q, Hw.1 i j * Hw.2 j := by
        ext Hw
        simp [y, Matrix.mulVec, dotProduct]
      rw [hcoord]
      refine continuous_finset_sum_real Finset.univ fun j _ ↦ ?_
      have hfst : Continuous (fun Hw : Matrix p q ℝ × (q → ℝ) ↦ Hw.1 i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp
          (continuous_fst : Continuous (Prod.fst : Matrix p q ℝ × (q → ℝ) → p → q → ℝ)))
      have hsnd : Continuous (fun Hw : Matrix p q ℝ × (q → ℝ) ↦ Hw.2 j) :=
        (continuous_apply j).comp continuous_snd
      exact hfst.mul hsnd
    | inr j =>
      have hcoord : (fun Hw : Matrix p q ℝ × (q → ℝ) ↦ y Hw (Sum.inr j)) =
          fun Hw ↦ Hw.2 j := by
        ext Hw
        dsimp only [y]
        rw [fromRows_one_mulVec]
        rfl
      rw [hcoord]
      exact (continuous_apply j).comp continuous_snd
  have hf_cont : Continuous f := by
    have hpos_cont : Continuous (fun Hw ↦ (U₁pinv *ᵥ y Hw) ⬝ᵥ (Mtilde *ᵥ (U₁pinv *ᵥ y Hw))) :=
      continuous_dotProduct_real ((continuous_mulVec_real U₁pinv).comp hy_cont)
        ((continuous_mulVec_real Mtilde).comp ((continuous_mulVec_real U₁pinv).comp hy_cont))
    exact continuous_neg.comp hpos_cont
  have hg_cont : Continuous g :=
    continuous_dotProduct_real ((continuous_mulVec_real Pperp).comp hy_cont)
      ((continuous_mulVec_real Pperp).comp hy_cont)
  have hh_cont : Continuous h :=
    continuous_dotProduct_real ((continuous_mulVec_real U₁pinv).comp hy_cont)
      ((continuous_mulVec_real U₁pinv).comp hy_cont)
  have hquad_eq : ∀ ε γ (Hw : Matrix p q ℝ × (q → ℝ)),
      y Hw ⬝ᵥ (mult ε γ *ᵥ y Hw) = f Hw - ε * h Hw + γ * g Hw := by
    intro ε γ Hw
    let z : p ⊕ q → ℝ := y Hw
    have h1 : z ⬝ᵥ ((U₁pinvᵀ * (-Mtilde - ε • 1) * U₁pinv) *ᵥ z) = f Hw - ε * h Hw := by
      rw [dotProduct_transpose_mul_mulVec]
      simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul, f, h, z]
    have h2 : z ⬝ᵥ ((γ • Pperp) *ᵥ z) = γ * g Hw := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      calc
        z ⬝ᵥ (Pperp *ᵥ z) = z ⬝ᵥ ((Pperpᵀ * Pperp) *ᵥ z) := by rw [hPperp_t_mul]
        _ = (Pperp *ᵥ z) ⬝ᵥ (Pperp *ᵥ z) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    dsimp only [mult, z]
    rw [Matrix.add_mulVec, dotProduct_add, h1, h2]
  have hpos_on_zero : ∀ Hw ∈ Scomp, g Hw = 0 → 0 < f Hw := by
    rintro ⟨H, w⟩ ⟨hHmem, hw_sphere⟩ hg0
    let z : p ⊕ q → ℝ := y (H, w)
    have hz_eq : z = Sum.elim (H *ᵥ w) w := by
      dsimp only [z, y]
      exact fromRows_one_mulVec H w
    have hPz : Pperp *ᵥ z = 0 := (dotProduct_self_eq_zero_iff (Pperp *ᵥ z)).mp hg0
    let ξ₁ : Fin k₁ → ℝ := U₁pinv *ᵥ z
    have hU₁ξ₁ : U₁ *ᵥ ξ₁ = z := by
      have hsub : z - U₁ *ᵥ ξ₁ = 0 := by
        simpa [Pperp, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, ξ₁] using hPz
      exact (sub_eq_zero.mp hsub).symm
    let ξ₀ : Fin k₀ → ℝ := -(M₀₀⁻¹ *ᵥ (M₀₁ *ᵥ ξ₁))
    let ξ : m → ℝ := B₀ *ᵥ ξ₀ + B₁ *ᵥ ξ₁
    have hUξ_eq : U *ᵥ ξ = z := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hUB₀, Matrix.zero_mulVec, zero_add,
        Matrix.mulVec_mulVec]
      exact hU₁ξ₁
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      have hz0 : z = 0 := by rw [← hUξ_eq, h0, Matrix.mulVec_zero]
      have hw0 : w = 0 := by
        ext j
        have := congrFun (hz_eq.symm.trans hz0) (Sum.inr j)
        simpa using this
      have hw1 : w ⬝ᵥ w = 1 := hw_sphere
      rw [hw0, dotProduct_zero] at hw1
      exact zero_ne_one hw1
    have hUξ_constr : (U *ᵥ ξ) ∘ Sum.inl = H *ᵥ ((U *ᵥ ξ) ∘ Sum.inr) := by
      ext i
      simp [hUξ_eq, hz_eq]
    have hlt : ξ ⬝ᵥ (M₀ *ᵥ ξ) < 0 := hneg H hHmem ξ hξ_ne hUξ_constr
    have hschur_quad : ξ ⬝ᵥ (M₀ *ᵥ ξ) = ξ₁ ⬝ᵥ (Mtilde *ᵥ ξ₁) := by
      have hM₀₀ξ₀ : M₀₀ *ᵥ ξ₀ = -(M₀₁ *ᵥ ξ₁) := by
        dsimp only [ξ₀]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hM₀₀_mul_inv, Matrix.one_mulVec]
      have h00 : (B₀ *ᵥ ξ₀) ⬝ᵥ (M₀ *ᵥ (B₀ *ᵥ ξ₀)) = -(ξ₀ ⬝ᵥ (M₀₁ *ᵥ ξ₁)) := by
        rw [← dotProduct_transpose_mul_mulVec, show B₀ᵀ * M₀ * B₀ = M₀₀ from rfl, hM₀₀ξ₀,
          dotProduct_neg]
      have h01 : (B₀ *ᵥ ξ₀) ⬝ᵥ (M₀ *ᵥ (B₁ *ᵥ ξ₁)) = ξ₀ ⬝ᵥ (M₀₁ *ᵥ ξ₁) :=
        (dotProduct_transpose_mul_mulVec_gen B₀ M₀ B₁ ξ₀ ξ₁).symm
      have h10 : (B₁ *ᵥ ξ₁) ⬝ᵥ (M₀ *ᵥ (B₀ *ᵥ ξ₀)) = -(ξ₁ ⬝ᵥ ((M₀₁ᵀ * M₀₀⁻¹ * M₀₁) *ᵥ ξ₁)) := by
        have hstep : (B₁ *ᵥ ξ₁) ⬝ᵥ (M₀ *ᵥ (B₀ *ᵥ ξ₀)) = ξ₁ ⬝ᵥ (M₀₁ᵀ *ᵥ ξ₀) := by
          rw [hM₀₁_t]
          exact (dotProduct_transpose_mul_mulVec_gen B₁ M₀ B₀ ξ₁ ξ₀).symm
        rw [hstep]
        dsimp only [ξ₀]
        rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
      have h11 : (B₁ *ᵥ ξ₁) ⬝ᵥ (M₀ *ᵥ (B₁ *ᵥ ξ₁)) = ξ₁ ⬝ᵥ (M₁₁ *ᵥ ξ₁) :=
        (dotProduct_transpose_mul_mulVec B₁ M₀ ξ₁).symm
      have hexp :
          ξ ⬝ᵥ (M₀ *ᵥ ξ) =
            (B₀ *ᵥ ξ₀) ⬝ᵥ (M₀ *ᵥ (B₀ *ᵥ ξ₀)) + (B₀ *ᵥ ξ₀) ⬝ᵥ (M₀ *ᵥ (B₁ *ᵥ ξ₁)) +
            ((B₁ *ᵥ ξ₁) ⬝ᵥ (M₀ *ᵥ (B₀ *ᵥ ξ₀)) + (B₁ *ᵥ ξ₁) ⬝ᵥ (M₀ *ᵥ (B₁ *ᵥ ξ₁))) := by
        dsimp only [ξ]
        simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
        ring
      calc
        ξ ⬝ᵥ (M₀ *ᵥ ξ)
            = ξ₁ ⬝ᵥ (M₁₁ *ᵥ ξ₁) - ξ₁ ⬝ᵥ ((M₀₁ᵀ * M₀₀⁻¹ * M₀₁) *ᵥ ξ₁) := by
              rw [hexp, h00, h01, h10, h11]; ring
        _ = ξ₁ ⬝ᵥ (Mtilde *ᵥ ξ₁) := by
              simp [Mtilde, Matrix.sub_mulVec, dotProduct_sub]
    have hlt' : ξ₁ ⬝ᵥ (Mtilde *ᵥ ξ₁) < 0 := hschur_quad ▸ hlt
    change 0 < -(ξ₁ ⬝ᵥ (Mtilde *ᵥ ξ₁))
    linarith
  obtain ⟨ε, hε_pos, γ, _hγ_nonneg, hFinsler⟩ :=
    exists_finsler_compact hScomp hf_cont.continuousOn hg_cont.continuousOn hh_cont.continuousOn
      (fun Hw _ ↦ dotProduct_self_nonneg _) (fun Hw _ ↦ dotProduct_self_nonneg _) hpos_on_zero
  -- Step 6: Split `mult ε γ` into `(Q, S, R)` and scale from the unit sphere to all `w : q → ℝ`.
  let Mstar : Matrix (p ⊕ q) (p ⊕ q) ℝ := mult ε γ
  have hMstar_symm : Mstar.IsSymm := hmult_symm ε γ
  let Q : Matrix p p ℝ := Mstar.toBlocks₁₁
  let S : Matrix p q ℝ := Mstar.toBlocks₁₂
  let R : Matrix q q ℝ := Mstar.toBlocks₂₂
  have hQ_symm : Q.IsSymm := by
    ext i j
    exact congrFun (congrFun hMstar_symm.eq (Sum.inl i)) (Sum.inl j)
  have hR_symm : R.IsSymm := by
    ext i j
    exact congrFun (congrFun hMstar_symm.eq (Sum.inr i)) (Sum.inr j)
  have hMstar_blocks : Matrix.fromBlocks Q S Sᵀ R = Mstar := by
    have h21 : Sᵀ = Mstar.toBlocks₂₁ := by
      ext i j
      exact congrFun (congrFun hMstar_symm.eq (Sum.inr i)) (Sum.inl j)
    rw [h21]
    exact Matrix.fromBlocks_toBlocks Mstar
  refine ⟨Q, S, R, hQ_symm, hR_symm, ?_, ?_⟩
  · intro H hHmem
    rw [hMstar_blocks]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, hMstar_symm.eq]
    · simp only [star_trivial]
      rw [dotProduct_transpose_mul_mulVec]
      by_cases hw : w = 0
      · subst hw
        simp
      · have hw_pos : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw
        let r : ℝ := Real.sqrt (w ⬝ᵥ w)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
        let w' : q → ℝ := r⁻¹ • w
        have hw'_sphere : w' ∈ sphere_q := by
          change (r⁻¹ • w) ⬝ᵥ (r⁻¹ • w) = 1
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have hr_sq : r * r = w ⬝ᵥ w := Real.mul_self_sqrt hw_pos.le
          field_simp [hr_pos.ne']
          linarith
        have hnonneg' : 0 ≤ y (H, w') ⬝ᵥ (Mstar *ᵥ y (H, w')) := by
          rw [hquad_eq ε γ (H, w')]
          exact hFinsler (H, w') ⟨hHmem, hw'_sphere⟩
        have hscale :
            y (H, w') ⬝ᵥ (Mstar *ᵥ y (H, w')) =
              (r⁻¹ * r⁻¹) * ((Matrix.fromRows H 1 *ᵥ w) ⬝ᵥ
                (Mstar *ᵥ (Matrix.fromRows H 1 *ᵥ w))) := by
          simp only [y, w', Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
        rw [hscale] at hnonneg'
        exact nonneg_of_mul_nonneg_right hnonneg'
          (mul_pos (inv_pos.mpr hr_pos) (inv_pos.mpr hr_pos))
  · rw [hMstar_blocks]
    exact hLMI_of_pos ε γ hε_pos

/-- **Full Block S-Procedure**: for a symmetric matrix `M₀`, a matrix `U : Matrix (p ⊕ q) m ℝ`,
and a nonempty compact uncertainty set `Hset ⊆ Matrix p q ℝ`, strict quadratic negativity of `M₀`
along the linear fractional subspace family `{(U *ᵥ ξ) ∘ Sum.inl = H *ᵥ ((U *ᵥ ξ) ∘ Sum.inr)}` is
equivalent to the existence of a symmetric full-block multiplier `fromBlocks Q S Sᵀ R` satisfying
the uncertainty-block PSD condition and the strict LMI `(-(M₀ + Uᵀ * P * U)).PosDef`. -/
theorem fullBlockSProcedure {m p q : Type*}
    [Fintype m] [Fintype p] [Fintype q] [DecidableEq q]
    {M₀ : Matrix m m ℝ} (hM₀ : M₀.IsSymm) (U : Matrix (p ⊕ q) m ℝ)
    {Hset : Set (Matrix p q ℝ)} (hHne : Hset.Nonempty) (hHcomp : IsCompact Hset) :
    (∀ H ∈ Hset, ∀ ξ : m → ℝ, ξ ≠ 0 →
      (U *ᵥ ξ) ∘ Sum.inl = H *ᵥ ((U *ᵥ ξ) ∘ Sum.inr) →
      ξ ⬝ᵥ (M₀ *ᵥ ξ) < 0) ↔
    ∃ (Q : Matrix p p ℝ) (S : Matrix p q ℝ) (R : Matrix q q ℝ),
      Q.IsSymm ∧ R.IsSymm ∧
      (∀ H ∈ Hset, ((Matrix.fromRows H 1)ᵀ *
        Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows H 1).PosSemidef) ∧
      (-(M₀ + Uᵀ * Matrix.fromBlocks Q S Sᵀ R * U)).PosDef :=
  ⟨fullBlockSProcedure_necessity hM₀ U hHne hHcomp,
    fun ⟨_, _, _, _, _, hH, hLMI⟩ ↦ fullBlockSProcedure_sufficiency hH hLMI⟩

end FullBlockSProcedure

/-! ## Section 4: Sharpness Counterexamples -/

section Witnesses

/-- **Sharpness of `Hset.Nonempty`**: when `Hset = ∅`, `M₀ = 1`, and `U = 0` on `Fin 1`, the
constrained negativity condition holds vacuously, yet no block multiplier `(Q, S, R)` satisfies
`(-(M₀ + Uᵀ * fromBlocks Q S Sᵀ R * U)).PosDef`. -/
theorem fullBlockSProcedure_empty_sharpness :
    let Hset : Set (Matrix (Fin 1) (Fin 1) ℝ) := ∅
    let M₀ : Matrix (Fin 1) (Fin 1) ℝ := (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let U : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := 0
    (∀ H ∈ Hset, ∀ ξ : Fin 1 → ℝ, ξ ≠ 0 →
      (U *ᵥ ξ) ∘ Sum.inl = H *ᵥ ((U *ᵥ ξ) ∘ Sum.inr) →
      ξ ⬝ᵥ (M₀ *ᵥ ξ) < 0) ∧
    ¬ ∃ (Q : Matrix (Fin 1) (Fin 1) ℝ) (S : Matrix (Fin 1) (Fin 1) ℝ)
        (R : Matrix (Fin 1) (Fin 1) ℝ),
      (-(M₀ + Uᵀ * Matrix.fromBlocks Q S Sᵀ R * U)).PosDef := by
  refine ⟨fun _ hH ↦ False.elim hH, ?_⟩
  rintro ⟨Q, S, R, hLMI⟩
  have heq : -((1 : Matrix (Fin 1) (Fin 1) ℝ) +
      (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ)ᵀ * Matrix.fromBlocks Q S Sᵀ R *
        (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ)) =
      -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp
  rw [heq] at hLMI
  have hξ : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hpos := hLMI.dotProduct_mulVec_pos hξ
  simp [star_trivial, dotProduct, Matrix.neg_mulVec] at hpos
  linarith

/-- **Sharpness of `IsCompact Hset`**: for the nonempty bounded open interval
`Hset = {H | H 0 0 ∈ (-1, 1)}`, `M₀ = diag(1, -1)`, and `U` mapping `ξ ↦ (ξ 0, ξ 1)`, the
constrained inequality `ξ ⬝ᵥ (M₀ *ᵥ ξ) < 0` holds for all `H ∈ Hset` and nonzero constrained `ξ`,
yet no block multiplier `(Q, S, R)` satisfies both the PSD multiplier condition on `Hset` and the
strict LMI `(-(M₀ + Uᵀ * fromBlocks Q S Sᵀ R * U)).PosDef`. -/
theorem fullBlockSProcedure_noncompact_sharpness :
    let Hset : Set (Matrix (Fin 1) (Fin 1) ℝ) := {H | H 0 0 ∈ Set.Ioo (-1) 1}
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let U : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ :=
      Matrix.fromRows (Matrix.of ![![1, 0]]) (Matrix.of ![![0, 1]])
    Hset.Nonempty ∧
    (∀ H ∈ Hset, ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 →
      (U *ᵥ ξ) ∘ Sum.inl = H *ᵥ ((U *ᵥ ξ) ∘ Sum.inr) →
      ξ ⬝ᵥ (M₀ *ᵥ ξ) < 0) ∧
    ¬ ∃ (Q : Matrix (Fin 1) (Fin 1) ℝ) (S : Matrix (Fin 1) (Fin 1) ℝ)
        (R : Matrix (Fin 1) (Fin 1) ℝ),
      (∀ H ∈ Hset, ((Matrix.fromRows H 1)ᵀ *
        Matrix.fromBlocks Q S Sᵀ R * Matrix.fromRows H 1).PosSemidef) ∧
      (-(M₀ + Uᵀ * Matrix.fromBlocks Q S Sᵀ R * U)).PosDef := by
  dsimp only
  let Hset : Set (Matrix (Fin 1) (Fin 1) ℝ) := {H | H 0 0 ∈ Set.Ioo (-1) 1}
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let U : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ :=
    Matrix.fromRows (Matrix.of ![![1, 0]]) (Matrix.of ![![0, 1]])
  refine ⟨⟨0, by simp⟩, ?_, ?_⟩
  · intro H hH ξ hξ hU
    have hcoord : ξ 0 = H 0 0 * ξ 1 := by
      have := congrFun hU 0
      simpa [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one] using this
    have hξ1_ne : ξ 1 ≠ 0 := by
      intro h1
      apply hξ
      ext i
      fin_cases i
      · simp [hcoord, h1]
      · exact h1
    have hquad : ξ ⬝ᵥ (M₀ *ᵥ ξ) = ((H 0 0) ^ 2 - 1) * (ξ 1) ^ 2 := by
      simp only [M₀, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hcoord]
      ring
    rw [hquad]
    have hlt1 : (H 0 0) ^ 2 < 1 := by nlinarith [hH.1, hH.2]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt1) (sq_pos_of_ne_zero hξ1_ne)
  · rintro ⟨Q, S, R, hH_psd, hLMI⟩
    let q₀ : ℝ := Q 0 0
    let s₀ : ℝ := S 0 0
    let r₀ : ℝ := R 0 0
    have hpoly_nonneg : ∀ t : ℝ, t ∈ Set.Ioo (-1) 1 → 0 ≤ q₀ * t ^ 2 + 2 * s₀ * t + r₀ := by
      intro t ht
      let Ht : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ t
      have hHt : Ht ∈ Hset := ht
      have hnonneg := (hH_psd Ht hHt).dotProduct_mulVec_nonneg (fun _ ↦ 1)
      simp only [star_trivial] at hnonneg
      rw [dotProduct_transpose_mul_mulVec, fromRows_one_mulVec] at hnonneg
      have hcalc :
          (Sum.elim (Ht *ᵥ fun _ ↦ 1) (fun _ ↦ 1)) ⬝ᵥ
            (Matrix.fromBlocks Q S Sᵀ R *ᵥ Sum.elim (Ht *ᵥ fun _ ↦ 1) (fun _ ↦ 1)) =
            q₀ * t ^ 2 + 2 * s₀ * t + r₀ := by
        simp [Ht, q₀, s₀, r₀, Matrix.mulVec, dotProduct]
        ring
      linarith
    have hlim : 0 ≤ q₀ + 2 * s₀ + r₀ := by
      have hcont : Continuous (fun t : ℝ ↦ q₀ * t ^ 2 + 2 * s₀ * t + r₀) := by fun_prop
      have hmem_cl : (1 : ℝ) ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
        exact ⟨by norm_num, le_refl 1⟩
      have hclosed : IsClosed {t : ℝ | 0 ≤ q₀ * t ^ 2 + 2 * s₀ * t + r₀} :=
        isClosed_le continuous_const hcont
      have hsub : closure (Set.Ioo (-1 : ℝ) 1) ⊆ {t : ℝ | 0 ≤ q₀ * t ^ 2 + 2 * s₀ * t + r₀} :=
        closure_minimal hpoly_nonneg hclosed
      have h1 := hsub hmem_cl
      simpa using h1
    have hξ : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hpos := hLMI.dotProduct_mulVec_pos hξ
    simp only [star_trivial] at hpos
    have hcalc2 :
        (![1, 1] : Fin 2 → ℝ) ⬝ᵥ
          ((-(M₀ + Uᵀ * Matrix.fromBlocks Q S Sᵀ R * U)) *ᵥ ![1, 1]) =
          -(q₀ + 2 * s₀ + r₀) := by
      simp [M₀, U, q₀, s₀, r₀, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.fromBlocks, Fin.sum_univ_two]
      ring
    linarith

end Witnesses

end RobustControl
