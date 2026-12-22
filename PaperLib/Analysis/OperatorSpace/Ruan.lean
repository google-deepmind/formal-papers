module

public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.Quantization

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import PaperLib.Analysis.OperatorSpace.CStarAlgebra
import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Ruan's Representation Theorem for Abstract Operator Spaces

This module proves Ruan's representation theorem (Ruan 1988): every abstract complex operator space
`E` admits a complex Hilbert space `H` (in the same universe `Type u`) and a completely isometric
continuous `ℂ`-linear map `i : E →L[ℂ] (H →L[ℂ] H)` (as well as a bundled linear isometry
`E →ₗᵢ[ℂ] (H →L[ℂ] H)` that is completely isometric).

## Main declarations

- `OperatorSpace.exists_completeLinearIsometry_clm`: every complex operator space `E : Type u`
  embeds via a complete linear isometry `E →L[ℂ] (H →L[ℂ] H)` into the bounded linear operators on
  a complex Hilbert space `H : Type u`.
- `OperatorSpace.exists_linearIsometry_completeLinearIsometry`: bundled `LinearIsometry` version
  `E →ₗᵢ[ℂ] (H →L[ℂ] H)` whose underlying continuous linear map is completely isometric.
- `OperatorSpace.exists_columnHilbert_fin_two_completeLinearIsometry_clm`: application to the
  column Hilbert operator space `PaperLib.ColumnHilbert (EuclideanSpace ℂ (Fin 2))`.

## References

* Samya Kumar Ray, *Unique operator space structures on a family of two dimensional Banach
  spaces*, arXiv:2610.04608 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology

namespace OperatorSpace

universe u

section RuanProof

/-! ### Step A: Single-Matrix Hahn–Banach Separation -/

private abbrev SepRaw (n : ℕ) (E : Type u) :=
  CStarMatrix (Fin n) (Fin n) ℂ × CStarMatrix (Fin n) (Fin n) ℂ × OpMatrix ℂ n n E

private abbrev SepSpace (n : ℕ) (E : Type u) := RestrictScalars ℝ ℂ (SepRaw n E)

private def mkSep {n : ℕ} {E : Type u} [NormedAddCommGroup E]
    (A B : CStarMatrix (Fin n) (Fin n) ℂ) (y : OpMatrix ℂ n n E) : SepSpace n E :=
  (RestrictScalars.addEquiv ℝ ℂ (SepRaw n E)).symm (A, B, y)

private lemma mkSep_zero {n : ℕ} {E : Type u} [NormedAddCommGroup E] :
    mkSep (n := n) (E := E) 0 0 0 = 0 := rfl

private lemma mkSep_add {n : ℕ} {E : Type u} [NormedAddCommGroup E]
    (A₁ A₂ B₁ B₂ : CStarMatrix (Fin n) (Fin n) ℂ) (y₁ y₂ : OpMatrix ℂ n n E) :
    mkSep A₁ B₁ y₁ + mkSep A₂ B₂ y₂ = mkSep (A₁ + A₂) (B₁ + B₂) (y₁ + y₂) := rfl

private lemma mkSep_sub {n : ℕ} {E : Type u} [NormedAddCommGroup E]
    (A₁ A₂ B₁ B₂ : CStarMatrix (Fin n) (Fin n) ℂ) (y₁ y₂ : OpMatrix ℂ n n E) :
    mkSep A₁ B₁ y₁ - mkSep A₂ B₂ y₂ = mkSep (A₁ - A₂) (B₁ - B₂) (y₁ - y₂) := rfl

private lemma mkSep_smul_real {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t : ℝ) (A B : CStarMatrix (Fin n) (Fin n) ℂ) (y : OpMatrix ℂ n n E) :
    t • mkSep A B y = mkSep ((t : ℂ) • A) ((t : ℂ) • B) ((t : ℂ) • y) := rfl

private lemma norm_mkSep {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (A B : CStarMatrix (Fin n) (Fin n) ℂ) (y : OpMatrix ℂ n n E) :
    ‖mkSep A B y‖ = max ‖A‖ (max ‖B‖ ‖y‖) := rfl

private def sepCone (n : ℕ) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] : Set (SepSpace n E) :=
  { v | ∃ (m : ℕ) (α : Matrix (Fin n) (Fin m) ℂ) (β : Matrix (Fin m) (Fin n) ℂ)
      (z : Matrix (Fin m) (Fin m) E),
      matrixNorm ℂ m m z ≤ 1 ∧
      v = mkSep ((2⁻¹ : ℂ) • CStarMatrix.ofMatrix (α * αᴴ))
                ((2⁻¹ : ℂ) • CStarMatrix.ofMatrix (βᴴ * β))
                (OpMatrix.ofMatrix (Matrix.opBimodule α z β)) }

private lemma zero_mem_sepCone (n : ℕ) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] : (0 : SepSpace n E) ∈ sepCone n E :=
  ⟨0, 0, 0, 0, by simp, by simp [mkSep_zero]⟩

private lemma cstarMatrix_ofMatrix_smul {m n : ℕ} (c : ℂ) (M : Matrix (Fin m) (Fin n) ℂ) :
    (CStarMatrix.ofMatrix (c • M) : CStarMatrix (Fin m) (Fin n) ℂ) =
      c • CStarMatrix.ofMatrix M := rfl

private lemma cstarMatrix_ofMatrix_sum {ι : Type*} {m n : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) ℂ) :
    (CStarMatrix.ofMatrix (∑ i ∈ s, f i) : CStarMatrix (Fin m) (Fin n) ℂ) =
      ∑ i ∈ s, CStarMatrix.ofMatrix (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

private lemma opMatrix_ofMatrix_sum {ι : Type*} {m n : ℕ} {E : Type u} [AddCommMonoid E]
    [Module ℂ E] (s : Finset ι) (f : ι → Matrix (Fin m) (Fin n) E) :
    (OpMatrix.ofMatrix (𝕜 := ℂ) (∑ i ∈ s, f i) : OpMatrix ℂ m n E) =
      ∑ i ∈ s, OpMatrix.ofMatrix (f i) :=
  map_sum (OpMatrix.ofMatrixₗ (𝕜 := ℂ) (m := m) (n := n) (E := E)) f s

private lemma smul_mem_sepCone {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] {t : ℝ} (ht : 0 ≤ t) {v : SepSpace n E} (hv : v ∈ sepCone n E) :
    t • v ∈ sepCone n E := by
  rcases hv with ⟨m, α, β, z, hz, rfl⟩
  refine ⟨m, (√t : ℂ) • α, (√t : ℂ) • β, z, hz, ?_⟩
  have hsq : (√t : ℂ) * star (√t : ℂ) = (t : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  have hsq' : star (√t : ℂ) * (√t : ℂ) = (t : ℂ) := by rw [mul_comm, hsq]
  have hsq'' : (√t : ℂ) * (√t : ℂ) = (t : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  have hα : ((√t : ℂ) • α) * ((√t : ℂ) • α)ᴴ = (t : ℂ) • (α * αᴴ) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  have hβ : ((√t : ℂ) • β)ᴴ * ((√t : ℂ) • β) = (t : ℂ) • (βᴴ * β) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq']
  have hz_eq : Matrix.opBimodule ((√t : ℂ) • α) z ((√t : ℂ) • β) =
      (t : ℂ) • Matrix.opBimodule α z β := by
    rw [Matrix.opBimodule_smul_left, Matrix.opBimodule_smul_right, smul_smul, hsq'']
  rw [mkSep_smul_real, hα, hβ, hz_eq, cstarMatrix_ofMatrix_smul, cstarMatrix_ofMatrix_smul,
    OpMatrix.ofMatrix_smul, smul_comm (t : ℂ) (2⁻¹ : ℂ), smul_comm (t : ℂ) (2⁻¹ : ℂ)]

private lemma add_mem_sepCone {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] {v₁ v₂ : SepSpace n E} (hv₁ : v₁ ∈ sepCone n E)
    (hv₂ : v₂ ∈ sepCone n E) : v₁ + v₂ ∈ sepCone n E := by
  rcases hv₁ with ⟨m₁, α₁, β₁, z₁, hz₁, rfl⟩
  rcases hv₂ with ⟨m₂, α₂, β₂, z₂, hz₂, rfl⟩
  let α : Matrix (Fin n) (Fin (m₁ + m₂)) ℂ :=
    Matrix.of fun i k ↦ Fin.addCases (α₁ i) (α₂ i) k
  let β : Matrix (Fin (m₁ + m₂)) (Fin n) ℂ :=
    Matrix.of fun k j ↦ Fin.addCases (fun k₁ ↦ β₁ k₁ j) (fun k₂ ↦ β₂ k₂ j) k
  let z : Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) E := Matrix.finBlockDiag z₁ z₂
  refine ⟨m₁ + m₂, α, β, z, ?_, ?_⟩
  · rw [ruan_blockDiag]
    exact max_le hz₁ hz₂
  · have hα : α * αᴴ = α₁ * α₁ᴴ + α₂ * α₂ᴴ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.of_apply,
        α]
      rw [Fin.sum_univ_add]; simp
    have hβ : βᴴ * β = β₁ᴴ * β₁ + β₂ᴴ * β₂ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.of_apply,
        β]
      rw [Fin.sum_univ_add]; simp
    have hz_eq : Matrix.opBimodule α z β =
        Matrix.opBimodule α₁ z₁ β₁ + Matrix.opBimodule α₂ z₂ β₂ := by
      ext i j
      simp only [Matrix.opBimodule_apply, Matrix.add_apply, Matrix.of_apply, α, β, z]
      rw [Fin.sum_univ_add]; simp_rw [Fin.sum_univ_add]; simp
    have hofA : (CStarMatrix.ofMatrix (α₁ * α₁ᴴ + α₂ * α₂ᴴ) : CStarMatrix (Fin n) (Fin n) ℂ) =
        CStarMatrix.ofMatrix (α₁ * α₁ᴴ) + CStarMatrix.ofMatrix (α₂ * α₂ᴴ) := rfl
    have hofB : (CStarMatrix.ofMatrix (β₁ᴴ * β₁ + β₂ᴴ * β₂) : CStarMatrix (Fin n) (Fin n) ℂ) =
        CStarMatrix.ofMatrix (β₁ᴴ * β₁) + CStarMatrix.ofMatrix (β₂ᴴ * β₂) := rfl
    rw [mkSep_add, hα, hβ, hz_eq, hofA, hofB, OpMatrix.ofMatrix_add, smul_add, smul_add]

private lemma convex_sepCone (n : ℕ) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] : Convex ℝ (sepCone n E) := fun _ hx _ hy _ _ ha hb _ ↦
  add_mem_sepCone (smul_mem_sepCone ha hx) (smul_mem_sepCone hb hy)

private lemma l2OpNorm_sq_eq_norm_mul_conjTranspose {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.l2OpNorm α ^ 2 = ‖(CStarMatrix.ofMatrix (α * αᴴ) : CStarMatrix (Fin m) (Fin m) ℂ)‖ := by
  set M : CStarMatrix (Fin m) (Fin n) ℂ := CStarMatrix.ofMatrix α
  have hnorm : Matrix.l2OpNorm α = ‖M‖ := by
    rw [← matrixNorm_self, ← CStarAlgebra.instOperatorSpace_eq_self, CStarAlgebra.matrixNorm_apply]
  have hmul : (CStarMatrix.ofMatrix (α * αᴴ) : CStarMatrix (Fin m) (Fin m) ℂ) =
      M * M.conjTranspose := by
    ext i j; simp [M, CStarMatrix.mul_apply, Matrix.mul_apply]
  rw [hnorm, hmul, CStarMatrix.norm_mul_conjTranspose]

private lemma l2OpNorm_sq_eq_norm_conjTranspose_mul {m n : ℕ} (β : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.l2OpNorm β ^ 2 = ‖(CStarMatrix.ofMatrix (βᴴ * β) : CStarMatrix (Fin n) (Fin n) ℂ)‖ := by
  set N : CStarMatrix (Fin m) (Fin n) ℂ := CStarMatrix.ofMatrix β
  have hnorm : Matrix.l2OpNorm β = ‖N‖ := by
    rw [← matrixNorm_self, ← CStarAlgebra.instOperatorSpace_eq_self, CStarAlgebra.matrixNorm_apply]
  have hmul : (CStarMatrix.ofMatrix (βᴴ * β) : CStarMatrix (Fin n) (Fin n) ℂ) =
      N.conjTranspose * N := by
    ext i j; simp [N, CStarMatrix.mul_apply, Matrix.mul_apply]
  rw [hnorm, hmul, CStarMatrix.norm_conjTranspose_mul]

private lemma norm_cstarMatrix_one {n : ℕ} (hn : 1 ≤ n) :
    ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : (1 : CStarMatrix (Fin n) (Fin n) ℂ) = CStarMatrix.ofMatrix 1 := by
    ext i j; simp [CStarMatrix.one_apply, Matrix.one_apply]
  rw [h1, ← CStarAlgebra.matrixNorm_apply, CStarAlgebra.instOperatorSpace_eq_self,
    matrixNorm_self, Matrix.l2OpNorm_one]

private lemma dist_sepCone_ge {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (hn : 1 ≤ n) (x : Matrix (Fin n) (Fin n) E)
    (hx : matrixNorm ℂ n n x = 1) {r : ℝ} (hr : 1 < r) :
    ∀ q ∈ sepCone n E,
      (r - 1) / 4 ≤
        ‖q - mkSep ((2⁻¹ : ℂ) • 1) ((2⁻¹ : ℂ) • 1) ((r : ℂ) • OpMatrix.ofMatrix x)‖ := by
  intro q hq
  rcases hq with ⟨m, α, β, z, hz, rfl⟩
  by_contra! hlt
  rw [mkSep_sub, norm_mkSep] at hlt
  have hA :
      ‖(2⁻¹ : ℂ) • CStarMatrix.ofMatrix (α * αᴴ) -
        (2⁻¹ : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ < (r - 1) / 4 :=
    (le_max_left _ _).trans_lt hlt
  have hB :
      ‖(2⁻¹ : ℂ) • CStarMatrix.ofMatrix (βᴴ * β) -
        (2⁻¹ : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ < (r - 1) / 4 :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hlt
  have hy : ‖OpMatrix.ofMatrix (Matrix.opBimodule α z β) - (r : ℂ) • OpMatrix.ofMatrix x‖ <
      (r - 1) / 4 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlt
  have h2inv : ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) := by norm_num
  have hA_sub : ‖(CStarMatrix.ofMatrix (α * αᴴ) : CStarMatrix (Fin n) (Fin n) ℂ) - 1‖ <
      (r - 1) / 2 := by
    rw [← smul_sub, norm_smul, h2inv] at hA; linarith
  have hB_sub : ‖(CStarMatrix.ofMatrix (βᴴ * β) : CStarMatrix (Fin n) (Fin n) ℂ) - 1‖ <
      (r - 1) / 2 := by
    rw [← smul_sub, norm_smul, h2inv] at hB; linarith
  have h1 : ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ = 1 := norm_cstarMatrix_one hn
  have hα_sq : Matrix.l2OpNorm α ^ 2 ≤ (r + 1) / 2 := by
    rw [l2OpNorm_sq_eq_norm_mul_conjTranspose]
    have htri := norm_add_le ((CStarMatrix.ofMatrix (α * αᴴ) : CStarMatrix (Fin n) (Fin n) ℂ) - 1) 1
    rw [sub_add_cancel] at htri; linarith
  have hβ_sq : Matrix.l2OpNorm β ^ 2 ≤ (r + 1) / 2 := by
    rw [l2OpNorm_sq_eq_norm_conjTranspose_mul]
    have htri := norm_add_le ((CStarMatrix.ofMatrix (βᴴ * β) : CStarMatrix (Fin n) (Fin n) ℂ) - 1) 1
    rw [sub_add_cancel] at htri; linarith
  have hαβ : Matrix.l2OpNorm α * Matrix.l2OpNorm β ≤ (r + 1) / 2 := by
    have hmul_sq : (Matrix.l2OpNorm α * Matrix.l2OpNorm β) ^ 2 ≤ ((r + 1) / 2) ^ 2 := by
      rw [mul_pow, sq ((r + 1) / 2)]
      exact mul_le_mul hα_sq hβ_sq (sq_nonneg _) (by linarith)
    exact (sq_le_sq₀ (mul_nonneg (Matrix.l2OpNorm_nonneg α) (Matrix.l2OpNorm_nonneg β))
      (by linarith)).mp hmul_sq
  have hy_norm : ‖OpMatrix.ofMatrix (𝕜 := ℂ) (Matrix.opBimodule α z β)‖ ≤ (r + 1) / 2 := by
    rw [OpMatrix.norm_ofMatrix]
    have hbi := (ruan_bimodule_le (𝕜 := ℂ) α z β).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz (Matrix.l2OpNorm_nonneg α)) (Matrix.l2OpNorm_nonneg β)
    rw [mul_one] at hbi
    exact hbi.trans hαβ
  have hrx : ‖(r : ℂ) • OpMatrix.ofMatrix (𝕜 := ℂ) x‖ = r := by
    rw [norm_smul, Complex.norm_of_nonneg (by linarith), OpMatrix.norm_ofMatrix, hx, mul_one]
  have htri_y := norm_add_le
    ((r : ℂ) • OpMatrix.ofMatrix (𝕜 := ℂ) x -
      OpMatrix.ofMatrix (𝕜 := ℂ) (Matrix.opBimodule α z β))
    (OpMatrix.ofMatrix (𝕜 := ℂ) (Matrix.opBimodule α z β))
  rw [sub_add_cancel, norm_sub_rev] at htri_y
  linarith

private lemma exists_sepFunctional {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (hn : 1 ≤ n) (x : Matrix (Fin n) (Fin n) E)
    (hx : matrixNorm ℂ n n x = 1) {r : ℝ} (hr : 1 < r) :
    ∃ f : StrongDual ℝ (SepSpace n E),
      (∀ a ∈ sepCone n E, f a ≤ 0) ∧
      0 < f (mkSep ((2⁻¹ : ℂ) • 1) ((2⁻¹ : ℂ) • 1) ((r : ℂ) • OpMatrix.ofMatrix x)) := by
  let p : SepSpace n E := mkSep ((2⁻¹ : ℂ) • 1) ((2⁻¹ : ℂ) • 1) ((r : ℂ) • OpMatrix.ofMatrix x)
  have hp_not_mem : p ∉ closure (sepCone n E) := by
    intro hp
    rw [Metric.mem_closure_iff] at hp
    obtain ⟨q, hq, hdist⟩ := hp ((r - 1) / 4) (by linarith)
    rw [dist_comm, dist_eq_norm] at hdist
    exact (dist_sepCone_ge hn x hx hr q hq).not_gt hdist
  have : LocallyConvexSpace ℝ (SepSpace n E) := NormedSpace.toLocallyConvexSpace
  obtain ⟨f, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point
    (convex_sepCone n E).closure isClosed_closure hp_not_mem
  have hu_pos : 0 < u := by
    have h0 := hlt 0 (subset_closure (zero_mem_sepCone n E))
    rw [f.map_zero] at h0
    exact h0
  refine ⟨f, fun a ha ↦ ?_, hu_pos.trans hgt⟩
  by_contra! hfa
  have hmul : ((u / f a : ℝ) • a) ∈ sepCone n E :=
    smul_mem_sepCone (div_nonneg hu_pos.le hfa.le) ha
  have h1 := hlt _ (subset_closure hmul)
  have h2 : f ((u / f a : ℝ) • a) = u := by
    rw [f.map_smul, smul_eq_mul]; exact div_mul_cancel₀ u hfa.ne'
  exact h1.ne h2

/-! ### Step B: Symmetrized States, Pre-GNS Completions, and Complete Contraction -/

private lemma cstarMatrix_real_smul {m n : ℕ} (t : ℝ) (M : CStarMatrix (Fin m) (Fin n) ℂ) :
    t • M = (t : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

private lemma opMatrix_real_smul {m n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t : ℝ) (y : OpMatrix ℂ m n E) : t • y = (t : ℂ) • y := by
  ext i j; simp [Complex.coe_smul]

private def realPartMap₁ {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (f : StrongDual ℝ (SepSpace n E)) :
    CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ where
  toFun A := f (mkSep A 0 0)
  map_add' A₁ A₂ := by rw [← f.map_add]; congr 1; simp [mkSep_add]
  map_smul' t A := by
    rw [← f.map_smul, RingHom.id_apply]; congr 1
    rw [mkSep_smul_real, smul_zero, smul_zero, cstarMatrix_real_smul]

private def realPartMap₂ {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (f : StrongDual ℝ (SepSpace n E)) :
    CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ where
  toFun B := f (mkSep 0 B 0)
  map_add' B₁ B₂ := by rw [← f.map_add]; congr 1; simp [mkSep_add]
  map_smul' t B := by
    rw [← f.map_smul, RingHom.id_apply]; congr 1
    rw [mkSep_smul_real, smul_zero, smul_zero, cstarMatrix_real_smul]

private def realPartMap₃ {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (f : StrongDual ℝ (SepSpace n E)) : OpMatrix ℂ n n E →ₗ[ℝ] ℝ where
  toFun y := f (mkSep 0 0 y)
  map_add' y₁ y₂ := by rw [← f.map_add]; congr 1; simp [mkSep_add]
  map_smul' t y := by
    rw [← f.map_smul, RingHom.id_apply]; congr 1
    rw [mkSep_smul_real, smul_zero, opMatrix_real_smul]

private structure PositiveMatrixFunctional (n : ℕ) where
  toLinearMap : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ
  map_star' : ∀ M, toLinearMap (star M) = star (toLinearMap M)
  pos_mul_conjTranspose' : ∀ (m : ℕ) (α : Matrix (Fin n) (Fin m) ℂ),
    0 ≤ (toLinearMap (CStarMatrix.ofMatrix (α * αᴴ))).re

private def positiveMatrixFunctionalOfReal {n : ℕ} (g : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ)
    (hg : ∀ (m : ℕ) (α : Matrix (Fin n) (Fin m) ℂ), g (CStarMatrix.ofMatrix (α * αᴴ)) ≤ 0) :
    PositiveMatrixFunctional n :=
  let g_sa : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ -g ((2⁻¹ : ℝ) • (M + star M))
      map_add' := fun M₁ M₂ ↦ by
        simp only [star_add]
        rw [add_add_add_comm, smul_add, g.map_add, neg_add]
      map_smul' := fun t M ↦ by
        simp only [star_smul, star_trivial, ← smul_add, smul_comm (2⁻¹ : ℝ) t, g.map_smul,
          smul_eq_mul, neg_mul_eq_mul_neg]
        rfl }
  have hg_sa_star (M : CStarMatrix (Fin n) (Fin n) ℂ) : g_sa (star M) = g_sa M := by
    simp [g_sa, add_comm]
  have hg_sa_sa {M : CStarMatrix (Fin n) (Fin n) ℂ} (hM : star M = M) : g_sa M = -g M := by
    change -g ((2⁻¹ : ℝ) • (M + star M)) = -g M
    rw [hM, ← two_smul ℝ M, smul_smul]; norm_num
  have hg_sa_skew {M : CStarMatrix (Fin n) (Fin n) ℂ} (hM : star M = M) :
      g_sa ((-Complex.I) • M) = 0 := by
    have hadd : (-Complex.I) • M + star ((-Complex.I) • M) = 0 := by
      rw [star_smul, hM, Complex.star_def, map_neg, Complex.conj_I, neg_neg, neg_smul,
        neg_add_cancel]
    change -g ((2⁻¹ : ℝ) • ((-Complex.I) • M + star ((-Complex.I) • M))) = 0
    rw [hadd, smul_zero, g.map_zero, neg_zero]
  have hsplit (c : ℂ) (M : CStarMatrix (Fin n) (Fin n) ℂ) :
      c • M = (c.re : ℝ) • M + (c.im : ℝ) • (Complex.I • M) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, cstarMatrix_real_smul, cstarMatrix_real_smul]
  { toLinearMap :=
      { toFun := fun M ↦ (g_sa M : ℂ) + Complex.I * (g_sa ((-Complex.I) • M) : ℂ)
        map_add' := fun M₁ M₂ ↦ by
          simp only [smul_add, g_sa.map_add, Complex.ofReal_add]; ring
        map_smul' := fun c M ↦ by
          have hI : (-Complex.I) • (Complex.I • M) = M := by rw [smul_smul]; simp
          have hnegI : Complex.I • M = (-1 : ℝ) • ((-Complex.I) • M) := by
            rw [cstarMatrix_real_smul]; simp
          have h1 : g_sa (c • M) = c.re * g_sa M - c.im * g_sa ((-Complex.I) • M) := by
            rw [hsplit c M, g_sa.map_add, g_sa.map_smul, g_sa.map_smul, hnegI, g_sa.map_smul]
            simp [smul_eq_mul, sub_eq_add_neg]
          have h2 : g_sa ((-Complex.I) • (c • M)) =
              c.re * g_sa ((-Complex.I) • M) + c.im * g_sa M := by
            have hcomm1 : (-Complex.I) • ((c.re : ℝ) • M) = (c.re : ℝ) • ((-Complex.I) • M) := by
              rw [cstarMatrix_real_smul, cstarMatrix_real_smul, smul_comm]
            have hcomm2 : (-Complex.I) • ((c.im : ℝ) • (Complex.I • M)) = (c.im : ℝ) • M := by
              rw [cstarMatrix_real_smul, smul_comm, hI, ← cstarMatrix_real_smul]
            rw [hsplit c M, smul_add, hcomm1, hcomm2, g_sa.map_add, g_sa.map_smul, g_sa.map_smul]
            simp [smul_eq_mul]
          rw [h1, h2]
          apply Complex.ext <;> simp }
    map_star' := fun M ↦ by
      have hstarI : (-Complex.I) • star M = star (Complex.I • M) := by
        rw [star_smul, Complex.star_def, Complex.conj_I]
      have hnegI : Complex.I • M = (-1 : ℝ) • ((-Complex.I) • M) := by
        rw [cstarMatrix_real_smul]; simp
      rw [LinearMap.coe_mk, AddHom.coe_mk, hg_sa_star, hstarI, hg_sa_star, hnegI, g_sa.map_smul]
      simp [Complex.conj_ofReal]
    pos_mul_conjTranspose' := fun m α ↦ by
      set M : CStarMatrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix (α * αᴴ)
      have hsa : star M = M := by
        ext i j; simp [M, CStarMatrix.star_apply, Matrix.mul_apply, mul_comm]
      have hre : ((g_sa M : ℂ) + Complex.I * (g_sa ((-Complex.I) • M) : ℂ)).re = -g M := by
        rw [hg_sa_skew hsa, hg_sa_sa hsa]; simp
      change 0 ≤ ((g_sa M : ℂ) + Complex.I * (g_sa ((-Complex.I) • M) : ℂ)).re
      rw [hre]; linarith [hg m α] }

private lemma positiveMatrixFunctionalOfReal_apply_mul_conjTranspose {n : ℕ}
    (g : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ)
    (hg : ∀ (m : ℕ) (α : Matrix (Fin n) (Fin m) ℂ), g (CStarMatrix.ofMatrix (α * αᴴ)) ≤ 0)
    {m : ℕ} (α : Matrix (Fin n) (Fin m) ℂ) :
    ((positiveMatrixFunctionalOfReal g hg).toLinearMap (CStarMatrix.ofMatrix (α * αᴴ))).re =
      -g (CStarMatrix.ofMatrix (α * αᴴ)) := by
  set M : CStarMatrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix (α * αᴴ)
  have hsa : star M = M := by
    ext i j; simp [M, CStarMatrix.star_apply, Matrix.mul_apply, mul_comm]
  have h2 : (2⁻¹ : ℝ) • (M + star M) = M := by
    rw [hsa, ← two_smul ℝ M, smul_smul]; norm_num
  simp only [positiveMatrixFunctionalOfReal, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, h2,
    add_zero]

private def complexifyOpFunctional {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : OpMatrix ℂ n n E →ₗ[ℝ] ℝ) : OpMatrix ℂ n n E →ₗ[ℂ] ℂ where
  toFun y := (h y : ℂ) - Complex.I * (h (Complex.I • y) : ℂ)
  map_add' y₁ y₂ := by simp only [smul_add, h.map_add, Complex.ofReal_add]; ring
  map_smul' c y := by
    have hsplit : c • y = (c.re : ℝ) • y + (c.im : ℝ) • (Complex.I • y) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul, opMatrix_real_smul, opMatrix_real_smul]
    have hI2 : Complex.I • (Complex.I • y) = (-1 : ℝ) • y := by
      rw [smul_smul, opMatrix_real_smul]; simp
    have h1 : h (c • y) = c.re * h y + c.im * h (Complex.I • y) := by
      rw [hsplit, h.map_add, h.map_smul, h.map_smul]; simp [smul_eq_mul]
    have h2 : h (Complex.I • (c • y)) = c.re * h (Complex.I • y) - c.im * h y := by
      have hcomm1 : Complex.I • ((c.re : ℝ) • y) = (c.re : ℝ) • (Complex.I • y) := by
        rw [opMatrix_real_smul, opMatrix_real_smul, smul_comm]
      have hcomm2 : Complex.I • ((c.im : ℝ) • (Complex.I • y)) = (-c.im : ℝ) • y := by
        rw [opMatrix_real_smul, smul_comm, hI2, ← opMatrix_real_smul, smul_smul, mul_neg_one]
      rw [hsplit, smul_add, hcomm1, hcomm2, h.map_add, h.map_smul, h.map_smul]
      simp [smul_eq_mul, sub_eq_add_neg]
    rw [h1, h2]
    apply Complex.ext <;> simp; ring

private lemma complexifyOpFunctional_re {n : ℕ} {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (h : OpMatrix ℂ n n E →ₗ[ℝ] ℝ) (y : OpMatrix ℂ n n E) :
    (complexifyOpFunctional h y).re = h y := by
  simp [complexifyOpFunctional]

private lemma amgm_from_quad {u a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → u ≤ 2⁻¹ * (t ^ 2 * a + t⁻¹ ^ 2 * b)) : u ≤ √(a * b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have h1 := h 1 zero_lt_one; norm_num at h1; rw [mul_zero, Real.sqrt_zero]; exact h1
    · by_contra! hgt
      rw [zero_mul, Real.sqrt_zero] at hgt
      let t : ℝ := √(b / u)
      have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hb_pos hgt)
      have h1 := h t ht
      have htsq : t ^ 2 = b / u := Real.sq_sqrt (div_pos hb_pos hgt).le
      rw [mul_zero, zero_add, inv_pow, htsq, inv_div, div_mul_cancel₀ _ hb_pos.ne'] at h1
      linarith
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · by_contra! hgt
      rw [mul_zero, Real.sqrt_zero] at hgt
      let t : ℝ := √(u / a)
      have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hgt ha_pos)
      have h1 := h t ht
      have htsq : t ^ 2 = u / a := Real.sq_sqrt (div_pos hgt ha_pos).le
      rw [mul_zero, add_zero, htsq, div_mul_cancel₀ _ ha_pos.ne'] at h1
      linarith
    · let t : ℝ := √(√(b / a))
      have ht : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hb_pos ha_pos))
      have h1 := h t ht
      have htsq : t ^ 2 = √(b / a) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have hprod1 : t ^ 2 * a = √(a * b) := by
        refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, htsq, Real.sq_sqrt (div_nonneg hb_pos.le ha_pos.le),
          Real.sq_sqrt (mul_nonneg ha_pos.le hb_pos.le)]
        field_simp
      have hprod2 : t⁻¹ ^ 2 * b = √(a * b) := by
        refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, inv_pow, htsq, inv_pow, Real.sq_sqrt (div_nonneg hb_pos.le ha_pos.le),
          Real.sq_sqrt (mul_nonneg ha_pos.le hb_pos.le)]
        field_simp
      rw [hprod1, hprod2] at h1
      linarith

private structure PreGNS {n : ℕ} (φ : PositiveMatrixFunctional n) where
  vec : Fin n → ℂ

private def colMat {n : ℕ} (u : Fin n → ℂ) : Matrix (Fin n) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ u i

private def rowMat {n : ℕ} (u : Fin n → ℂ) : Matrix (Fin 1) (Fin n) ℂ :=
  Matrix.of fun _ j ↦ u j

private def rankOneMat {n : ℕ} (u v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ star (u i) * v j

private lemma colMat_mul_conjTranspose {n : ℕ} (u v : Fin n → ℂ) :
    colMat (star ∘ u) * (colMat (star ∘ v))ᴴ = rankOneMat u v := by
  ext i j; simp [colMat, rankOneMat, Matrix.mul_apply]

private lemma rowMat_conjTranspose_mul {n : ℕ} (u v : Fin n → ℂ) :
    (rowMat u)ᴴ * rowMat v = rankOneMat u v := by
  ext i j; simp [rowMat, rankOneMat, Matrix.mul_apply]

private def preGNSEquiv {n : ℕ} (φ : PositiveMatrixFunctional n) : PreGNS φ ≃ (Fin n → ℂ) :=
  ⟨PreGNS.vec, PreGNS.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instAddCommGroupPreGNS {n : ℕ} (φ : PositiveMatrixFunctional n) :
    AddCommGroup (PreGNS φ) :=
  (preGNSEquiv φ).addCommGroup

private instance instModulePreGNS {n : ℕ} (φ : PositiveMatrixFunctional n) :
    Module ℂ (PreGNS φ) :=
  (preGNSEquiv φ).addEquiv.module ℂ

private lemma preGNS_add_vec {n : ℕ} (φ : PositiveMatrixFunctional n) (x y : PreGNS φ) :
    (x + y).vec = x.vec + y.vec := rfl

private lemma preGNS_smul_vec {n : ℕ} (φ : PositiveMatrixFunctional n) (c : ℂ) (x : PreGNS φ) :
    (c • x).vec = c • x.vec := rfl

private instance instPreInnerProductCorePreGNS {n : ℕ} (φ : PositiveMatrixFunctional n) :
    PreInnerProductSpace.Core ℂ (PreGNS φ) where
  inner x y := φ.toLinearMap (CStarMatrix.ofMatrix (rankOneMat x.vec y.vec))
  conj_inner_symm x y := by
    have hstar : star (CStarMatrix.ofMatrix (rankOneMat y.vec x.vec)) =
        CStarMatrix.ofMatrix (rankOneMat x.vec y.vec) := by
      ext i j; simp [CStarMatrix.star_apply, rankOneMat, mul_comm]
    change star (φ.toLinearMap (CStarMatrix.ofMatrix (rankOneMat y.vec x.vec))) = _
    rw [← φ.map_star', hstar]
  re_inner_nonneg x := by
    rw [← colMat_mul_conjTranspose]
    exact φ.pos_mul_conjTranspose' 1 (colMat (star ∘ x.vec))
  add_left x y z := by
    have hadd :
        (CStarMatrix.ofMatrix (rankOneMat (x + y).vec z.vec) : CStarMatrix (Fin n) (Fin n) ℂ) =
          CStarMatrix.ofMatrix (rankOneMat x.vec z.vec) +
            CStarMatrix.ofMatrix (rankOneMat y.vec z.vec) := by
      ext i j; simp [rankOneMat, preGNS_add_vec, add_mul]
    rw [hadd, φ.toLinearMap.map_add]
  smul_left x y r := by
    have hsmul :
        (CStarMatrix.ofMatrix (rankOneMat (r • x).vec y.vec) : CStarMatrix (Fin n) (Fin n) ℂ) =
          star r • CStarMatrix.ofMatrix (rankOneMat x.vec y.vec) := by
      ext i j; simp [rankOneMat, preGNS_smul_vec, mul_assoc]
    rw [hsmul, φ.toLinearMap.map_smul, smul_eq_mul, starRingEnd_apply]

private instance instSeminormedAddCommGroupPreGNS {n : ℕ} (φ : PositiveMatrixFunctional n) :
    SeminormedAddCommGroup (PreGNS φ) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (PreGNS φ) _ _ _
    (instPreInnerProductCorePreGNS φ)

private instance instInnerProductSpacePreGNS {n : ℕ} (φ : PositiveMatrixFunctional n) :
    InnerProductSpace ℂ (PreGNS φ) :=
  InnerProductSpace.ofCore (instPreInnerProductCorePreGNS φ)

private lemma preGNS_norm_sq {n : ℕ} {φ : PositiveMatrixFunctional n} (x : PreGNS φ) :
    ‖x‖ ^ 2 = (φ.toLinearMap (CStarMatrix.ofMatrix (rankOneMat x.vec x.vec))).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (φ.toLinearMap (CStarMatrix.ofMatrix (rankOneMat x.vec x.vec))).re = _
  rfl

private lemma sum_fin_ite_lt {p m : ℕ} (hp : p ≤ m) {M : Type*} [AddCommMonoid M]
    (f : Fin p → M) :
    (∑ k : Fin m, if hk : k.val < p then f ⟨k.val, hk⟩ else 0) = ∑ i : Fin p, f i := by
  have heq : p + (m - p) = m := Nat.add_sub_of_le hp
  rw [← Fintype.sum_equiv (finCongr heq)
    (fun x ↦ if hk : ((finCongr heq) x).val < p then f ⟨((finCongr heq) x).val, hk⟩ else 0)
    (fun k ↦ if hk : k.val < p then f ⟨k.val, hk⟩ else 0) fun _ ↦ rfl]
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin p, if hk : ((finCongr heq) (Fin.castAdd (m - p) i)).val < p then
      f ⟨((finCongr heq) (Fin.castAdd (m - p) i)).val, hk⟩ else 0) = ∑ i : Fin p, f i :=
    Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  have h2 : (∑ j : Fin (m - p), if hk : ((finCongr heq) (Fin.natAdd p j)).val < p then
      f ⟨((finCongr heq) (Fin.natAdd p j)).val, hk⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with hk
      · exact absurd hk (by simp)
      · rfl
  rw [h1, h2, add_zero]

private structure LocalDualData (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] where
  n : ℕ
  φ₁ : PositiveMatrixFunctional n
  φ₂ : PositiveMatrixFunctional n
  Ψ : OpMatrix ℂ n n E →ₗ[ℂ] ℂ
  amgm : ∀ (m : ℕ) (α : Matrix (Fin n) (Fin m) ℂ) (β : Matrix (Fin m) (Fin n) ℂ)
    (z : Matrix (Fin m) (Fin m) E), matrixNorm ℂ m m z ≤ 1 →
    ‖Ψ (OpMatrix.ofMatrix (Matrix.opBimodule α z β))‖ ≤
      √((φ₁.toLinearMap (CStarMatrix.ofMatrix (α * αᴴ))).re *
        (φ₂.toLinearMap (CStarMatrix.ofMatrix (βᴴ * β))).re)

private abbrev LocalH₁ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    (D : LocalDualData E) : Type :=
  UniformSpace.Completion (PreGNS D.φ₁)

private abbrev LocalH₂ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    (D : LocalDualData E) : Type :=
  UniformSpace.Completion (PreGNS D.φ₂)

private def localB {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    (D : LocalDualData E) (v : E) (u₁ : PreGNS D.φ₁) (u₂ : PreGNS D.φ₂) : ℂ :=
  D.Ψ (OpMatrix.ofMatrix (Matrix.opBimodule (colMat (star ∘ u₁.vec))
    (Matrix.of fun (_ _ : Fin 1) ↦ v) (rowMat u₂.vec)))

private lemma localB_add_v {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) (v₁ v₂ : E) (u₁ : PreGNS D.φ₁)
    (u₂ : PreGNS D.φ₂) : localB D (v₁ + v₂) u₁ u₂ = localB D v₁ u₁ u₂ + localB D v₂ u₁ u₂ := by
  have hmat : (Matrix.of fun (_ _ : Fin 1) ↦ v₁ + v₂) =
      (Matrix.of fun _ _ ↦ v₁) + (Matrix.of fun _ _ ↦ v₂) := by ext; rfl
  simp only [localB, hmat, Matrix.opBimodule_add_mid, OpMatrix.ofMatrix_add, map_add]

private lemma localB_smul_v {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) (c : ℂ) (v : E) (u₁ : PreGNS D.φ₁)
    (u₂ : PreGNS D.φ₂) : localB D (c • v) u₁ u₂ = c * localB D v u₁ u₂ := by
  have hmat : (Matrix.of fun (_ _ : Fin 1) ↦ c • v) =
      c • (Matrix.of fun _ _ ↦ v) := by ext; rfl
  simp only [localB, hmat, Matrix.opBimodule_smul_mid, OpMatrix.ofMatrix_smul, map_smul,
    smul_eq_mul]

private lemma localB_add_left {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) (v : E) (u₁ u₁' : PreGNS D.φ₁)
    (u₂ : PreGNS D.φ₂) : localB D v (u₁ + u₁') u₂ = localB D v u₁ u₂ + localB D v u₁' u₂ := by
  have hcol : colMat (star ∘ (u₁ + u₁').vec) =
      colMat (star ∘ u₁.vec) + colMat (star ∘ u₁'.vec) := by
    ext i _; simp [colMat, preGNS_add_vec]
  simp only [localB, hcol, Matrix.opBimodule_add_left, OpMatrix.ofMatrix_add, map_add]

private lemma localB_smul_left {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) (v : E) (c : ℂ) (u₁ : PreGNS D.φ₁)
    (u₂ : PreGNS D.φ₂) : localB D v (c • u₁) u₂ = star c * localB D v u₁ u₂ := by
  have hcol : colMat (star ∘ (c • u₁).vec) = star c • colMat (star ∘ u₁.vec) := by
    ext i _; simp [colMat, preGNS_smul_vec]
  simp only [localB, hcol, Matrix.opBimodule_smul_left, OpMatrix.ofMatrix_smul, map_smul,
    smul_eq_mul]

private lemma localB_add_right {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) (v : E) (u₁ : PreGNS D.φ₁)
    (u₂ u₂' : PreGNS D.φ₂) : localB D v u₁ (u₂ + u₂') = localB D v u₁ u₂ + localB D v u₁ u₂' := by
  have hrow : rowMat (u₂ + u₂').vec = rowMat u₂.vec + rowMat u₂'.vec := by
    ext _ j; simp [rowMat, preGNS_add_vec]
  simp only [localB, hrow, Matrix.opBimodule_add_right, OpMatrix.ofMatrix_add, map_add]

private lemma localB_smul_right {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) (v : E) (u₁ : PreGNS D.φ₁) (c : ℂ)
    (u₂ : PreGNS D.φ₂) : localB D v u₁ (c • u₂) = c * localB D v u₁ u₂ := by
  have hrow : rowMat (c • u₂).vec = c • rowMat u₂.vec := by
    ext _ j; simp [rowMat, preGNS_smul_vec]
  simp only [localB, hrow, Matrix.opBimodule_smul_right, OpMatrix.ofMatrix_smul, map_smul,
    smul_eq_mul]

private lemma localB_bound {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) (v : E) (u₁ : PreGNS D.φ₁) (u₂ : PreGNS D.φ₂) :
    ‖localB D v u₁ u₂‖ ≤ ‖v‖ * ‖u₁‖ * ‖u₂‖ := by
  by_cases hv : v = 0
  · subst hv
    have h0 : localB D 0 u₁ u₂ = 0 := by simpa [zero_smul] using localB_smul_v D 0 0 u₁ u₂
    simp [h0]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let z : Matrix (Fin 1) (Fin 1) E := Matrix.of fun _ _ ↦ (‖v‖⁻¹ : ℂ) • v
    have hz : matrixNorm ℂ 1 1 z ≤ 1 := by
      rw [matrixNorm_one_one_eq]
      change ‖(‖v‖⁻¹ : ℂ) • v‖ ≤ 1
      rw [norm_smul, norm_inv, Complex.norm_of_nonneg hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
    have ham := D.amgm 1 (colMat (star ∘ u₁.vec)) (rowMat u₂.vec) z hz
    rw [colMat_mul_conjTranspose, rowMat_conjTranspose_mul, ← preGNS_norm_sq u₁,
      ← preGNS_norm_sq u₂, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at ham
    have hB_scale : localB D v u₁ u₂ = (‖v‖ : ℂ) * D.Ψ (OpMatrix.ofMatrix
        (Matrix.opBimodule (colMat (star ∘ u₁.vec)) z (rowMat u₂.vec))) := by
      have hmat : (Matrix.of fun (_ _ : Fin 1) ↦ v) = (‖v‖ : ℂ) • z := by
        ext; simp [z, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne')]
      simp only [localB, hmat, Matrix.opBimodule_smul_mid, OpMatrix.ofMatrix_smul, map_smul,
        smul_eq_mul]
    rw [hB_scale, norm_mul, Complex.norm_of_nonneg hv_pos.le]
    calc ‖v‖ * ‖D.Ψ (OpMatrix.ofMatrix
          (Matrix.opBimodule (colMat (star ∘ u₁.vec)) z (rowMat u₂.vec)))‖
        ≤ ‖v‖ * (‖u₁‖ * ‖u₂‖) := mul_le_mul_of_nonneg_left ham hv_pos.le
      _ = ‖v‖ * ‖u₁‖ * ‖u₂‖ := by ring

private def localL1 {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    (D : LocalDualData E) (v : E) (u₂ : PreGNS D.φ₂) : PreGNS D.φ₁ →ₗ[ℂ] ℂ where
  toFun u₁ := star (localB D v u₁ u₂)
  map_add' a b := by rw [localB_add_left, star_add]
  map_smul' c a := by rw [localB_smul_left, star_mul', star_star]; rfl

private lemma localL1_bound {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) (v : E) (u₂ : PreGNS D.φ₂) (a : PreGNS D.φ₁) :
    ‖localL1 D v u₂ a‖ ≤ (‖v‖ * ‖u₂‖) * ‖(a : LocalH₁ D)‖ := by
  change ‖star (localB D v a u₂)‖ ≤ (‖v‖ * ‖u₂‖) * ‖(a : LocalH₁ D)‖
  rw [norm_star, UniformSpace.Completion.norm_coe]
  exact (localB_bound D v a u₂).trans_eq (by ring)

private def localDualVec {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) (v : E) (u₂ : PreGNS D.φ₂) : LocalH₁ D :=
  (InnerProductSpace.toDual ℂ (LocalH₁ D)).symm ((localL1 D v u₂).extendOfNorm
    (UniformSpace.Completion.toComplₗᵢ : PreGNS D.φ₁ →ₗᵢ[ℂ] LocalH₁ D).toLinearMap)

private lemma localDualVec_inner {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) (v : E) (u₁ : PreGNS D.φ₁) (u₂ : PreGNS D.φ₂) :
    ⟪(u₁ : LocalH₁ D), localDualVec D v u₂⟫_ℂ = localB D v u₁ u₂ := by
  let e₁ := (UniformSpace.Completion.toComplₗᵢ : PreGNS D.φ₁ →ₗᵢ[ℂ] LocalH₁ D).toLinearMap
  have he₁ : DenseRange e₁ := UniformSpace.Completion.denseRange_coe
  have hcoe : (u₁ : LocalH₁ D) = e₁ u₁ := rfl
  change ⟪(u₁ : LocalH₁ D),
      (InnerProductSpace.toDual ℂ (LocalH₁ D)).symm ((localL1 D v u₂).extendOfNorm e₁)⟫_ℂ = _
  rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply, hcoe,
    (localL1 D v u₂).extendOfNorm_eq he₁ ⟨‖v‖ * ‖u₂‖, localL1_bound D v u₂⟩ u₁]
  simp [localL1]

private lemma localDualVec_norm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) (v : E) (u₂ : PreGNS D.φ₂) :
    ‖localDualVec D v u₂‖ ≤ ‖v‖ * ‖u₂‖ := by
  let e₁ := (UniformSpace.Completion.toComplₗᵢ : PreGNS D.φ₁ →ₗᵢ[ℂ] LocalH₁ D).toLinearMap
  have he₁ : DenseRange e₁ := UniformSpace.Completion.denseRange_coe
  change ‖(InnerProductSpace.toDual ℂ (LocalH₁ D)).symm
    ((localL1 D v u₂).extendOfNorm e₁)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact LinearMap.opNorm_extendOfNorm_le he₁ (mul_nonneg (norm_nonneg v) (norm_nonneg u₂))
    (localL1_bound D v u₂)

private lemma localH1_ext {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    (D : LocalDualData E) {ξ η : LocalH₁ D}
    (h : ∀ u₁ : PreGNS D.φ₁, ⟪(u₁ : LocalH₁ D), ξ⟫_ℂ = ⟪(u₁ : LocalH₁ D), η⟫_ℂ) : ξ = η := by
  refine ext_inner_left ℂ fun z ↦ ?_
  exact UniformSpace.Completion.denseRange_coe.induction_on z
    (isClosed_eq (by fun_prop) (by fun_prop)) h

private def localL2 {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    (D : LocalDualData E) (v : E) : PreGNS D.φ₂ →ₗ[ℂ] LocalH₁ D where
  toFun := localDualVec D v
  map_add' a b := localH1_ext D fun u₁ ↦ by
    rw [inner_add_right, localDualVec_inner, localDualVec_inner, localDualVec_inner,
      localB_add_right]
  map_smul' c a := localH1_ext D fun u₁ ↦ by
    rw [inner_smul_right, localDualVec_inner, localDualVec_inner, localB_smul_right]; rfl

private lemma localL2_bound {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) (v : E) (a : PreGNS D.φ₂) :
    ‖localL2 D v a‖ ≤ ‖v‖ * ‖(a : LocalH₂ D)‖ := by
  change ‖localDualVec D v a‖ ≤ ‖v‖ * ‖(a : LocalH₂ D)‖
  rw [UniformSpace.Completion.norm_coe]
  exact localDualVec_norm D v a

private def localT₀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    (D : LocalDualData E) (v : E) : LocalH₂ D →L[ℂ] LocalH₁ D :=
  (localL2 D v).extendOfNorm
    (UniformSpace.Completion.toComplₗᵢ : PreGNS D.φ₂ →ₗᵢ[ℂ] LocalH₂ D).toLinearMap

private lemma localT₀_inner {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) (v : E) (u₁ : PreGNS D.φ₁) (u₂ : PreGNS D.φ₂) :
    ⟪(u₁ : LocalH₁ D), localT₀ D v (u₂ : LocalH₂ D)⟫_ℂ = localB D v u₁ u₂ := by
  let e₂ := (UniformSpace.Completion.toComplₗᵢ : PreGNS D.φ₂ →ₗᵢ[ℂ] LocalH₂ D).toLinearMap
  have he₂ : DenseRange e₂ := UniformSpace.Completion.denseRange_coe
  have hcoe : (u₂ : LocalH₂ D) = e₂ u₂ := rfl
  change ⟪(u₁ : LocalH₁ D), (localL2 D v).extendOfNorm e₂ (u₂ : LocalH₂ D)⟫_ℂ = _
  rw [hcoe, (localL2 D v).extendOfNorm_eq he₂ ⟨‖v‖, localL2_bound D v⟩ u₂]
  exact localDualVec_inner D v u₁ u₂

private lemma localT₀_norm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    (D : LocalDualData E) (v : E) : ‖localT₀ D v‖ ≤ ‖v‖ :=
  LinearMap.opNorm_extendOfNorm_le UniformSpace.Completion.denseRange_coe (norm_nonneg v)
    (localL2_bound D v)

private lemma localH2_ext {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    (D : LocalDualData E) {A B : LocalH₂ D →L[ℂ] LocalH₁ D}
    (h : ∀ u₂ : PreGNS D.φ₂, A (u₂ : LocalH₂ D) = B (u₂ : LocalH₂ D)) : A = B := by
  ext z
  exact UniformSpace.Completion.denseRange_coe.induction_on z
    (isClosed_eq A.continuous B.continuous) h

private def localT {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    (D : LocalDualData E) : E →L[ℂ] (LocalH₂ D →L[ℂ] LocalH₁ D) :=
  LinearMap.mkContinuous
    { toFun := localT₀ D
      map_add' := fun v₁ v₂ ↦ localH2_ext D fun u₂ ↦ localH1_ext D fun u₁ ↦ by
        simp only [add_apply, inner_add_right, localT₀_inner, localB_add_v]
      map_smul' := fun c v ↦ localH2_ext D fun u₂ ↦ localH1_ext D fun u₁ ↦ by
        simp only [RingHom.id_apply, smul_apply, inner_smul_right, localT₀_inner, localB_smul_v] }
    1 (fun v ↦ by rw [one_mul]; exact localT₀_norm D v)

private lemma localT_apply {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    (D : LocalDualData E) (v : E) : localT D v = localT₀ D v := rfl

private abbrev LocalH {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    (D : LocalDualData E) : Type :=
  WithLp 2 (LocalH₁ D × LocalH₂ D)

private def localS {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
    (D : LocalDualData E) : E →L[ℂ] (LocalH D →L[ℂ] LocalH D) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ContinuousLinearMap.blockOp 0 (localT D v) 0 0
      map_add' := fun v₁ v₂ ↦ by rw [map_add, ← ContinuousLinearMap.blockOp_add]; simp
      map_smul' := fun c v ↦ by
        rw [map_smul, RingHom.id_apply, ← ContinuousLinearMap.blockOp_smul]; simp }
    1 (fun v ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun ξ ↦ ?_
      have hSξ :
          ‖ContinuousLinearMap.blockOp (0 : LocalH₁ D →L[ℂ] LocalH₁ D) (localT D v) 0
            (0 : LocalH₂ D →L[ℂ] LocalH₂ D) ξ‖ = ‖localT D v ξ.snd‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      have hξ_snd : ‖ξ.snd‖ ≤ ‖ξ‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖ξ.fst‖]
      change ‖ContinuousLinearMap.blockOp 0 (localT D v) 0 0 ξ‖ ≤ _
      rw [hSξ]
      exact ((localT D v).le_opNorm ξ.snd).trans
        (mul_le_mul (localT₀_norm D v) hξ_snd (norm_nonneg _) (norm_nonneg v)))

private lemma norm_blockCLM_localS_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) (p q : ℕ) (y : Matrix (Fin p) (Fin q) E) :
    ‖ContinuousLinearMap.blockCLM (y.map (localS D))‖ =
      ‖ContinuousLinearMap.blockCLM (y.map (localT D))‖ := by
  have happly (ξ : PiLp 2 fun _ : Fin q ↦ LocalH D) :
      ‖ContinuousLinearMap.blockCLM (y.map (localS D)) ξ‖ =
        ‖ContinuousLinearMap.blockCLM (y.map (localT D))
          (WithLp.toLp 2 fun j ↦ (ξ j).snd)‖ := by
    let ξ₂ : PiLp 2 fun _ : Fin q ↦ LocalH₂ D := WithLp.toLp 2 fun j ↦ (ξ j).snd
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ContinuousLinearMap.blockCLM (y.map (localS D)) ξ i =
        WithLp.toLp 2
          (ContinuousLinearMap.blockCLM (y.map (localT D)) ξ₂ i, (0 : LocalH₂ D)) := by
      simp only [ContinuousLinearMap.blockCLM_apply, Matrix.map_apply]
      apply WithLp.ofLp_injective 2
      rw [WithLp.ofLp_sum]
      ext <;> simp [localS, ξ₂, Prod.fst_sum, Prod.snd_sum]
    change ‖ContinuousLinearMap.blockCLM (y.map (localS D)) ξ i‖ ^ 2 =
      ‖ContinuousLinearMap.blockCLM (y.map (localT D)) ξ₂ i‖ ^ 2
    rw [hi, WithLp.prod_norm_sq_eq_of_L2]; simp
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
    let ξ₂ : PiLp 2 fun _ : Fin q ↦ LocalH₂ D := WithLp.toLp 2 fun j ↦ (ξ j).snd
    have hξ₂ : ‖ξ₂‖ ≤ ‖ξ‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change ‖(ξ j).snd‖ ^ 2 ≤ ‖ξ j‖ ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(ξ j).fst‖]
    rw [happly ξ]
    exact ((ContinuousLinearMap.blockCLM (y.map (localT D))).le_opNorm ξ₂).trans
      (mul_le_mul_of_nonneg_left hξ₂ (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η ↦ ?_
    let ξ : PiLp 2 fun _ : Fin q ↦ LocalH D :=
      WithLp.toLp 2 fun j ↦ WithLp.toLp 2 ((0 : LocalH₁ D), η j)
    have hξ : ‖ξ‖ = ‖η‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [PiLp.norm_sq_eq_of_L2, ξ]
    have hle := (ContinuousLinearMap.blockCLM (y.map (localS D))).le_opNorm ξ
    rw [happly ξ, show (WithLp.toLp 2 fun j ↦ (ξ j).snd) = η from rfl, hξ] at hle
    exact hle

private lemma preGNS_pi_norm_sq_sum {n p : ℕ} {φ : PositiveMatrixFunctional n}
    (ξ : Fin p → PreGNS φ) :
    (φ.toLinearMap (CStarMatrix.ofMatrix
      (∑ i : Fin p, rankOneMat (ξ i).vec (ξ i).vec))).re =
      ‖(WithLp.toLp 2 (fun i ↦ (ξ i : UniformSpace.Completion (PreGNS φ))) :
        PiLp 2 (fun _ : Fin p ↦ UniformSpace.Completion (PreGNS φ)))‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, cstarMatrix_ofMatrix_sum, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ = ‖(ξ i : UniformSpace.Completion (PreGNS φ))‖ ^ 2
  rw [UniformSpace.Completion.norm_coe, preGNS_norm_sq]

private lemma norm_blockCLM_localT_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) {p q : ℕ} (y : Matrix (Fin p) (Fin q) E)
    (hy : matrixNorm ℂ p q y ≤ 1) :
    ‖ContinuousLinearMap.blockCLM (y.map (localT D))‖ ≤ 1 := by
  let B := ContinuousLinearMap.blockCLM (y.map (localT D))
  have hinner_dense : ∀ (ξ₁ : Fin p → PreGNS D.φ₁) (ξ₂ : Fin q → PreGNS D.φ₂),
      ‖⟪WithLp.toLp 2 (fun i ↦ (ξ₁ i : LocalH₁ D)),
          B (WithLp.toLp 2 (fun j ↦ (ξ₂ j : LocalH₂ D)))⟫_ℂ‖ ≤
        ‖(WithLp.toLp 2 (fun i ↦ (ξ₁ i : LocalH₁ D)) : PiLp 2 (fun _ : Fin p ↦ LocalH₁ D))‖ *
          ‖(WithLp.toLp 2 (fun j ↦ (ξ₂ j : LocalH₂ D)) : PiLp 2 (fun _ : Fin q ↦ LocalH₂ D))‖ := by
    intro ξ₁ ξ₂
    let m := max p q
    let z := padMatrix (le_max_left p q) (le_max_right p q) y
    have hz : matrixNorm ℂ m m z ≤ 1 := by simpa [z] using hy
    let α : Matrix (Fin D.n) (Fin m) ℂ :=
      Matrix.of fun a k ↦ if hk : k.val < p then star ((ξ₁ ⟨k.val, hk⟩).vec a) else 0
    let β : Matrix (Fin m) (Fin D.n) ℂ :=
      Matrix.of fun l b ↦ if hl : l.val < q then (ξ₂ ⟨l.val, hl⟩).vec b else 0
    have hbimod : Matrix.opBimodule α z β = ∑ i : Fin p, ∑ j : Fin q,
        Matrix.opBimodule (colMat (star ∘ (ξ₁ i).vec)) (Matrix.of fun _ _ ↦ y i j)
          (rowMat (ξ₂ j).vec) := by
      ext a b
      simp only [Matrix.opBimodule_apply, Matrix.sum_apply, Matrix.of_apply, colMat, rowMat,
        Fin.sum_univ_one, Function.comp_apply]
      have hl (k : Fin m) :
          (∑ l : Fin m, (α a k * β l b) • z k l) =
            if hk : k.val < p then
              ∑ j : Fin q, (star ((ξ₁ ⟨k.val, hk⟩).vec a) * (ξ₂ j).vec b) • y ⟨k.val, hk⟩ j
            else 0 := by
        by_cases hk : k.val < p
        · simp only [hk, ↓reduceDIte]
          have hterm (l : Fin m) :
              (α a k * β l b) • z k l =
                if hl' : l.val < q then
                  (star ((ξ₁ ⟨k.val, hk⟩).vec a) *
                      (ξ₂ ⟨l.val, hl'⟩).vec b) • y ⟨k.val, hk⟩ ⟨l.val, hl'⟩
                else 0 := by
            by_cases hl' : l.val < q
            · simp [α, β, z, hk, hl', padMatrix_apply]
            · simp [β, hl']
          rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
          exact sum_fin_ite_lt (le_max_right p q)
            (fun j ↦ (star ((ξ₁ ⟨k.val, hk⟩).vec a) * (ξ₂ j).vec b) • y ⟨k.val, hk⟩ j)
        · simp [α, hk]
      rw [Finset.sum_congr rfl fun k _ ↦ hl k]
      exact sum_fin_ite_lt (le_max_left p q)
        (fun i ↦ ∑ j : Fin q, (star ((ξ₁ i).vec a) * (ξ₂ j).vec b) • y i j)
    have hα_sum : α * αᴴ = ∑ i : Fin p, rankOneMat (ξ₁ i).vec (ξ₁ i).vec := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, rankOneMat,
        Matrix.of_apply]
      rw [Finset.sum_congr rfl fun k _ ↦
        show α a k * star (α b k) =
            if hk : k.val < p then star ((ξ₁ ⟨k.val, hk⟩).vec a) * (ξ₁ ⟨k.val, hk⟩).vec b else 0 by
          by_cases hk : k.val < p <;> simp [α, hk]]
      exact sum_fin_ite_lt (le_max_left p q)
        (fun i ↦ star ((ξ₁ i).vec a) * (ξ₁ i).vec b)
    have hβ_sum : βᴴ * β = ∑ j : Fin q, rankOneMat (ξ₂ j).vec (ξ₂ j).vec := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, rankOneMat,
        Matrix.of_apply]
      rw [Finset.sum_congr rfl fun l _ ↦
        show star (β l a) * β l b =
            if hl : l.val < q then star ((ξ₂ ⟨l.val, hl⟩).vec a) * (ξ₂ ⟨l.val, hl⟩).vec b else 0 by
          by_cases hl : l.val < q <;> simp [β, hl]]
      exact sum_fin_ite_lt (le_max_right p q)
        (fun j ↦ star ((ξ₂ j).vec a) * (ξ₂ j).vec b)
    have hinner_eq : ⟪WithLp.toLp 2 (fun i ↦ (ξ₁ i : LocalH₁ D)),
        B (WithLp.toLp 2 (fun j ↦ (ξ₂ j : LocalH₂ D)))⟫_ℂ =
        D.Ψ (OpMatrix.ofMatrix (Matrix.opBimodule α z β)) := by
      simp only [PiLp.inner_apply, B, ContinuousLinearMap.blockCLM_apply, Matrix.map_apply,
        inner_sum, localT_apply]
      simp_rw [localT₀_inner]
      simp only [localB, hbimod, opMatrix_ofMatrix_sum, map_sum]
    have hnorm1 : (D.φ₁.toLinearMap (CStarMatrix.ofMatrix (α * αᴴ))).re =
        ‖(WithLp.toLp 2 (fun i ↦ (ξ₁ i : LocalH₁ D)) :
          PiLp 2 (fun _ : Fin p ↦ LocalH₁ D))‖ ^ 2 := by
      rw [hα_sum, preGNS_pi_norm_sq_sum]
    have hnorm2 : (D.φ₂.toLinearMap (CStarMatrix.ofMatrix (βᴴ * β))).re =
        ‖(WithLp.toLp 2 (fun j ↦ (ξ₂ j : LocalH₂ D)) :
          PiLp 2 (fun _ : Fin q ↦ LocalH₂ D))‖ ^ 2 := by
      rw [hβ_sum, preGNS_pi_norm_sq_sum]
    rw [hinner_eq]
    have ham := D.amgm m α β z hz
    rw [hnorm1, hnorm2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at ham
    exact ham
  have hdense₁ : DenseRange (fun ξ₁ : Fin p → PreGNS D.φ₁ ↦
      (WithLp.toLp 2 (fun i ↦ (ξ₁ i : LocalH₁ D)) : PiLp 2 (fun _ : Fin p ↦ LocalH₁ D))) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin p ↦ LocalH₁ D)).symm.surjective.denseRange.comp
      (DenseRange.piMap fun _ ↦ UniformSpace.Completion.denseRange_coe)
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin p ↦ LocalH₁ D)).symm.continuous
  have hdense₂ : DenseRange (fun ξ₂ : Fin q → PreGNS D.φ₂ ↦
      (WithLp.toLp 2 (fun j ↦ (ξ₂ j : LocalH₂ D)) : PiLp 2 (fun _ : Fin q ↦ LocalH₂ D))) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin q ↦ LocalH₂ D)).symm.surjective.denseRange.comp
      (DenseRange.piMap fun _ ↦ UniformSpace.Completion.denseRange_coe)
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin q ↦ LocalH₂ D)).symm.continuous
  have hinner_all : ∀ (ζ₁ : PiLp 2 (fun _ : Fin p ↦ LocalH₁ D))
      (ζ₂ : PiLp 2 (fun _ : Fin q ↦ LocalH₂ D)), ‖⟪ζ₁, B ζ₂⟫_ℂ‖ ≤ ‖ζ₁‖ * ‖ζ₂‖ := fun ζ₁ ζ₂ ↦ by
    refine hdense₂.induction_on ζ₂ (isClosed_le (by fun_prop) (by fun_prop)) fun ξ₂ ↦ ?_
    exact hdense₁.induction_on ζ₁ (isClosed_le (by fun_prop) (by fun_prop)) fun ξ₁ ↦
      hinner_dense ξ₁ ξ₂
  refine ContinuousLinearMap.opNorm_le_bound B zero_le_one fun ζ ↦ ?_
  rw [one_mul]
  by_cases h0 : B ζ = 0
  · simp [h0]
  · have hpos : 0 < ‖B ζ‖ := norm_pos_iff.mpr h0
    have h1 := hinner_all (B ζ) ζ
    have hnorm_sq : ‖⟪B ζ, B ζ⟫_ℂ‖ = ‖B ζ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    rw [hnorm_sq, sq] at h1
    exact le_of_mul_le_mul_left h1 hpos

private lemma isCompleteContraction_localS {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (D : LocalDualData E) : (localS D).IsCompleteContraction ℂ := by
  rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
  intro p q y
  rw [ContinuousLinearMap.matrixNorm_apply, norm_blockCLM_localS_eq]
  by_cases hy0 : matrixNorm ℂ p q y = 0
  · rw [hy0]
    have hy_zero : y = 0 := (matrixNorm_eq_zero_iff y).mp hy0
    subst hy_zero
    rw [show ContinuousLinearMap.blockCLM ((0 : Matrix (Fin p) (Fin q) E).map (localT D)) = 0 by
      ext ξ i; simp, norm_zero]
  · have hy_pos : 0 < matrixNorm ℂ p q y :=
      lt_of_le_of_ne (matrixNorm_nonneg y) (Ne.symm hy0)
    let y' : Matrix (Fin p) (Fin q) E := ((matrixNorm ℂ p q y)⁻¹ : ℂ) • y
    have hy' : matrixNorm ℂ p q y' ≤ 1 := by
      rw [matrixNorm_smul, norm_inv, Complex.norm_of_nonneg hy_pos.le,
        inv_mul_cancel₀ hy_pos.ne']
    have h1 := norm_blockCLM_localT_le D y' hy'
    have hmap : y'.map (localT D) = ((matrixNorm ℂ p q y)⁻¹ : ℂ) • y.map (localT D) := by
      ext i j; simp [y']
    rw [hmap, ContinuousLinearMap.blockCLM_smul] at h1
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg hy_pos.le] at h1
    exact (inv_mul_le_one₀ hy_pos).mp h1

private lemma preGNS_pi_norm_sq {n : ℕ} (g : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ)
    (hg : ∀ (m : ℕ) (α : Matrix (Fin n) (Fin m) ℂ), g (CStarMatrix.ofMatrix (α * αᴴ)) ≤ 0) :
    ‖(WithLp.toLp 2 (fun i : Fin n ↦
        ((⟨Pi.single i (1 : ℂ)⟩ : PreGNS (positiveMatrixFunctionalOfReal g hg)) :
          UniformSpace.Completion (PreGNS (positiveMatrixFunctionalOfReal g hg)))) :
      PiLp 2 (fun _ : Fin n ↦
        UniformSpace.Completion (PreGNS (positiveMatrixFunctionalOfReal g hg))))‖ ^ 2 = -g 1 := by
  let eVec (i : Fin n) : Fin n → ℂ := Pi.single i (1 : ℂ)
  have hsum_e : ∑ i : Fin n, rankOneMat (eVec i) (eVec i) = 1 := by
    ext a b
    simp only [Matrix.sum_apply, rankOneMat, Matrix.of_apply, eVec, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b <;> simp [hab]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have h1_mul : (1 : CStarMatrix (Fin n) (Fin n) ℂ) =
      CStarMatrix.ofMatrix (1 * (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
    ext a b; simp [CStarMatrix.one_apply, Matrix.one_apply]
  rw [← preGNS_pi_norm_sq_sum (fun i ↦ ⟨eVec i⟩), hsum_e]
  change ((positiveMatrixFunctionalOfReal g hg).toLinearMap (1 : CStarMatrix _ _ ℂ)).re = -g 1
  conv_lhs => rw [h1_mul]
  rw [positiveMatrixFunctionalOfReal_apply_mul_conjTranspose, ← h1_mul]

private structure LocalCCWitness (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] (n : ℕ) (x : Matrix (Fin n) (Fin n) E) (r : ℝ) where
  H : Type
  [instNACG : NormedAddCommGroup H]
  [instIPS : InnerProductSpace ℂ H]
  [instCS : CompleteSpace H]
  S : E →L[ℂ] (H →L[ℂ] H)
  isCC : S.IsCompleteContraction ℂ
  norm_gt : r⁻¹ < ‖ContinuousLinearMap.blockCLM (x.map S)‖

private lemma exists_local_completeContraction {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] {n : ℕ} (hn : 1 ≤ n) (x : Matrix (Fin n) (Fin n) E)
    (hx : matrixNorm ℂ n n x = 1) {r : ℝ} (hr : 1 < r) :
    Nonempty (LocalCCWitness E n x r) := by
  obtain ⟨f, hf_cone, hf_pos⟩ := exists_sepFunctional hn x hx hr
  let f₁ := realPartMap₁ f
  let f₂ := realPartMap₂ f
  let f₃ := realPartMap₃ f
  have hhalf {v : SepSpace n E} (hv : (2⁻¹ : ℝ) • v ∈ sepCone n E) : f v ≤ 0 := by
    have h0 := hf_cone _ hv; rw [map_smul, smul_eq_mul] at h0; linarith
  have hf₁ (m : ℕ) (α : Matrix (Fin n) (Fin m) ℂ) :
      f₁ (CStarMatrix.ofMatrix (α * αᴴ)) ≤ 0 :=
    hhalf ⟨m, α, 0, 0, by simp, by simp [mkSep_smul_real]⟩
  have hf₂ (m : ℕ) (α : Matrix (Fin n) (Fin m) ℂ) :
      f₂ (CStarMatrix.ofMatrix (α * αᴴ)) ≤ 0 :=
    hhalf ⟨m, 0, αᴴ, 0, by simp, by simp [mkSep_smul_real]⟩
  let φ₁ : PositiveMatrixFunctional n := positiveMatrixFunctionalOfReal f₁ hf₁
  let φ₂ : PositiveMatrixFunctional n := positiveMatrixFunctionalOfReal f₂ hf₂
  let Ψ : OpMatrix ℂ n n E →ₗ[ℂ] ℂ := complexifyOpFunctional f₃
  have hΨ_amgm : ∀ (m : ℕ) (α : Matrix (Fin n) (Fin m) ℂ) (β : Matrix (Fin m) (Fin n) ℂ)
      (z : Matrix (Fin m) (Fin m) E), matrixNorm ℂ m m z ≤ 1 →
      ‖Ψ (OpMatrix.ofMatrix (Matrix.opBimodule α z β))‖ ≤
        √((φ₁.toLinearMap (CStarMatrix.ofMatrix (α * αᴴ))).re *
          (φ₂.toLinearMap (CStarMatrix.ofMatrix (βᴴ * β))).re) := by
    intro m α β z hz
    let y := OpMatrix.ofMatrix (𝕜 := ℂ) (Matrix.opBimodule α z β)
    have hre1 : (φ₁.toLinearMap (CStarMatrix.ofMatrix (α * αᴴ))).re =
        -f₁ (CStarMatrix.ofMatrix (α * αᴴ)) :=
      positiveMatrixFunctionalOfReal_apply_mul_conjTranspose f₁ hf₁ α
    have hre2 : (φ₂.toLinearMap (CStarMatrix.ofMatrix (βᴴ * β))).re =
        -f₂ (CStarMatrix.ofMatrix (βᴴ * β)) := by
      have hβ : (βᴴ * β) = βᴴ * (βᴴ)ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
      rw [hβ]
      exact positiveMatrixFunctionalOfReal_apply_mul_conjTranspose f₂ hf₂ βᴴ
    have hβ_nonneg : 0 ≤ -f₂ (CStarMatrix.ofMatrix (βᴴ * β)) := by
      have h := hf₂ m βᴴ
      rw [Matrix.conjTranspose_conjTranspose] at h
      linarith
    rw [hre1, hre2]
    refine amgm_from_quad (by linarith [hf₁ m α]) hβ_nonneg fun t ht ↦ ?_
    let ζ : ℂ := if Ψ y = 0 then 1 else star (Ψ y) / (‖Ψ y‖ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by by_cases h0 : Ψ y = 0 <;> simp [ζ, h0]
    have hζ_re : (ζ * Ψ y).re = ‖Ψ y‖ := by
      by_cases h0 : Ψ y = 0
      · simp [h0]
      · have hmul : star (Ψ y) * Ψ y = ((‖Ψ y‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        simp only [ζ, h0, ↓reduceIte, div_mul_eq_mul_div, hmul]
        rw [sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)),
          Complex.ofReal_re]
    have hz' : matrixNorm ℂ m m (ζ • z) ≤ 1 := by
      rw [matrixNorm_smul, hζ_norm, one_mul]; exact hz
    have hmem : mkSep ((2⁻¹ : ℂ) • CStarMatrix.ofMatrix (((t : ℂ) • α) * ((t : ℂ) • α)ᴴ))
        ((2⁻¹ : ℂ) • CStarMatrix.ofMatrix (((t⁻¹ : ℂ) • β)ᴴ * ((t⁻¹ : ℂ) • β)))
        (OpMatrix.ofMatrix (Matrix.opBimodule ((t : ℂ) • α) (ζ • z) ((t⁻¹ : ℂ) • β))) ∈
        sepCone n E := ⟨m, (t : ℂ) • α, (t⁻¹ : ℂ) • β, ζ • z, hz', rfl⟩
    have hf_le := hf_cone _ hmem
    have hα_mul : ((t : ℂ) • α) * ((t : ℂ) • α)ᴴ = (t ^ 2 : ℝ) • (α * αᴴ) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, Complex.coe_smul]
    have hβ_mul : ((t⁻¹ : ℂ) • β)ᴴ * ((t⁻¹ : ℂ) • β) = (t⁻¹ ^ 2 : ℝ) • (βᴴ * β) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
        Complex.coe_smul]
    have hy_eq : Matrix.opBimodule ((t : ℂ) • α) (ζ • z) ((t⁻¹ : ℂ) • β) =
        ζ • Matrix.opBimodule α z β := by
      rw [Matrix.opBimodule_smul_left, Matrix.opBimodule_smul_right, Matrix.opBimodule_smul_mid,
        smul_smul, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_mul]
    have hofA : CStarMatrix.ofMatrix ((t ^ 2 : ℝ) • (α * αᴴ)) =
        (t ^ 2 : ℝ) • CStarMatrix.ofMatrix (α * αᴴ) := rfl
    have hofB : CStarMatrix.ofMatrix ((t⁻¹ ^ 2 : ℝ) • (βᴴ * β)) =
        (t⁻¹ ^ 2 : ℝ) • CStarMatrix.ofMatrix (βᴴ * β) := rfl
    rw [hα_mul, hβ_mul, hy_eq, hofA, hofB, OpMatrix.ofMatrix_smul] at hf_le
    have hsum :
        mkSep ((2⁻¹ : ℂ) • ((t ^ 2 : ℝ) • CStarMatrix.ofMatrix (α * αᴴ)))
          ((2⁻¹ : ℂ) • ((t⁻¹ ^ 2 : ℝ) • CStarMatrix.ofMatrix (βᴴ * β))) (ζ • y) =
          (2⁻¹ * t ^ 2 : ℝ) • mkSep (CStarMatrix.ofMatrix (α * αᴴ)) 0 0 +
            (2⁻¹ * t⁻¹ ^ 2 : ℝ) • mkSep 0 (CStarMatrix.ofMatrix (βᴴ * β)) 0 +
            mkSep 0 0 (ζ • y) := by
      simp only [mkSep_smul_real, smul_zero, mkSep_add, add_zero, zero_add]
      congr 1
      · rw [cstarMatrix_real_smul, smul_smul]; push_cast; rfl
      · rw [cstarMatrix_real_smul, smul_smul]; push_cast; rfl
    rw [hsum, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hf_le
    change (2⁻¹ * t ^ 2) * f₁ (CStarMatrix.ofMatrix (α * αᴴ)) +
      (2⁻¹ * t⁻¹ ^ 2) * f₂ (CStarMatrix.ofMatrix (βᴴ * β)) + f₃ (ζ • y) ≤ 0 at hf_le
    have hf3_eq : f₃ (ζ • y) = ‖Ψ y‖ := by
      rw [← complexifyOpFunctional_re f₃ (ζ • y)]
      change (Ψ (ζ • y)).re = ‖Ψ y‖
      rw [map_smul, smul_eq_mul, hζ_re]
    rw [hf3_eq] at hf_le
    linarith
  let D : LocalDualData E := ⟨n, φ₁, φ₂, Ψ, hΨ_amgm⟩
  refine ⟨⟨LocalH D, localS D, isCompleteContraction_localS D, ?_⟩⟩
  rw [norm_blockCLM_localS_eq]
  let eVec (i : Fin n) : Fin n → ℂ := Pi.single i (1 : ℂ)
  let ξ₁ : PiLp 2 (fun _ : Fin n ↦ LocalH₁ D) :=
    WithLp.toLp 2 (fun i ↦ ((⟨eVec i⟩ : PreGNS D.φ₁) : LocalH₁ D))
  let ξ₂ : PiLp 2 (fun _ : Fin n ↦ LocalH₂ D) :=
    WithLp.toLp 2 (fun j ↦ ((⟨eVec j⟩ : PreGNS D.φ₂) : LocalH₂ D))
  have hξ₁_sq : ‖ξ₁‖ ^ 2 = -f₁ 1 := preGNS_pi_norm_sq f₁ hf₁
  have hξ₂_sq : ‖ξ₂‖ ^ 2 = -f₂ 1 := preGNS_pi_norm_sq f₂ hf₂
  have hx_sum : ∑ i : Fin n, ∑ j : Fin n,
      Matrix.opBimodule (colMat (star ∘ eVec i)) (Matrix.of fun _ _ ↦ x i j) (rowMat (eVec j)) =
      x := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.opBimodule_apply, Matrix.of_apply, colMat, rowMat,
      Fin.sum_univ_one, Function.comp_apply, eVec]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne hi.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hinner_x : ⟪ξ₁, ContinuousLinearMap.blockCLM (x.map (localT D)) ξ₂⟫_ℂ =
      Ψ (OpMatrix.ofMatrix x) := by
    simp only [PiLp.inner_apply, ContinuousLinearMap.blockCLM_apply, Matrix.map_apply, inner_sum]
    have hterm (i j : Fin n) : ⟪ξ₁ i, localT D (x i j) (ξ₂ j)⟫_ℂ =
        localB D (x i j) ⟨eVec i⟩ ⟨eVec j⟩ := by
      rw [localT_apply]; exact localT₀_inner D (x i j) ⟨eVec i⟩ ⟨eVec j⟩
    simp_rw [hterm]
    simp only [localB, ← map_sum, ← opMatrix_ofMatrix_sum, hx_sum]; rfl
  have hp_expand : mkSep ((2⁻¹ : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) ℂ)) ((2⁻¹ : ℂ) • 1)
      ((r : ℂ) • OpMatrix.ofMatrix x) =
      (2⁻¹ : ℝ) • mkSep 1 0 0 + (2⁻¹ : ℝ) • mkSep 0 1 0 + r • mkSep 0 0 (OpMatrix.ofMatrix x) := by
    simp only [mkSep_smul_real, smul_zero, mkSep_add, add_zero, zero_add]
    congr 1 <;> norm_num
  rw [hp_expand, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul] at hf_pos
  change 0 < 2⁻¹ * f₁ 1 + 2⁻¹ * f₂ 1 + r * f₃ (OpMatrix.ofMatrix x) at hf_pos
  have hf3_x : f₃ (OpMatrix.ofMatrix x) = (Ψ (OpMatrix.ofMatrix x)).re :=
    (complexifyOpFunctional_re f₃ (OpMatrix.ofMatrix x)).symm
  rw [hf3_x, ← hinner_x, ← neg_neg (f₁ 1), ← neg_neg (f₂ 1), ← hξ₁_sq, ← hξ₂_sq] at hf_pos
  have hcs : (⟪ξ₁, ContinuousLinearMap.blockCLM (x.map (localT D)) ξ₂⟫_ℂ).re ≤
      ‖ContinuousLinearMap.blockCLM (x.map (localT D))‖ * (‖ξ₁‖ * ‖ξ₂‖) :=
    ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      ((mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.blockCLM (x.map (localT D))).le_opNorm ξ₂)
        (norm_nonneg ξ₁)).trans_eq (by ring))
  have hlt : 2⁻¹ * (‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2) <
      r * ‖ContinuousLinearMap.blockCLM (x.map (localT D))‖ * (‖ξ₁‖ * ‖ξ₂‖) := by
    have hmul := mul_le_mul_of_nonneg_left hcs (by linarith : 0 ≤ r); linarith
  have ham : ‖ξ₁‖ * ‖ξ₂‖ ≤ 2⁻¹ * (‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2) := by
    nlinarith [sq_nonneg (‖ξ₁‖ - ‖ξ₂‖)]
  have hprod_pos : 0 < ‖ξ₁‖ * ‖ξ₂‖ := by
    by_contra! hle
    have hzero : ‖ξ₁‖ * ‖ξ₂‖ = 0 := le_antisymm hle (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hzero, mul_zero] at hlt
    nlinarith [sq_nonneg ‖ξ₁‖, sq_nonneg ‖ξ₂‖]
  have h1_lt : 1 < ‖ContinuousLinearMap.blockCLM (x.map (localT D))‖ * r := by
    have h2 :
        ‖ξ₁‖ * ‖ξ₂‖ < r * ‖ContinuousLinearMap.blockCLM (x.map (localT D))‖ * (‖ξ₁‖ * ‖ξ₂‖) :=
      ham.trans_lt hlt
    nlinarith [hprod_pos]
  exact (inv_lt_iff_one_lt_mul₀ (by linarith : 0 < r)).mpr h1_lt

/-! ### Step C: Universe-Polymorphic `ℓ²` Direct Sum -/

private structure WitnessIndex (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] : Type u where
  n : ℕ
  hn : 1 ≤ n
  x : Matrix (Fin n) (Fin n) E
  hx : matrixNorm ℂ n n x = 1
  k : ℕ

private def directSumRep {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type u} (H_ι : ι → Type) [∀ k, NormedAddCommGroup (H_ι k)]
    [∀ k, InnerProductSpace ℂ (H_ι k)] (S_ι : ∀ k, E →L[ℂ] (H_ι k →L[ℂ] H_ι k))
    (hS_norm : ∀ k v, ‖S_ι k v‖ ≤ ‖v‖) : E →L[ℂ] (lp H_ι 2 →L[ℂ] lp H_ι 2) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ lp.mapCLM 2 (fun k ↦ S_ι k v) (norm_nonneg v) (fun k ↦ hS_norm k v)
      map_add' := fun _ _ ↦ by ext f k; simp
      map_smul' := fun _ _ ↦ by ext f k; simp }
    1 (fun v ↦ by
      rw [one_mul]
      exact lp.norm_mapCLM_le 2 (fun k ↦ S_ι k v) (norm_nonneg v) (fun k ↦ hS_norm k v))

private lemma norm_blockCLM_directSumRep_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [OperatorSpace ℂ E] {ι : Type u} (H_ι : ι → Type) [∀ k, NormedAddCommGroup (H_ι k)]
    [∀ k, InnerProductSpace ℂ (H_ι k)] [∀ k, CompleteSpace (H_ι k)]
    (S_ι : ∀ k, E →L[ℂ] (H_ι k →L[ℂ] H_ι k)) (hS_norm : ∀ k v, ‖S_ι k v‖ ≤ ‖v‖)
    (hS_cc : ∀ k, (S_ι k).IsCompleteContraction ℂ)
    {m n : ℕ} (y : Matrix (Fin m) (Fin n) E) :
    ‖ContinuousLinearMap.blockCLM (y.map (directSumRep H_ι S_ι hS_norm))‖ ≤
      matrixNorm ℂ m n y := by
  let I := directSumRep H_ι S_ι hS_norm
  refine ContinuousLinearMap.opNorm_le_bound _ (matrixNorm_nonneg y) fun ξ ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (matrixNorm_nonneg y) (norm_nonneg ξ))).mp ?_
  have hnorm_out (i : Fin m) :
      ‖ContinuousLinearMap.blockCLM (y.map I) ξ i‖ ^ 2 =
        ∑' k : ι, ‖(ContinuousLinearMap.blockCLM (y.map I) ξ i) k‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (ContinuousLinearMap.blockCLM (y.map I) ξ i)
  have hnorm_in (j : Fin n) : ‖ξ j‖ ^ 2 = ∑' k : ι, ‖(ξ j) k‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (ξ j)
  have hsum_out (i : Fin m) :
      Summable (fun k : ι ↦ ‖(ContinuousLinearMap.blockCLM (y.map I) ξ i) k‖ ^ 2) := by
    simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (ContinuousLinearMap.blockCLM (y.map I) ξ i)).summable
  have hsum_in (j : Fin n) : Summable (fun k : ι ↦ ‖(ξ j) k‖ ^ 2) := by
    simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (ξ j)).summable
  have hslice (k : ι) :
      ∑ i : Fin m, ‖(ContinuousLinearMap.blockCLM (y.map I) ξ i) k‖ ^ 2 ≤
        matrixNorm ℂ m n y ^ 2 * ∑ j : Fin n, ‖(ξ j) k‖ ^ 2 := by
    let ξ_k : PiLp 2 (fun _ : Fin n ↦ H_ι k) := WithLp.toLp 2 (fun j ↦ (ξ j) k)
    have hlhs : ∑ i : Fin m, ‖(ContinuousLinearMap.blockCLM (y.map I) ξ i) k‖ ^ 2 =
        ‖ContinuousLinearMap.blockCLM (y.map (S_ι k)) ξ_k‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (ContinuousLinearMap.blockCLM (y.map I) ξ i) k =
          ContinuousLinearMap.blockCLM (y.map (S_ι k)) ξ_k i := by
        rw [ContinuousLinearMap.blockCLM_apply, ContinuousLinearMap.blockCLM_apply,
          ← lp.evalCLM_apply (𝕜 := ℂ), map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.map_apply, I, directSumRep, ξ_k]
      change ‖(ContinuousLinearMap.blockCLM (y.map I) ξ i) k‖ ^ 2 =
        ‖ContinuousLinearMap.blockCLM (y.map (S_ι k)) ξ_k i‖ ^ 2
      rw [hi]
    have hcc : ‖ContinuousLinearMap.blockCLM (y.map (S_ι k))‖ ≤ matrixNorm ℂ m n y := by
      rw [← ContinuousLinearMap.matrixNorm_apply]
      exact ((S_ι k).isCompleteContraction_iff_forall_matrixNorm_le.mp (hS_cc k)) m n y
    have hnorm_k : ‖ContinuousLinearMap.blockCLM (y.map (S_ι k)) ξ_k‖ ≤
        matrixNorm ℂ m n y * ‖ξ_k‖ :=
      ((ContinuousLinearMap.blockCLM (y.map (S_ι k))).le_opNorm ξ_k).trans
        (mul_le_mul_of_nonneg_right hcc (norm_nonneg _))
    rw [hlhs, show ∑ j : Fin n, ‖(ξ j) k‖ ^ 2 = ‖ξ_k‖ ^ 2 by rw [PiLp.norm_sq_eq_of_L2]]
    exact ((sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (matrixNorm_nonneg y) (norm_nonneg _))).mpr hnorm_k).trans_eq (by ring)
  calc ‖ContinuousLinearMap.blockCLM (y.map I) ξ‖ ^ 2
      = ∑ i : Fin m, ‖ContinuousLinearMap.blockCLM (y.map I) ξ i‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
    _ = ∑ i : Fin m, ∑' k : ι, ‖(ContinuousLinearMap.blockCLM (y.map I) ξ i) k‖ ^ 2 := by
        simp_rw [hnorm_out]
    _ = ∑' k : ι, ∑ i : Fin m, ‖(ContinuousLinearMap.blockCLM (y.map I) ξ i) k‖ ^ 2 :=
        (Summable.tsum_finsetSum fun i _ ↦ hsum_out i).symm
    _ ≤ ∑' k : ι, matrixNorm ℂ m n y ^ 2 * ∑ j : Fin n, ‖(ξ j) k‖ ^ 2 :=
        (summable_sum fun i _ ↦ hsum_out i).tsum_le_tsum hslice
          ((summable_sum fun j _ ↦ hsum_in j).mul_left _)
    _ = matrixNorm ℂ m n y ^ 2 * ∑' k : ι, ∑ j : Fin n, ‖(ξ j) k‖ ^ 2 := tsum_mul_left
    _ = matrixNorm ℂ m n y ^ 2 * ∑ j : Fin n, ∑' k : ι, ‖(ξ j) k‖ ^ 2 := by
        congr 1; exact Summable.tsum_finsetSum fun j _ ↦ hsum_in j
    _ = matrixNorm ℂ m n y ^ 2 * ∑ j : Fin n, ‖ξ j‖ ^ 2 := by simp_rw [← hnorm_in]
    _ = (matrixNorm ℂ m n y * ‖ξ‖) ^ 2 := by rw [mul_pow, PiLp.norm_sq_eq_of_L2]

private lemma norm_le_norm_blockCLM_directSumRep {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ι : Type u} (H_ι : ι → Type)
    [∀ k, NormedAddCommGroup (H_ι k)] [∀ k, InnerProductSpace ℂ (H_ι k)]
    (S_ι : ∀ k, E →L[ℂ] (H_ι k →L[ℂ] H_ι k))
    (hS_norm : ∀ k v, ‖S_ι k v‖ ≤ ‖v‖) {p : ℕ} (z : Matrix (Fin p) (Fin p) E) (k : ι) :
    ‖ContinuousLinearMap.blockCLM (z.map (S_ι k))‖ ≤
      ‖ContinuousLinearMap.blockCLM (z.map (directSumRep H_ι S_ι hS_norm))‖ := by
  classical
  let I := directSumRep H_ι S_ι hS_norm
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η ↦ ?_
  let ξ : PiLp 2 (fun _ : Fin p ↦ lp H_ι 2) := WithLp.toLp 2 (fun j ↦ lp.single 2 k (η j))
  have hξ : ‖ξ‖ = ‖η‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖lp.single 2 k (η j)‖ ^ 2 = ‖η j‖ ^ 2
    rw [lp.norm_single (by norm_num)]
  have hB : ‖ContinuousLinearMap.blockCLM (z.map (S_ι k)) η‖ =
      ‖ContinuousLinearMap.blockCLM (z.map I) ξ‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ContinuousLinearMap.blockCLM (z.map I) ξ i =
        lp.single 2 k (ContinuousLinearMap.blockCLM (z.map (S_ι k)) η i) := by
      rw [ContinuousLinearMap.blockCLM_apply, ContinuousLinearMap.blockCLM_apply]
      have hterm (j : Fin p) :
          I (z i j) (ξ j) = lp.single 2 k ((z.map (S_ι k) i j) (η j)) := by
        dsimp [I, directSumRep, ξ]
        exact lp.mapCLM_single (fun κ ↦ S_ι κ (z i j)) (norm_nonneg (z i j))
          (fun κ ↦ hS_norm κ (z i j)) k (η j)
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.map_apply, hterm j]]
      exact (map_sum (lp.singleAddMonoidHom 2 k)
        (fun j ↦ (z.map (S_ι k) i j) (η j)) Finset.univ).symm
    change ‖ContinuousLinearMap.blockCLM (z.map (S_ι k)) η i‖ ^ 2 =
      ‖ContinuousLinearMap.blockCLM (z.map I) ξ i‖ ^ 2
    rw [hi, lp.norm_single (by norm_num)]
  rw [hB, ← hξ]
  exact (ContinuousLinearMap.blockCLM (z.map I)).le_opNorm ξ

end RuanProof

/-! ### Public Theorems -/

/-- **Ruan's Representation Theorem**: every abstract complex operator space `E : Type u` admits a
complex Hilbert space `H : Type u` and a completely isometric continuous `ℂ`-linear embedding
`i : E →L[ℂ] (H →L[ℂ] H)`. -/
theorem exists_completeLinearIsometry_clm
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (i : E →L[ℂ] (H →L[ℂ] H)),
      i.IsCompleteLinearIsometry ℂ := by
  classical
  have hr (k : ℕ) : (1 : ℝ) < 1 + ((k : ℝ) + 1)⁻¹ := lt_add_of_pos_right 1 (by positivity)
  have hP (ι : WitnessIndex E) := exists_local_completeContraction ι.hn ι.x ι.hx (hr ι.k)
  let W (ι : WitnessIndex E) := Classical.choice (hP ι)
  let _ : ∀ ι, NormedAddCommGroup (W ι).H := fun ι ↦ (W ι).instNACG
  let _ : ∀ ι, InnerProductSpace ℂ (W ι).H := fun ι ↦ (W ι).instIPS
  let _ : ∀ ι, CompleteSpace (W ι).H := fun ι ↦ (W ι).instCS
  have hS_norm (ι : WitnessIndex E) (v : E) : ‖(W ι).S v‖ ≤ ‖v‖ := by
    have h1 : ‖(W ι).S‖ ≤ 1 := by
      exact_mod_cast (ContinuousLinearMap.nnnorm_le_ecbNorm (W ι).S).trans (W ι).isCC
    exact ((W ι).S.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) h1)
  let H : Type u := lp (fun ι : WitnessIndex E ↦ (W ι).H) 2
  let I : E →L[ℂ] (H →L[ℂ] H) := directSumRep (fun ι ↦ (W ι).H) (fun ι ↦ (W ι).S) hS_norm
  refine ⟨H, inferInstance, inferInstance, inferInstance, I, fun m n y ↦ ?_⟩
  rw [ContinuousLinearMap.matrixNorm_apply]
  refine le_antisymm
    (norm_blockCLM_directSumRep_le (fun ι ↦ (W ι).H) (fun ι ↦ (W ι).S) hS_norm
      (fun ι ↦ (W ι).isCC) y) ?_
  by_cases hy0 : matrixNorm ℂ m n y = 0
  · rw [hy0]; exact norm_nonneg _
  · have hy_pos : 0 < matrixNorm ℂ m n y := lt_of_le_of_ne (matrixNorm_nonneg y) (Ne.symm hy0)
    let p : ℕ := max 1 (max m n)
    have hp1 : 1 ≤ p := le_max_left 1 _
    have hpm : m ≤ p := (le_max_left m n).trans (le_max_right 1 _)
    have hpn : n ≤ p := (le_max_right m n).trans (le_max_right 1 _)
    let padY : Matrix (Fin p) (Fin p) E := padMatrix hpm hpn y
    let z' : Matrix (Fin p) (Fin p) E := ((matrixNorm ℂ m n y)⁻¹ : ℂ) • padY
    have hz' : matrixNorm ℂ p p z' = 1 := by
      rw [matrixNorm_smul, norm_inv, Complex.norm_of_nonneg hy_pos.le,
        matrixNorm_padMatrix, inv_mul_cancel₀ hy_pos.ne']
    have hbound (k : ℕ) :
        (1 + ((k : ℝ) + 1)⁻¹)⁻¹ <
          (matrixNorm ℂ m n y)⁻¹ * ‖ContinuousLinearMap.blockCLM (y.map I)‖ := by
      let ι : WitnessIndex E := ⟨p, hp1, z', hz', k⟩
      have hslice := norm_le_norm_blockCLM_directSumRep (fun ι ↦ (W ι).H) (fun ι ↦ (W ι).S)
        hS_norm z' ι
      have hz_eq : ‖ContinuousLinearMap.blockCLM (z'.map I)‖ =
          (matrixNorm ℂ m n y)⁻¹ * ‖ContinuousLinearMap.blockCLM (y.map I)‖ := by
        have hmapz : z'.map I = ((matrixNorm ℂ m n y)⁻¹ : ℂ) • (padY.map I) := by
          ext a b; simp [z']
        rw [← ContinuousLinearMap.matrixNorm_apply, hmapz, matrixNorm_smul, norm_inv,
          Complex.norm_of_nonneg hy_pos.le, map_padMatrix, matrixNorm_padMatrix,
          ContinuousLinearMap.matrixNorm_apply]
      exact (W ι).norm_gt.trans_le (hslice.trans_eq hz_eq)
    let C := (matrixNorm ℂ m n y)⁻¹ * ‖ContinuousLinearMap.blockCLM (y.map I)‖
    have hC_ge : 1 ≤ C := by
      by_contra! hlt
      have hpos : 0 < C :=
        (by positivity : (0 : ℝ) < (1 + ((0 : ℕ) + 1 : ℝ)⁻¹)⁻¹).trans (hbound 0)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hlt) hpos)
      rw [one_div] at hk
      have hmul := mul_lt_mul_of_pos_left hk hpos
      rw [mul_div_cancel₀ _ hpos.ne'] at hmul
      have h1 : 1 < C * (1 + ((k : ℝ) + 1)⁻¹) :=
        (inv_lt_iff_one_lt_mul₀ (by positivity)).mp (hbound k)
      rw [mul_add, mul_one] at h1
      linarith
    have hmul := (le_inv_mul_iff₀ hy_pos).mp (by simpa [C] using hC_ge)
    rwa [mul_one] at hmul

/-- **Ruan's Representation Theorem (Linear Isometry Form)**: every abstract complex operator
space `E : Type u` admits a complex Hilbert space `H : Type u` and a linear isometry
`i : E →ₗᵢ[ℂ] (H →L[ℂ] H)` that is completely isometric across all matrix levels. -/
theorem exists_linearIsometry_completeLinearIsometry
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (i : E →ₗᵢ[ℂ] (H →L[ℂ] H)),
      i.toContinuousLinearMap.IsCompleteLinearIsometry ℂ := by
  obtain ⟨H, _, _, _, i, hi⟩ := exists_completeLinearIsometry_clm (E := E)
  let i' : E →ₗᵢ[ℂ] (H →L[ℂ] H) := ⟨i.toLinearMap, hi.norm_map⟩
  exact ⟨H, inferInstance, inferInstance, inferInstance, i',
    (ContinuousLinearMap.ext fun _ ↦ rfl : i'.toContinuousLinearMap = i) ▸ hi⟩

/-- **Concrete Non-Minimal Witness**: the non-C⋆, non-minimal operator space
`PaperLib.ColumnHilbert (EuclideanSpace ℂ (Fin 2))` is nontrivial, strictly exceeds
`PaperLib.OperatorSpace.minQuantization`, and admits a completely isometric continuous `ℂ`-linear
embedding into `H →L[ℂ] H` for a complex Hilbert space `H`. -/
theorem exists_columnHilbert_fin_two_completeLinearIsometry_clm :
    Nontrivial (PaperLib.ColumnHilbert (EuclideanSpace ℂ (Fin 2))) ∧
    PaperLib.OperatorSpace.minQuantization ℂ (PaperLib.ColumnHilbert (EuclideanSpace ℂ (Fin 2))) <
      PaperLib.ColumnHilbert.instOperatorSpace ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H)
      (i : PaperLib.ColumnHilbert (EuclideanSpace ℂ (Fin 2)) →L[ℂ] (H →L[ℂ] H)),
      i.IsCompleteLinearIsometry ℂ := by
  have hnontriv : Nontrivial (PaperLib.ColumnHilbert (EuclideanSpace ℂ (Fin 2))) := by
    refine ⟨⟨0, PaperLib.ColumnHilbert.toCol (𝕜 := ℂ) (EuclideanSpace.single 0 (1 : ℂ)),
      fun h ↦ ?_⟩⟩
    have h0 := congrArg
      (fun v : PaperLib.ColumnHilbert (EuclideanSpace ℂ (Fin 2)) ↦ v.ofHilbert 0) h
    change (0 : EuclideanSpace ℂ (Fin 2)) 0 = _ at h0; simp at h0
  have hlt : PaperLib.OperatorSpace.minQuantization ℂ
      (PaperLib.ColumnHilbert (EuclideanSpace ℂ (Fin 2))) <
      PaperLib.ColumnHilbert.instOperatorSpace := by
    refine lt_of_le_of_ne (PaperLib.OperatorSpace.minQuantization_le _) fun heq ↦ ?_
    let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℂ)
    have he : Orthonormal ℂ e := EuclideanSpace.orthonormal_single
    let C : Matrix (Fin 2) (Fin 1) (PaperLib.ColumnHilbert (EuclideanSpace ℂ (Fin 2))) :=
      Matrix.of fun i _ ↦ PaperLib.ColumnHilbert.toCol (𝕜 := ℂ) (e i)
    have hcol : (PaperLib.ColumnHilbert.instOperatorSpace (𝕜 := ℂ)).matrixNorm 2 1 C =
        √(2 : ℝ) := by
      rw [PaperLib.ColumnHilbert.matrixNorm_col]; simp [C, he.1]
    have hmin : (PaperLib.OperatorSpace.minQuantization ℂ
        (PaperLib.ColumnHilbert (EuclideanSpace ℂ (Fin 2)))).matrixNorm 2 1 C ≤ 1 := by
      rw [PaperLib.OperatorSpace.minQuantization_matrixNorm_le_iff]
      intro φ hφ
      let ψ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
        φ.comp (PaperLib.ColumnHilbert.toColCLM (𝕜 := ℂ) (EuclideanSpace ℂ (Fin 2)))
      have hψ : ‖ψ‖ ≤ 1 := (φ.opNorm_comp_le _).trans <| by
        simpa using mul_le_mul hφ
          (PaperLib.ColumnHilbert.toCol (𝕜 := ℂ)
            (E := EuclideanSpace ℂ (Fin 2))).toLinearIsometry.norm_toContinuousLinearMap_le
          (norm_nonneg _) zero_le_one
      have hmap : C.map φ = (Matrix.of fun i (_ : Fin 1) ↦ e i).map ψ := by ext i j; rfl
      rw [hmap]
      exact (PaperLib.OperatorSpace.minQuantization_matrixNorm_le_iff
        (Matrix.of fun i (_ : Fin 1) ↦ e i)).mp
        (PaperLib.OperatorSpace.minQuantization_matrixNorm_orthonormal_col he).le ψ hψ
    have hval := congrArg
      (fun O : OperatorSpace ℂ (PaperLib.ColumnHilbert (EuclideanSpace ℂ (Fin 2))) ↦
        O.matrixNorm 2 1 C) heq
    rw [hcol] at hval
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg 2) zero_le_one).mpr (hval ▸ hmin)
    rw [Real.sq_sqrt (by norm_num)] at hsq
    linarith
  exact ⟨hnontriv, hlt, exists_completeLinearIsometry_clm⟩

end OperatorSpace
