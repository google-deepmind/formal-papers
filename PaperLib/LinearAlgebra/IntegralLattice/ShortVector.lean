module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.LinearAlgebra.Matrix.Gram.Basic
import TauCeti.LinearAlgebra.Matrix.Gram.Completion
import TauCeti.LinearAlgebra.Matrix.Gram.ConstantOffDiagonal
import TauCeti.LinearAlgebra.Matrix.Gram.Powers
import TauCeti.LinearAlgebra.Matrix.Gram.RCLike
import TauCeti.LinearAlgebra.Matrix.Gram.TightFrame
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.NumberTheory.GeometryOfNumbers.SupNormMinima
import TauCeti.NumberTheory.Height.Arakelov.BombieriVaaler
import TauCeti.NumberTheory.Height.Arakelov.IntMatrix

/-!
# Short Vectors in Column Lattices of Full-Rank Integer Matrices

Given an integer matrix `B : Matrix ι κ ℤ` whose columns are linearly independent over `ℚ` (with
`κ` nonempty and finite), the column lattice `B ℤ^κ` sits inside the Euclidean space `ℝ^ι` as a
full-rank lattice of its `ℝ`-column span `W`, with covolume `√det(Bᵀ B)`. Transporting `B ℤ^κ` to
orthonormal coordinates on `W` and applying Minkowski and Bombieri–Vaaler's cube-slicing inequality
to `W`, to `B ℤ^κ` in ambient coordinates, and to the saturated lattice `col_ℚ(B) ∩ ℤ^ι` gives
explicit short-vector bounds in the `ℓ²`, `ℓ¹`, and `ℓ^∞` norms under standard Lean axioms. We also
record the Gram-determinant identity `det(Bᵀ B) = det(A Aᵀ)` when a unimodular column matrix `B`
spans the rational kernel of a unimodular row matrix `A`.

## Main results

* `PaperLib.Matrix.det_transpose_mul_self_pos`: `0 < (Bᵀ * B).det` when the columns of `B` are
  linearly independent over `ℚ`.
* `PaperLib.Matrix.exists_ne_zero_mulVec_sq_sum_le`: Minkowski's `ℓ²` bound guaranteeing a nonzero
  `z : κ → ℤ` with `∑ i, (B z)_i² ≤ |κ| · det(Bᵀ B)^{1 / |κ|}`.
* `PaperLib.Matrix.exists_ne_zero_mulVec_l1_le`: Minkowski's `ℓ¹` bound guaranteeing a nonzero
  `z : κ → ℤ` with `∑ i, |(B z)_i| ≤ √(|κ| · |ι|) · det(Bᵀ B)^{1 / (2 |κ|)}`.
* `PaperLib.Matrix.exists_ne_zero_mulVec_sup_le`: Bombieri–Vaaler's `ℓ^∞` bound guaranteeing a
  nonzero `z : κ → ℤ` with `max_i |(B z)_i| ≤ det(Bᵀ B)^{1 / (2 |κ|)}`.
* `PaperLib.Matrix.exists_ne_zero_mem_colSpan_sup_le`: saturated Bombieri–Vaaler `ℓ^∞` bound
  dividing `√det(Bᵀ B)` by the maximal-minor greatest common divisor `Bᵀ.minorGcd`.
* `PaperLib.Matrix.det_transpose_mul_self_eq_det_mul_transpose_of_ker`: Gram-determinant equality
  `det(Bᵀ B) = det(A Aᵀ)` for dual unimodular integer matrices with `range B = ker A` over `ℚ`.

## References

* H. Minkowski, *Geometrie der Zahlen*, B. G. Teubner, Leipzig and Berlin, 1910.
* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959, Chapter III.
* E. Bombieri and J. D. Vaaler, *On Siegel's lemma*, Invent. Math. **73** (1983), 11–32,
  doi:10.1007/BF01393823.
* Vaibhav Krishan, Sundar Vishwanathan, *Degree Lower Bounds for Torus Polynomials and
  $MAJORITY$ vs $ACC^0$*, arXiv:2607.12346 (2026) (source licensed under CC BY 4.0).

## Tags

geometry of numbers, Minkowski theorem, Siegel lemma, Bombieri-Vaaler, Gram determinant, lattice
-/

public section

namespace PaperLib

namespace Matrix

open Finset MeasureTheory Module Submodule
open scoped _root_.Matrix

section Helpers

/-- Real Euclidean column vector associated with column `j` of an integer matrix `B`. -/
private noncomputable def euclidCol {ι κ : Type*} (B : Matrix ι κ ℤ) (j : κ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (B i j : ℝ)

private lemma euclidCol_apply {ι κ : Type*} (B : Matrix ι κ ℤ) (j : κ) (i : ι) :
    euclidCol B j i = (B i j : ℝ) := rfl

private lemma inner_euclidCol {ι κ : Type*} [Fintype ι] (B : Matrix ι κ ℤ) (j k : κ) :
    @inner ℝ (EuclideanSpace ℝ ι) _ (euclidCol B j) (euclidCol B k) = ((Bᵀ * B) j k : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, euclidCol_apply, _root_.Matrix.mul_apply,
    _root_.Matrix.transpose_apply, Int.cast_sum, Int.cast_mul, mul_comm]

private lemma det_map_intCast {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix κ κ ℤ) : (M.map ((↑) : ℤ → R)).det = (M.det : R) := by
  simpa [RingHom.mapMatrix_apply] using ((Int.castRingHom R).map_det M).symm

private lemma row_transpose_map {ι κ R : Type*} (B : Matrix ι κ ℤ) (f : ℤ → R) :
    (Bᵀ.map f).row = (B.map f).col := by
  ext j i
  rfl

private lemma linearIndependent_real_euclidCol {ι κ : Type*} [Finite ι] [Finite κ]
    {B : Matrix ι κ ℤ} (hB : LinearIndependent ℚ (B.map ((↑) : ℤ → ℚ)).col) :
    LinearIndependent ℝ (euclidCol B) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have hrowQ : LinearIndependent ℚ (Bᵀ.map ((↑) : ℤ → ℚ)).row := by
    rwa [row_transpose_map]
  have hdetPos : 0 < (Bᵀ * B).det := by
    simpa using _root_.Matrix.det_mul_transpose_pos hrowQ
  have hdetR : ((Bᵀ.map ((↑) : ℤ → ℝ)) * (Bᵀ.map ((↑) : ℤ → ℝ))ᵀ).det ≠ 0 := by
    have hmap : (Bᵀ.map ((↑) : ℤ → ℝ)) * (Bᵀ.map ((↑) : ℤ → ℝ))ᵀ =
        (Bᵀ * B).map ((↑) : ℤ → ℝ) := by
      ext j k
      simp [_root_.Matrix.mul_apply]
    rw [hmap, det_map_intCast]
    exact Int.cast_ne_zero.mpr hdetPos.ne'
  have hrowR : LinearIndependent ℝ (Bᵀ.map ((↑) : ℤ → ℝ)).row :=
    _root_.Matrix.det_mul_transpose_ne_zero_iff.mp hdetR
  rw [Fintype.linearIndependent_iff] at hrowR ⊢
  intro c hc
  apply hrowR c
  ext i
  have hci := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hc
  simpa [euclidCol, _root_.Matrix.row_apply, _root_.Matrix.map_apply] using hci

private lemma coe_sum_zsmul_basis_span {ι κ : Type*} [Fintype κ] {B : Matrix ι κ ℤ}
    (hli : LinearIndependent ℝ (euclidCol B)) (z : κ → ℤ) (i : ι) :
    (((∑ j, z j • (Basis.span hli j) : span ℝ (Set.range (euclidCol B))) :
      EuclideanSpace ℝ ι) i) = ((B *ᵥ z) i : ℝ) := by
  simp [Basis.span_apply, euclidCol_apply, _root_.Matrix.mulVec, dotProduct, mul_comm]

private lemma mem_span_int_basis_iff {κ E : Type*} [Fintype κ] [AddCommGroup E] [Module ℝ E]
    (b : Basis κ ℝ E) (x : E) :
    x ∈ span ℤ (Set.range b) ↔ ∃ z : κ → ℤ, x = ∑ j, z j • b j := by
  classical
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, by simp [Pi.single_apply]⟩
    · rintro _ _ _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
      exact ⟨z₁ + z₂, by simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro a _ _ ⟨z, rfl⟩
      exact ⟨a • z, by simp [Finset.smul_sum, mul_smul]⟩
  · rintro ⟨z, rfl⟩
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma sum_zsmul_ne_zero_iff {κ E : Type*} [Fintype κ] [AddCommGroup E] [Module ℝ E]
    (b : Basis κ ℝ E) (z : κ → ℤ) :
    ∑ j, z j • b j ≠ 0 ↔ z ≠ 0 := by
  refine not_congr ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by simp [h]⟩
  have hsum : ∑ k, (z k : ℝ) • b k = 0 := by
    simpa only [Int.cast_smul_eq_zsmul] using h
  exact_mod_cast Fintype.linearIndependent_iff.mp b.linearIndependent (fun k ↦ (z k : ℝ)) hsum j

/-- Helper bounding a positive product by raising the minimum factor to the cardinality. -/
private lemma exists_le_rpow_of_prod_le {κ : Type*} [Fintype κ] [Nonempty κ] {a : κ → ℝ} {C : ℝ}
    (ha : ∀ j, 0 ≤ a j) (_hC : 0 ≤ C) (hprod : ∏ j, a j ≤ C) :
    ∃ j : κ, a j ≤ C ^ (1 / (Fintype.card κ : ℝ)) := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  refine ⟨j₀, ?_⟩
  have hm_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hpow : a j₀ ^ Fintype.card κ ≤ C := by
    have hle : ∀ s : Finset κ, (∀ j ∈ s, a j₀ ≤ a j) → a j₀ ^ #s ≤ ∏ j ∈ s, a j := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i t hi ih =>
          intro hs
          rw [card_insert_of_notMem hi, pow_succ', prod_insert hi]
          exact mul_le_mul (hs i (mem_insert_self i t))
            (ih fun j hj ↦ hs j (mem_insert_of_mem hj)) (pow_nonneg (ha j₀) _)
            ((ha j₀).trans (hs i (mem_insert_self i t)))
    simpa using (hle univ fun j hj ↦ hj₀ j hj).trans hprod
  calc a j₀
      = (a j₀ ^ (Fintype.card κ : ℝ)) ^ (1 / (Fintype.card κ : ℝ)) := by
        rw [← Real.rpow_mul (ha j₀), mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    _ ≤ C ^ (1 / (Fintype.card κ : ℝ)) := by
        rw [Real.rpow_natCast]
        exact Real.rpow_le_rpow (pow_nonneg (ha j₀) _) hpow (by positivity)

private lemma covolume_span_basis_eq_sqrt_det {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {B : Matrix ι κ ℤ} (b : Basis κ ℝ E)
    (hinner : ∀ j k, @inner ℝ E _ (b j) (b k) = ((Bᵀ * B) j k : ℝ)) :
    ZLattice.covolume (span ℤ (Set.range b)) = √((Bᵀ * B).det : ℝ) := by
  have hsq := ZLattice.covolume_span_sq_eq_det_gram b
  have hgram : _root_.Matrix.gram ℝ b = (Bᵀ * B).map ((↑) : ℤ → ℝ) := by
    ext j k
    exact hinner j k
  rw [hgram, det_map_intCast] at hsq
  rw [← hsq, Real.sqrt_sq (ZLattice.covolume_pos (span ℤ (Set.range b)) volume).le]

end Helpers

section General

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- If the columns of an integer matrix `B` are linearly independent over `ℚ`, then its Gram
determinant `det(Bᵀ B)` is strictly positive. -/
theorem det_transpose_mul_self_pos [DecidableEq κ] {B : Matrix ι κ ℤ}
    (hB : LinearIndependent ℚ (B.map ((↑) : ℤ → ℚ)).col) :
    0 < (Bᵀ * B).det := by
  have hrowQ : LinearIndependent ℚ (Bᵀ.map ((↑) : ℤ → ℚ)).row := by
    rwa [row_transpose_map]
  simpa using _root_.Matrix.det_mul_transpose_pos hrowQ

/-- **Minkowski's `ℓ²` short-vector theorem for column lattices.** If `B : Matrix ι κ ℤ` (`κ`
nonempty) has linearly independent columns over `ℚ`, then there exists a nonzero integer vector
`z : κ → ℤ` such that `∑ i, (B z)_i² ≤ |κ| · det(Bᵀ B)^{1 / |κ|}`. -/
theorem exists_ne_zero_mulVec_sq_sum_le [DecidableEq κ] [Nonempty κ] {B : Matrix ι κ ℤ}
    (hB : LinearIndependent ℚ (B.map ((↑) : ℤ → ℚ)).col) :
    ∃ z : κ → ℤ, z ≠ 0 ∧
      ∑ i, ((B *ᵥ z) i : ℝ) ^ 2 ≤
        (Fintype.card κ : ℝ) * ((Bᵀ * B).det : ℝ) ^ (1 / (Fintype.card κ : ℝ)) := by
  have hli := linearIndependent_real_euclidCol hB
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := span ℝ (Set.range (euclidCol B))
  let bW : Basis κ ℝ W := Basis.span hli
  have hdim : finrank ℝ W = Fintype.card κ := finrank_eq_card_basis bW
  have hdet_pos : (0 : ℝ) < ((Bᵀ * B).det : ℝ) :=
    Int.cast_pos.mpr (det_transpose_mul_self_pos hB)
  let o : OrthonormalBasis (Fin (finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  let e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W)) := o.repr
  let E := EuclideanSpace ℝ (Fin (finrank ℝ W))
  let bE : Basis κ ℝ E := bW.map e.toLinearEquiv
  let bTop : Basis κ ℝ (⊤ : Submodule ℝ E) :=
    bE.map (LinearEquiv.ofTop (⊤ : Submodule ℝ E) rfl).symm
  let Ltop : Submodule ℤ (⊤ : Submodule ℝ E) := span ℤ (Set.range bTop)
  have hcov_top : ZLattice.covolume Ltop = √((Bᵀ * B).det : ℝ) := by
    refine covolume_span_basis_eq_sqrt_det bTop fun j k ↦ ?_
    change @inner ℝ E _ (e (bW j)) (e (bW k)) = _
    rw [e.inner_map_map]
    change @inner ℝ (EuclideanSpace ℝ ι) _ (bW j : EuclideanSpace ℝ ι)
      (bW k : EuclideanSpace ℝ ι) = _
    rw [Basis.span_apply, Basis.span_apply, inner_euclidCol]
  obtain ⟨a, ha_li, ha_mem, _, ha_prod⟩ :=
    ZLattice.exists_linearIndependent_prod_norm_ofLp_le_covolume Ltop
  rw [hcov_top] at ha_prod
  have hdim_top : finrank ℝ (⊤ : Submodule ℝ E) = Fintype.card κ := by
    rw [finrank_top, finrank_euclideanSpace, Fintype.card_fin, hdim]
  have : Nonempty (Fin (finrank ℝ (⊤ : Submodule ℝ E))) :=
    Fin.pos_iff_nonempty.mp (hdim_top ▸ Fintype.card_pos)
  obtain ⟨l, hl⟩ := exists_le_rpow_of_prod_le (fun _ ↦ norm_nonneg _) (Real.sqrt_nonneg _) ha_prod
  obtain ⟨z, hz_top⟩ := (mem_span_int_basis_iff bTop (a l)).mp (ha_mem l)
  have hz_ne : z ≠ 0 := (sum_zsmul_ne_zero_iff bTop z).mp (hz_top ▸ ha_li.ne_zero l)
  have hz : (a l : E) = ∑ j, z j • bE j := by
    simpa [bTop, Basis.map_apply] using congrArg Subtype.val hz_top
  refine ⟨z, hz_ne, ?_⟩
  have he_map : e (∑ j, z j • bW j) = (a l : E) := by
    rw [hz, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_zsmul e (z j) (bW j)
  have hnorm_sum : ∑ i, ((B *ᵥ z) i : ℝ) ^ 2 = ∑ j : Fin (finrank ℝ W), ((a l : E) j) ^ 2 := by
    calc ∑ i, ((B *ᵥ z) i : ℝ) ^ 2
        = ‖(∑ j, z j • bW j : W)‖ ^ 2 := by
          change _ = ‖((∑ j, z j • bW j : W) : EuclideanSpace ℝ ι)‖ ^ 2
          rw [EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, coe_sum_zsmul_basis_span hli z i]
      _ = ‖(a l : E)‖ ^ 2 := by rw [← e.norm_map, he_map]
      _ = ∑ j : Fin (finrank ℝ W), ((a l : E) j) ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hsup : ∀ j : Fin (finrank ℝ W),
      |((a l : E) j)| ≤ ((Bᵀ * B).det : ℝ) ^ (1 / (2 * (Fintype.card κ : ℝ))) := by
    intro j
    have hc : |((a l : E) j)| ≤ ‖WithLp.ofLp (a l : E)‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (WithLp.ofLp (a l : E)) j
    refine hc.trans (hl.trans_eq ?_)
    rw [Fintype.card_fin, hdim_top, Real.sqrt_eq_rpow, ← Real.rpow_mul hdet_pos.le]
    congr 1
    field_simp
  have hr_sq : (((Bᵀ * B).det : ℝ) ^ (1 / (2 * (Fintype.card κ : ℝ)))) ^ 2 =
      ((Bᵀ * B).det : ℝ) ^ (1 / (Fintype.card κ : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]
    congr 1
    push_cast
    field_simp
  rw [hnorm_sum]
  calc ∑ j : Fin (finrank ℝ W), ((a l : E) j) ^ 2
      ≤ ∑ _j : Fin (finrank ℝ W),
          (((Bᵀ * B).det : ℝ) ^ (1 / (2 * (Fintype.card κ : ℝ)))) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hsup j) 2
    _ = (Fintype.card κ : ℝ) * ((Bᵀ * B).det : ℝ) ^ (1 / (Fintype.card κ : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul, hr_sq]

/-- **Minkowski's `ℓ¹` short-vector theorem for column lattices.** If `B : Matrix ι κ ℤ` (`κ`
nonempty) has linearly independent columns over `ℚ`, then there exists a nonzero integer vector
`z : κ → ℤ` with `∑ i, |(B z)_i| ≤ √(|κ| · |ι|) · det(Bᵀ B)^{1 / (2 |κ|)}`. -/
theorem exists_ne_zero_mulVec_l1_le [DecidableEq κ] [Nonempty κ] {B : Matrix ι κ ℤ}
    (hB : LinearIndependent ℚ (B.map ((↑) : ℤ → ℚ)).col) :
    ∃ z : κ → ℤ, z ≠ 0 ∧
      ∑ i, |((B *ᵥ z) i : ℝ)| ≤
        √((Fintype.card κ : ℝ) * (Fintype.card ι : ℝ)) *
          ((Bᵀ * B).det : ℝ) ^ (1 / (2 * (Fintype.card κ : ℝ))) := by
  obtain ⟨z, hz_ne, hsq⟩ := exists_ne_zero_mulVec_sq_sum_le hB
  refine ⟨z, hz_ne, ?_⟩
  have hdet_pos : (0 : ℝ) < ((Bᵀ * B).det : ℝ) :=
    Int.cast_pos.mpr (det_transpose_mul_self_pos hB)
  have hcs : (∑ i : ι, |((B *ᵥ z) i : ℝ)|) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i : ι, ((B *ᵥ z) i : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |((B *ᵥ z) i : ℝ)|)
    simpa [sq_abs] using h
  have hrhs_sq :
      (√((Fintype.card κ : ℝ) * (Fintype.card ι : ℝ)) *
        ((Bᵀ * B).det : ℝ) ^ (1 / (2 * (Fintype.card κ : ℝ)))) ^ 2 =
      (Fintype.card ι : ℝ) *
        ((Fintype.card κ : ℝ) * ((Bᵀ * B).det : ℝ) ^ (1 / (Fintype.card κ : ℝ))) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hdet_pos.le,
      show 1 / (2 * (Fintype.card κ : ℝ)) * ((2 : ℕ) : ℝ) = 1 / (Fintype.card κ : ℝ) by
        push_cast; field_simp]
    ring
  have hsq_le : (∑ i : ι, |((B *ᵥ z) i : ℝ)|) ^ 2 ≤
      (√((Fintype.card κ : ℝ) * (Fintype.card ι : ℝ)) *
        ((Bᵀ * B).det : ℝ) ^ (1 / (2 * (Fintype.card κ : ℝ)))) ^ 2 := by
    rw [hrhs_sq]
    exact hcs.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- **Bombieri–Vaaler's `ℓ^∞` short-vector theorem for column lattices.** If `B : Matrix ι κ ℤ`
(`κ` nonempty) has linearly independent columns over `ℚ`, then `B ℤ^κ` contains a nonzero vector
`B z` with `max_i |(B z)_i| ≤ det(Bᵀ B)^{1 / (2 |κ|)}`. -/
theorem exists_ne_zero_mulVec_sup_le [DecidableEq κ] [Nonempty κ] {B : Matrix ι κ ℤ}
    (hB : LinearIndependent ℚ (B.map ((↑) : ℤ → ℚ)).col) :
    ∃ z : κ → ℤ, z ≠ 0 ∧
      ∀ i, |((B *ᵥ z) i : ℝ)| ≤ ((Bᵀ * B).det : ℝ) ^ (1 / (2 * (Fintype.card κ : ℝ))) := by
  have hli := linearIndependent_real_euclidCol hB
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := span ℝ (Set.range (euclidCol B))
  let bW : Basis κ ℝ W := Basis.span hli
  have hdim : finrank ℝ W = Fintype.card κ := finrank_eq_card_basis bW
  let L : Submodule ℤ W := span ℤ (Set.range bW)
  have hdet_pos : (0 : ℝ) < ((Bᵀ * B).det : ℝ) :=
    Int.cast_pos.mpr (det_transpose_mul_self_pos hB)
  have hcov : ZLattice.covolume L = √((Bᵀ * B).det : ℝ) := by
    refine covolume_span_basis_eq_sqrt_det bW fun j k ↦ ?_
    change @inner ℝ (EuclideanSpace ℝ ι) _ (bW j : EuclideanSpace ℝ ι)
      (bW k : EuclideanSpace ℝ ι) = _
    rw [Basis.span_apply, Basis.span_apply, inner_euclidCol]
  obtain ⟨a, ha_li, ha_mem, _, ha_prod⟩ :=
    ZLattice.exists_linearIndependent_prod_norm_ofLp_le_covolume L
  rw [hcov] at ha_prod
  have : Nonempty (Fin (finrank ℝ W)) :=
    Fin.pos_iff_nonempty.mp (hdim ▸ Fintype.card_pos)
  obtain ⟨l, hl⟩ := exists_le_rpow_of_prod_le (fun _ ↦ norm_nonneg _) (Real.sqrt_nonneg _) ha_prod
  obtain ⟨z, hz⟩ := (mem_span_int_basis_iff bW (a l)).mp (ha_mem l)
  have hz_ne : z ≠ 0 := (sum_zsmul_ne_zero_iff bW z).mp (hz ▸ ha_li.ne_zero l)
  refine ⟨z, hz_ne, fun i ↦ ?_⟩
  have hcoord : |((B *ᵥ z) i : ℝ)| ≤ ‖WithLp.ofLp (a l : EuclideanSpace ℝ ι)‖ := by
    rw [← coe_sum_zsmul_basis_span hli z i, ← hz, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (WithLp.ofLp (a l : EuclideanSpace ℝ ι)) i
  refine hcoord.trans (hl.trans_eq ?_)
  rw [Fintype.card_fin, hdim, Real.sqrt_eq_rpow, ← Real.rpow_mul hdet_pos.le]
  congr 1
  field_simp

end General

section Saturated

variable {ι : Type*} [Fintype ι] {m p : ℕ}

/-- **Saturated Bombieri–Vaaler `ℓ^∞` short-vector theorem for column spans.** If
`B : Matrix ι (Fin m) ℤ` (`0 < m`) has linearly independent columns over `ℚ`, and `D = Bᵀ.minorGcd`
is the greatest common divisor of all `m × m` minors of `B`, then the saturated integer lattice
`col_ℚ(B) ∩ ℤ^ι` contains a nonzero vector `v` with
`max_i |v_i| ≤ (√det(Bᵀ B) / D)^{1 / m}`. -/
theorem exists_ne_zero_mem_colSpan_sup_le {B : Matrix ι (Fin m) ℤ} (hm : 0 < m)
    (hB : LinearIndependent ℚ (B.map ((↑) : ℤ → ℚ)).col) :
    ∃ v : ι → ℤ, v ≠ 0 ∧
      (fun i ↦ (v i : ℚ)) ∈ LinearMap.range (B.map ((↑) : ℤ → ℚ)).mulVecLin ∧
      ∀ i, |(v i : ℝ)| ≤ (√((Bᵀ * B).det : ℝ) / (Bᵀ.minorGcd : ℝ)) ^ (1 / (m : ℝ)) := by
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let V : Submodule ℚ (ι → ℚ) := span ℚ (Set.range (Bᵀ.map ((↑) : ℤ → ℚ)).row)
  have hrow : LinearIndependent ℚ (Bᵀ.map ((↑) : ℤ → ℚ)).row := by
    rwa [row_transpose_map]
  have hdim : finrank ℚ V = m := by
    rw [finrank_span_eq_card hrow, Fintype.card_fin]
  have hV_eq : V = LinearMap.range (B.map ((↑) : ℤ → ℚ)).mulVecLin := by
    rw [_root_.Matrix.range_mulVecLin, ← row_transpose_map]
  have hg_pos : (0 : ℝ) < (Bᵀ.minorGcd : ℝ) := by
    have h1 : 1 ≤ Bᵀ.minorGcd := _root_.Matrix.one_le_minorGcd hrow
    exact_mod_cast (by omega : (0 : ℤ) < Bᵀ.minorGcd)
  have hheight : V.subspaceHeight = √((Bᵀ * B).det : ℝ) / (Bᵀ.minorGcd : ℝ) := by
    have hmul := Bᵀ.minorGcd_mul_subspaceHeight_span_range_row
    rw [_root_.Matrix.transpose_transpose] at hmul
    exact eq_div_of_mul_eq hg_pos.ne' (by linarith)
  obtain ⟨z, hz_li, hz_mem, _, hz_prod⟩ := V.exists_linearIndependent_intPoints_prod_norm_le
  rw [hheight] at hz_prod
  have : Nonempty (Fin (finrank ℚ V)) := Fin.pos_iff_nonempty.mp (hdim ▸ hm)
  obtain ⟨l, hl⟩ := exists_le_rpow_of_prod_le (fun _ ↦ norm_nonneg _) (by positivity) hz_prod
  refine ⟨z l, hz_li.ne_zero l, ?_, fun i ↦ ?_⟩
  · rw [← hV_eq]
    simpa [Submodule.mem_intPoints] using hz_mem l
  · have hcoord : |(z l i : ℝ)| ≤ ‖z l‖ := by
      simpa [Int.norm_eq_abs] using norm_le_pi_norm (z l) i
    refine hcoord.trans (hl.trans_eq ?_)
    rw [Fintype.card_fin, hdim]

/-- **Unimodular dual Gram-determinant identity.** If `A : Matrix (Fin p) ι ℤ` satisfies
`A.minorGcd = 1`, `B : Matrix ι (Fin m) ℤ` satisfies `Bᵀ.minorGcd = 1`, and the rational column
space of `B` equals the rational kernel of `A`, then `(Bᵀ * B).det = (A * Aᵀ).det`. -/
theorem det_transpose_mul_self_eq_det_mul_transpose_of_ker
    {A : Matrix (Fin p) ι ℤ} {B : Matrix ι (Fin m) ℤ}
    (hA_gcd : A.minorGcd = 1) (hB_gcd : Bᵀ.minorGcd = 1)
    (hker : LinearMap.range (B.map ((↑) : ℤ → ℚ)).mulVecLin =
      LinearMap.ker (A.map ((↑) : ℤ → ℚ)).mulVecLin) :
    (Bᵀ * B).det = (A * Aᵀ).det := by
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hA := A.minorGcd_mul_subspaceHeight_ker_mulVecLin
  have hB := Bᵀ.minorGcd_mul_subspaceHeight_span_range_row
  rw [hA_gcd, Int.cast_one, one_mul] at hA
  rw [hB_gcd, Int.cast_one, one_mul, _root_.Matrix.transpose_transpose] at hB
  have hspan : span ℚ (Set.range (Bᵀ.map ((↑) : ℤ → ℚ)).row) =
      LinearMap.ker (A.map ((↑) : ℤ → ℚ)).mulVecLin := by
    rw [← hker, _root_.Matrix.range_mulVecLin, ← row_transpose_map]
  rw [hspan, hA] at hB
  have hB_row : LinearIndependent ℚ (Bᵀ.map ((↑) : ℤ → ℚ)).row :=
    _root_.Matrix.linearIndependent_rat_row_iff.mpr
      (_root_.Matrix.minorGcd_pos_iff.mp (by omega : 0 < Bᵀ.minorGcd))
  have hA_row : LinearIndependent ℚ (A.map ((↑) : ℤ → ℚ)).row :=
    _root_.Matrix.linearIndependent_rat_row_iff.mpr
      (_root_.Matrix.minorGcd_pos_iff.mp (by omega : 0 < A.minorGcd))
  have hnnB : (0 : ℝ) ≤ ((Bᵀ * B).det : ℝ) := by
    have hp : 0 < (Bᵀ * B).det := by simpa using _root_.Matrix.det_mul_transpose_pos hB_row
    exact_mod_cast hp.le
  have hnnA : (0 : ℝ) ≤ ((A * Aᵀ).det : ℝ) :=
    by exact_mod_cast (_root_.Matrix.det_mul_transpose_pos hA_row).le
  have hsq : ((Bᵀ * B).det : ℝ) = ((A * Aᵀ).det : ℝ) := by
    rw [← Real.sq_sqrt hnnB, ← Real.sq_sqrt hnnA, hB]
  exact_mod_cast hsq

end Saturated

/-! ### Private sharpness check -/

private example : ∃ z : Fin 1 → ℤ, z ≠ 0 ∧
    ∀ i : Fin 2, |((_root_.Matrix.of (fun (r : Fin 2) (_ : Fin 1) ↦
      if r = 0 then (1 : ℤ) else -1) *ᵥ z) i : ℝ)| ≤ √2 := by
  let B : Matrix (Fin 2) (Fin 1) ℤ :=
    _root_.Matrix.of fun r _ ↦ if r = 0 then 1 else -1
  have hli : LinearIndependent ℚ (B.map ((↑) : ℤ → ℚ)).col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    fin_cases j
    have h0 := congrFun hc 0
    simpa [B] using h0
  obtain ⟨z, hz, hsup⟩ := exists_ne_zero_mulVec_sup_le hli
  have hdet : (Bᵀ * B).det = 2 := by
    rw [_root_.Matrix.det_unique]
    decide
  refine ⟨z, hz, fun i ↦ (hsup i).trans_eq ?_⟩
  rw [hdet, Fintype.card_fin, Int.cast_ofNat, Nat.cast_one, mul_one, Real.sqrt_eq_rpow]

end Matrix

end PaperLib
