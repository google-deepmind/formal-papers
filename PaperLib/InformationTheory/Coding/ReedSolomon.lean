module

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Lagrange

import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Generalized Reed–Solomon Evaluation Codes, Vandermonde Presentations, and Lagrange Duality

This module formalizes Generalized Reed–Solomon (`grsCode`) and standard Reed–Solomon
(`reedSolomonCode`) evaluation codes over arbitrary fields and finite coordinate sets, their
weighted Vandermonde generator matrices (`grsVandermonde`), their exact dimension, minimum Hamming
distance, and Maximum Distance Separable (`IsMDS`) optimality, the barycentric Euler–Jacobi
vanishing identity (`sum_grsNodalUnit_mul_eval_eq_zero`), and the explicit Lagrange Euclidean
duality theorem identifying `(grsCode α v k).euclideanDual` with
`grsCode α (grsDualMultiplier hα v) (Fintype.card ι - k)`.

## Main declarations

* `TauCeti.grsEvalLinearMap`: weighted polynomial evaluation map
  `Polynomial.degreeLT F k →ₗ[F] (ι → F)` sending `f` to `fun i ↦ (v i : F) * f.1.eval (α i)`.
* `TauCeti.grsCode`, `TauCeti.reedSolomonCode`: Generalized Reed–Solomon and Reed–Solomon linear
  codes, with monomial equivalence `TauCeti.isMonomialEquivalent_grsCode_reedSolomonCode`.
* `TauCeti.grsVandermonde`, `TauCeti.generatedBy_grsVandermonde`,
  `TauCeti.isGeneratorMatrix_grsVandermonde`,
  `TauCeti.grsVandermonde_one_eq_transpose_vandermonde`: weighted Vandermonde generator matrix and
  its bridge to `(Matrix.vandermonde α)ᵀ`.
* `TauCeti.grsCode_zero`, `TauCeti.grsCode_eq_top_of_card_le`,
  `TauCeti.injective_grsEvalLinearMap`, `TauCeti.grsEncodingEquiv`, `TauCeti.finrank_grsCode`,
  `TauCeti.card_sub_add_one_le_hammingNorm_grsEvalLinearMap`,
  `TauCeti.hammingMinDist_grsCode`, `TauCeti.isMDS_grsCode`,
  `TauCeti.hammingMinDist_reedSolomonCode`, `TauCeti.isMDS_reedSolomonCode`: boundary regimes,
  injective encoding equivalence, exact dimension, nonzero evaluation weight bound, minimum
  distance `n - k + 1`, and MDS property.
* `TauCeti.grsNodalUnit`, `TauCeti.coe_grsNodalUnit_eq_nodalWeight`,
  `TauCeti.coe_grsNodalUnit`, `TauCeti.sum_grsNodalUnit_mul_eval_eq_zero`: barycentric nodal weight
  units `∏_{j ≠ i} (α i - α j)⁻¹` and the Euler–Jacobi vanishing identity for polynomials of degree
  strictly less than `n - 1`.
* `TauCeti.grsDualMultiplier`, `TauCeti.euclideanDual_grsCode`,
  `TauCeti.euclideanDual_reedSolomonCode`: dual multiplier units `v_i⁻¹ w_i(α)` and exact Euclidean
  duality across all `0 ≤ k ≤ n`.
* `TauCeti.isMDS_reedSolomonCode_zmod_five`, `TauCeti.finrank_reedSolomonCode_zmod_five`,
  `TauCeti.hammingMinDist_reedSolomonCode_zmod_five`,
  `TauCeti.euclideanDual_reedSolomonCode_zmod_five`: concrete `[5, 3, 3]_5` Reed–Solomon MDS
  specialization and `[5, 2, 4]_5` GRS dual over `ZMod 5`.

## References

* Mwawi M. Nyirenda, Siaw-Lynn Ng, Keith M. Martin, *A Combinatorial Model of Interference in
  Frequency Hopping Schemes*, arXiv:1508.02570 (2015) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace TauCeti

/-! ### Weighted polynomial evaluation, GRS / RS codes, and Vandermonde matrices -/

section Definitions

variable {F ι : Type*} [Field F]

/-- Weighted polynomial evaluation map `F[X]_{< k} →ₗ[F] (ι → F)` sending a degree-bounded
polynomial `f ∈ Polynomial.degreeLT F k` to `fun i ↦ (v i : F) * f.1.eval (α i)`. -/
def grsEvalLinearMap (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    Polynomial.degreeLT F k →ₗ[F] (ι → F) where
  toFun f i := (v i : F) * f.val.eval (α i)
  map_add' f g := by ext i; simp [mul_add]
  map_smul' c f := by ext i; simp [mul_left_comm]

/-- Explicit linear-map constructor equation for `grsEvalLinearMap`. -/
theorem grsEvalLinearMap_def (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    grsEvalLinearMap α v k =
      { toFun := fun f i ↦ (v i : F) * f.val.eval (α i)
        map_add' := fun f g ↦ by ext i; simp [mul_add]
        map_smul' := fun c f ↦ by ext i; simp [mul_left_comm] } := (rfl)

/-- Pointwise evaluation of `grsEvalLinearMap α v k` on a degree-bounded polynomial `f` at
coordinate `i`. -/
@[simp, grind =]
theorem grsEvalLinearMap_apply (α : ι → F) (v : ι → Fˣ) (k : ℕ)
    (f : Polynomial.degreeLT F k) (i : ι) :
    grsEvalLinearMap α v k f i = (v i : F) * f.val.eval (α i) := (rfl)

/-- The **Generalized Reed–Solomon (GRS) code** `grsCode α v k ≤ ι → F` of degree bound `k`
associated to evaluation locus `α : ι → F` and nonzero column multipliers `v : ι → Fˣ`. -/
def grsCode (α : ι → F) (v : ι → Fˣ) (k : ℕ) : LinearCode F ι :=
  LinearMap.range (grsEvalLinearMap α v k)

/-- `grsCode α v k` is the range of `grsEvalLinearMap α v k`. -/
theorem grsCode_def (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    grsCode α v k = LinearMap.range (grsEvalLinearMap α v k) := (rfl)

/-- A word belongs to `grsCode α v k` if and only if it is the `v`-weighted evaluation on `α` of a
polynomial of degree strictly less than `k`. -/
@[simp, grind =]
theorem mem_grsCode {α : ι → F} {v : ι → Fˣ} {k : ℕ} {x : ι → F} :
    x ∈ grsCode α v k ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F k ∧ ∀ i, (v i : F) * f.eval (α i) = x i := by
  rw [grsCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨f, hf, fun _ ↦ rfl⟩
  · rintro ⟨f, hf, hfx⟩
    exact ⟨⟨f, hf⟩, funext hfx⟩

/-- Generalized Reed–Solomon codes are monotone in the degree bound `k`. -/
@[gcongr]
theorem grsCode_mono (α : ι → F) (v : ι → Fˣ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    grsCode α v k₁ ≤ grsCode α v k₂ := by
  intro x hx
  obtain ⟨f, hf, hfx⟩ := mem_grsCode.mp hx
  refine mem_grsCode.mpr ⟨f, ?_, hfx⟩
  rw [Polynomial.mem_degreeLT] at hf ⊢
  exact hf.trans_le (Nat.cast_le.mpr hk)

/-- The **Reed–Solomon evaluation code** `reedSolomonCode α k ≤ ι → F`, defined as the Generalized
Reed–Solomon code `grsCode α 1 k` with unit column multipliers `1`. -/
def reedSolomonCode (α : ι → F) (k : ℕ) : LinearCode F ι :=
  grsCode α 1 k

/-- `reedSolomonCode α k` is `grsCode α 1 k`. -/
theorem reedSolomonCode_def (α : ι → F) (k : ℕ) :
    reedSolomonCode α k = grsCode α 1 k := (rfl)

/-- A word belongs to `reedSolomonCode α k` if and only if it is the unweighted evaluation on `α`
of a polynomial of degree strictly less than `k`. -/
@[simp, grind =]
theorem mem_reedSolomonCode {α : ι → F} {k : ℕ} {x : ι → F} :
    x ∈ reedSolomonCode α k ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F k ∧ ∀ i, f.eval (α i) = x i := by
  simp [reedSolomonCode_def]

/-- Reed–Solomon codes are monotone in the degree bound `k`. -/
@[gcongr]
theorem reedSolomonCode_mono (α : ι → F) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    reedSolomonCode α k₁ ≤ reedSolomonCode α k₂ :=
  grsCode_mono α 1 hk

/-- `grsCode α v k` is the image of `reedSolomonCode α k` under the coordinatewise rescaling
monomial equivalence `monomialEquiv v (Equiv.refl ι)`. -/
theorem grsCode_eq_map_reedSolomonCode (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    grsCode α v k = (reedSolomonCode α k).map (monomialEquiv v (Equiv.refl ι)).toLinearMap := by
  ext x
  rw [Submodule.mem_map_equiv, mem_reedSolomonCode, mem_grsCode]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [monomialEquiv_symm_apply, Equiv.refl_apply]
  exact ⟨fun h ↦ by rw [← h, ← mul_assoc, Units.inv_mul, one_mul],
    fun h ↦ by rw [h, ← mul_assoc, Units.mul_inv, one_mul]⟩

/-- Every Generalized Reed–Solomon code `grsCode α v k` is monomially equivalent to the unweighted
Reed–Solomon code `reedSolomonCode α k` on the same evaluation locus. -/
theorem isMonomialEquivalent_grsCode_reedSolomonCode (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    IsMonomialEquivalent (grsCode α v k) (reedSolomonCode α k) :=
  (isMonomialEquivalent_iff.mpr ⟨v, Equiv.refl ι, (grsCode_eq_map_reedSolomonCode α v k).symm⟩).symm

/-- The **weighted Vandermonde generator matrix** `V_k(α, v) ∈ F^{Fin k × ι}` with `(r, i)`-entry
`(v i : F) * α i ^ (r : ℕ)`. -/
def grsVandermonde (α : ι → F) (v : ι → Fˣ) (k : ℕ) : Matrix (Fin k) ι F :=
  Matrix.of fun r : Fin k ↦ fun i : ι ↦ (v i : F) * α i ^ (r : ℕ)

/-- Explicit matrix constructor equation for `grsVandermonde`. -/
theorem grsVandermonde_def (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    grsVandermonde α v k = Matrix.of fun r : Fin k ↦ fun i : ι ↦ (v i : F) * α i ^ (r : ℕ) := (rfl)

/-- Entry formula for the weighted Vandermonde generator matrix `grsVandermonde α v k`. -/
@[simp, grind =]
theorem grsVandermonde_apply (α : ι → F) (v : ι → Fˣ) (k : ℕ) (r : Fin k) (i : ι) :
    grsVandermonde α v k r i = (v i : F) * α i ^ (r : ℕ) := (rfl)

/-- On `Fin n` with trivial column multipliers `v = 1`, the square `n × n` Vandermonde generator
matrix `grsVandermonde α 1 n` is the transpose of Mathlib's `Matrix.vandermonde α`. -/
theorem grsVandermonde_one_eq_transpose_vandermonde {n : ℕ} (α : Fin n → F) :
    grsVandermonde α 1 n = (Matrix.vandermonde α)ᵀ := by
  ext r i
  simp

/-- **Vandermonde generator presentation**: the row space `(grsVandermonde α v k).generatedBy`
equals `grsCode α v k`. -/
@[simp]
theorem generatedBy_grsVandermonde (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    (grsVandermonde α v k).generatedBy = grsCode α v k := by
  ext x
  rw [Matrix.mem_generatedBy_iff, mem_grsCode]
  constructor
  · rintro ⟨a, rfl⟩
    let f := (Polynomial.degreeLTEquiv F k).symm a
    refine ⟨f.val, f.property, fun i ↦ ?_⟩
    rw [Polynomial.eval_eq_sum_degreeLTEquiv f.property, LinearEquiv.apply_symm_apply,
      Matrix.vecMul_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [grsVandermonde_apply]; ring
  · rintro ⟨f, hf, hfx⟩
    refine ⟨Polynomial.degreeLTEquiv F k ⟨f, hf⟩, ?_⟩
    ext i
    rw [← hfx i, Polynomial.eval_eq_sum_degreeLTEquiv hf, Matrix.vecMul_apply, dotProduct,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [grsVandermonde_apply]; ring

/-- `grsVandermonde α v k` is a generator matrix for `grsCode α v k`. -/
theorem isGeneratorMatrix_grsVandermonde (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    (grsCode α v k).IsGeneratorMatrix (grsVandermonde α v k) := by
  rw [LinearCode.isGeneratorMatrix_def, generatedBy_grsVandermonde]

/-- `grsVandermonde α 1 k` is a generator matrix for `reedSolomonCode α k`. -/
theorem isGeneratorMatrix_reedSolomonCode (α : ι → F) (k : ℕ) :
    (reedSolomonCode α k).IsGeneratorMatrix (grsVandermonde α 1 k) := by
  rw [reedSolomonCode_def]
  exact isGeneratorMatrix_grsVandermonde α 1 k

/-- At degree bound `k = 0`, `grsCode α v 0` is the zero code `⊥`. -/
@[simp]
theorem grsCode_zero (α : ι → F) (v : ι → Fˣ) : grsCode α v 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  obtain ⟨f, hf, hfx⟩ := mem_grsCode.mp hx
  rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hf
  have hf0 : f = 0 := Polynomial.degree_eq_bot.mp (by
    cases hdeg : f.degree with
    | bot => rfl
    | coe d =>
      rw [hdeg] at hf
      exact absurd hf (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
  ext i
  simpa [hf0] using (hfx i).symm

/-- At degree bound `k = 0`, `reedSolomonCode α 0` is the zero code `⊥`. -/
@[simp]
theorem reedSolomonCode_zero (α : ι → F) : reedSolomonCode α 0 = ⊥ := by
  rw [reedSolomonCode_def, grsCode_zero]

end Definitions

/-! ### Parameters, MDS optimality, nodal weights, and Lagrange duality -/

section ParametersAndDuality

variable {F ι : Type*} [Field F] [Fintype ι]

/-- When `Fintype.card ι ≤ k` and `α` is injective, Lagrange interpolation shows that
`grsCode α v k` fills the entire ambient word space `⊤`. -/
theorem grsCode_eq_top_of_card_le {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : Fintype.card ι ≤ k) : grsCode α v k = ⊤ := by
  classical
  refine top_unique fun x _ ↦ mem_grsCode.mpr ?_
  let r : ι → F := fun i ↦ (↑(v i)⁻¹ : F) * x i
  let f : F[X] := Lagrange.interpolate Finset.univ α r
  refine ⟨f, ?_, fun i ↦ ?_⟩
  · rw [Polynomial.mem_degreeLT]
    refine (Lagrange.degree_interpolate_lt r hα.injOn).trans_le ?_
    rw [Finset.card_univ]
    exact Nat.cast_le.mpr hk
  · rw [Lagrange.eval_interpolate_at_node r hα.injOn (Finset.mem_univ i)]
    simp [r]

/-- When `Fintype.card ι ≤ k` and `α` is injective, `reedSolomonCode α k = ⊤`. -/
theorem reedSolomonCode_eq_top_of_card_le {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk : Fintype.card ι ≤ k) : reedSolomonCode α k = ⊤ := by
  rw [reedSolomonCode_def]
  exact grsCode_eq_top_of_card_le hα 1 hk

/-- When `α` is injective and `k ≤ Fintype.card ι`, the weighted evaluation map
`grsEvalLinearMap α v k` is injective because a nonzero polynomial of degree `< k` has fewer than
`k` roots. -/
theorem injective_grsEvalLinearMap {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Function.Injective (grsEvalLinearMap α v k) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, hf⟩ h0
  ext1
  rw [Polynomial.mem_degreeLT] at hf
  have hdeg : f.degree < ↑(Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]
    exact hf.trans_le (Nat.cast_le.mpr hk)
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn hdeg ?_
  intro i _
  have hi : (v i : F) * f.eval (α i) = 0 := congrFun h0 i
  exact (Units.mul_right_eq_zero (v i)).mp hi

/-- Bundled `F`-linear encoding isomorphism `Polynomial.degreeLT F k ≃ₗ[F] grsCode α v k` when
`α` is injective and `k ≤ Fintype.card ι`. -/
def grsEncodingEquiv {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Polynomial.degreeLT F k ≃ₗ[F] grsCode α v k :=
  LinearEquiv.ofInjective (grsEvalLinearMap α v k) (injective_grsEvalLinearMap hα v hk)

/-- Coercing `grsEncodingEquiv hα v hk f` to a word yields `grsEvalLinearMap α v k f`. -/
@[simp]
theorem coe_grsEncodingEquiv_apply {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) (f : Polynomial.degreeLT F k) :
    (grsEncodingEquiv hα v hk f : ι → F) = grsEvalLinearMap α v k f := (rfl)

/-- Applying `grsEvalLinearMap α v k` to the inverse encoding of a codeword `x ∈ grsCode α v k`
recovers the underlying word `x.1`. -/
@[simp]
theorem grsEvalLinearMap_grsEncodingEquiv_symm {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk : k ≤ Fintype.card ι) (x : grsCode α v k) :
    grsEvalLinearMap α v k ((grsEncodingEquiv hα v hk).symm x) = x.val := by
  rw [← coe_grsEncodingEquiv_apply hα v hk, LinearEquiv.apply_symm_apply]

/-- When `α` is injective and `k ≤ Fintype.card ι`, `grsCode α v k` has exact dimension `k`. -/
@[simp]
theorem finrank_grsCode {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Module.finrank F (grsCode α v k) = k := by
  rw [← (grsEncodingEquiv hα v hk).finrank_eq, (Polynomial.degreeLTEquiv F k).finrank_eq,
    Module.finrank_fin_fun]

/-- When `α` is injective and `k ≤ Fintype.card ι`, `reedSolomonCode α k` has exact dimension
`k`. -/
@[simp]
theorem finrank_reedSolomonCode {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Module.finrank F (reedSolomonCode α k) = k := by
  rw [reedSolomonCode_def, finrank_grsCode hα 1 hk]

/-- When `α` is injective and `k ≤ Fintype.card ι`, the rows of `grsVandermonde α v k` are linearly
independent over `F`. -/
theorem linearIndependent_row_grsVandermonde {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    LinearIndependent F (grsVandermonde α v k).row := by
  have hrk : (grsVandermonde α v k).rank = k := by
    rw [← Matrix.finrank_generatedBy, generatedBy_grsVandermonde, finrank_grsCode hα v hk]
  rw [← Matrix.finrank_span_range_row] at hrk
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  exact hrk.symm

/-- For `1 ≤ k ≤ Fintype.card ι` and `α` injective, `grsCode α v k` is nonzero (`≠ ⊥`). -/
theorem grsCode_ne_bot {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    grsCode α v k ≠ ⊥ := by
  intro h
  have hdim := finrank_grsCode hα v hk
  rw [h, finrank_bot] at hdim
  omega

/-- Every nonzero polynomial `f ∈ Polynomial.degreeLT F k` (`1 ≤ k ≤ Fintype.card ι`) evaluates
under `grsEvalLinearMap α v k` to a codeword of Hamming weight at least
`Fintype.card ι - k + 1`. -/
theorem card_sub_add_one_le_hammingNorm_grsEvalLinearMap [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    {f : Polynomial.degreeLT F k} (hf0 : f ≠ 0) :
    Fintype.card ι - k + 1 ≤ hammingNorm (grsEvalLinearMap α v k f) := by
  classical
  have hf_val : f.val ≠ 0 := Subtype.coe_injective.ne hf0
  have hdeg : f.val.natDegree < k :=
    (Polynomial.natDegree_lt_iff_degree_lt hf_val).mpr (Polynomial.mem_degreeLT.mp f.property)
  let Z : Finset ι := Finset.univ.filter fun i ↦ grsEvalLinearMap α v k f i = 0
  have hZ_img : Finset.image α Z ⊆ f.val.roots.toFinset := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, grsEvalLinearMap_apply,
      Units.mul_right_eq_zero] at hi
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_val, Polynomial.IsRoot.def]
    exact hi
  have hZ_card : Z.card ≤ k - 1 := by
    calc Z.card = (Finset.image α Z).card := (Finset.card_image_of_injective Z hα).symm
      _ ≤ f.val.roots.toFinset.card := Finset.card_le_card hZ_img
      _ ≤ Multiset.card f.val.roots := Multiset.toFinset_card_le _
      _ ≤ f.val.natDegree := Polynomial.card_roots' f.val
      _ ≤ k - 1 := by omega
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i ↦ grsEvalLinearMap α v k f i = 0)
  rw [Finset.card_univ] at hpart
  have hwt : hammingNorm (grsEvalLinearMap α v k f) =
      (Finset.univ.filter fun i ↦ ¬ grsEvalLinearMap α v k f i = 0).card := (rfl)
  rw [← hwt] at hpart
  change Z.card + hammingNorm (grsEvalLinearMap α v k f) = Fintype.card ι at hpart
  omega

/-- When `1 ≤ k ≤ Fintype.card ι` and `α` is injective, `grsCode α v k` has exact minimum Hamming
distance `Fintype.card ι - k + 1`. -/
@[simp]
theorem hammingMinDist_grsCode [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    (grsCode α v k : Set (ι → F)).hammingMinDist = Fintype.card ι - k + 1 := by
  have hne : grsCode α v k ≠ ⊥ := grsCode_ne_bot hα v hk1 hk
  have hub := finrank_add_hammingMinDist_le_card_add_one hne
  rw [finrank_grsCode hα v hk] at hub
  apply le_antisymm (by omega)
  have hne_add : (grsCode α v k).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  have hlb :
      Fintype.card ι - k + 1 ≤ ((grsCode α v k).toAddSubgroup : Set (ι → F)).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
    intro x hx hx0
    rw [Submodule.mem_toAddSubgroup, grsCode_def, LinearMap.mem_range] at hx
    obtain ⟨f, rfl⟩ := hx
    have hf0 : f ≠ 0 := fun h ↦ hx0 (by simp [h])
    exact card_sub_add_one_le_hammingNorm_grsEvalLinearMap hα v hk1 hk hf0
  simpa only [Submodule.coe_toAddSubgroup] using hlb

/-- When `1 ≤ k ≤ Fintype.card ι` and `α` is injective, `reedSolomonCode α k` has exact minimum
Hamming distance `Fintype.card ι - k + 1`. -/
@[simp]
theorem hammingMinDist_reedSolomonCode [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    (reedSolomonCode α k : Set (ι → F)).hammingMinDist = Fintype.card ι - k + 1 := by
  rw [reedSolomonCode_def, hammingMinDist_grsCode hα 1 hk1 hk]

/-- **Generalized Reed–Solomon codes are MDS**: when `1 ≤ k ≤ Fintype.card ι` and `α` is injective,
`grsCode α v k` is Maximum Distance Separable over `F`. -/
theorem isMDS_grsCode [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    IsMDS (grsCode α v k) := by
  have hne : grsCode α v k ≠ ⊥ := grsCode_ne_bot hα v hk1 hk
  rw [isMDS_iff_of_ne_bot hne, finrank_grsCode hα v hk, hammingMinDist_grsCode hα v hk1 hk]
  omega

/-- **Reed–Solomon codes are MDS**: when `1 ≤ k ≤ Fintype.card ι` and `α` is injective,
`reedSolomonCode α k` is Maximum Distance Separable over `F`. -/
theorem isMDS_reedSolomonCode [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    IsMDS (reedSolomonCode α k) := by
  rw [reedSolomonCode_def]
  exact isMDS_grsCode hα 1 hk1 hk

/-- The **barycentric nodal weight unit** `w_i(α) = ∏_{j ≠ i} (α i - α j)⁻¹ ∈ Fˣ` attached to an
injective evaluation locus `α : ι → F`. -/
def grsNodalUnit {α : ι → F} (hα : Function.Injective α) (i : ι) : Fˣ :=
  let _ := Classical.decEq ι
  Units.mk0 (Lagrange.nodalWeight Finset.univ α i)
    (Lagrange.nodalWeight_ne_zero hα.injOn (Finset.mem_univ i))

/-- Defining equation for `grsNodalUnit`. -/
theorem grsNodalUnit_def {α : ι → F} (hα : Function.Injective α) (i : ι) :
    grsNodalUnit hα i =
      let _ := Classical.decEq ι
      Units.mk0 (Lagrange.nodalWeight Finset.univ α i)
        (Lagrange.nodalWeight_ne_zero hα.injOn (Finset.mem_univ i)) := (rfl)

/-- When `[DecidableEq ι]` is available, the underlying field value of `grsNodalUnit hα i` agrees
with `Lagrange.nodalWeight Finset.univ α i`. -/
@[simp, grind =]
theorem coe_grsNodalUnit_eq_nodalWeight [DecidableEq ι] {α : ι → F}
    (hα : Function.Injective α) (i : ι) :
    (grsNodalUnit hα i : F) = Lagrange.nodalWeight Finset.univ α i := by
  rw [grsNodalUnit_def]
  dsimp only
  rw [Units.val_mk0]
  simp only [Lagrange.nodalWeight]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext j
  simp

/-- Product formula `∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹` for `(grsNodalUnit hα i : F)`. -/
theorem coe_grsNodalUnit [DecidableEq ι] {α : ι → F} (hα : Function.Injective α) (i : ι) :
    (grsNodalUnit hα i : F) = ∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹ := by
  rw [coe_grsNodalUnit_eq_nodalWeight, Lagrange.nodalWeight]

/-- **Barycentric Euler–Jacobi vanishing identity**: for any injective evaluation locus `α : ι → F`
and any polynomial `p : F[X]` with `p.degree < ↑(Fintype.card ι - 1)` (in particular, `p = 0` when
`Fintype.card ι ≤ 1`), the nodal-weighted evaluation sum vanishes:
`∑ i : ι, (grsNodalUnit hα i : F) * p.eval (α i) = 0`. -/
theorem sum_grsNodalUnit_mul_eval_eq_zero {α : ι → F} (hα : Function.Injective α)
    {p : F[X]} (hp : p.degree < ↑(Fintype.card ι - 1)) :
    ∑ i : ι, (grsNodalUnit hα i : F) * p.eval (α i) = 0 := by
  classical
  by_cases hn : Fintype.card ι ≤ 1
  · have hsub : Fintype.card ι - 1 = 0 := by omega
    rw [hsub, Nat.cast_zero] at hp
    have hp0 : p = 0 := Polynomial.degree_eq_bot.mp (by
      cases hp' : p.degree with
      | bot => rfl
      | coe d =>
        rw [hp'] at hp
        exact absurd hp (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
    simp [hp0]
  · have hlt : p.degree < ↑(Finset.univ : Finset ι).card := by
      rw [Finset.card_univ]
      refine hp.trans (Nat.cast_lt.mpr ?_)
      omega
    have hcoeff0 : p.coeff ((Finset.univ : Finset ι).card - 1) = 0 := by
      rw [Finset.card_univ]
      exact Polynomial.coeff_eq_zero_of_degree_lt hp
    have hsum := Lagrange.coeff_eq_sum (s := Finset.univ) hα.injOn hlt
    rw [hcoeff0] at hsum
    refine Eq.trans ?_ hsum.symm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coe_grsNodalUnit, div_eq_mul_inv, mul_comm, Finset.prod_inv_distrib]

/-- The **dual column multiplier family** `v_i^⋆ = v_i⁻¹ w_i(α) ∈ Fˣ` for the Euclidean dual of
`grsCode α v k`. -/
def grsDualMultiplier {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) (i : ι) : Fˣ :=
  (v i)⁻¹ * grsNodalUnit hα i

/-- Defining product formula for `grsDualMultiplier`. -/
theorem grsDualMultiplier_def {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) (i : ι) :
    grsDualMultiplier hα v i = (v i)⁻¹ * grsNodalUnit hα i := (rfl)

/-- Coercing `grsDualMultiplier hα v i` to `F` equals `(↑(v i)⁻¹ : F) * (grsNodalUnit hα i : F)`. -/
@[simp, grind =]
theorem coe_grsDualMultiplier {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) (i : ι) :
    (grsDualMultiplier hα v i : F) = (↑(v i)⁻¹ : F) * (grsNodalUnit hα i : F) := (rfl)

/-- **Explicit Euclidean dual of a Generalized Reed–Solomon code**: for every integer `k` with
`k ≤ Fintype.card ι` (including the boundary cases `k = 0` and `k = Fintype.card ι`), the Euclidean
dual of `grsCode α v k` is `grsCode α (grsDualMultiplier hα v) (Fintype.card ι - k)`. -/
@[simp]
theorem euclideanDual_grsCode {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Submodule.euclideanDual (grsCode α v k) =
      grsCode α (grsDualMultiplier hα v) (Fintype.card ι - k) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [grsCode_zero, Submodule.euclideanDual_bot_eq_top, Nat.sub_zero,
      grsCode_eq_top_of_card_le hα _ le_rfl]
  · by_cases hkn : k = Fintype.card ι
    · subst hkn
      rw [grsCode_eq_top_of_card_le hα v le_rfl, Submodule.euclideanDual_top_eq_bot,
        Nat.sub_self, grsCode_zero]
    · have hk1 : 1 ≤ k := by omega
      have hnk1 : 1 ≤ Fintype.card ι - k := by omega
      have hn2 : 2 ≤ Fintype.card ι := by omega
      have hle : grsCode α (grsDualMultiplier hα v) (Fintype.card ι - k) ≤
          Submodule.euclideanDual (grsCode α v k) := by
        intro y hy
        rw [Submodule.mem_euclideanDual]
        intro x hx
        obtain ⟨f, hf, hfx⟩ := mem_grsCode.mp hx
        obtain ⟨g, hg, hgy⟩ := mem_grsCode.mp hy
        rw [Polynomial.mem_degreeLT] at hf hg
        have hdot : x ⬝ᵥ y = ∑ i : ι, (grsNodalUnit hα i : F) * (f * g).eval (α i) := by
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hfx i, ← hgy i, coe_grsDualMultiplier, Polynomial.eval_mul]
          have hv : (v i : F) * (↑(v i)⁻¹ : F) = 1 := Units.mul_inv (v i)
          calc ((v i : F) * f.eval (α i)) *
                (((↑(v i)⁻¹ : F) * (grsNodalUnit hα i : F)) * g.eval (α i))
              = ((v i : F) * (↑(v i)⁻¹ : F)) *
                  ((grsNodalUnit hα i : F) * (f.eval (α i) * g.eval (α i))) := by ring
            _ = (grsNodalUnit hα i : F) * (f.eval (α i) * g.eval (α i)) := by rw [hv, one_mul]
        rw [hdot]
        apply sum_grsNodalUnit_mul_eval_eq_zero hα
        by_cases hfg0 : f * g = 0
        · rw [hfg0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · have hf0 : f ≠ 0 := left_ne_zero_of_mul hfg0
          have hg0 : g ≠ 0 := right_ne_zero_of_mul hfg0
          have hdf : f.natDegree < k :=
            (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr hf
          have hdg : g.natDegree < Fintype.card ι - k :=
            (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr hg
          rw [Polynomial.degree_eq_natDegree hfg0, Polynomial.natDegree_mul hf0 hg0]
          exact Nat.cast_lt.mpr (by omega)
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have hdim := Submodule.finrank_add_finrank_euclideanDual (grsCode α v k)
      rw [finrank_grsCode hα v hk] at hdim
      rw [finrank_grsCode hα _ (Nat.sub_le _ _)]
      omega

/-- Explicit Euclidean dual of a standard Reed–Solomon code `reedSolomonCode α k`: its dual is the
Generalized Reed–Solomon code `grsCode α (grsNodalUnit hα) (Fintype.card ι - k)` with barycentric
nodal multipliers. -/
theorem euclideanDual_reedSolomonCode {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Submodule.euclideanDual (reedSolomonCode α k) =
      grsCode α (grsNodalUnit hα) (Fintype.card ι - k) := by
  have hmult : grsDualMultiplier hα (1 : ι → Fˣ) = grsNodalUnit hα := by
    ext i
    simp [grsDualMultiplier_def]
  rw [reedSolomonCode_def, euclideanDual_grsCode hα 1 hk, hmult]

/-- Parity-check matrix characterization of `grsCode α v k`: for `k ≤ Fintype.card ι`, the dual
weighted Vandermonde matrix `grsVandermonde α (grsDualMultiplier hα v) (Fintype.card ι - k)` is a
parity-check matrix for `grsCode α v k`. -/
theorem isParityCheckMatrix_grsVandermonde_dual {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (grsCode α v k).IsParityCheckMatrix
      (grsVandermonde α (grsDualMultiplier hα v) (Fintype.card ι - k)) := by
  rw [LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
    euclideanDual_grsCode hα v hk]
  exact isGeneratorMatrix_grsVandermonde α (grsDualMultiplier hα v) (Fintype.card ι - k)

end ParametersAndDuality

/-! ### Concrete `[5, 3, 3]_5` Reed–Solomon witness over `ZMod 5` -/

section ConcreteWitness

section ZModPrime

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Full-alphabet Reed–Solomon code over `ZMod p` for any prime `p` and `1 ≤ k ≤ p` is MDS. -/
theorem isMDS_reedSolomonCode_zmod_id {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ p) :
    IsMDS (reedSolomonCode (id : ZMod p → ZMod p) k) :=
  isMDS_reedSolomonCode Function.injective_id hk1 (by simpa using hk)

end ZModPrime

/-- Local primality fact for `5`, used to synthesize `Field (ZMod 5)` in the concrete witnesses
below without leaking a global instance. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Non-vacuity witness: the full-length evaluation Reed–Solomon code
`reedSolomonCode (id : ZMod 5 → ZMod 5) 3` over `𝔽_5` is Maximum Distance Separable. -/
theorem isMDS_reedSolomonCode_zmod_five :
    IsMDS (reedSolomonCode (id : ZMod 5 → ZMod 5) 3) :=
  isMDS_reedSolomonCode_zmod_id (by omega) (by omega)

/-- The `[5, 3, 3]_5` Reed–Solomon code `reedSolomonCode (id : ZMod 5 → ZMod 5) 3` has dimension
`3` over `ZMod 5`. -/
theorem finrank_reedSolomonCode_zmod_five :
    Module.finrank (ZMod 5) (reedSolomonCode (id : ZMod 5 → ZMod 5) 3) = 3 :=
  finrank_reedSolomonCode Function.injective_id (by simp)

/-- The `[5, 3, 3]_5` Reed–Solomon code `reedSolomonCode (id : ZMod 5 → ZMod 5) 3` has minimum
Hamming distance `3`. -/
theorem hammingMinDist_reedSolomonCode_zmod_five :
    (reedSolomonCode (id : ZMod 5 → ZMod 5) 3 : Set (ZMod 5 → ZMod 5)).hammingMinDist = 3 :=
  hammingMinDist_reedSolomonCode Function.injective_id (by omega) (by simp)

/-- The Euclidean dual of `reedSolomonCode (id : ZMod 5 → ZMod 5) 3` is the `[5, 2, 4]_5`
Generalized Reed–Solomon code `grsCode id (grsNodalUnit Function.injective_id) 2`. -/
theorem euclideanDual_reedSolomonCode_zmod_five :
    Submodule.euclideanDual (reedSolomonCode (id : ZMod 5 → ZMod 5) 3) =
      grsCode (id : ZMod 5 → ZMod 5) (grsNodalUnit Function.injective_id) 2 := by
  simpa using euclideanDual_reedSolomonCode (α := (id : ZMod 5 → ZMod 5))
    Function.injective_id (k := 3) (by simp)

end ConcreteWitness

end TauCeti
