module

public import PaperLib.LinearAlgebra.Matrix.AdjugateGcd
public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.GroupTheory.Torsion
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.Matrix.InvariantFactor
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# Bordered Determinants, Sylvester Extensions, and Integer Matrix Critical Groups

1. **Bordered determinants (`CommRing R`)**: unconditional expansion
   `N.det * t - v ⬝ᵥ (N.adjugate *ᵥ u)`, symmetric/negated/`Option`/erasure forms, and diagonal
   cofactors `M.adjugate v₀ v₀ = det M_{≠ v₀}`.
2. **Definiteness & Sylvester**: `PosSemidef`/`PosDef` across `ℤ → ℚ → K`, `0 ≤ A.det` over `ℤ`,
   and sharp one-step Sylvester criteria on `n ⊕ Unit`, `Option n`, and `{x // x ≠ v₀}`.
3. **Integer critical group**: `intCokernel`, `intCriticalGroup`, unimodular/relabeling invariance,
   general square SNF splitting, finiteness, nonsingular cardinality, and `adjugateGcd` cyclicity.
4. **Corank-one theory**: `|Φ_M| = M.adjugateGcd`, sharp `(card ι - 2)`-minor gcd cyclicity,
   symmetric PSD `M.adjugate = |Φ_M| • vecMulVec R R`, and unit-coordinate splitting.
5. **Witnesses**: nonsingular and corank-one cyclic/non-cyclic examples.
-/

public section
open scoped Matrix
namespace Matrix
/-! ### 1. Bordered matrix determinant formula over arbitrary commutative rings -/
section BorderedDet
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
private def equivSumUnitOption (α : Type*) : α ⊕ Unit ≃ Option α :=
  ⟨Sum.elim some fun _ ↦ none, fun o ↦ o.elim (Sum.inr ()) Sum.inl,
   fun x ↦ by cases x <;> rfl, fun o ↦ by cases o <;> rfl⟩

private def equivSubNeSumUnit {ι : Type*} [DecidableEq ι] (v₀ : ι) :
    {x : ι // x ≠ v₀} ⊕ Unit ≃ ι :=
  ⟨Sum.elim Subtype.val fun _ ↦ v₀, fun x ↦ if hx : x = v₀ then Sum.inr () else Sum.inl ⟨x, hx⟩,
   fun s ↦ by cases s with | inl x => simp [x.property] | inr _ => simp,
   fun x ↦ by by_cases hx : x = v₀ <;> simp [hx]⟩

private lemma det_fromBlocks_border_single (N : Matrix n n R) (u : n → R) (j : n) :
    (fromBlocks N (replicateCol Unit u) (replicateRow Unit (Pi.single j 1)) 0).det =
      -((N.adjugate *ᵥ u) j) := by
  let M := fromBlocks N (replicateCol Unit u) (replicateRow Unit (Pi.single j (1 : R))) 0
  let σ : Equiv.Perm (n ⊕ Unit) := Equiv.swap (Sum.inl j) (Sum.inr ())
  have hsub : M.submatrix id σ =
      fromBlocks (N.updateCol j u) (replicateCol Unit (N.col j)) 0 1 := by
    ext (i | ⟨⟩) (k | ⟨⟩)
    · rcases eq_or_ne k j with rfl | h
      · simp [M, σ, Equiv.swap_apply_left]
      · simp [M, σ, Equiv.swap_apply_of_ne_of_ne (fun e ↦ h (Sum.inl.inj e)) Sum.inl_ne_inr, h]
    · simp [M, σ, Equiv.swap_apply_right]
    · rcases eq_or_ne k j with rfl | h
      · simp [M, σ, Equiv.swap_apply_left]
      · simp [M, σ, Equiv.swap_apply_of_ne_of_ne (fun e ↦ h (Sum.inl.inj e)) Sum.inl_ne_inr,
          Pi.single_eq_of_ne h]
    · simp [M, σ, Equiv.swap_apply_right]
  have hp : (M.submatrix id σ).det = Equiv.Perm.sign σ * M.det := by
    rw [← det_transpose, transpose_submatrix, det_permute, det_transpose]
  rw [hsub, det_fromBlocks_zero₂₁, det_one, mul_one, ← cramer_apply, cramer_eq_adjugate_mulVec,
    Equiv.Perm.sign_swap Sum.inl_ne_inr] at hp
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hp
  exact neg_eq_iff_eq_neg.mp hp.symm

private lemma det_updateRow_finset_sum {m ι : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m R) (i : m) (s : Finset ι) (f : ι → m → R) :
    (A.updateRow i (∑ k ∈ s, f k)).det = ∑ k ∈ s, (A.updateRow i (f k)).det := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det_eq_zero_of_row_eq_zero i]
  | insert a s ha ih => simp [Finset.sum_insert ha, det_updateRow_add, ih]

/-- Bordered matrix determinant formula over any commutative ring (no invertibility needed). -/
theorem det_fromBlocks_border (N : Matrix n n R) (u v : n → R) (t : R) :
    (fromBlocks N (replicateCol Unit u) (replicateRow Unit v) (of fun _ _ ↦ t)).det =
      N.det * t - v ⬝ᵥ (N.adjugate *ᵥ u) := by
  let M0 := fromBlocks N (replicateCol Unit u) (replicateRow Unit (0 : n → R)) 0
  have hzero : (M0.updateRow (Sum.inr ()) (Sum.elim v (0 : Unit → R))).det =
      -(v ⬝ᵥ (N.adjugate *ᵥ u)) := by
    rw [show M0.updateRow (Sum.inr ()) (Sum.elim v 0) = M0.updateRow (Sum.inr ())
        (∑ j : n, v j • Sum.elim (Pi.single j (1 : R)) (0 : Unit → R)) by ext (i | ⟨⟩) (k | ⟨⟩) <;>
          simp [M0, Finset.sum_apply, Pi.smul_apply, Pi.single_apply],
      det_updateRow_finset_sum]
    simp_rw [det_updateRow_smul]; rw [dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [show M0.updateRow (Sum.inr ()) (Sum.elim (Pi.single j (1 : R)) (0 : Unit → R)) =
          fromBlocks N (replicateCol Unit u) (replicateRow Unit (Pi.single j 1)) 0 by
        ext (i | ⟨⟩) (k | ⟨⟩) <;> [simp [M0]; simp [M0]; (by_cases h : k = j <;> simp [h]);
          simp [M0]], det_fromBlocks_border_single]; ring
  rw [show fromBlocks N (replicateCol Unit u) (replicateRow Unit v) (of fun _ _ ↦ t) =
        M0.updateRow (Sum.inr ()) (Sum.elim (0 : n → R) (fun _ ↦ t) + Sum.elim v (0 : Unit → R)) by
      ext (i | ⟨⟩) (k | ⟨⟩) <;> simp [M0], det_updateRow_add, hzero,
    show M0.updateRow (Sum.inr ()) (Sum.elim (0 : n → R) (fun _ ↦ t)) =
      fromBlocks N (replicateCol Unit u) 0 (of fun _ _ ↦ t) by ext (i | ⟨⟩) (k | ⟨⟩) <;> simp [M0],
    det_fromBlocks_zero₂₁, det_unique (of fun _ _ : Unit ↦ t), of_apply, sub_eq_add_neg]

/-- Symmetric bordered determinant formula for `Matrix.blockBorder` over any `CommRing`. -/
theorem det_blockBorder_eq_det_mul_sub (N : Matrix n n R) (u : n → R) (t : R) :
    (blockBorder N u t).det = N.det * t - u ⬝ᵥ (N.adjugate *ᵥ u) :=
  blockBorder_def N u t ▸ det_fromBlocks_border N u u t

/-- Negated-border determinant formula over any commutative ring. -/
theorem det_fromBlocks_border_neg (N : Matrix n n R) (T : n → R) (t : R) :
    (fromBlocks N (-replicateCol Unit T) (-replicateRow Unit T) (of fun _ _ ↦ t)).det =
      N.det * t - T ⬝ᵥ (N.adjugate *ᵥ T) := by
  rw [show fromBlocks N (-replicateCol Unit T) (-replicateRow Unit T) (of fun _ _ ↦ t) =
      fromBlocks N (replicateCol Unit (-T)) (replicateRow Unit (-T)) (of fun _ _ ↦ t) by
      ext (i | ⟨⟩) (k | ⟨⟩) <;> simp, det_fromBlocks_border]; simp [mulVec_neg]

private lemma det_eq_border_of_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : n ⊕ Unit ≃ ι) (M : Matrix ι ι R) :
    M.det = (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det * M (e (Sum.inr ())) (e (Sum.inr ())) -
      (fun j ↦ M (e (Sum.inr ())) (e (Sum.inl j))) ⬝ᵥ
        ((M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).adjugate *ᵥ
          (fun i ↦ M (e (Sum.inl i)) (e (Sum.inr ())))) := by
  rw [← det_submatrix_equiv_self e M,
    show M.submatrix e e = fromBlocks (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))
      (replicateCol Unit (fun i ↦ M (e (Sum.inl i)) (e (Sum.inr ()))))
      (replicateRow Unit (fun j ↦ M (e (Sum.inr ())) (e (Sum.inl j))))
      (of fun _ _ ↦ M (e (Sum.inr ())) (e (Sum.inr ()))) by ext (i | ⟨⟩) (j | ⟨⟩) <;> rfl,
    det_fromBlocks_border]

/-- Bordered determinant expansion on `Option n`, splitting off `none`. -/
theorem det_option_eq_submatrix_some (M : Matrix (Option n) (Option n) R) :
    M.det = (M.submatrix some some).det * M none none - (fun j ↦ M none (some j)) ⬝ᵥ
      ((M.submatrix some some).adjugate *ᵥ fun i ↦ M (some i) none) :=
  det_eq_border_of_equiv (equivSumUnitOption n) M

/-- Bordered determinant expansion splitting off an arbitrary single index `v₀ : ι`. -/
theorem det_eq_submatrix_ne_mul_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (v₀ : ι) :
    M.det = (M.submatrix (Subtype.val : {x // x ≠ v₀} → ι) Subtype.val).det * M v₀ v₀ -
      (fun j : {x // x ≠ v₀} ↦ M v₀ j.val) ⬝ᵥ
        ((M.submatrix (Subtype.val : {x // x ≠ v₀} → ι) Subtype.val).adjugate *ᵥ
          (fun i : {x // x ≠ v₀} ↦ M i.val v₀)) :=
  det_eq_border_of_equiv (equivSubNeSumUnit v₀) M

/-- Diagonal cofactor identity `M.adjugate v₀ v₀ = det M_{≠ v₀}` over any commutative ring. -/
theorem adjugate_apply_self_eq_det_submatrix_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (v₀ : ι) :
    M.adjugate v₀ v₀ = (M.submatrix (Subtype.val : {x // x ≠ v₀} → ι) Subtype.val).det := by
  rw [adjugate_apply, det_eq_submatrix_ne_mul_sub _ v₀,
    show (M.updateRow v₀ (Pi.single v₀ 1)).submatrix Subtype.val Subtype.val =
      M.submatrix (Subtype.val : {x // x ≠ v₀} → ι) Subtype.val by ext i j; simp [i.property],
    show (fun j : {x // x ≠ v₀} ↦ (M.updateRow v₀ (Pi.single v₀ 1)) v₀ j.val) = 0 by
      ext j; simp [Pi.single_eq_of_ne j.property]]; simp
end BorderedDet
/-! ### 2. Symmetric `ℤ`/`ℚ`/`ℝ` definiteness transfer and Sylvester one-step extensions -/
/-- Positive semidefiniteness over `ℤ` agrees with positive semidefiniteness over `ℚ`. -/
theorem posSemidef_map_intCast_rat_iff {n : Type*} [Finite n] {A : Matrix n n ℤ} :
    A.PosSemidef ↔ (A.map (Int.cast : ℤ → ℚ)).PosSemidef := by
  classical
  have _i : Fintype n := Fintype.ofFinite n
  refine ⟨fun hA ↦ PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; simpa using congrArg (Int.cast : ℤ → ℚ) (hA.isHermitian.apply i j)) fun x ↦ ?_,
    fun hA ↦ ⟨by ext i j; simpa using hA.isHermitian.apply i j, fun x ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
    have hc' : ∀ i, ∃ y : ℤ, (y : ℚ) = ((c : ℤ) : ℚ) * x i := fun i ↦
      let ⟨y, hy⟩ := hc i; ⟨y, by simpa [Algebra.smul_def] using hy⟩
    choose z hz using hc'; have hc0 : (c : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero c
    have key : ((star z ⬝ᵥ (A *ᵥ z) : ℤ) : ℚ) =
        ((c : ℤ) : ℚ) ^ 2 * (star x ⬝ᵥ ((A.map (Int.cast : ℤ → ℚ)) *ᵥ x)) := by
      simp only [Matrix.dot_mulVec_eq_sum_sum, star_trivial, Finset.mul_sum]; push_cast
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [hz, hz, Matrix.map_apply]; ring
    exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℚ) < ((c : ℤ) : ℚ) ^ 2)).mp
      (key ▸ (by exact_mod_cast hA.dotProduct_mulVec_nonneg z : (0 : ℚ) ≤ _))
  · have h := hA.2 (x.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero)
    rw [Finsupp.sum_mapRange_index fun _ ↦ by simp] at h
    simp only [Finsupp.sum_mapRange_index, star_trivial, Matrix.map_apply, mul_zero,
      implies_true] at h; exact_mod_cast h

/-- Positive semidefiniteness of an integer matrix transfers to any star-ordered field `K`. -/
theorem posSemidef_map_intCast_field_iff {n K : Type*} [Finite n] [Field K] [LinearOrder K]
    [StarRing K] [StarOrderedRing K] {A : Matrix n n ℤ} :
    A.PosSemidef ↔ (A.map (Int.cast : ℤ → K)).PosSemidef := by
  rw [posSemidef_map_intCast_rat_iff, ← Matrix.posSemidef_map_ratCast_iff (F := K)]
  simp [Matrix.map_map, Function.comp_def]

/-- Positive semidefiniteness of an integer matrix over `ℤ` agrees with its cast to `ℝ`. -/
theorem posSemidef_map_intCast_real_iff {n : Type*} [Finite n] {A : Matrix n n ℤ} :
    A.PosSemidef ↔ (A.map (Int.cast : ℤ → ℝ)).PosSemidef := posSemidef_map_intCast_field_iff

/-- Positive definiteness of an integer matrix transfers to any star-ordered field `K`. -/
theorem posDef_map_intCast_field_iff {n K : Type*} [Finite n] [Field K] [LinearOrder K]
    [StarRing K] [StarOrderedRing K] {A : Matrix n n ℤ} :
    A.PosDef ↔ (A.map (Int.cast : ℤ → K)).PosDef := by
  rw [show A.map (Int.cast : ℤ → K) = (A.map (Int.cast : ℤ → ℚ)).map Rat.cast by ext i j; simp,
    TauCeti.Matrix.posDef_map_ratCast_iff, TauCeti.Matrix.posDef_map_intCast_iff]

/-- Every positive semidefinite integer matrix has nonnegative determinant. -/
theorem PosSemidef.det_nonneg_of_int {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hA : A.PosSemidef) : 0 ≤ A.det := by
  have hR : (0 : ℝ) ≤ (A.map (Int.cast : ℤ → ℝ)).det :=
    (posSemidef_map_intCast_real_iff.mp hA).det_nonneg
  rw [show (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) A).symm] at hR; exact_mod_cast hR

/-- Every diagonal cofactor `A.adjugate i i` of a PSD integer matrix is nonnegative. -/
theorem PosSemidef.adjugate_diag_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hA : A.PosSemidef) (i : n) : 0 ≤ A.adjugate i i :=
  (adjugate_apply_self_eq_det_submatrix_ne A i).symm ▸
    (hA.submatrix (Subtype.val : {x // x ≠ i} → n)).det_nonneg_of_int

private lemma sylvester_rat_setup {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ Unit) (n ⊕ Unit) ℤ} (hM : M.IsSymm) (h₁₁ : M.toBlocks₁₁.PosDef) :
    let MQ : Matrix (n ⊕ Unit) (n ⊕ Unit) ℚ := M.map (Int.cast : ℤ → ℚ)
    let u : n → ℚ := fun i ↦ MQ (Sum.inl i) (Sum.inr ())
    MQ = blockBorder MQ.toBlocks₁₁ u (MQ (Sum.inr ()) (Sum.inr ())) ∧ MQ.toBlocks₁₁.PosDef ∧
      0 < MQ.toBlocks₁₁.det ∧ ((M.det : ℤ) : ℚ) =
        MQ.toBlocks₁₁.det *
          schurComplementScalar MQ.toBlocks₁₁ u (MQ (Sum.inr ()) (Sum.inr ())) := by
  intro MQ u
  have hblk : MQ = blockBorder MQ.toBlocks₁₁ u (MQ (Sum.inr ()) (Sum.inr ())) :=
    eq_blockBorder_of_isSymm (by ext i j; simp [MQ, hM.apply i j])
  have h11 : MQ.toBlocks₁₁ = M.toBlocks₁₁.map (Int.cast : ℤ → ℚ) := by ext i j; rfl
  have h11Q : MQ.toBlocks₁₁.PosDef := h11 ▸ TauCeti.Matrix.posDef_map_intCast_iff.mpr h₁₁
  have hdet11 : (0 : ℚ) < MQ.toBlocks₁₁.det := h11Q.det_pos
  refine ⟨hblk, h11Q, hdet11, ?_⟩
  rw [show ((M.det : ℤ) : ℚ) = MQ.det by simpa [MQ] using RingHom.map_det (Int.castRingHom ℚ) M]
  exact hblk ▸ det_blockBorder (isUnit_iff_ne_zero.mpr hdet11.ne') u _

/-- Sylvester one-step positive-definite extension on `n ⊕ Unit` over `ℤ`. -/
theorem posDef_iff_det_pos_of_toBlocks₁₁_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ Unit) (n ⊕ Unit) ℤ} (hM : M.IsSymm) (h₁₁ : M.toBlocks₁₁.PosDef) :
    M.PosDef ↔ 0 < M.det := by
  obtain ⟨hblk, h₁₁Q, hdet11, hcast⟩ := sylvester_rat_setup hM h₁₁
  rw [← TauCeti.Matrix.posDef_map_intCast_iff, hblk, posDef_blockBorder_iff, and_iff_right h₁₁Q,
    show (0 < M.det) ↔ (0 : ℚ) < ((M.det : ℤ) : ℚ) by exact_mod_cast Iff.rfl,
    hcast, mul_pos_iff_of_pos_left hdet11]

/-- Sylvester one-step positive-semidefinite extension on `n ⊕ Unit` over `ℤ`. -/
theorem posSemidef_iff_det_nonneg_of_toBlocks₁₁_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ Unit) (n ⊕ Unit) ℤ} (hM : M.IsSymm) (h₁₁ : M.toBlocks₁₁.PosDef) :
    M.PosSemidef ↔ 0 ≤ M.det := by
  obtain ⟨hblk, h₁₁Q, hdet11, hcast⟩ := sylvester_rat_setup hM h₁₁
  rw [posSemidef_map_intCast_rat_iff, hblk, posSemidef_blockBorder_iff_of_posDef h₁₁Q,
    show (0 ≤ M.det) ↔ (0 : ℚ) ≤ ((M.det : ℤ) : ℚ) by exact_mod_cast Iff.rfl,
    hcast, mul_nonneg_iff_of_pos_left hdet11]

private lemma posDef_iff_det_pos_of_equiv {n ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : n ⊕ Unit ≃ ι) {M : Matrix ι ι ℤ} (hM : M.IsSymm)
    (hsub : (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).PosDef) : M.PosDef ↔ 0 < M.det := by
  classical
  have : Fintype n := Fintype.ofInjective (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
  rw [← posDef_submatrix_equiv e,
    posDef_iff_det_pos_of_toBlocks₁₁_posDef (hM.submatrix e) hsub, det_submatrix_equiv_self]

private lemma posSemidef_iff_det_nonneg_of_equiv {n ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : n ⊕ Unit ≃ ι) {M : Matrix ι ι ℤ} (hM : M.IsSymm)
    (hsub : (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).PosDef) : M.PosSemidef ↔ 0 ≤ M.det := by
  classical
  have : Fintype n := Fintype.ofInjective (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
  rw [← posSemidef_submatrix_equiv e,
    posSemidef_iff_det_nonneg_of_toBlocks₁₁_posDef (hM.submatrix e) hsub, det_submatrix_equiv_self]

/-- Sylvester one-step PD extension on `Option n` over `ℤ`. -/
theorem posDef_option_iff_det_pos {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (Option n) (Option n) ℤ} (hM : M.IsSymm) (hsub : (M.submatrix some some).PosDef) :
    M.PosDef ↔ 0 < M.det := posDef_iff_det_pos_of_equiv (equivSumUnitOption n) hM hsub

/-- Sylvester one-step PSD extension on `Option n` over `ℤ`. -/
theorem posSemidef_option_iff_det_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (Option n) (Option n) ℤ} (hM : M.IsSymm) (hsub : (M.submatrix some some).PosDef) :
    M.PosSemidef ↔ 0 ≤ M.det := posSemidef_iff_det_nonneg_of_equiv (equivSumUnitOption n) hM hsub

/-- Sylvester one-step PD extension deleting an arbitrary index `v₀ : ι`. -/
theorem posDef_iff_det_pos_of_submatrix_ne_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} (hM : M.IsSymm) (v₀ : ι)
    (hsub : (M.submatrix (Subtype.val : {x // x ≠ v₀} → ι) Subtype.val).PosDef) :
    M.PosDef ↔ 0 < M.det := posDef_iff_det_pos_of_equiv (equivSubNeSumUnit v₀) hM hsub

/-- One-way Sylvester PD extension deleting an arbitrary index `v₀ : ι`. -/
theorem posDef_of_submatrix_posDef_of_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} (hM : M.IsSymm) (v₀ : ι)
    (hsub : (M.submatrix (Subtype.val : {x // x ≠ v₀} → ι) Subtype.val).PosDef)
    (hdet : 0 < M.det) : M.PosDef := (posDef_iff_det_pos_of_submatrix_ne_posDef hM v₀ hsub).mpr hdet

/-- Sylvester one-step PSD extension deleting an arbitrary index `v₀ : ι`. -/
theorem posSemidef_iff_det_nonneg_of_submatrix_ne_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} (hM : M.IsSymm) (v₀ : ι)
    (hsub : (M.submatrix (Subtype.val : {x // x ≠ v₀} → ι) Subtype.val).PosDef) :
    M.PosSemidef ↔ 0 ≤ M.det := posSemidef_iff_det_nonneg_of_equiv (equivSubNeSumUnit v₀) hM hsub

/-! ### 3. Integer matrix cokernel and critical group -/
section CriticalGroupDefs
variable {n : Type*} [Fintype n]
/-- The integer cokernel `(n → ℤ) ⧸ range M.mulVecLin` of a square integer matrix `M`. -/
abbrev intCokernel (M : Matrix n n ℤ) : Type _ := (n → ℤ) ⧸ LinearMap.range M.mulVecLin

/-- The critical group (torsion cokernel) of a square integer matrix `M` over `ℤ`. -/
@[expose] def intCriticalGroup (M : Matrix n n ℤ) := Submodule.torsion ℤ (intCokernel M)

/-- Definitional equation for `Matrix.intCriticalGroup`. -/
theorem intCriticalGroup_def (M : Matrix n n ℤ) :
    intCriticalGroup M = Submodule.torsion ℤ (intCokernel M) := rfl

/-- Membership characterization for `Matrix.intCriticalGroup`. -/
@[simp] theorem mem_intCriticalGroup_iff (M : Matrix n n ℤ) (x : intCokernel M) :
    x ∈ intCriticalGroup M ↔ ∃ c : ℤ, c ≠ 0 ∧ c • x = 0 :=
  ⟨fun ⟨⟨c, hc⟩, hcx⟩ ↦ ⟨c, mem_nonZeroDivisors_iff_ne_zero.mp hc, hcx⟩,
   fun ⟨c, hc, hcx⟩ ↦ ⟨⟨c, mem_nonZeroDivisors_iff_ne_zero.mpr hc⟩, hcx⟩⟩

/-- An element of `intCokernel M` lies in `intCriticalGroup M` iff it has finite order. -/
theorem mem_intCriticalGroup_iff_isOfFinAddOrder (M : Matrix n n ℤ) (x : intCokernel M) :
    x ∈ intCriticalGroup M ↔ IsOfFinAddOrder x := by
  rw [mem_intCriticalGroup_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨fun ⟨c, hc, hcx⟩ ↦ ⟨c.natAbs, Int.natAbs_pos.mpr hc, ?_⟩,
    fun ⟨k, hk, hkx⟩ ↦ ⟨k, Int.natCast_ne_zero.mpr hk.ne', by simpa [natCast_zsmul] using hkx⟩⟩
  rcases Int.natAbs_eq c with h | h <;>
    simpa [← h, ← natCast_zsmul, neg_smul, neg_eq_zero] using hcx

private def torsionEquivOfAddEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : Submodule.torsion ℤ G ≃+ Submodule.torsion ℤ H :=
  ⟨⟨fun x ↦ ⟨e x.val, let ⟨⟨c, hc⟩, hcx⟩ := x.property; ⟨⟨c, hc⟩, by
      change c • e x.val = 0; rw [← map_zsmul, show c • x.val = 0 from hcx, map_zero]⟩⟩,
    fun y ↦ ⟨e.symm y.val, let ⟨⟨c, hc⟩, hcy⟩ := y.property; ⟨⟨c, hc⟩, by
      change c • e.symm y.val = 0; rw [← map_zsmul, show c • y.val = 0 from hcy, map_zero]⟩⟩,
    fun x ↦ Subtype.ext (e.symm_apply_apply x.val), fun y ↦ Subtype.ext (e.apply_symm_apply y.val)⟩,
   fun x y ↦ Subtype.ext (e.map_add x.val y.val)⟩

private def torsionProdFreeEquiv {G F : Type*} [AddCommGroup G] [AddCommGroup F]
    (hF : ∀ c : ℤ, c ≠ 0 → ∀ x : F, c • x = 0 → x = 0) :
    Submodule.torsion ℤ (G × F) ≃+ Submodule.torsion ℤ G :=
  ⟨⟨fun x ↦ ⟨x.val.1, let ⟨⟨c, hc⟩, hcx⟩ := x.property
      ⟨⟨c, hc⟩, congrArg Prod.fst (show c • x.val = 0 from hcx)⟩⟩,
    fun y ↦ ⟨(y.val, 0), let ⟨⟨c, hc⟩, hcy⟩ := y.property
      ⟨⟨c, hc⟩, Prod.ext (show c • y.val = 0 from hcy) (smul_zero c)⟩⟩,
    fun x ↦ let ⟨⟨c, hc⟩, hcx⟩ := x.property; Subtype.ext (Prod.ext rfl (hF c
      (mem_nonZeroDivisors_iff_ne_zero.mp hc) x.val.2
      (congrArg Prod.snd (show c • x.val = 0 from hcx))).symm),
    fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Two-sided unimodular invariance of `intCokernel`. -/
noncomputable def intCokernelEquivOfUnitMul [DecidableEq n] {U M V : Matrix n n ℤ}
    (hU : IsUnit U.det) (hV : IsUnit V.det) : intCokernel (U * M * V) ≃+ intCokernel M := by
  let eU : (n → ℤ) ≃+ (n → ℤ) :=
    ⟨⟨(U⁻¹ *ᵥ ·), (U *ᵥ ·), fun _ ↦ by simp [mulVec_mulVec, mul_nonsing_inv _ hU],
      fun _ ↦ by simp [mulVec_mulVec, nonsing_inv_mul _ hU]⟩, mulVec_add _⟩
  refine QuotientAddGroup.congr _ _ eU (by
    ext y; simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
      mulVecLin_apply]
    refine ⟨fun ⟨_, ⟨x, hx⟩, h⟩ ↦ ⟨V *ᵥ x, by
        simp [← h, ← hx, eU, mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hU]⟩,
      fun ⟨w, hw⟩ ↦ ⟨(U * M * V) *ᵥ (V⁻¹ *ᵥ w), ⟨V⁻¹ *ᵥ w, rfl⟩, by
        rw [← hw]; change U⁻¹ *ᵥ ((U * M * V) *ᵥ (V⁻¹ *ᵥ w)) = M *ᵥ w
        rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc U⁻¹ (U * M) V,
          ← Matrix.mul_assoc U⁻¹ U M, nonsing_inv_mul _ hU, Matrix.one_mul,
          Matrix.mul_assoc M V V⁻¹, mul_nonsing_inv _ hV, Matrix.mul_one]⟩⟩)

/-- Two-sided unimodular invariance of `intCriticalGroup`. -/
noncomputable def intCriticalGroupEquivOfUnitMul [DecidableEq n] {U M V : Matrix n n ℤ}
    (hU : IsUnit U.det) (hV : IsUnit V.det) :
    intCriticalGroup (U * M * V) ≃+ intCriticalGroup M :=
  torsionEquivOfAddEquiv (intCokernelEquivOfUnitMul hU hV)

/-- Index-relabeling invariance of `intCokernel`. -/
def intCokernelEquivSubmatrix {κ : Type*} [Fintype κ] (e : κ ≃ n) (M : Matrix n n ℤ) :
    intCokernel (M.submatrix e e) ≃+ intCokernel M := by
  let ψ : (κ → ℤ) ≃+ (n → ℤ) := ⟨⟨(· ∘ e.symm), (· ∘ e), fun _ ↦ by ext; simp,
    fun _ ↦ by ext; simp⟩, fun _ _ ↦ rfl⟩
  refine QuotientAddGroup.congr _ _ ψ (by
    ext w; simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
      mulVecLin_apply]
    exact ⟨fun ⟨_, ⟨v, hv⟩, h⟩ ↦ ⟨ψ v, funext fun j ↦ by
        rw [← h, ← hv]; simp [ψ, mulVec, dotProduct, ← e.sum_comp]⟩,
      fun ⟨u, hu⟩ ↦ ⟨(M.submatrix e e) *ᵥ (ψ.symm u), ⟨ψ.symm u, rfl⟩,
        funext fun j ↦ by rw [← hu]; simp [ψ, mulVec, dotProduct, ← e.sum_comp]⟩⟩)

/-- Index-relabeling invariance of `intCriticalGroup`. -/
def intCriticalGroupEquivSubmatrix {κ : Type*} [Fintype κ] (e : κ ≃ n) (M : Matrix n n ℤ) :
    intCriticalGroup (M.submatrix e e) ≃+ intCriticalGroup M :=
  torsionEquivOfAddEquiv (intCokernelEquivSubmatrix e M)
end CriticalGroupDefs
private abbrev IsSquareSNF {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) {r : ℕ}
    (U V : GL (Fin (Fintype.card ι)) ℤ) (d : Fin r → ℤ) : Prop :=
  (U : Matrix _ _ ℤ) * M.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm *
    (V : Matrix _ _ ℤ) = rectDiagonal (Fintype.card ι) (Fintype.card ι) d

private noncomputable def intCokernelRectDiagonalEquiv {k r : ℕ} (hr : r ≤ k) (d : Fin r → ℤ)
    (hd_pos : ∀ i, 0 < d i) :
    intCokernel (rectDiagonal k k d) ≃+ (Fin (k - r) → ℤ) × (∀ i : Fin r, ZMod (d i).natAbs) := by
  let φ : (Fin k → ℤ) →+ (Fin (k - r) → ℤ) × (∀ i : Fin r, ZMod (d i).natAbs) :=
    ⟨⟨fun x ↦ (fun j ↦ x ⟨r + j.val, by omega⟩, fun i ↦ (x (Fin.castLE hr i) : ZMod (d i).natAbs)),
      by ext i <;> simp⟩, fun _ _ ↦ by ext i <;> simp⟩
  have hsurj : Function.Surjective φ := fun ⟨u, y⟩ ↦ by
    choose z hz using fun i ↦ ZMod.intCast_surjective (y i)
    refine ⟨fun t ↦ if ht : t.val < r then z ⟨t.val, ht⟩ else u ⟨t.val - r, by omega⟩, ?_⟩
    ext j
    · simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, show ¬ (r +
        j.val < r) by omega, ↓reduceDIte]
      exact congrArg u (Fin.ext (by dsimp; omega))
    · simpa [φ, j.isLt] using hz j
  have hker : φ.ker = (LinearMap.range (rectDiagonal k k d).mulVecLin).toAddSubgroup := by
    ext x; simp only [AddMonoidHom.mem_ker, Prod.ext_iff, funext_iff, φ, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
      mulVecLin_apply, Int.natAbs_of_nonneg (hd_pos _).le]
    refine ⟨fun ⟨hf, ht⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨fun j ↦ ?_, fun i ↦ ?_⟩⟩
    · choose q hq using ht
      refine ⟨fun t ↦ if h : t.val < r then q ⟨t.val, h⟩ else 0, fun t ↦ ?_⟩
      rw [rectDiagonal_mulVec_apply]; by_cases h : t.val < r
      · simpa [h, t.isLt] using (hq ⟨t.val, h⟩).symm
      · simpa [h] using ((Fin.ext (by dsimp; omega) : (⟨r + (t.val - r), by omega⟩ : Fin k) = t) ▸
          hf ⟨t.val - r, by omega⟩).symm
    · simpa [rectDiagonal_mulVec_apply, show ¬ (r + j.val < r) by omega] using
        (hv ⟨r + j.val, by omega⟩).symm
    · have hi := hv (Fin.castLE hr i); rw [rectDiagonal_mulVec_apply] at hi
      simp only [Fin.val_castLE, i.isLt, lt_of_lt_of_le i.isLt hr, and_self, ↓reduceDIte] at hi
      exact ⟨v (Fin.castLE hr i), hi.symm⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

private lemma rectDiagonal_eq_diagonal_pad {k r : ℕ} (d : Fin r → ℤ) :
    rectDiagonal k k d = diagonal (fun i : Fin k ↦ if h : i.val < r then d ⟨i.val, h⟩ else 0) := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases h : i.val < r <;>
      simp [rectDiagonal_apply_same, rectDiagonal_apply_of_ge, Nat.le_of_not_lt, h]
  · simp [rectDiagonal_apply_ne k k d (Fin.val_ne_of_ne hij), diagonal_apply_ne _ hij]

private lemma isUnit_det_gl {k : ℕ} (U : GL (Fin k) ℤ) :
    IsUnit (U : Matrix (Fin k) (Fin k) ℤ).det := (isUnit_iff_isUnit_det _).mp U.isUnit

private def torsionPiZModEquiv {r : ℕ} (d : Fin r → ℤ) (hd_pos : ∀ i, 0 < d i) :
    Submodule.torsion ℤ (∀ i : Fin r, ZMod (d i).natAbs) ≃+ (∀ i : Fin r, ZMod (d i).natAbs) :=
  ⟨⟨Subtype.val, fun y ↦ ⟨y, ⟨∏ i, d i, mem_nonZeroDivisors_iff_ne_zero.mpr <|
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd_pos i).ne'⟩, funext fun i ↦ by
    change (∏ j, d j) • y i = 0; rw [zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (by rw [Int.natAbs_of_nonneg (hd_pos i).le]
          exact Finset.dvd_prod_of_mem d (Finset.mem_univ i)), zero_mul]⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private noncomputable def snfCokernelEquiv {ι : Type*} [Fintype ι] {M : Matrix ι ι ℤ}
    {r : ℕ} (hr : r ≤ Fintype.card ι) {U V : GL (Fin (Fintype.card ι)) ℤ}
    {d : Fin r → ℤ} (hd_pos : ∀ i, 0 < d i) (hsnf : IsSquareSNF M U V d) :
    intCokernel M ≃+ (Fin (Fintype.card ι - r) → ℤ) × (∀ i : Fin r, ZMod (d i).natAbs) :=
  (intCokernelEquivSubmatrix (Fintype.equivFin ι).symm M).symm.trans <|
    (intCokernelEquivOfUnitMul (isUnit_det_gl U) (isUnit_det_gl V)).symm.trans <|
      (hsnf ▸ intCokernelRectDiagonalEquiv hr d hd_pos)

private noncomputable def snfCriticalGroupEquiv {ι : Type*} [Fintype ι] {M : Matrix ι ι ℤ}
    {r : ℕ} (hr : r ≤ Fintype.card ι) {U V : GL (Fin (Fintype.card ι)) ℤ}
    {d : Fin r → ℤ} (hd_pos : ∀ i, 0 < d i) (hsnf : IsSquareSNF M U V d) :
    intCriticalGroup M ≃+ (∀ i : Fin r, ZMod (d i).natAbs) :=
  (torsionEquivOfAddEquiv ((snfCokernelEquiv hr hd_pos hsnf).trans AddEquiv.prodComm)).trans <|
    (torsionProdFreeEquiv fun _ hc _ hcx ↦ funext fun j ↦
      (mul_eq_zero.mp (congrFun hcx j)).resolve_left hc).trans (torsionPiZModEquiv d hd_pos)

private lemma natCard_pi_zmod {r : ℕ} {d : Fin r → ℤ} (hd_pos : ∀ i, 0 < d i) :
    Nat.card (∀ i : Fin r, ZMod (d i).natAbs) = ∏ i : Fin r, (d i).natAbs := by
  have : ∀ i : Fin r, NeZero (d i).natAbs := fun i ↦ ⟨Int.natAbs_ne_zero.mpr (hd_pos i).ne'⟩
  rw [Nat.card_pi]; simp_rw [Nat.card_zmod]

private lemma exists_smith_square_data {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) :
    ∃ (r : ℕ) (_ : r ≤ Fintype.card ι) (U V : GL (Fin (Fintype.card ι)) ℤ) (d : Fin r → ℤ),
      (∀ i, 0 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧ IsSquareSNF M U V d := by
  obtain ⟨r, hr, -, U, V, d, hd_pos, hd_dvd, hsnf⟩ :=
    exists_rect_smith_normal_form (M.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm)
  exact ⟨r, hr, U, V, d, hd_pos, hd_dvd, hsnf⟩

/-- General Smith-normal-form splitting of `intCokernel` and `intCriticalGroup`. -/
theorem exists_smith_intCokernel_and_criticalGroup {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) :
    ∃ (r : ℕ) (_ : r ≤ Fintype.card ι) (d : Fin r → ℤ),
      (∀ i, 0 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      Nonempty (intCokernel M ≃+
        (Fin (Fintype.card ι - r) → ℤ) × (∀ i : Fin r, ZMod (d i).natAbs)) ∧
      Nonempty (intCriticalGroup M ≃+ (∀ i : Fin r, ZMod (d i).natAbs)) ∧
      Nat.card (intCriticalGroup M) = ∏ i : Fin r, (d i).natAbs := by
  obtain ⟨r, hr, U, V, d, hd_pos, hd_dvd, hsnf⟩ := exists_smith_square_data M
  let eTor := snfCriticalGroupEquiv hr hd_pos hsnf
  exact ⟨r, hr, d, hd_pos, hd_dvd, ⟨snfCokernelEquiv hr hd_pos hsnf⟩, ⟨eTor⟩,
    by rw [Nat.card_congr eTor.toEquiv, natCard_pi_zmod hd_pos]⟩

/-- The critical group of any square integer matrix is finite. -/
theorem finite_intCriticalGroup {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) :
    Finite (intCriticalGroup M) := by
  obtain ⟨_, _, d, hd_pos, _, _, ⟨eTor⟩, _⟩ := exists_smith_intCokernel_and_criticalGroup M
  have : ∀ i, NeZero (d i).natAbs := fun i ↦ ⟨Int.natAbs_ne_zero.mpr (hd_pos i).ne'⟩
  exact Finite.of_equiv _ eTor.symm.toEquiv
section NonsingularCriticalGroup
/-- On an empty index type, `intCriticalGroup M` is trivial and hence cyclic. -/
theorem isAddCyclic_intCriticalGroup_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (M : Matrix ι ι ℤ) : IsAddCyclic (intCriticalGroup M) :=
  have : Subsingleton (intCriticalGroup M) :=
      ⟨fun x y ↦ Subtype.ext (Subsingleton.elim x.val y.val)⟩
  isAddCyclic_of_subsingleton
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- For a nonsingular square integer matrix, `intCriticalGroup M = ⊤`. -/
theorem intCriticalGroup_eq_top_of_det_ne_zero {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) :
    intCriticalGroup M = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [mem_intCriticalGroup_iff]
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨M.det, hM, ?_⟩; change Submodule.Quotient.mk (M.det • v) = 0
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact ⟨M.adjugate *ᵥ v,
    by rw [mulVecLin_apply, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]⟩

/-- For a nonsingular integer matrix `M`, `intCriticalGroup M ≃+ intCokernel M`. -/
def intCriticalGroupEquivIntCokernel {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) :
    intCriticalGroup M ≃+ intCokernel M :=
  ⟨⟨Subtype.val, fun x ↦ ⟨x, (intCriticalGroup_eq_top_of_det_ne_zero hM).symm ▸ Submodule.mem_top⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Every nonsingular square integer matrix has finite cokernel. -/
theorem finite_intCokernel_of_det_ne_zero {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) :
    Finite (intCokernel M) :=
  have := finite_intCriticalGroup M
  Finite.of_equiv _ (intCriticalGroupEquivIntCokernel hM).toEquiv

/-- For nonsingular `M : Matrix ι ι ℤ`, `Nat.card (intCokernel M) = M.det.natAbs`. -/
theorem natCard_intCokernel_of_det_ne_zero {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) :
    Nat.card (intCokernel M) = M.det.natAbs := by
  let _ := hM
  change Nat.card ((ι → ℤ) ⧸ (LinearMap.range M.mulVecLin).toAddSubgroup) = _
  rw [← AddSubgroup.index_eq_card, LinearMap.index_range_eq_natAbs_det_toMatrix
      (Pi.basisFun ℤ ι) (Pi.basisFun ℤ ι) M.mulVecLin,
    LinearMap.det_toMatrix, det_mulVecLin]

/-- For nonsingular `M : Matrix ι ι ℤ`, `Nat.card (intCriticalGroup M) = M.det.natAbs`. -/
theorem natCard_intCriticalGroup_of_det_ne_zero {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) :
    Nat.card (intCriticalGroup M) = M.det.natAbs :=
  (Nat.card_congr (intCriticalGroupEquivIntCokernel hM).toEquiv).trans
    (natCard_intCokernel_of_det_ne_zero hM)

/-- For nonempty `ι` and nonsingular `M`, `intCriticalGroup M` is cyclic iff `M.adjugateGcd = 1`. -/
theorem isAddCyclic_intCriticalGroup_iff_adjugateGcd_eq_one [Nonempty ι] {M : Matrix ι ι ℤ}
    (hM : M.det ≠ 0) : IsAddCyclic (intCriticalGroup M) ↔ M.adjugateGcd = 1 :=
  (intCriticalGroupEquivIntCokernel hM).isAddCyclic.trans
    (isAddCyclic_quotient_range_mulVecLin_iff_adjugateGcd_eq_one M hM)

/-- Nonsingular `M` with some cofactor coprime to `M.det` has cyclic `intCriticalGroup M`. -/
theorem isAddCyclic_intCriticalGroup_of_coprime_adjugate {M : Matrix ι ι ℤ} (hM : M.det ≠ 0)
    (h : ∃ i j : ι, Nat.Coprime (M.adjugate i j).natAbs M.det.natAbs) :
    IsAddCyclic (intCriticalGroup M) := by
  obtain ⟨i, j, hcop⟩ := h; have : Nonempty ι := ⟨i⟩
  rw [isAddCyclic_intCriticalGroup_iff_adjugateGcd_eq_one hM]
  have hdvd : M.adjugateGcd ∣ M.det.natAbs := Int.natCast_dvd.mp <| by
    rw [← show (M * M.adjugate) i i = M.det by simp [mul_adjugate], Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (M.adjugateGcd_dvd_adjugate k i) _
  exact Nat.eq_one_of_dvd_one
    (hcop.gcd_eq_one ▸ Nat.dvd_gcd (M.adjugateGcd_dvd_natAbs_adjugate i j) hdvd)

/-- Nonsingular `M` with some unit cofactor `|M.adjugate i j| = 1` has cyclic critical group. -/
theorem isAddCyclic_intCriticalGroup_of_natAbs_adjugate_eq_one {M : Matrix ι ι ℤ}
    (hM : M.det ≠ 0) (h : ∃ i j : ι, (M.adjugate i j).natAbs = 1) :
    IsAddCyclic (intCriticalGroup M) :=
  let ⟨i, j, hij⟩ := h; isAddCyclic_intCriticalGroup_of_coprime_adjugate hM ⟨i, j, by simp [hij]⟩
end NonsingularCriticalGroup
/-! ### 4. Corank-one critical groups, cyclicity, and the adjugate–kernel identity -/
section CorankOne
private lemma ne_zero_of_gcd_eq_one {ι : Type*} [Fintype ι] {R : ι → ℤ}
    (hprim : Finset.univ.gcd (fun i ↦ (R i).natAbs) = 1) : R ≠ 0 := fun h0 ↦ by
  have : Finset.univ.gcd (fun _ : ι ↦ (0 : ℕ)) = 0 := Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
  simp [h0, this] at hprim

private lemma minor_gcd_reidx {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) (m : ℕ) :
    Finset.univ.gcd (fun p : (Fin m → ι) × (Fin m → ι) ↦ (M.submatrix p.1 p.2).det.natAbs) =
    Finset.univ.gcd (fun p : (Fin m → Fin (Fintype.card ι)) × (Fin m → Fin (Fintype.card ι)) ↦
      ((M.submatrix (Fintype.equivFin ι).symm
        (Fintype.equivFin ι).symm).submatrix p.1 p.2).det.natAbs) := by
  let e := (Fintype.equivFin ι).symm
  refine Nat.dvd_antisymm
    (Finset.dvd_gcd_iff.mpr fun ⟨f, g⟩ _ ↦ Finset.gcd_dvd (Finset.mem_univ (e ∘ f, e ∘ g)))
    (Finset.dvd_gcd_iff.mpr fun ⟨f, g⟩ _ ↦ ?_)
  rw [show M.submatrix f g = (M.submatrix e e).submatrix (e.symm ∘ f) (e.symm ∘ g) by
    ext a b; simp [e]]; exact Finset.gcd_dvd (Finset.mem_univ (e.symm ∘ f, e.symm ∘ g))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma corank_one_rank_eq_sub_one {k r : ℕ} (hr : r ≤ k) {U V : GL (Fin k) ℤ}
    {d : Fin r → ℤ} (hd_pos : ∀ i, 0 < d i) {A : Matrix (Fin k) (Fin k) ℤ}
    (hsnf : (U : Matrix _ _ ℤ) * A * (V : Matrix _ _ ℤ) = rectDiagonal k k d)
    (hdet : A.det = 0) (hadj : A.adjugate ≠ 0) : r + 1 = k := by
  by_cases hfull : r = k
  · subst hfull; have h := congrArg Matrix.det hsnf
    simp only [det_mul, hdet, mul_zero, zero_mul, rectDiagonal_eq_diagonal_pad, det_diagonal] at h
    exact absurd h.symm (Finset.prod_pos fun i _ ↦ by simpa [i.isLt] using hd_pos i).ne'
  · by_contra hne
    have hadj_d : (rectDiagonal k k d).adjugate = 0 := by
      rw [rectDiagonal_eq_diagonal_pad, adjugate_diagonal]; ext i j
      rcases eq_or_ne i j with rfl | hij
      · rw [diagonal_apply_eq, Matrix.zero_apply]
        have ⟨t, hti, ht⟩ : ∃ t : Fin k, t ≠ i ∧ ¬ t.val < r := if hi : i.val = r
          then ⟨⟨r + 1, by omega⟩, fun h ↦ by grind, by dsimp; omega⟩
          else ⟨⟨r, by omega⟩, fun h ↦ by grind, by dsimp; omega⟩
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hti, Finset.mem_univ _⟩) (by simp [ht])
      · simp [diagonal_apply_ne _ hij]
    have hA : A = (↑U⁻¹ : Matrix _ _ ℤ) * rectDiagonal k k d * (↑V⁻¹ : Matrix _ _ ℤ) := by
      rw [← hsnf]; simp [Matrix.mul_assoc]
    exact hadj (by rw [hA, adjugate_mul_distrib, adjugate_mul_distrib, hadj_d]; simp)

private lemma adjugateGcd_rectDiagonal_succ {r : ℕ} (d : Fin r → ℤ) :
    (rectDiagonal (r + 1) (r + 1) d).adjugateGcd = ∏ i : Fin r, (d i).natAbs := by
  let s : Fin (r + 1) → ℤ := fun i ↦ if h : i.val < r then d ⟨i.val, h⟩ else 0
  have hprod : ∏ j ∈ Finset.univ.erase (Fin.last r), s j = ∏ i : Fin r, d i := by
    rw [show Finset.univ.erase (Fin.last r) = Finset.univ.map ⟨_, Fin.castSucc_injective r⟩ by
      ext x; simp [Fin.exists_castSucc_eq], Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [s, i.isLt]
  rw [rectDiagonal_eq_diagonal_pad d]
  refine Nat.dvd_antisymm ?_ (dvd_adjugateGcd_iff.mpr fun i j ↦ ?_)
  · simpa [adjugate_diagonal, hprod, Int.natAbs_prod] using
      (diagonal s).adjugateGcd_dvd_natAbs_adjugate (Fin.last r) (Fin.last r)
  · rcases eq_or_ne i j with rfl | hij
    · rcases eq_or_ne i (Fin.last r) with rfl | hi
      · rw [adjugate_diagonal, diagonal_apply_eq, hprod, Int.natAbs_prod]
      · have h0 : (diagonal s).adjugate i i = 0 := by
          rw [adjugate_diagonal, diagonal_apply_eq]
          exact Finset.prod_eq_zero
            (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩) (by simp [s])
        rw [h0]; simp
    · simp [adjugate_diagonal, diagonal_apply_ne _ hij]

private lemma adjugateGcd_eq_prod_of_corank_one {M : Matrix ι ι ℤ} {r : ℕ}
    {U V : GL (Fin (Fintype.card ι)) ℤ} {d : Fin r → ℤ} (hcard_eq : r + 1 = Fintype.card ι)
    (hsnf : IsSquareSNF M U V d) : M.adjugateGcd = ∏ i : Fin r, (d i).natAbs := by
  rw [← adjugateGcd_submatrix_equiv_self (Fintype.equivFin ι).symm M,
    ← adjugateGcd_mul_of_isUnit_det (isUnit_det_gl U) (isUnit_det_gl V), hsnf]
  generalize Fintype.card ι = k at hcard_eq; subst hcard_eq; exact adjugateGcd_rectDiagonal_succ d

private lemma minor_gcd_eq_prod_of_snf {n r m : ℕ} (hr : r ≤ n) (hm : m ≤ r)
    {A : Matrix (Fin n) (Fin n) ℤ} {U V : GL (Fin n) ℤ} {d : Fin r → ℤ}
    (hd_dvd : ∀ i j : Fin r, i ≤ j → d i ∣ d j)
    (hsnf : (U : Matrix _ _ ℤ) * A * (V : Matrix _ _ ℤ) = rectDiagonal n n d) :
    Finset.univ.gcd (fun p : (Fin m → Fin n) × (Fin m → Fin n) ↦ (A.submatrix p.1 p.2).det.natAbs)
      = ∏ j : Fin m, (d (Fin.castLE hm j)).natAbs := by
  let s : Fin n → ℤ := fun i ↦ if h : i.val < r then d ⟨i.val, h⟩ else 0
  have hsnf' : (U : Matrix _ _ ℤ) * A * (V : Matrix _ _ ℤ) = diagonal s :=
    hsnf.trans (rectDiagonal_eq_diagonal_pad d)
  have hmn : m ≤ n := le_trans hm hr
  have hpeq : (∏ j : Fin m, s (Fin.castLE hmn j)).natAbs =
      ∏ j : Fin m, (d (Fin.castLE hm j)).natAbs := by
    rw [Int.natAbs_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [s, lt_of_lt_of_le j.isLt hm]; rfl
  refine Nat.dvd_antisymm ?_ (Finset.dvd_gcd_iff.mpr fun ⟨f, g⟩ _ ↦ ?_)
  · rw [← hpeq, ← Int.natCast_dvd]
    exact dvd_prod_of_mul_mul_eq_diagonal hsnf' hmn fun f g ↦ Int.natCast_dvd.mpr <|
      Finset.gcd_dvd (f := fun p : (Fin m → Fin n) × (Fin m → Fin n) ↦
        (A.submatrix p.1 p.2).det.natAbs) (Finset.mem_univ (f, g))
  · rw [← hpeq, Int.natAbs_dvd_natAbs]
    have hch : ∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j := fun i j hij ↦ by
      by_cases hj : j.val < r
      · have hi : i.val < r := lt_of_le_of_lt hij hj
        simp only [s, hi, hj, ↓reduceDIte]; exact hd_dvd ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      · simp [s, hj]
    exact prod_dvd_det_submatrix_of_mul_mul_eq_diagonal
      (isUnit_det_gl U) (isUnit_det_gl V) hch hsnf' hmn f g

private lemma corank_one_smith_data {M : Matrix ι ι ℤ} (hdet : M.det = 0) (hadj : M.adjugate ≠ 0) :
    ∃ (r : ℕ) (_ : r ≤ Fintype.card ι) (U V : GL (Fin (Fintype.card ι)) ℤ) (d : Fin r → ℤ),
      r + 1 = Fintype.card ι ∧ (∀ i, 0 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      IsSquareSNF M U V d := by
  obtain ⟨r, hr, U, V, d, hd_pos, hd_dvd, hsnf⟩ := exists_smith_square_data M
  let e := (Fintype.equivFin ι).symm
  have hadj' : (M.submatrix e e).adjugate ≠ 0 := fun h0 ↦ hadj <| by
    ext i j; simpa [adjugate_submatrix_equiv_self] using
      congrFun (congrFun h0 (e.symm i)) (e.symm j)
  exact ⟨r, hr, U, V, d, corank_one_rank_eq_sub_one hr hd_pos hsnf
    (by simpa [det_submatrix_equiv_self] using hdet) hadj', hd_pos, hd_dvd, hsnf⟩

/-- Corank-one critical group cardinality equals `adjugateGcd`. -/
theorem natCard_intCriticalGroup_eq_adjugateGcd_of_corank_one {M : Matrix ι ι ℤ}
    (hdet : M.det = 0) (hadj : M.adjugate ≠ 0) : Nat.card (intCriticalGroup M) = M.adjugateGcd := by
  obtain ⟨r, hr, U, V, d, hcard_eq, hd_pos, -, hsnf⟩ := corank_one_smith_data hdet hadj
  rw [adjugateGcd_eq_prod_of_corank_one hcard_eq hsnf,
    Nat.card_congr (snfCriticalGroupEquiv hr hd_pos hsnf).toEquiv, natCard_pi_zmod hd_pos]

/-- Corank-one cyclicity iff the gcd of all `(card ι - 2) × (card ι - 2)` minors is `1`. -/
theorem isAddCyclic_intCriticalGroup_iff_minor_gcd_eq_one_of_corank_one {M : Matrix ι ι ℤ}
    (hdet : M.det = 0) (hadj : M.adjugate ≠ 0) :
    IsAddCyclic (intCriticalGroup M) ↔
      Finset.univ.gcd (fun p : (Fin (Fintype.card ι - 2) → ι) ×
        (Fin (Fintype.card ι - 2) → ι) ↦ (M.submatrix p.1 p.2).det.natAbs) = 1 := by
  obtain ⟨r, hr, U, V, d, hcard_eq, hd_pos, hd_dvd, hsnf⟩ := corank_one_smith_data hdet hadj
  rw [(snfCriticalGroupEquiv hr hd_pos hsnf).isAddCyclic, minor_gcd_reidx,
    minor_gcd_eq_prod_of_snf hr (by omega : Fintype.card ι - 2 ≤ r) hd_dvd hsnf]
  cases r with
  | zero => simp [isAddCyclic_of_subsingleton, show Fintype.card ι - 2 = 0 by omega]
  | succ r' =>
    have hm : Fintype.card ι - 2 = r' := by omega
    have : ∀ i, NeZero (d i).natAbs := fun i ↦ ⟨Int.natAbs_ne_zero.mpr (hd_pos i).ne'⟩
    rw [IsAddCyclic.iff_exponent_eq_card, AddMonoid.exponent_pi]
    have hexp : Finset.univ.lcm (fun i : Fin (r' + 1) ↦ AddMonoid.exponent (ZMod (d i).natAbs)) =
        (d (Fin.last r')).natAbs := by
      simp_rw [ZMod.exponent]; exact Nat.dvd_antisymm
        (Finset.lcm_dvd fun i _ ↦ Int.natAbs_dvd_natAbs.mpr (hd_dvd i _ (Fin.le_last i)))
        (Finset.dvd_lcm (Finset.mem_univ (Fin.last r')))
    rw [hexp, natCard_pi_zmod hd_pos, Fin.prod_univ_castSucc, mul_comm,
      show ∏ j : Fin (Fintype.card ι - 2), (d (Fin.castLE (by omega) j)).natAbs =
        ∏ j : Fin r', (d (Fin.castSucc j)).natAbs by subst hm; rfl]
    exact ⟨fun h ↦ mul_left_cancel₀ (Int.natAbs_ne_zero.mpr (hd_pos _).ne') (by simpa using h.symm),
      fun h ↦ by rw [h, mul_one]⟩

/-- In corank one, a single `(n - 2)`-minor coprime to `M.adjugateGcd` forces cyclicity. -/
theorem isAddCyclic_intCriticalGroup_of_corank_one_coprime_minor {M : Matrix ι ι ℤ}
    (hdet : M.det = 0) (hadj : M.adjugate ≠ 0) (h : ∃ f g : Fin (Fintype.card ι - 2) → ι,
      Nat.Coprime (M.submatrix f g).det.natAbs M.adjugateGcd) :
    IsAddCyclic (intCriticalGroup M) := by
  obtain ⟨f, g, hcop⟩ := h
  rw [isAddCyclic_intCriticalGroup_iff_minor_gcd_eq_one_of_corank_one hdet hadj]
  obtain ⟨r, hr, U, V, d, hcard_eq, -, hd_dvd, hsnf⟩ := corank_one_smith_data hdet hadj
  have hdvd : Finset.univ.gcd (fun p : (Fin (Fintype.card ι - 2) → ι) ×
      (Fin (Fintype.card ι - 2) → ι) ↦ (M.submatrix p.1 p.2).det.natAbs) ∣ M.adjugateGcd := by
    rw [minor_gcd_reidx, minor_gcd_eq_prod_of_snf hr (by omega) hd_dvd hsnf,
      adjugateGcd_eq_prod_of_corank_one hcard_eq hsnf]
    cases r with
    | zero => simp [show Fintype.card ι - 2 = 0 by omega]
    | succ r' =>
      obtain hm : Fintype.card ι - 2 = r' := by omega
      subst hm; rw [Fin.prod_univ_castSucc]; exact dvd_mul_right _ _
  exact Nat.eq_one_of_dvd_one
    (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Finset.gcd_dvd (Finset.mem_univ (f, g))) hdvd)

/-- In corank one, a unimodular `(n - 2)`-minor forces cyclicity. -/
theorem isAddCyclic_intCriticalGroup_of_corank_one_unit_minor {M : Matrix ι ι ℤ} (hdet : M.det = 0)
    (hadj : M.adjugate ≠ 0) (h : ∃ f g : Fin (Fintype.card ι - 2) → ι,
      (M.submatrix f g).det.natAbs = 1) : IsAddCyclic (intCriticalGroup M) :=
  let ⟨f, g, h1⟩ := h
  isAddCyclic_intCriticalGroup_of_corank_one_coprime_minor hdet hadj ⟨f, g, by simp [h1]⟩

/-- In corank one, two coprime `(n - 2)`-minors force cyclicity. -/
theorem isAddCyclic_intCriticalGroup_of_corank_one_two_coprime_minors {M : Matrix ι ι ℤ}
    (hdet : M.det = 0) (hadj : M.adjugate ≠ 0) (h : ∃ f₁ g₁ f₂ g₂ : Fin (Fintype.card ι - 2) → ι,
      Nat.Coprime (M.submatrix f₁ g₁).det.natAbs (M.submatrix f₂ g₂).det.natAbs) :
    IsAddCyclic (intCriticalGroup M) := by
  obtain ⟨f₁, g₁, f₂, g₂, hcop⟩ := h
  rw [isAddCyclic_intCriticalGroup_iff_minor_gcd_eq_one_of_corank_one hdet hadj]
  exact Nat.eq_one_of_dvd_one <| hcop.gcd_eq_one ▸ Nat.dvd_gcd
    (Finset.gcd_dvd (Finset.mem_univ (f₁, g₁))) (Finset.gcd_dvd (Finset.mem_univ (f₂, g₂)))

/-- Symmetric corank-one factorization `M.adjugate = k • vecMulVec R R` with `|k| = |Φ_M|`. -/
theorem exists_int_adjugate_eq_smul_vecMulVec_of_corank_one {M : Matrix ι ι ℤ}
    (hM : M.IsSymm) (hdet : M.det = 0) (hadj : M.adjugate ≠ 0) {R : ι → ℤ}
    (hker : M *ᵥ R = 0) (hprim : Finset.univ.gcd (fun i ↦ (R i).natAbs) = 1) :
    ∃ k : ℤ, k.natAbs = Nat.card (intCriticalGroup M) ∧ M.adjugate = k • vecMulVec R R := by
  obtain ⟨r, -, U, V, d, hcard_eq, hd_pos, -, hsnf⟩ := corank_one_smith_data hdet hadj
  let e := (Fintype.equivFin ι).symm
  let l : Fin (Fintype.card ι) := ⟨r, by omega⟩
  let P : ℤ := ∏ i : Fin r, d i
  have hD_adj : (rectDiagonal (Fintype.card ι) (Fintype.card ι) d).adjugate =
      P • vecMulVec (Pi.single l 1) (Pi.single l 1) := by
    rw [rectDiagonal_eq_diagonal_pad d, adjugate_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = l
      · subst ha
        simp only [diagonal_apply_eq, Matrix.smul_apply, vecMulVec_apply, Pi.single_eq_same,
          mul_one, smul_eq_mul]
        let f : Fin r ↪ Fin (Fintype.card ι) :=
          ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
        have herase : Finset.univ.erase l = Finset.univ.map f := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and]
          refine ⟨fun hx ↦ ⟨⟨x.val, by
              have := x.isLt; have : x.val ≠ r := fun h ↦ hx (Fin.ext h); omega⟩, Fin.ext rfl⟩,
            fun ⟨i, hi⟩ hxl ↦ by
              subst hxl; have := congrArg Fin.val hi; dsimp [f, l] at this; omega⟩
        rw [herase, Finset.prod_map]
        exact Finset.prod_congr rfl fun i _ ↦ by dsimp [f]; simp [i.isLt]
      · simp only [diagonal_apply_eq, Matrix.smul_apply, vecMulVec_apply, Pi.single_eq_of_ne ha,
          mul_zero, smul_zero]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm ha, Finset.mem_univ l⟩)
          (by simp [l])
    · simp only [diagonal_apply_ne _ hab, Matrix.smul_apply, vecMulVec_apply]
      by_cases ha : a = l <;> by_cases hb : b = l <;> simp_all
  have hadj_inv (W : GL (Fin (Fintype.card ι)) ℤ) :
      (W⁻¹).val.adjugate = (W⁻¹).val.det • W.val := by
    have h1 : (W⁻¹).val * (W⁻¹).val.adjugate = (W⁻¹).val * ((W⁻¹).val.det • W.val) := by
      rw [mul_adjugate, Matrix.mul_smul]; simp
    have h2 := congrArg (W.val * ·) h1
    simpa [← Matrix.mul_assoc] using h2
  have hM' : M.submatrix e e =
      (U⁻¹).val * rectDiagonal (Fintype.card ι) (Fintype.card ι) d * (V⁻¹).val := by
    rw [← hsnf]; simp [Matrix.mul_assoc, e]
  let c₀ : ℤ := (V⁻¹).val.det * (U⁻¹).val.det * P
  let v : ι → ℤ := fun i ↦ V.val (e.symm i) l
  let w : ι → ℤ := fun j ↦ U.val l (e.symm j)
  have hM'_adj : (M.submatrix e e).adjugate =
      c₀ • vecMulVec (fun a ↦ V.val a l) (fun b ↦ U.val l b) := by
    rw [hM', adjugate_mul_distrib, adjugate_mul_distrib, hadj_inv V, hadj_inv U, hD_adj]
    ext a b
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply,
      vecMulVec_apply, Pi.single_apply, smul_eq_mul, mul_ite, ite_mul, mul_zero, zero_mul,
      mul_one, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c₀]
    ring
  have hM_adj : M.adjugate = c₀ • vecMulVec v w := by
    ext i j
    have hij := congrFun (congrFun ((adjugate_submatrix_equiv_self e M).symm.trans hM'_adj)
      (e.symm i)) (e.symm j)
    simpa [v, w, vecMulVec_apply] using hij
  have hdiag_ker (x : Fin (Fintype.card ι) → ℤ)
      (hx : rectDiagonal (Fintype.card ι) (Fintype.card ι) d *ᵥ x = 0) :
      x = x l • Pi.single l 1 := by
    ext j; by_cases hj : j = l
    · subst hj; simp
    · have hjr : j.val < r := by
        have := j.isLt; have : j.val ≠ r := fun h ↦ hj (Fin.ext h); omega
      have h0 := congrFun hx j
      rw [rectDiagonal_mulVec_apply] at h0
      simp only [hjr, j.isLt, and_self, ↓reduceDIte, Pi.zero_apply] at h0
      simp [Pi.single_eq_of_ne hj, (mul_eq_zero.mp h0).resolve_left (hd_pos ⟨j.val, hjr⟩).ne']
  have hker' : M.submatrix e e *ᵥ (R ∘ e) = 0 := by
    ext i; simpa [mulVec, dotProduct, ← e.sum_comp] using congrFun hker (e i)
  let y : Fin (Fintype.card ι) → ℤ := (V⁻¹).val *ᵥ (R ∘ e)
  have hy : y = y l • Pi.single l 1 := hdiag_ker y <| by
    rw [← hsnf]
    change (U.val * M.submatrix e e * V.val) *ᵥ ((V⁻¹).val *ᵥ (R ∘ e)) = 0
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      show V.val * (V⁻¹).val = 1 by simp,
      Matrix.mul_one, ← mulVec_mulVec, hker', mulVec_zero]
  have hRv (i : ι) : R i = y l * v i := by
    have h1 : R ∘ e = V.val *ᵥ y := by simp [y, mulVec_mulVec]
    have h2 := congrFun h1 (e.symm i)
    rw [hy, mulVec_smul] at h2
    simpa [v, mulVec_single, smul_eq_mul] using h2
  let z : Fin (Fintype.card ι) → ℤ := (U⁻¹).valᵀ *ᵥ (R ∘ e)
  have hz : z = z l • Pi.single l 1 := hdiag_ker z <| by
    rw [← rectDiagonal_transpose, ← hsnf]
    change (U.val * M.submatrix e e * V.val)ᵀ *ᵥ ((U⁻¹).valᵀ *ᵥ (R ∘ e)) = 0
    rw [transpose_mul, transpose_mul, (hM.submatrix e).eq, mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_mul,
      show (U⁻¹).val * U.val = 1 by simp,
      transpose_one, Matrix.mul_one, ← mulVec_mulVec, hker', mulVec_zero]
  have hRw (j : ι) : R j = z l * w j := by
    have h1 : R ∘ e = U.valᵀ *ᵥ z := by simp [z, mulVec_mulVec, ← transpose_mul]
    have h2 := congrFun h1 (e.symm j)
    rw [hz, mulVec_smul] at h2
    simpa [w, mulVec_single, smul_eq_mul] using h2
  have hy1 : (y l).natAbs = 1 :=
    Nat.eq_one_of_dvd_one <| hprim ▸ Finset.dvd_gcd_iff.mpr fun i _ ↦ by
      rw [hRv i, Int.natAbs_mul]; exact dvd_mul_right _ _
  have hz1 : (z l).natAbs = 1 :=
    Nat.eq_one_of_dvd_one <| hprim ▸ Finset.dvd_gcd_iff.mpr fun j _ ↦ by
      rw [hRw j, Int.natAbs_mul]; exact dvd_mul_right _ _
  have hysq : y l * y l = 1 := by rcases Int.natAbs_eq_iff.mp hy1 with h | h <;> simp [h]
  have hzsq : z l * z l = 1 := by rcases Int.natAbs_eq_iff.mp hz1 with h | h <;> simp [h]
  refine ⟨c₀ * y l * z l, ?_, ?_⟩
  · rw [natCard_intCriticalGroup_eq_adjugateGcd_of_corank_one hdet hadj,
      adjugateGcd_eq_prod_of_corank_one hcard_eq hsnf]
    simp [c₀, P, Int.natAbs_mul, Int.natAbs_prod, hy1, hz1]
  · ext i j
    rw [hM_adj]
    simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    rw [hRv i, hRw j]
    linear_combination -c₀ * v i * w j * (z l * z l * hysq + hzsq)

/-- Corank-one symmetric PSD adjugate–kernel identity `M.adjugate = |Φ_M| • vecMulVec R R`. -/
theorem adjugate_eq_natCard_intCriticalGroup_smul_vecMulVec {M : Matrix ι ι ℤ}
    (hpsd : M.PosSemidef) (hdet : M.det = 0) (hadj : M.adjugate ≠ 0) {R : ι → ℤ}
    (hker : M *ᵥ R = 0) (hprim : Finset.univ.gcd (fun i ↦ (R i).natAbs) = 1) :
    M.adjugate = (Nat.card (intCriticalGroup M) : ℤ) • vecMulVec R R := by
  obtain ⟨k, hknat, hmat⟩ := exists_int_adjugate_eq_smul_vecMulVec_of_corank_one
    (isHermitian_iff_isSymm.mp hpsd.isHermitian) hdet hadj hker hprim
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (ne_zero_of_gcd_eq_one hprim)
  rw [hmat, ← hknat, Int.natAbs_of_nonneg <| nonneg_of_mul_nonneg_left
    (by simpa [hmat, vecMulVec_apply] using hpsd.adjugate_diag_nonneg i₀) (mul_self_pos.mpr hi₀)]

/-- Diagonal cofactor formula `det M_{≠ i} = |Φ_M| * (R i)^2` in symmetric PSD corank one. -/
theorem det_submatrix_ne_eq_natCard_intCriticalGroup_mul_sq {M : Matrix ι ι ℤ}
    (hpsd : M.PosSemidef) (hdet : M.det = 0) (hadj : M.adjugate ≠ 0) {R : ι → ℤ}
    (hker : M *ᵥ R = 0) (hprim : Finset.univ.gcd (fun i ↦ (R i).natAbs) = 1) (i : ι) :
    (M.submatrix (Subtype.val : {x // x ≠ i} → ι) Subtype.val).det =
      (Nat.card (intCriticalGroup M) : ℤ) * (R i) ^ 2 := by
  rw [← adjugate_apply_self_eq_det_submatrix_ne M i,
    adjugate_eq_natCard_intCriticalGroup_smul_vecMulVec hpsd hdet hadj hker hprim,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, sq]

private noncomputable def intCokernelFromBlocksZeroEquiv {m : Type*} [Fintype m]
    (N : Matrix m m ℤ) :
    intCokernel (fromBlocks N (0 : Matrix m Unit ℤ) 0 0) ≃+ intCokernel N × ℤ := by
  let φ : (m ⊕ Unit → ℤ) →+ intCokernel N × ℤ :=
    { toFun := fun v ↦ (Submodule.Quotient.mk (v ∘ Sum.inl), v (Sum.inr ())),
      map_zero' := Prod.ext rfl rfl, map_add' := fun _ _ ↦ Prod.ext rfl rfl }
  have hker : φ.ker =
      (LinearMap.range (fromBlocks N (0 : Matrix m Unit ℤ) 0 0).mulVecLin).toAddSubgroup := by
    ext v; simp only [AddMonoidHom.mem_ker, Prod.ext_iff, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Prod.fst_zero, Prod.snd_zero, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range,
      mulVecLin_apply, Submodule.mem_toAddSubgroup]
    refine ⟨fun ⟨⟨w, hw⟩, hv0⟩ ↦ ⟨Sum.elim w 0, by ext (i | ⟨⟩) <;>
        [simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hw i;
         simpa [mulVec, dotProduct, Fintype.sum_sum_type] using hv0.symm]⟩,
      fun ⟨w, hw⟩ ↦ ⟨⟨w ∘ Sum.inl, funext fun i ↦ by
          simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hw (Sum.inl i)⟩,
        by simpa [mulVec, dotProduct, Fintype.sum_sum_type] using
          (congrFun hw (Sum.inr ())).symm⟩⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans <|
    QuotientAddGroup.quotientKerEquivOfSurjective φ fun ⟨q, c⟩ ↦
      let ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ q; ⟨Sum.elim x fun _ ↦ c, Prod.ext hx rfl⟩

/-- Unit-coordinate splitting `intCokernel M ≃+ intCokernel M_{≠ i} × ℤ` when `|R i| = 1`. -/
noncomputable def intCokernelEquivSubmatrixNeProdInt {M : Matrix ι ι ℤ} (hM : M.IsSymm)
    {R : ι → ℤ} (hker : M *ᵥ R = 0) {i : ι} (hi : (R i).natAbs = 1) :
    intCokernel M ≃+
      intCokernel (M.submatrix (Subtype.val : {x // x ≠ i} → ι) Subtype.val) × ℤ := by
  let val : {x // x ≠ i} → ι := Subtype.val
  let e := equivSubNeSumUnit i; let M' := M.submatrix e e; let N := M.submatrix val val
  let r : {x // x ≠ i} → ℤ := fun x ↦ R i * R x.val
  have he1 (x : {x // x ≠ i}) : e (Sum.inl x) = x.val :=
      rfl; have he2 (u) : e (Sum.inr u) = i := rfl
  have hRsq : R i * R i = 1 := by rcases Int.natAbs_eq_iff.mp hi with h | h <;> simp [h]
  have hrel (k : ι) : ∑ y : {y // y ≠ i}, r y * M y.val k + M i k = 0 := by
    have hk := congrFun hker k; rw [mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type] at hk
    have hsum : ∑ y : {y // y ≠ i}, M k y.val * R y.val + M k i * R i = 0 := by
      simpa [he1, he2, Fintype.sum_unique] using hk
    rw [hM.apply k i, ← show ∑ y : {y // y ≠ i}, R i * (M k y.val * R y.val) + M k i = 0 by
      rw [← Finset.mul_sum]; linear_combination R i * hsum - M k i * hRsq]
    congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [hM.apply k y.val]; dsimp [r]; ring
  let E : Matrix ({x // x ≠ i} ⊕ Unit) ({x // x ≠ i} ⊕ Unit) ℤ :=
    fromBlocks 1 0 (replicateRow Unit r) 1
  have hE_det : IsUnit E.det := by
    rw [det_fromBlocks_zero₁₂, det_one, det_one, mul_one]; exact isUnit_one
  have hEM : E * M' = fromBlocks N (replicateCol Unit fun x ↦ M x.val i) 0 0 := by
    ext (x | ⟨⟩) (y | ⟨⟩)
    · simp [E, M', N, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, he1, val]
    · simp [E, M', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, he1, he2]
    · simpa [E, M', Matrix.mul_apply, Fintype.sum_sum_type, he1, he2] using hrel y.val
    · simpa [E, M', Matrix.mul_apply, Fintype.sum_sum_type, he1, he2] using hrel i
  have hcong : E * M' * Eᵀ = fromBlocks N (0 : Matrix _ Unit ℤ) 0 0 := by
    rw [hEM]; ext (x | ⟨⟩) (y | ⟨⟩)
    · simp [E, N, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simpa [E, N, Matrix.mul_apply, Fintype.sum_sum_type, val] using show
          ∑ y : {y // y ≠ i}, M x.val y.val * r y + M x.val i = 0 by
        rw [← hrel x.val, hM.apply x.val i]; congr 1
        exact Finset.sum_congr rfl fun y _ ↦ by rw [hM.apply x.val y.val]; ring
    · simp [E, Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [E, Matrix.mul_apply, Fintype.sum_sum_type]
  exact (intCokernelEquivSubmatrix e M).symm.trans <|
    (intCokernelEquivOfUnitMul hE_det (by rw [det_transpose]; exact hE_det)).symm.trans <|
      (hcong ▸ intCokernelFromBlocksZeroEquiv N)

/-- If `M` is symmetric with `M *ᵥ R = 0` and `|R i| = 1`, `intCriticalGroup M ≃+ Φ_{M_{≠ i}}`. -/
noncomputable def intCriticalGroupEquivSubmatrixNe {M : Matrix ι ι ℤ} (hM : M.IsSymm)
    {R : ι → ℤ} (hker : M *ᵥ R = 0) {i : ι} (hi : (R i).natAbs = 1) :
    intCriticalGroup M ≃+
      intCriticalGroup (M.submatrix (Subtype.val : {x // x ≠ i} → ι) Subtype.val) :=
  (torsionEquivOfAddEquiv (intCokernelEquivSubmatrixNeProdInt hM hker hi)).trans
    (torsionProdFreeEquiv fun _ hc _ hcx ↦ (mul_eq_zero.mp hcx).resolve_left hc)

/-- If in addition `M_{≠ i}` is nonsingular, `intCriticalGroup M ≃+ intCokernel M_{≠ i}`. -/
noncomputable def intCriticalGroupEquivIntCokernelSubmatrixNe {M : Matrix ι ι ℤ} (hM : M.IsSymm)
    {R : ι → ℤ} (hker : M *ᵥ R = 0) {i : ι} (hi : (R i).natAbs = 1)
    (hsub : (M.submatrix (Subtype.val : {x // x ≠ i} → ι) Subtype.val).det ≠ 0) :
    intCriticalGroup M ≃+
      intCokernel (M.submatrix (Subtype.val : {x // x ≠ i} → ι) Subtype.val) :=
  (intCriticalGroupEquivSubmatrixNe hM hker hi).trans (intCriticalGroupEquivIntCokernel hsub)

/-- For symmetric corank-one `M` with `M *ᵥ R = 0` and `|R i| = 1`, `Φ_M ≃+ coker M_{≠ i}`. -/
noncomputable def intCriticalGroupEquivCokernelSubmatrixNeCorankOne {M : Matrix ι ι ℤ}
    (hM : M.IsSymm) (hdet : M.det = 0) (hadj : M.adjugate ≠ 0) {R : ι → ℤ}
    (hker : M *ᵥ R = 0) {i : ι} (hi : (R i).natAbs = 1) :
    intCriticalGroup M ≃+
      intCokernel (M.submatrix (Subtype.val : {x // x ≠ i} → ι) Subtype.val) :=
  intCriticalGroupEquivIntCokernelSubmatrixNe hM hker hi (by
    obtain ⟨k, _, hmat⟩ := exists_int_adjugate_eq_smul_vecMulVec_of_corank_one hM hdet hadj hker
      (Nat.eq_one_of_dvd_one (hi ▸ Finset.gcd_dvd (Finset.mem_univ i)))
    rw [← adjugate_apply_self_eq_det_submatrix_ne M i, hmat, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul]
    have hRi : R i ≠ 0 := fun h0 ↦ by simp [h0] at hi
    exact mul_ne_zero (fun hk0 ↦ hadj (by simp [hmat, hk0])) (mul_ne_zero hRi hRi))
end CorankOne
/-! ### 5. Nontrivial positive and negative witnesses -/
/-- Nonsingular cyclic witness (`A = !![2, -1; -1, 2]`): PD, det `3`, cyclic of order `3`. -/
theorem cofactorCriticalGroup_nonsingular_cyclic_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, -1], ![-1, 2]]
    A.PosDef ∧ A.det = 3 ∧ A.adjugateGcd = 1 ∧
      Nat.card (intCriticalGroup A) = 3 ∧ IsAddCyclic (intCriticalGroup A) := by
  intro A; have hdet : A.det = 3 := by rw [det_fin_two]; decide
  have hsub : (A.submatrix (Subtype.val : {x : Fin 2 // x ≠ 1} → Fin 2) Subtype.val).PosDef := by
    let e : Fin 1 ≃ {x : Fin 2 // x ≠ 1} := ⟨fun _ ↦ ⟨0, by decide⟩, fun _ ↦ 0,
      fun i ↦ by fin_cases i; rfl, fun ⟨x, hx⟩ ↦ by fin_cases x <;> [rfl; exact absurd rfl hx]⟩
    rw [← posDef_submatrix_equiv e, ← TauCeti.Matrix.posDef_map_intCast_iff,
      Matrix.posDef_fin_one_iff]; norm_num [A, e]
  have hgcd : A.adjugateGcd = 1 := by rw [adjugateGcd_fin_two]; decide
  exact ⟨posDef_of_submatrix_posDef_of_det_pos
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl) 1 hsub (by omega),
    hdet, hgcd, by rw [natCard_intCriticalGroup_of_det_ne_zero (by omega), hdet]; rfl,
    (isAddCyclic_intCriticalGroup_iff_adjugateGcd_eq_one (by omega)).mpr hgcd⟩

/-- Nonsingular non-cyclic witness (`B = !![2, 0; 0, 2]`): PD, det `4`, non-cyclic. -/
theorem cofactorCriticalGroup_nonsingular_noncyclic_witness :
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 0], ![0, 2]]
    B.PosDef ∧ B.det = 4 ∧ B.adjugateGcd = 2 ∧
      Nat.card (intCriticalGroup B) = 4 ∧ ¬ IsAddCyclic (intCriticalGroup B) := by
  intro B; have hdet : B.det = 4 := by rw [det_fin_two]; decide
  have hgcd : B.adjugateGcd = 2 := by rw [adjugateGcd_fin_two]; decide
  exact ⟨by rw [← TauCeti.Matrix.posDef_map_intCast_iff, show B.map (Int.cast : ℤ → ℚ) =
      diagonal ![2, 2] by ext i j; fin_cases i <;> fin_cases j <;> norm_num [B],
      posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num,
    hdet, hgcd, by rw [natCard_intCriticalGroup_of_det_ne_zero (by omega), hdet]; rfl,
    by rw [isAddCyclic_intCriticalGroup_iff_adjugateGcd_eq_one (by omega), hgcd]; decide⟩

/-- Corank-one cyclic PSD witness (Laplacian of `K₃` with `R = ![1, 1, 1]`, order `3`). -/
theorem cofactorCriticalGroup_corank_one_cyclic_witness :
    let L : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![2, -1, -1], ![-1, 2, -1], ![-1, -1, 2]]
    let R : Fin 3 → ℤ := ![1, 1, 1]
    L.PosSemidef ∧ ¬ L.PosDef ∧ L.det = 0 ∧ L.adjugate ≠ 0 ∧ L *ᵥ R = 0 ∧
      Finset.univ.gcd (fun i ↦ (R i).natAbs) = 1 ∧ Nat.card (intCriticalGroup L) = 3 ∧
      L.adjugate = (3 : ℤ) • vecMulVec R R ∧ IsAddCyclic (intCriticalGroup L) := by
  intro L R; have hdet : L.det = 0 := by rw [det_fin_three]; decide
  let e : Fin 2 ≃ {x : Fin 3 // x ≠ 2} :=
    ⟨fun i ↦ ⟨Fin.castSucc i, Fin.castSucc_ne_last i⟩, fun ⟨x, hx⟩ ↦ ⟨x.val, by omega⟩,
     fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  have hsub : (L.submatrix (Subtype.val : {x : Fin 3 // x ≠ 2} → Fin 3) Subtype.val).submatrix e e =
      Matrix.of ![![2, -1], ![-1, 2]] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hpsd : L.PosSemidef := (posSemidef_iff_det_nonneg_of_submatrix_ne_posDef
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) 2 ((posDef_submatrix_equiv e).mp
      (hsub ▸ cofactorCriticalGroup_nonsingular_cyclic_witness.1))).mpr (by omega)
  have hker : L *ᵥ R = 0 := by
    ext i; fin_cases i <;> simp [L, R, mulVec, dotProduct, Fin.sum_univ_three]
  have hprim : Finset.univ.gcd (fun i : Fin 3 ↦ (R i).natAbs) = 1 :=
    Nat.eq_one_of_dvd_one (Finset.gcd_dvd (f := fun i : Fin 3 ↦ (R i).natAbs) (Finset.mem_univ 0))
  have hdet2 : (L.submatrix (Subtype.val : {x : Fin 3 // x ≠ 2} → Fin 3) Subtype.val).det = 3 :=
    (det_submatrix_equiv_self e _).symm.trans <|
      (congrArg Matrix.det hsub).trans cofactorCriticalGroup_nonsingular_cyclic_witness.2.1
  have hadj : L.adjugate ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun h0 2) 2
    rw [adjugate_apply_self_eq_det_submatrix_ne L 2, hdet2, Matrix.zero_apply] at h; omega
  have hcard : Nat.card (intCriticalGroup L) = 3 := by
    have hsq := det_submatrix_ne_eq_natCard_intCriticalGroup_mul_sq hpsd hdet hadj hker hprim 2
    rw [hdet2, show R 2 = 1 from rfl, one_pow, mul_one] at hsq; omega
  exact ⟨hpsd, fun h ↦ by linarith [h.det_pos], hdet, hadj, hker, hprim, hcard, by
      rw [adjugate_eq_natCard_intCriticalGroup_smul_vecMulVec hpsd hdet hadj hker hprim, hcard]
      rfl,
    isAddCyclic_intCriticalGroup_of_corank_one_unit_minor hdet hadj ⟨fun _ ↦ 0, fun _ ↦ 1, by
      change (L.submatrix (fun _ : Fin (Fintype.card (Fin 3) - 2) ↦ (0 : Fin 3)) _).det.natAbs = 1
      rw [show Fintype.card (Fin 3) - 2 = 1 from rfl, det_unique]; decide⟩⟩

/-- Corank-one non-cyclic PSD witness (`D = diagonal ![2, 2, 0]` with `R = ![0, 0, 1]`). -/
theorem cofactorCriticalGroup_corank_one_noncyclic_witness :
    let D : Matrix (Fin 3) (Fin 3) ℤ := diagonal ![2, 2, 0]
    let R : Fin 3 → ℤ := ![0, 0, 1]
    D.PosSemidef ∧ D.det = 0 ∧ D.adjugate ≠ 0 ∧ D *ᵥ R = 0 ∧
      Finset.univ.gcd (fun i ↦ (R i).natAbs) = 1 ∧ Nat.card (intCriticalGroup D) = 4 ∧
      D.adjugate = (4 : ℤ) • vecMulVec R R ∧ ¬ IsAddCyclic (intCriticalGroup D) := by
  intro D R
  have hpsd : D.PosSemidef := by
    rw [posSemidef_map_intCast_rat_iff, show D.map (Int.cast : ℤ → ℚ) = diagonal ![2, 2, 0] by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [D], posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hdet : D.det = 0 := by rw [det_diagonal, Fin.prod_univ_three]; decide
  have hker : D *ᵥ R = 0 := by ext i; fin_cases i <;> simp [D, R, mulVec_diagonal]
  have hprim : Finset.univ.gcd (fun i : Fin 3 ↦ (R i).natAbs) = 1 :=
    Nat.eq_one_of_dvd_one (show _ ∣ (R 2).natAbs from Finset.gcd_dvd (Finset.mem_univ 2))
  have hadj22 : D.adjugate 2 2 = 4 := by rw [adjugate_diagonal, diagonal_apply_eq]; decide
  have hadj : D.adjugate ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 2) 2; rw [hadj22, Matrix.zero_apply] at this; omega
  have hcard : Nat.card (intCriticalGroup D) = 4 := by
    have hsq := det_submatrix_ne_eq_natCard_intCriticalGroup_mul_sq hpsd hdet hadj hker hprim 2
    rw [← adjugate_apply_self_eq_det_submatrix_ne D 2, hadj22,
      show R 2 = 1 from rfl, one_pow, mul_one] at hsq; omega
  refine ⟨hpsd, hdet, hadj, hker, hprim, hcard, by
    rw [adjugate_eq_natCard_intCriticalGroup_smul_vecMulVec hpsd hdet hadj hker hprim, hcard]
    rfl, fun hc ↦ ?_⟩
  rw [isAddCyclic_intCriticalGroup_iff_minor_gcd_eq_one_of_corank_one hdet hadj] at hc
  have h2 : 2 ∣ Finset.univ.gcd (fun p : (Fin (Fintype.card (Fin 3) - 2) → Fin 3) ×
      (Fin (Fintype.card (Fin 3) - 2) → Fin 3) ↦ (D.submatrix p.1 p.2).det.natAbs) := by
    rw [Finset.dvd_gcd_iff]; rintro ⟨f, g⟩ _
    have h1 : Fintype.card (Fin 3) - 2 = 1 := rfl
    have : Unique (Fin (Fintype.card (Fin 3) - 2)) :=
      ⟨⟨⟨0, by rw [h1]; omega⟩⟩, fun x ↦ Fin.ext (by have hx : x.val < 1 := x.isLt; dsimp; omega)⟩
    have h2all : ∀ a b : Fin 3, 2 ∣ (D a b).natAbs := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> decide
    rw [det_unique, submatrix_apply]; exact h2all (f default) (g default)
  rw [hc] at h2; omega

end Matrix
