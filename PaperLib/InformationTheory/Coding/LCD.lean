module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Linear Complementary Dual Codes and Massey's Characterizations

A linear code on a finite coordinate set is *linear complementary dual* (*LCD*) when it is disjoint
from its Euclidean dual, i.e. when the zero word is the only codeword orthogonal to every codeword.
Introduced by Massey (1992), LCD codes admit an orthogonal direct-sum decomposition of the ambient
word space over any field, support linear-algebraic nearest-subspace projections, and provide
algebraic countermeasures against side-channel and fault-injection attacks.

This module develops the lattice-theoretic API for `Submodule.IsLCD`, row-block stacking formulas
for generator and parity-check presentations (`Matrix.generatedBy_fromRows` and
`Matrix.checkedBy_fromRows`), Massey's Gram-matrix characterization (`IsUnit (G * Gᵀ)` and
`(G * Gᵀ).det ≠ 0`), the five-way `List.TFAE` equivalence for linear codes with generator and
parity-check matrices, and the exact modular criterion for repetition and single-parity-check codes
with positive and negative witnesses over `ZMod 3`.

## Main declarations

* `Submodule.IsLCD`, `Submodule.isLCD_def`, `Submodule.isLCD_iff_inf_eq_bot`,
  `Submodule.IsLCD.disjoint`, `Submodule.IsLCD.eq_zero_of_mem_of_mem_euclideanDual`,
  `Submodule.isLCD_iff_forall`, `Submodule.isLCD_bot`, `Submodule.isLCD_top`: linear complementary
  dual submodules over a commutative semiring and basic membership/lattice properties.
* `Submodule.isLCD_euclideanDual_iff`, `Submodule.IsLCD.euclideanDual`,
  `Submodule.isLCD_iff_sup_euclideanDual_eq_top`, `Submodule.IsLCD.sup_euclideanDual_eq_top`,
  `Submodule.isLCD_iff_isCompl`, `Submodule.IsLCD.isCompl`,
  `Submodule.IsLCD.eq_bot_of_isSelfOrthogonal`: Euclidean duality symmetry, spanning and lattice
  complementarity (`IsCompl C (euclideanDual C)`), and collapse of self-orthogonal LCD codes over a
  field.
* `Matrix.generatedBy_fromRows`, `Matrix.checkedBy_fromRows`: row-stacked generator and
  parity-check code decompositions for `Matrix.fromRows G H`.
* `Matrix.isUnit_mul_transpose_iff_linearIndependent_and_isLCD`,
  `Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD`,
  `Matrix.generatedBy_isLCD_iff_isUnit_mul_transpose`,
  `Matrix.generatedBy_isLCD_iff_det_mul_transpose_ne_zero`,
  `Matrix.isLCD_generatedBy_map_of_det_ne_zero`: Massey's 1992 Gram-matrix criterion
  characterizing row linear independence and the LCD property of `G.generatedBy` via invertibility
  and nonvanishing determinant of `G * Gᵀ`, and subfield lifting under field homomorphisms.
* `TauCeti.LinearCode.isLCD_iff_checkedBy_inf_eq_bot`,
  `TauCeti.LinearCode.isLCD_iff_rank_fromRows_eq`,
  `TauCeti.LinearCode.isLCD_iff_isUnit_mul_transpose`,
  `TauCeti.LinearCode.isLCD_iff_det_mul_transpose_ne_zero`,
  `TauCeti.LinearCode.linearIndependent_and_isLCD_of_det_mul_transpose_ne_zero`,
  `TauCeti.LinearCode.isLCD_of_det_mul_transpose_ne_zero`,
  `TauCeti.LinearCode.isLCD_iff_det_parityCheck_mul_transpose_ne_zero`,
  `TauCeti.LinearCode.isLCD_tfae`: generator/parity-check kernel intersection, stacked full-rank,
  Gram-matrix, parity-check Gram, and `List.TFAE` characterizations of LCD linear codes.
* `TauCeti.isLCD_repetitionCode_iff`, `TauCeti.isLCD_singleParityCheckCode_iff`,
  `TauCeti.isLCD_repetitionCode_zmod_three_fin_two`,
  `TauCeti.not_isLCD_repetitionCode_zmod_three_fin_three`: characteristic criterion for repetition
  and single-parity-check codes and concrete ternary positive/negative witnesses.

## References

* Zhonghao Liang, Qunying Liao, *Four classes of LCD codes from (*)-(L,P)-twisted generalized
  Reed-Solomon codes*, arXiv:2509.14878 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

/-! ### Linear complementary dual submodules -/

namespace Submodule

section CommSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- A submodule `C ≤ (ι → R)` is *linear complementary dual* (*LCD*) when it is disjoint from its
Euclidean dual `euclideanDual C`. -/
def IsLCD (C : Submodule R (ι → R)) : Prop :=
  Disjoint C (euclideanDual C)

/-- Definitional characterization of `Submodule.IsLCD` as disjointness from `euclideanDual C`. -/
theorem isLCD_def {C : Submodule R (ι → R)} :
    IsLCD C ↔ Disjoint C (euclideanDual C) :=
  Iff.rfl

/-- A code is LCD if and only if its intersection with its Euclidean dual is the zero submodule. -/
theorem isLCD_iff_inf_eq_bot {C : Submodule R (ι → R)} :
    IsLCD C ↔ C ⊓ euclideanDual C = ⊥ :=
  disjoint_iff

/-- An LCD code is disjoint from its Euclidean dual. -/
theorem IsLCD.disjoint {C : Submodule R (ι → R)} (hC : IsLCD C) :
    Disjoint C (euclideanDual C) :=
  hC

/-- Zero is the only word belonging both to an LCD code and to its Euclidean dual. -/
theorem IsLCD.eq_zero_of_mem_of_mem_euclideanDual {C : Submodule R (ι → R)} (hC : IsLCD C)
    {x : ι → R} (hx : x ∈ C) (hx' : x ∈ euclideanDual C) : x = 0 :=
  (Submodule.mem_bot R).mp (hC.disjoint.le_bot ⟨hx, hx'⟩)

/-- A code is LCD if and only if every codeword orthogonal to all codewords vanishes. -/
theorem isLCD_iff_forall {C : Submodule R (ι → R)} :
    IsLCD C ↔ ∀ x ∈ C, (∀ y ∈ C, y ⬝ᵥ x = 0) → x = 0 := by
  rw [isLCD_iff_inf_eq_bot, eq_bot_iff]
  constructor
  · intro h x hx hdot
    exact (Submodule.mem_bot R).mp (h ⟨hx, mem_euclideanDual.mpr hdot⟩)
  · rintro h x ⟨hx, hx'⟩
    exact (Submodule.mem_bot R).mpr (h x hx (mem_euclideanDual.mp hx'))

/-- The zero code is LCD. -/
@[simp]
theorem isLCD_bot : IsLCD (⊥ : Submodule R (ι → R)) :=
  isLCD_def.mpr disjoint_bot_left

/-- The ambient word space is LCD. -/
@[simp]
theorem isLCD_top : IsLCD (⊤ : Submodule R (ι → R)) := by
  rw [isLCD_def, euclideanDual_top_eq_bot]
  exact disjoint_bot_right

end CommSemiring

section Field

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Over a field, the Euclidean dual of `C` is LCD if and only if `C` is LCD. -/
@[simp]
theorem isLCD_euclideanDual_iff {C : Submodule K (ι → K)} :
    IsLCD (euclideanDual C) ↔ IsLCD C := by
  rw [isLCD_def, isLCD_def, euclideanDual_euclideanDual, disjoint_comm]

/-- Over a field, the Euclidean dual of an LCD code is LCD. -/
theorem IsLCD.euclideanDual {C : Submodule K (ι → K)} (hC : IsLCD C) :
    IsLCD (euclideanDual C) :=
  isLCD_euclideanDual_iff.mpr hC

/-- Over a field, a code is LCD if and only if it and its Euclidean dual span the ambient word
space. -/
theorem isLCD_iff_sup_euclideanDual_eq_top {C : Submodule K (ι → K)} :
    IsLCD C ↔ C ⊔ euclideanDual C = ⊤ := by
  have hsum :
      Module.finrank K ↥(C ⊔ euclideanDual C) + Module.finrank K ↥(C ⊓ euclideanDual C) =
        Fintype.card ι :=
    (Submodule.finrank_sup_add_finrank_inf_eq C (euclideanDual C)).trans
      (finrank_add_finrank_euclideanDual C)
  rw [isLCD_iff_inf_eq_bot]
  constructor
  · intro hinf
    rw [hinf, finrank_bot, add_zero] at hsum
    exact Submodule.eq_top_of_finrank_eq (hsum.trans (Module.finrank_fintype_fun_eq_card K).symm)
  · intro hsup
    rw [hsup, finrank_top, Module.finrank_fintype_fun_eq_card] at hsum
    have hzero : Module.finrank K ↥(C ⊓ euclideanDual C) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hzero

/-- Over a field, an LCD code and its Euclidean dual span the ambient word space. -/
theorem IsLCD.sup_euclideanDual_eq_top {C : Submodule K (ι → K)} (hC : IsLCD C) :
    C ⊔ C.euclideanDual = ⊤ :=
  isLCD_iff_sup_euclideanDual_eq_top.mp hC

/-- Over a field, a code is LCD if and only if it and its Euclidean dual are lattice complements in
the submodule lattice of the word space. -/
theorem isLCD_iff_isCompl {C : Submodule K (ι → K)} :
    IsLCD C ↔ IsCompl C (euclideanDual C) := by
  rw [isCompl_iff, codisjoint_iff, ← isLCD_def, ← isLCD_iff_sup_euclideanDual_eq_top, and_self]

/-- Over a field, an LCD code and its Euclidean dual are lattice complements. -/
theorem IsLCD.isCompl {C : Submodule K (ι → K)} (hC : IsLCD C) :
    IsCompl C C.euclideanDual :=
  isLCD_iff_isCompl.mp hC

/-- Any code that is simultaneously LCD and self-orthogonal is the zero code. -/
theorem IsLCD.eq_bot_of_isSelfOrthogonal {C : Submodule K (ι → K)} (hC : IsLCD C)
    (hSO : IsSelfOrthogonal C) : C = ⊥ :=
  le_bot_iff.mp (hC.disjoint le_rfl hSO.le_euclideanDual)

end Field

end Submodule

/-! ### Row stacking and Massey's Gram-matrix criterion -/

namespace Matrix

section FromRows

variable {F ι κ μ : Type*} [Field F]

/-- Stacking the rows of `G` and `H` generates the supremum of their generated codes. -/
@[simp]
theorem generatedBy_fromRows [Fintype κ] [Fintype μ] (G : Matrix κ ι F) (H : Matrix μ ι F) :
    (Matrix.fromRows G H).generatedBy = G.generatedBy ⊔ H.generatedBy := by
  ext x
  rw [mem_generatedBy_iff, Submodule.mem_sup]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a ∘ Sum.inl ᵥ* G, mem_generatedBy_iff.mpr ⟨_, rfl⟩,
      a ∘ Sum.inr ᵥ* H, mem_generatedBy_iff.mpr ⟨_, rfl⟩, (vecMul_fromRows G H a).symm⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨a₁, rfl⟩ := mem_generatedBy_iff.mp hy
    obtain ⟨a₂, rfl⟩ := mem_generatedBy_iff.mp hz
    exact ⟨Sum.elim a₁ a₂, sumElim_vecMul_fromRows G H a₁ a₂⟩

/-- Stacking the rows of `G` and `H` checks the intersection of their checked codes. -/
@[simp]
theorem checkedBy_fromRows [Fintype ι] (G : Matrix κ ι F) (H : Matrix μ ι F) :
    (Matrix.fromRows G H).checkedBy = G.checkedBy ⊓ H.checkedBy := by
  ext x
  simp only [Submodule.mem_inf, mem_checkedBy_iff, fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩
  · rintro ⟨hG, hH⟩
    rw [hG, hH]
    ext (_ | _) <;> rfl

end FromRows

section Massey

variable {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Massey's Gram criterion (unit form)**: for a matrix `G : Matrix κ ι F` over a field, the Gram
matrix `G * Gᵀ` is a unit in `Matrix κ κ F` if and only if the rows of `G` are linearly independent
and the generated code `G.generatedBy` is LCD. -/
theorem isUnit_mul_transpose_iff_linearIndependent_and_isLCD (G : Matrix κ ι F) :
    IsUnit (G * Gᵀ) ↔ LinearIndependent F G.row ∧ G.generatedBy.IsLCD := by
  rw [← mulVec_injective_iff_isUnit, ← coe_mulVecLin, injective_iff_map_eq_zero]
  have hker : ∀ a : κ → F, (G * Gᵀ).mulVecLin a = 0 ↔ a ᵥ* G ∈ G.generatedBy.euclideanDual := by
    intro a
    rw [mulVecLin_apply, ← mulVec_mulVec, mulVec_transpose, ← mem_checkedBy_iff,
      checkedBy_eq_euclideanDual_generatedBy]
  simp_rw [hker]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← vecMul_injective_iff, ← coe_vecMulLinear, injective_iff_map_eq_zero]
      intro a ha
      rw [vecMulLinear_apply] at ha
      exact h a (ha.symm ▸ zero_mem _)
    · rw [Submodule.isLCD_iff_inf_eq_bot, eq_bot_iff]
      rintro x ⟨hx, hx'⟩
      obtain ⟨a, rfl⟩ := mem_generatedBy_iff.mp hx
      rw [h a hx', zero_vecMul]
      exact zero_mem _
  · rintro ⟨hli, hLCD⟩ a ha
    have hinj : Function.Injective G.vecMul := vecMul_injective_iff.mpr hli
    exact hinj ((hLCD.eq_zero_of_mem_of_mem_euclideanDual
      (mem_generatedBy_iff.mpr ⟨a, rfl⟩) ha).trans (zero_vecMul G).symm)

/-- **Massey's Gram criterion (determinant form)**: for a matrix `G : Matrix κ ι F` over a field,
`det (G * Gᵀ) ≠ 0` if and only if the rows of `G` are linearly independent and `G.generatedBy` is
LCD. -/
theorem det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD (G : Matrix κ ι F) :
    (G * Gᵀ).det ≠ 0 ↔ LinearIndependent F G.row ∧ G.generatedBy.IsLCD := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    isUnit_mul_transpose_iff_linearIndependent_and_isLCD]

/-- For a matrix `G` with linearly independent rows, the generated code `G.generatedBy` is LCD if
and only if `G * Gᵀ` is a unit. -/
theorem generatedBy_isLCD_iff_isUnit_mul_transpose {G : Matrix κ ι F}
    (hG : LinearIndependent F G.row) :
    G.generatedBy.IsLCD ↔ IsUnit (G * Gᵀ) := by
  rw [isUnit_mul_transpose_iff_linearIndependent_and_isLCD, and_iff_right hG]

/-- For a matrix `G` with linearly independent rows, the generated code `G.generatedBy` is LCD if
and only if `det (G * Gᵀ) ≠ 0`. -/
theorem generatedBy_isLCD_iff_det_mul_transpose_ne_zero {G : Matrix κ ι F}
    (hG : LinearIndependent F G.row) :
    G.generatedBy.IsLCD ↔ (G * Gᵀ).det ≠ 0 := by
  rw [det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD, and_iff_right hG]

/-- **Subfield lifting of Euclidean LCD matrices**: if a matrix `G` over `F` satisfies
`det (G * Gᵀ) ≠ 0`, then under any ring homomorphism `φ : F →+* L` into a field `L`, the lifted
matrix generates an LCD code over `L`. -/
theorem isLCD_generatedBy_map_of_det_ne_zero {L : Type*} [Field L] (φ : F →+* L)
    {G : Matrix κ ι F} (hdet : (G * Gᵀ).det ≠ 0) :
    (G.map φ).generatedBy.IsLCD := by
  refine ((det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD (G.map φ)).mp ?_).2
  have hmul : (G.map φ) * (G.map φ)ᵀ = (G * Gᵀ).map φ := by
    ext r s
    simp [Matrix.mul_apply]
  have hmap : (G * Gᵀ).map φ = φ.mapMatrix (G * Gᵀ) := rfl
  rw [hmul, hmap, ← RingHom.map_det φ (G * Gᵀ)]
  exact fun h ↦ hdet ((map_eq_zero φ).mp h)

end Massey

end Matrix

/-! ### Generator/parity-check characterizations and elementary LCD codes -/

namespace TauCeti

namespace LinearCode

section Presentations

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Given a generator matrix `G` and a parity-check matrix `H` for `C`, `C` is LCD if and only if
the kernels `G.checkedBy` and `H.checkedBy` intersect trivially. -/
theorem isLCD_iff_checkedBy_inf_eq_bot {κ μ : Type*} {C : LinearCode F ι} {G : Matrix κ ι F}
    {H : Matrix μ ι F} [Fintype κ] (hG : C.IsGeneratorMatrix G) (hH : C.IsParityCheckMatrix H) :
    C.IsLCD ↔ G.checkedBy ⊓ H.checkedBy = ⊥ := by
  rw [Submodule.isLCD_iff_inf_eq_bot, Matrix.checkedBy_eq_euclideanDual_generatedBy,
    (isGeneratorMatrix_def C G).mp hG, (isParityCheckMatrix_def C H).mp hH, inf_comm]

/-- Given a generator matrix `G` and a parity-check matrix `H` for `C`, `C` is LCD if and only if
the row-stacked matrix `Matrix.fromRows G H` has full rank `Fintype.card ι`. -/
theorem isLCD_iff_rank_fromRows_eq {κ μ : Type*} [Fintype κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} {H : Matrix μ ι F} (hG : C.IsGeneratorMatrix G)
    (hH : C.IsParityCheckMatrix H) :
    C.IsLCD ↔ (Matrix.fromRows G H).rank = Fintype.card ι := by
  have hdim := Matrix.finrank_checkedBy (Matrix.fromRows G H)
  have hle := Matrix.rank_le_card_width (Matrix.fromRows G H)
  rw [isLCD_iff_checkedBy_inf_eq_bot hG hH, ← Matrix.checkedBy_fromRows]
  constructor
  · intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  · intro hrank
    have hzero : Module.finrank F (Matrix.fromRows G H).checkedBy = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hzero

/-- Given a full-row-rank generator matrix `G` for `C`, `C` is LCD if and only if `G * Gᵀ` is a
unit. -/
theorem isLCD_iff_isUnit_mul_transpose {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : LinearCode F ι} {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) :
    C.IsLCD ↔ IsUnit (G * Gᵀ) := by
  rw [← (isGeneratorMatrix_def C G).mp hG, Matrix.generatedBy_isLCD_iff_isUnit_mul_transpose hli]

/-- Given a full-row-rank generator matrix `G` for `C`, `C` is LCD if and only if
`det (G * Gᵀ) ≠ 0`. -/
theorem isLCD_iff_det_mul_transpose_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : LinearCode F ι} {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) :
    C.IsLCD ↔ (G * Gᵀ).det ≠ 0 := by
  rw [← (isGeneratorMatrix_def C G).mp hG,
    Matrix.generatedBy_isLCD_iff_det_mul_transpose_ne_zero hli]

/-- Sufficient Gram-determinant criterion: if `G` generates `C` and `det (G * Gᵀ) ≠ 0`, then the
rows of `G` are linearly independent and `C` is LCD. -/
theorem linearIndependent_and_isLCD_of_det_mul_transpose_ne_zero {κ : Type*} [Fintype κ]
    [DecidableEq κ] {C : LinearCode F ι} {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G)
    (hdet : (G * Gᵀ).det ≠ 0) :
    LinearIndependent F G.row ∧ C.IsLCD := by
  rw [isGeneratorMatrix_def] at hG
  subst hG
  exact (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G).mp hdet

/-- Sufficient Gram-determinant criterion: if `G` generates `C` and `det (G * Gᵀ) ≠ 0`, then `C` is
LCD. -/
theorem isLCD_of_det_mul_transpose_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : LinearCode F ι} {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G)
    (hdet : (G * Gᵀ).det ≠ 0) :
    C.IsLCD :=
  (linearIndependent_and_isLCD_of_det_mul_transpose_ne_zero hG hdet).2

/-- **Massey's parity-check Gram criterion**: given a full-row-rank parity-check matrix `H` for `C`,
`C` is LCD if and only if `det (H * Hᵀ) ≠ 0`. -/
theorem isLCD_iff_det_parityCheck_mul_transpose_ne_zero {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {C : LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H)
    (hli : LinearIndependent F H.row) :
    C.IsLCD ↔ (H * Hᵀ).det ≠ 0 := by
  rw [← Submodule.isLCD_euclideanDual_iff]
  exact isLCD_iff_det_mul_transpose_ne_zero
    (isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp hH) hli

/-- **Equivalent characterizations of LCD linear codes (`List.TFAE`)**: for a linear code `C` with
full-row-rank generator matrix `G` and parity-check matrix `H`, the LCD property, spanning with the
Euclidean dual, full rank of the stacked matrix `Matrix.fromRows G H`, unithood of `G * Gᵀ`, and
nonvanishing of `det (G * Gᵀ)` are all equivalent. -/
theorem isLCD_tfae {κ μ : Type*} [Fintype κ] [DecidableEq κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} {H : Matrix μ ι F} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) (hH : C.IsParityCheckMatrix H) :
    List.TFAE [C.IsLCD, C ⊔ C.euclideanDual = ⊤,
      (Matrix.fromRows G H).rank = Fintype.card ι, IsUnit (G * Gᵀ), (G * Gᵀ).det ≠ 0] := by
  tfae_have 1 ↔ 2 := Submodule.isLCD_iff_sup_euclideanDual_eq_top
  tfae_have 1 ↔ 3 := isLCD_iff_rank_fromRows_eq hG hH
  tfae_have 1 ↔ 4 := isLCD_iff_isUnit_mul_transpose hG hli
  tfae_have 1 ↔ 5 := isLCD_iff_det_mul_transpose_ne_zero hG hli
  tfae_finish

end Presentations

end LinearCode

section Elementary

variable {F ι : Type*} [Field F] [Fintype ι]

/-- A non-empty repetition code of length `n = Fintype.card ι` over a field `F` is LCD if and only
if `(Fintype.card ι : F) ≠ 0` in `F`. -/
@[simp]
theorem isLCD_repetitionCode_iff [Nonempty ι] :
    (repetitionCode F ι).IsLCD ↔ (Fintype.card ι : F) ≠ 0 := by
  constructor
  · intro hLCD hcard
    have hmem : Function.const ι (1 : F) ∈ repetitionCode F ι :=
      (mem_repetitionCode F ι).mpr ⟨1, rfl⟩
    have hdual : Function.const ι (1 : F) ∈ (repetitionCode F ι).euclideanDual := by
      rw [euclideanDual_repetitionCode, mem_singleParityCheckCode]
      simp [hcard]
    have hzero := hLCD.eq_zero_of_mem_of_mem_euclideanDual hmem hdual
    have ⟨i₀⟩ := ‹Nonempty ι›
    exact one_ne_zero (congrFun hzero i₀)
  · intro hcard
    rw [Submodule.isLCD_iff_inf_eq_bot, euclideanDual_repetitionCode, eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    obtain ⟨a, rfl⟩ := (mem_repetitionCode F ι).mp hx
    have hsum : (Fintype.card ι : F) * a = 0 := by
      simpa [Finset.sum_const, nsmul_eq_mul] using (mem_singleParityCheckCode F ι).mp hx'
    have ha : a = 0 := (mul_eq_zero.mp hsum).resolve_left hcard
    subst ha
    exact (Submodule.mem_bot F).mpr rfl

/-- A non-empty single-parity-check code of length `n = Fintype.card ι` over a field `F` is LCD if
and only if `(Fintype.card ι : F) ≠ 0` in `F`. -/
@[simp]
theorem isLCD_singleParityCheckCode_iff [Nonempty ι] :
    (singleParityCheckCode F ι).IsLCD ↔ (Fintype.card ι : F) ≠ 0 := by
  rw [← euclideanDual_repetitionCode, Submodule.isLCD_euclideanDual_iff, isLCD_repetitionCode_iff]

private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Positive LCD witness: the ternary repetition code of length `2` over `ZMod 3` is LCD since
`2 ≠ 0` in `ZMod 3`. -/
theorem isLCD_repetitionCode_zmod_three_fin_two :
    (repetitionCode (ZMod 3) (Fin 2)).IsLCD := by
  rw [isLCD_repetitionCode_iff, Fintype.card_fin]
  decide

/-- Negative LCD witness: the ternary repetition code of length `3` over `ZMod 3` is not LCD since
`3 = 0` in `ZMod 3` and the all-ones word is self-orthogonal. -/
theorem not_isLCD_repetitionCode_zmod_three_fin_three :
    ¬ (repetitionCode (ZMod 3) (Fin 3)).IsLCD := by
  rw [isLCD_repetitionCode_iff, Fintype.card_fin]
  decide

end Elementary

end TauCeti
