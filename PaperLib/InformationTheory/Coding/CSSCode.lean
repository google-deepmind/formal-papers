module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# CSS Stabilizer Codes and the Quantum Singleton Bound

Calderbank–Shor–Steane (CSS) quantum error-correcting codes over a field `F` are defined by a
pair of parity-check / stabilizer generator matrices `hX : Matrix mX ι F` and `hZ : Matrix mZ ι F`
satisfying the orthogonality relation `hX * hZᵀ = 0`. Equivalently, the `X`-stabilizer row space
`Q.xStabilizer := Q.hX.generatedBy` is contained in the `Z`-check kernel
`Q.zCode := Q.hZ.checkedBy`, and dually `Q.zStabilizer := Q.hZ.generatedBy` is contained in
`Q.xCode := Q.hX.checkedBy`.

This module develops:
1. **CSS stabilizer code structure and canonical linear-code projections**
   (`InformationTheory.CSSCode`, `InformationTheory.CSSCode.xStabilizer`,
   `InformationTheory.CSSCode.zStabilizer`, `InformationTheory.CSSCode.xCode`,
   `InformationTheory.CSSCode.zCode`): membership equivalences, Euclidean duality identities,
   and CSS inclusion relations.
2. **Logical qudit dimension** (`InformationTheory.CSSCode.logicalDim`): equality with the quotient
   dimension `Q.zCode ⧸ Q.xStabilizer.comap Q.zCode.subtype`, rank bound
   `Q.hX.rank + Q.hZ.rank ≤ Fintype.card ι`, closed formula `card ι - Q.hX.rank - Q.hZ.rank`,
   and `X`/`Z` duality symmetry (`Module.finrank F Q.xCode - Module.finrank F Q.zStabilizer`).
3. **Logical operators, stabilizer weights, and minimum distances**
   (`InformationTheory.CSSCode.nontrivialXLogicalSet`,
   `InformationTheory.CSSCode.nontrivialZLogicalSet`,
   `InformationTheory.CSSCode.nontrivialLogicalSet`,
   `InformationTheory.CSSCode.nontrivialStabilizerSet`,
   `InformationTheory.CSSCode.minDistance`,
   `InformationTheory.CSSCode.stabilizerMinDistance`): attainment, positivity, upper bounds, and
   lower-bound characterizations.
4. **CSS quantum Singleton bound** (`InformationTheory.css_quantum_singleton_bound_submodules`,
   `InformationTheory.CSSCode.quantumSingletonBound`): unconditional proof under standard Lean
   axioms that every CSS code with `0 < Q.logicalDim` satisfies
   `Q.logicalDim + 2 * Q.minDistance ≤ Fintype.card ι + 2`, together with integer and exponential
   forms.
5. **Concrete witnesses**: the Steane `⟦7, 1, 3⟧` CSS code (`InformationTheory.steaneCSSCode`),
   the quantum MDS `⟦4, 2, 2⟧` CSS code (`InformationTheory.fourTwoTwoCSSCode`) attaining exact
   equality in the quantum Singleton bound, and an explicit non-commuting matrix pair failing CSS
   orthogonality (`InformationTheory.nonCommutingHX`, `InformationTheory.nonCommutingHZ`).

## Main declarations

* `InformationTheory.CSSCode`: CSS stabilizer code defined by `hX`, `hZ`, and `hX * hZᵀ = 0`.
* `InformationTheory.CSSCode.xStabilizer`, `InformationTheory.CSSCode.zStabilizer`,
  `InformationTheory.CSSCode.xCode`, `InformationTheory.CSSCode.zCode`,
  `InformationTheory.CSSCode.euclideanDual_xStabilizer`,
  `InformationTheory.CSSCode.euclideanDual_zStabilizer`,
  `InformationTheory.CSSCode.euclideanDual_xCode`,
  `InformationTheory.CSSCode.euclideanDual_zCode`,
  `InformationTheory.CSSCode.xStabilizer_le_zCode`,
  `InformationTheory.CSSCode.zStabilizer_le_xCode`.
* `InformationTheory.CSSCode.logicalDim`,
  `InformationTheory.CSSCode.finrank_xStabilizer_le_finrank_zCode`,
  `InformationTheory.CSSCode.logicalDim_eq_finrank_quotient`,
  `InformationTheory.CSSCode.rank_add_rank_le_card`,
  `InformationTheory.CSSCode.logicalDim_eq_card_sub_rank`,
  `InformationTheory.CSSCode.logicalDim_eq_zSide`.
* `InformationTheory.CSSCode.nontrivialXLogicalSet`,
  `InformationTheory.CSSCode.nontrivialZLogicalSet`,
  `InformationTheory.CSSCode.nontrivialLogicalSet`,
  `InformationTheory.CSSCode.nontrivialStabilizerSet`,
  `InformationTheory.CSSCode.minDistance`,
  `InformationTheory.CSSCode.stabilizerMinDistance`,
  `InformationTheory.CSSCode.exists_hammingNorm_eq_minDistance`,
  `InformationTheory.CSSCode.exists_hammingNorm_eq_stabilizerMinDistance`,
  `InformationTheory.CSSCode.minDistance_le`, `InformationTheory.CSSCode.minDistance_pos`,
  `InformationTheory.CSSCode.minDistance_le_card`,
  `InformationTheory.CSSCode.stabilizerMinDistance_le`,
  `InformationTheory.CSSCode.stabilizerMinDistance_pos`.
* `InformationTheory.css_quantum_singleton_bound_submodules`,
  `InformationTheory.CSSCode.quantumSingletonBound`,
  `InformationTheory.CSSCode.quantumSingletonBound_int`,
  `InformationTheory.CSSCode.quantumSingletonBound_two_pow`.
* `InformationTheory.steaneParityCheck`, `InformationTheory.steaneCSSCode`,
  `InformationTheory.logicalDim_steaneCSSCode`, `InformationTheory.minDistance_steaneCSSCode`,
  `InformationTheory.fourTwoTwoParityCheck`, `InformationTheory.fourTwoTwoCSSCode`,
  `InformationTheory.logicalDim_fourTwoTwoCSSCode`,
  `InformationTheory.minDistance_fourTwoTwoCSSCode`,
  `InformationTheory.quantumSingleton_eq_fourTwoTwoCSSCode`,
  `InformationTheory.nonCommutingHX`, `InformationTheory.nonCommutingHZ`,
  `InformationTheory.nonCommuting_mul_transpose_ne_zero`,
  `InformationTheory.not_exists_cssCode_nonCommuting`.

## References

* Mohammad Rowshan, *Bias-Aware BP Decoding of Quantum Codes via Directional Degeneracy*,
  arXiv:2601.07240 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace InformationTheory

/-! ### 1. CSS stabilizer codes and canonical linear-code projections -/

/-- A Calderbank–Shor–Steane (CSS) quantum stabilizer code on coordinates `ι` over a field `F`,
specified by an `X`-check matrix `hX : Matrix mX ι F` and a `Z`-check matrix
`hZ : Matrix mZ ι F` satisfying the CSS orthogonality condition `hX * hZᵀ = 0`. -/
@[ext]
structure CSSCode (F : Type*) (mX mZ ι : Type*) [Field F] [Fintype ι] [Fintype mX]
    [Fintype mZ] where
  /-- The `X`-type stabilizer generator / parity-check matrix over `F`. -/
  hX : Matrix mX ι F
  /-- The `Z`-type stabilizer generator / parity-check matrix over `F`. -/
  hZ : Matrix mZ ι F
  /-- CSS orthogonality: every `X`-stabilizer row is orthogonal to every `Z`-stabilizer row. -/
  comm : hX * hZᵀ = 0

namespace CSSCode

section Projections

variable {F mX mZ ι : Type*} [Field F] [Fintype ι] [Fintype mX] [Fintype mZ]
  (Q : CSSCode F mX mZ ι)

/-- Transposed CSS orthogonality: `Q.hZ * Q.hXᵀ = 0`. -/
theorem comm_transpose : Q.hZ * Q.hXᵀ = 0 := by
  have h := congrArg Matrix.transpose Q.comm
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h

/-- The `X`-stabilizer linear code generated by the rows of `Q.hX`. -/
noncomputable def xStabilizer : TauCeti.LinearCode F ι :=
  Q.hX.generatedBy

/-- The `Z`-stabilizer linear code generated by the rows of `Q.hZ`. -/
noncomputable def zStabilizer : TauCeti.LinearCode F ι :=
  Q.hZ.generatedBy

/-- The `X`-parity-check kernel code `{x | Q.hX *ᵥ x = 0}` (`Z`-logical operators). -/
noncomputable def xCode : TauCeti.LinearCode F ι :=
  Q.hX.checkedBy

/-- The `Z`-parity-check kernel code `{z | Q.hZ *ᵥ z = 0}` (`X`-logical operators). -/
noncomputable def zCode : TauCeti.LinearCode F ι :=
  Q.hZ.checkedBy

/-- Definitional unfolding of `CSSCode.xStabilizer`. -/
theorem xStabilizer_def : Q.xStabilizer = Q.hX.generatedBy := rfl

/-- Definitional unfolding of `CSSCode.zStabilizer`. -/
theorem zStabilizer_def : Q.zStabilizer = Q.hZ.generatedBy := rfl

/-- Definitional unfolding of `CSSCode.xCode`. -/
theorem xCode_def : Q.xCode = Q.hX.checkedBy := rfl

/-- Definitional unfolding of `CSSCode.zCode`. -/
theorem zCode_def : Q.zCode = Q.hZ.checkedBy := rfl

@[simp]
theorem mem_xStabilizer_iff {x : ι → F} :
    x ∈ Q.xStabilizer ↔ ∃ a : mX → F, a ᵥ* Q.hX = x := by
  rw [xStabilizer_def, Matrix.mem_generatedBy_iff]

@[simp]
theorem mem_zStabilizer_iff {z : ι → F} :
    z ∈ Q.zStabilizer ↔ ∃ a : mZ → F, a ᵥ* Q.hZ = z := by
  rw [zStabilizer_def, Matrix.mem_generatedBy_iff]

@[simp]
theorem mem_xCode_iff {x : ι → F} :
    x ∈ Q.xCode ↔ Q.hX *ᵥ x = 0 := by
  rw [xCode_def, Matrix.mem_checkedBy_iff]

@[simp]
theorem mem_zCode_iff {z : ι → F} :
    z ∈ Q.zCode ↔ Q.hZ *ᵥ z = 0 := by
  rw [zCode_def, Matrix.mem_checkedBy_iff]

@[simp]
theorem euclideanDual_xStabilizer : Q.xStabilizer.euclideanDual = Q.xCode := by
  rw [xStabilizer_def, xCode_def, Matrix.checkedBy_eq_euclideanDual_generatedBy]

@[simp]
theorem euclideanDual_zStabilizer : Q.zStabilizer.euclideanDual = Q.zCode := by
  rw [zStabilizer_def, zCode_def, Matrix.checkedBy_eq_euclideanDual_generatedBy]

@[simp]
theorem euclideanDual_xCode : Q.xCode.euclideanDual = Q.xStabilizer := by
  rw [← Q.euclideanDual_xStabilizer, Submodule.euclideanDual_euclideanDual]

@[simp]
theorem euclideanDual_zCode : Q.zCode.euclideanDual = Q.zStabilizer := by
  rw [← Q.euclideanDual_zStabilizer, Submodule.euclideanDual_euclideanDual]

/-- Every `X`-stabilizer codeword belongs to `Q.zCode`. -/
theorem xStabilizer_le_zCode : Q.xStabilizer ≤ Q.zCode := by
  rw [xStabilizer_def, zCode_def, Matrix.generatedBy_le_checkedBy_iff]
  exact Q.comm_transpose

/-- Every `Z`-stabilizer codeword belongs to `Q.xCode`. -/
theorem zStabilizer_le_xCode : Q.zStabilizer ≤ Q.xCode := by
  rw [zStabilizer_def, xCode_def, Matrix.generatedBy_le_checkedBy_iff]
  exact Q.comm

end Projections

/-! ### 2. Logical qudit dimension and rank identities -/

section Dimension

private lemma finrank_quotient_comap_subtype_eq {F ι : Type*} [Field F] [Finite ι]
    {S C : TauCeti.LinearCode F ι} (hSC : S ≤ C) :
    Module.finrank F (C ⧸ S.comap C.subtype) = Module.finrank F C - Module.finrank F S := by
  have hq := Submodule.finrank_quotient_add_finrank (S.comap C.subtype)
  have hmap : (S.comap C.subtype).map C.subtype = S := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hSC]
  have heq : Module.finrank F (S.comap C.subtype) = Module.finrank F S :=
    ((Submodule.equivMapOfInjective C.subtype (Submodule.injective_subtype C)
      (S.comap C.subtype)).trans (LinearEquiv.ofEq _ _ hmap)).finrank_eq
  omega

variable {F mX mZ ι : Type*} [Field F] [Fintype ι] [Fintype mX] [Fintype mZ]
  (Q : CSSCode F mX mZ ι)

/-- The logical qudit dimension `k = dim Q.zCode - dim Q.xStabilizer` of a CSS code. -/
noncomputable def logicalDim : ℕ :=
  Module.finrank F Q.zCode - Module.finrank F Q.xStabilizer

/-- Definitional unfolding of `CSSCode.logicalDim`. -/
theorem logicalDim_def :
    Q.logicalDim = Module.finrank F Q.zCode - Module.finrank F Q.xStabilizer := rfl

/-- The `X`-stabilizer dimension does not exceed the `Z`-check kernel dimension. -/
theorem finrank_xStabilizer_le_finrank_zCode :
    Module.finrank F Q.xStabilizer ≤ Module.finrank F Q.zCode :=
  Submodule.finrank_mono Q.xStabilizer_le_zCode

/-- The `Z`-stabilizer dimension does not exceed the `X`-check kernel dimension. -/
theorem finrank_zStabilizer_le_finrank_xCode :
    Module.finrank F Q.zStabilizer ≤ Module.finrank F Q.xCode :=
  Submodule.finrank_mono Q.zStabilizer_le_xCode

/-- The logical dimension equals the dimension of the quotient `Q.zCode / Q.xStabilizer`. -/
theorem logicalDim_eq_finrank_quotient :
    Q.logicalDim = Module.finrank F (Q.zCode ⧸ Q.xStabilizer.comap Q.zCode.subtype) := by
  rw [logicalDim_def, finrank_quotient_comap_subtype_eq Q.xStabilizer_le_zCode]

/-- By CSS orthogonality, the sum of the ranks of `Q.hX` and `Q.hZ` is at most the block length. -/
theorem rank_add_rank_le_card : Q.hX.rank + Q.hZ.rank ≤ Fintype.card ι := by
  have hle := Q.finrank_xStabilizer_le_finrank_zCode
  rw [xStabilizer_def, zCode_def, Matrix.finrank_generatedBy, Matrix.finrank_checkedBy] at hle
  have hZle : Q.hZ.rank ≤ Fintype.card ι := Matrix.rank_le_card_width Q.hZ
  omega

/-- Closed formula for logical dimension: `n - rank(hX) - rank(hZ)`. -/
theorem logicalDim_eq_card_sub_rank :
    Q.logicalDim = Fintype.card ι - Q.hX.rank - Q.hZ.rank := by
  rw [logicalDim_def, zCode_def, xStabilizer_def, Matrix.finrank_checkedBy,
    Matrix.finrank_generatedBy]
  omega

/-- `X`/`Z` duality symmetry: `Q.logicalDim = dim Q.xCode - dim Q.zStabilizer`. -/
theorem logicalDim_eq_zSide :
    Q.logicalDim = Module.finrank F Q.xCode - Module.finrank F Q.zStabilizer := by
  have hx := Submodule.finrank_add_finrank_euclideanDual Q.xStabilizer
  rw [Q.euclideanDual_xStabilizer] at hx
  have hz := Submodule.finrank_add_finrank_euclideanDual Q.zCode
  rw [Q.euclideanDual_zCode] at hz
  rw [logicalDim_def]
  omega

/-- Positive logical dimension is equivalent to strict inclusion `Q.xStabilizer < Q.zCode`. -/
theorem logicalDim_pos_iff_xStabilizer_lt_zCode :
    0 < Q.logicalDim ↔ Q.xStabilizer < Q.zCode := by
  rw [logicalDim_def]
  constructor
  · intro h
    exact lt_of_le_of_ne Q.xStabilizer_le_zCode fun heq ↦ by
      rw [heq, Nat.sub_self] at h
      omega
  · intro hlt
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    omega

/-- Positive logical dimension is equivalent to strict inclusion `Q.zStabilizer < Q.xCode`. -/
theorem logicalDim_pos_iff_zStabilizer_lt_xCode :
    0 < Q.logicalDim ↔ Q.zStabilizer < Q.xCode := by
  rw [logicalDim_eq_zSide]
  constructor
  · intro h
    exact lt_of_le_of_ne Q.zStabilizer_le_xCode fun heq ↦ by
      rw [heq, Nat.sub_self] at h
      omega
  · intro hlt
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    omega

end Dimension

/-! ### 3. Logical operator sets, stabilizer sets, and minimum distances -/

section LogicalSets

variable {F mX mZ ι : Type*} [Field F] [Fintype ι] [Fintype mX] [Fintype mZ]
  (Q : CSSCode F mX mZ ι)

/-- The set of nontrivial `X`-type logical operators `Q.zCode \ Q.xStabilizer`. -/
noncomputable def nontrivialXLogicalSet : Set (ι → F) :=
  (Q.zCode : Set (ι → F)) \ (Q.xStabilizer : Set (ι → F))

/-- The set of nontrivial `Z`-type logical operators `Q.xCode \ Q.zStabilizer`. -/
noncomputable def nontrivialZLogicalSet : Set (ι → F) :=
  (Q.xCode : Set (ι → F)) \ (Q.zStabilizer : Set (ι → F))

/-- The set of nontrivial pure-`X` or pure-`Z` logical operators. -/
noncomputable def nontrivialLogicalSet : Set (ι → F) :=
  Q.nontrivialXLogicalSet ∪ Q.nontrivialZLogicalSet

/-- The set of nonzero pure-`X` or pure-`Z` stabilizers. -/
noncomputable def nontrivialStabilizerSet : Set (ι → F) :=
  ((Q.xStabilizer : Set (ι → F)) ∪ (Q.zStabilizer : Set (ι → F))) \ {0}

/-- Definitional unfolding of `CSSCode.nontrivialXLogicalSet`. -/
theorem nontrivialXLogicalSet_def :
    Q.nontrivialXLogicalSet = (Q.zCode : Set (ι → F)) \ (Q.xStabilizer : Set (ι → F)) := rfl

/-- Definitional unfolding of `CSSCode.nontrivialZLogicalSet`. -/
theorem nontrivialZLogicalSet_def :
    Q.nontrivialZLogicalSet = (Q.xCode : Set (ι → F)) \ (Q.zStabilizer : Set (ι → F)) := rfl

/-- Definitional unfolding of `CSSCode.nontrivialLogicalSet`. -/
theorem nontrivialLogicalSet_def :
    Q.nontrivialLogicalSet = Q.nontrivialXLogicalSet ∪ Q.nontrivialZLogicalSet := rfl

/-- Definitional unfolding of `CSSCode.nontrivialStabilizerSet`. -/
theorem nontrivialStabilizerSet_def :
    Q.nontrivialStabilizerSet =
      ((Q.xStabilizer : Set (ι → F)) ∪ (Q.zStabilizer : Set (ι → F))) \ {0} := rfl

@[simp]
theorem mem_nontrivialXLogicalSet_iff {v : ι → F} :
    v ∈ Q.nontrivialXLogicalSet ↔ v ∈ Q.zCode ∧ v ∉ Q.xStabilizer := Iff.rfl

@[simp]
theorem mem_nontrivialZLogicalSet_iff {v : ι → F} :
    v ∈ Q.nontrivialZLogicalSet ↔ v ∈ Q.xCode ∧ v ∉ Q.zStabilizer := Iff.rfl

@[simp]
theorem mem_nontrivialLogicalSet_iff {v : ι → F} :
    v ∈ Q.nontrivialLogicalSet ↔
      v ∈ Q.nontrivialXLogicalSet ∨ v ∈ Q.nontrivialZLogicalSet := Iff.rfl

@[simp]
theorem mem_nontrivialStabilizerSet_iff {v : ι → F} :
    v ∈ Q.nontrivialStabilizerSet ↔ (v ∈ Q.xStabilizer ∨ v ∈ Q.zStabilizer) ∧ v ≠ 0 := Iff.rfl

/-- When `0 < Q.logicalDim`, `Q.nontrivialXLogicalSet` is nonempty. -/
theorem nontrivialXLogicalSet_nonempty_of_logicalDim_pos (hdim : 0 < Q.logicalDim) :
    Q.nontrivialXLogicalSet.Nonempty := by
  have hlt := Q.logicalDim_pos_iff_xStabilizer_lt_zCode.mp hdim
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hle : Q.zCode ≤ Q.xStabilizer := by
    intro v hvZ
    by_contra hvX
    have hmem : v ∈ Q.nontrivialXLogicalSet := ⟨hvZ, hvX⟩
    rw [h] at hmem
    exact hmem
  exact ne_of_lt hlt (le_antisymm Q.xStabilizer_le_zCode hle)

/-- When `0 < Q.logicalDim`, `Q.nontrivialLogicalSet` is nonempty. -/
theorem nontrivialLogicalSet_nonempty_of_logicalDim_pos (hdim : 0 < Q.logicalDim) :
    Q.nontrivialLogicalSet.Nonempty := by
  obtain ⟨v, hv⟩ := Q.nontrivialXLogicalSet_nonempty_of_logicalDim_pos hdim
  exact ⟨v, Or.inl hv⟩

/-- When `Q.logicalDim = 0`, there are no nontrivial logical operators. -/
theorem nontrivialLogicalSet_eq_empty_of_logicalDim_eq_zero (hdim : Q.logicalDim = 0) :
    Q.nontrivialLogicalSet = ∅ := by
  have hX : Q.xStabilizer = Q.zCode := by
    apply Submodule.eq_of_le_of_finrank_le Q.xStabilizer_le_zCode
    have hle := Q.finrank_xStabilizer_le_finrank_zCode
    rw [logicalDim_def] at hdim
    omega
  have hZ : Q.zStabilizer = Q.xCode := by
    apply Submodule.eq_of_le_of_finrank_le Q.zStabilizer_le_xCode
    have hle := Q.finrank_zStabilizer_le_finrank_xCode
    rw [Q.logicalDim_eq_zSide] at hdim
    omega
  ext v
  simp [hX, hZ]

/-- `Q.nontrivialStabilizerSet` is nonempty if and only if at least one stabilizer code is
nonzero. -/
theorem nontrivialStabilizerSet_nonempty_iff :
    Q.nontrivialStabilizerSet.Nonempty ↔ Q.xStabilizer ≠ ⊥ ∨ Q.zStabilizer ≠ ⊥ := by
  constructor
  · rintro ⟨v, (hv | hv), hv0⟩
    · exact Or.inl fun h ↦ hv0 (by simpa [h] using hv)
    · exact Or.inr fun h ↦ hv0 (by simpa [h] using hv)
  · rintro (hX | hZ)
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
      exact ⟨v, Or.inl hv, hv0⟩
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZ
      exact ⟨v, Or.inr hv, hv0⟩

end LogicalSets

section Distance

variable {F mX mZ ι : Type*} [Field F] [DecidableEq F] [Fintype ι] [Fintype mX] [Fintype mZ]
  (Q : CSSCode F mX mZ ι)

/-- The quantum minimum distance of a CSS code: the infimum of Hamming weights over all
nontrivial pure-`X` or pure-`Z` logical operators (`0` if `Q.nontrivialLogicalSet` is empty). -/
noncomputable def minDistance : ℕ :=
  sInf (hammingNorm '' Q.nontrivialLogicalSet)

/-- The minimum Hamming weight among nonzero pure-`X` or pure-`Z` stabilizers (`0` if both
stabilizer codes vanish). -/
noncomputable def stabilizerMinDistance : ℕ :=
  sInf (hammingNorm '' Q.nontrivialStabilizerSet)

/-- Definitional unfolding of `CSSCode.minDistance`. -/
theorem minDistance_def :
    Q.minDistance = sInf (hammingNorm '' Q.nontrivialLogicalSet) := rfl

/-- Definitional unfolding of `CSSCode.stabilizerMinDistance`. -/
theorem stabilizerMinDistance_def :
    Q.stabilizerMinDistance = sInf (hammingNorm '' Q.nontrivialStabilizerSet) := rfl

/-- When `0 < Q.logicalDim`, `Q.minDistance` is attained by some nontrivial logical operator. -/
theorem exists_hammingNorm_eq_minDistance (hdim : 0 < Q.logicalDim) :
    ∃ v ∈ Q.nontrivialLogicalSet, hammingNorm v = Q.minDistance := by
  have hne : (hammingNorm '' Q.nontrivialLogicalSet).Nonempty :=
    (Q.nontrivialLogicalSet_nonempty_of_logicalDim_pos hdim).image hammingNorm
  obtain ⟨v, hv, hwt⟩ := Nat.sInf_mem hne
  exact ⟨v, hv, hwt⟩

/-- When at least one stabilizer code is nonzero, `Q.stabilizerMinDistance` is attained by some
nonzero pure-`X` or pure-`Z` stabilizer. -/
theorem exists_hammingNorm_eq_stabilizerMinDistance
    (hne : Q.xStabilizer ≠ ⊥ ∨ Q.zStabilizer ≠ ⊥) :
    ∃ v ∈ Q.nontrivialStabilizerSet, hammingNorm v = Q.stabilizerMinDistance := by
  have hneSet : (hammingNorm '' Q.nontrivialStabilizerSet).Nonempty :=
    ((Q.nontrivialStabilizerSet_nonempty_iff).mpr hne).image hammingNorm
  obtain ⟨v, hv, hwt⟩ := Nat.sInf_mem hneSet
  exact ⟨v, hv, hwt⟩

/-- Every nontrivial logical operator has Hamming weight at least `Q.minDistance`. -/
theorem minDistance_le {v : ι → F} (hv : v ∈ Q.nontrivialLogicalSet) :
    Q.minDistance ≤ hammingNorm v := by
  rw [minDistance_def]
  exact Nat.sInf_le ⟨v, hv, rfl⟩

/-- Every CSS code with positive logical dimension has positive minimum distance. -/
theorem minDistance_pos (hdim : 0 < Q.logicalDim) : 0 < Q.minDistance := by
  obtain ⟨v, hv, hwt⟩ := Q.exists_hammingNorm_eq_minDistance hdim
  have hv0 : v ≠ 0 := by
    rintro rfl
    rcases hv with ⟨_, h0⟩ | ⟨_, h0⟩
    · exact h0 Q.xStabilizer.zero_mem
    · exact h0 Q.zStabilizer.zero_mem
  rw [← hwt]
  exact hammingNorm_pos_iff.mpr hv0

/-- Lower bounds on `Q.minDistance` are equivalent to weight lower bounds on all nontrivial
logical operators whenever `0 < Q.logicalDim`. -/
theorem le_minDistance_iff (hdim : 0 < Q.logicalDim) {d : ℕ} :
    d ≤ Q.minDistance ↔ ∀ v ∈ Q.nontrivialLogicalSet, d ≤ hammingNorm v := by
  refine ⟨fun hd v hv ↦ hd.trans (Q.minDistance_le hv), fun hd ↦ ?_⟩
  obtain ⟨v, hv, hwt⟩ := Q.exists_hammingNorm_eq_minDistance hdim
  exact hwt ▸ hd v hv

/-- The minimum distance of a CSS code never exceeds its block length. -/
theorem minDistance_le_card : Q.minDistance ≤ Fintype.card ι := by
  by_cases hdim : 0 < Q.logicalDim
  · obtain ⟨v, _, hwt⟩ := Q.exists_hammingNorm_eq_minDistance hdim
    exact hwt ▸ hammingNorm_le_card_fintype
  · have hzero : Q.logicalDim = 0 := Nat.eq_zero_of_not_pos hdim
    rw [minDistance_def, Q.nontrivialLogicalSet_eq_empty_of_logicalDim_eq_zero hzero,
      Set.image_empty, Nat.sInf_empty]
    exact Nat.zero_le _

/-- Every nonzero pure-`X` or pure-`Z` stabilizer has Hamming weight at least
`Q.stabilizerMinDistance`. -/
theorem stabilizerMinDistance_le {v : ι → F} (hv : v ∈ Q.nontrivialStabilizerSet) :
    Q.stabilizerMinDistance ≤ hammingNorm v := by
  rw [stabilizerMinDistance_def]
  exact Nat.sInf_le ⟨v, hv, rfl⟩

/-- When at least one stabilizer code is nonzero, `Q.stabilizerMinDistance` is positive. -/
theorem stabilizerMinDistance_pos (hne : Q.xStabilizer ≠ ⊥ ∨ Q.zStabilizer ≠ ⊥) :
    0 < Q.stabilizerMinDistance := by
  obtain ⟨v, hv, hwt⟩ := Q.exists_hammingNorm_eq_stabilizerMinDistance hne
  rw [← hwt]
  exact hammingNorm_pos_iff.mpr hv.2

end Distance

end CSSCode

/-! ### 4. CSS quantum Singleton bound -/

section QuantumSingleton

private def coordSupportSubmodule (F : Type*) {ι : Type*} [Field F] (S : Set ι) :
    Submodule F (ι → F) :=
  Submodule.pi Sᶜ fun _ ↦ (⊥ : Submodule F F)

private lemma mem_coordSupportSubmodule {F ι : Type*} [Field F] {S : Set ι} {v : ι → F} :
    v ∈ coordSupportSubmodule F S ↔ ∀ i ∉ S, v i = 0 := by
  simp only [coordSupportSubmodule, Submodule.mem_pi, Set.mem_compl_iff, Submodule.mem_bot]

private lemma hammingNorm_le_ncard_of_mem_coordSupportSubmodule
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] {S : Set ι} {v : ι → F}
    (hv : v ∈ coordSupportSubmodule F S) :
    hammingNorm v ≤ S.ncard := by
  classical
  have hsub : Finset.univ.filter (fun i ↦ v i ≠ 0) ⊆ S.toFinset := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Set.mem_toFinset]
    by_contra hiS
    exact hi (mem_coordSupportSubmodule.mp hv i hiS)
  calc hammingNorm v
      = (Finset.univ.filter (fun i ↦ v i ≠ 0)).card := rfl
    _ ≤ S.toFinset.card := Finset.card_le_card hsub
    _ = S.ncard := (Set.ncard_eq_toFinset_card' S).symm

private lemma euclideanDual_coordSupportSubmodule
    {F ι : Type*} [Field F] [Fintype ι] (S : Set ι) :
    (coordSupportSubmodule F S).euclideanDual = coordSupportSubmodule F Sᶜ := by
  ext y
  rw [Submodule.mem_euclideanDual, mem_coordSupportSubmodule]
  constructor
  · intro hy i hi
    classical
    have hiS : i ∈ S := by simpa using hi
    let e : ι → F := Pi.single i 1
    have he : e ∈ coordSupportSubmodule F S := by
      rw [mem_coordSupportSubmodule]
      intro j hj
      have hji : j ≠ i := fun h ↦ hj (h ▸ hiS)
      simp [e, hji]
    have hdot := hy e he
    simpa [e, dotProduct, Pi.single_apply] using hdot
  · intro hy x hx
    rw [mem_coordSupportSubmodule] at hx
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · rw [hy i (by simpa using hi), mul_zero]
    · rw [hx i hi, zero_mul]

private lemma finrank_quotient_le_ncard_compl_union
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {S_X C_Z : TauCeti.LinearCode F ι} (hSC : S_X < C_Z) {d : ℕ}
    (hd : ∀ v ∈ ((C_Z : Set (ι → F)) \ S_X) ∪
        ((S_X.euclideanDual : Set (ι → F)) \ C_Z.euclideanDual),
      d ≤ hammingNorm v)
    {A B : Set ι} (hA : A.ncard < d) (hB : B.ncard < d) :
    Module.finrank F (C_Z ⧸ S_X.comap C_Z.subtype) ≤ ((A ∪ B)ᶜ : Set ι).ncard := by
  have hdual_le : S_X.euclideanDual ⊓ coordSupportSubmodule F A ≤ C_Z.euclideanDual := by
    rintro v ⟨hvS, hvA⟩
    by_contra hvC
    have hmem : v ∈ ((C_Z : Set (ι → F)) \ S_X) ∪
        ((S_X.euclideanDual : Set (ι → F)) \ C_Z.euclideanDual) :=
      Or.inr ⟨hvS, hvC⟩
    have hwt := (hd v hmem).trans (hammingNorm_le_ncard_of_mem_coordSupportSubmodule hvA)
    omega
  have hC_le : C_Z ≤ S_X ⊔ coordSupportSubmodule F Aᶜ := by
    have hanti := Submodule.euclideanDual_antitone hdual_le
    rw [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_inf,
      Submodule.euclideanDual_euclideanDual, euclideanDual_coordSupportSubmodule] at hanti
    exact hanti
  let W : Submodule F (ι → F) := C_Z ⊓ coordSupportSubmodule F Aᶜ
  let φ : W →ₗ[F] (C_Z ⧸ S_X.comap C_Z.subtype) :=
    ((S_X.comap C_Z.subtype).mkQ).comp (Submodule.inclusion inf_le_left)
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨s, hs, w, hw, hsw⟩ := Submodule.mem_sup.mp (hC_le hc)
    have hwC : w ∈ C_Z := by
      have hw_eq : w = c - s := eq_sub_of_add_eq' hsw
      rw [hw_eq]
      exact C_Z.sub_mem hc (hSC.le hs)
    refine ⟨⟨w, hwC, hw⟩, ?_⟩
    change Submodule.Quotient.mk (⟨w, hwC⟩ : C_Z) = Submodule.Quotient.mk ⟨c, hc⟩
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    change w - c ∈ S_X
    have hwc : w - c = -s := by
      ext i
      have hwi : s i + w i = c i := congrFun hsw i
      simp only [Pi.sub_apply, Pi.neg_apply]
      rw [← hwi]
      ring
    rw [hwc]
    exact S_X.neg_mem hs
  have hφ_range : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
  let E : Set ι := (A ∪ B)ᶜ
  let res : W →ₗ[F] (E → F) :=
    (LinearMap.funLeft F F (Subtype.val : E → ι)).comp W.subtype
  have hker_le : LinearMap.ker res ≤ LinearMap.ker φ := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hxB : (x : ι → F) ∈ coordSupportSubmodule F B := by
      rw [mem_coordSupportSubmodule]
      intro i hiB
      by_cases hiA : i ∈ A
      · have hxi : (x : ι → F) i = 0 :=
          mem_coordSupportSubmodule.mp x.property.2 i (by simpa using hiA)
        exact hxi
      · have hiE : i ∈ E := by simp [E, hiA, hiB]
        exact congrFun hx ⟨i, hiE⟩
    have hxS : (x : ι → F) ∈ S_X := by
      by_contra hxS
      have hmem : (x : ι → F) ∈ ((C_Z : Set (ι → F)) \ S_X) ∪
          ((S_X.euclideanDual : Set (ι → F)) \ C_Z.euclideanDual) :=
        Or.inl ⟨x.property.1, hxS⟩
      have hwt := (hd x.val hmem).trans (hammingNorm_le_ncard_of_mem_coordSupportSubmodule hxB)
      omega
    change Submodule.Quotient.mk (⟨x.val, x.property.1⟩ : C_Z) = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact hxS
  have hφ_rn := φ.finrank_range_add_finrank_ker
  have hres_rn := res.finrank_range_add_finrank_ker
  rw [hφ_range, finrank_top] at hφ_rn
  have hker_fin := Submodule.finrank_mono hker_le
  classical
  let _ := Fintype.ofFinite E
  have hrange_fin : Module.finrank F (LinearMap.range res) ≤ E.ncard := by
    calc Module.finrank F (LinearMap.range res)
        ≤ Module.finrank F (E → F) := Submodule.finrank_le _
      _ = Fintype.card E := Module.finrank_fintype_fun_eq_card F
      _ = E.ncard := Set.fintypeCard_eq_ncard E
  change Module.finrank F (C_Z ⧸ S_X.comap C_Z.subtype) ≤ E.ncard
  omega

/-- For subspaces `S_X < C_Z` with minimum logical/dual-logical distance bound `d > 0`,
necessarily `2 * (d - 1) ≤ Fintype.card ι`. -/
theorem two_mul_sub_one_le_card_submodules
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {S_X C_Z : TauCeti.LinearCode F ι} (hSC : S_X < C_Z) {d : ℕ} (hdpos : 0 < d)
    (hd : ∀ v ∈ ((C_Z : Set (ι → F)) \ S_X) ∪
        ((S_X.euclideanDual : Set (ι → F)) \ C_Z.euclideanDual),
      d ≤ hammingNorm v) :
    2 * (d - 1) ≤ Fintype.card ι := by
  by_contra hlt
  push Not at hlt
  have hq_pos : 0 < Module.finrank F (C_Z ⧸ S_X.comap C_Z.subtype) := by
    have hfin := Submodule.finrank_lt_finrank_of_lt hSC
    have hsub := CSSCode.finrank_quotient_comap_subtype_eq hSC.le
    omega
  by_cases hle1 : Fintype.card ι ≤ d - 1
  · have hA : (Set.univ : Set ι).ncard < d := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      omega
    have hB : (∅ : Set ι).ncard < d := by
      simpa [Set.ncard_empty] using hdpos
    have hbound := finrank_quotient_le_ncard_compl_union hSC hd hA hB
    simp at hbound
    omega
  · have hle2 : d - 1 ≤ (Set.univ : Set ι).ncard := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      omega
    obtain ⟨A, -, hAcard⟩ := Set.exists_subset_card_eq hle2
    have hBcard : Aᶜ.ncard = Fintype.card ι - (d - 1) := by
      have hsum := Set.ncard_add_ncard_compl A
      rw [Nat.card_eq_fintype_card, hAcard] at hsum
      omega
    have hA : A.ncard < d := by omega
    have hB : Aᶜ.ncard < d := by omega
    have hbound := finrank_quotient_le_ncard_compl_union hSC hd hA hB
    simp at hbound
    omega

/-- **CSS Quantum Singleton Bound (submodule form)**: for any linear codes `S_X < C_Z` in `ι → F`
such that every vector in `(C_Z \ S_X) ∪ (S_X^⊥ \ C_Z^⊥)` has Hamming weight at least `d > 0`,
`Module.finrank F C_Z - Module.finrank F S_X + 2 * d ≤ Fintype.card ι + 2`. -/
theorem css_quantum_singleton_bound_submodules
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {S_X C_Z : TauCeti.LinearCode F ι} (hSC : S_X < C_Z) {d : ℕ} (hdpos : 0 < d)
    (hd : ∀ v ∈ ((C_Z : Set (ι → F)) \ S_X) ∪
        ((S_X.euclideanDual : Set (ι → F)) \ C_Z.euclideanDual),
      d ≤ hammingNorm v) :
    Module.finrank F C_Z - Module.finrank F S_X + 2 * d ≤ Fintype.card ι + 2 := by
  have h2d : 2 * (d - 1) ≤ Fintype.card ι :=
    two_mul_sub_one_le_card_submodules hSC hdpos hd
  have hA_le : d - 1 ≤ (Set.univ : Set ι).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  obtain ⟨A, -, hAcard⟩ := Set.exists_subset_card_eq hA_le
  have hAc_card : Aᶜ.ncard = Fintype.card ι - (d - 1) := by
    have hsum := Set.ncard_add_ncard_compl A
    rw [Nat.card_eq_fintype_card, hAcard] at hsum
    omega
  have hB_le : d - 1 ≤ Aᶜ.ncard := by omega
  obtain ⟨B, hBsub, hBcard⟩ := Set.exists_subset_card_eq hB_le
  have hdisj : Disjoint A B := Disjoint.mono_right hBsub disjoint_compl_right
  have hEcard : ((A ∪ B)ᶜ : Set ι).ncard = Fintype.card ι - 2 * (d - 1) := by
    have hunion : (A ∪ B).ncard = A.ncard + B.ncard := Set.ncard_union_eq hdisj
    have hsum := Set.ncard_add_ncard_compl (A ∪ B)
    rw [Nat.card_eq_fintype_card, hunion, hAcard, hBcard] at hsum
    omega
  have hA_lt : A.ncard < d := by omega
  have hB_lt : B.ncard < d := by omega
  have hbound := finrank_quotient_le_ncard_compl_union hSC hd hA_lt hB_lt
  rw [CSSCode.finrank_quotient_comap_subtype_eq hSC.le, hEcard] at hbound
  omega

end QuantumSingleton

namespace CSSCode

section SingletonCorollaries

variable {F mX mZ ι : Type*} [Field F] [DecidableEq F] [Fintype ι] [Fintype mX] [Fintype mZ]
  (Q : CSSCode F mX mZ ι)

private lemma minDistance_le_union_dual
    {v : ι → F}
    (hv : v ∈ ((Q.zCode : Set (ι → F)) \ Q.xStabilizer) ∪
      ((Q.xStabilizer.euclideanDual : Set (ι → F)) \ Q.zCode.euclideanDual)) :
    Q.minDistance ≤ hammingNorm v := by
  apply Q.minDistance_le
  rw [Q.euclideanDual_xStabilizer, Q.euclideanDual_zCode] at hv
  exact hv

/-- When `0 < Q.logicalDim`, `2 * (Q.minDistance - 1) ≤ Fintype.card ι`. -/
theorem two_mul_minDistance_sub_one_le_card (hdim : 0 < Q.logicalDim) :
    2 * (Q.minDistance - 1) ≤ Fintype.card ι :=
  two_mul_sub_one_le_card_submodules
    (Q.logicalDim_pos_iff_xStabilizer_lt_zCode.mp hdim)
    (Q.minDistance_pos hdim)
    fun _ hv ↦ Q.minDistance_le_union_dual hv

/-- **CSS Quantum Singleton Bound**: every CSS code with positive logical dimension satisfies
`Q.logicalDim + 2 * Q.minDistance ≤ Fintype.card ι + 2`. -/
theorem quantumSingletonBound (hdim : 0 < Q.logicalDim) :
    Q.logicalDim + 2 * Q.minDistance ≤ Fintype.card ι + 2 := by
  rw [logicalDim_def]
  exact css_quantum_singleton_bound_submodules
    (Q.logicalDim_pos_iff_xStabilizer_lt_zCode.mp hdim)
    (Q.minDistance_pos hdim)
    fun _ hv ↦ Q.minDistance_le_union_dual hv

/-- Integer form of the CSS quantum Singleton bound:
`(Q.logicalDim : ℤ) ≤ (Fintype.card ι : ℤ) - 2 * Q.minDistance + 2`. -/
theorem quantumSingletonBound_int (hdim : 0 < Q.logicalDim) :
    (Q.logicalDim : ℤ) ≤ (Fintype.card ι : ℤ) - 2 * Q.minDistance + 2 := by
  have h := Q.quantumSingletonBound hdim
  omega

/-- Exponential form of the CSS quantum Singleton bound:
`(2 : ℝ) ^ Q.logicalDim ≤ (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2 * Q.minDistance + 2)`. -/
theorem quantumSingletonBound_two_pow (hdim : 0 < Q.logicalDim) :
    (2 : ℝ) ^ Q.logicalDim ≤ (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2 * Q.minDistance + 2) := by
  rw [← zpow_natCast (2 : ℝ) Q.logicalDim]
  exact zpow_le_zpow_right₀ one_le_two (Q.quantumSingletonBound_int hdim)

end SingletonCorollaries

end CSSCode

/-! ### 5. Concrete witnesses: Steane `⟦7, 1, 3⟧`, `⟦4, 2, 2⟧` MDS, and non-commuting checks -/

section Witnesses

/-- The `[7, 4, 3]` binary Hamming parity-check matrix used for both `X` and `Z` checks of the
Steane `⟦7, 1, 3⟧` CSS code; column `j` encodes `j + 1` in binary. -/
def steaneParityCheck : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦ if (j.val + 1).testBit i.val then 1 else 0

/-- Definitional unfolding of `steaneParityCheck`. -/
theorem steaneParityCheck_def :
    steaneParityCheck =
      Matrix.of fun (i : Fin 3) (j : Fin 7) ↦
        if (j.val + 1).testBit i.val then (1 : ZMod 2) else 0 := rfl

private lemma steaneParityCheck_rank : steaneParityCheck.rank = 3 := by
  have hle : steaneParityCheck.rank ≤ 3 := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_height steaneParityCheck
  let e : Fin 3 ↪ Fin 7 := ⟨![0, 1, 3], by decide⟩
  have hsub : steaneParityCheck.submatrix id e = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hge : 3 ≤ steaneParityCheck.rank := by
    have hr := Matrix.rank_submatrix_le steaneParityCheck id e
    rw [hsub, Matrix.rank_one, Fintype.card_fin] at hr
    exact hr
  omega

/-- The **Steane `⟦7, 1, 3⟧` CSS code** over `ZMod 2`, built from the self-orthogonal `[7, 4, 3]`
binary Hamming parity-check matrix `steaneParityCheck`. -/
def steaneCSSCode : CSSCode (ZMod 2) (Fin 3) (Fin 3) (Fin 7) where
  hX := steaneParityCheck
  hZ := steaneParityCheck
  comm := by
    ext i k
    fin_cases i <;> fin_cases k <;> decide

/-- The Steane `⟦7, 1, 3⟧` CSS code has logical dimension `1`. -/
theorem logicalDim_steaneCSSCode : steaneCSSCode.logicalDim = 1 := by
  rw [CSSCode.logicalDim_eq_card_sub_rank, Fintype.card_fin]
  simp only [steaneCSSCode, steaneParityCheck_rank]

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma mulVec_eq_sum_col_zmod {m n : Type*} [Fintype n]
    (A : Matrix m n (ZMod 2)) (v : n → ZMod 2) :
    A *ᵥ v = ∑ j : n, v j • A.col j := by
  ext r
  simp [Matrix.mulVec_apply, dotProduct, Finset.sum_apply, mul_comm]

private lemma steane_col_ne_zero (j : Fin 7) : steaneParityCheck.col j ≠ 0 := by
  fin_cases j <;> decide

private lemma steane_col_injective : Function.Injective steaneParityCheck.col := by
  intro j₁ j₂ hcol
  fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd hcol (by decide)

private lemma steane_min_weight_of_mulVec_eq_zero {v : Fin 7 → ZMod 2}
    (hv0 : v ≠ 0) (hmul : steaneParityCheck *ᵥ v = 0) :
    3 ≤ hammingNorm v := by
  by_contra hlt
  have hle : hammingNorm v ≤ 2 := by omega
  let S : Finset (Fin 7) := Finset.univ.filter fun j ↦ v j ≠ 0
  have hScard : S.card = hammingNorm v := rfl
  have hSpos : 1 ≤ S.card := by
    rw [hScard]
    exact hammingNorm_pos_iff.mpr hv0
  have hsum : steaneParityCheck *ᵥ v = ∑ j ∈ S, steaneParityCheck.col j := by
    rw [mulVec_eq_sum_col_zmod]
    have hsub : ∑ j : Fin 7, v j • steaneParityCheck.col j =
        ∑ j ∈ S, v j • steaneParityCheck.col j := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_).symm
      have hvj : v j = 0 := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hjS
      simp [hvj]
    rw [hsub]
    refine Finset.sum_congr rfl fun j hjS ↦ ?_
    have hvj : v j ≠ 0 := (Finset.mem_filter.mp hjS).2
    rcases zmod_two_eq_zero_or_one (v j) with h0 | h1
    · exact absurd h0 hvj
    · simp [h1]
  rw [hmul] at hsum
  rcases Nat.lt_or_eq_of_le (show S.card ≤ 2 by omega) with h1 | h2
  · have hS1 : S.card = 1 := by omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hS1
    rw [hj, Finset.sum_singleton] at hsum
    exact steane_col_ne_zero j hsum.symm
  · obtain ⟨j₁, j₂, hjne, hj⟩ := Finset.card_eq_two.mp h2
    rw [hj, Finset.sum_pair hjne] at hsum
    have heq : steaneParityCheck.col j₁ = steaneParityCheck.col j₂ := by
      have hadd := congrArg (· + steaneParityCheck.col j₂) hsum
      have h2col : steaneParityCheck.col j₂ + steaneParityCheck.col j₂ = 0 := by
        ext r
        exact CharTwo.add_self_eq_zero _
      simpa only [zero_add, add_assoc, h2col, add_zero] using hadd.symm
    exact hjne (steane_col_injective heq)

/-- The Steane `⟦7, 1, 3⟧` CSS code has exact quantum minimum distance `3`. -/
theorem minDistance_steaneCSSCode : steaneCSSCode.minDistance = 3 := by
  have hdim : 0 < steaneCSSCode.logicalDim := by
    rw [logicalDim_steaneCSSCode]
    omega
  apply le_antisymm
  · let w : Fin 7 → ZMod 2 := ![1, 1, 1, 0, 0, 0, 0]
    have hw_z : w ∈ steaneCSSCode.zCode := by
      rw [CSSCode.mem_zCode_iff]
      ext i
      fin_cases i <;> decide
    have hw_not_x : w ∉ steaneCSSCode.xStabilizer := by
      rw [CSSCode.mem_xStabilizer_iff]
      rintro ⟨a, ha⟩
      have h0 : (a ᵥ* steaneParityCheck) 0 = w 0 := congrFun ha 0
      have h3 : (a ᵥ* steaneParityCheck) 3 = w 3 := congrFun ha 3
      have h4 : (a ᵥ* steaneParityCheck) 4 = w 4 := congrFun ha 4
      simp only [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_three] at h0 h3 h4
      have hc00 : steaneParityCheck.col 0 0 = 1 := by decide
      have hc01 : steaneParityCheck.col 0 1 = 0 := by decide
      have hc02 : steaneParityCheck.col 0 2 = 0 := by decide
      have hc30 : steaneParityCheck.col 3 0 = 0 := by decide
      have hc31 : steaneParityCheck.col 3 1 = 0 := by decide
      have hc32 : steaneParityCheck.col 3 2 = 1 := by decide
      have hc40 : steaneParityCheck.col 4 0 = 1 := by decide
      have hc41 : steaneParityCheck.col 4 1 = 0 := by decide
      have hc42 : steaneParityCheck.col 4 2 = 1 := by decide
      have hw0 : w 0 = 1 := by decide
      have hw3 : w 3 = 0 := by decide
      have hw4 : w 4 = 0 := by decide
      rw [hc00, hc01, hc02, hw0] at h0
      rw [hc30, hc31, hc32, hw3] at h3
      rw [hc40, hc41, hc42, hw4] at h4
      simp only [mul_one, mul_zero, add_zero, zero_add] at h0 h3 h4
      have hcontra : (1 : ZMod 2) = 0 := by
        calc (1 : ZMod 2) = a 0 := h0.symm
          _ = a 0 + a 2 := by rw [h3, add_zero]
          _ = 0 := h4
      exact one_ne_zero hcontra
    have hw_mem : w ∈ steaneCSSCode.nontrivialLogicalSet := Or.inl ⟨hw_z, hw_not_x⟩
    have hw_wt : hammingNorm w = 3 := by decide
    calc steaneCSSCode.minDistance ≤ hammingNorm w := steaneCSSCode.minDistance_le hw_mem
      _ = 3 := hw_wt
  · rw [steaneCSSCode.le_minDistance_iff hdim]
    intro v hv
    rcases hv with ⟨hvZ, hvX⟩ | ⟨hvX, hvZ⟩
    · have hv0 : v ≠ 0 := fun h ↦ hvX (h ▸ steaneCSSCode.xStabilizer.zero_mem)
      rw [SetLike.mem_coe, CSSCode.mem_zCode_iff] at hvZ
      exact steane_min_weight_of_mulVec_eq_zero hv0 hvZ
    · have hv0 : v ≠ 0 := fun h ↦ hvZ (h ▸ steaneCSSCode.zStabilizer.zero_mem)
      rw [SetLike.mem_coe, CSSCode.mem_xCode_iff] at hvX
      exact steane_min_weight_of_mulVec_eq_zero hv0 hvX

/-- The all-ones `1 × 4` parity-check matrix over `ZMod 2` used for the `⟦4, 2, 2⟧` CSS code. -/
def fourTwoTwoParityCheck : Matrix (Fin 1) (Fin 4) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `fourTwoTwoParityCheck`. -/
theorem fourTwoTwoParityCheck_def :
    fourTwoTwoParityCheck = Matrix.of fun (_ : Fin 1) (_ : Fin 4) ↦ (1 : ZMod 2) := rfl

private lemma fourTwoTwoParityCheck_rank : fourTwoTwoParityCheck.rank = 1 := by
  have hle : fourTwoTwoParityCheck.rank ≤ 1 := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_height fourTwoTwoParityCheck
  let e : Fin 1 ↪ Fin 4 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hsub : fourTwoTwoParityCheck.submatrix id e = (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) := by
    ext i j
    fin_cases i
    fin_cases j
    decide
  have hge : 1 ≤ fourTwoTwoParityCheck.rank := by
    have hr := Matrix.rank_submatrix_le fourTwoTwoParityCheck id e
    rw [hsub, Matrix.rank_one, Fintype.card_fin] at hr
    exact hr
  omega

/-- The **`⟦4, 2, 2⟧` quantum MDS CSS code** over `ZMod 2`, whose `X` and `Z` stabilizers are both
spanned by `[1, 1, 1, 1]`. -/
def fourTwoTwoCSSCode : CSSCode (ZMod 2) (Fin 1) (Fin 1) (Fin 4) where
  hX := fourTwoTwoParityCheck
  hZ := fourTwoTwoParityCheck
  comm := by
    ext i k
    fin_cases i
    fin_cases k
    decide

/-- The `⟦4, 2, 2⟧` CSS code has logical dimension `2`. -/
theorem logicalDim_fourTwoTwoCSSCode : fourTwoTwoCSSCode.logicalDim = 2 := by
  rw [CSSCode.logicalDim_eq_card_sub_rank, Fintype.card_fin]
  simp only [fourTwoTwoCSSCode, fourTwoTwoParityCheck_rank]

private lemma fourTwoTwo_min_weight_of_mulVec_eq_zero {v : Fin 4 → ZMod 2}
    (hv0 : v ≠ 0) (hmul : fourTwoTwoParityCheck *ᵥ v = 0) :
    2 ≤ hammingNorm v := by
  by_contra hlt
  have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv0
  have h1 : (Finset.univ.filter fun j : Fin 4 ↦ v j ≠ 0).card = 1 := by
    change hammingNorm v = 1
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
  have hsum_zero : ∑ j : Fin 4, v j = 0 := by
    have h0 := congrFun hmul 0
    simpa [fourTwoTwoParityCheck, Matrix.mulVec_apply, dotProduct] using h0
  have hsum_single : ∑ j : Fin 4, v j = v j₀ := by
    refine Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ j₀) fun j _ hjne ↦ ?_
    by_contra hvj
    have hmem : j ∈ Finset.univ.filter fun k : Fin 4 ↦ v k ≠ 0 := by
      simp [hvj]
    rw [hj₀, Finset.mem_singleton] at hmem
    exact hjne hmem
  have hvj₀ : v j₀ = 0 := hsum_single.symm.trans hsum_zero
  have hj₀mem : j₀ ∈ Finset.univ.filter fun k : Fin 4 ↦ v k ≠ 0 := by
    rw [hj₀]
    exact Finset.mem_singleton_self j₀
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀mem
  exact hj₀mem hvj₀

/-- The `⟦4, 2, 2⟧` CSS code has exact quantum minimum distance `2`. -/
theorem minDistance_fourTwoTwoCSSCode : fourTwoTwoCSSCode.minDistance = 2 := by
  have hdim : 0 < fourTwoTwoCSSCode.logicalDim := by
    rw [logicalDim_fourTwoTwoCSSCode]
    omega
  apply le_antisymm
  · let w : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
    have hw_z : w ∈ fourTwoTwoCSSCode.zCode := by
      rw [CSSCode.mem_zCode_iff]
      ext i
      fin_cases i
      decide
    have hw_not_x : w ∉ fourTwoTwoCSSCode.xStabilizer := by
      rw [CSSCode.mem_xStabilizer_iff]
      rintro ⟨a, ha⟩
      have h0 : (a ᵥ* fourTwoTwoParityCheck) 0 = w 0 := congrFun ha 0
      have h2 : (a ᵥ* fourTwoTwoParityCheck) 2 = w 2 := congrFun ha 2
      simp only [Matrix.vecMul_apply, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] at h0 h2
      have hcol0 : fourTwoTwoParityCheck.col 0 = ![1] := by decide
      have hcol2 : fourTwoTwoParityCheck.col 2 = ![1] := by decide
      rw [hcol0] at h0
      rw [hcol2] at h2
      simp only [Matrix.cons_val_zero, mul_one, w, Matrix.cons_val_two] at h0 h2
      exact one_ne_zero (h0.symm.trans h2)
    have hw_mem : w ∈ fourTwoTwoCSSCode.nontrivialLogicalSet := Or.inl ⟨hw_z, hw_not_x⟩
    have hw_wt : hammingNorm w = 2 := by decide
    calc fourTwoTwoCSSCode.minDistance ≤ hammingNorm w := fourTwoTwoCSSCode.minDistance_le hw_mem
      _ = 2 := hw_wt
  · rw [fourTwoTwoCSSCode.le_minDistance_iff hdim]
    intro v hv
    rcases hv with ⟨hvZ, hvX⟩ | ⟨hvX, hvZ⟩
    · have hv0 : v ≠ 0 := fun h ↦ hvX (h ▸ fourTwoTwoCSSCode.xStabilizer.zero_mem)
      rw [SetLike.mem_coe, CSSCode.mem_zCode_iff] at hvZ
      exact fourTwoTwo_min_weight_of_mulVec_eq_zero hv0 hvZ
    · have hv0 : v ≠ 0 := fun h ↦ hvZ (h ▸ fourTwoTwoCSSCode.zStabilizer.zero_mem)
      rw [SetLike.mem_coe, CSSCode.mem_xCode_iff] at hvX
      exact fourTwoTwo_min_weight_of_mulVec_eq_zero hv0 hvX

/-- The `⟦4, 2, 2⟧` CSS code attains exact equality in the CSS quantum Singleton bound:
`logicalDim + 2 * minDistance = 4 + 2`. -/
theorem quantumSingleton_eq_fourTwoTwoCSSCode :
    fourTwoTwoCSSCode.logicalDim + 2 * fourTwoTwoCSSCode.minDistance = 4 + 2 := by
  rw [logicalDim_fourTwoTwoCSSCode, minDistance_fourTwoTwoCSSCode]

/-- First matrix `[1, 1, 0]` of a non-commuting CSS check-matrix pair over any field `F`. -/
def nonCommutingHX (F : Type*) [Field F] : Matrix (Fin 1) (Fin 3) F :=
  Matrix.of fun _ j ↦ if j.val < 2 then 1 else 0

/-- Second matrix `[0, 1, 1]` of a non-commuting CSS check-matrix pair over any field `F`. -/
def nonCommutingHZ (F : Type*) [Field F] : Matrix (Fin 1) (Fin 3) F :=
  Matrix.of fun _ j ↦ if 0 < j.val then 1 else 0

/-- Negative witness: `nonCommutingHX F` and `nonCommutingHZ F` overlap on one coordinate, so
they fail the CSS orthogonality condition `hX * hZᵀ = 0` over every field `F`. -/
theorem nonCommuting_mul_transpose_ne_zero (F : Type*) [Field F] :
    nonCommutingHX F * (nonCommutingHZ F)ᵀ ≠ 0 := by
  intro hzero
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) F ↦ M 0 0) hzero
  simp only [nonCommutingHX, nonCommutingHZ, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two] at h00
  norm_num at h00

/-- No `CSSCode` can have `hX = nonCommutingHX F` and `hZ = nonCommutingHZ F`. -/
theorem not_exists_cssCode_nonCommuting (F : Type*) [Field F] :
    ¬ ∃ Q : CSSCode F (Fin 1) (Fin 1) (Fin 3),
      Q.hX = nonCommutingHX F ∧ Q.hZ = nonCommutingHZ F := by
  rintro ⟨Q, hX_eq, hZ_eq⟩
  have hcomm := Q.comm
  rw [hX_eq, hZ_eq] at hcomm
  exact nonCommuting_mul_transpose_ne_zero F hcomm

end Witnesses

end InformationTheory
