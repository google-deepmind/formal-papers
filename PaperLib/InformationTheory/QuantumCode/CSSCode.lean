module

public import PaperLib.InformationTheory.QuantumCode.PauliStabilizer
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases

/-!
# Calderbank–Shor–Steane (CSS) Quantum Codes

This module formalizes binary Calderbank–Shor–Steane (CSS) quantum error-correcting codes over
`ZMod 2` in both parity-check matrix and linear-code pair presentations, together with the bridge
identifying them:

1. **Matrix CSS codes (`PaperLib.QuantumCode`)**: defines `PaperLib.QuantumCode.IsCSSPair`
   ($H_X H_Z^\top = 0$), the symplectic block check matrix `PaperLib.QuantumCode.cssCheckMatrix`,
   the syndrome map `PaperLib.QuantumCode.cssSyndrome`, the stabilizer subgroup
   `PaperLib.QuantumCode.cssStabilizerSubgroup` in `Matrix.pauliGroup ι`, the codespace dimension
   formula $2^{\dim \ker(H_X) + \dim \ker(H_Z) - \lvert \iota \rvert}$, and the $X$/$Z$ minimum
   distances `PaperLib.QuantumCode.cssDistX`, `PaperLib.QuantumCode.cssDistZ`, and
   `PaperLib.QuantumCode.cssMinDist`.
2. **Linear-code CSS pairs (`PaperLib.QuantumCode.LinearCSS`)**: defines
   `PaperLib.QuantumCode.LinearCSS.IsCSSPair C_X C_Z` ($C_X^\perp \le C_Z$) for binary linear
   codes `C_X C_Z : LinearCode (ZMod 2) ι`, logical dimension via quotient codes
   `PaperLib.QuantumCode.LinearCSS.cssLogicalDim`, logical words
   `PaperLib.QuantumCode.LinearCSS.cssLogicalWords`, weight-based and pairwise logical distances
   (`PaperLib.QuantumCode.LinearCSS.cssWeightMinDist` and
   `PaperLib.QuantumCode.LinearCSS.cssMinDist`), general distance bounds, and explicit finite
   counterexamples.
3. **Bridge theorems (`PaperLib.QuantumCode`)**: connects `(HX, HZ)` with
   `(HX.checkedBy, HZ.checkedBy)` across CSS orthogonality, stabilizer codespace dimension, and
   weight-based CSS minimum distance.

## Main definitions

* `PaperLib.QuantumCode.IsCSSPair`, `PaperLib.QuantumCode.cssCheckMatrix`,
  `PaperLib.QuantumCode.cssSyndrome`, `PaperLib.QuantumCode.cssStabilizerSubgroup`,
  `PaperLib.QuantumCode.cssDistX`, `PaperLib.QuantumCode.cssDistZ`,
  `PaperLib.QuantumCode.cssMinDist`
* `PaperLib.QuantumCode.LinearCSS.IsCSSPair`, `PaperLib.QuantumCode.LinearCSS.cssLogicalDim`,
  `PaperLib.QuantumCode.LinearCSS.cssLogicalWords`,
  `PaperLib.QuantumCode.LinearCSS.cssMinDist`, `PaperLib.QuantumCode.LinearCSS.cssWeightMinDist`

## Main results

* `PaperLib.QuantumCode.isStabilizerSubgroup_cssStabilizerSubgroup`,
  `PaperLib.QuantumCode.natCard_cssStabilizerSubgroup`,
  `PaperLib.QuantumCode.finrank_stabilizerCodespace_cssStabilizerSubgroup`,
  `PaperLib.QuantumCode.stabilizerMinDist_cssStabilizerSubgroup_eq_cssMinDist`
* `PaperLib.QuantumCode.LinearCSS.isCSSPair_iff_dotProduct`,
  `PaperLib.QuantumCode.LinearCSS.isCSSPair_checkedBy_iff`,
  `PaperLib.QuantumCode.LinearCSS.cssLogicalDim_eq_finrank_quotient`,
  `PaperLib.QuantumCode.LinearCSS.cssLogicalDim_checkedBy`,
  `PaperLib.QuantumCode.LinearCSS.min_hammingMinDist_le_cssWeightMinDist`,
  `PaperLib.QuantumCode.LinearCSS.cssMinDist_le_hammingMinDist_euclideanDual`,
  `PaperLib.QuantumCode.LinearCSS.cssMinDist_eq_hammingMinDist_euclideanDual_of_dim_one`,
  `PaperLib.QuantumCode.LinearCSS.not_min_hammingMinDist_le_cssMinDist`,
  `PaperLib.QuantumCode.LinearCSS.not_min_hammingMinDist_dual_le_cssMinDist`
* `PaperLib.QuantumCode.isCSSPair_checkedBy_iff_isCSSPair`,
  `PaperLib.QuantumCode.finrank_stabilizerCodespace_cssStabilizerSubgroup_eq_two_pow_cssLogicalDim`,
  `PaperLib.QuantumCode.cssWeightMinDist_checkedBy_eq_cssMinDist`

## References

* A. R. Calderbank and P. W. Shor, *Good quantum error-correcting codes exist*, Phys. Rev. A 54
  (1996), 1098–1105.
* A. M. Steane, *Multiple-particle interference and quantum error correction*, Proc. R. Soc. Lond.
  Ser. A 452 (1996), 2551–2577.
* D. Gottesman, *Stabilizer Codes and Quantum Error Correction*, Caltech Ph.D. thesis, 1997.
* A. R. Calderbank, E. M. Rains, P. W. Shor, and N. J. A. Sloane, *Quantum error correction via
  codes over GF(4)*, IEEE Trans. Inform. Theory 44 (1998), 1369–1387.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge Univ. Press, 2003.
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge Univ.
  Press, 2010.
* Jefrin Sharmitha Prabhu, Abhinav Vaishya, Shobhit Bhatnagar, Aryaman Manish Kolhe, V. Lalitha,
  et al., *On the Efficacy of the Peeling Decoder for the Quantum Expander Code*,
  arXiv:2504.21845 (2025) (source licensed under CC BY 4.0).

## Tags

CSS code, stabilizer code, Pauli group, linear code, minimum distance
-/

public section

namespace PaperLib.QuantumCode

open _root_.Matrix _root_.QuantumCode TauCeti

/-! ### 1. Matrix CSS Orthogonality and Symplectic Check Matrix -/

section CSSDefs

variable {rX rZ ι : Type*}

/-- A pair of binary parity-check matrices `(HX, HZ)` satisfies the **CSS orthogonality condition**
if `HX * HZᵀ = 0` (equivalently `HZ.generatedBy ≤ HX.checkedBy`). -/
@[expose]
def IsCSSPair [Fintype ι] (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) : Prop :=
  HX * HZᵀ = 0

/-- Definitional expansion of `PaperLib.QuantumCode.IsCSSPair`. -/
theorem isCSSPair_def [Fintype ι] (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    IsCSSPair HX HZ = (HX * HZᵀ = 0) :=
  rfl

/-- Characterization of `PaperLib.QuantumCode.IsCSSPair` as `HX * HZᵀ = 0`. -/
@[simp, grind =]
theorem isCSSPair_iff [Fintype ι] {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)} :
    IsCSSPair HX HZ ↔ HX * HZᵀ = 0 :=
  Iff.rfl

/-- Symmetry of the matrix CSS orthogonality condition: `HX * HZᵀ = 0` implies
`HZ * HXᵀ = 0`. -/
@[symm]
theorem IsCSSPair.symm [Fintype ι] {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    (h : IsCSSPair HX HZ) : IsCSSPair HZ HX := by
  rw [isCSSPair_iff] at h ⊢
  calc
    HZ * HXᵀ = (HX * HZᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = 0 := by rw [h, Matrix.transpose_zero]

/-- For a CSS pair `(HX, HZ)`, the row space `HZ.generatedBy` is contained in `HX.checkedBy`. -/
theorem IsCSSPair.generatedBy_le_checkedBy [Fintype rZ] [Fintype ι]
    {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)} (h : IsCSSPair HX HZ) :
    HZ.generatedBy ≤ HX.checkedBy :=
  Matrix.generatedBy_le_checkedBy_iff.mpr h

/-- Every row of `HX` is orthogonal to every row of `HZ` when `(HX, HZ)` is a CSS pair. -/
theorem IsCSSPair.row_dotProduct_eq_zero [Fintype ι]
    {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)} (h : IsCSSPair HX HZ)
    (i : rX) (j : rZ) : HX.row i ⬝ᵥ HZ.row j = 0 :=
  congr_fun₂ h i j

/-- Every vector in `HX.generatedBy` is orthogonal to every vector in `HZ.generatedBy` when
`(HX, HZ)` is a CSS pair. -/
theorem IsCSSPair.dotProduct_eq_zero_of_mem_generatedBy [Fintype rX] [Fintype rZ] [Fintype ι]
    {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)} (h : IsCSSPair HX HZ)
    {a b : ι → ZMod 2} (ha : a ∈ HX.generatedBy) (hb : b ∈ HZ.generatedBy) :
    a ⬝ᵥ b = 0 := by
  obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp ha
  obtain ⟨v, rfl⟩ := Matrix.mem_generatedBy_iff.mp hb
  rw [Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, sum_dotProduct]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [dotProduct_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [smul_dotProduct, dotProduct_smul, show HX i ⬝ᵥ HZ j = 0 from congr_fun₂ h i j,
    smul_zero, smul_zero]

/-- Symplectic parity-check matrix `diag(HX, HZ)` of a CSS code. -/
@[expose]
def cssCheckMatrix (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    Matrix (rX ⊕ rZ) (ι ⊕ ι) (ZMod 2) :=
  Matrix.fromBlocks HX 0 0 HZ

/-- Definitional expansion of `PaperLib.QuantumCode.cssCheckMatrix`. -/
theorem cssCheckMatrix_def (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    cssCheckMatrix HX HZ = Matrix.fromBlocks HX 0 0 HZ :=
  rfl

/-- Top-left block entry of `cssCheckMatrix HX HZ`. -/
@[simp]
theorem cssCheckMatrix_inl_inl (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i : rX) (q : ι) : cssCheckMatrix HX HZ (Sum.inl i) (Sum.inl q) = HX i q :=
  rfl

/-- Top-right block entry of `cssCheckMatrix HX HZ`. -/
@[simp]
theorem cssCheckMatrix_inl_inr (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i : rX) (q : ι) : cssCheckMatrix HX HZ (Sum.inl i) (Sum.inr q) = 0 :=
  rfl

/-- Bottom-left block entry of `cssCheckMatrix HX HZ`. -/
@[simp]
theorem cssCheckMatrix_inr_inl (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (j : rZ) (q : ι) : cssCheckMatrix HX HZ (Sum.inr j) (Sum.inl q) = 0 :=
  rfl

/-- Bottom-right block entry of `cssCheckMatrix HX HZ`. -/
@[simp]
theorem cssCheckMatrix_inr_inr (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (j : rZ) (q : ι) : cssCheckMatrix HX HZ (Sum.inr j) (Sum.inr q) = HZ j q :=
  rfl

/-- CSS syndrome map `(eX, eZ) ↦ (HZ *ᵥ eX, HX *ᵥ eZ)`. -/
@[expose]
def cssSyndrome [Fintype ι] (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (e : (ι → ZMod 2) × (ι → ZMod 2)) : (rZ → ZMod 2) × (rX → ZMod 2) :=
  (HZ *ᵥ e.1, HX *ᵥ e.2)

/-- Definitional expansion of `PaperLib.QuantumCode.cssSyndrome`. -/
theorem cssSyndrome_def [Fintype ι] (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (e : (ι → ZMod 2) × (ι → ZMod 2)) :
    cssSyndrome HX HZ e = (HZ *ᵥ e.1, HX *ᵥ e.2) :=
  rfl

/-- The CSS syndrome of the zero error is zero. -/
@[simp]
theorem cssSyndrome_zero [Fintype ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    cssSyndrome HX HZ 0 = 0 := by
  simp [cssSyndrome_def]

/-- Additivity of the CSS syndrome map. -/
@[simp]
theorem cssSyndrome_add [Fintype ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (e₁ e₂ : (ι → ZMod 2) × (ι → ZMod 2)) :
    cssSyndrome HX HZ (e₁ + e₂) = cssSyndrome HX HZ e₁ + cssSyndrome HX HZ e₂ := by
  simp [cssSyndrome_def, Matrix.mulVec_add]

/-- Characterization of trivial CSS syndrome as `e.1 ∈ HZ.checkedBy ∧ e.2 ∈ HX.checkedBy`. -/
@[simp]
theorem cssSyndrome_eq_zero_iff [Fintype ι]
    {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    {e : (ι → ZMod 2) × (ι → ZMod 2)} :
    cssSyndrome HX HZ e = 0 ↔ e.1 ∈ HZ.checkedBy ∧ e.2 ∈ HX.checkedBy := by
  simp [cssSyndrome_def, Prod.ext_iff, Matrix.mem_checkedBy_iff]

end CSSDefs

/-! ### 2. CSS Stabilizer Subgroup and Codespace Dimension -/

section CSSStabilizer

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

/-- The CSS stabilizer subgroup generated by `X`-type stabilizers from rows of `HX` and
`Z`-type stabilizers from rows of `HZ`. -/
noncomputable def cssStabilizerSubgroup {rX rZ ι : Type*} [Fintype ι] [DecidableEq ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    Subgroup (unitaryGroup (ι → ZMod 2) ℂ) :=
  Subgroup.closure
    ({U | ∃ i : rX, U = pauliOpUnitary (HX.row i) 0} ∪
     {U | ∃ j : rZ, U = pauliOpUnitary 0 (HZ.row j)})

/-- Membership characterization for `cssStabilizerSubgroup HX HZ`: elements are precisely
`pauliOpUnitary a b` with `a ∈ HX.generatedBy` and `b ∈ HZ.generatedBy`. -/
theorem mem_cssStabilizerSubgroup_iff {rX rZ ι : Type*} [Fintype rX] [Fintype rZ] [Fintype ι]
    [DecidableEq ι] {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    (hcss : IsCSSPair HX HZ) {U : unitaryGroup (ι → ZMod 2) ℂ} :
    U ∈ cssStabilizerSubgroup HX HZ ↔
      ∃ a ∈ HX.generatedBy, ∃ b ∈ HZ.generatedBy, U = pauliOpUnitary a b := by
  classical
  let H : Subgroup (unitaryGroup (ι → ZMod 2) ℂ) :=
    { carrier := {V | ∃ a ∈ HX.generatedBy, ∃ b ∈ HZ.generatedBy, V = pauliOpUnitary a b}
      one_mem' := ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _,
        Subtype.ext pauliOp_zero_zero.symm⟩
      mul_mem' := by
        rintro V₁ V₂ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ + a₂, Submodule.add_mem _ ha₁ ha₂, b₁ + b₂, Submodule.add_mem _ hb₁ hb₂, ?_⟩
        apply Subtype.ext
        rw [Submonoid.coe_mul]
        change pauliOp a₁ b₁ * pauliOp a₂ b₂ = pauliOp (a₁ + a₂) (b₁ + b₂)
        rw [pauliOp_mul, hcss.symm.dotProduct_eq_zero_of_mem_generatedBy hb₁ ha₂,
          ZMod.val_zero, pow_zero, one_smul]
      inv_mem' := by
        rintro V ⟨a, ha, b, hb, rfl⟩
        refine ⟨a, ha, b, hb, ?_⟩
        rw [inv_eq_iff_mul_eq_one]
        apply Subtype.ext
        rw [Submonoid.coe_mul]
        change pauliOp a b * pauliOp a b = 1
        rw [pauliOp_mul_self, hcss.dotProduct_eq_zero_of_mem_generatedBy ha hb,
          ZMod.val_zero, pow_zero, one_smul] }
  refine ⟨fun hU ↦ (Subgroup.closure_le H |>.mpr ?_) hU, ?_⟩
  · rintro V (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨HX.row i, Matrix.row_mem_generatedBy HX i, 0, Submodule.zero_mem _, rfl⟩
    · exact ⟨0, Submodule.zero_mem _, HZ.row j, Matrix.row_mem_generatedBy HZ j, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hone : (1 : unitaryGroup (ι → ZMod 2) ℂ) = pauliOpUnitary 0 0 :=
      Subtype.ext pauliOp_zero_zero.symm
    have ha_mem : pauliOpUnitary a 0 ∈ cssStabilizerSubgroup HX HZ := by
      obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp ha
      rw [Matrix.vecMul_eq_sum]
      suffices h : ∀ s : Finset rX,
          pauliOpUnitary (∑ i ∈ s, u i • HX.row i) 0 ∈ cssStabilizerSubgroup HX HZ from
        h Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, ← hone]
        exact (cssStabilizerSubgroup HX HZ).one_mem
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        have hmul : pauliOpUnitary (u i • HX.row i + ∑ j ∈ s, u j • HX.row j) 0 =
            pauliOpUnitary (u i • HX.row i) 0 * pauliOpUnitary (∑ j ∈ s, u j • HX.row j) 0 :=
          Subtype.ext <| by
            rw [Submonoid.coe_mul]
            change pauliOp (_ + _) 0 = pauliOp _ 0 * pauliOp _ 0
            rw [pauliOp_mul]; simp
        rw [hmul]
        refine mul_mem ?_ ih
        rcases zmod2_cases (u i) with h0 | h1
        · rw [h0, zero_smul, ← hone]
          exact (cssStabilizerSubgroup HX HZ).one_mem
        · rw [h1, one_smul]
          exact Subgroup.subset_closure (Set.mem_union_left _ ⟨i, rfl⟩)
    have hb_mem : pauliOpUnitary 0 b ∈ cssStabilizerSubgroup HX HZ := by
      obtain ⟨v, rfl⟩ := Matrix.mem_generatedBy_iff.mp hb
      rw [Matrix.vecMul_eq_sum]
      suffices h : ∀ s : Finset rZ,
          pauliOpUnitary 0 (∑ j ∈ s, v j • HZ.row j) ∈ cssStabilizerSubgroup HX HZ from
        h Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, ← hone]
        exact (cssStabilizerSubgroup HX HZ).one_mem
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        have hmul : pauliOpUnitary 0 (v j • HZ.row j + ∑ k ∈ s, v k • HZ.row k) =
            pauliOpUnitary 0 (v j • HZ.row j) * pauliOpUnitary 0 (∑ k ∈ s, v k • HZ.row k) :=
          Subtype.ext <| by
            rw [Submonoid.coe_mul]
            change pauliOp 0 (_ + _) = pauliOp 0 _ * pauliOp 0 _
            rw [pauliOp_mul]; simp
        rw [hmul]
        refine mul_mem ?_ ih
        rcases zmod2_cases (v j) with h0 | h1
        · rw [h0, zero_smul, ← hone]
          exact (cssStabilizerSubgroup HX HZ).one_mem
        · rw [h1, one_smul]
          exact Subgroup.subset_closure (Set.mem_union_right _ ⟨j, rfl⟩)
    have hprod : pauliOpUnitary a b = pauliOpUnitary a 0 * pauliOpUnitary 0 b := Subtype.ext <| by
      rw [Submonoid.coe_mul]; change pauliOp a b = pauliOp a 0 * pauliOp 0 b
      rw [pauliOp_mul]; simp
    exact hprod ▸ mul_mem ha_mem hb_mem

/-- Every CSS pair `(HX, HZ)` defines a valid quantum stabilizer subgroup. -/
theorem isStabilizerSubgroup_cssStabilizerSubgroup {rX rZ ι : Type*} [Finite rX] [Finite rZ]
    [Fintype ι] [DecidableEq ι] {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    (hcss : IsCSSPair HX HZ) :
    IsStabilizerSubgroup (cssStabilizerSubgroup HX HZ) := by
  cases nonempty_fintype rX; cases nonempty_fintype rZ
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨a, _, b, _, rfl⟩ := (mem_cssStabilizerSubgroup_iff hcss).mp hU
    exact pauliOpUnitary_mem_pauliGroup a b
  · intro U hU V hV
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := (mem_cssStabilizerSubgroup_iff hcss).mp hU
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := (mem_cssStabilizerSubgroup_iff hcss).mp hV
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul]
    change pauliOp a₁ b₁ * pauliOp a₂ b₂ = pauliOp a₂ b₂ * pauliOp a₁ b₁
    rw [pauliOp_mul_comm]
    have hsp : symplecticPairing a₁ b₁ a₂ b₂ = 0 := by
      rw [symplecticPairing_def, hcss.dotProduct_eq_zero_of_mem_generatedBy ha₁ hb₂,
        hcss.symm.dotProduct_eq_zero_of_mem_generatedBy hb₁ ha₂, add_zero]
    rw [hsp, ZMod.val_zero, pow_zero, one_smul]
  · intro hneg
    obtain ⟨a, _, b, _, hmat⟩ := (mem_cssStabilizerSubgroup_iff hcss).mp hneg
    have h0 : (-1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = pauliOp a b := congrArg Subtype.val hmat
    have hu := pauliGroup_repr_unique (r₁ := 2) (r₂ := 0) (a₁ := 0) (b₁ := 0) (a₂ := a) (b₂ := b)
      (by
        rw [show (2 : ZMod 4).val = 2 by rfl, Complex.I_sq, neg_smul, one_smul, pauliOp_zero_zero,
          ZMod.val_zero, pow_zero, one_smul, h0])
    exact (by decide : (2 : ZMod 4) ≠ 0) hu.1

/-- Cardinality of the CSS stabilizer group equals `2 ^ (rank HX + rank HZ)`. -/
theorem natCard_cssStabilizerSubgroup {rX rZ ι : Type*} [Fintype rX] [Fintype rZ] [Fintype ι]
    [DecidableEq ι] {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    (hcss : IsCSSPair HX HZ) :
    Nat.card (cssStabilizerSubgroup HX HZ) =
      2 ^ (Module.finrank (ZMod 2) HX.generatedBy + Module.finrank (ZMod 2) HZ.generatedBy) := by
  classical
  let e : (HX.generatedBy × HZ.generatedBy) ≃ cssStabilizerSubgroup HX HZ :=
    { toFun := fun p ↦ ⟨pauliOpUnitary p.1.val p.2.val,
        (mem_cssStabilizerSubgroup_iff hcss).mpr ⟨p.1.val, p.1.property, p.2.val, p.2.property,
            rfl⟩⟩
      invFun := fun U ↦
        let h := (mem_cssStabilizerSubgroup_iff hcss).mp U.property
        ⟨⟨h.choose, h.choose_spec.1⟩, ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩⟩
      left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
        ext1
        · ext1
          have h := (mem_cssStabilizerSubgroup_iff hcss).mp
            ((mem_cssStabilizerSubgroup_iff hcss).mpr ⟨a, ha, b, hb, rfl⟩)
          have hmat : pauliOp h.choose h.choose_spec.2.choose = pauliOp a b :=
            congrArg Subtype.val h.choose_spec.2.choose_spec.2.symm
          exact (Prod.ext_iff.mp (pauliOp_injective
            (a₁ := (h.choose, h.choose_spec.2.choose)) (a₂ := (a, b)) hmat)).1
        · ext1
          have h := (mem_cssStabilizerSubgroup_iff hcss).mp
            ((mem_cssStabilizerSubgroup_iff hcss).mpr ⟨a, ha, b, hb, rfl⟩)
          have hmat : pauliOp h.choose h.choose_spec.2.choose = pauliOp a b :=
            congrArg Subtype.val h.choose_spec.2.choose_spec.2.symm
          exact (Prod.ext_iff.mp (pauliOp_injective
            (a₁ := (h.choose, h.choose_spec.2.choose)) (a₂ := (a, b)) hmat)).2
      right_inv := fun U ↦ by
        apply Subtype.ext
        exact ((mem_cssStabilizerSubgroup_iff hcss).mp
            U.property).choose_spec.2.choose_spec.2.symm }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥HX.generatedBy),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥HZ.generatedBy),
    ZMod.card, ← pow_add]

/-- CSS codespace dimension formula: `dim C(CSS(HX, HZ)) = 2 ^ (dim ker HX + dim ker HZ - n)`. -/
theorem finrank_stabilizerCodespace_cssStabilizerSubgroup {rX rZ ι : Type*} [Finite rX]
    [Finite rZ] [Fintype ι] [DecidableEq ι] {HX : Matrix rX ι (ZMod 2)}
    {HZ : Matrix rZ ι (ZMod 2)} (hcss : IsCSSPair HX HZ) :
    Module.finrank ℂ (stabilizerCodespace (cssStabilizerSubgroup HX HZ)) =
      2 ^ (Module.finrank (ZMod 2) HX.checkedBy +
        Module.finrank (ZMod 2) HZ.checkedBy - Fintype.card ι) := by
  cases nonempty_fintype rX; cases nonempty_fintype rZ
  have hdim := natCard_mul_finrank_stabilizerCodespace
    (isStabilizerSubgroup_cssStabilizerSubgroup hcss)
  rw [natCard_cssStabilizerSubgroup hcss] at hdim
  have hrX : Module.finrank (ZMod 2) HX.checkedBy =
      Fintype.card ι - Module.finrank (ZMod 2) HX.generatedBy := by
    rw [Matrix.finrank_checkedBy, Matrix.finrank_generatedBy]
  have hrZ : Module.finrank (ZMod 2) HZ.checkedBy =
      Fintype.card ι - Module.finrank (ZMod 2) HZ.generatedBy := by
    rw [Matrix.finrank_checkedBy, Matrix.finrank_generatedBy]
  have hleX : Module.finrank (ZMod 2) HX.generatedBy ≤ Fintype.card ι := by
    rw [Matrix.finrank_generatedBy]; exact Matrix.rank_le_card_width HX
  have hleZ : Module.finrank (ZMod 2) HZ.generatedBy ≤ Fintype.card ι := by
    rw [Matrix.finrank_generatedBy]; exact Matrix.rank_le_card_width HZ
  have hsum_le : Module.finrank (ZMod 2) HX.generatedBy +
      Module.finrank (ZMod 2) HZ.generatedBy ≤ Fintype.card ι := by
    have hle := Submodule.finrank_mono hcss.generatedBy_le_checkedBy
    omega
  have hexp : Fintype.card ι =
      (Module.finrank (ZMod 2) HX.generatedBy + Module.finrank (ZMod 2) HZ.generatedBy) +
      (Module.finrank (ZMod 2) HX.checkedBy + Module.finrank (ZMod 2) HZ.checkedBy -
        Fintype.card ι) := by omega
  rw [hexp, pow_add 2
    (Module.finrank (ZMod 2) HX.generatedBy + Module.finrank (ZMod 2) HZ.generatedBy)] at hdim
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) _) hdim

end CSSStabilizer

/-! ### 3. Matrix CSS Minimum Distances -/

section CSSDistance

/-- CSS `X`-distance `d_X = min {wt(x) | x ∈ ker HZ \ rowspace HX}`. -/
noncomputable def cssDistX {rX rZ ι : Type*} [Fintype rX] [Fintype ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) : ℕ :=
  sInf {d : ℕ | ∃ x : ι → ZMod 2, x ∈ HZ.checkedBy ∧ x ∉ HX.generatedBy ∧ hammingNorm x = d}

/-- CSS `Z`-distance `d_Z = min {wt(z) | z ∈ ker HX \ rowspace HZ}`. -/
noncomputable def cssDistZ {rX rZ ι : Type*} [Fintype rZ] [Fintype ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) : ℕ :=
  sInf {d : ℕ | ∃ z : ι → ZMod 2, z ∈ HX.checkedBy ∧ z ∉ HZ.generatedBy ∧ hammingNorm z = d}

/-- Minimum distance `min(d_X, d_Z)` of a CSS code. -/
noncomputable def cssMinDist {rX rZ ι : Type*} [Fintype rX] [Fintype rZ] [Fintype ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) : ℕ :=
  min (cssDistX HX HZ) (cssDistZ HX HZ)

/-- Definitional expansion of `PaperLib.QuantumCode.cssDistX`. -/
theorem cssDistX_def {rX rZ ι : Type*} [Fintype rX] [Fintype ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    cssDistX HX HZ =
      sInf {d : ℕ | ∃ x : ι →
        ZMod 2, x ∈ HZ.checkedBy ∧ x ∉ HX.generatedBy ∧ hammingNorm x = d} := by
  rfl

/-- Definitional expansion of `PaperLib.QuantumCode.cssDistZ`. -/
theorem cssDistZ_def {rX rZ ι : Type*} [Fintype rZ] [Fintype ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    cssDistZ HX HZ =
      sInf {d : ℕ | ∃ z : ι →
        ZMod 2, z ∈ HX.checkedBy ∧ z ∉ HZ.generatedBy ∧ hammingNorm z = d} := by
  rfl

/-- Definitional expansion of `PaperLib.QuantumCode.cssMinDist`. -/
theorem cssMinDist_def {rX rZ ι : Type*} [Fintype rX] [Fintype rZ] [Fintype ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    cssMinDist HX HZ = min (cssDistX HX HZ) (cssDistZ HX HZ) := by
  rfl

/-- Any logical `X`-word `x ∈ HZ.checkedBy \ HX.generatedBy` bounds `cssDistX HX HZ` from above. -/
theorem cssDistX_le {rX rZ ι : Type*} [Fintype rX] [Fintype ι]
    {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)} {x : ι → ZMod 2}
    (hxZ : x ∈ HZ.checkedBy) (hxX : x ∉ HX.generatedBy) :
    cssDistX HX HZ ≤ hammingNorm x :=
  Nat.sInf_le ⟨x, hxZ, hxX, rfl⟩

/-- Any logical `Z`-word `z ∈ HX.checkedBy \ HZ.generatedBy` bounds `cssDistZ HX HZ` from above. -/
theorem cssDistZ_le {rX rZ ι : Type*} [Fintype rZ] [Fintype ι]
    {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)} {z : ι → ZMod 2}
    (hzX : z ∈ HX.checkedBy) (hzZ : z ∉ HZ.generatedBy) :
    cssDistZ HX HZ ≤ hammingNorm z :=
  Nat.sInf_le ⟨z, hzX, hzZ, rfl⟩

/-- Lower-bound characterization of `cssDistX HX HZ` when `HZ.checkedBy \ HX.generatedBy` is
nonempty. -/
theorem le_cssDistX_iff {rX rZ ι : Type*} [Fintype rX] [Fintype ι]
    {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    (hne : ∃ x : ι → ZMod 2, x ∈ HZ.checkedBy ∧ x ∉ HX.generatedBy) {d : ℕ} :
    d ≤ cssDistX HX HZ ↔ ∀ x : ι → ZMod 2, x ∈ HZ.checkedBy → x ∉ HX.generatedBy →
      d ≤ hammingNorm x := by
  refine ⟨fun hd x h1 h2 ↦ hd.trans (cssDistX_le h1 h2), fun hd ↦ ?_⟩
  obtain ⟨x₀, h1₀, h2₀⟩ := hne
  obtain ⟨x, h1, h2, hwt⟩ := Nat.sInf_mem
    (show ∃ n, n ∈ {d : ℕ | ∃ x : ι → ZMod 2, x ∈ HZ.checkedBy ∧ x ∉ HX.generatedBy ∧
      hammingNorm x = d} from ⟨hammingNorm x₀, x₀, h1₀, h2₀, rfl⟩)
  rw [cssDistX, ← hwt]; exact hd x h1 h2

/-- Lower-bound characterization of `cssDistZ HX HZ` when `HX.checkedBy \ HZ.generatedBy` is
nonempty. -/
theorem le_cssDistZ_iff {rX rZ ι : Type*} [Fintype rZ] [Fintype ι]
    {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)}
    (hne : ∃ z : ι → ZMod 2, z ∈ HX.checkedBy ∧ z ∉ HZ.generatedBy) {d : ℕ} :
    d ≤ cssDistZ HX HZ ↔ ∀ z : ι → ZMod 2, z ∈ HX.checkedBy → z ∉ HZ.generatedBy →
      d ≤ hammingNorm z := by
  refine ⟨fun hd z h1 h2 ↦ hd.trans (cssDistZ_le h1 h2), fun hd ↦ ?_⟩
  obtain ⟨z₀, h1₀, h2₀⟩ := hne
  obtain ⟨z, h1, h2, hwt⟩ := Nat.sInf_mem
    (show ∃ n, n ∈ {d : ℕ | ∃ z : ι → ZMod 2, z ∈ HX.checkedBy ∧ z ∉ HZ.generatedBy ∧
      hammingNorm z = d} from ⟨hammingNorm z₀, z₀, h1₀, h2₀, rfl⟩)
  rw [cssDistZ, ← hwt]; exact hd z h1 h2

/-- The stabilizer minimum distance of a CSS code equals `min(d_X, d_Z)`. -/
theorem stabilizerMinDist_cssStabilizerSubgroup_eq_cssMinDist {rX rZ ι : Type*}
    [Fintype rX] [Fintype rZ] [Fintype ι] [DecidableEq ι]
    {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)} (hcss : IsCSSPair HX HZ)
    (hneX : ∃ x : ι → ZMod 2, x ∈ HZ.checkedBy ∧ x ∉ HX.generatedBy)
    (hneZ : ∃ z : ι → ZMod 2, z ∈ HX.checkedBy ∧ z ∉ HZ.generatedBy) :
    stabilizerMinDist (cssStabilizerSubgroup HX HZ) = cssMinDist HX HZ := by
  have hS := isStabilizerSubgroup_cssStabilizerSubgroup hcss
  have hnorm_iff (U : pauliGroup ι) :
      U ∈ Subgroup.normalizer ((cssStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι) :
        Set (pauliGroup ι)) ↔
      (pauliSymplecticRepr U).1 ∈ HZ.checkedBy ∧ (pauliSymplecticRepr U).2 ∈ HX.checkedBy := by
    rw [hS.mem_normalizer_iff_commute]
    refine ⟨fun hcomm ↦ ?_, fun ⟨haZ, hbX⟩ V hV ↦ ?_⟩
    · refine ⟨Matrix.mem_checkedBy_iff.mpr (funext fun j ↦ ?_),
        Matrix.mem_checkedBy_iff.mpr (funext fun i ↦ ?_)⟩
      · let V : unitaryGroup (ι → ZMod 2) ℂ := pauliOpUnitary 0 (HZ.row j)
        have hV : V ∈ cssStabilizerSubgroup HX HZ :=
          Subgroup.subset_closure (Set.mem_union_right _ ⟨j, rfl⟩)
        have hc := (mem_pauliGroup_comm_iff U ⟨V, hS.1 hV⟩).mp
          (Subtype.ext (by simpa [Submonoid.coe_mul] using hcomm V hV))
        simp only [V, pauliSymplecticRepr_pauliOp, symplecticPairing_def,
          dotProduct_zero, add_zero] at hc
        rw [Matrix.mulVec, dotProduct_comm]
        exact hc
      · let V : unitaryGroup (ι → ZMod 2) ℂ := pauliOpUnitary (HX.row i) 0
        have hV : V ∈ cssStabilizerSubgroup HX HZ :=
          Subgroup.subset_closure (Set.mem_union_left _ ⟨i, rfl⟩)
        have hc := (mem_pauliGroup_comm_iff U ⟨V, hS.1 hV⟩).mp
          (Subtype.ext (by simpa [Submonoid.coe_mul] using hcomm V hV))
        simp only [V, pauliSymplecticRepr_pauliOp, symplecticPairing_def,
          dotProduct_zero, zero_add] at hc
        rw [Matrix.mulVec, dotProduct_comm]
        exact hc
    · obtain ⟨a', ha', b', hb', rfl⟩ := (mem_cssStabilizerSubgroup_iff hcss).mp hV
      have hcommU := (mem_pauliGroup_comm_iff U ⟨pauliOpUnitary a' b',
        pauliOpUnitary_mem_pauliGroup a' b'⟩).mpr <| by
        simp only [pauliSymplecticRepr_pauliOp, symplecticPairing_def]
        have h1 : (pauliSymplecticRepr U).1 ⬝ᵥ b' = 0 := by
          obtain ⟨v, rfl⟩ := Matrix.mem_generatedBy_iff.mp hb'
          have hmul := congrArg (fun x ↦ (pauliSymplecticRepr U).1 ⬝ᵥ x)
            (Matrix.vecMul_eq_sum v HZ)
          rw [hmul, dotProduct_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [dotProduct_smul]
          have hj : HZ.row j ⬝ᵥ (pauliSymplecticRepr U).1 = 0 :=
            congrFun (Matrix.mem_checkedBy_iff.mp haZ) j
          rw [dotProduct_comm] at hj
          dsimp only [Matrix.row] at hj
          rw [hj, smul_zero]
        have h2 : (pauliSymplecticRepr U).2 ⬝ᵥ a' = 0 := by
          obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp ha'
          have hmul := congrArg (fun x ↦ (pauliSymplecticRepr U).2 ⬝ᵥ x)
            (Matrix.vecMul_eq_sum u HX)
          rw [hmul, dotProduct_sum]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [dotProduct_smul]
          have hi : HX.row i ⬝ᵥ (pauliSymplecticRepr U).2 = 0 :=
            congrFun (Matrix.mem_checkedBy_iff.mp hbX) i
          rw [dotProduct_comm] at hi
          dsimp only [Matrix.row] at hi
          rw [hi, smul_zero]
        rw [h1, h2, add_zero]
      exact congrArg Subtype.val hcommU.eq
  have hcoset_iff (U : pauliGroup ι) :
      U ∈ Subgroup.center (pauliGroup ι) ⊔
        (cssStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι) ↔
      (pauliSymplecticRepr U).1 ∈ HX.generatedBy ∧ (pauliSymplecticRepr U).2 ∈ HZ.generatedBy := by
    rw [mem_center_sup_subgroupOf_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, V, hV, hUV⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := (mem_cssStabilizerSubgroup_iff hcss).mp hV
      have hu := pauliGroup_repr_unique ((pauliGroup_coe_eq_phase_smul_pauliOp U).symm.trans hUV)
      rw [hu.2.1, hu.2.2]; exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      refine ⟨pauliPhase U, pauliOpUnitary (pauliSymplecticRepr U).1 (pauliSymplecticRepr U).2,
        (mem_cssStabilizerSubgroup_iff hcss).mpr ⟨_, ha, _, hb, rfl⟩,
        pauliGroup_coe_eq_phase_smul_pauliOp U⟩
  apply le_antisymm
  · rw [cssMinDist_def, le_min_iff]
    constructor
    · rw [le_cssDistX_iff hneX]; intro x hxZ hxX
      let U : pauliGroup ι := ⟨pauliOpUnitary x 0, pauliOpUnitary_mem_pauliGroup x 0⟩
      have hU_norm : U ∈ Subgroup.normalizer ((cssStabilizerSubgroup HX HZ).subgroupOf
          (pauliGroup ι) : Set (pauliGroup ι)) :=
        (hnorm_iff U).mpr ⟨by simpa [U] using hxZ, by simp [U]⟩
      have hU_not : U ∉ Subgroup.center (pauliGroup ι) ⊔
          (cssStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι) := by
        rw [hcoset_iff]; simp [U, hxX]
      have hle := stabilizerMinDist_le hU_norm hU_not
      have hwt : pauliWeight U = hammingNorm x := by
        simp only [U, pauliWeight_pauliOp, pauliSymplecticWeight_def, hammingNorm]
        congr 1; ext i; simp
      rwa [hwt] at hle
    · rw [le_cssDistZ_iff hneZ]; intro z hzX hzZ
      let U : pauliGroup ι := ⟨pauliOpUnitary 0 z, pauliOpUnitary_mem_pauliGroup 0 z⟩
      have hU_norm : U ∈ Subgroup.normalizer ((cssStabilizerSubgroup HX HZ).subgroupOf
          (pauliGroup ι) : Set (pauliGroup ι)) :=
        (hnorm_iff U).mpr ⟨by simp [U], by simpa [U] using hzX⟩
      have hU_not : U ∉ Subgroup.center (pauliGroup ι) ⊔
          (cssStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι) := by
        rw [hcoset_iff]; simp [U, hzZ]
      have hle := stabilizerMinDist_le hU_norm hU_not
      have hwt : pauliWeight U = hammingNorm z := by
        simp only [U, pauliWeight_pauliOp, pauliSymplecticWeight_def, hammingNorm]
        congr 1
      rwa [hwt] at hle
  · obtain ⟨x₀, hxZ₀, hxX₀⟩ := hneX
    let U₀ : pauliGroup ι := ⟨pauliOpUnitary x₀ 0, pauliOpUnitary_mem_pauliGroup x₀ 0⟩
    rw [le_stabilizerMinDist_iff ⟨U₀,
      (hnorm_iff U₀).mpr ⟨by simpa [U₀] using hxZ₀, by simp [U₀]⟩,
      by rw [hcoset_iff]; simp [U₀, hxX₀]⟩]
    intro U hnorm hnot
    obtain ⟨haZ, hbX⟩ := (hnorm_iff U).mp hnorm
    rw [hcoset_iff, not_and_or] at hnot
    rcases hnot with haX | hbZ
    · refine (min_le_left _ _).trans ((cssDistX_le haZ haX).trans ?_)
      rw [pauliWeight_def, pauliSymplecticWeight_def, hammingNorm]
      exact Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hi).2⟩
    · refine (min_le_right _ _).trans ((cssDistZ_le hbX hbZ).trans ?_)
      rw [pauliWeight_def, pauliSymplecticWeight_def, hammingNorm]
      exact Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hi).2⟩

end CSSDistance

/-! ### 4. Linear-Code CSS Pairs, Logical Dimension, and Distance Bounds -/

namespace LinearCSS

private lemma toAddSubgroup_ne_bot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} (hS : S ≠ ⊥) : S.toAddSubgroup ≠ ⊥ :=
  fun h ↦ hS (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp h x)

section CSSPair

section

variable {ι : Type*} [Fintype ι]

/-- An ordered pair `(C_X, C_Z)` of binary linear codes is a **CSS pair** when
`C_X.euclideanDual ≤ C_Z`. -/
@[expose]
def IsCSSPair (C_X C_Z : LinearCode (ZMod 2) ι) : Prop :=
  C_X.euclideanDual ≤ C_Z

/-- Definitional expansion of `PaperLib.QuantumCode.LinearCSS.IsCSSPair`. -/
theorem isCSSPair_def (C_X C_Z : LinearCode (ZMod 2) ι) :
    IsCSSPair C_X C_Z = (C_X.euclideanDual ≤ C_Z) :=
  rfl

/-- Characterization of `PaperLib.QuantumCode.LinearCSS.IsCSSPair` as dual inclusion
`C_X.euclideanDual ≤ C_Z`. -/
@[simp, grind =]
theorem isCSSPair_iff (C_X C_Z : LinearCode (ZMod 2) ι) :
    IsCSSPair C_X C_Z ↔ C_X.euclideanDual ≤ C_Z :=
  Iff.rfl

/-- The linear-code CSS pair condition is symmetric: `C_X.euclideanDual ≤ C_Z` implies
`C_Z.euclideanDual ≤ C_X`. -/
@[symm]
theorem isCSSPair_symm {C_X C_Z : LinearCode (ZMod 2) ι} (h : IsCSSPair C_X C_Z) :
    IsCSSPair C_Z C_X := by
  rw [isCSSPair_def] at h ⊢
  rw [← Submodule.euclideanDual_euclideanDual C_X]
  exact Submodule.euclideanDual_antitone h

/-- Symmetry equivalence for `PaperLib.QuantumCode.LinearCSS.IsCSSPair`. -/
theorem isCSSPair_comm (C_X C_Z : LinearCode (ZMod 2) ι) :
    IsCSSPair C_X C_Z ↔ IsCSSPair C_Z C_X :=
  ⟨isCSSPair_symm, isCSSPair_symm⟩

/-- A pair `(C_X, C_Z)` is a CSS pair if and only if `C_X.euclideanDual` and `C_Z.euclideanDual`
are pairwise orthogonal under the standard dot product. -/
theorem isCSSPair_iff_dotProduct (C_X C_Z : LinearCode (ZMod 2) ι) :
    IsCSSPair C_X C_Z ↔
      ∀ x ∈ C_X.euclideanDual, ∀ z ∈ C_Z.euclideanDual, x ⬝ᵥ z = 0 := by
  rw [isCSSPair_def]
  constructor
  · intro h x hx z hz
    exact (Submodule.mem_euclideanDual.mp hz) x (h hx)
  · intro h x hx
    have hx' : x ∈ C_Z.euclideanDual.euclideanDual :=
      Submodule.mem_euclideanDual.mpr fun z hz ↦ (dotProduct_comm z x).trans (h x hx z hz)
    exact (Submodule.euclideanDual_euclideanDual C_Z).symm ▸ hx'

end

/-- Two parity-check matrices `H_X` and `H_Z` define a CSS pair `(H_X.checkedBy, H_Z.checkedBy)`
if and only if `H_X * H_Zᵀ = 0`. -/
theorem isCSSPair_checkedBy_iff {ρ₁ ρ₂ ι : Type*} [Finite ρ₁] [Fintype ι]
    (H_X : Matrix ρ₁ ι (ZMod 2)) (H_Z : Matrix ρ₂ ι (ZMod 2)) :
    IsCSSPair H_X.checkedBy H_Z.checkedBy ↔ H_X * H_Zᵀ = 0 := by
  let _ := Fintype.ofFinite ρ₁
  rw [isCSSPair_def, Matrix.checkedBy_eq_euclideanDual_generatedBy,
    Submodule.euclideanDual_euclideanDual, Matrix.generatedBy_le_checkedBy_iff,
    ← Matrix.transpose_eq_zero, Matrix.transpose_mul, Matrix.transpose_transpose]

end CSSPair

section LogicalDim

section

variable {ι : Type*} [Fintype ι]

/-- The logical qubit dimension `dim C_Z + dim C_X - |ι|` of a binary CSS pair `(C_X, C_Z)`. -/
noncomputable def cssLogicalDim (C_X C_Z : LinearCode (ZMod 2) ι) : ℕ :=
  Module.finrank (ZMod 2) C_Z + Module.finrank (ZMod 2) C_X - Fintype.card ι

/-- Definitional expansion of `PaperLib.QuantumCode.LinearCSS.cssLogicalDim`. -/
theorem cssLogicalDim_def (C_X C_Z : LinearCode (ZMod 2) ι) :
    cssLogicalDim C_X C_Z =
      Module.finrank (ZMod 2) C_Z + Module.finrank (ZMod 2) C_X - Fintype.card ι := by
  rfl

/-- `PaperLib.QuantumCode.LinearCSS.cssLogicalDim` is symmetric in `C_X` and `C_Z`. -/
theorem cssLogicalDim_comm (C_X C_Z : LinearCode (ZMod 2) ι) :
    cssLogicalDim C_X C_Z = cssLogicalDim C_Z C_X := by
  rw [cssLogicalDim_def, cssLogicalDim_def, add_comm]

/-- For any CSS pair `(C_X, C_Z)`, the sum of code dimensions is at least the block length
`Fintype.card ι`. -/
theorem card_le_finrank_add_of_isCSSPair {C_X C_Z : LinearCode (ZMod 2) ι}
    (h : IsCSSPair C_X C_Z) :
    Fintype.card ι ≤ Module.finrank (ZMod 2) C_Z + Module.finrank (ZMod 2) C_X := by
  have hdual := Submodule.finrank_add_finrank_euclideanDual C_X
  have hmono := Submodule.finrank_mono h
  omega

/-- For a CSS pair `(C_X, C_Z)`, `cssLogicalDim C_X C_Z` equals the dimension of the quotient
`C_Z ⧸ C_X.euclideanDual.comap C_Z.subtype`. -/
theorem cssLogicalDim_eq_finrank_quotient {C_X C_Z : LinearCode (ZMod 2) ι}
    (h : IsCSSPair C_X C_Z) :
    cssLogicalDim C_X C_Z =
      Module.finrank (ZMod 2) (C_Z ⧸ C_X.euclideanDual.comap C_Z.subtype) := by
  have hq := (C_X.euclideanDual.comap C_Z.subtype).finrank_quotient_add_finrank
  have hmap : Module.finrank (ZMod 2) (C_X.euclideanDual.comap C_Z.subtype) =
      Module.finrank (ZMod 2) C_X.euclideanDual := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_of_le_right h]
  have hdual := Submodule.finrank_add_finrank_euclideanDual C_X
  rw [cssLogicalDim_def]
  omega

/-- Symmetrically, for a CSS pair `(C_X, C_Z)`, `cssLogicalDim C_X C_Z` equals the dimension of
`C_X ⧸ C_Z.euclideanDual.comap C_X.subtype`. -/
theorem cssLogicalDim_eq_finrank_quotient_symm {C_X C_Z : LinearCode (ZMod 2) ι}
    (h : IsCSSPair C_X C_Z) :
    cssLogicalDim C_X C_Z =
      Module.finrank (ZMod 2) (C_X ⧸ C_Z.euclideanDual.comap C_X.subtype) := by
  rw [cssLogicalDim_comm]
  exact cssLogicalDim_eq_finrank_quotient (isCSSPair_symm h)

end

/-- Rank formula `cssLogicalDim H_X.checkedBy H_Z.checkedBy = |ι| - rank H_X - rank H_Z` for
parity-check presentations. -/
theorem cssLogicalDim_checkedBy {ρ₁ ρ₂ ι : Type*} [Fintype ι]
    (H_X : Matrix ρ₁ ι (ZMod 2)) (H_Z : Matrix ρ₂ ι (ZMod 2)) :
    cssLogicalDim H_X.checkedBy H_Z.checkedBy =
      Fintype.card ι - H_X.rank - H_Z.rank := by
  rw [cssLogicalDim_def, Matrix.finrank_checkedBy, Matrix.finrank_checkedBy]
  have hrX : H_X.rank ≤ Fintype.card ι := H_X.rank_le_card_width
  have hrZ : H_Z.rank ≤ Fintype.card ι := H_Z.rank_le_card_width
  omega

end LogicalDim

section LogicalDist

variable {ι : Type*} [Fintype ι]

/-- The set of nontrivial CSS logical words
`(C_Z \ C_X.euclideanDual) ∪ (C_X \ C_Z.euclideanDual)`. -/
@[expose]
def cssLogicalWords (C_X C_Z : LinearCode (ZMod 2) ι) : Set (ι → ZMod 2) :=
  ((C_Z : Set (ι → ZMod 2)) \ (C_X.euclideanDual : Set (ι → ZMod 2))) ∪
    ((C_X : Set (ι → ZMod 2)) \ (C_Z.euclideanDual : Set (ι → ZMod 2)))

/-- Definitional expansion of `PaperLib.QuantumCode.LinearCSS.cssLogicalWords`. -/
theorem cssLogicalWords_def (C_X C_Z : LinearCode (ZMod 2) ι) :
    cssLogicalWords C_X C_Z =
      ((C_Z : Set (ι → ZMod 2)) \ (C_X.euclideanDual : Set (ι → ZMod 2))) ∪
        ((C_X : Set (ι → ZMod 2)) \ (C_Z.euclideanDual : Set (ι → ZMod 2))) :=
  rfl

/-- Membership characterization for `PaperLib.QuantumCode.LinearCSS.cssLogicalWords`. -/
@[simp, grind =]
theorem mem_cssLogicalWords_iff (C_X C_Z : LinearCode (ZMod 2) ι) (x : ι → ZMod 2) :
    x ∈ cssLogicalWords C_X C_Z ↔
      (x ∈ C_Z ∧ x ∉ C_X.euclideanDual) ∨ (x ∈ C_X ∧ x ∉ C_Z.euclideanDual) :=
  Iff.rfl

/-- `PaperLib.QuantumCode.LinearCSS.cssLogicalWords` is symmetric in `C_X` and `C_Z`. -/
theorem cssLogicalWords_comm (C_X C_Z : LinearCode (ZMod 2) ι) :
    cssLogicalWords C_X C_Z = cssLogicalWords C_Z C_X :=
  Set.union_comm _ _

/-- The zero word never belongs to `cssLogicalWords C_X C_Z`. -/
theorem zero_notMem_cssLogicalWords (C_X C_Z : LinearCode (ZMod 2) ι) :
    (0 : ι → ZMod 2) ∉ cssLogicalWords C_X C_Z := by
  simp

/-- Pairwise Hamming minimum distance of `cssLogicalWords C_X C_Z` via `Set.hammingMinDist`. -/
noncomputable def cssMinDist (C_X C_Z : LinearCode (ZMod 2) ι) : ℕ :=
  Set.hammingMinDist (cssLogicalWords C_X C_Z)

/-- Definitional expansion of `PaperLib.QuantumCode.LinearCSS.cssMinDist`. -/
theorem cssMinDist_def (C_X C_Z : LinearCode (ZMod 2) ι) :
    cssMinDist C_X C_Z = Set.hammingMinDist (cssLogicalWords C_X C_Z) := by
  rfl

/-- `PaperLib.QuantumCode.LinearCSS.cssMinDist` is symmetric in `C_X` and `C_Z`. -/
theorem cssMinDist_comm (C_X C_Z : LinearCode (ZMod 2) ι) :
    cssMinDist C_X C_Z = cssMinDist C_Z C_X := by
  rw [cssMinDist_def, cssMinDist_def, cssLogicalWords_comm]

/-- Minimum Hamming weight among words in `cssLogicalWords C_X C_Z`, matching the quantum CSS
minimum distance $\min(d_X, d_Z)$. -/
noncomputable def cssWeightMinDist (C_X C_Z : LinearCode (ZMod 2) ι) : ℕ :=
  sInf {d | ∃ w ∈ cssLogicalWords C_X C_Z, hammingNorm w = d}

/-- Definitional expansion of `PaperLib.QuantumCode.LinearCSS.cssWeightMinDist`. -/
theorem cssWeightMinDist_def (C_X C_Z : LinearCode (ZMod 2) ι) :
    cssWeightMinDist C_X C_Z = sInf {d | ∃ w ∈ cssLogicalWords C_X C_Z, hammingNorm w = d} := by
  rfl

/-- Every logical word in `cssLogicalWords C_X C_Z` has Hamming weight at least
`min (Set.hammingMinDist C_Z) (Set.hammingMinDist C_X)`. -/
theorem min_hammingMinDist_le_hammingNorm_of_mem {C_X C_Z : LinearCode (ZMod 2) ι}
    {w : ι → ZMod 2} (hw : w ∈ cssLogicalWords C_X C_Z) :
    min (Set.hammingMinDist (C_Z : Set (ι → ZMod 2)))
      (Set.hammingMinDist (C_X : Set (ι → ZMod 2))) ≤ hammingNorm w := by
  rcases (mem_cssLogicalWords_iff C_X C_Z w).mp hw with ⟨hwZ, hwXd⟩ | ⟨hwX, hwZd⟩
  · have hw0 : w ≠ 0 := fun h0 ↦ hwXd (h0 ▸ C_X.euclideanDual.zero_mem)
    exact (min_le_left _ _).trans (Set.hammingMinDist_le_hammingNorm C_Z.zero_mem hwZ hw0)
  · have hw0 : w ≠ 0 := fun h0 ↦ hwZd (h0 ▸ C_Z.euclideanDual.zero_mem)
    exact (min_le_right _ _).trans (Set.hammingMinDist_le_hammingNorm C_X.zero_mem hwX hw0)

/-- Whenever `cssLogicalWords C_X C_Z` is nonempty, the weight-based CSS minimum distance is bounded
below by `min (Set.hammingMinDist C_Z) (Set.hammingMinDist C_X)`. -/
theorem min_hammingMinDist_le_cssWeightMinDist {C_X C_Z : LinearCode (ZMod 2) ι}
    (hne : (cssLogicalWords C_X C_Z).Nonempty) :
    min (Set.hammingMinDist (C_Z : Set (ι → ZMod 2)))
      (Set.hammingMinDist (C_X : Set (ι → ZMod 2))) ≤ cssWeightMinDist C_X C_Z := by
  rw [cssWeightMinDist_def]
  obtain ⟨w₀, hw₀⟩ := hne
  refine le_csInf ⟨hammingNorm w₀, w₀, hw₀, rfl⟩ ?_
  rintro d ⟨w, hw, rfl⟩
  exact min_hammingMinDist_le_hammingNorm_of_mem hw

private lemma exists_mem_diff_dual_of_nonempty {C_X C_Z : LinearCode (ZMod 2) ι}
    (hne : (cssLogicalWords C_X C_Z).Nonempty) :
    ∃ w ∈ C_Z, w ∉ C_X.euclideanDual := by
  obtain ⟨u, hu⟩ := hne
  rcases (mem_cssLogicalWords_iff C_X C_Z u).mp hu with ⟨huZ, huXd⟩ | ⟨huX, huZd⟩
  · exact ⟨u, huZ, huXd⟩
  · by_contra hno
    push Not at hno
    have hle : C_Z ≤ C_X.euclideanDual := fun v hv ↦ hno v hv
    have hle' : C_X ≤ C_Z.euclideanDual := by
      rw [← Submodule.euclideanDual_euclideanDual C_X]
      exact Submodule.euclideanDual_antitone hle
    exact huZd (hle' huX)

private lemma diff_dual_nontrivial {C_X C_Z : LinearCode (ZMod 2) ι}
    (hCSS : IsCSSPair C_X C_Z) (hne : (cssLogicalWords C_X C_Z).Nonempty)
    (hdual : C_X.euclideanDual ≠ ⊥) :
    ((C_Z : Set (ι → ZMod 2)) \ (C_X.euclideanDual : Set (ι → ZMod 2))).Nontrivial := by
  obtain ⟨w, hwZ, hwXd⟩ := exists_mem_diff_dual_of_nonempty hne
  obtain ⟨z, hzXd, hz0⟩ := (Submodule.ne_bot_iff C_X.euclideanDual).mp hdual
  have hwzZ : w + z ∈ C_Z := C_Z.add_mem hwZ (hCSS hzXd)
  have hwzXd : w + z ∉ C_X.euclideanDual := fun hmem ↦
    hwXd (by simpa using C_X.euclideanDual.sub_mem hmem hzXd)
  have hne_wz : w ≠ w + z := fun heq ↦ hz0 (by simpa using heq.symm)
  exact ⟨w, ⟨hwZ, hwXd⟩, w + z, ⟨hwzZ, hwzXd⟩, hne_wz⟩

/-- Under `IsCSSPair C_X C_Z`, `(cssLogicalWords C_X C_Z).Nonempty`, and
`C_X.euclideanDual ≠ ⊥`, `cssLogicalWords C_X C_Z` contains at least two distinct words. -/
theorem cssLogicalWords_nontrivial {C_X C_Z : LinearCode (ZMod 2) ι}
    (hCSS : IsCSSPair C_X C_Z) (hne : (cssLogicalWords C_X C_Z).Nonempty)
    (hdual : C_X.euclideanDual ≠ ⊥) :
    (cssLogicalWords C_X C_Z).Nontrivial :=
  (diff_dual_nontrivial hCSS hne hdual).mono Set.subset_union_left

/-- For a symmetric CSS code `C` with `IsCSSPair C C`, `(cssLogicalWords C C).Nonempty`, and
`C.euclideanDual ≠ ⊥`, the classical minimum distance `Set.hammingMinDist C` bounds
`cssMinDist C C` from below. -/
theorem min_hammingMinDist_le_cssMinDist_self {C : LinearCode (ZMod 2) ι}
    (hCSS : IsCSSPair C C) (hne : (cssLogicalWords C C).Nonempty)
    (hdual : C.euclideanDual ≠ ⊥) :
    Set.hammingMinDist (C : Set (ι → ZMod 2)) ≤ cssMinDist C C := by
  rw [cssMinDist_def]
  apply Set.hammingMinDist_le_of_subset (cssLogicalWords_nontrivial hCSS hne hdual)
  intro x hx
  rcases (mem_cssLogicalWords_iff C C x).mp hx with ⟨hxC, _⟩ | ⟨hxC, _⟩ <;> exact hxC

/-- For a general CSS pair `(C_X, C_Z)`, the minimum of `Set.hammingMinDist C_Z` and
`Set.hammingMinDist C_X` bounds the minimum of the pairwise distances on the two individual
logical sectors `C_Z \ C_X.euclideanDual` and `C_X \ C_Z.euclideanDual`. -/
theorem min_hammingMinDist_le_min_logicalParts {C_X C_Z : LinearCode (ZMod 2) ι}
    (hCSS : IsCSSPair C_X C_Z) (hne : (cssLogicalWords C_X C_Z).Nonempty)
    (hX : C_X.euclideanDual ≠ ⊥) (hZ : C_Z.euclideanDual ≠ ⊥) :
    min (Set.hammingMinDist (C_Z : Set (ι → ZMod 2)))
      (Set.hammingMinDist (C_X : Set (ι → ZMod 2))) ≤
      min (Set.hammingMinDist ((C_Z : Set (ι → ZMod 2)) \ (C_X.euclideanDual : Set (ι → ZMod 2))))
        (Set.hammingMinDist
          ((C_X : Set (ι → ZMod 2)) \ (C_Z.euclideanDual : Set (ι → ZMod 2)))) := by
  have hntZ := diff_dual_nontrivial hCSS hne hX
  have hntX := diff_dual_nontrivial (isCSSPair_symm hCSS) (cssLogicalWords_comm C_X C_Z ▸ hne) hZ
  exact min_le_min
    (Set.hammingMinDist_le_of_subset hntZ Set.sdiff_subset)
    (Set.hammingMinDist_le_of_subset hntX Set.sdiff_subset)

/-- Under `IsCSSPair C_X C_Z`, `(cssLogicalWords C_X C_Z).Nonempty`, and
`C_X.euclideanDual ≠ ⊥`, `cssMinDist C_X C_Z` is bounded above by the minimum distance of the
dual code `C_X.euclideanDual`. -/
theorem cssMinDist_le_hammingMinDist_euclideanDual {C_X C_Z : LinearCode (ZMod 2) ι}
    (hCSS : IsCSSPair C_X C_Z) (hne : (cssLogicalWords C_X C_Z).Nonempty)
    (hdual : C_X.euclideanDual ≠ ⊥) :
    cssMinDist C_X C_Z ≤ Set.hammingMinDist (C_X.euclideanDual : Set (ι → ZMod 2)) := by
  obtain ⟨w, hwZ, hwXd⟩ := exists_mem_diff_dual_of_nonempty hne
  obtain ⟨z, hzXd, hz0, hznorm⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (toAddSubgroup_ne_bot hdual)
  have hznorm' :
      hammingNorm z = Set.hammingMinDist (C_X.euclideanDual : Set (ι → ZMod 2)) := hznorm
  have hw_mem : w ∈ cssLogicalWords C_X C_Z :=
    (mem_cssLogicalWords_iff C_X C_Z w).mpr (Or.inl ⟨hwZ, hwXd⟩)
  have hwzZ : w + z ∈ C_Z := C_Z.add_mem hwZ (hCSS hzXd)
  have hwzXd : w + z ∉ C_X.euclideanDual := fun hmem ↦
    hwXd (by simpa using C_X.euclideanDual.sub_mem hmem hzXd)
  have hwz_mem : w + z ∈ cssLogicalWords C_X C_Z :=
    (mem_cssLogicalWords_iff C_X C_Z (w + z)).mpr (Or.inl ⟨hwzZ, hwzXd⟩)
  have hne_wz : w ≠ w + z := fun heq ↦ hz0 (by simpa using heq.symm)
  rw [cssMinDist_def, ← hznorm']
  refine (Set.hammingMinDist_le hw_mem hwz_mem hne_wz).trans_eq ?_
  rw [hammingDist_eq_hammingNorm]
  have hsub : -w + (w + z) = z := by
    ext i
    simp [CharTwo.add_cancel_left]
  rw [hsub]

private lemma sub_mem_dual_of_finrank_quotient_eq_one {C : LinearCode (ZMod 2) ι}
    (hqdim : Module.finrank (ZMod 2) (C ⧸ C.euclideanDual.comap C.subtype) = 1)
    {u v : ι → ZMod 2} (huC : u ∈ C) (hud : u ∉ C.euclideanDual)
    (hvC : v ∈ C) (hvd : v ∉ C.euclideanDual) :
    u - v ∈ C.euclideanDual := by
  let Q := C ⧸ C.euclideanDual.comap C.subtype
  let qu : Q := Submodule.Quotient.mk ⟨u, huC⟩
  let qv : Q := Submodule.Quotient.mk ⟨v, hvC⟩
  have hqu0 : qu ≠ 0 := fun h0 ↦
    hud (Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp h0))
  have hqv0 : qv ≠ 0 := fun h0 ↦
    hvd (Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp h0))
  have hspan : Submodule.span (ZMod 2) {qu} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hle : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {qu}) ≤
        Module.finrank (ZMod 2) Q := Submodule.finrank_le _
    have hqdim' : Module.finrank (ZMod 2) Q = 1 := hqdim
    have hne_bot : Submodule.span (ZMod 2) {qu} ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨qu, Submodule.subset_span rfl, hqu0⟩
    have hpos : 0 < Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {qu}) :=
      Nat.pos_of_ne_zero fun h0 ↦ hne_bot (Submodule.finrank_eq_zero.mp h0)
    omega
  have hqv_mem : qv ∈ Submodule.span (ZMod 2) {qu} := hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hqv_mem
  have hc1 : c = 1 := by
    rcases zmod2_cases c with rfl | rfl
    · exfalso; exact hqv0 (by rw [← hc, zero_smul])
    · rfl
  have hqeq : qu = qv := by rw [← hc, hc1, one_smul]
  have hdiff0 : (Submodule.Quotient.mk ⟨u - v, C.sub_mem huC hvC⟩ : Q) = 0 := by
    change qu - qv = 0
    exact sub_eq_zero.mpr hqeq
  exact Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp hdiff0)

/-- For a symmetric CSS code `C` of logical dimension `1` with `C.euclideanDual ≠ ⊥`,
`cssMinDist C C` equals `Set.hammingMinDist C.euclideanDual`. -/
theorem cssMinDist_eq_hammingMinDist_euclideanDual_of_dim_one {C : LinearCode (ZMod 2) ι}
    (hCSS : IsCSSPair C C) (hdim : cssLogicalDim C C = 1) (hdual : C.euclideanDual ≠ ⊥) :
    cssMinDist C C = Set.hammingMinDist (C.euclideanDual : Set (ι → ZMod 2)) := by
  have hqdim : Module.finrank (ZMod 2) (C ⧸ C.euclideanDual.comap C.subtype) = 1 :=
    (cssLogicalDim_eq_finrank_quotient hCSS).symm.trans hdim
  have hntQ : Nontrivial (C ⧸ C.euclideanDual.comap C.subtype) :=
    Module.nontrivial_of_finrank_pos (hqdim ▸ Nat.one_pos)
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : C ⧸ C.euclideanDual.comap C.subtype)
  obtain ⟨⟨w₀, hw₀C⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
  have hw₀d : w₀ ∉ C.euclideanDual := fun hmem ↦
    hq₀ ((Submodule.Quotient.mk_eq_zero _).mpr hmem)
  have hne : (cssLogicalWords C C).Nonempty :=
    ⟨w₀, (mem_cssLogicalWords_iff C C w₀).mpr (Or.inl ⟨hw₀C, hw₀d⟩)⟩
  refine le_antisymm (cssMinDist_le_hammingMinDist_euclideanDual hCSS hne hdual) ?_
  rw [cssMinDist_def, Set.le_hammingMinDist_iff (cssLogicalWords_nontrivial hCSS hne hdual)]
  intro u hu v hv huv
  have huC : u ∈ C := by
    rcases (mem_cssLogicalWords_iff C C u).mp hu with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have hud : u ∉ C.euclideanDual := by
    rcases (mem_cssLogicalWords_iff C C u).mp hu with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  have hvC : v ∈ C := by
    rcases (mem_cssLogicalWords_iff C C v).mp hv with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have hvd : v ∉ C.euclideanDual := by
    rcases (mem_cssLogicalWords_iff C C v).mp hv with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  have hsub_dual : -u + v ∈ C.euclideanDual := by
    convert C.euclideanDual.neg_mem
      (sub_mem_dual_of_finrank_quotient_eq_one hqdim huC hud hvC hvd) using 1
    ext i
    simp [sub_eq_add_neg, add_comm]
  rw [hammingDist_eq_hammingNorm]
  exact Set.hammingMinDist_le_hammingNorm C.euclideanDual.zero_mem hsub_dual
    (by rw [neg_add_eq_sub]; exact sub_ne_zero.mpr huv.symm)

/-- Counterexample showing that `min (hammingMinDist C_Z) (hammingMinDist C_X) ≤ cssMinDist C_X C_Z`
does not hold in general for pairwise `Set.hammingMinDist` on `cssLogicalWords C_X C_Z`, even when
`IsCSSPair C_X C_Z`, `(cssLogicalWords C_X C_Z).Nonempty`, `C_X.euclideanDual ≠ ⊥`, and
`C_Z.euclideanDual ≠ ⊥` all hold. -/
theorem not_min_hammingMinDist_le_cssMinDist :
    ¬ ∀ {ι : Type} [Fintype ι] (C_X C_Z : LinearCode (ZMod 2) ι),
      IsCSSPair C_X C_Z → (cssLogicalWords C_X C_Z).Nonempty → C_X.euclideanDual ≠ ⊥ →
        min (Set.hammingMinDist (C_Z : Set (ι → ZMod 2)))
          (Set.hammingMinDist (C_X : Set (ι → ZMod 2))) ≤ cssMinDist C_X C_Z := by
  intro hfor
  let v₁ : Fin 6 → ZMod 2 := ![1, 0, 0, 1, 1, 0]
  let v₂ : Fin 6 → ZMod 2 := ![0, 1, 1, 0, 0, 1]
  let v₃ : Fin 6 → ZMod 2 := ![1, 1, 1, 0, 0, 0]
  let v₄ : Fin 6 → ZMod 2 := ![0, 1, 0, 1, 0, 0]
  let H_X : Matrix (Fin 2) (Fin 6) (ZMod 2) := Matrix.of ![v₁, v₂]
  let C_X : LinearCode (ZMod 2) (Fin 6) := H_X.checkedBy
  let C_Z : LinearCode (ZMod 2) (Fin 6) := Submodule.span (ZMod 2) {v₁, v₂, v₃, v₄}
  have hdual_eq : C_X.euclideanDual = H_X.generatedBy := by
    dsimp [C_X]
    rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
  have hv₁_mem : v₁ ∈ C_X.euclideanDual := by
    rw [hdual_eq]
    exact H_X.row_mem_generatedBy 0
  have hCSS : IsCSSPair C_X C_Z := by
    rw [isCSSPair_def, hdual_eq, Matrix.generatedBy_le_iff]
    intro r
    fin_cases r
    · exact Submodule.subset_span (by simp [H_X, v₁])
    · exact Submodule.subset_span (by simp [H_X, v₂])
  have hv₃_not_dual : v₃ ∉ C_X.euclideanDual := by
    rw [hdual_eq, Matrix.mem_generatedBy_iff]
    decide
  have hv₃_mem : v₃ ∈ cssLogicalWords C_X C_Z :=
    (mem_cssLogicalWords_iff C_X C_Z v₃).mpr
      (Or.inl ⟨Submodule.subset_span (by simp [v₃]), hv₃_not_dual⟩)
  have hne : (cssLogicalWords C_X C_Z).Nonempty := ⟨v₃, hv₃_mem⟩
  have hdual_ne : C_X.euclideanDual ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hv₁_mem
    exact (by decide : v₁ ≠ 0) hv₁_mem
  have hbound := hfor C_X C_Z hCSS hne hdual_ne
  let w : Fin 6 → ZMod 2 := ![0, 1, 1, 0, 0, 0]
  have hw_in_X : w ∈ C_X := by
    dsimp [C_X]
    rw [Matrix.mem_checkedBy_iff]
    decide
  have hw_not_Zdual : w ∉ C_Z.euclideanDual := by
    intro hmem
    have hv₄Z : v₄ ∈ C_Z := Submodule.subset_span (by simp [v₄])
    have hdot := (Submodule.mem_euclideanDual.mp hmem) v₄ hv₄Z
    exact (by decide : v₄ ⬝ᵥ w ≠ 0) hdot
  have hw_mem : w ∈ cssLogicalWords C_X C_Z :=
    (mem_cssLogicalWords_iff C_X C_Z w).mpr (Or.inr ⟨hw_in_X, hw_not_Zdual⟩)
  have hcss_le : cssMinDist C_X C_Z ≤ 1 := by
    rw [cssMinDist_def]
    exact (Set.hammingMinDist_le hv₃_mem hw_mem (by decide)).trans_eq (by decide)
  have hX_ne : C_X ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hw_in_X
    exact (by decide : w ≠ 0) hw_in_X
  have hZ_ne : C_Z ≠ ⊥ := by
    intro hbot
    have hv₃Z : v₃ ∈ C_Z := Submodule.subset_span (by simp [v₃])
    rw [hbot, Submodule.mem_bot] at hv₃Z
    exact (by decide : v₃ ≠ 0) hv₃Z
  have hwtX : ∀ x : Fin 6 → ZMod 2, H_X *ᵥ x = 0 → x ≠ 0 → 2 ≤ hammingNorm x := by
    decide
  have hdX : 2 ≤ Set.hammingMinDist (C_X : Set (Fin 6 → ZMod 2)) := by
    change 2 ≤ Set.hammingMinDist (C_X.toAddSubgroup : Set (Fin 6 → ZMod 2))
    rw [Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot hX_ne)]
    intro x hx hx0
    exact hwtX x ((Matrix.mem_checkedBy_iff (H := H_X) (x := x)).mp hx) hx0
  let H_Z : Matrix (Fin 2) (Fin 6) (ZMod 2) :=
    Matrix.of ![![1, 0, 1, 0, 1, 1], ![0, 1, 1, 1, 1, 0]]
  have hZ_le_checked : C_Z ≤ H_Z.checkedBy := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      rw [SetLike.mem_coe, Matrix.mem_checkedBy_iff] <;> decide
  have hwtZ : ∀ x : Fin 6 → ZMod 2, H_Z *ᵥ x = 0 → x ≠ 0 → 2 ≤ hammingNorm x := by
    decide
  have hdZ : 2 ≤ Set.hammingMinDist (C_Z : Set (Fin 6 → ZMod 2)) := by
    change 2 ≤ Set.hammingMinDist (C_Z.toAddSubgroup : Set (Fin 6 → ZMod 2))
    rw [Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot hZ_ne)]
    intro x hx hx0
    exact hwtZ x ((Matrix.mem_checkedBy_iff (H := H_Z) (x := x)).mp (hZ_le_checked hx)) hx0
  have hmin2 : 2 ≤ min (Set.hammingMinDist (C_Z : Set (Fin 6 → ZMod 2)))
      (Set.hammingMinDist (C_X : Set (Fin 6 → ZMod 2))) := le_min hdZ hdX
  omega

/-- Counterexample showing that
`min (hammingMinDist C_Z.euclideanDual) (hammingMinDist C_X.euclideanDual) ≤ cssMinDist C_X C_Z`
also does not hold in general (even for the `[[4, 2, 2]]` CSS code, where the dual codes have
minimum distance `4` while `cssMinDist` is `2`). -/
theorem not_min_hammingMinDist_dual_le_cssMinDist :
    ¬ ∀ {ι : Type} [Fintype ι] (C_X C_Z : LinearCode (ZMod 2) ι),
      IsCSSPair C_X C_Z → (cssLogicalWords C_X C_Z).Nonempty → C_X.euclideanDual ≠ ⊥ →
        min (Set.hammingMinDist (C_Z.euclideanDual : Set (ι → ZMod 2)))
          (Set.hammingMinDist (C_X.euclideanDual : Set (ι → ZMod 2))) ≤ cssMinDist C_X C_Z := by
  intro hfor
  let H : Matrix (Fin 1) (Fin 4) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  let C : LinearCode (ZMod 2) (Fin 4) := H.checkedBy
  have hCSS : IsCSSPair C C := by
    dsimp [C]
    rw [isCSSPair_checkedBy_iff]
    decide
  let w₁ : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
  let w₂ : Fin 4 → ZMod 2 := ![1, 0, 1, 0]
  have hdual_eq : C.euclideanDual = H.generatedBy := by
    dsimp [C]
    rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
  have hw₁_not_dual : w₁ ∉ C.euclideanDual := by
    rw [hdual_eq, Matrix.mem_generatedBy_iff]
    decide
  have hw₂_not_dual : w₂ ∉ C.euclideanDual := by
    rw [hdual_eq, Matrix.mem_generatedBy_iff]
    decide
  have hw₁_mem : w₁ ∈ cssLogicalWords C C :=
    (mem_cssLogicalWords_iff C C w₁).mpr
      (Or.inl ⟨(Matrix.mem_checkedBy_iff (H := H) (x := w₁)).mpr (by decide), hw₁_not_dual⟩)
  have hw₂_mem : w₂ ∈ cssLogicalWords C C :=
    (mem_cssLogicalWords_iff C C w₂).mpr
      (Or.inl ⟨(Matrix.mem_checkedBy_iff (H := H) (x := w₂)).mpr (by decide), hw₂_not_dual⟩)
  have hdual_ne : C.euclideanDual ≠ ⊥ := by
    intro hbot
    have hmem : (fun _ : Fin 4 ↦ (1 : ZMod 2)) ∈ C.euclideanDual := by
      rw [hdual_eq]
      exact H.row_mem_generatedBy 0
    rw [hbot, Submodule.mem_bot] at hmem
    exact (by decide : (fun _ : Fin 4 ↦ (1 : ZMod 2)) ≠ 0) hmem
  have hbound := hfor C C hCSS ⟨w₁, hw₁_mem⟩ hdual_ne
  have hcss_le : cssMinDist C C ≤ 2 := by
    rw [cssMinDist_def]
    exact (Set.hammingMinDist_le hw₁_mem hw₂_mem (by decide)).trans_eq (by decide)
  have hwt_dual : ∀ a : Fin 1 → ZMod 2, a ᵥ* H ≠ 0 → 4 ≤ hammingNorm (a ᵥ* H) := by
    decide
  have hd_dual : 4 ≤ Set.hammingMinDist (C.euclideanDual : Set (Fin 4 → ZMod 2)) := by
    change 4 ≤ Set.hammingMinDist (C.euclideanDual.toAddSubgroup : Set (Fin 4 → ZMod 2))
    rw [Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot hdual_ne)]
    intro x hx hx0
    change x ∈ C.euclideanDual at hx
    rw [hdual_eq, Matrix.mem_generatedBy_iff] at hx
    obtain ⟨a, rfl⟩ := hx
    exact hwt_dual a hx0
  have hmin4 : 4 ≤ min (Set.hammingMinDist (C.euclideanDual : Set (Fin 4 → ZMod 2)))
      (Set.hammingMinDist (C.euclideanDual : Set (Fin 4 → ZMod 2))) := le_min hd_dual hd_dual
  omega

end LogicalDist

end LinearCSS

/-! ### 5. Bridge Between Matrix and Linear-Code CSS Presentations -/

section Bridge

/-- Equivalence between the linear-code CSS condition on `(HX.checkedBy, HZ.checkedBy)` and the
matrix CSS condition `IsCSSPair HX HZ`. -/
theorem isCSSPair_checkedBy_iff_isCSSPair {rX rZ ι : Type*} [Finite rX] [Fintype ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    LinearCSS.IsCSSPair HX.checkedBy HZ.checkedBy ↔ IsCSSPair HX HZ :=
  (LinearCSS.isCSSPair_checkedBy_iff HX HZ).trans isCSSPair_iff.symm

/-- The stabilizer codespace dimension `2 ^ k` of `cssStabilizerSubgroup HX HZ` coincides with
`2 ^ LinearCSS.cssLogicalDim HX.checkedBy HZ.checkedBy`. -/
theorem finrank_stabilizerCodespace_cssStabilizerSubgroup_eq_two_pow_cssLogicalDim
    {rX rZ ι : Type*} [Finite rX] [Finite rZ] [Fintype ι] [DecidableEq ι]
    {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)} (hcss : IsCSSPair HX HZ) :
    Module.finrank ℂ (stabilizerCodespace (cssStabilizerSubgroup HX HZ)) =
      2 ^ LinearCSS.cssLogicalDim HX.checkedBy HZ.checkedBy := by
  rw [finrank_stabilizerCodespace_cssStabilizerSubgroup hcss,
    LinearCSS.cssLogicalDim_def, add_comm]

private lemma cssLogicalWords_checkedBy {rX rZ ι : Type*} [Fintype rX] [Fintype rZ] [Fintype ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    LinearCSS.cssLogicalWords HX.checkedBy HZ.checkedBy =
      {x : ι → ZMod 2 | x ∈ HZ.checkedBy ∧ x ∉ HX.generatedBy} ∪
        {z : ι → ZMod 2 | z ∈ HX.checkedBy ∧ z ∉ HZ.generatedBy} := by
  have hdualX : HX.checkedBy.euclideanDual = HX.generatedBy := by
    rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
  have hdualZ : HZ.checkedBy.euclideanDual = HZ.generatedBy := by
    rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
  ext w
  simp only [LinearCSS.mem_cssLogicalWords_iff, Set.mem_union, Set.mem_ofPred_eq, hdualX, hdualZ]

/-- For any CSS matrix pair `(HX, HZ)`, the weight-based CSS minimum distance
`LinearCSS.cssWeightMinDist HX.checkedBy HZ.checkedBy` coincides with `cssMinDist HX HZ`. -/
theorem cssWeightMinDist_checkedBy_eq_cssMinDist {rX rZ ι : Type*}
    [Fintype rX] [Fintype rZ] [Fintype ι]
    {HX : Matrix rX ι (ZMod 2)} {HZ : Matrix rZ ι (ZMod 2)} (hcss : IsCSSPair HX HZ) :
    LinearCSS.cssWeightMinDist HX.checkedBy HZ.checkedBy = cssMinDist HX HZ := by
  let DX : Set ℕ :=
    {d : ℕ | ∃ x : ι → ZMod 2, x ∈ HZ.checkedBy ∧ x ∉ HX.generatedBy ∧ hammingNorm x = d}
  let DZ : Set ℕ :=
    {d : ℕ | ∃ z : ι → ZMod 2, z ∈ HX.checkedBy ∧ z ∉ HZ.generatedBy ∧ hammingNorm z = d}
  have hset : {d : ℕ | ∃ w ∈ LinearCSS.cssLogicalWords HX.checkedBy HZ.checkedBy,
      hammingNorm w = d} = DX ∪ DZ := by
    ext d
    simp only [cssLogicalWords_checkedBy, Set.mem_ofPred_eq, Set.mem_union, DX, DZ]
    constructor
    · rintro ⟨w, ⟨hwZ, hwX⟩ | ⟨hwX, hwZ⟩, rfl⟩
      · exact Or.inl ⟨w, hwZ, hwX, rfl⟩
      · exact Or.inr ⟨w, hwX, hwZ, rfl⟩
    · rintro (⟨x, hxZ, hxX, rfl⟩ | ⟨z, hzX, hzZ, rfl⟩)
      · exact ⟨x, Or.inl ⟨hxZ, hxX⟩, rfl⟩
      · exact ⟨z, Or.inr ⟨hzX, hzZ⟩, rfl⟩
  have hrX : Module.finrank (ZMod 2) HX.checkedBy +
      Module.finrank (ZMod 2) HX.generatedBy = Fintype.card ι := by
    rw [Matrix.finrank_checkedBy, Matrix.finrank_generatedBy]
    have hle := Matrix.rank_le_card_width HX
    omega
  have hrZ : Module.finrank (ZMod 2) HZ.checkedBy +
      Module.finrank (ZMod 2) HZ.generatedBy = Fintype.card ι := by
    rw [Matrix.finrank_checkedBy, Matrix.finrank_generatedBy]
    have hle := Matrix.rank_le_card_width HZ
    omega
  have hne_iff : DX.Nonempty ↔ DZ.Nonempty := by
    constructor
    · rintro ⟨_, x, hxZ, hxX, rfl⟩
      have hlt : HX.generatedBy < HZ.checkedBy :=
        lt_of_le_of_ne hcss.symm.generatedBy_le_checkedBy fun heq ↦ hxX (heq ▸ hxZ)
      have hflt := Submodule.finrank_lt_finrank_of_lt hlt
      have hflt' : Module.finrank (ZMod 2) HZ.generatedBy <
          Module.finrank (ZMod 2) HX.checkedBy := by omega
      by_contra hDZ
      have hle : HX.checkedBy ≤ HZ.generatedBy := fun z hzX ↦ by
        by_contra hzZ
        exact hDZ ⟨hammingNorm z, z, hzX, hzZ, rfl⟩
      have hfle := Submodule.finrank_mono hle
      omega
    · rintro ⟨_, z, hzX, hzZ, rfl⟩
      have hlt : HZ.generatedBy < HX.checkedBy :=
        lt_of_le_of_ne hcss.generatedBy_le_checkedBy fun heq ↦ hzZ (heq ▸ hzX)
      have hflt := Submodule.finrank_lt_finrank_of_lt hlt
      have hflt' : Module.finrank (ZMod 2) HX.generatedBy <
          Module.finrank (ZMod 2) HZ.checkedBy := by omega
      by_contra hDX
      have hle : HZ.checkedBy ≤ HX.generatedBy := fun x hxZ ↦ by
        by_contra hxX
        exact hDX ⟨hammingNorm x, x, hxZ, hxX, rfl⟩
      have hfle := Submodule.finrank_mono hle
      omega
  rw [LinearCSS.cssWeightMinDist_def, hset, cssMinDist_def, cssDistX_def, cssDistZ_def]
  change sInf (DX ∪ DZ) = min (sInf DX) (sInf DZ)
  by_cases hDX : DX.Nonempty
  · have hDZ : DZ.Nonempty := hne_iff.mp hDX
    apply le_antisymm
    · refine le_min (csInf_le_csInf (OrderBot.bddBelow _) hDX Set.subset_union_left)
        (csInf_le_csInf (OrderBot.bddBelow _) hDZ Set.subset_union_right)
    · refine le_csInf (hDX.mono Set.subset_union_left) ?_
      rintro d (hd | hd)
      · exact (min_le_left _ _).trans (Nat.sInf_le hd)
      · exact (min_le_right _ _).trans (Nat.sInf_le hd)
  · have hDZ : ¬ DZ.Nonempty := fun h ↦ hDX (hne_iff.mpr h)
    rw [Set.not_nonempty_iff_eq_empty] at hDX hDZ
    simp [hDX, hDZ]

end Bridge

end PaperLib.QuantumCode
