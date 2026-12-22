module

public import PaperLib.InformationTheory.Coding.LCD
public import PaperLib.InformationTheory.Coding.SingletonBound
public import TauCeti.InformationTheory.Coding.Duality

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic

/-!
# Euclidean Hulls of Linear Codes, Pure LCD Codes, and CSS Entanglement-Assisted Quantum Codes

The *Euclidean hull* of a linear code `C ≤ (ι → R)` on a finite coordinate set `ι` is the
intersection `C.euclideanHull = C ⊓ C.euclideanDual` of `C` with its Euclidean dual, and its
*hull dimension* `C.hullDim` is `Module.finrank R C.euclideanHull`. Introduced by Assmus and Key
(1990) and developed systematically by Sendrier (1997) and Guenda, Jitman, and Gulliver (2018),
the hull interpolates between linear complementary dual (LCD) codes (`C.hullDim = 0`) and
self-orthogonal codes (`C.hullDim = Module.finrank K C`), governs the complexity of code-equivalence
and automorphism-group algorithms, and determines the entanglement consumption and logical qubit
dimension of Calderbank–Shor–Steane (CSS) entanglement-assisted quantum error-correcting codes
(EAQECCs; Brun, Devetak, and Hsieh 2006).

While dimension and minimum Hamming distance are invariant under arbitrary monomial transformations
`TauCeti.monomialEquiv u e`, the Euclidean dual and the hull dimension depend on the coordinate
scaling `u : ι → Rˣ` whenever the units of `R` do not all square to `1`. Carlet, Mesnager, Tang,
Qi, and Pellikaan (2018) proved that over any finite field of cardinality `q > 3`, every linear
code is monomially equivalent to an LCD code. At the opposite extreme, Maouche (2023) studied codes
that remain LCD under *every* monomial transformation (*pure LCD codes*, `Submodule.IsPureLCD`) and
conjectured that over even-characteristic fields of cardinality `2^t` (`t > 1`), no `[n, k, d ≥ 2]`
linear code with `1 ≤ k < n` is pure LCD.

This module develops:
1. **Euclidean hull and hull dimension** (`Submodule.euclideanHull`, `Submodule.hullDim`):
   lattice API, duality invariance `C.euclideanDual.euclideanHull = C.euclideanHull` and
   `C.euclideanDual.hullDim = C.hullDim`, dimension bounds, and exact hull characterizations of
   `Submodule.IsLCD`, `Submodule.IsSelfOrthogonal`, and `Submodule.IsSelfDual`.
2. **Guenda–Jitman–Gulliver Gram-matrix rank formula**: for any matrix `G : Matrix κ ι F` with
   linearly independent rows, encoding restricts to a linear equivalence
   `Matrix.kerVecMulLinearMulTransposeEquivEuclideanHull` between
   `LinearMap.ker (G * Gᵀ).vecMulLinear` and `G.generatedBy.euclideanHull`, yielding
   `(G * Gᵀ).rank + G.generatedBy.hullDim = Fintype.card κ = Module.finrank F G.generatedBy`,
   generator and parity-check Gram-rank formulas for linear codes, and invariance of
   `(G * Gᵀ).rank` and `(H * Hᵀ).rank` across all full-row-rank presentations.
3. **Unit coordinate scaling, coordinate permutation invariance, and pure LCD codes**
   (`Submodule.unitDiagScale`, `Submodule.IsPureLCD`): action on generator matrices via right
   multiplication by `Matrix.diagonal`, invariance of `euclideanHull`, `hullDim`, and `IsLCD` under
   coordinate relabellings (`LinearEquiv.funCongrLeft`, `TauCeti.IsPermutationEquivalent`,
   `TauCeti.reindex`), factorization of `TauCeti.monomialEquiv u e` into diagonal scaling followed
   by relabelling, monomial invariance of `hullDim` and equivalence of `IsPureLCD` with `IsLCD`
   whenever all units square to `1` (specialized to `ZMod 2` and `ZMod 3`), the open conjecture
   predicates `Submodule.EvenCharNoPureLCDConjectureFor` and
   `Submodule.EvenCharNoPureLCDConjecture` (Maouche 2023, Conjecture 4.1), and an unconditional
   proof of the `k = 1` case over every characteristic-`2` field with more than two elements.
4. **Symplectic phase space and CSS entanglement-assisted quantum error-correcting codes**
   (`TauCeti.symplecticPairing`, `TauCeti.symplecticForm`, `TauCeti.symplecticWeight`,
   `TauCeti.symplecticDual`, `TauCeti.symplecticHull`, `TauCeti.IsSymplecticSelfOrthogonal`,
   `TauCeti.IsSymplecticSelfDual`, `TauCeti.symplecticMinDist`, `TauCeti.eaqeccEbits`,
   `TauCeti.eaqeccLogicalDim`, `TauCeti.eaqeccMinDist`, `TauCeti.IsEAQECCMDS`,
   `TauCeti.cssEAQECC`): alternating nondegenerate symplectic bilinear form on
   `(ι → F) × (ι → F)`, symplectic weight bounds, minimum distance, exact product formulas for
   `symplecticDual` and `symplecticHull`, the CSS EAQECC parameter formulas
   `k_Q = k - hullDim C`, `c = n - k - hullDim C`, `d_Q = d(C)`, and equivalence of the quantum
   MDS condition `IsEAQECCMDS (cssEAQECC C)` with classical `IsMDS C`.

## Main declarations

* `Submodule.euclideanHull`, `Submodule.euclideanHull_def`, `Submodule.mem_euclideanHull`,
  `Submodule.euclideanHull_le_self`, `Submodule.euclideanHull_le_euclideanDual`,
  `Submodule.euclideanHull_bot`, `Submodule.euclideanHull_top`,
  `Submodule.euclideanHull_euclideanDual`: Euclidean hull of a linear code and its lattice API.
* `Submodule.hullDim`, `Submodule.hullDim_def`, `Submodule.hullDim_bot`, `Submodule.hullDim_top`,
  `Submodule.hullDim_euclideanDual`, `Submodule.hullDim_le_finrank`,
  `Submodule.hullDim_le_finrank_euclideanDual`: hull dimension, duality invariance, and bounds.
* `Submodule.isLCD_iff_euclideanHull_eq_bot`, `Submodule.isLCD_iff_hullDim_eq_zero`,
  `Submodule.IsLCD.euclideanHull_eq_bot`, `Submodule.IsLCD.hullDim_eq_zero`,
  `Submodule.isSelfOrthogonal_iff_euclideanHull_eq_self`,
  `Submodule.isSelfOrthogonal_iff_hullDim_eq_finrank`,
  `Submodule.IsSelfOrthogonal.euclideanHull_eq_self`,
  `Submodule.IsSelfOrthogonal.hullDim_eq_finrank`,
  `Submodule.IsSelfDual.euclideanHull_eq_self`, `Submodule.IsSelfDual.hullDim_eq_finrank`:
  characterizations of LCD, self-orthogonal, and self-dual codes via the Euclidean hull.
* `Matrix.map_vecMulLinear_ker_mul_transpose`,
  `Matrix.kerVecMulLinearMulTransposeEquivEuclideanHull`,
  `Matrix.rank_mul_transpose_add_hullDim_generatedBy`,
  `Matrix.rank_mul_transpose_add_hullDim_generatedBy_eq_finrank`,
  `Matrix.rank_mul_transpose_eq_sub_hullDim_generatedBy`,
  `TauCeti.LinearCode.IsGeneratorMatrix.kerMulTransposeEquivEuclideanHull`,
  `TauCeti.LinearCode.rank_mul_transpose_eq_of_isGeneratorMatrix`,
  `TauCeti.LinearCode.rank_mul_transpose_eq_sub_hullDim_euclideanDual_of_isGeneratorMatrix`,
  `TauCeti.LinearCode.rank_mul_transpose_eq_of_isParityCheckMatrix`,
  `TauCeti.LinearCode.rank_mul_transpose_eq_sub_hullDim_euclideanDual_of_isParityCheckMatrix`,
  `TauCeti.LinearCode.rank_mul_transpose_eq_of_isGeneratorMatrix_eq`,
  `TauCeti.LinearCode.rank_mul_transpose_eq_of_isParityCheckMatrix_eq`:
  Guenda–Jitman–Gulliver Gram-matrix kernel equivalence and rank formulas.
* `Submodule.unitDiagScale`, `Submodule.unitDiagScale_def`, `Submodule.mem_unitDiagScale`,
  `Submodule.unitDiagScale_one`, `Submodule.unitDiagScale_mul`,
  `Submodule.euclideanDual_unitDiagScale`, `Submodule.finrank_unitDiagScale`,
  `Submodule.hammingMinDist_unitDiagScale`, `Submodule.isMonomialEquivalent_unitDiagScale`,
  `Matrix.generatedBy_mul_diagonal_units`, `Matrix.linearIndependent_row_mul_diagonal_units_iff`:
  coordinatewise unit diagonal scaling and its action on generator matrices.
* `Submodule.euclideanDual_map_funCongrLeft`, `Submodule.euclideanHull_map_funCongrLeft`,
  `Submodule.hullDim_map_funCongrLeft`, `Submodule.isLCD_map_funCongrLeft_iff`,
  `TauCeti.IsPermutationEquivalent.hullDim_eq`, `TauCeti.IsPermutationEquivalent.isLCD_iff`,
  `TauCeti.euclideanHull_reindex`, `TauCeti.hullDim_reindex`, `TauCeti.isLCD_reindex_iff`,
  `Submodule.map_monomialEquiv_eq_map_funCongrLeft_unitDiagScale`,
  `Submodule.euclideanHull_map_monomialEquiv`, `Submodule.hullDim_map_monomialEquiv`,
  `Submodule.isLCD_map_monomialEquiv_iff`: coordinate relabelling invariance and monomial
  factorization.
* `Submodule.IsPureLCD`, `Submodule.isPureLCD_def`, `Submodule.IsPureLCD.isLCD`,
  `Submodule.isPureLCD_iff_forall_hullDim_eq_zero`,
  `Submodule.isPureLCD_iff_forall_isMonomialEquivalent`,
  `Submodule.IsPureLCD.of_isMonomialEquivalent`, `TauCeti.IsMonomialEquivalent.isPureLCD_iff`,
  `Submodule.hullDim_unitDiagScale_of_sq_eq_one`, `Submodule.isLCD_unitDiagScale_iff_of_sq_eq_one`,
  `Submodule.hullDim_eq_of_isMonomialEquivalent_of_forall_units_sq_eq_one`,
  `Submodule.isPureLCD_iff_isLCD_of_forall_units_sq_eq_one`,
  `Submodule.hullDim_eq_of_isMonomialEquivalent_zmod_two`,
  `Submodule.isPureLCD_iff_isLCD_zmod_two`,
  `Submodule.hullDim_eq_of_isMonomialEquivalent_zmod_three`,
  `Submodule.isPureLCD_iff_isLCD_zmod_three`: pure LCD codes and unit-square-one invariance.
* `Submodule.EvenCharNoPureLCDConjectureFor`, `Submodule.EvenCharNoPureLCDConjecture`,
  `Submodule.evenCharNoPureLCDConjectureFor_def`, `Submodule.evenCharNoPureLCDConjecture_def`,
  `Submodule.exists_unitDiagScale_isSelfOrthogonal_of_finrank_eq_one_of_two_le_hammingMinDist`,
  `Submodule.not_isPureLCD_of_finrank_eq_one_of_two_le_hammingMinDist`,
  `Submodule.evenCharNoPureLCDConjectureFor_one`: Maouche's even-characteristic pure-LCD conjecture
  and unconditional resolution of its `k = 1` case.
* `TauCeti.symplecticPairing`, `TauCeti.symplecticForm`, `TauCeti.symplecticForm_apply`,
  `TauCeti.isAlt_symplecticForm`, `TauCeti.isRefl_symplecticForm`,
  `TauCeti.nondegenerate_symplecticForm`, `TauCeti.symplecticWeight`,
  `TauCeti.symplecticWeight_def`, `TauCeti.symplecticWeight_zero`,
  `TauCeti.symplecticWeight_eq_zero_iff`,
  `TauCeti.hammingNorm_fst_le_symplecticWeight`, `TauCeti.hammingNorm_snd_le_symplecticWeight`,
  `TauCeti.symplecticWeight_inl`, `TauCeti.symplecticWeight_inr`, `TauCeti.symplecticDual`,
  `TauCeti.symplecticHull`, `TauCeti.IsSymplecticSelfOrthogonal`, `TauCeti.IsSymplecticSelfDual`,
  `TauCeti.symplecticMinDist`, `TauCeti.symplecticDual_prod`, `TauCeti.symplecticHull_prod`,
  `TauCeti.eaqeccEbits`, `TauCeti.eaqeccLogicalDim`, `TauCeti.eaqeccMinDist`,
  `TauCeti.IsEAQECCMDS`, `TauCeti.cssEAQECC`, `TauCeti.symplecticDual_cssEAQECC`,
  `TauCeti.symplecticHull_cssEAQECC`, `TauCeti.eaqeccLogicalDim_cssEAQECC`,
  `TauCeti.eaqeccEbits_cssEAQECC`, `TauCeti.eaqeccMinDist_cssEAQECC`,
  `TauCeti.isEAQECCMDS_cssEAQECC_iff`, `TauCeti.IsMDS.isEAQECCMDS_cssEAQECC`: symplectic phase
  space and CSS entanglement-assisted quantum error-correcting codes.

## References

* Maouche Youcef, *Linear codes with arbitrary dimensional hull and pure LCD code*,
  arXiv:2306.00285 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

/-! ### 1. Euclidean hull and hull dimension -/

namespace Submodule

section CommSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The *Euclidean hull* of a linear code `C ≤ (ι → R)` is the intersection `C ⊓ C.euclideanDual`
of `C` with its Euclidean dual. -/
def euclideanHull (C : Submodule R (ι → R)) : Submodule R (ι → R) :=
  C ⊓ C.euclideanDual

/-- The *hull dimension* of a linear code `C ≤ (ι → R)` is the `R`-module `finrank` of its
Euclidean hull `C.euclideanHull`. -/
noncomputable def hullDim (C : Submodule R (ι → R)) : ℕ :=
  Module.finrank R C.euclideanHull

/-- Definitional unfolding of `Submodule.euclideanHull`. -/
theorem euclideanHull_def (C : Submodule R (ι → R)) :
    C.euclideanHull = C ⊓ C.euclideanDual := by
  rfl

/-- A word belongs to `C.euclideanHull` if and only if it belongs both to `C` and to
`C.euclideanDual`. -/
@[simp, grind =]
theorem mem_euclideanHull {C : Submodule R (ι → R)} {x : ι → R} :
    x ∈ C.euclideanHull ↔ x ∈ C ∧ x ∈ C.euclideanDual :=
  Iff.rfl

/-- The Euclidean hull of `C` is a subcode of `C`. -/
theorem euclideanHull_le_self (C : Submodule R (ι → R)) :
    C.euclideanHull ≤ C :=
  inf_le_left

/-- The Euclidean hull of `C` is contained in `C.euclideanDual`. -/
theorem euclideanHull_le_euclideanDual (C : Submodule R (ι → R)) :
    C.euclideanHull ≤ C.euclideanDual :=
  inf_le_right

/-- The Euclidean hull of `C` is self-orthogonal. -/
theorem isSelfOrthogonal_euclideanHull (C : Submodule R (ι → R)) :
    C.euclideanHull.IsSelfOrthogonal :=
  isSelfOrthogonal_iff_le.mpr
    (C.euclideanHull_le_euclideanDual.trans (euclideanDual_antitone C.euclideanHull_le_self))

/-- The Euclidean hull of the zero code is the zero code. -/
@[simp]
theorem euclideanHull_bot :
    (⊥ : Submodule R (ι → R)).euclideanHull = ⊥ := by
  rw [euclideanHull_def, bot_inf_eq]

/-- The Euclidean hull of the ambient word space is the zero code. -/
@[simp]
theorem euclideanHull_top :
    (⊤ : Submodule R (ι → R)).euclideanHull = ⊥ := by
  rw [euclideanHull_def, euclideanDual_top_eq_bot, top_inf_eq]

/-- Definitional unfolding of `Submodule.hullDim`. -/
theorem hullDim_def (C : Submodule R (ι → R)) :
    C.hullDim = Module.finrank R C.euclideanHull := by
  rfl

/-- A code is LCD if and only if its Euclidean hull is the zero submodule. -/
theorem isLCD_iff_euclideanHull_eq_bot {C : Submodule R (ι → R)} :
    C.IsLCD ↔ C.euclideanHull = ⊥ :=
  isLCD_iff_inf_eq_bot

/-- The Euclidean hull of an LCD code is the zero submodule. -/
theorem IsLCD.euclideanHull_eq_bot {C : Submodule R (ι → R)} (hC : C.IsLCD) :
    C.euclideanHull = ⊥ :=
  isLCD_iff_euclideanHull_eq_bot.mp hC

/-- A code is self-orthogonal if and only if its Euclidean hull equals the code itself. -/
theorem isSelfOrthogonal_iff_euclideanHull_eq_self {C : Submodule R (ι → R)} :
    C.IsSelfOrthogonal ↔ C.euclideanHull = C := by
  rw [isSelfOrthogonal_iff_le, euclideanHull_def, inf_eq_left]

/-- The Euclidean hull of a self-orthogonal code is the code itself. -/
theorem IsSelfOrthogonal.euclideanHull_eq_self {C : Submodule R (ι → R)}
    (hC : C.IsSelfOrthogonal) :
    C.euclideanHull = C :=
  isSelfOrthogonal_iff_euclideanHull_eq_self.mp hC

/-- The Euclidean hull of a self-dual code is the code itself. -/
theorem IsSelfDual.euclideanHull_eq_self {C : Submodule R (ι → R)} (hC : C.IsSelfDual) :
    C.euclideanHull = C :=
  hC.isSelfOrthogonal.euclideanHull_eq_self

end CommSemiring

section Field

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Over a field, the zero code has hull dimension `0`. -/
@[simp]
theorem hullDim_bot :
    (⊥ : Submodule K (ι → K)).hullDim = 0 := by
  rw [hullDim_def, euclideanHull_bot, finrank_bot]

/-- Over a field, the ambient word space has hull dimension `0`. -/
@[simp]
theorem hullDim_top :
    (⊤ : Submodule K (ι → K)).hullDim = 0 := by
  rw [hullDim_def, euclideanHull_top, finrank_bot]

/-- Over a field, a code and its Euclidean dual have the same Euclidean hull. -/
@[simp]
theorem euclideanHull_euclideanDual (C : Submodule K (ι → K)) :
    C.euclideanDual.euclideanHull = C.euclideanHull := by
  rw [euclideanHull_def, euclideanHull_def, euclideanDual_euclideanDual, inf_comm]

/-- Over a field, a code and its Euclidean dual have the same hull dimension. -/
@[simp]
theorem hullDim_euclideanDual (C : Submodule K (ι → K)) :
    C.euclideanDual.hullDim = C.hullDim := by
  rw [hullDim_def, hullDim_def, euclideanHull_euclideanDual]

/-- The hull dimension of a code never exceeds its dimension. -/
theorem hullDim_le_finrank (C : Submodule K (ι → K)) :
    C.hullDim ≤ Module.finrank K C :=
  Submodule.finrank_mono C.euclideanHull_le_self

/-- The hull dimension of a code never exceeds the dimension of its Euclidean dual. -/
theorem hullDim_le_finrank_euclideanDual (C : Submodule K (ι → K)) :
    C.hullDim ≤ Module.finrank K C.euclideanDual :=
  Submodule.finrank_mono C.euclideanHull_le_euclideanDual

/-- Over a field, a code is LCD if and only if its hull dimension is `0`. -/
theorem isLCD_iff_hullDim_eq_zero (C : Submodule K (ι → K)) :
    C.IsLCD ↔ C.hullDim = 0 := by
  rw [isLCD_iff_euclideanHull_eq_bot, hullDim_def, Submodule.finrank_eq_zero]

/-- Over a field, every LCD code has hull dimension `0`. -/
theorem IsLCD.hullDim_eq_zero {C : Submodule K (ι → K)} (hC : C.IsLCD) :
    C.hullDim = 0 :=
  (isLCD_iff_hullDim_eq_zero C).mp hC

/-- Over a field, a code is self-orthogonal if and only if its hull dimension equals its
dimension. -/
theorem isSelfOrthogonal_iff_hullDim_eq_finrank (C : Submodule K (ι → K)) :
    C.IsSelfOrthogonal ↔ C.hullDim = Module.finrank K C := by
  rw [isSelfOrthogonal_iff_euclideanHull_eq_self, hullDim_def]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Submodule.eq_of_le_of_finrank_eq C.euclideanHull_le_self h⟩

/-- Over a field, the hull dimension of a self-orthogonal code equals its dimension. -/
theorem IsSelfOrthogonal.hullDim_eq_finrank {C : Submodule K (ι → K)}
    (hC : C.IsSelfOrthogonal) :
    C.hullDim = Module.finrank K C :=
  (isSelfOrthogonal_iff_hullDim_eq_finrank C).mp hC

/-- Over a field, the hull dimension of a self-dual code equals its dimension. -/
theorem IsSelfDual.hullDim_eq_finrank {C : Submodule K (ι → K)} (hC : C.IsSelfDual) :
    C.hullDim = Module.finrank K C :=
  hC.isSelfOrthogonal.hullDim_eq_finrank

end Field

end Submodule

/-! ### 2. Guenda–Jitman–Gulliver Gram-matrix rank formula -/

namespace Matrix

variable {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]

/-- A linear combination `a ᵥ* G` of the rows of `G` belongs to `G.generatedBy.euclideanDual` if and
only if `a ᵥ* (G * Gᵀ) = 0`. -/
theorem vecMul_mem_euclideanDual_generatedBy_iff (G : Matrix κ ι F) (a : κ → F) :
    a ᵥ* G ∈ G.generatedBy.euclideanDual ↔ a ᵥ* (G * Gᵀ) = 0 := by
  rw [← checkedBy_eq_euclideanDual_generatedBy, mem_checkedBy_iff, ← vecMul_transpose,
    vecMul_vecMul]

/-- Encoding via `G.vecMulLinear` maps `LinearMap.ker (G * Gᵀ).vecMulLinear` surjectively onto the
Euclidean hull `G.generatedBy.euclideanHull`. -/
theorem map_vecMulLinear_ker_mul_transpose (G : Matrix κ ι F) :
    (LinearMap.ker (G * Gᵀ).vecMulLinear).map G.vecMulLinear =
      G.generatedBy.euclideanHull := by
  ext x
  rw [Submodule.mem_map, Submodule.mem_euclideanHull, mem_generatedBy_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [LinearMap.mem_ker, vecMulLinear_apply] at ha
    exact ⟨⟨a, rfl⟩, (vecMul_mem_euclideanDual_generatedBy_iff G a).mpr ha⟩
  · rintro ⟨⟨a, rfl⟩, hdual⟩
    refine ⟨a, ?_, rfl⟩
    rw [LinearMap.mem_ker, vecMulLinear_apply]
    exact (vecMul_mem_euclideanDual_generatedBy_iff G a).mp hdual

/-- When `G` has linearly independent rows, encoding via `G.vecMulLinear` restricts to a linear
equivalence between `LinearMap.ker (G * Gᵀ).vecMulLinear` and `G.generatedBy.euclideanHull`. -/
def kerVecMulLinearMulTransposeEquivEuclideanHull {G : Matrix κ ι F}
    (hli : LinearIndependent F G.row) :
    LinearMap.ker (G * Gᵀ).vecMulLinear ≃ₗ[F] G.generatedBy.euclideanHull :=
  (Submodule.equivMapOfInjective G.vecMulLinear (vecMul_injective_iff.mpr hli)
    (LinearMap.ker (G * Gᵀ).vecMulLinear)).trans
    (LinearEquiv.ofEq _ _ (map_vecMulLinear_ker_mul_transpose G))

/-- `kerVecMulLinearMulTransposeEquivEuclideanHull` acts on a kernel vector `a` by encoding
`a ↦ a ᵥ* G` (agreeing with `(isGeneratorMatrix_generatedBy G).encodingEquiv hli`). -/
@[simp]
theorem coe_kerVecMulLinearMulTransposeEquivEuclideanHull_apply {G : Matrix κ ι F}
    (hli : LinearIndependent F G.row) (a : LinearMap.ker (G * Gᵀ).vecMulLinear) :
    (kerVecMulLinearMulTransposeEquivEuclideanHull hli a : ι → F) = (a : κ → F) ᵥ* G := by
  rfl

/-- **Guenda–Jitman–Gulliver Gram-matrix rank formula (row-count form)**: for a matrix
`G : Matrix κ ι F` with linearly independent rows, the rank of the Gram matrix `G * Gᵀ` plus the
hull dimension of `G.generatedBy` equals `Fintype.card κ`. -/
theorem rank_mul_transpose_add_hullDim_generatedBy {G : Matrix κ ι F}
    (hli : LinearIndependent F G.row) :
    (G * Gᵀ).rank + G.generatedBy.hullDim = Fintype.card κ := by
  have hsymm : (G * Gᵀ).vecMulLinear = (G * Gᵀ).mulVecLin := by
    ext a
    simp [← vecMul_transpose]
  have hrn := (G * Gᵀ).vecMulLinear.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hrank : Module.finrank F (LinearMap.range (G * Gᵀ).vecMulLinear) = (G * Gᵀ).rank := by
    rw [hsymm, Matrix.finrank_range_mulVecLin]
  have hker : Module.finrank F (LinearMap.ker (G * Gᵀ).vecMulLinear) = G.generatedBy.hullDim := by
    rw [Submodule.hullDim_def,
      (kerVecMulLinearMulTransposeEquivEuclideanHull hli).finrank_eq]
  omega

/-- **Guenda–Jitman–Gulliver Gram-matrix rank formula (code-dimension form)**: for a matrix
`G : Matrix κ ι F` with linearly independent rows, `(G * Gᵀ).rank + G.generatedBy.hullDim` equals
`Module.finrank F G.generatedBy`. -/
theorem rank_mul_transpose_add_hullDim_generatedBy_eq_finrank {G : Matrix κ ι F}
    (hli : LinearIndependent F G.row) :
    (G * Gᵀ).rank + G.generatedBy.hullDim = Module.finrank F G.generatedBy := by
  rw [rank_mul_transpose_add_hullDim_generatedBy hli,
    TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (isGeneratorMatrix_generatedBy G) hli]

/-- For a matrix `G : Matrix κ ι F` with linearly independent rows, the rank of `G * Gᵀ` is the
dimension of `G.generatedBy` minus its hull dimension. -/
theorem rank_mul_transpose_eq_sub_hullDim_generatedBy {G : Matrix κ ι F}
    (hli : LinearIndependent F G.row) :
    (G * Gᵀ).rank = Module.finrank F G.generatedBy - G.generatedBy.hullDim := by
  have h := rank_mul_transpose_add_hullDim_generatedBy_eq_finrank hli
  omega

end Matrix

namespace TauCeti
namespace LinearCode

variable {F ι κ μ : Type*} [Field F] [Fintype ι] [Fintype κ]

/-- Given a full-row-rank generator matrix `G` for `C`, `hG.encodingEquiv hli` restricts to a
linear equivalence between `LinearMap.ker (G * Gᵀ).vecMulLinear` and `C.euclideanHull`. -/
def IsGeneratorMatrix.kerMulTransposeEquivEuclideanHull {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    LinearMap.ker (G * Gᵀ).vecMulLinear ≃ₗ[F] C.euclideanHull :=
  (Matrix.kerVecMulLinearMulTransposeEquivEuclideanHull hli).trans
    (LinearEquiv.ofEq _ _ (by rw [(isGeneratorMatrix_def C G).mp hG]))

/-- `IsGeneratorMatrix.kerMulTransposeEquivEuclideanHull` acts on a kernel vector `a` by encoding
`(hG.encodingEquiv hli a : ι → F) = (a : κ → F) ᵥ* G`. -/
@[simp]
theorem IsGeneratorMatrix.coe_kerMulTransposeEquivEuclideanHull_apply
    {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (a : LinearMap.ker (G * Gᵀ).vecMulLinear) :
    (hG.kerMulTransposeEquivEuclideanHull hli a : ι → F) = (a : κ → F) ᵥ* G := by
  rfl

/-- **Generator Gram-matrix rank formula**: for any full-row-rank generator matrix `G` of a linear
code `C`, `(G * Gᵀ).rank = Module.finrank F C - C.hullDim`. -/
theorem rank_mul_transpose_eq_of_isGeneratorMatrix {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    (G * Gᵀ).rank = Module.finrank F C - C.hullDim := by
  rw [← (isGeneratorMatrix_def C G).mp hG, Matrix.rank_mul_transpose_eq_sub_hullDim_generatedBy hli]

/-- **Generator Gram-matrix rank formula (dual hull form)**: for any full-row-rank generator matrix
`G` of `C`, `(G * Gᵀ).rank = Module.finrank F C - C.euclideanDual.hullDim`. -/
theorem rank_mul_transpose_eq_sub_hullDim_euclideanDual_of_isGeneratorMatrix
    {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    (G * Gᵀ).rank = Module.finrank F C - C.euclideanDual.hullDim := by
  rw [Submodule.hullDim_euclideanDual, rank_mul_transpose_eq_of_isGeneratorMatrix hG hli]

/-- **Parity-check Gram-matrix rank formula**: for any full-row-rank parity-check matrix `H` of a
linear code `C`, `(H * Hᵀ).rank = Fintype.card ι - Module.finrank F C - C.hullDim`. -/
theorem rank_mul_transpose_eq_of_isParityCheckMatrix
    {C : LinearCode F ι} {H : Matrix μ ι F}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row) :
    (H * Hᵀ).rank = Fintype.card ι - Module.finrank F C - C.hullDim := by
  have : Fintype μ := @Fintype.ofFinite μ hli.finite_of_isNoetherian
  have hG : IsGeneratorMatrix C.euclideanDual H :=
    isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp hH
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  rw [rank_mul_transpose_eq_of_isGeneratorMatrix hG hli, Submodule.hullDim_euclideanDual]
  omega

/-- **Parity-check Gram-matrix rank formula (dual hull form)**: for any full-row-rank parity-check
matrix `H` of `C`,
`(H * Hᵀ).rank = Fintype.card ι - Module.finrank F C - C.euclideanDual.hullDim`. -/
theorem rank_mul_transpose_eq_sub_hullDim_euclideanDual_of_isParityCheckMatrix
    {C : LinearCode F ι} {H : Matrix μ ι F}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row) :
    (H * Hᵀ).rank = Fintype.card ι - Module.finrank F C - C.euclideanDual.hullDim := by
  rw [Submodule.hullDim_euclideanDual, rank_mul_transpose_eq_of_isParityCheckMatrix hH hli]

/-- The rank of `G * Gᵀ` is independent of the choice of full-row-rank generator matrix `G` for
`C`. -/
theorem rank_mul_transpose_eq_of_isGeneratorMatrix_eq [Fintype μ]
    {C : LinearCode F ι} {G₁ : Matrix κ ι F} {G₂ : Matrix μ ι F}
    (hG₁ : C.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent F G₁.row)
    (hG₂ : C.IsGeneratorMatrix G₂) (hli₂ : LinearIndependent F G₂.row) :
    (G₁ * G₁ᵀ).rank = (G₂ * G₂ᵀ).rank := by
  rw [rank_mul_transpose_eq_of_isGeneratorMatrix hG₁ hli₁,
    rank_mul_transpose_eq_of_isGeneratorMatrix hG₂ hli₂]

omit [Fintype κ] in
/-- The rank of `H * Hᵀ` is independent of the choice of full-row-rank parity-check matrix `H` for
`C`. -/
theorem rank_mul_transpose_eq_of_isParityCheckMatrix_eq
    {C : LinearCode F ι} {H₁ : Matrix κ ι F} {H₂ : Matrix μ ι F}
    (hH₁ : C.IsParityCheckMatrix H₁) (hli₁ : LinearIndependent F H₁.row)
    (hH₂ : C.IsParityCheckMatrix H₂) (hli₂ : LinearIndependent F H₂.row) :
    (H₁ * H₁ᵀ).rank = (H₂ * H₂ᵀ).rank := by
  rw [rank_mul_transpose_eq_of_isParityCheckMatrix hH₁ hli₁,
    rank_mul_transpose_eq_of_isParityCheckMatrix hH₂ hli₂]

end LinearCode
end TauCeti

/-! ### 3. Unit coordinate scaling, permutation invariance, and pure LCD codes -/

namespace Submodule

section UnitDiagScale

variable {R ι κ : Type*} [CommSemiring R]

/-- Coordinatewise diagonal unit scaling of a linear code `C ≤ (ι → R)` by a family of units
`u : ι → Rˣ`, defined as the image of `C` under `TauCeti.monomialEquiv u (Equiv.refl ι)`. -/
def unitDiagScale (u : ι → Rˣ) (C : Submodule R (ι → R)) : Submodule R (ι → R) :=
  C.map (TauCeti.monomialEquiv u (Equiv.refl ι) : (ι → R) →ₗ[R] (ι → R))

/-- Definitional unfolding of `Submodule.unitDiagScale`. -/
theorem unitDiagScale_def (u : ι → Rˣ) (C : Submodule R (ι → R)) :
    C.unitDiagScale u = C.map (TauCeti.monomialEquiv u (Equiv.refl ι) : (ι → R) →ₗ[R] (ι → R)) := by
  rfl

/-- Membership in `C.unitDiagScale u`. -/
@[simp, grind =]
theorem mem_unitDiagScale {u : ι → Rˣ} {C : Submodule R (ι → R)} {y : ι → R} :
    y ∈ C.unitDiagScale u ↔ ∃ x ∈ C, (fun i ↦ (u i : R) * x i) = y := by
  rw [unitDiagScale_def, Submodule.mem_map]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  simp [funext_iff]

/-- Scaling by the trivial unit family `1` fixes every code. -/
@[simp]
theorem unitDiagScale_one (C : Submodule R (ι → R)) :
    C.unitDiagScale 1 = C := by
  rw [unitDiagScale_def, TauCeti.monomialEquiv_one, Equiv.refl_symm,
    LinearEquiv.funCongrLeft_id, LinearEquiv.refl_toLinearMap, Submodule.map_id]

/-- Successive unit diagonal scalings multiply their coordinate units. -/
@[simp]
theorem unitDiagScale_mul (C : Submodule R (ι → R)) (u v : ι → Rˣ) :
    (C.unitDiagScale u).unitDiagScale v = C.unitDiagScale (u * v) := by
  rw [unitDiagScale_def, unitDiagScale_def, unitDiagScale_def, ← Submodule.map_comp,
    ← LinearEquiv.coe_trans, TauCeti.monomialEquiv_trans, Equiv.refl_trans]
  rfl

/-- Unit diagonal scaling maps the zero code to the zero code. -/
@[simp]
theorem unitDiagScale_bot (u : ι → Rˣ) :
    (⊥ : Submodule R (ι → R)).unitDiagScale u = ⊥ :=
  Submodule.map_bot _

/-- Unit diagonal scaling maps the ambient word space to the ambient word space. -/
@[simp]
theorem unitDiagScale_top (u : ι → Rˣ) :
    (⊤ : Submodule R (ι → R)).unitDiagScale u = ⊤ := by
  rw [unitDiagScale_def, Submodule.map_top, LinearMap.range_eq_top]
  exact (TauCeti.monomialEquiv u (Equiv.refl ι)).surjective

/-- Unit diagonal scaling preserves the dimension of a code. -/
@[simp]
theorem finrank_unitDiagScale (C : Submodule R (ι → R)) (u : ι → Rˣ) :
    Module.finrank R (C.unitDiagScale u) = Module.finrank R C :=
  LinearEquiv.finrank_map_eq _ _

/-- Every unit-diagonally scaled code `C.unitDiagScale u` is monomially equivalent to `C`. -/
theorem isMonomialEquivalent_unitDiagScale (C : Submodule R (ι → R)) (u : ι → Rˣ) :
    TauCeti.IsMonomialEquivalent C (C.unitDiagScale u) :=
  TauCeti.isMonomialEquivalent_iff.mpr ⟨u, Equiv.refl ι, rfl⟩

/-- Unit diagonal scaling preserves the minimum Hamming distance of a code. -/
@[simp]
theorem hammingMinDist_unitDiagScale [Fintype ι] [DecidableEq R]
    (C : Submodule R (ι → R)) (u : ι → Rˣ) :
    ((C.unitDiagScale u : Set (ι → R))).hammingMinDist = (C : Set (ι → R)).hammingMinDist :=
  (isMonomialEquivalent_unitDiagScale C u).hammingMinDist_eq.symm

/-- The Euclidean dual of a unit-diagonally scaled code `C.unitDiagScale u` is the dual code scaled
by the inverse units `u⁻¹`. -/
@[simp]
theorem euclideanDual_unitDiagScale [Fintype ι] (C : Submodule R (ι → R)) (u : ι → Rˣ) :
    (C.unitDiagScale u).euclideanDual = C.euclideanDual.unitDiagScale u⁻¹ :=
  TauCeti.euclideanDual_map_monomialEquiv u (Equiv.refl ι) C

end UnitDiagScale

end Submodule

namespace Matrix

variable {F ι κ : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- Right-multiplying a matrix `G` by the diagonal matrix of units `u` composes its row map with
`TauCeti.monomialEquiv u (Equiv.refl ι)`. -/
theorem row_mul_diagonal_units (G : Matrix κ ι F) (u : ι → Fˣ) :
    (G * Matrix.diagonal fun i ↦ (u i : F)).row =
      (TauCeti.monomialEquiv u (Equiv.refl ι) : (ι → F) →ₗ[F] (ι → F)) ∘ G.row := by
  ext r i
  simp [Matrix.row_apply, Matrix.mul_diagonal, mul_comm]

/-- Right-multiplying a generator matrix `G` by a diagonal matrix of units scales the generated code
by `Submodule.unitDiagScale u`. -/
@[simp]
theorem generatedBy_mul_diagonal_units [Fintype κ] (G : Matrix κ ι F) (u : ι → Fˣ) :
    (G * Matrix.diagonal fun i ↦ (u i : F)).generatedBy = G.generatedBy.unitDiagScale u := by
  rw [generatedBy_eq_span_rows, generatedBy_eq_span_rows, Submodule.unitDiagScale_def,
    LinearMap.map_span, ← Set.range_comp, row_mul_diagonal_units]

/-- Right-multiplying a matrix `G` by a diagonal matrix of units preserves linear independence of
its rows. -/
@[simp]
theorem linearIndependent_row_mul_diagonal_units_iff (G : Matrix κ ι F) (u : ι → Fˣ) :
    LinearIndependent F (G * Matrix.diagonal fun i ↦ (u i : F)).row ↔
      LinearIndependent F G.row := by
  rw [row_mul_diagonal_units]
  exact LinearMap.linearIndependent_iff
    (TauCeti.monomialEquiv u (Equiv.refl ι) : (ι → F) →ₗ[F] (ι → F))
    (LinearEquiv.ker (TauCeti.monomialEquiv u (Equiv.refl ι)))

end Matrix

namespace Submodule

section RelabellingAndMonomialDecomposition

variable {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]

/-- Coordinate relabelling along `e : ι ≃ κ` commutes with taking the Euclidean dual. -/
@[simp]
theorem euclideanDual_map_funCongrLeft (C : Submodule R (ι → R)) (e : ι ≃ κ) :
    (C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))).euclideanDual =
      C.euclideanDual.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)) := by
  have h := TauCeti.euclideanDual_map_monomialEquiv (1 : ι → Rˣ) e C
  simpa only [inv_one, TauCeti.monomialEquiv_one] using h

/-- Coordinate relabelling along `e : ι ≃ κ` commutes with taking the Euclidean hull. -/
@[simp]
theorem euclideanHull_map_funCongrLeft (C : Submodule R (ι → R)) (e : ι ≃ κ) :
    (C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))).euclideanHull =
      C.euclideanHull.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)) := by
  rw [euclideanHull_def, euclideanHull_def,
    Submodule.map_inf _ (LinearEquiv.funCongrLeft R R e.symm).injective,
    euclideanDual_map_funCongrLeft]

/-- Coordinate relabelling along `e : ι ≃ κ` preserves the hull dimension. -/
@[simp]
theorem hullDim_map_funCongrLeft (C : Submodule R (ι → R)) (e : ι ≃ κ) :
    (C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))).hullDim = C.hullDim := by
  rw [hullDim_def, hullDim_def, euclideanHull_map_funCongrLeft, LinearEquiv.finrank_map_eq]

/-- Coordinate relabelling along `e : ι ≃ κ` preserves the LCD property. -/
@[simp]
theorem isLCD_map_funCongrLeft_iff (C : Submodule R (ι → R)) (e : ι ≃ κ) :
    (C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))).IsLCD ↔ C.IsLCD := by
  rw [isLCD_iff_euclideanHull_eq_bot, isLCD_iff_euclideanHull_eq_bot,
    euclideanHull_map_funCongrLeft, Submodule.map_eq_bot_iff]

omit [Fintype ι] [Fintype κ] in
/-- Every monomial transformation of a code factors into unit diagonal scaling `C.unitDiagScale u`
followed by coordinate relabelling `LinearEquiv.funCongrLeft R R e.symm`. -/
theorem map_monomialEquiv_eq_map_funCongrLeft_unitDiagScale
    (C : Submodule R (ι → R)) (u : ι → Rˣ) (e : ι ≃ κ) :
    C.map (TauCeti.monomialEquiv u e : (ι → R) →ₗ[R] (κ → R)) =
      (C.unitDiagScale u).map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)) := by
  rw [unitDiagScale_def, ← Submodule.map_comp, ← LinearEquiv.coe_trans,
    ← TauCeti.monomialEquiv_one e, TauCeti.monomialEquiv_trans]
  simp

/-- The Euclidean hull of `C.map (TauCeti.monomialEquiv u e)` is the relabelled Euclidean hull of
`C.unitDiagScale u`. -/
theorem euclideanHull_map_monomialEquiv (C : Submodule R (ι → R)) (u : ι → Rˣ) (e : ι ≃ κ) :
    (C.map (TauCeti.monomialEquiv u e : (ι → R) →ₗ[R] (κ → R))).euclideanHull =
      (C.unitDiagScale u).euclideanHull.map
        (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)) := by
  rw [map_monomialEquiv_eq_map_funCongrLeft_unitDiagScale, euclideanHull_map_funCongrLeft]

/-- The hull dimension under a monomial transformation `TauCeti.monomialEquiv u e` depends only on
its diagonal unit scaling `u`. -/
@[simp]
theorem hullDim_map_monomialEquiv (C : Submodule R (ι → R)) (u : ι → Rˣ) (e : ι ≃ κ) :
    (C.map (TauCeti.monomialEquiv u e : (ι → R) →ₗ[R] (κ → R))).hullDim =
      (C.unitDiagScale u).hullDim := by
  rw [map_monomialEquiv_eq_map_funCongrLeft_unitDiagScale, hullDim_map_funCongrLeft]

/-- The LCD property under a monomial transformation `TauCeti.monomialEquiv u e` depends only on
its diagonal unit scaling `u`. -/
@[simp]
theorem isLCD_map_monomialEquiv_iff (C : Submodule R (ι → R)) (u : ι → Rˣ) (e : ι ≃ κ) :
    (C.map (TauCeti.monomialEquiv u e : (ι → R) →ₗ[R] (κ → R))).IsLCD ↔
      (C.unitDiagScale u).IsLCD := by
  rw [map_monomialEquiv_eq_map_funCongrLeft_unitDiagScale, isLCD_map_funCongrLeft_iff]

end RelabellingAndMonomialDecomposition

end Submodule

namespace TauCeti

section PermutationInvariance

variable {R F ι κ : Type*} [CommSemiring R] [Field F] [Fintype ι] [Fintype κ]

/-- Permutation-equivalent codes have the same hull dimension. -/
theorem IsPermutationEquivalent.hullDim_eq {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (h : IsPermutationEquivalent C D) :
    C.hullDim = D.hullDim := by
  obtain ⟨e, rfl⟩ := isPermutationEquivalent_iff.mp h
  exact (Submodule.hullDim_map_funCongrLeft C e).symm

/-- Permutation equivalence preserves the LCD property. -/
theorem IsPermutationEquivalent.isLCD_iff {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (h : IsPermutationEquivalent C D) :
    C.IsLCD ↔ D.IsLCD := by
  obtain ⟨e, rfl⟩ := isPermutationEquivalent_iff.mp h
  exact (Submodule.isLCD_map_funCongrLeft_iff C e).symm

/-- Reindexing coordinates commutes with taking the Euclidean hull. -/
@[simp]
theorem euclideanHull_reindex (C : LinearCode F ι) (e : κ ≃ ι) :
    (reindex C e).euclideanHull = reindex C.euclideanHull e := by
  simpa only [reindex_def, Equiv.symm_symm] using Submodule.euclideanHull_map_funCongrLeft C e.symm

/-- Reindexing coordinates preserves the hull dimension. -/
@[simp]
theorem hullDim_reindex (C : LinearCode F ι) (e : κ ≃ ι) :
    (reindex C e).hullDim = C.hullDim :=
  (isPermutationEquivalent_reindex C e).hullDim_eq

/-- Reindexing coordinates preserves the LCD property. -/
@[simp]
theorem isLCD_reindex_iff (C : LinearCode F ι) (e : κ ≃ ι) :
    (reindex C e).IsLCD ↔ C.IsLCD :=
  (isPermutationEquivalent_reindex C e).isLCD_iff

end PermutationInvariance

end TauCeti

namespace Submodule

section PureLCD

variable {R K ι κ : Type*} [CommSemiring R] [Field K] [Fintype ι] [Fintype κ]

/-- A linear code `C ≤ (ι → R)` is *pure LCD* (`IsPureLCD`) if every unit-diagonally scaled code
`C.unitDiagScale u` (`u : ι → Rˣ`) is LCD. Equivalently, every code monomially equivalent to `C` is
LCD (Maouche 2023). -/
def IsPureLCD (C : Submodule R (ι → R)) : Prop :=
  ∀ u : ι → Rˣ, (C.unitDiagScale u).IsLCD

/-- Definitional unfolding of `Submodule.IsPureLCD`. -/
theorem isPureLCD_def {C : Submodule R (ι → R)} :
    C.IsPureLCD ↔ ∀ u : ι → Rˣ, (C.unitDiagScale u).IsLCD :=
  Iff.rfl

/-- Every pure LCD code is LCD (evaluating at `u = 1`). -/
theorem IsPureLCD.isLCD {C : Submodule R (ι → R)} (h : C.IsPureLCD) :
    C.IsLCD := by
  simpa only [unitDiagScale_one] using h 1

/-- The zero code is pure LCD. -/
@[simp]
theorem isPureLCD_bot :
    (⊥ : Submodule R (ι → R)).IsPureLCD := fun u ↦ by
  rw [unitDiagScale_bot]
  exact isLCD_bot

/-- The ambient word space is pure LCD. -/
@[simp]
theorem isPureLCD_top :
    (⊤ : Submodule R (ι → R)).IsPureLCD := fun u ↦ by
  rw [unitDiagScale_top]
  exact isLCD_top

/-- Over a field, a code is pure LCD if and only if every unit diagonal scaling has hull dimension
`0`. -/
theorem isPureLCD_iff_forall_hullDim_eq_zero (C : Submodule K (ι → K)) :
    C.IsPureLCD ↔ ∀ u : ι → Kˣ, (C.unitDiagScale u).hullDim = 0 :=
  forall_congr' fun u ↦ isLCD_iff_hullDim_eq_zero (C.unitDiagScale u)

/-- A code `C ≤ (ι → R)` is pure LCD if and only if every monomially equivalent code
`D ≤ (ι → R)` is LCD. -/
theorem isPureLCD_iff_forall_isMonomialEquivalent {C : Submodule R (ι → R)} :
    C.IsPureLCD ↔ ∀ D : Submodule R (ι → R), TauCeti.IsMonomialEquivalent C D → D.IsLCD := by
  constructor
  · intro hC D hCD
    obtain ⟨u, e, rfl⟩ := TauCeti.isMonomialEquivalent_iff.mp hCD
    rw [isLCD_map_monomialEquiv_iff]
    exact hC u
  · intro h u
    exact h (C.unitDiagScale u) (isMonomialEquivalent_unitDiagScale C u)

/-- Monomial equivalence preserves the pure LCD property. -/
theorem IsPureLCD.of_isMonomialEquivalent {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (hCD : TauCeti.IsMonomialEquivalent C D) (hC : C.IsPureLCD) :
    D.IsPureLCD := by
  obtain ⟨u, e, rfl⟩ := TauCeti.isMonomialEquivalent_iff.mp hCD
  intro v
  rw [unitDiagScale_def, ← Submodule.map_comp, ← LinearEquiv.coe_trans,
    TauCeti.monomialEquiv_trans, Equiv.trans_refl, isLCD_map_monomialEquiv_iff]
  exact hC fun i ↦ u i * v (e i)

/-- Over a field, the Euclidean dual of `C` is pure LCD if and only if `C` is pure LCD. -/
@[simp]
theorem isPureLCD_euclideanDual_iff (C : Submodule K (ι → K)) :
    C.euclideanDual.IsPureLCD ↔ C.IsPureLCD := by
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · rw [← isLCD_euclideanDual_iff, euclideanDual_unitDiagScale]
    exact h u⁻¹
  · rw [← euclideanDual_euclideanDual (C.euclideanDual.unitDiagScale u),
      euclideanDual_unitDiagScale, euclideanDual_euclideanDual, isLCD_euclideanDual_iff]
    exact h u⁻¹

/-! #### Invariance when coordinate units square to `1` -/

/-- If every coordinate multiplier `u i` satisfies `(u i : R) ^ 2 = 1`, then `u⁻¹ = u`, so unit
diagonal scaling by `u` commutes with taking the Euclidean hull. -/
theorem euclideanHull_unitDiagScale_of_sq_eq_one (C : Submodule R (ι → R)) {u : ι → Rˣ}
    (hu : ∀ i, (u i : R) ^ 2 = 1) :
    (C.unitDiagScale u).euclideanHull = C.euclideanHull.unitDiagScale u := by
  have hinv : u⁻¹ = u :=
    funext fun i ↦ inv_eq_of_mul_eq_one_right
      (Units.ext (by simpa only [sq, Units.val_mul, Units.val_one] using hu i))
  rw [euclideanHull_def, euclideanHull_def, euclideanDual_unitDiagScale, hinv,
    unitDiagScale_def, unitDiagScale_def, unitDiagScale_def,
    Submodule.map_inf _ (TauCeti.monomialEquiv u (Equiv.refl ι)).injective]

/-- If every coordinate multiplier `u i` satisfies `(u i : R) ^ 2 = 1`, then unit diagonal scaling
by `u` preserves the hull dimension. -/
theorem hullDim_unitDiagScale_of_sq_eq_one (C : Submodule R (ι → R)) {u : ι → Rˣ}
    (hu : ∀ i, (u i : R) ^ 2 = 1) :
    (C.unitDiagScale u).hullDim = C.hullDim := by
  rw [hullDim_def, hullDim_def, euclideanHull_unitDiagScale_of_sq_eq_one C hu,
    finrank_unitDiagScale]

/-- If every coordinate multiplier `u i` satisfies `(u i : R) ^ 2 = 1`, then unit diagonal scaling
by `u` preserves the LCD property. -/
theorem isLCD_unitDiagScale_iff_of_sq_eq_one (C : Submodule R (ι → R)) {u : ι → Rˣ}
    (hu : ∀ i, (u i : R) ^ 2 = 1) :
    (C.unitDiagScale u).IsLCD ↔ C.IsLCD := by
  rw [isLCD_iff_euclideanHull_eq_bot, isLCD_iff_euclideanHull_eq_bot,
    euclideanHull_unitDiagScale_of_sq_eq_one C hu, unitDiagScale_def, Submodule.map_eq_bot_iff]

/-- Over a commutative semiring in which every unit squares to `1`, monomially equivalent codes have
the same hull dimension. -/
theorem hullDim_eq_of_isMonomialEquivalent_of_forall_units_sq_eq_one
    (hu : ∀ a : Rˣ, (a : R) ^ 2 = 1) {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (hCD : TauCeti.IsMonomialEquivalent C D) :
    C.hullDim = D.hullDim := by
  obtain ⟨u, e, rfl⟩ := TauCeti.isMonomialEquivalent_iff.mp hCD
  rw [hullDim_map_monomialEquiv, hullDim_unitDiagScale_of_sq_eq_one C fun i ↦ hu (u i)]

/-- Over a commutative semiring in which every unit squares to `1`, a code is pure LCD if and only
if it is LCD (Maouche 2023, Remark 4.2). -/
theorem isPureLCD_iff_isLCD_of_forall_units_sq_eq_one
    (hu : ∀ a : Rˣ, (a : R) ^ 2 = 1) (C : Submodule R (ι → R)) :
    C.IsPureLCD ↔ C.IsLCD := by
  refine ⟨IsPureLCD.isLCD, fun hC u ↦ ?_⟩
  exact (isLCD_unitDiagScale_iff_of_sq_eq_one C fun i ↦ hu (u i)).mpr hC

/-- Over `ZMod 2`, monomially equivalent codes have the same hull dimension. -/
theorem hullDim_eq_of_isMonomialEquivalent_zmod_two
    {C : Submodule (ZMod 2) (ι → ZMod 2)} {D : Submodule (ZMod 2) (κ → ZMod 2)}
    (hCD : TauCeti.IsMonomialEquivalent C D) :
    C.hullDim = D.hullDim :=
  hullDim_eq_of_isMonomialEquivalent_of_forall_units_sq_eq_one (by decide) hCD

/-- Over `ZMod 2`, a code is pure LCD if and only if it is LCD. -/
@[simp]
theorem isPureLCD_iff_isLCD_zmod_two (C : Submodule (ZMod 2) (ι → ZMod 2)) :
    C.IsPureLCD ↔ C.IsLCD :=
  isPureLCD_iff_isLCD_of_forall_units_sq_eq_one (by decide) C

/-- Over `ZMod 3`, monomially equivalent codes have the same hull dimension. -/
theorem hullDim_eq_of_isMonomialEquivalent_zmod_three
    {C : Submodule (ZMod 3) (ι → ZMod 3)} {D : Submodule (ZMod 3) (κ → ZMod 3)}
    (hCD : TauCeti.IsMonomialEquivalent C D) :
    C.hullDim = D.hullDim :=
  hullDim_eq_of_isMonomialEquivalent_of_forall_units_sq_eq_one (by decide) hCD

/-- Over `ZMod 3`, a code is pure LCD if and only if it is LCD. -/
@[simp]
theorem isPureLCD_iff_isLCD_zmod_three (C : Submodule (ZMod 3) (ι → ZMod 3)) :
    C.IsPureLCD ↔ C.IsLCD :=
  isPureLCD_iff_isLCD_of_forall_units_sq_eq_one (by decide) C

end PureLCD

end Submodule

namespace TauCeti

/-- Monomially equivalent codes are simultaneously pure LCD or not pure LCD. -/
theorem IsMonomialEquivalent.isPureLCD_iff {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]
    {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (hCD : IsMonomialEquivalent C D) :
    C.IsPureLCD ↔ D.IsPureLCD :=
  ⟨Submodule.IsPureLCD.of_isMonomialEquivalent hCD,
    Submodule.IsPureLCD.of_isMonomialEquivalent hCD.symm⟩

end TauCeti

/-! #### Open conjecture predicate (Maouche 2023, Conjecture 4.1) and the `k = 1` theorem -/

namespace Submodule

section MaoucheConjecture

/-- **Maouche's even-characteristic pure-LCD conjecture at fixed parameters `(F, n, k)`**
(Y. Maouche, *Pure LCD codes*, Finite Fields Appl. **89** (2023), 102204, Conjecture 4.1):
every `k`-dimensional linear code `C ≤ (Fin n → F)` with minimum Hamming distance at least `2` is
not pure LCD. -/
def EvenCharNoPureLCDConjectureFor (F : Type*) [Field F] [DecidableEq F] (n k : ℕ) : Prop :=
  ∀ C : Submodule F (Fin n → F),
    Module.finrank F C = k → 2 ≤ (C : Set (Fin n → F)).hammingMinDist → ¬ C.IsPureLCD

/-- **Maouche's even-characteristic pure-LCD conjecture**
(Y. Maouche, *Pure LCD codes*, Finite Fields Appl. **89** (2023), 102204, Conjecture 4.1):
for every integer `t > 1`, every finite field `F` of cardinality `2 ^ t`, and all integers
`1 ≤ k < n`, no `[n, k, d ≥ 2]` linear code over `F` is pure LCD. -/
def EvenCharNoPureLCDConjecture : Prop :=
  ∀ (t : ℕ), 1 < t →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F = 2 ^ t →
        ∀ (n k : ℕ), 1 ≤ k → k < n → EvenCharNoPureLCDConjectureFor F n k

/-- Definitional unfolding of `Submodule.EvenCharNoPureLCDConjectureFor`. -/
theorem evenCharNoPureLCDConjectureFor_def (F : Type*) [Field F] [DecidableEq F] (n k : ℕ) :
    EvenCharNoPureLCDConjectureFor F n k ↔
      ∀ C : Submodule F (Fin n → F),
        Module.finrank F C = k → 2 ≤ (C : Set (Fin n → F)).hammingMinDist → ¬ C.IsPureLCD :=
  Iff.rfl

/-- Definitional unfolding of `Submodule.EvenCharNoPureLCDConjecture`. -/
theorem evenCharNoPureLCDConjecture_def :
    EvenCharNoPureLCDConjecture ↔
      ∀ (t : ℕ), 1 < t →
        ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
          Fintype.card F = 2 ^ t →
            ∀ (n k : ℕ), 1 ≤ k → k < n → EvenCharNoPureLCDConjectureFor F n k :=
  Iff.rfl

section DimOne

variable {F ι : Type*} [Field F] [CharP F 2]

/-- In characteristic `2`, the self-dot-product `y ⬝ᵥ y` of any word `y : ι → F` equals the square
of the sum of its coordinates. -/
private lemma dotProduct_self_eq_sum_sq_of_char_two [Fintype ι] (y : ι → F) :
    y ⬝ᵥ y = (∑ i : ι, y i) ^ 2 := by
  have hsq : ∀ i : ι, y i * y i = (frobenius F 2) (y i) := fun i ↦ (sq (y i)).symm
  change ∑ i : ι, y i * y i = (frobenius F 2) (∑ i : ι, y i)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hsq i

/-- Over a field `F` of characteristic `2` containing an element `a` with `a ≠ 0` and `a ≠ 1`, any
finite subset `S : Finset ι` of cardinality at least `2` supports a unit assignment `v : ι → Fˣ`
whose values on `S` sum to `0`. -/
private lemma exists_units_sum_eq_zero_of_two_le_card {S : Finset ι} (hS : 2 ≤ S.card)
    {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ∃ v : ι → Fˣ, ∑ i ∈ S, (v i : F) = 0 := by
  classical
  have h1 : 1 < S.card := hS
  obtain ⟨i₀, i₁, hi₀, hi₁, hij⟩ := Finset.one_lt_card_iff.mp h1
  let R : Finset ι := (S.erase i₀).erase i₁
  have hi₁_erase : i₁ ∈ S.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, hi₁⟩
  have hsum_decomp : ∀ f : ι → F, ∑ i ∈ S, f i = f i₀ + (f i₁ + ∑ i ∈ R, f i) := by
    intro f
    rw [← Finset.add_sum_erase S f hi₀, ← Finset.add_sum_erase (S.erase i₀) f hi₁_erase]
  let s : F := ∑ i ∈ R, (1 : F)
  by_cases hs : s = 0
  · refine ⟨fun _ ↦ 1, ?_⟩
    rw [hsum_decomp]
    change (1 : F) + ((1 : F) + s) = 0
    rw [hs, add_zero, CharTwo.add_self_eq_zero]
  · have ha1' : a + 1 ≠ 0 := by
      intro h
      apply ha1
      calc a = a + (1 + 1) := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (a + 1) + 1 := by ring
        _ = 1 := by rw [h, zero_add]
    have has0 : a * s ≠ 0 := mul_ne_zero ha0 hs
    have has1 : (a + 1) * s ≠ 0 := mul_ne_zero ha1' hs
    let u₀ : Fˣ := Units.mk0 ((a + 1) * s) has1
    let u₁ : Fˣ := Units.mk0 (a * s) has0
    let v : ι → Fˣ := fun i ↦ if i = i₀ then u₀ else if i = i₁ then u₁ else 1
    refine ⟨v, ?_⟩
    rw [hsum_decomp]
    have hv₀ : (v i₀ : F) = (a + 1) * s := by simp [v, u₀]
    have hv₁ : (v i₁ : F) = a * s := by simp [v, hij.symm, u₁]
    have hvR : ∑ i ∈ R, (v i : F) = s := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [v, hi0, hi1]
    rw [hv₀, hv₁, hvR]
    calc (a + 1) * s + (a * s + s)
        = (a * s + a * s) + (s + s) := by ring
      _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

variable [DecidableEq F] [Fintype ι]

/-- **Unconditional `k = 1` self-orthogonal scaling theorem**: over any field `F` of characteristic
`2` containing an element `a ∉ {0, 1}`, every `1`-dimensional linear code `C ≤ (ι → F)` with
minimum Hamming distance at least `2` admits a unit diagonal scaling `u : ι → Fˣ` such that
`C.unitDiagScale u` is self-orthogonal and has hull dimension `1`. -/
theorem exists_unitDiagScale_isSelfOrthogonal_of_finrank_eq_one_of_two_le_hammingMinDist
    {C : Submodule F (ι → F)} (hdim : Module.finrank F C = 1)
    (hd : 2 ≤ (C : Set (ι → F)).hammingMinDist)
    (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) :
    ∃ u : ι → Fˣ, (C.unitDiagScale u).IsSelfOrthogonal ∧ (C.unitDiagScale u).hullDim = 1 := by
  classical
  obtain ⟨a, ha0, ha1⟩ := hF
  obtain ⟨⟨x, hxC⟩, hx0, hspan⟩ := finrank_eq_one_iff'.mp hdim
  have hx_ne : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  have hC_eq : C = Submodule.span F {x} := by
    apply le_antisymm
    · intro w hw
      obtain ⟨c, hc⟩ := hspan ⟨w, hw⟩
      rw [Submodule.mem_span_singleton]
      exact ⟨c, congrArg Subtype.val hc⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hxC
  have hwt : 2 ≤ hammingNorm x :=
    hd.trans (Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx_ne)
  let S : Finset ι := Finset.univ.filter fun i ↦ x i ≠ 0
  have hScard : 2 ≤ S.card := hwt
  obtain ⟨v, hvsum⟩ := exists_units_sum_eq_zero_of_two_le_card hScard ha0 ha1
  let w : ι → Fˣ := fun i ↦ if h : x i ≠ 0 then Units.mk0 (x i) h else 1
  let u : ι → Fˣ := fun i ↦ v i * (w i)⁻¹
  let y : ι → F := TauCeti.monomialEquiv u (Equiv.refl ι) x
  have hy_sum : ∑ i : ι, y i = 0 := by
    have hsplit : ∑ i : ι, y i = ∑ i ∈ S, y i := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_).symm
      have hxi : x i = 0 := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hiS
      simp [y, hxi]
    rw [hsplit, ← hvsum]
    refine Finset.sum_congr rfl fun i hiS ↦ ?_
    have hxi : x i ≠ 0 := (Finset.mem_filter.mp hiS).2
    have hwi : (w i : F) = x i := by simp [w, hxi]
    calc y i = (v i : F) * (((w i)⁻¹ : Fˣ) : F) * x i := by
          simp [y, u, mul_assoc]
      _ = (v i : F) * ((((w i)⁻¹ : Fˣ) : F) * (w i : F)) := by rw [hwi, mul_assoc]
      _ = (v i : F) := by simp
  have hy_dot : y ⬝ᵥ y = 0 := by
    rw [dotProduct_self_eq_sum_sq_of_char_two, hy_sum, sq, mul_zero]
  have hscale_span : C.unitDiagScale u = Submodule.span F {y} := by
    rw [unitDiagScale_def, hC_eq, LinearMap.map_span, Set.image_singleton]
    rfl
  have hSO : (C.unitDiagScale u).IsSelfOrthogonal := by
    rw [hscale_span, isSelfOrthogonal_iff]
    intro z₁ hz₁ z₂ hz₂
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hz₂
    rw [smul_dotProduct, dotProduct_smul, hy_dot, smul_zero, smul_zero]
  refine ⟨u, hSO, ?_⟩
  rw [hSO.hullDim_eq_finrank, finrank_unitDiagScale, hdim]

/-- **Unconditional `k = 1` resolution of Maouche's conjecture**: over any field `F` of
characteristic `2` with more than two elements (`∃ a : F, a ≠ 0 ∧ a ≠ 1`), no `1`-dimensional
linear code `C ≤ (ι → F)` with minimum Hamming distance at least `2` is pure LCD. -/
theorem not_isPureLCD_of_finrank_eq_one_of_two_le_hammingMinDist
    {C : Submodule F (ι → F)} (hdim : Module.finrank F C = 1)
    (hd : 2 ≤ (C : Set (ι → F)).hammingMinDist)
    (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) :
    ¬ C.IsPureLCD := by
  obtain ⟨u, _, hhull⟩ :=
    exists_unitDiagScale_isSelfOrthogonal_of_finrank_eq_one_of_two_le_hammingMinDist hdim hd hF
  rw [isPureLCD_iff_forall_hullDim_eq_zero]
  intro h
  have := h u
  omega

end DimOne

/-- Over any finite field `F` of cardinality `2 ^ t` with `1 < t`,
`EvenCharNoPureLCDConjectureFor F n 1` holds unconditionally for every block length `n`. -/
theorem evenCharNoPureLCDConjectureFor_one {t : ℕ} (ht : 1 < t)
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (hcard : Fintype.card F = 2 ^ t) (n : ℕ) :
    EvenCharNoPureLCDConjectureFor F n 1 := by
  obtain ⟨m, hp, hpm⟩ := FiniteField.card F (ringChar F)
  have hchar : ringChar F = 2 := by
    have hdvd : ringChar F ∣ 2 ^ t := by
      rw [← hcard, hpm]
      exact dvd_pow_self (ringChar F) m.ne_zero
    have hdvd2 : ringChar F ∣ 2 := hp.dvd_of_dvd_pow hdvd
    have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
    have hge : 2 ≤ ringChar F := hp.two_le
    omega
  have : CharP F 2 := by
    rw [← hchar]
    exact ringChar.charP F
  have hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
    have h4 : 4 ≤ Fintype.card F := by
      rw [hcard]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
    have hlt : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
      have hle : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]
      omega
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha.1, ha.2⟩
  intro C hdim hd
  exact not_isPureLCD_of_finrank_eq_one_of_two_le_hammingMinDist hdim hd hF

end MaoucheConjecture

end Submodule

/-! ### 4. Symplectic phase space and CSS entanglement-assisted quantum error-correcting codes -/

namespace TauCeti

section SymplecticPhaseSpace

section RingSymplectic

variable {F ι : Type*} [Ring F] [Fintype ι]

/-- The standard symplectic pairing `u.1 ⬝ᵥ v.2 - u.2 ⬝ᵥ v.1` on the `2n`-dimensional phase
space `(ι → F) × (ι → F)` over any ring `F`. -/
@[expose] def symplecticPairing (u v : (ι → F) × (ι → F)) : F := u.1 ⬝ᵥ v.2 - u.2 ⬝ᵥ v.1

/-- Definitional unfolding of `TauCeti.symplecticPairing`. -/
theorem symplecticPairing_def (u v : (ι → F) × (ι → F)) :
    symplecticPairing u v = u.1 ⬝ᵥ v.2 - u.2 ⬝ᵥ v.1 := rfl

end RingSymplectic

section CommRingSymplectic

variable {F ι : Type*} [CommRing F] [Fintype ι]

/-- The standard symplectic bilinear form on the `2n`-dimensional phase space `(ι → F) × (ι → F)`,
defined by `symplecticForm u v = u.1 ⬝ᵥ v.2 - u.2 ⬝ᵥ v.1`. -/
@[expose] def symplecticForm : LinearMap.BilinForm F ((ι → F) × (ι → F)) :=
  (dotProductBilin F F).compl₁₂ (LinearMap.fst F (ι → F) (ι → F))
      (LinearMap.snd F (ι → F) (ι → F)) -
    (dotProductBilin F F).compl₁₂ (LinearMap.snd F (ι → F) (ι → F))
      (LinearMap.fst F (ι → F) (ι → F))

/-- Explicit evaluation of `TauCeti.symplecticForm`. -/
@[simp, grind =]
theorem symplecticForm_apply (u v : (ι → F) × (ι → F)) :
    symplecticForm u v = u.1 ⬝ᵥ v.2 - u.2 ⬝ᵥ v.1 := rfl

/-- Identification of `TauCeti.symplecticForm` with `TauCeti.symplecticPairing`. -/
theorem symplecticForm_eq_symplecticPairing (u v : (ι → F) × (ι → F)) :
    symplecticForm u v = symplecticPairing u v := rfl

/-- `TauCeti.symplecticForm` is alternating: `symplecticForm u u = 0` for every phase-space vector
`u`. -/
theorem isAlt_symplecticForm :
    (symplecticForm : LinearMap.BilinForm F ((ι → F) × (ι → F))).IsAlt := fun u ↦ by
  simp [symplecticForm_apply, dotProduct_comm u.1 u.2]

/-- `TauCeti.symplecticForm` is reflexive (`symplecticForm u v = 0 ↔ symplecticForm v u = 0`). -/
theorem isRefl_symplecticForm :
    (symplecticForm : LinearMap.BilinForm F ((ι → F) × (ι → F))).IsRefl :=
  isAlt_symplecticForm.isRefl

/-- `TauCeti.symplecticForm` is nondegenerate on `(ι → F) × (ι → F)`. -/
theorem nondegenerate_symplecticForm :
    (symplecticForm : LinearMap.BilinForm F ((ι → F) × (ι → F))).Nondegenerate := by
  have hleft : (symplecticForm : LinearMap.BilinForm F ((ι → F) × (ι → F))).SeparatingLeft := by
    intro u hu
    ext i
    · exact congrFun (dotProduct_eq_zero_iff.mp fun y ↦ by simpa using hu (0, y)) i
    · exact congrFun (dotProduct_eq_zero_iff.mp fun x ↦ by simpa using hu (x, 0)) i
  exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ isRefl_symplecticForm u v (hv u)⟩

/-- The *symplectic dual* `S^⊥s` of a phase-space submodule `S ≤ (ι → F) × (ι → F)` is its
orthogonal complement with respect to `TauCeti.symplecticForm`. -/
@[expose] def symplecticDual (S : Submodule F ((ι → F) × (ι → F))) :
    Submodule F ((ι → F) × (ι → F)) := S.orthogonalBilin symplecticForm

/-- The *symplectic hull* of a phase-space submodule `S ≤ (ι → F) × (ι → F)` is the intersection
`S ⊓ symplecticDual S`. -/
@[expose] def symplecticHull (S : Submodule F ((ι → F) × (ι → F))) :
    Submodule F ((ι → F) × (ι → F)) := S ⊓ symplecticDual S

/-- Membership in `TauCeti.symplecticDual S`. -/
@[simp, grind =]
theorem mem_symplecticDual {S : Submodule F ((ι → F) × (ι → F))} {v : (ι → F) × (ι → F)} :
    v ∈ symplecticDual S ↔ ∀ u ∈ S, symplecticForm u v = 0 := Iff.rfl

/-- Definitional unfolding of `TauCeti.symplecticHull`. -/
theorem symplecticHull_def (S : Submodule F ((ι → F) × (ι → F))) :
    symplecticHull S = S ⊓ symplecticDual S := rfl

/-- Membership in `TauCeti.symplecticHull S`. -/
@[simp, grind =]
theorem mem_symplecticHull {S : Submodule F ((ι → F) × (ι → F))} {v : (ι → F) × (ι → F)} :
    v ∈ symplecticHull S ↔ v ∈ S ∧ v ∈ symplecticDual S := Iff.rfl

/-- A phase-space submodule `S ≤ (ι → F) × (ι → F)` is *symplectic self-orthogonal* when
`S ≤ symplecticDual S`. -/
@[expose] def IsSymplecticSelfOrthogonal (S : Submodule F ((ι → F) × (ι → F))) : Prop :=
  S ≤ symplecticDual S

/-- Definitional unfolding of `TauCeti.IsSymplecticSelfOrthogonal`. -/
theorem isSymplecticSelfOrthogonal_def (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticSelfOrthogonal S ↔ S ≤ symplecticDual S := Iff.rfl

/-- A phase-space submodule `S ≤ (ι → F) × (ι → F)` is *symplectic self-dual* when
`S = symplecticDual S`. -/
@[expose] def IsSymplecticSelfDual (S : Submodule F ((ι → F) × (ι → F))) : Prop :=
  S = symplecticDual S

/-- Definitional unfolding of `TauCeti.IsSymplecticSelfDual`. -/
theorem isSymplecticSelfDual_def (S : Submodule F ((ι → F) × (ι → F))) :
    IsSymplecticSelfDual S ↔ S = symplecticDual S := Iff.rfl

end CommRingSymplectic

section SymplecticWeight

variable {F ι : Type*} [Zero F] [Fintype ι] [DecidableEq F]

/-- The *symplectic weight* of a phase-space vector `u : (ι → F) × (ι → F)` is the Hamming weight of
the bundled coordinate word `fun i ↦ (u.1 i, u.2 i) : ι → F × F`, counting coordinates `i` where
`(u.1 i, u.2 i) ≠ (0, 0)`. -/
@[expose] def symplecticWeight (u : (ι → F) × (ι → F)) : ℕ := hammingNorm fun i ↦ (u.1 i, u.2 i)

/-- Definitional unfolding of `TauCeti.symplecticWeight`. -/
theorem symplecticWeight_def (u : (ι → F) × (ι → F)) :
    symplecticWeight u = hammingNorm fun i ↦ (u.1 i, u.2 i) := rfl

/-- The zero phase-space vector has symplectic weight `0`. -/
@[simp]
theorem symplecticWeight_zero : symplecticWeight (0 : (ι → F) × (ι → F)) = 0 := hammingNorm_zero

/-- A phase-space vector has symplectic weight `0` if and only if it is the zero vector. -/
@[simp]
theorem symplecticWeight_eq_zero_iff {u : (ι → F) × (ι → F)} :
    symplecticWeight u = 0 ↔ u = 0 := by
  rw [symplecticWeight_def, hammingNorm_eq_zero]
  exact ⟨fun h ↦ Prod.ext (funext fun i ↦ congrArg Prod.fst (congrFun h i))
    (funext fun i ↦ congrArg Prod.snd (congrFun h i)), fun h ↦ h ▸ rfl⟩

/-- The Hamming weight of `u.1` is at most the symplectic weight of `u`. -/
theorem hammingNorm_fst_le_symplecticWeight (u : (ι → F) × (ι → F)) :
    hammingNorm u.1 ≤ symplecticWeight u := by
  rw [hammingNorm, symplecticWeight_def, hammingNorm]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun h ↦ hi (congrArg Prod.fst h)

/-- The Hamming weight of `u.2` is at most the symplectic weight of `u`. -/
theorem hammingNorm_snd_le_symplecticWeight (u : (ι → F) × (ι → F)) :
    hammingNorm u.2 ≤ symplecticWeight u := by
  rw [hammingNorm, symplecticWeight_def, hammingNorm]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun h ↦ hi (congrArg Prod.snd h)

/-- The symplectic weight of `(x, 0)` equals the Hamming weight of `x`. -/
@[simp]
theorem symplecticWeight_inl (x : ι → F) :
    symplecticWeight (x, (0 : ι → F)) = hammingNorm x := by
  rw [symplecticWeight_def, hammingNorm, hammingNorm]
  congr 1; ext i; simp [Prod.ext_iff]

/-- The symplectic weight of `(0, y)` equals the Hamming weight of `y`. -/
@[simp]
theorem symplecticWeight_inr (y : ι → F) :
    symplecticWeight ((0 : ι → F), y) = hammingNorm y := by
  rw [symplecticWeight_def, hammingNorm, hammingNorm]
  congr 1; ext i; simp [Prod.ext_iff]

end SymplecticWeight

section SymplecticMinDist

variable {β ι : Type*} [Fintype ι] [DecidableEq β]

/-- The *symplectic minimum distance* of a phase-space code `C ⊆ (ι → β) × (ι → β)`, defined as the
Hamming minimum distance of the bundled word image `fun i ↦ (u.1 i, u.2 i)` in `ι → β × β`. -/
@[expose] noncomputable def symplecticMinDist (C : Set ((ι → β) × (ι → β))) : ℕ :=
  ((fun u : (ι → β) × (ι → β) ↦ fun i ↦ (u.1 i, u.2 i)) '' C).hammingMinDist

/-- Definitional unfolding of `TauCeti.symplecticMinDist`. -/
theorem symplecticMinDist_def (C : Set ((ι → β) × (ι → β))) :
    symplecticMinDist C =
      ((fun u : (ι → β) × (ι → β) ↦ fun i ↦ (u.1 i, u.2 i)) '' C).hammingMinDist := rfl

end SymplecticMinDist

section FieldSymplectic

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Taking the symplectic dual twice recovers the original phase-space submodule. -/
@[simp]
theorem symplecticDual_symplecticDual (S : Submodule F ((ι → F) × (ι → F))) :
    symplecticDual (symplecticDual S) = S :=
  LinearMap.BilinForm.orthogonal_orthogonal nondegenerate_symplecticForm isRefl_symplecticForm S

/-- The symplectic dual of a Cartesian product `C₁.prod C₂` of classical codes is
`C₂.euclideanDual.prod C₁.euclideanDual`. -/
@[simp]
theorem symplecticDual_prod (C₁ C₂ : Submodule F (ι → F)) :
    symplecticDual (C₁.prod C₂) = C₂.euclideanDual.prod C₁.euclideanDual := by
  ext ⟨v₁, v₂⟩
  simp only [mem_symplecticDual, Submodule.mem_prod, Prod.forall, symplecticForm_apply,
    Submodule.mem_euclideanDual]
  constructor
  · intro h
    refine ⟨fun u₂ hu₂ ↦ ?_, fun u₁ hu₁ ↦ ?_⟩
    · have h0 := h 0 u₂ ⟨C₁.zero_mem, hu₂⟩
      simpa using h0
    · have h0 := h u₁ 0 ⟨hu₁, C₂.zero_mem⟩
      simpa using h0
  · rintro ⟨hv₁, hv₂⟩ u₁ u₂ ⟨hu₁, hu₂⟩
    rw [hv₂ u₁ hu₁, hv₁ u₂ hu₂, sub_self]

/-- The symplectic hull of a Cartesian product `C₁.prod C₂` of classical codes is
`(C₁ ⊓ C₂.euclideanDual).prod (C₂ ⊓ C₁.euclideanDual)`. -/
@[simp]
theorem symplecticHull_prod (C₁ C₂ : Submodule F (ι → F)) :
    symplecticHull (C₁.prod C₂) =
      (C₁ ⊓ C₂.euclideanDual).prod (C₂ ⊓ C₁.euclideanDual) := by
  ext ⟨v₁, v₂⟩
  simp [symplecticHull_def, Submodule.mem_prod, and_left_comm, and_assoc]

/-! #### CSS entanglement-assisted quantum error-correcting codes -/

/-- The number of pre-shared entanglement pairs (*ebits*) required by the EAQECC stabilizer
submodule `S ≤ (ι → F) × (ι → F)`:
`c = (Module.finrank F S - Module.finrank F (symplecticHull S)) / 2`. -/
noncomputable def eaqeccEbits (S : Submodule F ((ι → F) × (ι → F))) : ℕ :=
  (Module.finrank F S - Module.finrank F (symplecticHull S)) / 2

/-- The number of logical qudits encoded by the EAQECC stabilizer submodule
`S ≤ (ι → F) × (ι → F)`:
`k_Q = (Module.finrank F (symplecticDual S) - Module.finrank F (symplecticHull S)) / 2`. -/
noncomputable def eaqeccLogicalDim (S : Submodule F ((ι → F) × (ι → F))) : ℕ :=
  (Module.finrank F (symplecticDual S) - Module.finrank F (symplecticHull S)) / 2

/-- The symplectic minimum distance of the EAQECC with stabilizer submodule `S`, defined as
`symplecticMinDist (symplecticDual S : Set ((ι → F) × (ι → F)))`. -/
noncomputable def eaqeccMinDist [DecidableEq F] (S : Submodule F ((ι → F) × (ι → F))) : ℕ :=
  symplecticMinDist (symplecticDual S : Set ((ι → F) × (ι → F)))

/-- An EAQECC with stabilizer submodule `S` is **entanglement-assisted quantum MDS**
(`IsEAQECCMDS`) if `symplecticDual S ≠ ⊥` and its parameters attain the quantum Singleton bound
with equality: `eaqeccLogicalDim S + 2 * eaqeccMinDist S = Fintype.card ι + eaqeccEbits S + 2`. -/
def IsEAQECCMDS [DecidableEq F] (S : Submodule F ((ι → F) × (ι → F))) : Prop :=
  symplecticDual S ≠ ⊥ ∧
    eaqeccLogicalDim S + 2 * eaqeccMinDist S = Fintype.card ι + eaqeccEbits S + 2

/-- Definitional unfolding of `TauCeti.IsEAQECCMDS`. -/
theorem isEAQECCMDS_def [DecidableEq F] (S : Submodule F ((ι → F) × (ι → F))) :
    IsEAQECCMDS S ↔
      symplecticDual S ≠ ⊥ ∧
        eaqeccLogicalDim S + 2 * eaqeccMinDist S = Fintype.card ι + eaqeccEbits S + 2 :=
  Iff.rfl

/-- The symmetric **Calderbank–Shor–Steane (CSS) EAQECC** attached to a classical linear code
`C : LinearCode F ι`, with stabilizer submodule `C.euclideanDual.prod C.euclideanDual`. -/
def cssEAQECC (C : LinearCode F ι) : Submodule F ((ι → F) × (ι → F)) :=
  C.euclideanDual.prod C.euclideanDual

/-- Definitional unfolding of `TauCeti.cssEAQECC`. -/
theorem cssEAQECC_def (C : LinearCode F ι) :
    cssEAQECC C = C.euclideanDual.prod C.euclideanDual := by
  rfl

/-- The symplectic dual of `cssEAQECC C` is `C.prod C`. -/
@[simp]
theorem symplecticDual_cssEAQECC (C : LinearCode F ι) :
    symplecticDual (cssEAQECC C) = C.prod C := by
  rw [cssEAQECC_def, symplecticDual_prod, Submodule.euclideanDual_euclideanDual]

/-- The symplectic hull of `cssEAQECC C` is `C.euclideanHull.prod C.euclideanHull`. -/
@[simp]
theorem symplecticHull_cssEAQECC (C : LinearCode F ι) :
    symplecticHull (cssEAQECC C) = C.euclideanHull.prod C.euclideanHull := by
  rw [cssEAQECC_def, symplecticHull_prod, Submodule.euclideanDual_euclideanDual,
    inf_comm, ← Submodule.euclideanHull_def]

/-- The logical qudit dimension of `cssEAQECC C` is `Module.finrank F C - C.hullDim`. -/
@[simp]
theorem eaqeccLogicalDim_cssEAQECC (C : LinearCode F ι) :
    eaqeccLogicalDim (cssEAQECC C) = Module.finrank F C - C.hullDim := by
  rw [eaqeccLogicalDim, symplecticDual_cssEAQECC, symplecticHull_cssEAQECC,
    (Submodule.prodEquiv C C).finrank_eq, Module.finrank_prod, ← two_mul,
    (Submodule.prodEquiv C.euclideanHull C.euclideanHull).finrank_eq, Module.finrank_prod,
    ← two_mul, ← Submodule.hullDim_def, ← Nat.mul_sub]
  exact Nat.mul_div_right _ two_pos

/-- The number of pre-shared ebits required by `cssEAQECC C` is
`Fintype.card ι - Module.finrank F C - C.hullDim`. -/
@[simp]
theorem eaqeccEbits_cssEAQECC (C : LinearCode F ι) :
    eaqeccEbits (cssEAQECC C) = Fintype.card ι - Module.finrank F C - C.hullDim := by
  have hdual : Module.finrank F C.euclideanDual = Fintype.card ι - Module.finrank F C := by
    have := Submodule.finrank_add_finrank_euclideanDual C
    omega
  rw [eaqeccEbits, symplecticHull_cssEAQECC, cssEAQECC_def,
    (Submodule.prodEquiv C.euclideanDual C.euclideanDual).finrank_eq, Module.finrank_prod,
    ← two_mul, (Submodule.prodEquiv C.euclideanHull C.euclideanHull).finrank_eq,
    Module.finrank_prod, ← two_mul, hdual, ← Submodule.hullDim_def, ← Nat.mul_sub]
  exact Nat.mul_div_right _ two_pos

/-- The symplectic minimum distance of `cssEAQECC C` equals the classical minimum Hamming distance
of `C`. -/
@[simp]
theorem eaqeccMinDist_cssEAQECC [DecidableEq F] (C : LinearCode F ι) :
    eaqeccMinDist (cssEAQECC C) = (C : Set (ι → F)).hammingMinDist := by
  rw [eaqeccMinDist, symplecticDual_cssEAQECC]
  let φ : ((ι → F) × (ι → F)) →ₗ[F] (ι → F × F) :=
    { toFun := fun u i ↦ (u.1 i, u.2 i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    ext i
    · exact congrArg Prod.fst (congrFun huv i)
    · exact congrArg Prod.snd (congrFun huv i)
  change (((C.prod C).map φ : Submodule F (ι → F × F)) : Set (ι → F × F)).hammingMinDist =
    (C : Set (ι → F)).hammingMinDist
  by_cases hC : C = ⊥
  · subst hC
    have hbot : (⊥ : Submodule F (ι → F)).prod (⊥ : Submodule F (ι → F)) = ⊥ := by
      ext ⟨x, y⟩
      simp
    rw [hbot, Submodule.map_bot]
    simp [Set.hammingMinDist_eq_zero_of_subsingleton Set.subsingleton_singleton]
  · have hprod_ne : (C.prod C).map φ ≠ ⊥ := by
      intro hbot
      apply hC
      rw [eq_bot_iff]
      intro x hx
      have hmem : φ (x, 0) ∈ (⊥ : Submodule F (ι → F × F)) :=
        hbot ▸ Submodule.mem_map_of_mem (Submodule.mem_prod.mpr ⟨hx, C.zero_mem⟩)
      rw [Submodule.mem_bot] at hmem ⊢
      exact (Prod.mk.inj (hφ_inj (hmem.trans φ.map_zero.symm))).1
    have hC_add : C.toAddSubgroup ≠ ⊥ :=
      fun h ↦ hC (Submodule.toAddSubgroup_injective h)
    have hprod_add : ((C.prod C).map φ).toAddSubgroup ≠ ⊥ :=
      fun h ↦ hprod_ne (Submodule.toAddSubgroup_injective h)
    apply le_antisymm
    · obtain ⟨x, hxC, hx0, hxd⟩ :=
        Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) hC_add
      rw [Submodule.coe_toAddSubgroup] at hxd
      have hmem : φ (x, 0) ∈ (C.prod C).map φ :=
        Submodule.mem_map_of_mem (Submodule.mem_prod.mpr ⟨hxC, C.zero_mem⟩)
      have hne : φ (x, 0) ≠ 0 := fun h ↦ hx0 (Prod.mk.inj (hφ_inj (h.trans φ.map_zero.symm))).1
      have hle := Set.hammingMinDist_le_hammingNorm ((C.prod C).map φ).zero_mem hmem hne
      have hwt : hammingNorm (φ (x, 0)) = hammingNorm x := symplecticWeight_inl x
      rw [hwt, hxd] at hle
      exact hle
    · rw [← Submodule.coe_toAddSubgroup ((C.prod C).map φ),
        Set.le_hammingMinDist_iff_hammingNorm hprod_add]
      rintro _ ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, rfl⟩ hne
      have hu_ne : (u₁, u₂) ≠ 0 := fun h ↦ hne (by rw [h, map_zero])
      by_cases hu₁0 : u₁ = 0
      · have hu₂0 : u₂ ≠ 0 := fun h ↦ hu_ne (Prod.ext hu₁0 h)
        exact (Set.hammingMinDist_le_hammingNorm C.zero_mem hu₂ hu₂0).trans
          (hammingNorm_snd_le_symplecticWeight (u₁, u₂))
      · exact (Set.hammingMinDist_le_hammingNorm C.zero_mem hu₁ hu₁0).trans
          (hammingNorm_fst_le_symplecticWeight (u₁, u₂))

/-- The CSS EAQECC `cssEAQECC C` is entanglement-assisted quantum MDS if and only if the underlying
classical code `C` is MDS. -/
@[simp]
theorem isEAQECCMDS_cssEAQECC_iff [DecidableEq F] (C : LinearCode F ι) :
    IsEAQECCMDS (cssEAQECC C) ↔ IsMDS C := by
  rw [isEAQECCMDS_def, isMDS_def, symplecticDual_cssEAQECC, eaqeccLogicalDim_cssEAQECC,
    eaqeccEbits_cssEAQECC, eaqeccMinDist_cssEAQECC]
  have hbot : C.prod C ≠ ⊥ ↔ C ≠ ⊥ := by
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [eq_bot_iff] at h ⊢
      intro x hx
      have : (x, (0 : ι → F)) ∈ (⊥ : Submodule F ((ι → F) × (ι → F))) :=
        h (Submodule.mem_prod.mpr ⟨hx, C.zero_mem⟩)
      simpa using this
    · subst h
      ext ⟨x, y⟩
      simp
  have hle1 : C.hullDim ≤ Module.finrank F C := C.hullDim_le_finrank
  have hle2 : C.hullDim ≤ Fintype.card ι - Module.finrank F C := by
    have h1 := C.hullDim_le_finrank_euclideanDual
    have h2 := Submodule.finrank_add_finrank_euclideanDual C
    omega
  have hdim : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [hbot]
  refine and_congr_right fun _ ↦ ?_
  omega

/-- Every classical MDS code `C` yields an entanglement-assisted quantum MDS code `cssEAQECC C`. -/
theorem IsMDS.isEAQECCMDS_cssEAQECC [DecidableEq F] {C : LinearCode F ι} (hC : IsMDS C) :
    IsEAQECCMDS (cssEAQECC C) :=
  (isEAQECCMDS_cssEAQECC_iff C).mpr hC

end FieldSymplectic

end SymplecticPhaseSpace

end TauCeti
