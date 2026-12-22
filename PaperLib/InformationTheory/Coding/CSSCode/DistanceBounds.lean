/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.CSSCode.Basic

/-!
# Symmetry and Distance-Bound Certificates for Binary CSS Codes

This module extends `QuantumCoding.CSSCode` (`PaperLib.InformationTheory.Coding.CSSCode.Basic`)
with CSS-duality swapping (`PaperLib.QuantumCoding.CSSCode.symm`), support-indicator
Hamming-weight identities, nontrivial logical-operator support-witness upper bounds on `xDist`,
`zDist`, and `dist` (both in `ℕ∞` and `ℕ`), and low-weight exclusion lower bounds, all proved
under standard Lean axioms.

## Main definitions

* `PaperLib.QuantumCoding.CSSCode.symm`: CSS duality swap exchanging `hX` and `hZ`.

## Main results

* `PaperLib.QuantumCoding.CSSCode.ofSupport_empty`,
  `PaperLib.QuantumCoding.CSSCode.hammingNorm_ofSupport`,
  `PaperLib.QuantumCoding.CSSCode.ofSupport_ne_zero_iff`,
  `PaperLib.QuantumCoding.CSSCode.ofSupport_eq_zero_iff`,
  `PaperLib.QuantumCoding.CSSCode.hammingNorm_ofSupport_pos_iff`: support-indicator zero and
  Hamming-weight characterizations.
* `PaperLib.QuantumCoding.CSSCode.commutes_symm`, `PaperLib.QuantumCoding.CSSCode.Commutes.symm`,
  `PaperLib.QuantumCoding.CSSCode.logicalDim_symm`,
  `PaperLib.QuantumCoding.CSSCode.logicalDim_le_card`,
  `PaperLib.QuantumCoding.CSSCode.xDistENat_symm`,
  `PaperLib.QuantumCoding.CSSCode.zDistENat_symm`,
  `PaperLib.QuantumCoding.CSSCode.distENat_symm`, `PaperLib.QuantumCoding.CSSCode.xDist_symm`,
  `PaperLib.QuantumCoding.CSSCode.zDist_symm`, `PaperLib.QuantumCoding.CSSCode.dist_symm`,
  `PaperLib.QuantumCoding.CSSCode.distENat_le_xDistENat`,
  `PaperLib.QuantumCoding.CSSCode.distENat_le_zDistENat`,
  `PaperLib.QuantumCoding.CSSCode.dist_le_xDist`,
  `PaperLib.QuantumCoding.CSSCode.dist_le_zDist`,
  `PaperLib.QuantumCoding.CSSCode.le_distENat_iff`,
  `PaperLib.QuantumCoding.CSSCode.one_le_xDistENat`,
  `PaperLib.QuantumCoding.CSSCode.one_le_zDistENat`,
  `PaperLib.QuantumCoding.CSSCode.one_le_distENat`,
  `PaperLib.QuantumCoding.CSSCode.Commutes.xDistENat_ne_top_iff_logicalDim_pos`,
  `PaperLib.QuantumCoding.CSSCode.Commutes.zDistENat_ne_top_iff_logicalDim_pos`,
  `PaperLib.QuantumCoding.CSSCode.Commutes.distENat_ne_top_iff_logicalDim_pos`: CSS duality
  symmetry and finiteness/monotonicity bounds.
* `PaperLib.QuantumCoding.CSSCode.xDist_le_hammingNorm`,
  `PaperLib.QuantumCoding.CSSCode.zDist_le_hammingNorm`,
  `PaperLib.QuantumCoding.CSSCode.xDistENat_le_card_of_ofSupport`,
  `PaperLib.QuantumCoding.CSSCode.xDist_le_card_of_ofSupport`,
  `PaperLib.QuantumCoding.CSSCode.zDistENat_le_card_of_ofSupport`,
  `PaperLib.QuantumCoding.CSSCode.zDist_le_card_of_ofSupport`,
  `PaperLib.QuantumCoding.CSSCode.distENat_le_card_of_ofSupport_x`,
  `PaperLib.QuantumCoding.CSSCode.distENat_le_card_of_ofSupport_z`,
  `PaperLib.QuantumCoding.CSSCode.dist_le_card_of_ofSupport_x`,
  `PaperLib.QuantumCoding.CSSCode.dist_le_card_of_ofSupport_z`,
  `PaperLib.QuantumCoding.CSSCode.distENat_le_min_card_of_ofSupport`,
  `PaperLib.QuantumCoding.CSSCode.dist_le_min_card_of_ofSupport`: support-witness upper bounds.
* `PaperLib.QuantumCoding.CSSCode.le_xDistENat_of_low_weight_subset`,
  `PaperLib.QuantumCoding.CSSCode.le_zDistENat_of_low_weight_subset`,
  `PaperLib.QuantumCoding.CSSCode.le_distENat_of_low_weight_subset`,
  `PaperLib.QuantumCoding.CSSCode.le_xDist_of_ne_top`,
  `PaperLib.QuantumCoding.CSSCode.le_zDist_of_ne_top`,
  `PaperLib.QuantumCoding.CSSCode.le_dist_of_ne_top`,
  `PaperLib.QuantumCoding.CSSCode.le_xDist_of_logicalDim_pos`,
  `PaperLib.QuantumCoding.CSSCode.le_zDist_of_logicalDim_pos`,
  `PaperLib.QuantumCoding.CSSCode.le_dist_of_logicalDim_pos`: low-weight exclusion lower bounds.

## References

* A. R. Calderbank and P. W. Shor, *Good quantum error-correcting codes exist*, Phys. Rev. A
  **54** (1996), 1098–1105, doi:10.1103/PhysRevA.54.1098.
* A. Steane, *Multiple-particle interference and quantum error correction*, Proc. R. Soc. Lond. A
  **452** (1996), 2551–2577, doi:10.1098/rspa.1996.0136.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library **16**, North-Holland, 1977, ISBN 0-444-85193-3,
  doi:10.1016/S0924-6509(08)X7030-8.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, ISBN 978-0-521-78280-7.
* Koki Okada, Kenta Kasai, *A Two-Branch Finite-Field Construction for Regular CSS LDPC Bases*,
  arXiv:2605.23894 (2026) (source licensed under CC BY 4.0).

## Tags

CSS code, quantum error correction, Hamming weight, code distance
-/

public section

open QuantumCoding (CSSCode)
open QuantumCoding.CSSCode
open TauCeti

namespace PaperLib.QuantumCoding.CSSCode

/-! ### Support indicator identities -/

section SupportIndicator

variable {Q : Type*}

/-- The support indicator of the empty finset is the zero binary vector. -/
@[simp]
theorem ofSupport_empty [DecidableEq Q] : ofSupport (∅ : Finset Q) = 0 := by
  ext i
  simp

/-- The Hamming weight of `ofSupport S` equals `S.card`. -/
@[simp]
theorem hammingNorm_ofSupport [Fintype Q] [DecidableEq Q] (S : Finset Q) :
    hammingNorm (ofSupport S) = S.card := by
  rw [← card_support_eq_hammingNorm, support_ofSupport]

/-- `ofSupport S` is nonzero if and only if `S` is nonempty. -/
theorem ofSupport_ne_zero_iff [DecidableEq Q] (S : Finset Q) :
    ofSupport S ≠ 0 ↔ S.Nonempty := by
  rw [ne_eq, funext_iff, not_forall]
  simp [Finset.Nonempty]

/-- `ofSupport S` is zero if and only if `S` is empty. -/
@[simp]
theorem ofSupport_eq_zero_iff [DecidableEq Q] (S : Finset Q) :
    ofSupport S = 0 ↔ S = ∅ := by
  rw [← not_iff_not, ← ne_eq, ofSupport_ne_zero_iff, ← Finset.ne_empty_iff_nonempty]

/-- The Hamming weight of `ofSupport S` is positive if and only if `S` is nonempty. -/
theorem hammingNorm_ofSupport_pos_iff [Fintype Q] [DecidableEq Q] (S : Finset Q) :
    0 < hammingNorm (ofSupport S) ↔ S.Nonempty := by
  rw [hammingNorm_ofSupport, Finset.card_pos]

end SupportIndicator

/-! ### CSS duality symmetry, finiteness, and basic bounds -/

section Symmetry

variable {Q C_X C_Z : Type*}

/-- Swap the `X` and `Z` check matrices of a CSS code `⟨C.hX, C.hZ⟩ ↦ ⟨C.hZ, C.hX⟩`. -/
@[expose] def symm (C : CSSCode Q C_X C_Z) : CSSCode Q C_Z C_X :=
  ⟨C.hZ, C.hX⟩

/-- Definitional unfolding of `PaperLib.QuantumCoding.CSSCode.symm`. -/
theorem symm_def (C : CSSCode Q C_X C_Z) : symm C = ⟨C.hZ, C.hX⟩ :=
  rfl

/-- The `X`-check matrix of `symm C` is `C.hZ`. -/
@[simp]
theorem symm_hX (C : CSSCode Q C_X C_Z) : (symm C).hX = C.hZ :=
  rfl

/-- The `Z`-check matrix of `symm C` is `C.hX`. -/
@[simp]
theorem symm_hZ (C : CSSCode Q C_X C_Z) : (symm C).hZ = C.hX :=
  rfl

/-- Swapping `X` and `Z` checks twice returns the original CSS code. -/
@[simp]
theorem symm_symm (C : CSSCode Q C_X C_Z) : symm (symm C) = C :=
  rfl

/-- Commutativity is preserved by swapping `X` and `Z` checks. -/
theorem commutes_symm [Fintype Q] (C : CSSCode Q C_X C_Z) :
    (symm C).Commutes ↔ C.Commutes := by
  rw [commutes_def, symm_hX, symm_hZ, ← commutes_iff_hZ_mul_hX_transpose]

/-- If `C.Commutes`, then `(symm C).Commutes`. -/
theorem Commutes.symm [Fintype Q] {C : CSSCode Q C_X C_Z} (hC : C.Commutes) :
    (symm C).Commutes :=
  (commutes_symm C).mpr hC

/-- Swapping `X` and `Z` checks leaves `logicalDim` unchanged. -/
theorem logicalDim_symm [Fintype Q] (C : CSSCode Q C_X C_Z) :
    (symm C).logicalDim = C.logicalDim := by
  rw [logicalDim_def, logicalDim_def, symm_hX, symm_hZ, Nat.sub_sub, add_comm, ← Nat.sub_sub]

/-- The logical dimension never exceeds the physical qubit count `Fintype.card Q`. -/
theorem logicalDim_le_card [Fintype Q] (C : CSSCode Q C_X C_Z) :
    C.logicalDim ≤ Fintype.card Q := by
  rw [logicalDim_def]
  omega

/-- The `X`-distance of `symm C` equals the `Z`-distance of `C` in `ℕ∞`. -/
theorem xDistENat_symm [Fintype Q] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    (symm C).xDistENat = C.zDistENat :=
  rfl

/-- The `Z`-distance of `symm C` equals the `X`-distance of `C` in `ℕ∞`. -/
theorem zDistENat_symm [Fintype Q] [Fintype C_X] (C : CSSCode Q C_X C_Z) :
    (symm C).zDistENat = C.xDistENat :=
  rfl

/-- Swapping `X` and `Z` checks leaves `distENat` unchanged. -/
theorem distENat_symm [Fintype Q] [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    (symm C).distENat = C.distENat := by
  rw [distENat_def, distENat_def, xDistENat_symm, zDistENat_symm, min_comm]

/-- The `ℕ`-valued `X`-distance of `symm C` equals the `Z`-distance of `C`. -/
theorem xDist_symm [Fintype Q] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    (symm C).xDist = C.zDist :=
  rfl

/-- The `ℕ`-valued `Z`-distance of `symm C` equals the `X`-distance of `C`. -/
theorem zDist_symm [Fintype Q] [Fintype C_X] (C : CSSCode Q C_X C_Z) :
    (symm C).zDist = C.xDist :=
  rfl

/-- Swapping `X` and `Z` checks leaves `dist` unchanged. -/
theorem dist_symm [Fintype Q] [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    (symm C).dist = C.dist := by
  rw [dist_def, dist_def, xDist_symm, zDist_symm, min_comm]

/-- `C.distENat` is at most `C.xDistENat`. -/
theorem distENat_le_xDistENat [Fintype Q] [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    C.distENat ≤ C.xDistENat :=
  min_le_left _ _

/-- `C.distENat` is at most `C.zDistENat`. -/
theorem distENat_le_zDistENat [Fintype Q] [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    C.distENat ≤ C.zDistENat :=
  min_le_right _ _

/-- `C.dist` is at most `C.xDist`. -/
theorem dist_le_xDist [Fintype Q] [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    C.dist ≤ C.xDist :=
  min_le_left _ _

/-- `C.dist` is at most `C.zDist`. -/
theorem dist_le_zDist [Fintype Q] [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    C.dist ≤ C.zDist :=
  min_le_right _ _

/-- Lower-bound characterization for `C.distENat`. -/
theorem le_distENat_iff [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : CSSCode Q C_X C_Z) (d : ℕ∞) :
    d ≤ C.distENat ↔
      (∀ v ∈ C.xNormalizerCode, v ∉ C.xStabilizerCode → d ≤ (hammingNorm v : ℕ∞)) ∧
      (∀ v ∈ C.zNormalizerCode, v ∉ C.zStabilizerCode → d ≤ (hammingNorm v : ℕ∞)) := by
  rw [distENat_def, le_min_iff, le_xDistENat_iff, le_zDistENat_iff]

/-- Every CSS code satisfies `(1 : ℕ∞) ≤ C.xDistENat`. -/
theorem one_le_xDistENat [Fintype Q] [Fintype C_X] (C : CSSCode Q C_X C_Z) :
    (1 : ℕ∞) ≤ C.xDistENat := by
  rw [le_xDistENat_iff]
  intro v _ hv2
  have hv0 : v ≠ 0 := fun h0 ↦ hv2 (h0 ▸ C.xStabilizerCode.zero_mem)
  exact Nat.cast_le.mpr (hammingNorm_pos_iff.mpr hv0)

/-- Every CSS code satisfies `(1 : ℕ∞) ≤ C.zDistENat`. -/
theorem one_le_zDistENat [Fintype Q] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    (1 : ℕ∞) ≤ C.zDistENat :=
  one_le_xDistENat (symm C)

/-- Every CSS code satisfies `(1 : ℕ∞) ≤ C.distENat`. -/
theorem one_le_distENat [Fintype Q] [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    (1 : ℕ∞) ≤ C.distENat :=
  le_min (one_le_xDistENat C) (one_le_zDistENat C)

/-- Under `C.Commutes`, `C.xDistENat ≠ ⊤` holds if and only if `0 < C.logicalDim`. -/
theorem Commutes.xDistENat_ne_top_iff_logicalDim_pos [Fintype Q] [Fintype C_X]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) :
    C.xDistENat ≠ ⊤ ↔ 0 < C.logicalDim := by
  rw [ne_eq, xDistENat_eq_top_iff, ← ne_eq, Set.ne_empty_iff_nonempty]
  exact hC.xNormalizer_sdiff_xStabilizer_nonempty_iff_logicalDim_pos

/-- Under `C.Commutes`, `C.zDistENat ≠ ⊤` holds if and only if `0 < C.logicalDim`. -/
theorem Commutes.zDistENat_ne_top_iff_logicalDim_pos [Fintype Q] [Fintype C_Z]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) :
    C.zDistENat ≠ ⊤ ↔ 0 < C.logicalDim := by
  rw [ne_eq, zDistENat_eq_top_iff, ← ne_eq, Set.ne_empty_iff_nonempty]
  exact hC.zNormalizer_sdiff_zStabilizer_nonempty_iff_logicalDim_pos

/-- Under `C.Commutes`, `C.distENat ≠ ⊤` holds if and only if `0 < C.logicalDim`. -/
theorem Commutes.distENat_ne_top_iff_logicalDim_pos [Fintype Q] [Fintype C_X] [Fintype C_Z]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) :
    C.distENat ≠ ⊤ ↔ 0 < C.logicalDim := by
  rw [distENat_def, ne_eq, min_eq_top, not_and_or, ← ne_eq, ← ne_eq,
    Commutes.xDistENat_ne_top_iff_logicalDim_pos hC,
    Commutes.zDistENat_ne_top_iff_logicalDim_pos hC, or_self]

end Symmetry

/-! ### Support-witness upper bounds on CSS distances -/

section WitnessUpperBounds

variable {Q C_X C_Z : Type*} [Fintype Q]

/-- Any vector in `C.xNormalizerCode \ C.xStabilizerCode` upper-bounds `C.xDist`. -/
theorem xDist_le_hammingNorm [Fintype C_X] {C : CSSCode Q C_X C_Z} {v : Q → ZMod 2}
    (hv1 : v ∈ C.xNormalizerCode) (hv2 : v ∉ C.xStabilizerCode) :
    C.xDist ≤ hammingNorm v :=
  ENat.toNat_le_of_le_natCast (C.xDistENat_le_hammingNorm hv1 hv2)

/-- Any vector in `C.zNormalizerCode \ C.zStabilizerCode` upper-bounds `C.zDist`. -/
theorem zDist_le_hammingNorm [Fintype C_Z] {C : CSSCode Q C_X C_Z} {v : Q → ZMod 2}
    (hv1 : v ∈ C.zNormalizerCode) (hv2 : v ∉ C.zStabilizerCode) :
    C.zDist ≤ hammingNorm v :=
  ENat.toNat_le_of_le_natCast (C.zDistENat_le_hammingNorm hv1 hv2)

/-- A support witness `SX : Finset Q` with `ofSupport SX ∈ C.xNormalizerCode \ C.xStabilizerCode`
certifies `C.xDistENat ≤ SX.card`. -/
theorem xDistENat_le_card_of_ofSupport [Fintype C_X] [DecidableEq Q]
    {C : CSSCode Q C_X C_Z} {SX : Finset Q}
    (hxZ : ofSupport SX ∈ C.xNormalizerCode) (hxX : ofSupport SX ∉ C.xStabilizerCode) :
    C.xDistENat ≤ SX.card :=
  (C.xDistENat_le_hammingNorm hxZ hxX).trans_eq (by rw [hammingNorm_ofSupport])

/-- A support witness `SX : Finset Q` with `ofSupport SX ∈ C.xNormalizerCode \ C.xStabilizerCode`
certifies `C.xDist ≤ SX.card`. -/
theorem xDist_le_card_of_ofSupport [Fintype C_X] [DecidableEq Q]
    {C : CSSCode Q C_X C_Z} {SX : Finset Q}
    (hxZ : ofSupport SX ∈ C.xNormalizerCode) (hxX : ofSupport SX ∉ C.xStabilizerCode) :
    C.xDist ≤ SX.card :=
  ENat.toNat_le_of_le_natCast (xDistENat_le_card_of_ofSupport hxZ hxX)

/-- A support witness `SZ : Finset Q` with `ofSupport SZ ∈ C.zNormalizerCode \ C.zStabilizerCode`
certifies `C.zDistENat ≤ SZ.card`. -/
theorem zDistENat_le_card_of_ofSupport [Fintype C_Z] [DecidableEq Q]
    {C : CSSCode Q C_X C_Z} {SZ : Finset Q}
    (hzX : ofSupport SZ ∈ C.zNormalizerCode) (hzZ : ofSupport SZ ∉ C.zStabilizerCode) :
    C.zDistENat ≤ SZ.card :=
  xDistENat_le_card_of_ofSupport (C := symm C) hzX hzZ

/-- A support witness `SZ : Finset Q` with `ofSupport SZ ∈ C.zNormalizerCode \ C.zStabilizerCode`
certifies `C.zDist ≤ SZ.card`. -/
theorem zDist_le_card_of_ofSupport [Fintype C_Z] [DecidableEq Q]
    {C : CSSCode Q C_X C_Z} {SZ : Finset Q}
    (hzX : ofSupport SZ ∈ C.zNormalizerCode) (hzZ : ofSupport SZ ∉ C.zStabilizerCode) :
    C.zDist ≤ SZ.card :=
  xDist_le_card_of_ofSupport (C := symm C) hzX hzZ

/-- A logical `X`-operator support witness `SX` certifies `C.distENat ≤ SX.card`. -/
theorem distENat_le_card_of_ofSupport_x [Fintype C_X] [Fintype C_Z] [DecidableEq Q]
    {C : CSSCode Q C_X C_Z} {SX : Finset Q}
    (hxZ : ofSupport SX ∈ C.xNormalizerCode) (hxX : ofSupport SX ∉ C.xStabilizerCode) :
    C.distENat ≤ SX.card :=
  (distENat_le_xDistENat C).trans (xDistENat_le_card_of_ofSupport hxZ hxX)

/-- A logical `Z`-operator support witness `SZ` certifies `C.distENat ≤ SZ.card`. -/
theorem distENat_le_card_of_ofSupport_z [Fintype C_X] [Fintype C_Z] [DecidableEq Q]
    {C : CSSCode Q C_X C_Z} {SZ : Finset Q}
    (hzX : ofSupport SZ ∈ C.zNormalizerCode) (hzZ : ofSupport SZ ∉ C.zStabilizerCode) :
    C.distENat ≤ SZ.card :=
  (distENat_le_zDistENat C).trans (zDistENat_le_card_of_ofSupport hzX hzZ)

/-- A logical `X`-operator support witness `SX` certifies `C.dist ≤ SX.card`. -/
theorem dist_le_card_of_ofSupport_x [Fintype C_X] [Fintype C_Z] [DecidableEq Q]
    {C : CSSCode Q C_X C_Z} {SX : Finset Q}
    (hxZ : ofSupport SX ∈ C.xNormalizerCode) (hxX : ofSupport SX ∉ C.xStabilizerCode) :
    C.dist ≤ SX.card :=
  (dist_le_xDist C).trans (xDist_le_card_of_ofSupport hxZ hxX)

/-- A logical `Z`-operator support witness `SZ` certifies `C.dist ≤ SZ.card`. -/
theorem dist_le_card_of_ofSupport_z [Fintype C_X] [Fintype C_Z] [DecidableEq Q]
    {C : CSSCode Q C_X C_Z} {SZ : Finset Q}
    (hzX : ofSupport SZ ∈ C.zNormalizerCode) (hzZ : ofSupport SZ ∉ C.zStabilizerCode) :
    C.dist ≤ SZ.card :=
  (dist_le_zDist C).trans (zDist_le_card_of_ofSupport hzX hzZ)

/-- Simultaneous `X`- and `Z`-operator support witnesses `SX, SZ` certify
`C.distENat ≤ min SX.card SZ.card`. -/
theorem distENat_le_min_card_of_ofSupport [Fintype C_X] [Fintype C_Z] [DecidableEq Q]
    {C : CSSCode Q C_X C_Z} {SX SZ : Finset Q}
    (hxZ : ofSupport SX ∈ C.xNormalizerCode) (hxX : ofSupport SX ∉ C.xStabilizerCode)
    (hzX : ofSupport SZ ∈ C.zNormalizerCode) (hzZ : ofSupport SZ ∉ C.zStabilizerCode) :
    C.distENat ≤ (min SX.card SZ.card : ℕ) := by
  have hcoe : ((min SX.card SZ.card : ℕ) : ℕ∞) = min (SX.card : ℕ∞) (SZ.card : ℕ∞) :=
    WithTop.coe_min SX.card SZ.card
  rw [distENat_def, hcoe]
  exact le_min ((min_le_left _ _).trans (xDistENat_le_card_of_ofSupport hxZ hxX))
    ((min_le_right _ _).trans (zDistENat_le_card_of_ofSupport hzX hzZ))

/-- Simultaneous `X`- and `Z`-operator support witnesses `SX, SZ` certify
`C.dist ≤ min SX.card SZ.card`. -/
theorem dist_le_min_card_of_ofSupport [Fintype C_X] [Fintype C_Z] [DecidableEq Q]
    {C : CSSCode Q C_X C_Z} {SX SZ : Finset Q}
    (hxZ : ofSupport SX ∈ C.xNormalizerCode) (hxX : ofSupport SX ∉ C.xStabilizerCode)
    (hzX : ofSupport SZ ∈ C.zNormalizerCode) (hzZ : ofSupport SZ ∉ C.zStabilizerCode) :
    C.dist ≤ min SX.card SZ.card :=
  le_min ((dist_le_xDist C).trans (xDist_le_card_of_ofSupport hxZ hxX))
    ((dist_le_zDist C).trans (zDist_le_card_of_ofSupport hzX hzZ))

end WitnessUpperBounds

/-! ### Low-weight exclusion lower bounds on CSS distances -/

section LowWeightLowerBounds

variable {Q C_X C_Z : Type*} [Fintype Q]

/-- If every `X`-normalizer vector of weight `1 ≤ hammingNorm x < D` lies in
`C.xStabilizerCode`, then `(D : ℕ∞) ≤ C.xDistENat`. -/
theorem le_xDistENat_of_low_weight_subset [Fintype C_X] {C : CSSCode Q C_X C_Z} {D : ℕ}
    (h : ∀ x ∈ C.xNormalizerCode, 1 ≤ hammingNorm x → hammingNorm x < D → x ∈ C.xStabilizerCode) :
    (D : ℕ∞) ≤ C.xDistENat := by
  rw [le_xDistENat_iff]
  intro x hxZ hxX
  have hx0 : x ≠ 0 := fun h0 ↦ hxX (h0 ▸ C.xStabilizerCode.zero_mem)
  have h1 : 1 ≤ hammingNorm x := hammingNorm_pos_iff.mpr hx0
  refine Nat.cast_le.mpr ?_
  by_contra hlt
  exact hxX (h x hxZ h1 (Nat.lt_of_not_le hlt))

/-- If every `Z`-normalizer vector of weight `1 ≤ hammingNorm z < D` lies in
`C.zStabilizerCode`, then `(D : ℕ∞) ≤ C.zDistENat`. -/
theorem le_zDistENat_of_low_weight_subset [Fintype C_Z] {C : CSSCode Q C_X C_Z} {D : ℕ}
    (h : ∀ z ∈ C.zNormalizerCode, 1 ≤ hammingNorm z → hammingNorm z < D → z ∈ C.zStabilizerCode) :
    (D : ℕ∞) ≤ C.zDistENat :=
  le_xDistENat_of_low_weight_subset (C := symm C) h

/-- Combined low-weight exclusion lower bound for `C.distENat` in `ℕ∞`. -/
theorem le_distENat_of_low_weight_subset [Fintype C_X] [Fintype C_Z]
    {C : CSSCode Q C_X C_Z} {D : ℕ}
    (hX : ∀ x ∈ C.xNormalizerCode, 1 ≤ hammingNorm x → hammingNorm x < D → x ∈ C.xStabilizerCode)
    (hZ : ∀ z ∈ C.zNormalizerCode, 1 ≤ hammingNorm z → hammingNorm z < D → z ∈ C.zStabilizerCode) :
    (D : ℕ∞) ≤ C.distENat :=
  le_min (le_xDistENat_of_low_weight_subset hX) (le_zDistENat_of_low_weight_subset hZ)

/-- Low-weight exclusion lower bound `D ≤ C.xDist` when `C.xDistENat ≠ ⊤`. -/
theorem le_xDist_of_ne_top [Fintype C_X] {C : CSSCode Q C_X C_Z} {D : ℕ}
    (hne : C.xDistENat ≠ ⊤)
    (h : ∀ x ∈ C.xNormalizerCode, 1 ≤ hammingNorm x → hammingNorm x < D → x ∈ C.xStabilizerCode) :
    D ≤ C.xDist := by
  have hle : (D : ℕ∞) ≤ C.xDistENat := le_xDistENat_of_low_weight_subset h
  rw [xDistENat_eq_coe_xDist hne] at hle
  exact Nat.cast_le.mp hle

/-- Low-weight exclusion lower bound `D ≤ C.zDist` when `C.zDistENat ≠ ⊤`. -/
theorem le_zDist_of_ne_top [Fintype C_Z] {C : CSSCode Q C_X C_Z} {D : ℕ}
    (hne : C.zDistENat ≠ ⊤)
    (h : ∀ z ∈ C.zNormalizerCode, 1 ≤ hammingNorm z → hammingNorm z < D → z ∈ C.zStabilizerCode) :
    D ≤ C.zDist :=
  le_xDist_of_ne_top (C := symm C) hne h

/-- Low-weight exclusion lower bound `D ≤ C.dist` when both `C.xDistENat ≠ ⊤` and
`C.zDistENat ≠ ⊤`. -/
theorem le_dist_of_ne_top [Fintype C_X] [Fintype C_Z] {C : CSSCode Q C_X C_Z} {D : ℕ}
    (hneX : C.xDistENat ≠ ⊤) (hneZ : C.zDistENat ≠ ⊤)
    (hX : ∀ x ∈ C.xNormalizerCode, 1 ≤ hammingNorm x → hammingNorm x < D → x ∈ C.xStabilizerCode)
    (hZ : ∀ z ∈ C.zNormalizerCode, 1 ≤ hammingNorm z → hammingNorm z < D → z ∈ C.zStabilizerCode) :
    D ≤ C.dist :=
  le_min (le_xDist_of_ne_top hneX hX) (le_zDist_of_ne_top hneZ hZ)

/-- Low-weight exclusion lower bound `D ≤ C.xDist` when `0 < C.logicalDim`. -/
theorem le_xDist_of_logicalDim_pos [Fintype C_X] {C : CSSCode Q C_X C_Z} {D : ℕ}
    (hdim : 0 < C.logicalDim)
    (h : ∀ x ∈ C.xNormalizerCode, 1 ≤ hammingNorm x → hammingNorm x < D → x ∈ C.xStabilizerCode) :
    D ≤ C.xDist :=
  le_xDist_of_ne_top (xDistENat_ne_top_of_logicalDim_pos hdim) h

/-- Low-weight exclusion lower bound `D ≤ C.zDist` when `0 < C.logicalDim`. -/
theorem le_zDist_of_logicalDim_pos [Fintype C_Z] {C : CSSCode Q C_X C_Z} {D : ℕ}
    (hdim : 0 < C.logicalDim)
    (h : ∀ z ∈ C.zNormalizerCode, 1 ≤ hammingNorm z → hammingNorm z < D → z ∈ C.zStabilizerCode) :
    D ≤ C.zDist :=
  le_zDist_of_ne_top (zDistENat_ne_top_of_logicalDim_pos hdim) h

/-- Low-weight exclusion lower bound `D ≤ C.dist` when `0 < C.logicalDim`. -/
theorem le_dist_of_logicalDim_pos [Fintype C_X] [Fintype C_Z] {C : CSSCode Q C_X C_Z} {D : ℕ}
    (hdim : 0 < C.logicalDim)
    (hX : ∀ x ∈ C.xNormalizerCode, 1 ≤ hammingNorm x → hammingNorm x < D → x ∈ C.xStabilizerCode)
    (hZ : ∀ z ∈ C.zNormalizerCode, 1 ≤ hammingNorm z → hammingNorm z < D → z ∈ C.zStabilizerCode) :
    D ≤ C.dist :=
  le_min (le_xDist_of_logicalDim_pos hdim hX) (le_zDist_of_logicalDim_pos hdim hZ)

end LowWeightLowerBounds

end PaperLib.QuantumCoding.CSSCode
