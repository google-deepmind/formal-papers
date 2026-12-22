module

public import PaperLib.Algebra.Vertex.FreeFermion.Algebra
public import PaperLib.Data.Finset.KoszulSign
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Fermionic Fock Space, Dual Fock Space, VEV, and Shifted Vacua

Constructs the fermionic Fock space `FreeFermion.FockSpace R := Finset ℤ →₀ R` as a representation
of `FreeFermion.FreeFermionAlgebra R` via Koszul-signed creation and annihilation operators,
together with the dual Fock space `FreeFermion.DualFockSpace R`, the identification `omega`, the
right dual action `dualAct`, the vacuum expectation value pairing `vev` (and `vev0`), shifted
vacua `|m⟩` and `⟨m|`, and invariance of VEV under mode shift and charge conjugation.

## Main declarations

- `FreeFermion.FockSpace`, `FreeFermion.fockBasis`, `FreeFermion.vacuum`, `FreeFermion.modeWeight`,
  `FreeFermion.fockWeight`: Fock space carrier, vacuum vector, and positive half-integer weights.
- `FreeFermion.createOp`, `FreeFermion.annihilOp`, `FreeFermion.psiEnd`,
  `FreeFermion.psiStarEnd`, `FreeFermion.fockRep`, `FreeFermion.instModuleFreeFermionAlgebra`,
  `FreeFermion.psi_smul_vacuum_of_neg`, `FreeFermion.psiStar_smul_vacuum_of_nonneg`,
  `FreeFermion.exists_smul_vacuum_eq`: Koszul-signed CAR representation and vacuum cyclicity.
- `FreeFermion.DualFockSpace`, `FreeFermion.dualVacuum`, `FreeFermion.dualBasis`,
  `FreeFermion.omega`, `FreeFermion.dualAct`, `FreeFermion.vev`, `FreeFermion.vev_dualAct`,
  `FreeFermion.vev_omega_omega`, `FreeFermion.vev_unique`, `FreeFermion.vev_left_eq_zero_iff`,
  `FreeFermion.vev_right_eq_zero_iff`, `FreeFermion.vev0`, `FreeFermion.vev0_dagger`: dual Fock
  space, canonical VEV pairing, uniqueness, and nondegeneracy.
- `FreeFermion.shiftedVacuum`, `FreeFermion.shiftedDualVacuum`,
  `FreeFermion.vev_shiftedDualVacuum_shiftedVacuum`, `FreeFermion.vev_shifted_eq_vev0_shiftEquiv`,
  `FreeFermion.vev0_conjEquiv`: shifted vacuum states `|m⟩` and `⟨m|` and VEV invariance under
  mode shift and charge conjugation.

## References

* Shinsuke Iwao, *On flagged $K$-theoretic symmetric polynomials*, arXiv:2306.00304 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace FreeFermion

section FockSpaceAndWeight

/-- The fermionic Fock space over a semiring `R`, realized as finitely supported `R`-valued
combinations of finite excitation subsets `S : Finset ℤ`. -/
abbrev FockSpace (R : Type*) [Semiring R] :=
  Finset ℤ →₀ R

/-- The canonical Fock basis vector `|S⟩` indexed by a finite mode set `S : Finset ℤ`. -/
def fockBasis {R : Type*} [Semiring R] (S : Finset ℤ) : FockSpace R :=
  Finsupp.single S 1

/-- Definitional equality for `FreeFermion.fockBasis`. -/
theorem fockBasis_def {R : Type*} [Semiring R] (S : Finset ℤ) :
    fockBasis (R := R) S = Finsupp.single S 1 :=
  rfl

/-- Pointwise evaluation of `fockBasis S`. -/
@[simp]
theorem fockBasis_apply {R : Type*} [Semiring R] (S T : Finset ℤ) :
    fockBasis (R := R) S T = if S = T then 1 else 0 := by
  simp [fockBasis, Finsupp.single_apply, eq_comm]

/-- Over a nontrivial semiring `R`, every Fock basis vector `fockBasis S` is nonzero. -/
theorem fockBasis_ne_zero {R : Type*} [Semiring R] [Nontrivial R] (S : Finset ℤ) :
    fockBasis (R := R) S ≠ 0 := by
  simp [fockBasis]

/-- The Fock vacuum vector `|0⟩ = fockBasis ∅`. -/
def vacuum (R : Type*) [Semiring R] : FockSpace R :=
  Finsupp.single ∅ 1

/-- Definitional equality for `FreeFermion.vacuum`. -/
theorem vacuum_def (R : Type*) [Semiring R] :
    vacuum R = Finsupp.single (∅ : Finset ℤ) 1 :=
  rfl

/-- `vacuum R` coincides with `fockBasis ∅`. -/
theorem vacuum_eq_fockBasis (R : Type*) [Semiring R] :
    vacuum R = fockBasis ∅ :=
  rfl

/-- Over a nontrivial semiring `R`, the vacuum vector `vacuum R` is nonzero. -/
theorem vacuum_ne_zero (R : Type*) [Semiring R] [Nontrivial R] :
    vacuum R ≠ 0 :=
  fockBasis_ne_zero ∅

/-- Twice the half-integer conformal weight of mode `k : ℤ`: `2k + 1` for `k ≥ 0` and `-2k - 1`
for `k < 0`. -/
def modeWeight (k : ℤ) : ℕ :=
  if 0 ≤ k then (2 * k + 1).toNat else (-2 * k - 1).toNat

/-- Definitional equality for `FreeFermion.modeWeight`. -/
theorem modeWeight_def (k : ℤ) :
    modeWeight k = if 0 ≤ k then (2 * k + 1).toNat else (-2 * k - 1).toNat :=
  rfl

/-- Every mode has weight at least `1`. -/
theorem one_le_modeWeight (k : ℤ) : 1 ≤ modeWeight k := by
  rw [modeWeight_def]
  split_ifs <;> omega

/-- Explicit formula for `modeWeight k` when `0 ≤ k`. -/
theorem modeWeight_nonneg_eq {k : ℤ} (hk : 0 ≤ k) :
    modeWeight k = (2 * k + 1).toNat := by
  simp [modeWeight_def, hk]

/-- Explicit formula for `modeWeight k` when `k < 0`. -/
theorem modeWeight_neg_eq {k : ℤ} (hk : k < 0) :
    modeWeight k = (-2 * k - 1).toNat := by
  simp [modeWeight_def, not_le.mpr hk]

/-- Charge conjugation `k ↦ -1 - k` preserves `modeWeight`. -/
theorem modeWeight_neg_sub_one (k : ℤ) :
    modeWeight (-1 - k) = modeWeight k := by
  rw [modeWeight_def, modeWeight_def]
  split_ifs <;> omega

/-- Total weight of an excitation finset `S : Finset ℤ`, defined as `∑ k ∈ S, modeWeight k`. -/
def fockWeight (S : Finset ℤ) : ℕ :=
  ∑ k ∈ S, modeWeight k

/-- Definitional equality for `FreeFermion.fockWeight`. -/
theorem fockWeight_def (S : Finset ℤ) :
    fockWeight S = ∑ k ∈ S, modeWeight k :=
  rfl

/-- The empty excitation set has weight `0`. -/
@[simp]
theorem fockWeight_empty : fockWeight ∅ = 0 := by
  simp [fockWeight]

/-- Inserting a new mode `k ∉ S` adds `modeWeight k` to `fockWeight S`. -/
theorem fockWeight_insert_of_notMem {S : Finset ℤ} {k : ℤ} (hk : k ∉ S) :
    fockWeight (insert k S) = fockWeight S + modeWeight k := by
  rw [fockWeight, Finset.sum_insert hk, add_comm, fockWeight]

/-- Erasing a mode `k ∈ S` subtracts `modeWeight k` from `fockWeight S`. -/
theorem fockWeight_erase_of_mem {S : Finset ℤ} {k : ℤ} (hk : k ∈ S) :
    fockWeight (S.erase k) = fockWeight S - modeWeight k := by
  have h := Finset.add_sum_erase S modeWeight hk
  rw [fockWeight, fockWeight]
  omega

/-- A finite excitation set `S` has weight `0` if and only if `S = ∅`. -/
@[simp]
theorem fockWeight_eq_zero_iff {S : Finset ℤ} : fockWeight S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have hle := Finset.single_le_sum (f := modeWeight) (fun _ _ ↦ Nat.zero_le _) hk
    have h1 := one_le_modeWeight k
    rw [← fockWeight_def] at hle
    omega
  · rintro rfl
    exact fockWeight_empty

end FockSpaceAndWeight

section KoszulOperatorsAndRepresentation

variable {R : Type*} [CommRing R]

/-- Koszul-signed creation operator `c†_k` on `FockSpace R`, sending `|S⟩` to `0` if `k ∈ S`
and to `(S.koszulSign k : R) • |insert k S⟩` if `k ∉ S`. -/
def createOp (k : ℤ) : Module.End R (FockSpace R) :=
  Finsupp.linearCombination R fun S : Finset ℤ ↦
    if k ∈ S then 0 else Finsupp.single (insert k S) (Finset.koszulSign S k : R)

/-- Action of `createOp k` on `Finsupp.single S 1`. -/
@[simp]
theorem createOp_single (k : ℤ) (S : Finset ℤ) :
    createOp (R := R) k (Finsupp.single S 1) =
      if k ∈ S then 0 else Finsupp.single (insert k S) (Finset.koszulSign S k : R) := by
  simp [createOp]

/-- Action of `createOp k` on `fockBasis S`. -/
@[simp]
theorem createOp_fockBasis (k : ℤ) (S : Finset ℤ) :
    createOp (R := R) k (fockBasis S) =
      if k ∈ S then 0 else (Finset.koszulSign S k : R) • fockBasis (insert k S) := by
  rw [fockBasis_def, createOp_single]
  split_ifs with hk
  · rfl
  · rw [fockBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Koszul-signed annihilation operator `c_k` on `FockSpace R`, sending `|S⟩` to
`(S.koszulSign k : R) • |S.erase k⟩` if `k ∈ S` and to `0` if `k ∉ S`. -/
def annihilOp (k : ℤ) : Module.End R (FockSpace R) :=
  Finsupp.linearCombination R fun S : Finset ℤ ↦
    if k ∈ S then Finsupp.single (S.erase k) (Finset.koszulSign S k : R) else 0

/-- Action of `annihilOp k` on `Finsupp.single S 1`. -/
@[simp]
theorem annihilOp_single (k : ℤ) (S : Finset ℤ) :
    annihilOp (R := R) k (Finsupp.single S 1) =
      if k ∈ S then Finsupp.single (S.erase k) (Finset.koszulSign S k : R) else 0 := by
  simp [annihilOp]

/-- Action of `annihilOp k` on `fockBasis S`. -/
@[simp]
theorem annihilOp_fockBasis (k : ℤ) (S : Finset ℤ) :
    annihilOp (R := R) k (fockBasis S) =
      if k ∈ S then (Finset.koszulSign S k : R) • fockBasis (S.erase k) else 0 := by
  rw [fockBasis_def, annihilOp_single]
  split_ifs with hk
  · rw [fockBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  · rfl

private theorem end_single_val (T : Module.End R (FockSpace R)) (S : Finset ℤ) (c : R) :
    T (Finsupp.single S c) = c • T (Finsupp.single S 1) := by
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Every creation operator `createOp k` squares to zero. -/
theorem createOp_mul_self (k : ℤ) :
    createOp (R := R) k * createOp k = 0 := by
  apply Finsupp.lhom_ext'; intro S; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    mul_apply_eq_comp]
  by_cases hk : k ∈ S
  · simp [hk]
  · simp only [createOp_single, hk, ↓reduceIte]
    rw [end_single_val]
    simp

/-- Every annihilation operator `annihilOp k` squares to zero. -/
theorem annihilOp_mul_self (k : ℤ) :
    annihilOp (R := R) k * annihilOp k = 0 := by
  apply Finsupp.lhom_ext'; intro S; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    mul_apply_eq_comp]
  by_cases hk : k ∈ S
  · simp only [annihilOp_single, hk, ↓reduceIte]
    rw [end_single_val]
    simp
  · simp [hk]

/-- Creation operators anticommute: `createOp m * createOp n + createOp n * createOp m = 0`. -/
theorem createOp_mul_createOp_add (m n : ℤ) :
    createOp (R := R) m * createOp n + createOp n * createOp m = 0 := by
  by_cases hmn : m = n
  · subst hmn; simp [createOp_mul_self]
  apply Finsupp.lhom_ext'; intro S; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
    LinearMap.zero_apply, mul_apply_eq_comp]
  by_cases hm : m ∈ S <;> by_cases hn : n ∈ S
  · simp [hm, hn]
  · simp only [createOp_single, hm, hn, ↓reduceIte, map_zero]
    rw [end_single_val]
    simp [hm]
  · simp only [createOp_single, hm, hn, ↓reduceIte, map_zero]
    rw [end_single_val]
    simp [hn]
  · have hm' : m ∉ insert n S := by simp [Finset.mem_insert, hmn, hm]
    have hn' : n ∉ insert m S := by simp [Finset.mem_insert, Ne.symm hmn, hn]
    simp only [createOp_single, hm, hn, ↓reduceIte]
    rw [end_single_val (createOp m), end_single_val (createOp n)]
    simp only [createOp_single, hm', hn', ↓reduceIte, Finsupp.smul_single, smul_eq_mul,
      Finset.insert_comm m n S, ← Finsupp.single_add]
    rw [add_comm, Finset.koszulSign_insert_insert_anticomm hm hn hmn, Finsupp.single_zero]

/-- Annihilation operators anticommute:
`annihilOp m * annihilOp n + annihilOp n * annihilOp m = 0`. -/
theorem annihilOp_mul_annihilOp_add (m n : ℤ) :
    annihilOp (R := R) m * annihilOp n + annihilOp n * annihilOp m = 0 := by
  by_cases hmn : m = n
  · subst hmn; simp [annihilOp_mul_self]
  apply Finsupp.lhom_ext'; intro S; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
    LinearMap.zero_apply, mul_apply_eq_comp]
  by_cases hm : m ∈ S <;> by_cases hn : n ∈ S
  · have hm' : m ∈ S.erase n := Finset.mem_erase.mpr ⟨hmn, hm⟩
    have hn' : n ∈ S.erase m := Finset.mem_erase.mpr ⟨Ne.symm hmn, hn⟩
    have her : (S.erase n).erase m = (S.erase m).erase n := by
      ext x; simp [Finset.mem_erase, and_left_comm]
    simp only [annihilOp_single, hm, hn, ↓reduceIte]
    rw [end_single_val (annihilOp m), end_single_val (annihilOp n)]
    simp only [annihilOp_single, hm', hn', ↓reduceIte, Finsupp.smul_single, smul_eq_mul,
      her, ← Finsupp.single_add]
    rw [add_comm, Finset.koszulSign_erase_erase_anticomm hm hn hmn, Finsupp.single_zero]
  · have hnot : n ∉ S.erase m := fun h ↦ hn (Finset.erase_subset m S h)
    simp only [annihilOp_single, hm, hn, ↓reduceIte, map_zero, zero_add]
    rw [end_single_val]
    simp [hnot]
  · have hnot : m ∉ S.erase n := fun h ↦ hm (Finset.erase_subset n S h)
    simp only [annihilOp_single, hm, hn, ↓reduceIte, map_zero, add_zero]
    rw [end_single_val]
    simp [hnot]
  · simp [hm, hn]

/-- Canonical anticommutation between `createOp m` and `annihilOp n`:
`createOp m * annihilOp n + annihilOp n * createOp m = if m = n then 1 else 0`. -/
theorem createOp_mul_annihilOp_add (m n : ℤ) :
    createOp (R := R) m * annihilOp n + annihilOp n * createOp m =
      if m = n then 1 else 0 := by
  apply Finsupp.lhom_ext'; intro S; apply LinearMap.ext_ring
  by_cases hmn : m = n
  · subst hmn
    simp only [ite_true, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
      mul_apply_eq_comp, one_apply_eq_self]
    by_cases hm : m ∈ S
    · simp only [annihilOp_single, createOp_single, hm, ↓reduceIte, map_zero, add_zero]
      rw [end_single_val]
      simp [hm, Finset.insert_erase hm]
    · simp only [annihilOp_single, createOp_single, hm, ↓reduceIte, map_zero, zero_add]
      rw [end_single_val]
      simp [hm, Finset.erase_insert hm]
  · simp only [hmn, ↓reduceIte, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
      mul_apply_eq_comp, LinearMap.zero_apply]
    by_cases hm : m ∈ S <;> by_cases hn : n ∈ S
    · have hm' : m ∈ S.erase n := Finset.mem_erase.mpr ⟨hmn, hm⟩
      simp only [annihilOp_single, createOp_single, hm, hn, ↓reduceIte, map_zero, add_zero]
      rw [end_single_val]
      simp [hm']
    · simp [hm, hn]
    · have hm' : m ∉ S.erase n := fun h ↦ hm (Finset.erase_subset n S h)
      have hn' : n ∈ insert m S := Finset.mem_insert_of_mem hn
      have hset : insert m (S.erase n) = (insert m S).erase n := by
        ext x; simp only [Finset.mem_insert, Finset.mem_erase]; constructor <;>
          [rintro (rfl | ⟨hx, hxs⟩); rintro ⟨hx, rfl | hxs⟩]
        · exact ⟨hmn, Or.inl rfl⟩
        · exact ⟨hx, Or.inr hxs⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hxs⟩
      simp only [annihilOp_single, createOp_single, hm, hn, ↓reduceIte]
      rw [end_single_val (createOp m), end_single_val (annihilOp n)]
      simp only [annihilOp_single, createOp_single, hm', hn', ↓reduceIte,
        Finsupp.smul_single, smul_eq_mul, hset, ← Finsupp.single_add]
      rw [add_comm, Finset.koszulSign_anticomm hm hn, Finsupp.single_zero]
    · have hn' : n ∉ insert m S := by simp [Finset.mem_insert, Ne.symm hmn, hn]
      simp only [annihilOp_single, createOp_single, hm, hn, ↓reduceIte, map_zero, zero_add]
      rw [end_single_val]
      simp [hn']

/-- Fock-space representation operator of `ψ_m`: `createOp m` for `0 ≤ m` and `annihilOp m` for
`m < 0`. -/
def psiEnd (m : ℤ) : Module.End R (FockSpace R) :=
  if 0 ≤ m then createOp m else annihilOp m

/-- Definitional equality for `FreeFermion.psiEnd`. -/
theorem psiEnd_def (m : ℤ) :
    psiEnd (R := R) m = if 0 ≤ m then createOp m else annihilOp m :=
  rfl

/-- Evaluation of `psiEnd m` when `0 ≤ m`. -/
theorem psiEnd_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    psiEnd (R := R) m = createOp m := by
  simp [psiEnd, hm]

/-- Evaluation of `psiEnd m` when `m < 0`. -/
theorem psiEnd_of_neg {m : ℤ} (hm : m < 0) :
    psiEnd (R := R) m = annihilOp m := by
  simp [psiEnd, not_le.mpr hm]

/-- Fock-space representation operator of `ψ*_n`: `annihilOp n` for `0 ≤ n` and `createOp n` for
`n < 0`. -/
def psiStarEnd (n : ℤ) : Module.End R (FockSpace R) :=
  if 0 ≤ n then annihilOp n else createOp n

/-- Definitional equality for `FreeFermion.psiStarEnd`. -/
theorem psiStarEnd_def (n : ℤ) :
    psiStarEnd (R := R) n = if 0 ≤ n then annihilOp n else createOp n :=
  rfl

/-- Evaluation of `psiStarEnd n` when `0 ≤ n`. -/
theorem psiStarEnd_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    psiStarEnd (R := R) n = annihilOp n := by
  simp [psiStarEnd, hn]

/-- Evaluation of `psiStarEnd n` when `n < 0`. -/
theorem psiStarEnd_of_neg {n : ℤ} (hn : n < 0) :
    psiStarEnd (R := R) n = createOp n := by
  simp [psiStarEnd, not_le.mpr hn]

/-- Every `psiEnd m` squares to zero. -/
theorem psiEnd_mul_self (m : ℤ) : psiEnd (R := R) m * psiEnd m = 0 := by
  by_cases hm : 0 ≤ m
  · simp [psiEnd_of_nonneg hm, createOp_mul_self]
  · simp [psiEnd_of_neg (lt_of_not_ge hm), annihilOp_mul_self]

/-- Every `psiStarEnd n` squares to zero. -/
theorem psiStarEnd_mul_self (n : ℤ) : psiStarEnd (R := R) n * psiStarEnd n = 0 := by
  by_cases hn : 0 ≤ n
  · simp [psiStarEnd_of_nonneg hn, annihilOp_mul_self]
  · simp [psiStarEnd_of_neg (lt_of_not_ge hn), createOp_mul_self]

/-- `psiEnd` operators anticommute. -/
theorem psiEnd_mul_psiEnd_add (m n : ℤ) :
    psiEnd (R := R) m * psiEnd n + psiEnd n * psiEnd m = 0 := by
  by_cases hm : 0 ≤ m <;> by_cases hn : 0 ≤ n
  · simp [psiEnd_of_nonneg hm, psiEnd_of_nonneg hn, createOp_mul_createOp_add]
  · have hne : m ≠ n := by omega
    rw [psiEnd_of_nonneg hm, psiEnd_of_neg (lt_of_not_ge hn), createOp_mul_annihilOp_add]
    simp [hne]
  · have hne : n ≠ m := by omega
    rw [psiEnd_of_neg (lt_of_not_ge hm), psiEnd_of_nonneg hn, add_comm, createOp_mul_annihilOp_add]
    simp [hne]
  · simp [psiEnd_of_neg (lt_of_not_ge hm), psiEnd_of_neg (lt_of_not_ge hn),
      annihilOp_mul_annihilOp_add]

/-- `psiStarEnd` operators anticommute. -/
theorem psiStarEnd_mul_psiStarEnd_add (m n : ℤ) :
    psiStarEnd (R := R) m * psiStarEnd n + psiStarEnd n * psiStarEnd m = 0 := by
  by_cases hm : 0 ≤ m <;> by_cases hn : 0 ≤ n
  · simp [psiStarEnd_of_nonneg hm, psiStarEnd_of_nonneg hn, annihilOp_mul_annihilOp_add]
  · have hne : n ≠ m := by omega
    rw [psiStarEnd_of_nonneg hm, psiStarEnd_of_neg (lt_of_not_ge hn), add_comm,
      createOp_mul_annihilOp_add]
    simp [hne]
  · have hne : m ≠ n := by omega
    rw [psiStarEnd_of_neg (lt_of_not_ge hm), psiStarEnd_of_nonneg hn, createOp_mul_annihilOp_add]
    simp [hne]
  · simp [psiStarEnd_of_neg (lt_of_not_ge hm), psiStarEnd_of_neg (lt_of_not_ge hn),
      createOp_mul_createOp_add]

/-- Canonical anticommutation between `psiEnd m` and `psiStarEnd n`. -/
theorem psiEnd_mul_psiStarEnd_add (m n : ℤ) :
    psiEnd (R := R) m * psiStarEnd n + psiStarEnd n * psiEnd m = if m = n then 1 else 0 := by
  by_cases hm : 0 ≤ m <;> by_cases hn : 0 ≤ n
  · rw [psiEnd_of_nonneg hm, psiStarEnd_of_nonneg hn, createOp_mul_annihilOp_add]
  · have hne : m ≠ n := by omega
    rw [psiEnd_of_nonneg hm, psiStarEnd_of_neg (lt_of_not_ge hn), createOp_mul_createOp_add]
    simp [hne]
  · have hne : m ≠ n := by omega
    rw [psiEnd_of_neg (lt_of_not_ge hm), psiStarEnd_of_nonneg hn, annihilOp_mul_annihilOp_add]
    simp [hne]
  · rw [psiEnd_of_neg (lt_of_not_ge hm), psiStarEnd_of_neg (lt_of_not_ge hn), add_comm,
      createOp_mul_annihilOp_add]
    simp [eq_comm]

variable (R) in
/-- The Fock representation `FreeFermionAlgebra R →ₐ[R] Module.End R (FockSpace R)`, obtained by
lifting `psiEnd` and `psiStarEnd` via `FreeFermion.liftCAR`. -/
def fockRep : FreeFermionAlgebra R →ₐ[R] Module.End R (FockSpace R) :=
  liftCAR psiEnd psiStarEnd psiEnd_mul_self psiStarEnd_mul_self
    psiEnd_mul_psiEnd_add psiStarEnd_mul_psiStarEnd_add psiEnd_mul_psiStarEnd_add

/-- `fockRep R` sends `ψ_m` to `psiEnd m`. -/
@[simp]
theorem fockRep_psi (m : ℤ) : fockRep R (psi m) = psiEnd m := by
  simp [fockRep]

/-- `fockRep R` sends `ψ*_n` to `psiStarEnd n`. -/
@[simp]
theorem fockRep_psiStar (n : ℤ) : fockRep R (psiStar n) = psiStarEnd n := by
  simp [fockRep]

/-- `FreeFermionAlgebra R`-module structure on `FockSpace R` induced by `fockRep R`. -/
instance instModuleFreeFermionAlgebra : Module (FreeFermionAlgebra R) (FockSpace R) :=
  Module.compHom (FockSpace R) (fockRep R).toRingHom

/-- Scalar multiplication by `R` and `FreeFermionAlgebra R` on `FockSpace R` form a scalar tower
compatible with `Finsupp.module`. -/
instance instIsScalarTowerFreeFermionAlgebra :
    IsScalarTower R (FreeFermionAlgebra R) (FockSpace R) where
  smul_assoc r a v := by
    change fockRep R (r • a) v = r • fockRep R a v
    rw [map_smul, LinearMap.smul_apply]

/-- Scalar multiplication by `R` commutes with the action of `FreeFermionAlgebra R` on
`FockSpace R`. -/
instance instSMulCommClassFreeFermionAlgebra :
    SMulCommClass R (FreeFermionAlgebra R) (FockSpace R) where
  smul_comm r a v := by
    change r • fockRep R a v = fockRep R a (r • v)
    rw [map_smul]

/-- Definitional unfolding of the `FreeFermionAlgebra R`-action on `FockSpace R`. -/
theorem smul_fock_def (A : FreeFermionAlgebra R) (v : FockSpace R) :
    A • v = fockRep R A v :=
  rfl

/-- Action of `ψ_m` on `FockSpace R`. -/
@[simp]
theorem psi_smul_eq (m : ℤ) (v : FockSpace R) :
    psi (R := R) m • v = psiEnd m v := by
  rw [smul_fock_def, fockRep_psi]

/-- Action of `ψ*_n` on `FockSpace R`. -/
@[simp]
theorem psiStar_smul_eq (n : ℤ) (v : FockSpace R) :
    psiStar (R := R) n • v = psiStarEnd n v := by
  rw [smul_fock_def, fockRep_psiStar]

/-- Negative-mode generators `ψ_m` (`m < 0`) annihilate `vacuum R`. -/
theorem psi_smul_vacuum_of_neg {m : ℤ} (hm : m < 0) :
    psi (R := R) m • vacuum R = 0 := by
  simp [psiEnd_of_neg hm, vacuum_def]

/-- Nonnegative-mode conjugate generators `ψ*_n` (`0 ≤ n`) annihilate `vacuum R`. -/
theorem psiStar_smul_vacuum_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    psiStar (R := R) n • vacuum R = 0 := by
  simp [psiStarEnd_of_nonneg hn, vacuum_def]

private def creatorGen (k : ℤ) : FreeFermionAlgebra R :=
  if 0 ≤ k then psi k else psiStar k

private theorem creatorGen_smul (k : ℤ) (v : FockSpace R) :
    creatorGen (R := R) k • v = createOp k v := by
  rw [creatorGen]
  split_ifs with hk
  · rw [psi_smul_eq, psiEnd_of_nonneg hk]
  · rw [psiStar_smul_eq, psiStarEnd_of_neg (lt_of_not_ge hk)]

private theorem prod_creatorGen_smul_vacuum (l : List ℤ) (hl : l.Pairwise (· < ·)) :
    (l.map (creatorGen (R := R))).prod • vacuum R = fockBasis l.toFinset := by
  induction l with
  | nil => simp [vacuum_eq_fockBasis]
  | cons k ks ih =>
    rw [List.pairwise_cons] at hl
    have hk_lt : ∀ x ∈ ks, k < x := hl.1
    have hnot : k ∉ ks.toFinset := by
      rw [List.mem_toFinset]
      exact fun hkmem ↦ lt_irrefl k (hk_lt k hkmem)
    have hfilt : {x ∈ ks.toFinset | x < k} = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      exact not_lt.mpr (le_of_lt (hk_lt x (List.mem_toFinset.mp hx)))
    have hkos : (ks.toFinset.koszulSign k : R) = 1 := by
      rw [Finset.koszulSign_apply, hfilt, Finset.card_empty, pow_zero]
    rw [List.map_cons, List.prod_cons, mul_smul, ih hl.2, creatorGen_smul,
      createOp_fockBasis]
    simp [hnot, hkos]

/-- Every Fock vector `v : FockSpace R` is generated from `vacuum R` by some algebra element
`A : FreeFermionAlgebra R`. -/
theorem exists_smul_vacuum_eq (v : FockSpace R) :
    ∃ A : FreeFermionAlgebra R, A • vacuum R = v := by
  let basisOp : Finset ℤ → FreeFermionAlgebra R := fun S ↦
    ((S.sort (· ≤ ·)).map (creatorGen (R := R))).prod
  have hbasisOp : ∀ S : Finset ℤ, basisOp S • vacuum R = fockBasis S := by
    intro S
    have hto : (S.sort (· ≤ ·)).toFinset = S := by ext x; simp
    dsimp only [basisOp]
    rw [prod_creatorGen_smul_vacuum _ (Finset.sortedLT_sort S).pairwise, hto]
  refine ⟨v.sum fun S c ↦ c • basisOp S, ?_⟩
  let actVac : FreeFermionAlgebra R →ₗ[R] FockSpace R :=
    { toFun := fun A ↦ A • vacuum R
      map_add' := fun A B ↦ add_smul A B (vacuum R)
      map_smul' := fun r A ↦ smul_assoc r A (vacuum R) }
  change actVac (v.sum fun S c ↦ c • basisOp S) = v
  rw [map_finsuppSum]
  have hsum : (v.sum fun S c ↦ actVac (c • basisOp S)) = v.sum fun S c ↦ Finsupp.single S c := by
    refine Finsupp.sum_congr fun S _ ↦ ?_
    change (v S • basisOp S) • vacuum R = Finsupp.single S (v S)
    rw [smul_assoc, hbasisOp S, fockBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsum, Finsupp.sum_single]

end KoszulOperatorsAndRepresentation

section DualFockAndVEV

/-- The dual fermionic Fock space over a semiring `R`, wrapping `FockSpace R` as a distinct
type for bra vectors `⟨S|`. -/
@[ext]
structure DualFockSpace (R : Type*) [Semiring R] where
  /-- Underlying finitely supported function in `FockSpace R`. -/
  toFock : FockSpace R

section DualFockInstances

/-- Pointwise `AddCommMonoid` structure on `DualFockSpace R` induced via `toFock`. -/
instance instAddCommMonoidDualFockSpace {R : Type*} [Semiring R] :
    AddCommMonoid (DualFockSpace R) where
  add u v := ⟨u.toFock + v.toFock⟩
  add_assoc u v w := DualFockSpace.ext (add_assoc u.toFock v.toFock w.toFock)
  zero := ⟨0⟩
  zero_add u := DualFockSpace.ext (zero_add u.toFock)
  add_zero u := DualFockSpace.ext (add_zero u.toFock)
  nsmul n u := ⟨n • u.toFock⟩
  nsmul_zero u := DualFockSpace.ext (zero_nsmul u.toFock)
  nsmul_succ n u := DualFockSpace.ext (succ_nsmul u.toFock n)
  add_comm u v := DualFockSpace.ext (add_comm u.toFock v.toFock)

/-- Pointwise `AddCommGroup` structure on `DualFockSpace R` induced via `toFock`. -/
instance instAddCommGroupDualFockSpace {R : Type*} [Ring R] :
    AddCommGroup (DualFockSpace R) where
  toAddCommMonoid := instAddCommMonoidDualFockSpace
  neg u := ⟨-u.toFock⟩
  sub u v := ⟨u.toFock - v.toFock⟩
  sub_eq_add_neg u v := DualFockSpace.ext (sub_eq_add_neg u.toFock v.toFock)
  zsmul n u := ⟨n • u.toFock⟩
  zsmul_zero' u := DualFockSpace.ext (zero_zsmul u.toFock)
  zsmul_succ' n u := DualFockSpace.ext (SubNegMonoid.zsmul_succ' n u.toFock)
  zsmul_neg' n u := DualFockSpace.ext (SubNegMonoid.zsmul_neg' n u.toFock)
  neg_add_cancel u := DualFockSpace.ext (neg_add_cancel u.toFock)

/-- Scalar `Module R` structure on `DualFockSpace R` induced via `toFock`. -/
instance instModuleDualFockSpace {R : Type*} [Semiring R] :
    Module R (DualFockSpace R) where
  smul r u := ⟨r • u.toFock⟩
  one_smul u := DualFockSpace.ext (one_smul R u.toFock)
  mul_smul r s u := DualFockSpace.ext (mul_smul r s u.toFock)
  smul_zero r := DualFockSpace.ext (smul_zero r)
  smul_add r u v := DualFockSpace.ext (smul_add r u.toFock v.toFock)
  add_smul r s u := DualFockSpace.ext (add_smul r s u.toFock)
  zero_smul u := DualFockSpace.ext (zero_smul R u.toFock)

/-- Underlying Fock vector of `0 : DualFockSpace R`. -/
@[simp]
theorem toFock_zero {R : Type*} [Semiring R] : (0 : DualFockSpace R).toFock = 0 := rfl

/-- `DualFockSpace.toFock` preserves addition. -/
@[simp]
theorem toFock_add {R : Type*} [Semiring R] (u v : DualFockSpace R) :
    (u + v).toFock = u.toFock + v.toFock := rfl

/-- `DualFockSpace.toFock` preserves negation. -/
@[simp]
theorem toFock_neg {R : Type*} [Ring R] (u : DualFockSpace R) :
    (-u).toFock = -u.toFock := rfl

/-- `DualFockSpace.toFock` preserves subtraction. -/
@[simp]
theorem toFock_sub {R : Type*} [Ring R] (u v : DualFockSpace R) :
    (u - v).toFock = u.toFock - v.toFock := rfl

/-- `DualFockSpace.toFock` preserves scalar multiplication. -/
@[simp]
theorem toFock_smul {R : Type*} [Semiring R] (r : R) (u : DualFockSpace R) :
    (r • u).toFock = r • u.toFock := rfl

/-- The dual vacuum bra vector `⟨0|`. -/
def dualVacuum (R : Type*) [Semiring R] : DualFockSpace R :=
  ⟨vacuum R⟩

/-- Definitional equality for `FreeFermion.dualVacuum`. -/
theorem dualVacuum_def (R : Type*) [Semiring R] : dualVacuum R = ⟨vacuum R⟩ := rfl

/-- Over a nontrivial semiring `R`, `dualVacuum R` is nonzero. -/
theorem dualVacuum_ne_zero (R : Type*) [Semiring R] [Nontrivial R] :
    dualVacuum R ≠ 0 :=
  fun h ↦ vacuum_ne_zero R (congrArg DualFockSpace.toFock h)

/-- Over a nontrivial semiring `R`, `DualFockSpace R` is nontrivial. -/
instance instNontrivialDualFockSpace {R : Type*} [Semiring R] [Nontrivial R] :
    Nontrivial (DualFockSpace R) :=
  ⟨⟨dualVacuum R, 0, dualVacuum_ne_zero R⟩⟩

/-- The canonical dual Fock basis vector `⟨S|` indexed by `S : Finset ℤ`. -/
def dualBasis (R : Type*) [Semiring R] (S : Finset ℤ) : DualFockSpace R :=
  ⟨fockBasis S⟩

/-- Definitional equality for `FreeFermion.dualBasis`. -/
theorem dualBasis_def (R : Type*) [Semiring R] (S : Finset ℤ) :
    dualBasis R S = ⟨fockBasis S⟩ := rfl

/-- `dualVacuum R` coincides with `dualBasis R ∅`. -/
theorem dualVacuum_eq_dualBasis (R : Type*) [Semiring R] :
    dualVacuum R = dualBasis R ∅ := rfl

end DualFockInstances

variable {R : Type*} [CommRing R]

variable (R) in
/-- The canonical `R`-linear identification `ω : FockSpace R ≃ₗ[R] DualFockSpace R`. -/
def omega : FockSpace R ≃ₗ[R] DualFockSpace R where
  toFun := DualFockSpace.mk
  invFun := DualFockSpace.toFock
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `omega R` unfolds to `toFock` projection. -/
@[simp]
theorem omega_apply (v : FockSpace R) : (omega R v).toFock = v := rfl

/-- Inverse evaluation of `omega R` returns `w.toFock`. -/
@[simp]
theorem omega_symm_apply (w : DualFockSpace R) : (omega R).symm w = w.toFock := rfl

/-- Explicit wrapper equality `omega R v = ⟨v⟩`. -/
theorem omega_eq_mk (v : FockSpace R) : omega R v = ⟨v⟩ := rfl

/-- `omega R` maps `vacuum R` to `dualVacuum R`. -/
@[simp]
theorem omega_vacuum : omega R (vacuum R) = dualVacuum R := rfl

/-- `omega R` maps `fockBasis S` to `dualBasis R S`. -/
@[simp]
theorem omega_fockBasis (S : Finset ℤ) : omega R (fockBasis S) = dualBasis R S := rfl

/-- Right action of `FreeFermionAlgebra R` on `DualFockSpace R`, defined via Hermitian
conjugation `dagger` and `omega`. -/
def dualAct (w : DualFockSpace R) (A : FreeFermionAlgebra R) : DualFockSpace R :=
  omega R (dagger A • (omega R).symm w)

/-- Definitional equality for `FreeFermion.dualAct`. -/
theorem dualAct_def (w : DualFockSpace R) (A : FreeFermionAlgebra R) :
    dualAct w A = omega R (dagger A • (omega R).symm w) := rfl

/-- `1` acts trivially on `DualFockSpace R`. -/
@[simp]
theorem dualAct_one (w : DualFockSpace R) :
    dualAct w (1 : FreeFermionAlgebra R) = w := by
  rw [dualAct_def, dagger_one, one_smul, LinearEquiv.apply_symm_apply]

/-- `dualAct` is a right action of `FreeFermionAlgebra R`. -/
theorem dualAct_mul (w : DualFockSpace R) (A B : FreeFermionAlgebra R) :
    dualAct w (A * B) = dualAct (dualAct w A) B := by
  simp [dualAct_def, dagger_mul, mul_smul]

/-- `dualAct` is additive in the algebra argument. -/
theorem dualAct_add (w : DualFockSpace R) (A B : FreeFermionAlgebra R) :
    dualAct w (A + B) = dualAct w A + dualAct w B := by
  simp [dualAct_def, map_add, add_smul]

/-- `dualAct` is additive in the dual Fock vector. -/
theorem dualAct_add_left (w₁ w₂ : DualFockSpace R) (A : FreeFermionAlgebra R) :
    dualAct (w₁ + w₂) A = dualAct w₁ A + dualAct w₂ A := by
  simp [dualAct_def, map_add, smul_add]

/-- `dualAct` is `R`-linear in the dual Fock vector. -/
theorem dualAct_smul_left (r : R) (w : DualFockSpace R) (A : FreeFermionAlgebra R) :
    dualAct (r • w) A = r • dualAct w A := by
  rw [dualAct_def, (omega R).symm.map_smul, smul_comm, (omega R).map_smul, dualAct_def]

/-- `dualAct` is `R`-linear in the algebra argument. -/
theorem dualAct_smul_right (r : R) (w : DualFockSpace R) (A : FreeFermionAlgebra R) :
    dualAct w (r • A) = r • dualAct w A := by
  rw [dualAct_def, dagger.map_smul, smul_assoc, (omega R).map_smul, dualAct_def]

/-- `0` in `DualFockSpace R` is preserved by `dualAct`. -/
@[simp]
theorem dualAct_zero_left (A : FreeFermionAlgebra R) :
    dualAct (0 : DualFockSpace R) A = 0 := by
  simp [dualAct_def]

/-- `0` in `FreeFermionAlgebra R` acts as `0` under `dualAct`. -/
@[simp]
theorem dualAct_zero_right (w : DualFockSpace R) :
    dualAct w (0 : FreeFermionAlgebra R) = 0 := by
  simp [dualAct_def]

/-- Relating `omega` on ket states `A • vacuum R` to `dualAct` on `dualVacuum R`. -/
theorem omega_smul_vacuum (A : FreeFermionAlgebra R) :
    omega R (A • vacuum R) = dualAct (dualVacuum R) (dagger A) := by
  simp [dualAct_def, dualVacuum_def]

/-- Nonnegative-mode generators `ψ_n` (`0 ≤ n`) annihilate `dualVacuum R` on the right. -/
theorem dualAct_dualVacuum_psi_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    dualAct (dualVacuum R) (psi n) = 0 := by
  simp [dualAct_def, dualVacuum_def, psiStar_smul_vacuum_of_nonneg hn]

/-- Negative-mode conjugate generators `ψ*_m` (`m < 0`) annihilate `dualVacuum R` on the right. -/
theorem dualAct_dualVacuum_psiStar_of_neg {m : ℤ} (hm : m < 0) :
    dualAct (dualVacuum R) (psiStar m) = 0 := by
  simp [dualAct_def, dualVacuum_def, psi_smul_vacuum_of_neg hm]

/-- Every dual Fock vector `w : DualFockSpace R` is generated from `dualVacuum R` by some
algebra element `A : FreeFermionAlgebra R`. -/
theorem exists_dualAct_dualVacuum_eq (w : DualFockSpace R) :
    ∃ A : FreeFermionAlgebra R, dualAct (dualVacuum R) A = w := by
  obtain ⟨A, hA⟩ := exists_smul_vacuum_eq ((omega R).symm w)
  exact ⟨dagger A, by rw [← omega_smul_vacuum, hA, LinearEquiv.apply_symm_apply]⟩

/-- The vacuum expectation value (VEV) bilinear pairing `DualFockSpace R →ₗ[R] FockSpace R →ₗ[R] R`
given by `⟨w, v⟩ = ∑ S, w S * v S`. -/
def vev : DualFockSpace R →ₗ[R] FockSpace R →ₗ[R] R :=
  LinearMap.mk₂ R (fun w v ↦ w.toFock.sum fun S c ↦ c * v S)
    (fun _ _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _)
    (fun c w v ↦ by
      change ((c • w.toFock).sum fun S a ↦ a * v S) = c * w.toFock.sum fun S a ↦ a * v S
      rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
      exact Finsupp.sum_congr fun S _ ↦ mul_assoc c (w.toFock S) (v S))
    (fun _ _ _ ↦ by simp only [FunLike.coe_add, Pi.add_apply, mul_add, Finsupp.sum_add])
    (fun _ _ _ ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finsupp.mul_sum])

/-- Evaluation of `vev` in terms of `Finsupp.sum`. -/
theorem vev_apply (w : DualFockSpace R) (v : FockSpace R) :
    vev w v = w.toFock.sum fun S c ↦ c * v S := rfl

/-- Pairing `dualBasis R S` with `v : FockSpace R` extracts the coefficient `v S`. -/
@[simp]
theorem vev_dualBasis (S : Finset ℤ) (v : FockSpace R) :
    vev (dualBasis R S) v = v S := by
  rw [vev_apply, dualBasis_def, fockBasis_def, Finsupp.sum_single_index (zero_mul _), one_mul]

/-- Orthonormality of dual and Fock basis vectors under `vev`. -/
theorem vev_dualBasis_fockBasis (S T : Finset ℤ) :
    vev (dualBasis R S) (fockBasis T) = if S = T then 1 else 0 := by
  rw [vev_dualBasis, fockBasis_apply]
  by_cases h : S = T <;> simp [h, eq_comm]

/-- Normalization of the vacuum expectation value: `⟨0|0⟩ = 1`. -/
@[simp]
theorem vev_dualVacuum_vacuum : vev (dualVacuum R) (vacuum R) = 1 := by
  simp [dualVacuum_eq_dualBasis, vacuum_eq_fockBasis]

/-- Symmetry of the bilinear pairing under `omega`: `⟨ω(u), v⟩ = ⟨ω(v), u⟩`. -/
theorem vev_omega_omega (u v : FockSpace R) :
    vev (omega R u) v = vev (omega R v) u := by
  classical
  rw [vev_apply, omega_apply, vev_apply, omega_apply]
  have hu : (u.sum fun S c ↦ c * v S) = ∑ S ∈ u.support ∪ v.support, u S * v S :=
    Finsupp.sum_of_support_subset u Finset.subset_union_left (fun S c ↦ c * v S)
      (fun _ _ ↦ zero_mul _)
  have hv : (v.sum fun S c ↦ c * u S) = ∑ S ∈ u.support ∪ v.support, v S * u S :=
    Finsupp.sum_of_support_subset v Finset.subset_union_right (fun S c ↦ c * u S)
      (fun _ _ ↦ zero_mul _)
  rw [hu, hv]
  exact Finset.sum_congr rfl fun S _ ↦ mul_comm (u S) (v S)

/-- Pairing `w : DualFockSpace R` with `fockBasis S` extracts the coefficient `w.toFock S`. -/
@[simp]
theorem vev_fockBasis (w : DualFockSpace R) (S : Finset ℤ) :
    vev w (fockBasis S) = w.toFock S := by
  calc
    vev w (fockBasis S) = vev (omega R w.toFock) (fockBasis S) := rfl
    _ = vev (omega R (fockBasis S)) w.toFock := vev_omega_omega _ _
    _ = w.toFock S := by simp

private theorem vev_createOp_basis (k : ℤ) (S T : Finset ℤ) :
    vev (omega R (createOp k (fockBasis S))) (fockBasis T) =
      vev (omega R (fockBasis S)) (annihilOp k (fockBasis T)) := by
  by_cases hkS : k ∈ S <;> by_cases hkT : k ∈ T
  · have hne : S ≠ T.erase k := fun h ↦ Finset.notMem_erase k T (h ▸ hkS)
    simp [hkS, hkT, hne, dualBasis_def]
  · simp [hkS, hkT]
  · rw [createOp_fockBasis, annihilOp_fockBasis]
    simp only [hkS, hkT, ↓reduceIte, map_smul, omega_fockBasis, LinearMap.smul_apply,
      vev_dualBasis_fockBasis, smul_eq_mul]
    by_cases hST : insert k S = T
    · subst hST
      simp [Finset.erase_insert hkS, Finset.koszulSign_insert_self]
    · have hne : S ≠ T.erase k := fun h ↦ hST (h ▸ Finset.insert_erase hkT)
      simp [hST, hne]
  · have hne : insert k S ≠ T := fun h ↦ hkT (h ▸ Finset.mem_insert_self k S)
    simp [hkS, hkT, hne, dualBasis_def]

private theorem vev_omega_createOp (k : ℤ) (u v : FockSpace R) :
    vev (omega R (createOp k u)) v = vev (omega R u) (annihilOp k v) := by
  let L₁ : FockSpace R →ₗ[R] FockSpace R →ₗ[R] R :=
    (vev.comp (omega R).toLinearMap).comp (createOp k)
  let L₂ : FockSpace R →ₗ[R] FockSpace R →ₗ[R] R :=
    (LinearMap.lcomp R R (annihilOp k)).comp (vev.comp (omega R).toLinearMap)
  have hL : L₁ = L₂ := by
    apply Finsupp.lhom_ext'; intro S; apply LinearMap.ext_ring
    apply Finsupp.lhom_ext'; intro T; apply LinearMap.ext_ring
    exact vev_createOp_basis k S T
  exact DFunLike.congr_fun (DFunLike.congr_fun hL u) v

private theorem vev_omega_annihilOp (k : ℤ) (u v : FockSpace R) :
    vev (omega R (annihilOp k u)) v = vev (omega R u) (createOp k v) := by
  rw [vev_omega_omega, ← vev_omega_createOp, vev_omega_omega]

/-- Adjointness of `dualAct` and the left `FreeFermionAlgebra R`-action under `vev`:
`⟨w · A, v⟩ = ⟨w, A • v⟩`. -/
theorem vev_dualAct (w : DualFockSpace R) (A : FreeFermionAlgebra R) (v : FockSpace R) :
    vev (dualAct w A) v = vev w (A • v) := by
  induction A using induction_CAR generalizing w v with
  | algebraMap r =>
    rw [dualAct_def, dagger_algebraMap, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul,
      smul_assoc, one_smul, (omega R).map_smul, LinearEquiv.apply_symm_apply, map_smul,
      LinearMap.smul_apply, map_smul]
  | psi m =>
    rw [dualAct_def, dagger_psi, psiStar_smul_eq, psi_smul_eq, omega_symm_apply]
    by_cases hm : 0 ≤ m
    · rw [psiStarEnd_of_nonneg hm, psiEnd_of_nonneg hm]
      exact vev_omega_annihilOp m w.toFock v
    · have hm' : m < 0 := lt_of_not_ge hm
      rw [psiStarEnd_of_neg hm', psiEnd_of_neg hm']
      exact vev_omega_createOp m w.toFock v
  | psiStar n =>
    rw [dualAct_def, dagger_psiStar, psi_smul_eq, psiStar_smul_eq, omega_symm_apply]
    by_cases hn : 0 ≤ n
    · rw [psiEnd_of_nonneg hn, psiStarEnd_of_nonneg hn]
      exact vev_omega_createOp n w.toFock v
    · have hn' : n < 0 := lt_of_not_ge hn
      rw [psiEnd_of_neg hn', psiStarEnd_of_neg hn']
      exact vev_omega_annihilOp n w.toFock v
  | mul a b iha ihb => rw [dualAct_mul, ihb, iha, mul_smul]
  | add a b iha ihb => rw [dualAct_add, map_add, LinearMap.add_apply, iha, ihb, add_smul, map_add]

/-- Left nondegeneracy of `vev`: `v = 0` iff `vev w v = 0` for all `w : DualFockSpace R`. -/
theorem vev_left_eq_zero_iff {v : FockSpace R} :
    (∀ w : DualFockSpace R, vev w v = 0) ↔ v = 0 := by
  constructor
  · intro h; ext S; simpa using h (dualBasis R S)
  · rintro rfl w; simp

/-- Right nondegeneracy of `vev`: `w = 0` iff `vev w v = 0` for all `v : FockSpace R`. -/
theorem vev_right_eq_zero_iff {w : DualFockSpace R} :
    (∀ v : FockSpace R, vev w v = 0) ↔ w = 0 := by
  constructor
  · intro h; ext S; simpa using h (fockBasis S)
  · rintro rfl v; simp

/-- Vacuum expectation value of an algebra element `A : FreeFermionAlgebra R` in the vacuum
`|0⟩`: `vev0 A = ⟨0| A |0⟩`. -/
def vev0 (A : FreeFermionAlgebra R) : R :=
  vev (dualVacuum R) (A • vacuum R)

/-- Definitional equality for `FreeFermion.vev0`. -/
theorem vev0_def (A : FreeFermionAlgebra R) :
    vev0 A = vev (dualVacuum R) (A • vacuum R) := rfl

/-- `vev0` as an `R`-linear functional `FreeFermionAlgebra R →ₗ[R] R`. -/
def vev0Linear : FreeFermionAlgebra R →ₗ[R] R where
  toFun := vev0
  map_add' A B := by simp [vev0_def, add_smul]
  map_smul' r A := by simp [vev0_def, smul_assoc]

/-- Evaluation of `vev0Linear`. -/
@[simp]
theorem vev0Linear_apply (A : FreeFermionAlgebra R) : vev0Linear A = vev0 A := rfl

/-- `vev0` maps `0` to `0`. -/
@[simp]
theorem vev0_zero : vev0 (0 : FreeFermionAlgebra R) = 0 := by simp [vev0_def]

/-- `vev0` is additive. -/
theorem vev0_add (A B : FreeFermionAlgebra R) : vev0 (A + B) = vev0 A + vev0 B := by
  simp [vev0_def, add_smul]

/-- `vev0` is subtractive. -/
theorem vev0_sub (A B : FreeFermionAlgebra R) : vev0 (A - B) = vev0 A - vev0 B :=
  vev0Linear.map_sub A B

/-- `vev0` is `R`-homogeneous. -/
theorem vev0_smul (r : R) (A : FreeFermionAlgebra R) : vev0 (r • A) = r * vev0 A := by
  simp [vev0_def, smul_assoc]

/-- `vev0 1 = 1`. -/
@[simp]
theorem vev0_one : vev0 (1 : FreeFermionAlgebra R) = 1 := by simp [vev0_def]

/-- `vev0` is invariant under Hermitian conjugation `dagger`. -/
theorem vev0_dagger (A : FreeFermionAlgebra R) : vev0 (dagger A) = vev0 A := by
  calc
    vev0 (dagger A) = vev (omega R (vacuum R)) (dagger A • vacuum R) := rfl
    _ = vev (omega R (dagger A • vacuum R)) (vacuum R) := vev_omega_omega _ _
    _ = vev (dualAct (dualVacuum R) A) (vacuum R) := rfl
    _ = vev (dualVacuum R) (A • vacuum R) := vev_dualAct _ _ _
    _ = vev0 A := rfl

/-- `vev0 (A * ψ_m) = 0` when `m < 0`. -/
theorem vev0_mul_psi_of_neg (A : FreeFermionAlgebra R) {m : ℤ} (hm : m < 0) :
    vev0 (A * psi m) = 0 := by
  rw [vev0_def, mul_smul, psi_smul_vacuum_of_neg hm, smul_zero, map_zero]

/-- `vev0 (A * ψ*_n) = 0` when `0 ≤ n`. -/
theorem vev0_mul_psiStar_of_nonneg (A : FreeFermionAlgebra R) {n : ℤ} (hn : 0 ≤ n) :
    vev0 (A * psiStar n) = 0 := by
  rw [vev0_def, mul_smul, psiStar_smul_vacuum_of_nonneg hn, smul_zero, map_zero]

/-- `vev0 (ψ_n * A) = 0` when `0 ≤ n`. -/
theorem vev0_psi_mul_of_nonneg {n : ℤ} (A : FreeFermionAlgebra R) (hn : 0 ≤ n) :
    vev0 (psi n * A) = 0 := by
  rw [vev0_def, mul_smul, ← vev_dualAct, dualAct_dualVacuum_psi_of_nonneg hn, map_zero,
    LinearMap.zero_apply]

/-- `vev0 (ψ*_m * A) = 0` when `m < 0`. -/
theorem vev0_psiStar_mul_of_neg {m : ℤ} (A : FreeFermionAlgebra R) (hm : m < 0) :
    vev0 (psiStar m * A) = 0 := by
  rw [vev0_def, mul_smul, ← vev_dualAct, dualAct_dualVacuum_psiStar_of_neg hm, map_zero,
    LinearMap.zero_apply]

/-- Two-point vacuum expectation value `⟨0| ψ_m ψ*_n |0⟩ = δ_{m, n} 1_{m < 0}`. -/
theorem vev0_psi_psiStar (m n : ℤ) :
    vev0 (R := R) (psi m * psiStar n) = if m = n ∧ m < 0 then 1 else 0 := by
  by_cases hm : 0 ≤ m
  · have hnot : ¬(m = n ∧ m < 0) := fun h ↦ (not_le.mpr h.2) hm
    simp [hnot, vev0_psi_mul_of_nonneg _ hm]
  · have hm' : m < 0 := lt_of_not_ge hm
    by_cases hn : 0 ≤ n
    · have hnot : ¬(m = n ∧ m < 0) := fun h ↦ by omega
      simp [hnot, vev0_mul_psiStar_of_nonneg _ hn]
    · have hcar : psi (R := R) m * psiStar n = (if m = n then 1 else 0) - psiStar n * psi m := by
        rw [← psi_mul_psiStar_add (R := R) m n]; abel
      rw [hcar, vev0_sub, vev0_psiStar_mul_of_neg _ (lt_of_not_ge hn), sub_zero]
      by_cases hmn : m = n
      · subst hmn; simp [hm']
      · simp [hmn]

/-- Two-point vacuum expectation value `⟨0| ψ*_m ψ_n |0⟩ = δ_{m, n} 1_{0 ≤ m}`. -/
theorem vev0_psiStar_psi (m n : ℤ) :
    vev0 (R := R) (psiStar m * psi n) = if m = n ∧ 0 ≤ m then 1 else 0 := by
  by_cases hm : m < 0
  · have hnot : ¬(m = n ∧ 0 ≤ m) := fun h ↦ (not_le.mpr hm) h.2
    simp [hnot, vev0_psiStar_mul_of_neg _ hm]
  · have hm' : 0 ≤ m := le_of_not_gt hm
    by_cases hn : n < 0
    · have hnot : ¬(m = n ∧ 0 ≤ m) := fun h ↦ by omega
      simp [hnot, vev0_mul_psi_of_neg _ hn]
    · have hcar : psiStar (R := R) m * psi n = (if m = n then 1 else 0) - psi n * psiStar m := by
        rw [← psiStar_mul_psi_add (R := R) m n]; abel
      rw [hcar, vev0_sub, vev0_psi_mul_of_nonneg _ (le_of_not_gt hn), sub_zero]
      by_cases hmn : m = n
      · subst hmn; simp [hm']
      · simp [hmn]

private def isAnnihAt (m : ℤ) : ℤ ⊕ ℤ → Bool
  | Sum.inl k => decide (k < m)
  | Sum.inr k => decide (m ≤ k)

variable (R) in
private def genWord (w : List (ℤ ⊕ ℤ)) : FreeFermionAlgebra R :=
  (w.map (Sum.elim psi psiStar)).prod

private theorem genWord_append (u v : List (ℤ ⊕ ℤ)) :
    genWord R (u ++ v) = genWord R u * genWord R v := by simp [genWord]

private theorem gen_anticomm (g h : ℤ ⊕ ℤ) :
    ∃ c : R, Sum.elim (psi (R := R)) psiStar g * Sum.elim psi psiStar h +
      Sum.elim psi psiStar h * Sum.elim psi psiStar g = algebraMap R _ c := by
  rcases g with a | a <;> rcases h with b | b
  · exact ⟨0, by simp [psi_mul_psi_add]⟩
  · refine ⟨if a = b then 1 else 0, ?_⟩
    rw [Sum.elim_inl, Sum.elim_inr, psi_mul_psiStar_add]; split_ifs <;> simp
  · refine ⟨if b = a then 1 else 0, ?_⟩
    rw [Sum.elim_inr, Sum.elim_inl, psiStar_mul_psi_add]
    split_ifs with hba hab <;> [simp; omega; omega; simp]
  · exact ⟨0, by simp [psiStar_mul_psiStar_add]⟩

private theorem smul_genWord_sum_mul (c : R) (w : List (ℤ ⊕ ℤ)) (l : List (R × List (ℤ ⊕ ℤ))) :
    (c • genWord R w) * (l.map fun p ↦ p.1 • genWord R p.2).sum =
      ((l.map fun p ↦ (c * p.1, w ++ p.2)).map fun p ↦ p.1 • genWord R p.2).sum := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih]
    congr 1; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, genWord_append]

private theorem linear_comb_genWord (A : FreeFermionAlgebra R) :
    ∃ l : List (R × List (ℤ ⊕ ℤ)), A = (l.map fun p ↦ p.1 • genWord R p.2).sum := by
  induction A using induction_CAR with
  | algebraMap r => exact ⟨[(r, [])], by simp [genWord, Algebra.algebraMap_eq_smul_one]⟩
  | psi m => exact ⟨[(1, [Sum.inl m])], by simp [genWord]⟩
  | psiStar n => exact ⟨[(1, [Sum.inr n])], by simp [genWord]⟩
  | add a b ha hb =>
    rcases ha with ⟨la, rfl⟩; rcases hb with ⟨lb, rfl⟩; exact ⟨la ++ lb, by simp⟩
  | mul a b ha hb =>
    rcases ha with ⟨la, rfl⟩; rcases hb with ⟨lb, rfl⟩
    refine ⟨la.flatMap fun p ↦ lb.map fun q ↦ (p.1 * q.1, p.2 ++ q.2), ?_⟩
    induction la with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, List.flatMap_cons, List.map_append,
        List.sum_append, ih, smul_genWord_sum_mul]

private theorem eq_zero_of_annihilates_vacuum (m : ℤ)
    (δ : FreeFermionAlgebra R →ₗ[R] R)
    (h1 : δ 1 = 0)
    (hR_psi : ∀ A {k : ℤ}, k < m → δ (A * psi k) = 0)
    (hR_psiStar : ∀ A {k : ℤ}, m ≤ k → δ (A * psiStar k) = 0)
    (hL_psi : ∀ {k : ℤ} A, m ≤ k → δ (psi k * A) = 0)
    (hL_psiStar : ∀ {k : ℤ} A, k < m → δ (psiStar k * A) = 0)
    (A : FreeFermionAlgebra R) : δ A = 0 := by
  have hR_gen : ∀ (B : FreeFermionAlgebra R) (g : ℤ ⊕ ℤ),
      isAnnihAt m g = true → δ (B * Sum.elim psi psiStar g) = 0 := by
    intro B g hg; cases g with
    | inl k => exact hR_psi B (by simpa [isAnnihAt] using hg)
    | inr k => exact hR_psiStar B (by simpa [isAnnihAt] using hg)
  have hL_gen : ∀ (g : ℤ ⊕ ℤ) (B : FreeFermionAlgebra R),
      isAnnihAt m g = false → δ (Sum.elim psi psiStar g * B) = 0 := by
    intro g B hg; cases g with
    | inl k => exact hL_psi B (by simpa [isAnnihAt] using hg)
    | inr k => exact hL_psiStar B (by simpa [isAnnihAt] using hg)
  have hword_len : ∀ n : ℕ, ∀ w : List (ℤ ⊕ ℤ), w.length = n → δ (genWord R w) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hw
      cases w with
      | nil => simpa [genWord] using h1
      | cons g ws =>
        cases hg : isAnnihAt m g
        · change δ (Sum.elim psi psiStar g * genWord R ws) = 0
          exact hL_gen g (genWord R ws) hg
        · have hbubble : ∀ (ts p : List (ℤ ⊕ ℤ)),
              p.length + 1 + ts.length = n → δ (genWord R (p ++ g :: ts)) = 0 := by
            intro ts
            induction ts with
            | nil =>
              intro p _
              have hprod : genWord R (p ++ [g]) = genWord R p * Sum.elim psi psiStar g := by
                simp [genWord]
              rw [hprod]
              exact hR_gen (genWord R p) g hg
            | cons h ts' ihts =>
              intro p hp
              obtain ⟨c, hc⟩ := gen_anticomm (R := R) g h
              have hswap : Sum.elim (psi (R := R)) psiStar g * Sum.elim psi psiStar h =
                  -(Sum.elim psi psiStar h * Sum.elim psi psiStar g) + algebraMap R _ c := by
                rw [← hc]; abel
              have hword : genWord R (p ++ g :: h :: ts') =
                  -(genWord R ((p ++ [h]) ++ g :: ts')) + c • genWord R (p ++ ts') := by
                have h1' : genWord R (p ++ g :: h :: ts') =
                    genWord R p * (Sum.elim psi psiStar g * Sum.elim psi psiStar h) *
                      genWord R ts' := by simp [genWord, mul_assoc]
                have h2' : genWord R ((p ++ [h]) ++ g :: ts') =
                    genWord R p * (Sum.elim psi psiStar h * Sum.elim psi psiStar g) *
                      genWord R ts' := by simp [genWord, mul_assoc]
                rw [h1', h2', hswap, mul_add, add_mul, mul_neg, neg_mul,
                  Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
                  genWord_append]
              rw [hword, map_add, map_neg, map_smul]
              have hcons : (h :: ts').length = ts'.length + 1 := List.length_cons
              have hlen_short : (p ++ ts').length < n := by
                rw [List.length_append]; omega
              have hlen_next : (p ++ [h]).length + 1 + ts'.length = n := by
                rw [List.length_append, List.length_cons, List.length_nil]; omega
              rw [ihts (p ++ [h]) hlen_next, ih (p ++ ts').length hlen_short (p ++ ts') rfl,
                neg_zero, smul_zero, add_zero]
          exact hbubble ws [] (by rw [List.length_cons] at hw; simp; omega)
  obtain ⟨l, rfl⟩ := linear_comb_genWord A
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_smul]
    rw [hword_len p.2.length p.2 rfl, smul_zero, zero_add, ih]

/-- Uniqueness of the VEV pairing characterized by `B (dualVacuum R) (vacuum R) = 1` and
adjointness of `dualAct` on the generators `ψ_m` and `ψ*_n`. -/
theorem vev_unique_of_generators (B : DualFockSpace R →ₗ[R] FockSpace R →ₗ[R] R)
    (hvac : B (dualVacuum R) (vacuum R) = 1)
    (hpsi : ∀ (w : DualFockSpace R) (m : ℤ) (v : FockSpace R),
      B (dualAct w (psi (R := R) m)) v = B w (psi (R := R) m • v))
    (hpsiStar : ∀ (w : DualFockSpace R) (n : ℤ) (v : FockSpace R),
      B (dualAct w (psiStar (R := R) n)) v = B w (psiStar (R := R) n • v)) :
    B = vev := by
  have hadj : ∀ (A : FreeFermionAlgebra R) (w : DualFockSpace R) (v : FockSpace R),
      B (dualAct w A) v = B w (A • v) := by
    intro A
    induction A using induction_CAR with
    | algebraMap r =>
      intro w v
      rw [dualAct_def, dagger_algebraMap, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul,
        omega_symm_apply, show omega R (r • w.toFock) = r • w from rfl, map_smul,
        LinearMap.smul_apply, smul_assoc, one_smul, map_smul]
    | psi m => intro w v; exact hpsi w m v
    | psiStar n => intro w v; exact hpsiStar w n v
    | mul a b iha ihb => intro w v; rw [dualAct_mul, ihb, iha, mul_smul]
    | add a b iha ihb =>
      intro w v; rw [dualAct_add, map_add, LinearMap.add_apply, iha, ihb, add_smul, map_add]
  have hvev0 : ∀ A : FreeFermionAlgebra R, B (dualVacuum R) (A • vacuum R) = vev0 A := by
    let φB : FreeFermionAlgebra R →ₗ[R] R :=
      { toFun := fun A ↦ B (dualVacuum R) (A • vacuum R)
        map_add' := fun a b ↦ by simp [add_smul]
        map_smul' := fun r a ↦ by simp [smul_assoc] }
    let δ : FreeFermionAlgebra R →ₗ[R] R := φB - vev0Linear
    intro A
    have hδ : δ A = 0 := by
      refine eq_zero_of_annihilates_vacuum (R := R) 0 δ ?_ ?_ ?_ ?_ ?_ A
      · simp [δ, φB, hvac]
      · intro X k hk
        simp [δ, φB, mul_smul, psi_smul_vacuum_of_neg hk, vev0_mul_psi_of_neg _ hk]
      · intro X k hk
        simp [δ, φB, mul_smul, psiStar_smul_vacuum_of_nonneg hk, vev0_mul_psiStar_of_nonneg _ hk]
      · intro k X hk
        change B (dualVacuum R) ((psi k * X) • vacuum R) - vev0 (psi k * X) = 0
        rw [mul_smul, ← hadj, dualAct_dualVacuum_psi_of_nonneg hk, map_zero,
          LinearMap.zero_apply, vev0_psi_mul_of_nonneg X hk, sub_zero]
      · intro k X hk
        change B (dualVacuum R) ((psiStar k * X) • vacuum R) - vev0 (psiStar k * X) = 0
        rw [mul_smul, ← hadj, dualAct_dualVacuum_psiStar_of_neg hk, map_zero,
          LinearMap.zero_apply, vev0_psiStar_mul_of_neg X hk, sub_zero]
    exact sub_eq_zero.mp hδ
  apply LinearMap.ext; intro w; apply LinearMap.ext; intro v
  obtain ⟨A₁, rfl⟩ := exists_dualAct_dualVacuum_eq w
  obtain ⟨A₂, rfl⟩ := exists_smul_vacuum_eq v
  rw [hadj, ← mul_smul, hvev0 (A₁ * A₂), vev0_def, mul_smul, ← vev_dualAct]

/-- Uniqueness of the VEV pairing characterized by `B (dualVacuum R) (vacuum R) = 1` and
`B (dualAct w A) v = B w (A • v)`. -/
theorem vev_unique (B : DualFockSpace R →ₗ[R] FockSpace R →ₗ[R] R)
    (hvac : B (dualVacuum R) (vacuum R) = 1)
    (hadj : ∀ w A v, B (dualAct w A) v = B w (A • v)) :
    B = vev :=
  vev_unique_of_generators B hvac (fun w m v ↦ hadj w (psi m) v)
    (fun w n v ↦ hadj w (psiStar n) v)

end DualFockAndVEV

section ShiftedVacua

variable {R : Type*} [CommRing R]

/-- The charge-`m` shifted vacuum state `|m⟩` in `FockSpace R`:
`(ψ_{m-1} ⋯ ψ_0) |0⟩` for `m ≥ 0`, and `(ψ*_m ⋯ ψ*_{-1}) |0⟩` for `m < 0`. -/
def shiftedVacuum (m : ℤ) : FockSpace R :=
  if 0 ≤ m then
    ((List.range m.toNat).reverse.map fun k : ℕ ↦ psi (R := R) (k : ℤ)).prod • vacuum R
  else
    ((List.range (-m).toNat).map fun k : ℕ ↦ psiStar (R := R) (m + (k : ℤ))).prod • vacuum R

/-- Definitional equality for `FreeFermion.shiftedVacuum`. -/
theorem shiftedVacuum_def (m : ℤ) :
    shiftedVacuum (R := R) m =
      if 0 ≤ m then
        ((List.range m.toNat).reverse.map fun k : ℕ ↦ psi (R := R) (k : ℤ)).prod • vacuum R
      else
        ((List.range (-m).toNat).map fun k : ℕ ↦ psiStar (R := R) (m + (k : ℤ))).prod •
          vacuum R := rfl

/-- `shiftedVacuum 0` coincides with `vacuum R`. -/
@[simp]
theorem shiftedVacuum_zero : shiftedVacuum (R := R) 0 = vacuum R := by simp [shiftedVacuum]

/-- Formula for `shiftedVacuum m` when `0 ≤ m`. -/
theorem shiftedVacuum_nonneg {m : ℤ} (hm : 0 ≤ m) :
    shiftedVacuum (R := R) m =
      ((List.range m.toNat).reverse.map fun k : ℕ ↦ psi (R := R) (k : ℤ)).prod • vacuum R := by
  simp [shiftedVacuum_def, hm]

/-- Formula for `shiftedVacuum m` when `m < 0`. -/
theorem shiftedVacuum_neg {m : ℤ} (hm : m < 0) :
    shiftedVacuum (R := R) m =
      ((List.range (-m).toNat).map fun k : ℕ ↦ psiStar (R := R) (m + (k : ℤ))).prod •
        vacuum R := by
  simp [shiftedVacuum_def, not_le.mpr hm]

variable (R) in
/-- The charge-`m` shifted dual vacuum bra vector `⟨m| = ω(|m⟩)`. -/
def shiftedDualVacuum (m : ℤ) : DualFockSpace R :=
  omega R (shiftedVacuum m)

/-- Definitional equality for `FreeFermion.shiftedDualVacuum`. -/
theorem shiftedDualVacuum_def (m : ℤ) :
    shiftedDualVacuum R m = omega R (shiftedVacuum m) := rfl

/-- `shiftedDualVacuum R 0` coincides with `dualVacuum R`. -/
@[simp]
theorem shiftedDualVacuum_zero : shiftedDualVacuum R 0 = dualVacuum R := by simp [shiftedDualVacuum]

/-- Closed form for `shiftedDualVacuum R m` when `0 ≤ m`:
`⟨m| = ⟨0| ◁ (ψ*_0 ψ*_1 ⋯ ψ*_{m-1})`. -/
theorem shiftedDualVacuum_nonneg {m : ℤ} (hm : 0 ≤ m) :
    shiftedDualVacuum R m =
      dualAct (dualVacuum R)
        (((List.range m.toNat).map fun k : ℕ ↦ psiStar (k : ℤ)).prod) := by
  rw [shiftedDualVacuum_def, shiftedVacuum_nonneg hm, omega_smul_vacuum, dagger_list_prod,
    List.map_map, ← List.map_reverse, List.reverse_reverse]
  simp only [Function.comp_def, dagger_psi]

/-- Closed form for `shiftedDualVacuum R m` when `m < 0`:
`⟨m| = ⟨0| ◁ (ψ_{-1} ⋯ ψ_m)`. -/
theorem shiftedDualVacuum_neg {m : ℤ} (hm : m < 0) :
    shiftedDualVacuum R m =
      dualAct (dualVacuum R)
        (((List.range (-m).toNat).reverse.map fun k : ℕ ↦ psi (m + (k : ℤ))).prod) := by
  rw [shiftedDualVacuum_def, shiftedVacuum_neg hm, omega_smul_vacuum, dagger_list_prod,
    List.map_map, ← List.map_reverse]
  simp only [Function.comp_def, dagger_psiStar]

private theorem prod_psi_range_reverse_smul_vacuum (n : ℕ) :
    ((List.range n).reverse.map fun k : ℕ ↦ psi (R := R) (k : ℤ)).prod • vacuum R =
      ((-1 : R) ^ (n * (n - 1) / 2)) • fockBasis (Finset.Ico (0 : ℤ) (n : ℤ)) := by
  induction n with
  | zero => simp [vacuum_eq_fockBasis]
  | succ n ih =>
    have hpow : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
      have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
        rcases n with _ | k
        · simp
        · simp only [Nat.add_sub_cancel]; ring
      rw [hmul, Nat.add_mul_div_left _ n (by norm_num)]
    have hnot : (n : ℤ) ∉ Finset.Ico (0 : ℤ) (n : ℤ) := by simp
    have hfilt : {x ∈ Finset.Ico (0 : ℤ) (n : ℤ) | x < (n : ℤ)} = Finset.Ico (0 : ℤ) (n : ℤ) :=
      Finset.filter_true_of_mem fun x hx ↦ (Finset.mem_Ico.mp hx).2
    have hkos : ((Finset.Ico (0 : ℤ) (n : ℤ)).koszulSign (n : ℤ) : R) = (-1 : R) ^ n := by
      rw [Finset.koszulSign_apply, hfilt, Int.card_Ico, sub_zero, Int.toNat_natCast]
    have hins : insert (n : ℤ) (Finset.Ico (0 : ℤ) (n : ℤ)) =
        Finset.Ico (0 : ℤ) ((n + 1 : ℕ) : ℤ) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.map_cons, List.prod_cons, mul_smul, ih,
      smul_comm, psi_smul_eq, psiEnd_of_nonneg (Int.natCast_nonneg n), createOp_fockBasis]
    simp [hnot, hkos, hins, smul_smul, ← pow_add, add_comm n _, hpow]

/-- Closed form for `shiftedVacuum m` when `0 ≤ m` in terms of `fockBasis (Finset.Ico 0 m)`. -/
theorem shiftedVacuum_eq_fockBasis_nonneg {m : ℤ} (hm : 0 ≤ m) :
    shiftedVacuum (R := R) m =
      ((-1 : R) ^ (m.toNat * (m.toNat - 1) / 2)) • fockBasis (Finset.Ico 0 m) := by
  rw [shiftedVacuum_nonneg hm, prod_psi_range_reverse_smul_vacuum, Int.toNat_of_nonneg hm]

private theorem prod_psiStar_range_smul_vacuum :
    ∀ (n : ℕ) (m : ℤ), m + (n : ℤ) ≤ 0 →
      ((List.range n).map fun k : ℕ ↦ psiStar (R := R) (m + (k : ℤ))).prod • vacuum R =
        fockBasis (Finset.Ico m (m + (n : ℤ))) := by
  intro n
  induction n with
  | zero => intro m _; simp [vacuum_eq_fockBasis]
  | succ n ih =>
    intro m hmn
    have hmn' : (m + 1) + (n : ℤ) ≤ 0 := by omega
    have hm_neg : m < 0 := by omega
    have hnot : m ∉ Finset.Ico (m + 1) ((m + 1) + (n : ℤ)) := by
      simp only [Finset.mem_Ico]; omega
    have hfilt : {x ∈ Finset.Ico (m + 1) ((m + 1) + (n : ℤ)) | x < m} = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x hx; simp only [Finset.mem_Ico] at hx; omega
    have hkos : ((Finset.Ico (m + 1) ((m + 1) + (n : ℤ))).koszulSign m : R) = 1 := by
      rw [Finset.koszulSign_apply, hfilt, Finset.card_empty, pow_zero]
    have hins : insert m (Finset.Ico (m + 1) ((m + 1) + (n : ℤ))) =
        Finset.Ico m (m + ((n + 1 : ℕ) : ℤ)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hmap : ((List.range (n + 1)).map fun k : ℕ ↦ psiStar (R := R) (m + (k : ℤ))) =
        psiStar m :: ((List.range n).map fun k : ℕ ↦ psiStar ((m + 1) + (k : ℤ))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.cast_zero, add_zero, Function.comp_def, Nat.cast_succ]
      congr 1
      refine List.map_congr_left fun k _ ↦ by ring_nf
    rw [hmap, List.prod_cons, mul_smul, ih (m + 1) hmn', psiStar_smul_eq,
      psiStarEnd_of_neg hm_neg, createOp_fockBasis]
    simp [hnot, hkos, hins]

/-- Closed form for `shiftedVacuum m` when `m < 0` in terms of `fockBasis (Finset.Ico m 0)`. -/
theorem shiftedVacuum_eq_fockBasis_neg {m : ℤ} (hm : m < 0) :
    shiftedVacuum (R := R) m = fockBasis (Finset.Ico m 0) := by
  rw [shiftedVacuum_neg hm]
  have hle : m + ((-m).toNat : ℤ) ≤ 0 := by omega
  have hadd : m + ((-m).toNat : ℤ) = 0 := by omega
  rw [← hadd]
  exact prod_psiStar_range_smul_vacuum (R := R) (-m).toNat m hle

/-- Normalization of the charge-`m` shifted vacuum pairing: `⟨m|m⟩ = 1`. -/
theorem vev_shiftedDualVacuum_shiftedVacuum (m : ℤ) :
    vev (shiftedDualVacuum R m) (shiftedVacuum m) = 1 := by
  by_cases hm : 0 ≤ m
  · rw [shiftedDualVacuum_def, shiftedVacuum_eq_fockBasis_nonneg hm]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, omega_fockBasis,
      vev_dualBasis_fockBasis, ite_true, mul_one, ← pow_add, ← two_mul, pow_mul]
    simp
  · have hm' : m < 0 := lt_of_not_ge hm
    rw [shiftedDualVacuum_def, shiftedVacuum_eq_fockBasis_neg hm', omega_fockBasis,
      vev_dualBasis_fockBasis]
    simp

/-- Generators `ψ_k` with `k < m` annihilate the shifted vacuum `|m⟩`. -/
theorem psi_smul_shiftedVacuum_of_lt {m k : ℤ} (hk : k < m) :
    psi (R := R) k • shiftedVacuum (R := R) m = 0 := by
  by_cases hm : 0 ≤ m
  · rw [shiftedVacuum_eq_fockBasis_nonneg hm, smul_comm, psi_smul_eq]
    by_cases hk0 : 0 ≤ k
    · have hkmem : k ∈ Finset.Ico 0 m := Finset.mem_Ico.mpr ⟨hk0, hk⟩
      simp [psiEnd_of_nonneg hk0, hkmem]
    · have hknot : k ∉ Finset.Ico 0 m := by simp only [Finset.mem_Ico]; omega
      simp [psiEnd_of_neg (lt_of_not_ge hk0), hknot]
  · have hm' : m < 0 := lt_of_not_ge hm
    have hknot : k ∉ Finset.Ico m 0 := by simp only [Finset.mem_Ico]; omega
    rw [shiftedVacuum_eq_fockBasis_neg hm', psi_smul_eq, psiEnd_of_neg (lt_trans hk hm')]
    simp [hknot]

/-- Conjugate generators `ψ*_k` with `m ≤ k` annihilate the shifted vacuum `|m⟩`. -/
theorem psiStar_smul_shiftedVacuum_of_ge {m k : ℤ} (hk : m ≤ k) :
    psiStar (R := R) k • shiftedVacuum (R := R) m = 0 := by
  by_cases hm : 0 ≤ m
  · have hknot : k ∉ Finset.Ico 0 m := by simp only [Finset.mem_Ico]; omega
    rw [shiftedVacuum_eq_fockBasis_nonneg hm, smul_comm, psiStar_smul_eq,
      psiStarEnd_of_nonneg (le_trans hm hk)]
    simp [hknot]
  · have hm' : m < 0 := lt_of_not_ge hm
    rw [shiftedVacuum_eq_fockBasis_neg hm', psiStar_smul_eq]
    by_cases hk0 : 0 ≤ k
    · have hknot : k ∉ Finset.Ico m 0 := by simp only [Finset.mem_Ico]; omega
      simp [psiStarEnd_of_nonneg hk0, hknot]
    · have hkmem : k ∈ Finset.Ico m 0 := Finset.mem_Ico.mpr ⟨hk, lt_of_not_ge hk0⟩
      simp [psiStarEnd_of_neg (lt_of_not_ge hk0), hkmem]

/-- Generators `ψ_k` with `m ≤ k` annihilate the shifted dual vacuum `⟨m|` on the right. -/
theorem dualAct_shiftedDualVacuum_psi_of_ge {m k : ℤ} (hk : m ≤ k) :
    dualAct (shiftedDualVacuum R m) (psi k) = 0 := by
  rw [shiftedDualVacuum_def, dualAct_def, omega_symm_apply, omega_apply, dagger_psi,
    psiStar_smul_shiftedVacuum_of_ge hk, map_zero]

/-- Conjugate generators `ψ*_k` with `k < m` annihilate the shifted dual vacuum `⟨m|` on the
right. -/
theorem dualAct_shiftedDualVacuum_psiStar_of_lt {m k : ℤ} (hk : k < m) :
    dualAct (shiftedDualVacuum R m) (psiStar k) = 0 := by
  rw [shiftedDualVacuum_def, dualAct_def, omega_symm_apply, omega_apply, dagger_psiStar,
    psi_smul_shiftedVacuum_of_lt hk, map_zero]

/-- Shifted vacuum expectation values reduce to ordinary vacuum expectation values via
`shiftEquiv (-m)`: `⟨m| A |m⟩ = ⟨0| shiftEquiv (-m) A |0⟩`. -/
theorem vev_shifted_eq_vev0_shiftEquiv (m : ℤ) (A : FreeFermionAlgebra R) :
    vev (shiftedDualVacuum R m) (A • shiftedVacuum m) = vev0 (shiftEquiv (-m) A) := by
  let φ₁ : FreeFermionAlgebra R →ₗ[R] R :=
    { toFun := fun X ↦ vev (shiftedDualVacuum R m) (X • shiftedVacuum m)
      map_add' := fun a b ↦ by simp [add_smul]
      map_smul' := fun r a ↦ by simp [smul_assoc] }
  let φ₂ : FreeFermionAlgebra R →ₗ[R] R :=
    vev0Linear.comp (shiftEquiv (R := R) (-m)).toAlgHom.toLinearMap
  let δ : FreeFermionAlgebra R →ₗ[R] R := φ₁ - φ₂
  have hδ : δ A = 0 := by
    refine eq_zero_of_annihilates_vacuum (R := R) m δ ?_ ?_ ?_ ?_ ?_ A
    · simp [δ, φ₁, φ₂, vev_shiftedDualVacuum_shiftedVacuum]
    · intro X k hk
      have hkm : k + -m < 0 := by omega
      simp [δ, φ₁, φ₂, mul_smul, psi_smul_shiftedVacuum_of_lt hk, vev0_mul_psi_of_neg _ hkm]
    · intro X k hk
      have hkm : 0 ≤ k + -m := by omega
      simp [δ, φ₁, φ₂, mul_smul, psiStar_smul_shiftedVacuum_of_ge hk,
        vev0_mul_psiStar_of_nonneg _ hkm]
    · intro k X hk
      have hkm : 0 ≤ k + -m := by omega
      change vev (shiftedDualVacuum R m) ((psi k * X) • shiftedVacuum m) -
        vev0 (shiftEquiv (-m) (psi k * X)) = 0
      rw [mul_smul, ← vev_dualAct, dualAct_shiftedDualVacuum_psi_of_ge hk, map_zero,
        LinearMap.zero_apply, map_mul, shiftEquiv_psi, vev0_psi_mul_of_nonneg _ hkm, sub_zero]
    · intro k X hk
      have hkm : k + -m < 0 := by omega
      change vev (shiftedDualVacuum R m) ((psiStar k * X) • shiftedVacuum m) -
        vev0 (shiftEquiv (-m) (psiStar k * X)) = 0
      rw [mul_smul, ← vev_dualAct, dualAct_shiftedDualVacuum_psiStar_of_lt hk, map_zero,
        LinearMap.zero_apply, map_mul, shiftEquiv_psiStar, vev0_psiStar_mul_of_neg _ hkm, sub_zero]
  exact sub_eq_zero.mp hδ

/-- Charge conjugation `conjEquiv` preserves `vev0`. -/
theorem vev0_conjEquiv (A : FreeFermionAlgebra R) :
    vev0 (conjEquiv A) = vev0 A := by
  let φ₁ : FreeFermionAlgebra R →ₗ[R] R :=
    vev0Linear.comp (conjEquiv (R := R)).toAlgHom.toLinearMap
  let δ : FreeFermionAlgebra R →ₗ[R] R := φ₁ - vev0Linear
  have hδ : δ A = 0 := by
    refine eq_zero_of_annihilates_vacuum (R := R) 0 δ ?_ ?_ ?_ ?_ ?_ A
    · simp [δ, φ₁]
    · intro X k hk
      have hneg : 0 ≤ -1 - k := by omega
      simp [δ, φ₁, vev0_mul_psiStar_of_nonneg _ hneg, vev0_mul_psi_of_neg _ hk]
    · intro X k hk
      have hneg : -1 - k < 0 := by omega
      simp [δ, φ₁, vev0_mul_psi_of_neg _ hneg, vev0_mul_psiStar_of_nonneg _ hk]
    · intro k X hk
      have hneg : -1 - k < 0 := by omega
      simp [δ, φ₁, vev0_psiStar_mul_of_neg _ hneg, vev0_psi_mul_of_nonneg _ hk]
    · intro k X hk
      have hneg : 0 ≤ -1 - k := by omega
      simp [δ, φ₁, vev0_psi_mul_of_nonneg _ hneg, vev0_psiStar_mul_of_neg _ hk]
  exact sub_eq_zero.mp hδ

end ShiftedVacua

end FreeFermion
