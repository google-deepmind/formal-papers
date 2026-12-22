module

public import PaperLib.InformationTheory.Coding.JohnsonElias
public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Singleton Defect, Bose–Bush Projective Bounds, Erasure Correction, and the Main MDS Conjecture

This module develops the extremal linear code functions $k_q(n, d)$ (`TauCeti.maxLinearCodeDim`) and
$K_q(n, d)$ (`TauCeti.maxLinearCodeCard`), minimal nonlinear and linear redundancies $r_q(n, d)$
(`TauCeti.minRedundancy`) and $r_q^L(n, d)$ (`TauCeti.minLinearRedundancy`), the Singleton defect
$s(C) = n + 1 - k - d$ (`TauCeti.singletonDefect`) and Almost MDS codes (`TauCeti.IsAlmostMDS`),
the Bose–Bush (1952) projective parity-check bound and exact evaluation of the maximum defect-$r$
code length $N_q(3, r) = \sum_{i = 0}^{r + 1} q^i$ (`TauCeti.maxDefectCodeLength_three`), Segre's
1955 Main Conjecture on MDS codes (`TauCeti.MainMDSConjectureFor`, `TauCeti.MainMDSConjecture`) with
its unconditionally proved special cases ($d = 3$ and $k = 2$) and conditional extremal
consequences, and the equivalence between erasure error correction (`TauCeti.CanCorrectErasures`)
and minimum Hamming distance.

## Main declarations

* `TauCeti.maxHammingCodeCard_anti_dist`, `TauCeti.maxHammingCodeCard_mono_length`: monotonicity of
  $A_q(n, d)$ in the distance threshold $d$ and block length $n$.
* `TauCeti.maxLinearCodeDim`, `TauCeti.maxLinearCodeDim_def`,
  `TauCeti.exists_linearCode_finrank_eq_maxLinearCodeDim`, `TauCeti.finrank_le_maxLinearCodeDim`,
  `TauCeti.finrank_le_maxLinearCodeDim_of_le_hammingMinDist`,
  `TauCeti.maxLinearCodeDim_le_length`, `TauCeti.maxLinearCodeDim_le_iff`.
* `TauCeti.maxLinearCodeCard`, `TauCeti.maxLinearCodeCard_def`,
  `TauCeti.exists_linearCode_natCard_eq_maxLinearCodeCard`, `TauCeti.natCard_le_maxLinearCodeCard`,
  `TauCeti.natCard_le_maxLinearCodeCard_of_le_hammingMinDist`,
  `TauCeti.maxLinearCodeCard_eq_pow_maxLinearCodeDim`, `TauCeti.one_le_maxLinearCodeCard`,
  `TauCeti.maxLinearCodeCard_pos`, `TauCeti.logb_maxLinearCodeCard`,
  `TauCeti.maxLinearCodeCard_le_maxHammingCodeCard`.
* `TauCeti.minRedundancy`, `TauCeti.minRedundancy_def`, `TauCeti.minLinearRedundancy`,
  `TauCeti.minLinearRedundancy_def`, `TauCeti.minLinearRedundancy_eq_sub_maxLinearCodeDim`,
  `TauCeti.minRedundancy_le_minLinearRedundancy`,
  `TauCeti.minRedundancy_lt_minLinearRedundancy_of_lt`.
* `TauCeti.singletonDefect`, `TauCeti.singletonDefect_def`, `TauCeti.singletonDefect_bot`,
  `TauCeti.singletonDefect_of_ne_bot`, `TauCeti.finrank_add_hammingMinDist_add_singletonDefect`,
  `TauCeti.singletonDefect_eq_zero_iff_isMDS`.
* `TauCeti.IsAlmostMDS`, `TauCeti.isAlmostMDS_def`, `TauCeti.isAlmostMDS_iff_of_ne_bot`,
  `TauCeti.isAlmostMDS_iff_finrank_add_hammingMinDist`, `TauCeti.HasDefectLinearCode`,
  `TauCeti.hasDefectLinearCode_def`, `TauCeti.hasDefectLinearCode_iff`,
  `TauCeti.maxDefectCodeLength`, `TauCeti.maxDefectCodeLength_def`.
* `TauCeti.card_le_geom_sum_codim_of_three_le_hammingMinDist`,
  `TauCeti.maxLinearCodeDim_three_le_sub_three_of_ge`,
  `TauCeti.maxLinearCodeCard_three_le_pow_sub_three`,
  `TauCeti.maxLinearCodeDim_three_le_sub_four_of_gt`,
  `TauCeti.maxLinearCodeCard_three_le_pow_sub_four`,
  `TauCeti.hasDefectLinearCode_three_geom_sum`,
  `TauCeti.le_geom_sum_of_hasDefectLinearCode_three`,
  `TauCeti.maxDefectCodeLength_three`, `TauCeti.maxDefectCodeLength_three_zero`,
  `TauCeti.maxDefectCodeLength_three_one`.
* `TauCeti.mdsConjectureBound`, `TauCeti.mdsConjectureBound_def`,
  `TauCeti.le_mdsConjectureBound`, `TauCeti.mdsConjectureBound_le_add_two`,
  `TauCeti.MainMDSConjectureFor`, `TauCeti.mainMDSConjectureFor_def`,
  `TauCeti.mainMDSConjectureFor_iff`, `TauCeti.MainMDSConjecture`,
  `TauCeti.mainMDSConjecture_def`, `TauCeti.mainMDSConjecture_iff`,
  `TauCeti.mds_length_le_card_add_one_of_hammingMinDist_eq_three`,
  `TauCeti.mds_length_le_card_add_one_of_finrank_eq_two`,
  `TauCeti.MainMDSConjectureFor.length_le_card_add_two`,
  `TauCeti.MainMDSConjectureFor.maxLinearCodeDim_le_sub`,
  `TauCeti.MainMDSConjectureFor.maxLinearCodeCard_le_pow_sub`.
* `TauCeti.CanCorrectErasures`, `TauCeti.canCorrectErasures_def`,
  `TauCeti.canCorrectErasures_iff`, `TauCeti.canCorrectErasures_iff_le_hammingDist`,
  `TauCeti.canCorrectErasures_iff_le_hammingMinDist`.

## References

* Shu Liu, Chaoping Xing, *Nonlinear Codes with Low Redundancy*, arXiv:2310.14219 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti

open Finset

/-! ### 1. Monotonicity of `maxHammingCodeCard` -/

section Monotonicity

/-- The extremal code size `maxHammingCodeCard q n d` is antitone in the minimum distance threshold
`d`. -/
theorem maxHammingCodeCard_anti_dist (q n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    maxHammingCodeCard q n d₂ ≤ maxHammingCodeCard q n d₁ := by
  rw [maxHammingCodeCard_def, maxHammingCodeCard_def]
  exact maxPrescribedDistCodeCard_mono_dist q n (Set.Ici_subset_Ici.mpr hd)

/-- For `1 ≤ q`, the extremal code size `maxHammingCodeCard q n d` is monotone in the block length
`n`. -/
theorem maxHammingCodeCard_mono_length {q : ℕ} (hq : 1 ≤ q) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (d : ℕ) :
    maxHammingCodeCard q n₁ d ≤ maxHammingCodeCard q n₂ d := by
  classical
  let c₀ : Fin q := ⟨0, hq⟩
  let pad : (Fin n₁ → Fin q) → (Fin n₂ → Fin q) :=
    fun x i ↦ if h : (i : ℕ) < n₁ then x ⟨i, h⟩ else c₀
  have hpad_inj : Function.Injective pad := fun x y hxy ↦ by
    funext j
    have hi := congrFun hxy (Fin.castLE hn j)
    simpa [pad, j.isLt] using hi
  have hpad_dist : ∀ x y : Fin n₁ → Fin q, hammingDist (pad x) (pad y) = hammingDist x y := by
    intro x y
    have hflt :
        (Finset.univ.filter fun i : Fin n₂ ↦ pad x i ≠ pad y i) =
          (Finset.univ.filter fun j : Fin n₁ ↦ x j ≠ y j).map (Fin.castLEEmb hn) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      constructor
      · intro hi
        by_cases hlt : (i : ℕ) < n₁
        · refine ⟨⟨i, hlt⟩, ?_, by ext; rfl⟩
          simpa [pad, hlt] using hi
        · exfalso
          simp [pad, hlt] at hi
      · rintro ⟨j, hj, rfl⟩
        simpa [pad, j.isLt] using hj
    change (Finset.univ.filter fun i : Fin n₂ ↦ pad x i ≠ pad y i).card =
      (Finset.univ.filter fun j : Fin n₁ ↦ x j ≠ y j).card
    rw [hflt, Finset.card_map]
  obtain ⟨C, hC, hcard⟩ := exists_hammingCode_card_eq_maxHammingCodeCard q n₁ d
  rw [← hcard, ← Finset.card_image_of_injective C hpad_inj]
  refine card_le_maxHammingCodeCard (fun u hu v hv hne ↦ ?_) (Fintype.card_fin n₂)
    (Fintype.card_fin q)
  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
  rw [hpad_dist]
  exact hC x hx y hy (fun h ↦ hne (congrArg pad h))

end Monotonicity

/-! ### 2. Extremal linear code dimension `maxLinearCodeDim` and cardinality `maxLinearCodeCard` -/

section ExtremalLinearCode

/-- The extremal dimension $k_q(n, d)$ of a linear code of block length `n` over a field `F`
whose distinct codewords have pairwise Hamming distance at least `d`. -/
noncomputable def maxLinearCodeDim (F : Type*) [Field F] (n d : ℕ) : ℕ := by
  classical
  exact sSup {k : ℕ | ∃ C : LinearCode F (Fin n),
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧ Module.finrank F C = k}

/-- Definitional expansion of `TauCeti.maxLinearCodeDim`. -/
theorem maxLinearCodeDim_def (F : Type*) [Field F] [DecidableEq F] (n d : ℕ) :
    maxLinearCodeDim F n d =
      sSup {k : ℕ | ∃ C : LinearCode F (Fin n),
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧ Module.finrank F C = k} := by
  unfold maxLinearCodeDim
  congr!

/-- The extremal cardinality $K_q(n, d)$ of a linear code of block length `n` over a field
`F` whose distinct codewords have pairwise Hamming distance at least `d`. -/
noncomputable def maxLinearCodeCard (F : Type*) [Field F] (n d : ℕ) : ℕ := by
  classical
  exact sSup {M : ℕ | ∃ C : LinearCode F (Fin n),
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧ Nat.card C = M}

/-- Definitional expansion of `TauCeti.maxLinearCodeCard`. -/
theorem maxLinearCodeCard_def (F : Type*) [Field F] [DecidableEq F] (n d : ℕ) :
    maxLinearCodeCard F n d =
      sSup {M : ℕ | ∃ C : LinearCode F (Fin n),
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧ Nat.card C = M} := by
  unfold maxLinearCodeCard
  congr!

private lemma bddAbove_linearCodeDimSet (F : Type*) [Field F] [DecidableEq F]
    (n d : ℕ) :
    BddAbove {k : ℕ | ∃ C : LinearCode F (Fin n),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧ Module.finrank F C = k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨C, -, rfl⟩
  simpa using Submodule.finrank_le C

private lemma nonempty_linearCodeDimSet (F : Type*) [Field F] [DecidableEq F]
    (n d : ℕ) :
    {k : ℕ | ∃ C : LinearCode F (Fin n),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧ Module.finrank F C = k}.Nonempty :=
  ⟨0, ⊥, fun _ hx _ hy hne ↦ by simp_all, finrank_bot F (Fin n → F)⟩

private lemma bddAbove_linearCodeCardSet (F : Type*) [Field F] [Finite F] [DecidableEq F]
    (n d : ℕ) :
    BddAbove {M : ℕ | ∃ C : LinearCode F (Fin n),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧ Nat.card C = M} := by
  let _ := Fintype.ofFinite F
  refine ⟨Fintype.card F ^ n, ?_⟩
  rintro M ⟨C, -, rfl⟩
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right Fintype.card_pos (by simpa using Submodule.finrank_le C)

private lemma nonempty_linearCodeCardSet (F : Type*) [Field F] [DecidableEq F]
    (n d : ℕ) :
    {M : ℕ | ∃ C : LinearCode F (Fin n),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧ Nat.card C = M}.Nonempty :=
  ⟨1, ⊥, fun _ hx _ hy hne ↦ by simp_all, by simp⟩

/-- Attainment of `maxLinearCodeDim F n d` by a linear code in `Fin n → F`. -/
theorem exists_linearCode_finrank_eq_maxLinearCodeDim (F : Type*) [Field F]
    [DecidableEq F] (n d : ℕ) :
    ∃ C : LinearCode F (Fin n),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
        Module.finrank F C = maxLinearCodeDim F n d := by
  rw [maxLinearCodeDim_def]
  exact Nat.sSup_mem (nonempty_linearCodeDimSet F n d) (bddAbove_linearCodeDimSet F n d)

/-- Attainment of `maxLinearCodeCard F n d` by a linear code in `Fin n → F`. -/
theorem exists_linearCode_natCard_eq_maxLinearCodeCard (F : Type*) [Field F] [Finite F]
    [DecidableEq F] (n d : ℕ) :
    ∃ C : LinearCode F (Fin n),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
        Nat.card C = maxLinearCodeCard F n d := by
  rw [maxLinearCodeCard_def]
  exact Nat.sSup_mem (nonempty_linearCodeCardSet F n d) (bddAbove_linearCodeCardSet F n d)

/-- Every linear code `C : LinearCode F (Fin n)` with pairwise distance at least `d` has dimension
at most `maxLinearCodeDim F n d`. -/
theorem finrank_le_maxLinearCodeDim {F : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    {C : LinearCode F (Fin n)} (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    Module.finrank F C ≤ maxLinearCodeDim F n d := by
  rw [maxLinearCodeDim_def]
  exact le_csSup (bddAbove_linearCodeDimSet F n d) ⟨C, hC, rfl⟩

/-- Every linear code `C : LinearCode F (Fin n)` with `d ≤ (C : Set (Fin n → F)).hammingMinDist`
has dimension at most `maxLinearCodeDim F n d`. -/
theorem finrank_le_maxLinearCodeDim_of_le_hammingMinDist
    {F : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    {C : LinearCode F (Fin n)} (hd : d ≤ (C : Set (Fin n → F)).hammingMinDist) :
    Module.finrank F C ≤ maxLinearCodeDim F n d :=
  finrank_le_maxLinearCodeDim fun _ hx _ hy hne ↦ hd.trans (Set.hammingMinDist_le hx hy hne)

/-- Every linear code `C : LinearCode F (Fin n)` with pairwise distance at least `d` has cardinality
at most `maxLinearCodeCard F n d`. -/
theorem natCard_le_maxLinearCodeCard {F : Type*} [Field F] [Finite F] [DecidableEq F] {n d : ℕ}
    {C : LinearCode F (Fin n)} (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    Nat.card C ≤ maxLinearCodeCard F n d := by
  rw [maxLinearCodeCard_def]
  exact le_csSup (bddAbove_linearCodeCardSet F n d) ⟨C, hC, rfl⟩

/-- Every linear code `C : LinearCode F (Fin n)` with `d ≤ (C : Set (Fin n → F)).hammingMinDist`
has cardinality at most `maxLinearCodeCard F n d`. -/
theorem natCard_le_maxLinearCodeCard_of_le_hammingMinDist
    {F : Type*} [Field F] [Finite F] [DecidableEq F] {n d : ℕ}
    {C : LinearCode F (Fin n)} (hd : d ≤ (C : Set (Fin n → F)).hammingMinDist) :
    Nat.card C ≤ maxLinearCodeCard F n d :=
  natCard_le_maxLinearCodeCard fun _ hx _ hy hne ↦ hd.trans (Set.hammingMinDist_le hx hy hne)

/-- The extremal linear code dimension `maxLinearCodeDim F n d` never exceeds the block length
`n`. -/
theorem maxLinearCodeDim_le_length (F : Type*) [Field F] (n d : ℕ) :
    maxLinearCodeDim F n d ≤ n := by
  classical
  obtain ⟨C, -, hdim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
  rw [← hdim]
  simpa using Submodule.finrank_le C

/-- Universal upper-bound characterization of `maxLinearCodeDim F n d ≤ k`. -/
theorem maxLinearCodeDim_le_iff {F : Type*} [Field F] [DecidableEq F] {n d k : ℕ} :
    maxLinearCodeDim F n d ≤ k ↔
      ∀ C : LinearCode F (Fin n),
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) → Module.finrank F C ≤ k := by
  constructor
  · intro hk C hC
    exact (finrank_le_maxLinearCodeDim hC).trans hk
  · intro hk
    obtain ⟨C, hC, hdim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
    rw [← hdim]
    exact hk C hC

/-- The extremal linear code cardinality `maxLinearCodeCard F n d` equals
`Fintype.card F ^ maxLinearCodeDim F n d`. -/
theorem maxLinearCodeCard_eq_pow_maxLinearCodeDim (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    maxLinearCodeCard F n d = Fintype.card F ^ maxLinearCodeDim F n d := by
  classical
  apply le_antisymm
  · obtain ⟨C, hC, hcard⟩ := exists_linearCode_natCard_eq_maxLinearCodeCard F n d
    rw [← hcard, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_right Fintype.card_pos (finrank_le_maxLinearCodeDim hC)
  · obtain ⟨C, hC, hdim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
    have hcard : Nat.card C = Fintype.card F ^ maxLinearCodeDim F n d := by
      rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hdim]
    rw [← hcard]
    exact natCard_le_maxLinearCodeCard hC

/-- The extremal linear code cardinality `maxLinearCodeCard F n d` is at least `1`. -/
theorem one_le_maxLinearCodeCard (F : Type*) [Field F] [Finite F] (n d : ℕ) :
    1 ≤ maxLinearCodeCard F n d := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [maxLinearCodeCard_eq_pow_maxLinearCodeDim]
  exact Nat.one_le_pow _ _ Fintype.card_pos

/-- The extremal linear code cardinality `maxLinearCodeCard F n d` is strictly positive. -/
theorem maxLinearCodeCard_pos (F : Type*) [Field F] [Finite F] (n d : ℕ) :
    0 < maxLinearCodeCard F n d :=
  one_le_maxLinearCodeCard F n d

/-- The base-`|F|` logarithm of `maxLinearCodeCard F n d` equals `maxLinearCodeDim F n d`. -/
@[simp]
theorem logb_maxLinearCodeCard (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    Real.logb (Fintype.card F) (maxLinearCodeCard F n d : ℝ) = (maxLinearCodeDim F n d : ℝ) := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  rw [maxLinearCodeCard_eq_pow_maxLinearCodeDim, Nat.cast_pow, Real.logb_pow,
    Real.logb_self_eq_one hq, mul_one]

/-- The extremal linear code cardinality `maxLinearCodeCard F n d` is bounded above by the extremal
nonlinear code cardinality `maxHammingCodeCard (Fintype.card F) n d`. -/
theorem maxLinearCodeCard_le_maxHammingCodeCard (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    maxLinearCodeCard F n d ≤ maxHammingCodeCard (Fintype.card F) n d := by
  classical
  obtain ⟨C, hC, hcard⟩ := exists_linearCode_natCard_eq_maxLinearCodeCard F n d
  have hcard_finset : (C : Set (Fin n → F)).toFinset.card = maxLinearCodeCard F n d := by
    rw [Set.toFinset_card, Fintype.card_eq_nat_card, SetLike.coe_sort_coe, hcard]
  rw [← hcard_finset]
  exact card_le_maxHammingCodeCard
    (fun x hx y hy hne ↦ hC x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy) hne)
    (Fintype.card_fin n) rfl

end ExtremalLinearCode

/-! ### 3. Minimal redundancies `minRedundancy` and `minLinearRedundancy` -/

section Redundancy

/-- The minimal nonlinear redundancy $r_q(n, d) = n - \log_q A_q(n, d)$ for block length `n`,
alphabet size `q`, and minimum distance threshold `d`. -/
noncomputable def minRedundancy (q n d : ℕ) : ℝ :=
  (n : ℝ) - Real.logb q (maxHammingCodeCard q n d : ℝ)

/-- Definitional expansion of `TauCeti.minRedundancy`. -/
theorem minRedundancy_def (q n d : ℕ) :
    minRedundancy q n d = (n : ℝ) - Real.logb q (maxHammingCodeCard q n d : ℝ) :=
  rfl

/-- The minimal linear redundancy $r_q^L(n, d) = n - \log_q K_q(n, d)$ over a finite field `F` for
block length `n` and minimum distance threshold `d`. -/
noncomputable def minLinearRedundancy (F : Type*) [Field F] [Fintype F] (n d : ℕ) : ℝ :=
  (n : ℝ) - Real.logb (Fintype.card F) (maxLinearCodeCard F n d : ℝ)

/-- Definitional expansion of `TauCeti.minLinearRedundancy`. -/
theorem minLinearRedundancy_def (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    minLinearRedundancy F n d =
      (n : ℝ) - Real.logb (Fintype.card F) (maxLinearCodeCard F n d : ℝ) :=
  rfl

/-- The minimal linear redundancy `minLinearRedundancy F n d` equals
`(n : ℝ) - (maxLinearCodeDim F n d : ℝ)`. -/
theorem minLinearRedundancy_eq_sub_maxLinearCodeDim (F : Type*) [Field F] [Fintype F]
    (n d : ℕ) :
    minLinearRedundancy F n d = (n : ℝ) - (maxLinearCodeDim F n d : ℝ) := by
  rw [minLinearRedundancy_def, logb_maxLinearCodeCard]

/-- Minimal nonlinear redundancy is bounded above by minimal linear redundancy:
`minRedundancy (Fintype.card F) n d ≤ minLinearRedundancy F n d`. -/
theorem minRedundancy_le_minLinearRedundancy (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    minRedundancy (Fintype.card F) n d ≤ minLinearRedundancy F n d := by
  rw [minRedundancy_def, minLinearRedundancy_def]
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hpos : (0 : ℝ) < maxLinearCodeCard F n d := by
    exact_mod_cast maxLinearCodeCard_pos F n d
  have hle : (maxLinearCodeCard F n d : ℝ) ≤ maxHammingCodeCard (Fintype.card F) n d := by
    exact_mod_cast maxLinearCodeCard_le_maxHammingCodeCard F n d
  have hlog := Real.logb_le_logb_of_le hq hpos hle
  linarith

/-- Whenever `maxLinearCodeCard F n d < maxHammingCodeCard (Fintype.card F) n d`, the minimal
nonlinear redundancy is strictly smaller than the minimal linear redundancy. -/
theorem minRedundancy_lt_minLinearRedundancy_of_lt {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    (h : maxLinearCodeCard F n d < maxHammingCodeCard (Fintype.card F) n d) :
    minRedundancy (Fintype.card F) n d < minLinearRedundancy F n d := by
  rw [minRedundancy_def, minLinearRedundancy_def]
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hpos : (0 : ℝ) < maxLinearCodeCard F n d := by
    exact_mod_cast maxLinearCodeCard_pos F n d
  have hlt : (maxLinearCodeCard F n d : ℝ) < maxHammingCodeCard (Fintype.card F) n d := by
    exact_mod_cast h
  have hlog := (Real.strictMonoOn_logb hq).lt_iff_lt hpos (hpos.trans hlt) |>.mpr hlt
  linarith

end Redundancy

/-! ### 4. Singleton defect, Almost MDS codes, and Bose–Bush Theorem (`maxDefectCodeLength`) -/

section SingletonDefectAndBoseBush

/-- The Singleton defect $s(C) = |\iota| + 1 - \dim_F C - d_{\min}(C)$ of a nonzero linear code
`C : LinearCode F ι` (and `0` when `C = ⊥`). -/
noncomputable def singletonDefect {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) : ℕ :=
  if C = ⊥ then 0 else Fintype.card ι + 1 - Module.finrank F C - (C : Set (ι → F)).hammingMinDist

/-- Definitional expansion of `TauCeti.singletonDefect`. -/
theorem singletonDefect_def {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) :
    singletonDefect C =
      if C = ⊥ then 0
      else Fintype.card ι + 1 - Module.finrank F C - (C : Set (ι → F)).hammingMinDist :=
  rfl

/-- The Singleton defect of the zero code `⊥` is `0`. -/
@[simp]
theorem singletonDefect_bot {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] :
    singletonDefect (⊥ : LinearCode F ι) = 0 := by
  simp [singletonDefect_def]

/-- For a nonzero linear code `C`, `singletonDefect C` equals
`Fintype.card ι + 1 - Module.finrank F C - (C : Set (ι → F)).hammingMinDist`. -/
theorem singletonDefect_of_ne_bot {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    singletonDefect C =
      Fintype.card ι + 1 - Module.finrank F C - (C : Set (ι → F)).hammingMinDist := by
  simp [singletonDefect_def, hC]

/-- For a nonzero linear code `C`, the dimension, minimum distance, and Singleton defect sum to
`Fintype.card ι + 1`. -/
theorem finrank_add_hammingMinDist_add_singletonDefect
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    Module.finrank F C + (C : Set (ι → F)).hammingMinDist + singletonDefect C =
      Fintype.card ι + 1 := by
  rw [singletonDefect_of_ne_bot hC]
  have hle := finrank_add_hammingMinDist_le_card_add_one hC
  omega

/-- A nonzero linear code has Singleton defect `0` if and only if it is Maximum Distance Separable
(`IsMDS`). -/
@[simp, grind =]
theorem singletonDefect_eq_zero_iff_isMDS {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    singletonDefect C = 0 ↔ IsMDS C := by
  rw [isMDS_iff_of_ne_bot hC]
  have hsum := finrank_add_hammingMinDist_add_singletonDefect hC
  omega

/-- A linear code `C : LinearCode F ι` is **Almost MDS** (`IsAlmostMDS`) if it is nonzero (`C ≠ ⊥`)
and has Singleton defect `1`. -/
def IsAlmostMDS {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] (C : LinearCode F ι) : Prop :=
  C ≠ ⊥ ∧ singletonDefect C = 1

/-- Definitional expansion of `TauCeti.IsAlmostMDS`. -/
theorem isAlmostMDS_def {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) :
    IsAlmostMDS C ↔ C ≠ ⊥ ∧ singletonDefect C = 1 :=
  Iff.rfl

/-- For a nonzero linear code `C`, `IsAlmostMDS C` holds if and only if `singletonDefect C = 1`. -/
@[simp, grind =]
theorem isAlmostMDS_iff_of_ne_bot {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsAlmostMDS C ↔ singletonDefect C = 1 :=
  and_iff_right hC

/-- Characterization of Almost MDS codes by `finrank F C + hammingMinDist C = Fintype.card ι`. -/
theorem isAlmostMDS_iff_finrank_add_hammingMinDist
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι} :
    IsAlmostMDS C ↔
      C ≠ ⊥ ∧ Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι := by
  rw [isAlmostMDS_def]
  refine and_congr_right fun hC ↦ ?_
  have hsum := finrank_add_hammingMinDist_add_singletonDefect hC
  omega

/-- Predicate asserting the existence of a nonzero linear code `C : LinearCode F (Fin n)` with exact
minimum Hamming distance `d` and Singleton defect `r`. -/
def HasDefectLinearCode (F : Type*) [Field F] [DecidableEq F] (n d r : ℕ) : Prop :=
  ∃ C : LinearCode F (Fin n),
    C ≠ ⊥ ∧ (C : Set (Fin n → F)).hammingMinDist = d ∧ singletonDefect C = r

/-- Definitional expansion of `TauCeti.HasDefectLinearCode`. -/
theorem hasDefectLinearCode_def (F : Type*) [Field F] [DecidableEq F] (n d r : ℕ) :
    HasDefectLinearCode F n d r =
      (∃ C : LinearCode F (Fin n),
        C ≠ ⊥ ∧ (C : Set (Fin n → F)).hammingMinDist = d ∧ singletonDefect C = r) :=
  rfl

/-- Equivalence characterization of `HasDefectLinearCode F n d r`. -/
@[simp, grind =]
theorem hasDefectLinearCode_iff {F : Type*} [Field F] [DecidableEq F] {n d r : ℕ} :
    HasDefectLinearCode F n d r ↔
      ∃ C : LinearCode F (Fin n),
        C ≠ ⊥ ∧ (C : Set (Fin n → F)).hammingMinDist = d ∧ singletonDefect C = r :=
  Iff.rfl

/-- The maximum block length $N_q(d, r)$ of a nonzero linear code over `F` with minimum Hamming
distance `d` and Singleton defect `r`. -/
noncomputable def maxDefectCodeLength (F : Type*) [Field F] [DecidableEq F]
    (d r : ℕ) : ℕ :=
  sSup {n : ℕ | HasDefectLinearCode F n d r}

/-- Definitional expansion of `TauCeti.maxDefectCodeLength`. -/
theorem maxDefectCodeLength_def (F : Type*) [Field F] [DecidableEq F] (d r : ℕ) :
    maxDefectCodeLength F d r = sSup {n : ℕ | HasDefectLinearCode F n d r} :=
  rfl

/-- **Bose–Bush Projective Parity-Check Bound (1952)**: every nonzero linear code
`C : LinearCode F ι` over a finite field `F` with minimum Hamming distance at least `3` satisfies
`|ι| ≤ ∑ i ∈ Finset.range (|ι| - finrank F C), |F| ^ i`. -/
theorem card_le_geom_sum_codim_of_three_le_hammingMinDist
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) (hd : 3 ≤ (C : Set (ι → F)).hammingMinDist) :
    Fintype.card ι ≤
      ∑ i ∈ Finset.range (Fintype.card ι - Module.finrank F C), Fintype.card F ^ i := by
  obtain ⟨H, hH, -⟩ := LinearCode.exists_isParityCheckMatrix C
  obtain ⟨hcol, hinj⟩ :=
    (LinearCode.three_le_hammingMinDist_iff_projectivization_injective hC hH).mp hd
  have hcard_le :
      Nat.card ι ≤
        Nat.card (Projectivization F (Fin (Fintype.card ι - Module.finrank F C) → F)) :=
    Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card,
    Projectivization.card_of_finrank F
      (Fin (Fintype.card ι - Module.finrank F C) → F) (Module.finrank_fin_fun (R := F)),
    Nat.card_eq_fintype_card] at hcard_le
  exact hcard_le

/-- For `|F| + 2 ≤ n`, every linear code in `Fin n → F` of pairwise distance at least `3` has
dimension at most `n - 3`: `maxLinearCodeDim F n 3 ≤ n - 3`. -/
theorem maxLinearCodeDim_three_le_sub_three_of_ge {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : Fintype.card F + 2 ≤ n) :
    maxLinearCodeDim F n 3 ≤ n - 3 := by
  classical
  refine maxLinearCodeDim_le_iff.mpr fun C hC ↦ ?_
  by_cases hbot : C = ⊥
  · subst hbot
    simp
  · have hne_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hbot (Submodule.toAddSubgroup_injective h)
    obtain ⟨x, hx, hx0⟩ := C.toAddSubgroup.bot_or_exists_ne_zero.resolve_left hne_add
    have hnt : (C : Set (Fin n → F)).Nontrivial := ⟨0, C.zero_mem, x, hx, hx0.symm⟩
    have hd : 3 ≤ (C : Set (Fin n → F)).hammingMinDist := (Set.le_hammingMinDist_iff hnt).mpr hC
    have hbb := card_le_geom_sum_codim_of_three_le_hammingMinDist hbot hd
    rw [Fintype.card_fin] at hbb
    have hle : Module.finrank F C ≤ n := by simpa using Submodule.finrank_le C
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    by_contra hgt
    have hcodim : n - Module.finrank F C = 0 ∨ n - Module.finrank F C = 1 ∨
        n - Module.finrank F C = 2 := by omega
    rcases hcodim with h0 | h1 | h2
    · rw [h0] at hbb; simp at hbb; omega
    · rw [h1] at hbb; simp at hbb; omega
    · rw [h2, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at hbb
      omega

/-- For `|F| + 2 ≤ n`, the extremal linear code size for distance `3` satisfies
`maxLinearCodeCard F n 3 ≤ |F| ^ (n - 3)`. -/
theorem maxLinearCodeCard_three_le_pow_sub_three {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : Fintype.card F + 2 ≤ n) :
    maxLinearCodeCard F n 3 ≤ Fintype.card F ^ (n - 3) := by
  rw [maxLinearCodeCard_eq_pow_maxLinearCodeDim]
  exact Nat.pow_le_pow_right Fintype.card_pos (maxLinearCodeDim_three_le_sub_three_of_ge hn)

/-- For `|F| ^ 2 + |F| + 1 < n`, every linear code in `Fin n → F` of pairwise distance at least `3`
has dimension at most `n - 4`: `maxLinearCodeDim F n 3 ≤ n - 4`. -/
theorem maxLinearCodeDim_three_le_sub_four_of_gt {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : Fintype.card F ^ 2 + Fintype.card F + 1 < n) :
    maxLinearCodeDim F n 3 ≤ n - 4 := by
  classical
  refine maxLinearCodeDim_le_iff.mpr fun C hC ↦ ?_
  by_cases hbot : C = ⊥
  · subst hbot
    simp
  · have hne_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hbot (Submodule.toAddSubgroup_injective h)
    obtain ⟨x, hx, hx0⟩ := C.toAddSubgroup.bot_or_exists_ne_zero.resolve_left hne_add
    have hnt : (C : Set (Fin n → F)).Nontrivial := ⟨0, C.zero_mem, x, hx, hx0.symm⟩
    have hd : 3 ≤ (C : Set (Fin n → F)).hammingMinDist := (Set.le_hammingMinDist_iff hnt).mpr hC
    have hbb := card_le_geom_sum_codim_of_three_le_hammingMinDist hbot hd
    rw [Fintype.card_fin] at hbb
    have hle : Module.finrank F C ≤ n := by simpa using Submodule.finrank_le C
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    by_contra hgt
    have hcodim : n - Module.finrank F C = 0 ∨ n - Module.finrank F C = 1 ∨
        n - Module.finrank F C = 2 ∨ n - Module.finrank F C = 3 := by omega
    rcases hcodim with h0 | h1 | h2 | h3
    · rw [h0] at hbb; simp at hbb; omega
    · rw [h1] at hbb; simp at hbb; omega
    · rw [h2, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at hbb
      omega
    · rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        pow_zero, pow_one] at hbb
      omega

/-- For `|F| ^ 2 + |F| + 1 < n`, the extremal linear code size for distance `3` satisfies
`maxLinearCodeCard F n 3 ≤ |F| ^ (n - 4)`. -/
theorem maxLinearCodeCard_three_le_pow_sub_four {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : Fintype.card F ^ 2 + Fintype.card F + 1 < n) :
    maxLinearCodeCard F n 3 ≤ Fintype.card F ^ (n - 4) := by
  rw [maxLinearCodeCard_eq_pow_maxLinearCodeDim]
  exact Nat.pow_le_pow_right Fintype.card_pos (maxLinearCodeDim_three_le_sub_four_of_gt hn)

/-- Every block length `n` admitting a nonzero linear code of minimum distance `3` and Singleton
defect `r` satisfies `n ≤ ∑ i ∈ Finset.range (r + 2), Fintype.card F ^ i`. -/
theorem le_geom_sum_of_hasDefectLinearCode_three
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    (h : HasDefectLinearCode F n 3 r) :
    n ≤ ∑ i ∈ Finset.range (r + 2), Fintype.card F ^ i := by
  obtain ⟨C, hC, hd, hr⟩ := h
  have hsum := finrank_add_hammingMinDist_add_singletonDefect hC
  rw [Fintype.card_fin, hd, hr] at hsum
  have hcodim : n - Module.finrank F C = r + 2 := by omega
  have hbb := card_le_geom_sum_codim_of_three_le_hammingMinDist hC (by omega)
  rwa [Fintype.card_fin, hcodim] at hbb

/-- The projective Hamming code on `Fin (r + 2) → F` (reindexed to `Fin n`) realizes a nonzero
linear code of length `∑ i ∈ Finset.range (r + 2), Fintype.card F ^ i`, minimum distance `3`, and
Singleton defect `r`. -/
theorem hasDefectLinearCode_three_geom_sum (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (r : ℕ) :
    HasDefectLinearCode F (∑ i ∈ Finset.range (r + 2), Fintype.card F ^ i) 3 r := by
  let V := Fin (r + 2) → F
  let _ : Fintype (Projectivization F V) := Fintype.ofFinite _
  let n := ∑ i ∈ Finset.range (r + 2), Fintype.card F ^ i
  have hcard_PV : Fintype.card (Projectivization F V) = n := by
    rw [Fintype.card_eq_nat_card,
      Projectivization.card_of_finrank F V (Module.finrank_fin_fun (R := F)),
      Nat.card_eq_fintype_card]
  let e : Fin n ≃ Projectivization F V := (Fintype.equivFinOfCardEq hcard_PV).symm
  let C : LinearCode F (Fin n) := reindex (projectiveHammingCode F V) e
  have hr2 : 2 ≤ r + 2 := by omega
  have hr2_V : 2 ≤ Module.finrank F V := by simp [V]
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    have h1 : reindex C e.symm = ⊥ := by rw [hbot, reindex_bot]
    rw [reindex_reindex, Equiv.symm_trans_self, reindex_refl] at h1
    exact projectiveHammingCode_ne_bot hr2_V h1
  have hparams := parameters_projectiveHammingCode_fin (F := F) hr2
  have hd : (C : Set (Fin n → F)).hammingMinDist = 3 := by
    rw [hammingMinDist_reindex]
    exact hparams.2.1
  have hdim : Module.finrank F C = n - (r + 2) := by
    rw [finrank_reindex]
    exact hparams.1
  have hr_le_n : r + 2 ≤ n := by
    calc r + 2 = ∑ _i ∈ Finset.range (r + 2), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (r + 2), Fintype.card F ^ i :=
        Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i _ Fintype.card_pos
  refine ⟨C, hC_ne, hd, ?_⟩
  rw [singletonDefect_of_ne_bot hC_ne, Fintype.card_fin, hdim, hd]
  omega

/-- **Bose–Bush Exact Defect-Length Formula**: for every finite field `F` and defect `r : ℕ`,
`maxDefectCodeLength F 3 r = ∑ i ∈ Finset.range (r + 2), Fintype.card F ^ i`. -/
@[simp]
theorem maxDefectCodeLength_three (F : Type*) [Field F] [Fintype F] [DecidableEq F] (r : ℕ) :
    maxDefectCodeLength F 3 r = ∑ i ∈ Finset.range (r + 2), Fintype.card F ^ i := by
  rw [maxDefectCodeLength_def]
  have hbdd : BddAbove {n : ℕ | HasDefectLinearCode F n 3 r} :=
    ⟨∑ i ∈ Finset.range (r + 2), Fintype.card F ^ i,
      fun _ hn ↦ le_geom_sum_of_hasDefectLinearCode_three hn⟩
  apply le_antisymm
  · exact csSup_le ⟨_, hasDefectLinearCode_three_geom_sum F r⟩
      fun _ hn ↦ le_geom_sum_of_hasDefectLinearCode_three hn
  · exact le_csSup hbdd (hasDefectLinearCode_three_geom_sum F r)

/-- The maximum block length $N_q(3, 0)$ of an MDS linear code of minimum distance `3` over `F` is
`Fintype.card F + 1`. -/
theorem maxDefectCodeLength_three_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    maxDefectCodeLength F 3 0 = Fintype.card F + 1 := by
  rw [maxDefectCodeLength_three]
  simp [Finset.sum_range_succ, add_comm]

/-- The maximum block length $N_q(3, 1)$ of an Almost MDS linear code of minimum distance `3` over
`F` is `Fintype.card F ^ 2 + Fintype.card F + 1`. -/
theorem maxDefectCodeLength_three_one (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    maxDefectCodeLength F 3 1 = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [maxDefectCodeLength_three, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  ring

end SingletonDefectAndBoseBush

/-! ### 5. The Main Conjecture on MDS Codes (Segre 1955) -/

section MainMDSConjecture

/-- The conjectured upper bound $M_q(k)$ on the block length `n` of a nontrivial $q$-ary MDS code of
dimension `k`: `q + 2` when `2 ∣ q` and `k ∈ {3, q - 1}`, and `q + 1` otherwise. -/
def mdsConjectureBound (q k : ℕ) : ℕ :=
  if 2 ∣ q ∧ (k = 3 ∨ k = q - 1) then q + 2 else q + 1

/-- Definitional expansion of `TauCeti.mdsConjectureBound`. -/
theorem mdsConjectureBound_def (q k : ℕ) :
    mdsConjectureBound q k = if 2 ∣ q ∧ (k = 3 ∨ k = q - 1) then q + 2 else q + 1 :=
  rfl

/-- `mdsConjectureBound q k` is always at least `q + 1`. -/
theorem le_mdsConjectureBound (q k : ℕ) : q + 1 ≤ mdsConjectureBound q k := by
  rw [mdsConjectureBound_def]
  split_ifs <;> omega

/-- `mdsConjectureBound q k` never exceeds `q + 2`. -/
theorem mdsConjectureBound_le_add_two (q k : ℕ) : mdsConjectureBound q k ≤ q + 2 := by
  rw [mdsConjectureBound_def]
  split_ifs <;> omega

/-- **The Main Conjecture on MDS Codes** over a finite field `F` (Segre 1955): every Maximum
Distance Separable linear code `C : LinearCode F (Fin n)` of nontrivial dimension
`2 ≤ Module.finrank F C ≤ n - 2` satisfies
`n ≤ mdsConjectureBound (Fintype.card F) (Module.finrank F C)`. -/
def MainMDSConjectureFor (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∀ (n : ℕ) (C : LinearCode F (Fin n)),
    IsMDS C → 2 ≤ Module.finrank F C → Module.finrank F C ≤ n - 2 →
      n ≤ mdsConjectureBound (Fintype.card F) (Module.finrank F C)

/-- Definitional expansion of `TauCeti.MainMDSConjectureFor`. -/
theorem mainMDSConjectureFor_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    MainMDSConjectureFor F =
      (∀ (n : ℕ) (C : LinearCode F (Fin n)),
        IsMDS C → 2 ≤ Module.finrank F C → Module.finrank F C ≤ n - 2 →
          n ≤ mdsConjectureBound (Fintype.card F) (Module.finrank F C)) :=
  rfl

/-- Equivalence characterization of `MainMDSConjectureFor F`. -/
@[simp, grind =]
theorem mainMDSConjectureFor_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    MainMDSConjectureFor F ↔
      ∀ (n : ℕ) (C : LinearCode F (Fin n)),
        IsMDS C → 2 ≤ Module.finrank F C → Module.finrank F C ≤ n - 2 →
          n ≤ mdsConjectureBound (Fintype.card F) (Module.finrank F C) :=
  Iff.rfl

/-- **The Universal Main Conjecture on MDS Codes** (Segre 1955) quantified over all finite fields
`F : Type`. -/
def MainMDSConjecture : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], MainMDSConjectureFor F

/-- Definitional expansion of `TauCeti.MainMDSConjecture`. -/
theorem mainMDSConjecture_def :
    MainMDSConjecture =
      (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], MainMDSConjectureFor F) :=
  rfl

/-- Equivalence characterization of `MainMDSConjecture`. -/
@[simp, grind =]
theorem mainMDSConjecture_iff :
    MainMDSConjecture ↔
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], MainMDSConjectureFor F :=
  Iff.rfl

/-- **Unconditional special case $d = 3$ ($k = n - 2$) of the Main MDS Conjecture**: every MDS code
`C : LinearCode F (Fin n)` with minimum distance `3` satisfies `n ≤ Fintype.card F + 1`. -/
theorem mds_length_le_card_add_one_of_hammingMinDist_eq_three
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} {C : LinearCode F (Fin n)}
    (hMDS : IsMDS C) (hd : (C : Set (Fin n → F)).hammingMinDist = 3) :
    n ≤ Fintype.card F + 1 := by
  have hdef : HasDefectLinearCode F n 3 0 :=
    ⟨C, hMDS.ne_bot, hd, (singletonDefect_eq_zero_iff_isMDS hMDS.ne_bot).mpr hMDS⟩
  have hle := le_geom_sum_of_hasDefectLinearCode_three hdef
  simpa [Finset.sum_range_succ, add_comm] using hle

/-- **Unconditional special case $k = 2$ of the Main MDS Conjecture**: every MDS code
`C : LinearCode F (Fin n)` of dimension `2` with `2 ≤ n - 2` satisfies
`n ≤ Fintype.card F + 1`. -/
theorem mds_length_le_card_add_one_of_finrank_eq_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} {C : LinearCode F (Fin n)}
    (hMDS : IsMDS C) (hk : Module.finrank F C = 2) (hn : 2 ≤ n - 2) :
    n ≤ Fintype.card F + 1 := by
  have htop : C ≠ ⊤ := by
    intro h
    rw [h, finrank_top, Module.finrank_fin_fun] at hk
    omega
  have hdual_MDS : IsMDS C.euclideanDual := hMDS.euclideanDual htop
  have hdim_sum := Submodule.finrank_add_finrank_euclideanDual C
  rw [Fintype.card_fin, hk] at hdim_sum
  have hdual_d : (C.euclideanDual : Set (Fin n → F)).hammingMinDist = 3 := by
    rw [hdual_MDS.hammingMinDist_eq, Fintype.card_fin]
    omega
  exact mds_length_le_card_add_one_of_hammingMinDist_eq_three hdual_MDS hdual_d

/-- Assuming `MainMDSConjectureFor F`, every nontrivial MDS code `C : LinearCode F (Fin n)`
(`2 ≤ Module.finrank F C ≤ n - 2`) has block length `n ≤ Fintype.card F + 2`. -/
theorem MainMDSConjectureFor.length_le_card_add_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h : MainMDSConjectureFor F)
    {n : ℕ} {C : LinearCode F (Fin n)} (hMDS : IsMDS C)
    (hk2 : 2 ≤ Module.finrank F C) (hkn : Module.finrank F C ≤ n - 2) :
    n ≤ Fintype.card F + 2 :=
  (h n C hMDS hk2 hkn).trans (mdsConjectureBound_le_add_two _ _)

/-- Assuming `MainMDSConjectureFor F`, whenever `Fintype.card F + 2 < n` and `3 ≤ d ≤ n - 2`, no
MDS code of distance `≥ d` exists at length `n`, so `maxLinearCodeDim F n d ≤ n - d`. -/
theorem MainMDSConjectureFor.maxLinearCodeDim_le_sub
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h : MainMDSConjectureFor F)
    {n d : ℕ} (hn : Fintype.card F + 2 < n) (hd3 : 3 ≤ d) (hdn : d ≤ n - 2) :
    maxLinearCodeDim F n d ≤ n - d := by
  refine maxLinearCodeDim_le_iff.mpr fun C hC ↦ ?_
  by_cases hbot : C = ⊥
  · subst hbot
    simp
  · have hne_add : C.toAddSubgroup ≠ ⊥ := fun h0 ↦ hbot (Submodule.toAddSubgroup_injective h0)
    obtain ⟨x, hx, hx0⟩ := C.toAddSubgroup.bot_or_exists_ne_zero.resolve_left hne_add
    have hnt : (C : Set (Fin n → F)).Nontrivial := ⟨0, C.zero_mem, x, hx, hx0.symm⟩
    have hd_le : d ≤ (C : Set (Fin n → F)).hammingMinDist :=
      (Set.le_hammingMinDist_iff hnt).mpr hC
    have hsing := finrank_add_hammingMinDist_le_card_add_one hbot
    rw [Fintype.card_fin] at hsing
    by_contra hgt
    have hk_eq : Module.finrank F C = n + 1 - d := by omega
    have hd_eq : (C : Set (Fin n → F)).hammingMinDist = d := by omega
    have hMDS : IsMDS C := by
      rw [isMDS_iff_of_ne_bot hbot, Fintype.card_fin]
      omega
    have hlen := h.length_le_card_add_two hMDS (by omega) (by omega)
    omega

/-- Assuming `MainMDSConjectureFor F`, whenever `Fintype.card F + 2 < n` and `3 ≤ d ≤ n - 2`,
`maxLinearCodeCard F n d ≤ Fintype.card F ^ (n - d)`. -/
theorem MainMDSConjectureFor.maxLinearCodeCard_le_pow_sub
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h : MainMDSConjectureFor F)
    {n d : ℕ} (hn : Fintype.card F + 2 < n) (hd3 : 3 ≤ d) (hdn : d ≤ n - 2) :
    maxLinearCodeCard F n d ≤ Fintype.card F ^ (n - d) := by
  rw [maxLinearCodeCard_eq_pow_maxLinearCodeDim]
  exact Nat.pow_le_pow_right Fintype.card_pos (h.maxLinearCodeDim_le_sub hn hd3 hdn)

end MainMDSConjecture

/-! ### 6. Erasure error correction and minimum distance -/

section ErasureCorrection

/-- A code `C : Set (ι → α)` can correct `τ` erasure errors if whenever at most `τ` coordinates are
erased—so that codewords are compared on any retained subset `S : Finset ι` of cardinality
`Fintype.card ι - τ`—agreement on `S` uniquely determines the codeword in `C`. -/
def CanCorrectErasures {ι α : Type*} [Fintype ι] (C : Set (ι → α)) (τ : ℕ) : Prop :=
  ∀ S : Finset ι, S.card = Fintype.card ι - τ →
    ∀ c ∈ C, ∀ b ∈ C, (∀ i ∈ S, b i = c i) → b = c

/-- Definitional expansion of `TauCeti.CanCorrectErasures`. -/
theorem canCorrectErasures_def {ι α : Type*} [Fintype ι] (C : Set (ι → α)) (τ : ℕ) :
    CanCorrectErasures C τ =
      (∀ S : Finset ι, S.card = Fintype.card ι - τ →
        ∀ c ∈ C, ∀ b ∈ C, (∀ i ∈ S, b i = c i) → b = c) :=
  rfl

/-- Equivalence characterization of `CanCorrectErasures C τ`. -/
@[simp, grind =]
theorem canCorrectErasures_iff {ι α : Type*} [Fintype ι] {C : Set (ι → α)} {τ : ℕ} :
    CanCorrectErasures C τ ↔
      ∀ S : Finset ι, S.card = Fintype.card ι - τ →
        ∀ c ∈ C, ∀ b ∈ C, (∀ i ∈ S, b i = c i) → b = c :=
  Iff.rfl

/-- **Erasure-correction characterization of pairwise Hamming separation**: for `1 ≤ d` and
`d - 1 ≤ Fintype.card ι`, a code `C : Set (ι → α)` can correct `d - 1` erasure errors if and only
if every pair of distinct codewords in `C` has Hamming distance at least `d`. -/
theorem canCorrectErasures_iff_le_hammingDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {d : ℕ} (hd1 : 1 ≤ d) (hd : d - 1 ≤ Fintype.card ι) :
    CanCorrectErasures C (d - 1) ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by
  classical
  rw [canCorrectErasures_iff]
  constructor
  · intro h x hx y hy hxy
    by_contra hlt
    let A : Finset ι := Finset.univ.filter fun i ↦ y i = x i
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun i ↦ y i = x i)
    rw [Finset.card_univ] at hpart
    have hdist_yx : (Finset.univ.filter fun i ↦ ¬ y i = x i).card = hammingDist x y := by
      rw [hammingDist_comm]
      rfl
    change A.card + (Finset.univ.filter fun i ↦ ¬ y i = x i).card = Fintype.card ι at hpart
    rw [hdist_yx] at hpart
    have hA_ge : Fintype.card ι - (d - 1) ≤ A.card := by omega
    obtain ⟨S, hSA, hS_card⟩ := Finset.exists_subset_card_eq hA_ge
    have hyx : y = x :=
      h S hS_card x hx y hy fun i hi ↦ (Finset.mem_filter.mp (hSA hi)).2
    exact hxy hyx.symm
  · intro hsep S hS c hc b hb hbc
    by_contra hne
    have hd_le : d ≤ hammingDist b c := hsep b hb c hc hne
    have hsub : (Finset.univ.filter fun i ↦ b i ≠ c i) ⊆ Sᶜ := by
      intro i hi
      rw [Finset.mem_compl]
      intro hiS
      exact (Finset.mem_filter.mp hi).2 (hbc i hiS)
    have hdist_le : hammingDist b c ≤ Sᶜ.card := Finset.card_le_card hsub
    rw [Finset.card_compl, hS] at hdist_le
    omega

/-- **Erasure-correction characterization of minimum Hamming distance**: for a code `C` with at
least two distinct codewords, `1 ≤ d`, and `d - 1 ≤ Fintype.card ι`, `C` can correct `d - 1`
erasure errors if and only if `d ≤ C.hammingMinDist`. -/
theorem canCorrectErasures_iff_le_hammingMinDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} (hC : C.Nontrivial) {d : ℕ} (hd1 : 1 ≤ d) (hd : d - 1 ≤ Fintype.card ι) :
    CanCorrectErasures C (d - 1) ↔ d ≤ C.hammingMinDist := by
  rw [canCorrectErasures_iff_le_hammingDist hd1 hd, Set.le_hammingMinDist_iff hC]

end ErasureCorrection

end TauCeti

