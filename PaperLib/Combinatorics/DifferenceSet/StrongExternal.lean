module

public import PaperLib.Combinatorics.DifferenceSet.Defs

import PaperLib.Analysis.Fourier.FiniteAbelian
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Strong, Generalized, Pairwise, Non-Disjoint, and Circular External Difference Families

This module develops the canonical multiplicative and additive (`@[to_additive]`) hierarchy of
external difference structures on finite subsets of finite groups:

1. **Classical strong, generalized, pairwise, and circular structures**:
   - `Finset.IsMulStrongEDF` / `Finset.IsStrongEDF`: classical $(v, m, k, \lambda)$-SEDF.
   - `Finset.IsMulPairwiseStrongEDF` / `Finset.IsPairwiseStrongEDF`: classical
     $(v, m, k, \lambda)$-PSEDF.
   - `Finset.IsMulGeneralizedEDF` / `Finset.IsGeneralizedEDF`: classical $(v, m; k; \lambda)$-GEDF.
   - `Finset.IsMulGeneralizedStrongEDF` / `Finset.IsGeneralizedStrongEDF`: classical
     $(v, m; k; \lambda)$-GSEDF.
   - `Finset.IsMulGeneralizedPairwiseStrongEDF` / `Finset.IsGeneralizedPairwiseStrongEDF`:
     classical $(v, m; k)$-GPSEDF.
   - `Finset.IsMulStrongCircularEDF` / `Finset.IsStrongCircularEDF`: classical
     $(v, m, k; \lambda)$-SCEDF, with additive/multiplicative `+ 1` index characterizations
     `Finset.isMulStrongCircularEDF_iff_add_one` and `Finset.isStrongCircularEDF_iff_add_one`.
2. **Non-disjoint external difference structures**:
   - `Finset.IsMulNonDisjointSEDF` / `Finset.IsNonDisjointSEDF`,
   - `Finset.IsMulNonDisjointPSEDF` / `Finset.IsNonDisjointPSEDF`,
   - `Finset.IsMulNonDisjointGSEDF` / `Finset.IsNonDisjointGSEDF`,
   - `Finset.IsMulNonDisjointGPSEDF` / `Finset.IsNonDisjointGPSEDF`,
   - `Finset.IsMulNonDisjointSCEDF` / `Finset.IsNonDisjointSCEDF`,
   - `Finset.gpsedfLambdaMatrix`: the $\lambda$-matrix of a non-disjoint GPSEDF.
3. **Inclusion hierarchy, isomorphism transport, structural equivalences, and nonexistence**:
   - Lattice inclusions among classical and non-disjoint structures.
   - Pairwise and $2$-block characterizations of PSEDFs, GPSEDFs, and SCEDFs.
   - Character-theoretic nonexistence of abelian classical SCEDFs and PSEDFs for $m \ge 3$,
     $k \ge 1$.
   - Concrete `[Nontrivial]` positive and negative witnesses on cyclic groups.

## Main declarations

- `Finset.IsMulStrongEDF`, `Finset.IsStrongEDF`, `Finset.IsMulPairwiseStrongEDF`,
  `Finset.IsPairwiseStrongEDF`, `Finset.IsMulGeneralizedEDF`, `Finset.IsGeneralizedEDF`,
  `Finset.IsMulGeneralizedStrongEDF`, `Finset.IsGeneralizedStrongEDF`,
  `Finset.IsMulGeneralizedPairwiseStrongEDF`, `Finset.IsGeneralizedPairwiseStrongEDF`,
  `Finset.IsMulStrongCircularEDF`, `Finset.IsStrongCircularEDF`,
  `Finset.isMulStrongCircularEDF_iff_add_one`, `Finset.isStrongCircularEDF_iff_add_one`.
- `Finset.IsMulNonDisjointSEDF`, `Finset.IsNonDisjointSEDF`, `Finset.IsMulNonDisjointPSEDF`,
  `Finset.IsNonDisjointPSEDF`, `Finset.IsMulNonDisjointGSEDF`, `Finset.IsNonDisjointGSEDF`,
  `Finset.IsMulNonDisjointGPSEDF`, `Finset.IsNonDisjointGPSEDF`, `Finset.IsMulNonDisjointSCEDF`,
  `Finset.IsNonDisjointSCEDF`, `Finset.gpsedfLambdaMatrix`.
- `Finset.isMulStrongCircularEDF_iff_two_set_sedf`, `Finset.isStrongCircularEDF_iff_two_set_sedf`,
  `Finset.IsStrongCircularEDF.not_exists_of_addCommGroup`,
  `Finset.IsPairwiseStrongEDF.not_exists_of_addCommGroup`,
  `Finset.IsMulStrongCircularEDF.not_exists_of_commGroup`,
  `Finset.IsMulPairwiseStrongEDF.not_exists_of_commGroup`.

## References

* Sophie Huczynska, Sophie Hume, *New results on non-disjoint and classical strong external
  difference families*, arXiv:2403.16284 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

section Auxiliary

/-- Cyclic successor index `(j + 1) mod m` on `Fin m` without requiring `[NeZero m]`. -/
def finSuccMod {m : ℕ} (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ j.pos⟩

theorem finSuccMod_def {m : ℕ} (j : Fin m) :
    finSuccMod j = ⟨(j.val + 1) % m, Nat.mod_lt _ j.pos⟩ := by
  rfl

@[simp, grind =]
theorem finSuccMod_eq_add_one {m : ℕ} [NeZero m] (j : Fin m) :
    finSuccMod j = j + 1 := by
  ext
  simp [finSuccMod, Fin.val_add]

theorem finSuccMod_ne {m : ℕ} (hm : 2 ≤ m) (j : Fin m) : finSuccMod j ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finSuccMod] at hv
  rcases Nat.lt_or_ge (j.val + 1) m with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hm1 : j.val + 1 = m := by omega
    rw [hm1, Nat.mod_self] at hv
    omega

end Auxiliary

section ClassicalDefs

section IndexedWithErase

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A family `F : ι → Finset G` is a classical `(v, m, k, lam)`-*strong external difference family*
(SEDF) if `|G| = v`, `|ι| = m`, the blocks `F i` are pairwise disjoint of size `k`, and for each
`i : ι`, every `g ≠ 1` occurs `lam` times in `⋃_{j ≠ i} Δ(F i, F j)`. -/
@[to_additive IsStrongEDF
/-- A family `F : ι → Finset G` in an additive group is a classical `(v, m, k, lam)`-*strong
external difference family* (SEDF) if `|G| = v`, `|ι| = m`, the blocks `F i` are pairwise disjoint
of size `k`, and for each `i : ι`, every `g ≠ 0` occurs `lam` times in `⋃_{j ≠ i} Δ(F i, F j)`. -/]
def IsMulStrongEDF (v m k lam : ℕ) (F : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, #(F i) = k) ∧
    Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
    ∀ i : ι, ∀ g : G, g ≠ 1 → (∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam

@[to_additive isStrongEDF_def]
theorem isMulStrongEDF_def (v m k lam : ℕ) (F : ι → Finset G) :
    IsMulStrongEDF v m k lam F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ i : ι, ∀ g : G, g ≠ 1 →
        (∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam) := by
  rfl

@[to_additive (attr := simp, grind =) isStrongEDF_iff]
theorem isMulStrongEDF_iff {v m k lam : ℕ} {F : ι → Finset G} :
    IsMulStrongEDF v m k lam F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ i : ι, ∀ g : G, g ≠ 1 →
        (∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam := by
  rfl

/-- A family `F : ι → Finset G` is a classical `(v, m; k; lam)`-*generalized external difference
family* (GEDF) if `|G| = v`, `|ι| = m`, the blocks `F i` are pairwise disjoint with `#(F i) = k i`,
and every `g ≠ 1` occurs `lam` times in `⋃_{i ≠ j} Δ(F i, F j)`. -/
@[to_additive IsGeneralizedEDF
/-- A family `F : ι → Finset G` in an additive group is a classical `(v, m; k; lam)`-*generalized
external difference family* (GEDF) if `|G| = v`, `|ι| = m`, the blocks `F i` are pairwise disjoint
with `#(F i) = k i`, and every `g ≠ 0` occurs `lam` times in `⋃_{i ≠ j} Δ(F i, F j)`. -/]
def IsMulGeneralizedEDF (v m : ℕ) (k : ι → ℕ) (lam : ℕ) (F : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, #(F i) = k i) ∧
    Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
    ∀ g : G, g ≠ 1 → (∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam

@[to_additive isGeneralizedEDF_def]
theorem isMulGeneralizedEDF_def (v m : ℕ) (k : ι → ℕ) (lam : ℕ) (F : ι → Finset G) :
    IsMulGeneralizedEDF v m k lam F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k i) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ g : G, g ≠ 1 →
        (∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam) := by
  rfl

@[to_additive (attr := simp, grind =) isGeneralizedEDF_iff]
theorem isMulGeneralizedEDF_iff {v m : ℕ} {k : ι → ℕ} {lam : ℕ} {F : ι → Finset G} :
    IsMulGeneralizedEDF v m k lam F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k i) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ g : G, g ≠ 1 →
        (∑ i : ι, ∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam := by
  rfl

/-- A family `F : ι → Finset G` is a classical `(v, m; k; lam)`-*generalized strong external
difference family* (GSEDF) if `|G| = v`, `|ι| = m`, the blocks `F i` are pairwise disjoint with
`#(F i) = k i`, and for each `i : ι`, every `g ≠ 1` occurs `lam i` times in
`⋃_{j ≠ i} Δ(F i, F j)`. -/
@[to_additive IsGeneralizedStrongEDF
/-- A family `F : ι → Finset G` in an additive group is a classical
`(v, m; k; lam)`-*generalized strong external difference family* (GSEDF) if `|G| = v`, `|ι| = m`,
the blocks `F i` are pairwise disjoint with `#(F i) = k i`, and for each `i : ι`, every `g ≠ 0`
occurs `lam i` times in `⋃_{j ≠ i} Δ(F i, F j)`. -/]
def IsMulGeneralizedStrongEDF (v m : ℕ) (k lam : ι → ℕ) (F : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, #(F i) = k i) ∧
    Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
    ∀ i : ι, ∀ g : G, g ≠ 1 →
      (∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam i

@[to_additive isGeneralizedStrongEDF_def]
theorem isMulGeneralizedStrongEDF_def (v m : ℕ) (k lam : ι → ℕ) (F : ι → Finset G) :
    IsMulGeneralizedStrongEDF v m k lam F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k i) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ i : ι, ∀ g : G, g ≠ 1 →
        (∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam i) := by
  rfl

@[to_additive (attr := simp, grind =) isGeneralizedStrongEDF_iff]
theorem isMulGeneralizedStrongEDF_iff {v m : ℕ} {k lam : ι → ℕ} {F : ι → Finset G} :
    IsMulGeneralizedStrongEDF v m k lam F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k i) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ i : ι, ∀ g : G, g ≠ 1 →
        (∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam i := by
  rfl

end IndexedWithErase

section PairwiseDefs

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- A family `F : ι → Finset G` is a classical `(v, m, k, lam)`-*pairwise strong external difference
family* (PSEDF) if `|G| = v`, `|ι| = m`, the blocks `F i` are pairwise disjoint of size `k`, and
for all `i ≠ j`, every `g ≠ 1` occurs `lam` times in `Δ(F i, F j)`. -/
@[to_additive IsPairwiseStrongEDF
/-- A family `F : ι → Finset G` in an additive group is a classical `(v, m, k, lam)`-*pairwise
strong external difference family* (PSEDF) if `|G| = v`, `|ι| = m`, the blocks `F i` are pairwise
disjoint of size `k`, and for all `i ≠ j`, every `g ≠ 0` occurs `lam` times in `Δ(F i, F j)`. -/]
def IsMulPairwiseStrongEDF (v m k lam : ℕ) (F : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, #(F i) = k) ∧
    Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
    ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, g ≠ 1 → mulDiffCount (F i) (F j) g = lam

@[to_additive isPairwiseStrongEDF_def]
theorem isMulPairwiseStrongEDF_def (v m k lam : ℕ) (F : ι → Finset G) :
    IsMulPairwiseStrongEDF v m k lam F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, g ≠ 1 → mulDiffCount (F i) (F j) g = lam) := by
  rfl

@[to_additive (attr := simp, grind =) isPairwiseStrongEDF_iff]
theorem isMulPairwiseStrongEDF_iff {v m k lam : ℕ} {F : ι → Finset G} :
    IsMulPairwiseStrongEDF v m k lam F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, g ≠ 1 → mulDiffCount (F i) (F j) g = lam := by
  rfl

/-- A family `F : ι → Finset G` is a classical `(v, m; k)`-*generalized pairwise strong external
difference family* (GPSEDF) if `|G| = v`, `|ι| = m`, the blocks `F i` are pairwise disjoint with
`#(F i) = k i`, and for all `i ≠ j` there exists `lam` with `(v - 1) * lam = k i * k j` such that
every `g ≠ 1` occurs `lam` times in `Δ(F i, F j)`. -/
@[to_additive IsGeneralizedPairwiseStrongEDF
/-- A family `F : ι → Finset G` in an additive group is a classical `(v, m; k)`-*generalized
pairwise strong external difference family* (GPSEDF) if `|G| = v`, `|ι| = m`, the blocks `F i` are
pairwise disjoint with `#(F i) = k i`, and for all `i ≠ j` there exists `lam` with
`(v - 1) * lam = k i * k j` such that every `g ≠ 0` occurs `lam` times in `Δ(F i, F j)`. -/]
def IsMulGeneralizedPairwiseStrongEDF (v m : ℕ) (k : ι → ℕ) (F : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, #(F i) = k i) ∧
    Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
    ∀ ⦃i j : ι⦄, i ≠ j → ∃ lam : ℕ, (v - 1) * lam = k i * k j ∧
      ∀ g : G, g ≠ 1 → mulDiffCount (F i) (F j) g = lam

@[to_additive isGeneralizedPairwiseStrongEDF_def]
theorem isMulGeneralizedPairwiseStrongEDF_def (v m : ℕ) (k : ι → ℕ) (F : ι → Finset G) :
    IsMulGeneralizedPairwiseStrongEDF v m k F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k i) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∃ lam : ℕ, (v - 1) * lam = k i * k j ∧
        ∀ g : G, g ≠ 1 → mulDiffCount (F i) (F j) g = lam) := by
  rfl

@[to_additive (attr := simp, grind =) isGeneralizedPairwiseStrongEDF_iff]
theorem isMulGeneralizedPairwiseStrongEDF_iff {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G} :
    IsMulGeneralizedPairwiseStrongEDF v m k F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k i) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∃ lam : ℕ, (v - 1) * lam = k i * k j ∧
        ∀ g : G, g ≠ 1 → mulDiffCount (F i) (F j) g = lam := by
  rfl

end PairwiseDefs

section CircularDefs

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- A family `F : Fin m → Finset G` is a classical `(v, m, k; lam)`-*strong circular external
difference family* (SCEDF) if `|G| = v`, the blocks `F i` are pairwise disjoint of size `k`, and
every `g ≠ 1` occurs `lam` times in `Δ(F (finSuccMod j), F j)` for each `j : Fin m`. -/
@[to_additive IsStrongCircularEDF
/-- A family `F : Fin m → Finset G` in an additive group is a classical
`(v, m, k; lam)`-*strong circular external difference family* (SCEDF) if `|G| = v`, the blocks
`F i` are pairwise disjoint of size `k`, and every `g ≠ 0` occurs `lam` times in
`Δ(F (finSuccMod j), F j)` for each `j : Fin m`. -/]
def IsMulStrongCircularEDF (v m k lam : ℕ) (F : Fin m → Finset G) : Prop :=
  Fintype.card G = v ∧ (∀ i : Fin m, #(F i) = k) ∧
    Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
    ∀ j : Fin m, ∀ g : G, g ≠ 1 → mulDiffCount (F (finSuccMod j)) (F j) g = lam

@[to_additive isStrongCircularEDF_def]
theorem isMulStrongCircularEDF_def (v m k lam : ℕ) (F : Fin m → Finset G) :
    IsMulStrongCircularEDF v m k lam F = (Fintype.card G = v ∧ (∀ i : Fin m, #(F i) = k) ∧
      Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ j : Fin m, ∀ g : G, g ≠ 1 → mulDiffCount (F (finSuccMod j)) (F j) g = lam) := by
  rfl

@[to_additive (attr := simp, grind =) isStrongCircularEDF_iff]
theorem isMulStrongCircularEDF_iff {v m k lam : ℕ} {F : Fin m → Finset G} :
    IsMulStrongCircularEDF v m k lam F ↔ Fintype.card G = v ∧ (∀ i : Fin m, #(F i) = k) ∧
      Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ j : Fin m, ∀ g : G, g ≠ 1 → mulDiffCount (F (finSuccMod j)) (F j) g = lam := by
  rfl

theorem isMulStrongCircularEDF_iff_add_one {m : ℕ} [NeZero m] {v k lam : ℕ}
    {F : Fin m → Finset G} :
    IsMulStrongCircularEDF v m k lam F ↔ Fintype.card G = v ∧ (∀ i : Fin m, #(F i) = k) ∧
      Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ j : Fin m, ∀ g : G, g ≠ 1 → mulDiffCount (F (j + 1)) (F j) g = lam := by
  simp only [isMulStrongCircularEDF_iff, finSuccMod_eq_add_one]

end CircularDefs

section AdditiveCircularAux

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

theorem isStrongCircularEDF_iff_add_one {m : ℕ} [NeZero m] {v k lam : ℕ}
    {F : Fin m → Finset G} :
    IsStrongCircularEDF v m k lam F ↔ Fintype.card G = v ∧ (∀ i : Fin m, #(F i) = k) ∧
      Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
      ∀ j : Fin m, ∀ g : G, g ≠ 0 → addDiffCount (F (j + 1)) (F j) g = lam := by
  simp only [isStrongCircularEDF_iff, finSuccMod_eq_add_one]

end AdditiveCircularAux

end ClassicalDefs

section NonDisjointDefs

section IndexedWithErase

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A family `F : ι → Finset G` (without requiring disjointness) is a non-disjoint
`(v, m, k, lam)`-*SEDF* if `|G| = v`, `|ι| = m`, `#(F i) = k`, and for each `i : ι`, every `g : G`
(including `1`) occurs `lam` times in `⋃_{j ≠ i} Δ(F i, F j)`. -/
@[to_additive IsNonDisjointSEDF
/-- A family `F : ι → Finset G` in an additive group is a non-disjoint `(v, m, k, lam)`-*SEDF*
if `|G| = v`, `|ι| = m`, `#(F i) = k`, and for each `i : ι`, every `g : G` (including `0`) occurs
`lam` times in `⋃_{j ≠ i} Δ(F i, F j)`. -/]
def IsMulNonDisjointSEDF (v m k lam : ℕ) (F : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, #(F i) = k) ∧
    ∀ i : ι, ∀ g : G, (∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam

@[to_additive isNonDisjointSEDF_def]
theorem isMulNonDisjointSEDF_def (v m k lam : ℕ) (F : ι → Finset G) :
    IsMulNonDisjointSEDF v m k lam F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k) ∧
      ∀ i : ι, ∀ g : G,
        (∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam) := by
  rfl

@[to_additive (attr := simp, grind =) isNonDisjointSEDF_iff]
theorem isMulNonDisjointSEDF_iff {v m k lam : ℕ} {F : ι → Finset G} :
    IsMulNonDisjointSEDF v m k lam F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k) ∧
      ∀ i : ι, ∀ g : G,
        (∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam := by
  rfl

/-- A family `F : ι → Finset G` is a non-disjoint `(v, m; k; lam)`-*GSEDF* if `|G| = v`, `|ι| = m`,
`#(F i) = k i`, and for each `i : ι` and `g : G`, `∑_{j ≠ i} mulDiffCount (F i) (F j) g = lam i`.
-/
@[to_additive IsNonDisjointGSEDF
/-- A family `F : ι → Finset G` in an additive group is a non-disjoint `(v, m; k; lam)`-*GSEDF*
if `|G| = v`, `|ι| = m`, `#(F i) = k i`, and for each `i : ι` and `g : G`,
`∑_{j ≠ i} addDiffCount (F i) (F j) g = lam i`. -/]
def IsMulNonDisjointGSEDF (v m : ℕ) (k lam : ι → ℕ) (F : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, #(F i) = k i) ∧
    ∀ i : ι, ∀ g : G, (∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam i

@[to_additive isNonDisjointGSEDF_def]
theorem isMulNonDisjointGSEDF_def (v m : ℕ) (k lam : ι → ℕ) (F : ι → Finset G) :
    IsMulNonDisjointGSEDF v m k lam F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k i) ∧
      ∀ i : ι, ∀ g : G,
        (∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam i) := by
  rfl

@[to_additive (attr := simp, grind =) isNonDisjointGSEDF_iff]
theorem isMulNonDisjointGSEDF_iff {v m : ℕ} {k lam : ι → ℕ} {F : ι → Finset G} :
    IsMulNonDisjointGSEDF v m k lam F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k i) ∧
      ∀ i : ι, ∀ g : G,
        (∑ j ∈ (univ : Finset ι).erase i, mulDiffCount (F i) (F j) g) = lam i := by
  rfl

end IndexedWithErase

section PairwiseNonDisjoint

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- A family `F : ι → Finset G` is a non-disjoint `(v, m, k, lam)`-*PSEDF* if `|G| = v`, `|ι| = m`,
`#(F i) = k`, and for all `i ≠ j` and all `g : G`, `mulDiffCount (F i) (F j) g = lam`. -/
@[to_additive IsNonDisjointPSEDF
/-- A family `F : ι → Finset G` in an additive group is a non-disjoint `(v, m, k, lam)`-*PSEDF*
if `|G| = v`, `|ι| = m`, `#(F i) = k`, and for all `i ≠ j` and all `g : G`,
`addDiffCount (F i) (F j) g = lam`. -/]
def IsMulNonDisjointPSEDF (v m k lam : ℕ) (F : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, #(F i) = k) ∧
    ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, mulDiffCount (F i) (F j) g = lam

@[to_additive isNonDisjointPSEDF_def]
theorem isMulNonDisjointPSEDF_def (v m k lam : ℕ) (F : ι → Finset G) :
    IsMulNonDisjointPSEDF v m k lam F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, mulDiffCount (F i) (F j) g = lam) := by
  rfl

@[to_additive (attr := simp, grind =) isNonDisjointPSEDF_iff]
theorem isMulNonDisjointPSEDF_iff {v m k lam : ℕ} {F : ι → Finset G} :
    IsMulNonDisjointPSEDF v m k lam F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, mulDiffCount (F i) (F j) g = lam := by
  rfl

/-- A family `F : ι → Finset G` is a non-disjoint `(v, m; k)`-*GPSEDF* if `|G| = v`, `|ι| = m`,
`#(F i) = k i`, and for all `i ≠ j` and `g : G`, `mulDiffCount (F i) (F j) g = (k i * k j) / v`.
Summing over `g : G` automatically forces `v ∣ k i * k j`. -/
@[to_additive IsNonDisjointGPSEDF
/-- A family `F : ι → Finset G` in an additive group is a non-disjoint `(v, m; k)`-*GPSEDF* if
`|G| = v`, `|ι| = m`, `#(F i) = k i`, and for all `i ≠ j` and `g : G`,
`addDiffCount (F i) (F j) g = (k i * k j) / v`. -/]
def IsMulNonDisjointGPSEDF (v m : ℕ) (k : ι → ℕ) (F : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ Fintype.card ι = m ∧ (∀ i : ι, #(F i) = k i) ∧
    ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, mulDiffCount (F i) (F j) g = (k i * k j) / v

@[to_additive isNonDisjointGPSEDF_def]
theorem isMulNonDisjointGPSEDF_def (v m : ℕ) (k : ι → ℕ) (F : ι → Finset G) :
    IsMulNonDisjointGPSEDF v m k F = (Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k i) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, mulDiffCount (F i) (F j) g = (k i * k j) / v) := by
  rfl

@[to_additive (attr := simp, grind =) isNonDisjointGPSEDF_iff]
theorem isMulNonDisjointGPSEDF_iff {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G} :
    IsMulNonDisjointGPSEDF v m k F ↔ Fintype.card G = v ∧ Fintype.card ι = m ∧
      (∀ i : ι, #(F i) = k i) ∧
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, mulDiffCount (F i) (F j) g = (k i * k j) / v := by
  rfl

end PairwiseNonDisjoint

section NonDisjointCircular

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- A family `F : Fin m → Finset G` is a non-disjoint `(v, m, k; lam)`-*SCEDF* if `|G| = v`,
`#(F i) = k`, and `mulDiffCount (F (finSuccMod j)) (F j) g = lam` for all `j : Fin m` and `g : G`.
-/
@[to_additive IsNonDisjointSCEDF
/-- A family `F : Fin m → Finset G` in an additive group is a non-disjoint `(v, m, k; lam)`-*SCEDF*
if `|G| = v`, `#(F i) = k`, and `addDiffCount (F (finSuccMod j)) (F j) g = lam` for all
`j : Fin m` and `g : G`. -/]
def IsMulNonDisjointSCEDF (v m k lam : ℕ) (F : Fin m → Finset G) : Prop :=
  Fintype.card G = v ∧ (∀ i : Fin m, #(F i) = k) ∧
    ∀ j : Fin m, ∀ g : G, mulDiffCount (F (finSuccMod j)) (F j) g = lam

@[to_additive isNonDisjointSCEDF_def]
theorem isMulNonDisjointSCEDF_def (v m k lam : ℕ) (F : Fin m → Finset G) :
    IsMulNonDisjointSCEDF v m k lam F = (Fintype.card G = v ∧ (∀ i : Fin m, #(F i) = k) ∧
      ∀ j : Fin m, ∀ g : G, mulDiffCount (F (finSuccMod j)) (F j) g = lam) := by
  rfl

@[to_additive (attr := simp, grind =) isNonDisjointSCEDF_iff]
theorem isMulNonDisjointSCEDF_iff {v m k lam : ℕ} {F : Fin m → Finset G} :
    IsMulNonDisjointSCEDF v m k lam F ↔ Fintype.card G = v ∧ (∀ i : Fin m, #(F i) = k) ∧
      ∀ j : Fin m, ∀ g : G, mulDiffCount (F (finSuccMod j)) (F j) g = lam := by
  rfl

/-- The `λ`-matrix `[a_{ij}]` of a non-disjoint GPSEDF with block sizes `k : ι → ℕ` in a group of
order `v`, defined by `a_{ii} = 0` and `a_{ij} = (k i * k j) / v` for `i ≠ j`. -/
def gpsedfLambdaMatrix {ι : Type*} [DecidableEq ι] (v : ℕ) (k : ι → ℕ) : Matrix ι ι ℕ :=
  Matrix.of fun i j ↦ if i = j then 0 else (k i * k j) / v

theorem gpsedfLambdaMatrix_def {ι : Type*} [DecidableEq ι] (v : ℕ) (k : ι → ℕ) :
    gpsedfLambdaMatrix v k = Matrix.of fun i j ↦ if i = j then 0 else (k i * k j) / v := by
  rfl

@[simp, grind =]
theorem gpsedfLambdaMatrix_apply {ι : Type*} [DecidableEq ι] (v : ℕ) (k : ι → ℕ) (i j : ι) :
    gpsedfLambdaMatrix v k i j = if i = j then 0 else (k i * k j) / v := by
  rfl

theorem gpsedfLambdaMatrix_diag {ι : Type*} [DecidableEq ι] (v : ℕ) (k : ι → ℕ) (i : ι) :
    gpsedfLambdaMatrix v k i i = 0 := by
  simp

theorem gpsedfLambdaMatrix_offDiag {ι : Type*} [DecidableEq ι] (v : ℕ) (k : ι → ℕ) {i j : ι}
    (hij : i ≠ j) : gpsedfLambdaMatrix v k i j = (k i * k j) / v := by
  simp [hij]

end NonDisjointCircular

end NonDisjointDefs

section HierarchyAndCounting

section WithoutDecidableEqIota

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- In a non-disjoint `(v, m; k)`-GPSEDF, `v` automatically divides `k i * k j` for `i ≠ j`. -/
@[to_additive
/-- In an additive non-disjoint `(v, m; k)`-GPSEDF, `v` automatically divides `k i * k j` for
`i ≠ j`. -/]
theorem IsMulNonDisjointGPSEDF.dvd_mul {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G}
    (hF : IsMulNonDisjointGPSEDF v m k F) {i j : ι} (hij : i ≠ j) : v ∣ k i * k j := by
  have hsum := sum_mulDiffCount (F i) (F j)
  have hconst : ∑ g : G, mulDiffCount (F i) (F j) g = v * ((k i * k j) / v) := by
    rw [sum_congr rfl fun g _ ↦ hF.2.2.2 hij g, sum_const, card_univ, hF.1, smul_eq_mul]
  rw [hF.2.2.1 i, hF.2.2.1 j] at hsum
  rw [← hsum, hconst]
  exact dvd_mul_right v _

/-- If for each `i ≠ j` there exists `lam` with `mulDiffCount (F i) (F j) g = lam` for all `g : G`,
then `F` is a non-disjoint `(v, m; k)`-GPSEDF. -/
@[to_additive
/-- If for each `i ≠ j` there exists `lam` with `addDiffCount (F i) (F j) g = lam` for all `g : G`,
then `F` is an additive non-disjoint `(v, m; k)`-GPSEDF. -/]
theorem IsMulNonDisjointGPSEDF.of_const {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G}
    (hv : Fintype.card G = v) (hm : Fintype.card ι = m) (hk : ∀ i : ι, #(F i) = k i)
    (hdiff : ∀ ⦃i j : ι⦄, i ≠ j → ∃ lam : ℕ, ∀ g : G, mulDiffCount (F i) (F j) g = lam) :
    IsMulNonDisjointGPSEDF v m k F := by
  refine ⟨hv, hm, hk, fun i j hij g ↦ ?_⟩
  rcases hdiff hij with ⟨lam, hlam⟩
  have hsum := sum_mulDiffCount (F i) (F j)
  have hconst : ∑ x : G, mulDiffCount (F i) (F j) x = v * lam := by
    rw [sum_congr rfl fun x _ ↦ hlam x, sum_const, card_univ, hv, smul_eq_mul]
  rw [hk i, hk j, hconst] at hsum
  have hvpos : 0 < v := hv ▸ Fintype.card_pos
  have hdiv : lam = (k i * k j) / v := by
    rw [← hsum, Nat.mul_div_right _ hvpos]
  rw [hlam g, hdiv]

/-- A non-disjoint `(v, m, k, lam)`-PSEDF is a non-disjoint `(v, m; fun _ ↦ k)`-GPSEDF. -/
@[to_additive isNonDisjointGPSEDF
/-- An additive non-disjoint `(v, m, k, lam)`-PSEDF is a non-disjoint
`(v, m; fun _ ↦ k)`-GPSEDF. -/]
theorem IsMulNonDisjointPSEDF.isMulNonDisjointGPSEDF {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsMulNonDisjointPSEDF v m k lam F) :
    IsMulNonDisjointGPSEDF v m (fun _ ↦ k) F :=
  IsMulNonDisjointGPSEDF.of_const hF.1 hF.2.1 hF.2.2.1 fun _ _ hij ↦ ⟨lam, hF.2.2.2 hij⟩

/-- Pairwise characterization of a non-disjoint `(v, m, k, lam)`-PSEDF (`2 ≤ m`). -/
@[to_additive isNonDisjointPSEDF_iff_pair
/-- Pairwise characterization of an additive non-disjoint `(v, m, k, lam)`-PSEDF (`2 ≤ m`). -/]
theorem isMulNonDisjointPSEDF_iff_pair {v m k lam : ℕ} {F : ι → Finset G}
    (hv : Fintype.card G = v) (hm : Fintype.card ι = m) (hm2 : 2 ≤ m) :
    IsMulNonDisjointPSEDF v m k lam F ↔
      ∀ ⦃i j : ι⦄, i ≠ j → IsMulNonDisjointPSEDF v 2 k lam ![F i, F j] := by
  constructor
  · intro hF i j hij
    refine ⟨hv, Fintype.card_fin 2, fun r ↦ by fin_cases r <;> exact hF.2.2.1 _, fun r s hrs g ↦ ?_⟩
    fin_cases r <;> fin_cases s
    · exact False.elim (hrs rfl)
    · exact hF.2.2.2 hij g
    · exact hF.2.2.2 hij.symm g
    · exact False.elim (hrs rfl)
  · intro hpair
    have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    refine ⟨hv, hm, fun i ↦ ?_, fun i j hij g ↦ ?_⟩
    · obtain ⟨j, hij⟩ := exists_ne i
      simpa using (hpair hij.symm).2.2.1 0
    · simpa using (hpair hij).2.2.2 Fin.zero_ne_one g

/-- Pairwise characterization of a non-disjoint `(v, m; k)`-GPSEDF (`2 ≤ m`). -/
@[to_additive isNonDisjointGPSEDF_iff_pair
/-- Pairwise characterization of an additive non-disjoint `(v, m; k)`-GPSEDF (`2 ≤ m`). -/]
theorem isMulNonDisjointGPSEDF_iff_pair {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G}
    (hv : Fintype.card G = v) (hm : Fintype.card ι = m) (hm2 : 2 ≤ m) :
    IsMulNonDisjointGPSEDF v m k F ↔
      ∀ ⦃i j : ι⦄, i ≠ j → IsMulNonDisjointGPSEDF v 2 ![k i, k j] ![F i, F j] := by
  constructor
  · intro hF i j hij
    refine ⟨hv, Fintype.card_fin 2, fun r ↦ by fin_cases r <;> exact hF.2.2.1 _,
      fun r s hrs g ↦ ?_⟩
    fin_cases r <;> fin_cases s
    · exact False.elim (hrs rfl)
    · simpa using hF.2.2.2 hij g
    · simpa [Nat.mul_comm] using hF.2.2.2 hij.symm g
    · exact False.elim (hrs rfl)
  · intro hpair
    have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    refine ⟨hv, hm, fun i ↦ ?_, fun i j hij g ↦ ?_⟩
    · obtain ⟨j, hij⟩ := exists_ne i
      simpa using (hpair hij.symm).2.2.1 0
    · simpa using (hpair hij).2.2.2 Fin.zero_ne_one g

/-- A classical `(v, m, k, lam)`-PSEDF is a classical `(v, m; fun _ ↦ k)`-GPSEDF. -/
@[to_additive isGeneralizedPairwiseStrongEDF
/-- An additive classical `(v, m, k, lam)`-PSEDF is a classical
`(v, m; fun _ ↦ k)`-GPSEDF. -/]
theorem IsMulPairwiseStrongEDF.isMulGeneralizedPairwiseStrongEDF {v m k lam : ℕ}
    {F : ι → Finset G} (hF : IsMulPairwiseStrongEDF v m k lam F) :
    IsMulGeneralizedPairwiseStrongEDF v m (fun _ ↦ k) F := by
  refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, fun i j hij ↦ ⟨lam, ?_, hF.2.2.2.2 hij⟩⟩
  have h1 : mulDiffCount (F i) (F j) 1 = 0 :=
    mulDiffCount_one_eq_zero_of_disjoint (hF.2.2.2.1 hij)
  have htot := sum_mulDiffCount (F i) (F j)
  rw [← add_sum_erase (univ : Finset G) (fun g ↦ mulDiffCount (F i) (F j) g) (mem_univ (1 : G)),
    h1, zero_add, hF.2.2.1 i, hF.2.2.1 j] at htot
  have hrhs : ∑ g ∈ (univ : Finset G).erase 1, mulDiffCount (F i) (F j) g = (v - 1) * lam := by
    rw [sum_congr rfl fun g hg ↦ hF.2.2.2.2 hij g (mem_erase.mp hg).1, sum_const,
      card_erase_of_mem (mem_univ (1 : G)), card_univ, hF.1, smul_eq_mul]
  rw [← htot, hrhs]

end WithoutDecidableEqIota

section WithDecidableEqIota

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A classical `(v, m, k, lam)`-PSEDF is a classical `(v, m, k, (m - 1) * lam)`-SEDF. -/
@[to_additive isStrongEDF
/-- An additive classical `(v, m, k, lam)`-PSEDF is a classical
`(v, m, k, (m - 1) * lam)`-SEDF. -/]
theorem IsMulPairwiseStrongEDF.isMulStrongEDF {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsMulPairwiseStrongEDF v m k lam F) :
    IsMulStrongEDF v m k ((m - 1) * lam) F := by
  refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, fun i g hg ↦ ?_⟩
  rw [sum_congr rfl fun j hj ↦ hF.2.2.2.2 (mem_erase.mp hj).1.symm g hg, sum_const,
    card_erase_of_mem (mem_univ i), card_univ, hF.2.1, smul_eq_mul]

/-- A classical `(v, m, k, lam)`-SEDF is a classical `(v, m, k, m * lam)`-EDF. -/
@[to_additive isExternalDifferenceFamily
/-- An additive classical `(v, m, k, lam)`-SEDF is a classical `(v, m, k, m * lam)`-EDF. -/]
theorem IsMulStrongEDF.isMulExternalDifferenceFamily {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsMulStrongEDF v m k lam F) :
    IsMulExternalDifferenceFamily v m k (m * lam) F := by
  refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, fun g hg ↦ ?_⟩
  rw [sum_congr rfl fun i _ ↦ hF.2.2.2.2 i g hg, sum_const, card_univ, hF.2.1, smul_eq_mul]

/-- A classical `(v, m, k, lam)`-SEDF is a classical
`(v, m; fun _ ↦ k; fun _ ↦ lam)`-GSEDF. -/
@[to_additive isGeneralizedStrongEDF
/-- An additive classical `(v, m, k, lam)`-SEDF is a classical
`(v, m; fun _ ↦ k; fun _ ↦ lam)`-GSEDF. -/]
theorem IsMulStrongEDF.isMulGeneralizedStrongEDF {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsMulStrongEDF v m k lam F) :
    IsMulGeneralizedStrongEDF v m (fun _ ↦ k) (fun _ ↦ lam) F :=
  ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2⟩

/-- A classical `(v, m, k, lam)`-EDF is a classical `(v, m; fun _ ↦ k; lam)`-GEDF. -/
@[to_additive isGeneralizedEDF
/-- An additive classical `(v, m, k, lam)`-EDF is a classical
`(v, m; fun _ ↦ k; lam)`-GEDF. -/]
theorem IsMulExternalDifferenceFamily.isMulGeneralizedEDF {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsMulExternalDifferenceFamily v m k lam F) :
    IsMulGeneralizedEDF v m (fun _ ↦ k) lam F :=
  ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2⟩

/-- A classical `(v, m; k; lam)`-GSEDF is a classical `(v, m; k; ∑ i, lam i)`-GEDF. -/
@[to_additive isGeneralizedEDF
/-- An additive classical `(v, m; k; lam)`-GSEDF is a classical
`(v, m; k; ∑ i, lam i)`-GEDF. -/]
theorem IsMulGeneralizedStrongEDF.isMulGeneralizedEDF {v m : ℕ} {k lam : ι → ℕ}
    {F : ι → Finset G} (hF : IsMulGeneralizedStrongEDF v m k lam F) :
    IsMulGeneralizedEDF v m k (∑ i : ι, lam i) F := by
  refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, fun g hg ↦ ?_⟩
  exact sum_congr rfl fun i _ ↦ hF.2.2.2.2 i g hg

/-- A classical `(v, m; k)`-GPSEDF is a classical GSEDF with
`lam i = if 1 < v then ∑ j ∈ univ.erase i, (k i * k j) / (v - 1) else 0`. -/
@[to_additive isGeneralizedStrongEDF
/-- An additive classical `(v, m; k)`-GPSEDF is a classical GSEDF with
`lam i = if 1 < v then ∑ j ∈ univ.erase i, (k i * k j) / (v - 1) else 0`. -/]
theorem IsMulGeneralizedPairwiseStrongEDF.isMulGeneralizedStrongEDF {v m : ℕ} {k : ι → ℕ}
    {F : ι → Finset G} (hF : IsMulGeneralizedPairwiseStrongEDF v m k F) :
    IsMulGeneralizedStrongEDF v m k
      (fun i ↦ if 1 < v then ∑ j ∈ (univ : Finset ι).erase i, (k i * k j) / (v - 1) else 0)
      F := by
  refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, fun i g hg ↦ ?_⟩
  by_cases hv : 1 < v
  · simp only [hv, ↓reduceIte]
    refine sum_congr rfl fun j hj ↦ ?_
    rcases hF.2.2.2.2 (mem_erase.mp hj).1.symm with ⟨lam, hmul, hcnt⟩
    have hdiv : lam = (k i * k j) / (v - 1) := by
      rw [← hmul, Nat.mul_div_right _ (by omega)]
    rw [hcnt g hg, hdiv]
  · exfalso
    have hle : Fintype.card G ≤ 1 := hF.1 ▸ not_lt.mp hv
    have _ : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hle
    exact hg (Subsingleton.elim g 1)

/-- A non-disjoint `(v, m, k, lam)`-PSEDF is a non-disjoint `(v, m, k, (m - 1) * lam)`-SEDF. -/
@[to_additive isNonDisjointSEDF
/-- An additive non-disjoint `(v, m, k, lam)`-PSEDF is a non-disjoint
`(v, m, k, (m - 1) * lam)`-SEDF. -/]
theorem IsMulNonDisjointPSEDF.isMulNonDisjointSEDF {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsMulNonDisjointPSEDF v m k lam F) :
    IsMulNonDisjointSEDF v m k ((m - 1) * lam) F := by
  refine ⟨hF.1, hF.2.1, hF.2.2.1, fun i g ↦ ?_⟩
  rw [sum_congr rfl fun j hj ↦ hF.2.2.2 (mem_erase.mp hj).1.symm g, sum_const,
    card_erase_of_mem (mem_univ i), card_univ, hF.2.1, smul_eq_mul]

/-- A non-disjoint `(v, m, k, lam)`-SEDF is a non-disjoint
`(v, m; fun _ ↦ k; fun _ ↦ lam)`-GSEDF. -/
@[to_additive isNonDisjointGSEDF
/-- An additive non-disjoint `(v, m, k, lam)`-SEDF is a non-disjoint
`(v, m; fun _ ↦ k; fun _ ↦ lam)`-GSEDF. -/]
theorem IsMulNonDisjointSEDF.isMulNonDisjointGSEDF {v m k lam : ℕ} {F : ι → Finset G}
    (hF : IsMulNonDisjointSEDF v m k lam F) :
    IsMulNonDisjointGSEDF v m (fun _ ↦ k) (fun _ ↦ lam) F :=
  ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2⟩

/-- A non-disjoint `(v, m; k)`-GPSEDF is a non-disjoint GSEDF with
`lam i = ∑ j ∈ univ.erase i, (k i * k j) / v`. -/
@[to_additive isNonDisjointGSEDF
/-- An additive non-disjoint `(v, m; k)`-GPSEDF is a non-disjoint GSEDF with
`lam i = ∑ j ∈ univ.erase i, (k i * k j) / v`. -/]
theorem IsMulNonDisjointGPSEDF.isMulNonDisjointGSEDF {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G}
    (hF : IsMulNonDisjointGPSEDF v m k F) :
    IsMulNonDisjointGSEDF v m k (fun i ↦ ∑ j ∈ (univ : Finset ι).erase i, (k i * k j) / v) F :=
  ⟨hF.1, hF.2.1, hF.2.2.1, fun _ g ↦ sum_congr rfl fun _ hj ↦
    hF.2.2.2 (mem_erase.mp hj).1.symm g⟩

/-- A `2`-set non-disjoint `(v, 2, k, lam)`-SEDF is a non-disjoint `(v, 2, k, lam)`-PSEDF. -/
@[to_additive isNonDisjointPSEDF_of_card_two
/-- A `2`-set additive non-disjoint `(v, 2, k, lam)`-SEDF is a non-disjoint
`(v, 2, k, lam)`-PSEDF. -/]
theorem IsMulNonDisjointSEDF.isMulNonDisjointPSEDF_of_card_two {v k lam : ℕ} {F : ι → Finset G}
    (hF : IsMulNonDisjointSEDF v 2 k lam F) : IsMulNonDisjointPSEDF v 2 k lam F := by
  refine ⟨hF.1, hF.2.1, hF.2.2.1, fun i j hij g ↦ ?_⟩
  have hcard : #(univ.erase i) = 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, hF.2.1]
  rcases card_eq_one.mp hcard with ⟨j', hj'⟩
  have hjmem : j ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  rw [hj', mem_singleton] at hjmem
  have hsum := hF.2.2.2 i g
  rw [hj', sum_singleton, ← hjmem] at hsum
  exact hsum

/-- A `2`-set non-disjoint `(v, 2; k; lam)`-GSEDF is a non-disjoint `(v, 2; k)`-GPSEDF with
equal `lam` parameters across both blocks. -/
@[to_additive isNonDisjointGPSEDF_of_card_two
/-- A `2`-set additive non-disjoint `(v, 2; k; lam)`-GSEDF is a non-disjoint
`(v, 2; k)`-GPSEDF with equal `lam` parameters across both blocks. -/]
theorem IsMulNonDisjointGSEDF.isMulNonDisjointGPSEDF_of_card_two {v : ℕ} {k lam : ι → ℕ}
    {F : ι → Finset G} (hF : IsMulNonDisjointGSEDF v 2 k lam F) :
    IsMulNonDisjointGPSEDF v 2 k F ∧ ∀ i j : ι, lam i = lam j := by
  have hdiff : ∀ ⦃i j : ι⦄, i ≠ j → ∀ g : G, mulDiffCount (F i) (F j) g = lam i := by
    intro i j hij g
    have hcard : #(univ.erase i) = 1 := by
      rw [card_erase_of_mem (mem_univ i), card_univ, hF.2.1]
    rcases card_eq_one.mp hcard with ⟨j', hj'⟩
    have hjmem : j ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
    rw [hj', mem_singleton] at hjmem
    have hsum := hF.2.2.2 i g
    rw [hj', sum_singleton, ← hjmem] at hsum
    exact hsum
  refine ⟨IsMulNonDisjointGPSEDF.of_const hF.1 hF.2.1 hF.2.2.1
    fun i j hij ↦ ⟨lam i, hdiff hij⟩, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; rfl
  · have hsum_i := sum_mulDiffCount (F i) (F j)
    have hsum_j := sum_mulDiffCount (F j) (F i)
    have ci : ∑ g : G, mulDiffCount (F i) (F j) g = v * lam i := by
      rw [sum_congr rfl fun g _ ↦ hdiff hij g, sum_const, card_univ, hF.1, smul_eq_mul]
    have cj : ∑ g : G, mulDiffCount (F j) (F i) g = v * lam j := by
      rw [sum_congr rfl fun g _ ↦ hdiff (Ne.symm hij) g, sum_const, card_univ, hF.1, smul_eq_mul]
    rw [ci] at hsum_i; rw [cj] at hsum_j
    have hmul : v * lam i = v * lam j := by
      rw [hsum_i, hsum_j, Nat.mul_comm]
    exact Nat.mul_left_cancel (hF.1 ▸ Fintype.card_pos) hmul

end WithDecidableEqIota

section CircularHierarchy

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Every classical `(v, m, k, lam)`-PSEDF indexed by `Fin m` (`2 ≤ m`) is a classical
`(v, m, k; lam)`-SCEDF. -/
@[to_additive isStrongCircularEDF
/-- Every additive classical `(v, m, k, lam)`-PSEDF indexed by `Fin m` (`2 ≤ m`) is a classical
`(v, m, k; lam)`-SCEDF. -/]
theorem IsMulPairwiseStrongEDF.isMulStrongCircularEDF {v m k lam : ℕ}
    {F : Fin m → Finset G} (hm2 : 2 ≤ m) (hF : IsMulPairwiseStrongEDF v m k lam F) :
    IsMulStrongCircularEDF v m k lam F :=
  ⟨hF.1, hF.2.2.1, hF.2.2.2.1, fun j g hg ↦ hF.2.2.2.2 (finSuccMod_ne hm2 j) g hg⟩

/-- Every non-disjoint `(v, m, k, lam)`-PSEDF indexed by `Fin m` (`2 ≤ m`) is a non-disjoint
`(v, m, k; lam)`-SCEDF. -/
@[to_additive isNonDisjointSCEDF
/-- Every additive non-disjoint `(v, m, k, lam)`-PSEDF indexed by `Fin m` (`2 ≤ m`) is a
non-disjoint `(v, m, k; lam)`-SCEDF. -/]
theorem IsMulNonDisjointPSEDF.isMulNonDisjointSCEDF {v m k lam : ℕ}
    {F : Fin m → Finset G} (hm2 : 2 ≤ m) (hF : IsMulNonDisjointPSEDF v m k lam F) :
    IsMulNonDisjointSCEDF v m k lam F :=
  ⟨hF.1, hF.2.2.1, fun j g ↦ hF.2.2.2 (finSuccMod_ne hm2 j) g⟩

/-- Consecutive `2`-SEDF characterization of an additive classical SCEDF (Paterson–Stinson): a
pairwise disjoint family `F : Fin m → Finset G` (`2 ≤ m`) is a classical `(v, m, k; lam)`-SCEDF
iff each consecutive pair `![F j, F (finSuccMod j)]` is a classical `(v, 2, k, lam)`-SEDF. -/
theorem isStrongCircularEDF_iff_two_set_sedf {H : Type*} [AddGroup H] [Fintype H] [DecidableEq H]
    {v m k lam : ℕ} {F : Fin m → Finset H}
    (hm2 : 2 ≤ m) (hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j)) :
    IsStrongCircularEDF v m k lam F ↔
      ∀ j : Fin m, IsStrongEDF v 2 k lam ![F j, F (finSuccMod j)] := by
  constructor
  · intro hF j
    refine ⟨hF.1, Fintype.card_fin 2, ?_, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      exact ⟨hF.2.1 j, hF.2.1 (finSuccMod j)⟩
    · intro r s hrs
      fin_cases r <;> fin_cases s
      · exact absurd rfl hrs
      · exact hdisj (finSuccMod_ne hm2 j).symm
      · exact hdisj (finSuccMod_ne hm2 j)
      · exact absurd rfl hrs
    · rw [Fin.forall_fin_two]
      have h0 : ((univ : Finset (Fin 2)).erase 0) = {1} := by decide
      have h1 : ((univ : Finset (Fin 2)).erase 1) = {0} := by decide
      refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
      · rw [h0, sum_singleton]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← neg_neg g, addDiffCount_neg_comm]
        exact hF.2.2.2 j (-g) (neg_ne_zero.mpr hg)
      · rw [h1, sum_singleton]
        exact hF.2.2.2 j g hg
  · intro hpair
    have hne0 : NeZero m := ⟨by omega⟩
    refine ⟨(hpair 0).1, fun i ↦ by simpa using (hpair i).2.2.1 0, hdisj, fun j g hg ↦ ?_⟩
    have h1 : ((univ : Finset (Fin 2)).erase 1) = {0} := by decide
    have h := (hpair j).2.2.2.2 1 g hg
    simpa [h1] using h

/-- Consecutive `2`-SEDF characterization of a classical SCEDF (Paterson–Stinson): a pairwise
disjoint family `F : Fin m → Finset G` (`2 ≤ m`) is a classical `(v, m, k; lam)`-SCEDF iff each
consecutive pair `![F j, F (finSuccMod j)]` is a classical `(v, 2, k, lam)`-SEDF. -/
@[to_additive existing isStrongCircularEDF_iff_two_set_sedf]
theorem isMulStrongCircularEDF_iff_two_set_sedf {v m k lam : ℕ} {F : Fin m → Finset G}
    (hm2 : 2 ≤ m) (hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j)) :
    IsMulStrongCircularEDF v m k lam F ↔
      ∀ j : Fin m, IsMulStrongEDF v 2 k lam ![F j, F (finSuccMod j)] := by
  constructor
  · intro hF j
    refine ⟨hF.1, Fintype.card_fin 2, ?_, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      exact ⟨hF.2.1 j, hF.2.1 (finSuccMod j)⟩
    · intro r s hrs
      fin_cases r <;> fin_cases s
      · exact absurd rfl hrs
      · exact hdisj (finSuccMod_ne hm2 j).symm
      · exact hdisj (finSuccMod_ne hm2 j)
      · exact absurd rfl hrs
    · rw [Fin.forall_fin_two]
      have h0 : ((univ : Finset (Fin 2)).erase 0) = {1} := by decide
      have h1 : ((univ : Finset (Fin 2)).erase 1) = {0} := by decide
      refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
      · rw [h0, sum_singleton]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← inv_inv g, mulDiffCount_inv_comm]
        exact hF.2.2.2 j g⁻¹ (inv_ne_one.mpr hg)
      · rw [h1, sum_singleton]
        exact hF.2.2.2 j g hg
  · intro hpair
    have hne0 : NeZero m := ⟨by omega⟩
    refine ⟨(hpair 0).1, fun i ↦ by simpa using (hpair i).2.2.1 0, hdisj, fun j g hg ↦ ?_⟩
    have h1 : ((univ : Finset (Fin 2)).erase 1) = {0} := by decide
    have h := (hpair j).2.2.2.2 1 g hg
    simpa [h1] using h

end CircularHierarchy

end HierarchyAndCounting

section Transport

variable {G H : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Group H] [Fintype H] [DecidableEq H] {ι : Type*} [Fintype ι]

/-- Transporting along `e : G ≃* H` preserves and reflects `Finset.IsMulStrongEDF`. -/
@[to_additive AddEquiv.isStrongEDF_map_iff
/-- Transporting along `e : G ≃+ H` preserves and reflects `Finset.IsStrongEDF`. -/]
theorem _root_.MulEquiv.isMulStrongEDF_map_iff [DecidableEq ι] (e : G ≃* H)
    {v m k lam : ℕ} {F : ι → Finset G} :
    IsMulStrongEDF v m k lam (fun i ↦ (F i).map e.toEmbedding) ↔ IsMulStrongEDF v m k lam F := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  have hdisj : Pairwise (fun i j ↦ Disjoint ((F i).map e.toEmbedding) ((F j).map e.toEmbedding)) ↔
      Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by simp only [Pairwise, disjoint_map]
  simp only [isMulStrongEDF_iff, hcard, card_map, hdisj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h i g hg
    simpa only [mulDiffCount_map_mulEquiv] using h i (e g) (by simpa using hg)
  · intro h i g' hg'
    have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
    have h1 := h i (e.symm g') (by simpa using hg')
    simpa only [← mulDiffCount_map_mulEquiv e, ← heq] using h1

/-- Transporting along `e : G ≃* H` preserves and reflects `Finset.IsMulNonDisjointPSEDF`. -/
@[to_additive AddEquiv.isNonDisjointPSEDF_map_iff
/-- Transporting along `e : G ≃+ H` preserves and reflects `Finset.IsNonDisjointPSEDF`. -/]
theorem _root_.MulEquiv.isMulNonDisjointPSEDF_map_iff (e : G ≃* H)
    {v m k lam : ℕ} {F : ι → Finset G} :
    IsMulNonDisjointPSEDF v m k lam (fun i ↦ (F i).map e.toEmbedding) ↔
      IsMulNonDisjointPSEDF v m k lam F := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  simp only [isMulNonDisjointPSEDF_iff, hcard, card_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i j hij g
    simpa only [mulDiffCount_map_mulEquiv] using h hij (e g)
  · intro h i j hij g'
    have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
    have h1 := h hij (e.symm g')
    simpa only [← mulDiffCount_map_mulEquiv e, ← heq] using h1

/-- Transporting along `e : G ≃* H` preserves and reflects `Finset.IsMulNonDisjointGPSEDF`. -/
@[to_additive AddEquiv.isNonDisjointGPSEDF_map_iff
/-- Transporting along `e : G ≃+ H` preserves and reflects `Finset.IsNonDisjointGPSEDF`. -/]
theorem _root_.MulEquiv.isMulNonDisjointGPSEDF_map_iff (e : G ≃* H)
    {v m : ℕ} {k : ι → ℕ} {F : ι → Finset G} :
    IsMulNonDisjointGPSEDF v m k (fun i ↦ (F i).map e.toEmbedding) ↔
      IsMulNonDisjointGPSEDF v m k F := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  simp only [isMulNonDisjointGPSEDF_iff, hcard, card_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i j hij g
    simpa only [mulDiffCount_map_mulEquiv] using h hij (e g)
  · intro h i j hij g'
    have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
    have h1 := h hij (e.symm g')
    simpa only [← mulDiffCount_map_mulEquiv e, ← heq] using h1

end Transport

section AbelianNonexistence

open scoped ComplexConjugate

private lemma sum_addDiffCount_mul_addChar {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (ψ : AddChar G ℂ) :
    ∑ g : G, (addDiffCount A B g : ℂ) * ψ (-g) =
      (∑ a ∈ A, ψ (-a)) * star (∑ b ∈ B, ψ (-b)) := by
  have hpart : ∑ g : G, (addDiffCount A B g : ℂ) * ψ (-g) =
      ∑ a ∈ A, ∑ b ∈ B, ψ (-(a - b)) := by
    calc ∑ g : G, (addDiffCount A B g : ℂ) * ψ (-g)
        = ∑ g : G, ∑ p ∈ (A ×ˢ B).filter (fun p ↦ p.1 - p.2 = g), ψ (-g) := by
          refine sum_congr rfl fun g _ ↦ ?_
          rw [addDiffCount_eq_card_filter_sub, sum_const, nsmul_eq_mul]
      _ = ∑ g : G, ∑ p ∈ (A ×ˢ B).filter (fun p ↦ p.1 - p.2 = g), ψ (-(p.1 - p.2)) := by
          refine sum_congr rfl fun g _ ↦ sum_congr rfl fun p hp ↦ ?_
          rw [(mem_filter.mp hp).2]
      _ = ∑ p ∈ A ×ˢ B, ψ (-(p.1 - p.2)) :=
          sum_fiberwise_of_maps_to (s := A ×ˢ B) (t := (univ : Finset G))
            (g := fun p : G × G ↦ p.1 - p.2) (fun _ _ ↦ mem_univ _)
            (fun p : G × G ↦ ψ (-(p.1 - p.2)))
      _ = ∑ a ∈ A, ∑ b ∈ B, ψ (-(a - b)) := sum_product' A B (fun a b ↦ ψ (-(a - b)))
  rw [hpart]
  have hprod : ∑ a ∈ A, ∑ b ∈ B, ψ (-(a - b)) =
      (∑ a ∈ A, ψ (-a)) * (∑ b ∈ B, star (ψ (-b))) := by
    rw [sum_mul_sum]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    have hconj : star (ψ (-b)) = ψ b := by
      rw [RCLike.star_def, ← AddChar.inv_apply_eq_conj, ← ψ.map_neg_eq_inv, neg_neg]
    rw [hconj, neg_sub, sub_eq_add_neg, add_comm, ψ.map_add_eq_mul]
  simpa [star_sum] using hprod

private lemma sum_addChar_neg_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) : ∑ g : G, ψ (-g) = 0 := by
  rw [Fintype.sum_equiv (Equiv.neg G) (fun g ↦ ψ (-g)) (fun g ↦ ψ g) fun _ ↦ rfl]
  simpa [AddChar.sum_eq_ite] using hψ

private lemma dft_pair_eq_neg_lam_of_scedf_step {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] {A B : Finset G} (hdisj : Disjoint A B) {lam : ℕ}
    (hdiff : ∀ g : G, g ≠ 0 → addDiffCount A B g = lam)
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    (∑ a ∈ A, ψ (-a)) * star (∑ b ∈ B, ψ (-b)) = -(lam : ℂ) := by
  have _ : Fintype G := Fintype.ofFinite G
  rw [← sum_addDiffCount_mul_addChar A B ψ]
  rw [← add_sum_erase (univ : Finset G) (fun g ↦ (addDiffCount A B g : ℂ) * ψ (-g)) (mem_univ 0)]
  rw [addDiffCount_zero_eq_zero_of_disjoint hdisj, Nat.cast_zero, zero_mul, zero_add]
  have hsum : ∑ g ∈ (univ : Finset G).erase 0, (addDiffCount A B g : ℂ) * ψ (-g) =
      (lam : ℂ) * ∑ g ∈ (univ : Finset G).erase 0, ψ (-g) := by
    rw [mul_sum]
    exact sum_congr rfl fun g hg ↦ by rw [hdiff g (mem_erase.mp hg).1]
  rw [hsum]
  have hzero := sum_addChar_neg_eq_zero hψ
  rw [← add_sum_erase (univ : Finset G) (fun g ↦ ψ (-g)) (mem_univ 0), neg_zero,
    AddChar.map_zero_eq_one] at hzero
  have hsub : ∑ g ∈ (univ : Finset G).erase 0, ψ (-g) = -1 := eq_neg_of_add_eq_zero_right hzero
  rw [hsub, mul_neg_one]

/-- **Nonexistence of classical additive abelian SCEDFs (`m ≥ 3`, `k ≥ 1`)** (Wu–Yang–Feng):
in any finite abelian additive group `G`, there exists no classical `(v, m, k; lam)`-SCEDF with
`m ≥ 3` and `k ≥ 1`. -/
theorem IsStrongCircularEDF.not_exists_of_addCommGroup {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {v m k lam : ℕ} (hm3 : 3 ≤ m) (hk : 1 ≤ k) {F : Fin m → Finset G}
    (hF : IsStrongCircularEDF v m k lam F) : False := by
  have hv3 : 3 ≤ Fintype.card G := by
    have hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j) := hF.2.2.1
    have hcard : #((univ : Finset (Fin m)).biUnion F) = m * k := by
      rw [card_biUnion fun i _ j _ hij ↦ hdisj hij]
      simp [hF.2.1]
    have hle : #((univ : Finset (Fin m)).biUnion F) ≤ Fintype.card G := card_le_univ _
    nlinarith
  have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g₀, hg₀⟩ := exists_ne (0 : G)
  obtain ⟨ψ₀, hψ₀g⟩ := AddChar.exists_apply_ne_zero.mpr hg₀
  have hψ₀ : ψ₀ ≠ 0 := fun h ↦ hψ₀g (by rw [h]; simp)
  have hm2 : 2 ≤ m := by omega
  have hmne : NeZero m := ⟨by omega⟩
  have hne01 : finSuccMod (0 : Fin m) ≠ 0 := finSuccMod_ne hm2 0
  have hlam : 1 ≤ lam := by
    have h0 := addDiffCount_zero_eq_zero_of_disjoint (hF.2.2.1 hne01)
    have htot := sum_addDiffCount (F (finSuccMod 0)) (F 0)
    rw [← add_sum_erase (univ : Finset G) (fun g ↦ addDiffCount (F (finSuccMod 0)) (F 0) g)
      (mem_univ 0), h0, zero_add, hF.2.1 _, hF.2.1 _] at htot
    have hrhs : ∑ g ∈ (univ : Finset G).erase 0, addDiffCount (F (finSuccMod 0)) (F 0) g =
        (Fintype.card G - 1) * lam := by
      rw [sum_congr rfl fun g hg ↦ hF.2.2.2 0 g (mem_erase.mp hg).1, sum_const,
        card_erase_of_mem (mem_univ (0 : G)), card_univ, smul_eq_mul]
    rw [hrhs] at htot
    nlinarith
  have hne_lam : (-(lam : ℂ)) ≠ 0 := by
    simp only [ne_eq, neg_eq_zero, Nat.cast_eq_zero]
    omega
  have hw_step (ψ : AddChar G ℂ) (hψ : ψ ≠ 0) (j : Fin m) :
      (∑ a ∈ F j, ψ (-a)) = (∑ a ∈ F (finSuccMod (finSuccMod j)), ψ (-a)) := by
    have h1 := dft_pair_eq_neg_lam_of_scedf_step (hF.2.2.1 (finSuccMod_ne hm2 j))
      (hF.2.2.2 j) hψ
    have h2 := dft_pair_eq_neg_lam_of_scedf_step (hF.2.2.1 (finSuccMod_ne hm2 (finSuccMod j)))
      (hF.2.2.2 (finSuccMod j)) hψ
    have hw1_ne : (∑ a ∈ F (finSuccMod j), ψ (-a)) ≠ 0 := fun hz ↦ by
      rw [hz, zero_mul] at h1; exact hne_lam h1.symm
    have h2s := congrArg star h2
    simp only [star_mul, star_star, star_neg, star_natCast] at h2s
    have heq : (∑ a ∈ F (finSuccMod j), ψ (-a)) * star (∑ b ∈ F j, ψ (-b)) =
        (∑ a ∈ F (finSuccMod j), ψ (-a)) *
          star (∑ b ∈ F (finSuccMod (finSuccMod j)), ψ (-b)) := by
      rw [h1, ← h2s, mul_comm]
    have hst : star (∑ b ∈ F j, ψ (-b)) =
        star (∑ b ∈ F (finSuccMod (finSuccMod j)), ψ (-b)) := mul_left_cancel₀ hw1_ne heq
    have hbase := congrArg star hst
    simpa using hbase
  have hw_even_steps (ψ : AddChar G ℂ) (hψ : ψ ≠ 0) (n : ℕ) :
      (∑ a ∈ F 0, ψ (-a)) = (∑ a ∈ F ⟨(2 * n) % m, Nat.mod_lt _ (by omega)⟩, ψ (-a)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, hw_step ψ hψ]
      congr 2
      ext
      dsimp [finSuccMod]
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod, Nat.mul_add, mul_one]
  rcases Nat.even_or_odd m with ⟨q, hqm⟩ | ⟨q, hqm⟩
  · have hq2 : 2 ≤ q := by omega
    have ind02 (x : G) : (if x ∈ F 0 then (1 : ℂ) else 0) =
        if x ∈ F (finSuccMod (finSuccMod 0)) then (1 : ℂ) else 0 := by
      have hdft : AddChar.dft (fun x : G ↦ if x ∈ F 0 then (1 : ℂ) else 0) =
          AddChar.dft (fun x : G ↦ if x ∈ F (finSuccMod (finSuccMod 0)) then (1 : ℂ) else 0) := by
        ext ψ
        simp only [AddChar.dft_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_mem,
          univ_inter]
        by_cases hψ : ψ = 0
        · subst hψ
          simp [hF.2.1]
        · exact hw_step ψ hψ 0
      exact congrFun (AddChar.dft_injective hdft) x
    have h02ne : (0 : Fin m) ≠ finSuccMod (finSuccMod 0) := by
      intro h
      have hv := congrArg Fin.val h
      simp only [finSuccMod, Fin.val_zero, zero_add] at hv
      have h1lt : 1 < m := by omega
      rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt (by omega : 2 < m)] at hv
      omega
    have hdisj02 := hF.2.2.1 h02ne
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [hF.2.1 0]; omega)
    have hmem := ind02 x
    by_cases hx2 : x ∈ F (finSuccMod (finSuccMod 0))
    · exact disjoint_left.mp hdisj02 hx hx2
    · simp only [hx, hx2, ↓reduceIte] at hmem
      norm_num at hmem
  · have hmod : (2 * (q + 1)) % m = 1 := by
      have hm1 : 1 < m := by omega
      have h2q : 2 * (q + 1) = m + 1 := by omega
      rw [h2q, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hm1]
    have hw01 := hw_even_steps ψ₀ hψ₀ (q + 1)
    have hidx : (⟨(2 * (q + 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = finSuccMod 0 := by
      ext
      simp only [hmod, finSuccMod, Fin.val_zero, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)]
    rw [hidx] at hw01
    have hprod := dft_pair_eq_neg_lam_of_scedf_step (hF.2.2.1 hne01) (hF.2.2.2 0) hψ₀
    rw [← hw01] at hprod
    set z : ℂ := ∑ a ∈ F 0, ψ₀ (-a)
    change z * star z = -(lam : ℂ) at hprod
    have hre := congrArg Complex.re hprod
    have hnn : 0 ≤ (z * star z).re := by
      have hsq : (z * star z).re = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [hsq]
      positivity
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr hlam
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith

/-- **Nonexistence of classical additive abelian PSEDFs (`m ≥ 3`, `k ≥ 1`)**:
in any finite abelian additive group `G`, there exists no classical `(v, m, k, lam)`-PSEDF with
`m ≥ 3` and `k ≥ 1`. -/
theorem IsPairwiseStrongEDF.not_exists_of_addCommGroup {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {ι : Type*} [Fintype ι] {v m k lam : ℕ} (hm3 : 3 ≤ m) (hk : 1 ≤ k)
    {F : ι → Finset G} (hF : IsPairwiseStrongEDF v m k lam F) : False := by
  let e := Fintype.equivFinOfCardEq hF.2.1
  have hF' : IsPairwiseStrongEDF v m k lam (fun i : Fin m ↦ F (e.symm i)) := by
    refine ⟨hF.1, Fintype.card_fin m, fun i ↦ hF.2.2.1 _,
      fun i j hij ↦ hF.2.2.2.1 (e.symm.injective.ne hij),
      fun i j hij g hg ↦ hF.2.2.2.2 (e.symm.injective.ne hij) g hg⟩
  exact (IsPairwiseStrongEDF.isStrongCircularEDF (by omega) hF').not_exists_of_addCommGroup hm3 hk

/-- Passing from a finite multiplicative group `G` to `Additive G` preserves and reflects
`IsMulStrongCircularEDF`. -/
theorem isStrongCircularEDF_map_ofMul_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v m k lam : ℕ} {F : Fin m → Finset G} :
    IsStrongCircularEDF v m k lam (fun i ↦ (F i).map Additive.ofMul.toEmbedding) ↔
      IsMulStrongCircularEDF v m k lam F := by
  have hcard : Fintype.card (Additive G) = Fintype.card G := Fintype.card_congr Additive.ofMul.symm
  have hdisj : Pairwise (fun i j ↦
      Disjoint ((F i).map Additive.ofMul.toEmbedding) ((F j).map Additive.ofMul.toEmbedding)) ↔
      Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by simp only [Pairwise, disjoint_map]
  simp only [isStrongCircularEDF_iff, isMulStrongCircularEDF_iff, hcard, card_map, hdisj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h j g hg
    simpa only [addDiffCount_map_ofMul] using h j (Additive.ofMul g) (by simpa using hg)
  · intro h j g' hg'
    have h1 := h j (Additive.toMul g') (by simpa using hg')
    have h2 : addDiffCount ((F (finSuccMod j)).map Additive.ofMul.toEmbedding)
        ((F j).map Additive.ofMul.toEmbedding) (Additive.ofMul (Additive.toMul g')) = lam := by
      rw [addDiffCount_map_ofMul]
      exact h1
    exact h2

/-- **Nonexistence of classical multiplicative abelian SCEDFs (`m ≥ 3`, `k ≥ 1`)**:
in any finite abelian multiplicative group `G`, there exists no classical `(v, m, k; lam)`-SCEDF
with `m ≥ 3` and `k ≥ 1`. -/
theorem IsMulStrongCircularEDF.not_exists_of_commGroup {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {v m k lam : ℕ} (hm3 : 3 ≤ m) (hk : 1 ≤ k) {F : Fin m → Finset G}
    (hF : IsMulStrongCircularEDF v m k lam F) : False :=
  (isStrongCircularEDF_map_ofMul_iff.mpr hF).not_exists_of_addCommGroup hm3 hk

/-- **Nonexistence of classical multiplicative abelian PSEDFs (`m ≥ 3`, `k ≥ 1`)**:
in any finite abelian multiplicative group `G`, there exists no classical `(v, m, k, lam)`-PSEDF
with `m ≥ 3` and `k ≥ 1`. -/
theorem IsMulPairwiseStrongEDF.not_exists_of_commGroup {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {ι : Type*} [Fintype ι] {v m k lam : ℕ} (hm3 : 3 ≤ m) (hk : 1 ≤ k)
    {F : ι → Finset G} (hF : IsMulPairwiseStrongEDF v m k lam F) : False := by
  let e := Fintype.equivFinOfCardEq hF.2.1
  have hF' : IsMulPairwiseStrongEDF v m k lam (fun i : Fin m ↦ F (e.symm i)) := by
    refine ⟨hF.1, Fintype.card_fin m, fun i ↦ hF.2.2.1 _,
      fun i j hij ↦ hF.2.2.2.1 (e.symm.injective.ne hij),
      fun i j hij g hg ↦ hF.2.2.2.2 (e.symm.injective.ne hij) g hg⟩
  exact (IsMulPairwiseStrongEDF.isMulStrongCircularEDF (by omega) hF').not_exists_of_commGroup
    hm3 hk

end AbelianNonexistence

section Witnesses

/-- Positive witness: `{{0, 1, 2}, {3, 6, 9}}` in `ZMod 10` is a classical `(10, 2, 3, 1)`-SEDF. -/
theorem isStrongEDF_zmod_ten_witness :
    IsStrongEDF 10 2 3 1 (![({0, 1, 2} : Finset (ZMod 10)), ({3, 6, 9} : Finset (ZMod 10))]) := by
  rw [isStrongEDF_iff, ZMod.card 10, Fintype.card_fin]
  refine ⟨rfl, rfl, fun i ↦ by fin_cases i <;> decide, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  · intro i g hg
    fin_cases i <;> fin_cases g <;> first | exact absurd rfl hg | decide

/-- Negative witness: `{{0, 1, 2}, {0, 3, 6}}` in `ZMod 9` is not a classical SEDF because the
blocks share `0`. -/
theorem not_isStrongEDF_zmod_nine_witness :
    ¬ IsStrongEDF 9 2 3 1
      (![({0, 1, 2} : Finset (ZMod 9)), ({0, 3, 6} : Finset (ZMod 9))]) := by
  rintro ⟨_, _, _, hdisj, _⟩
  have h0 : (0 : ZMod 9) ∈ ({0, 1, 2} : Finset (ZMod 9)) := by decide
  have h1 : (0 : ZMod 9) ∈ ({0, 3, 6} : Finset (ZMod 9)) := by decide
  exact disjoint_left.mp (hdisj Fin.zero_ne_one) h0 h1

/-- Positive witness: `{{0, 1, 2}, {0, 3, 6}}` in `ZMod 9` is a non-disjoint `(9, 2, 3, 1)`-PSEDF
and hence a non-disjoint `(9, 2, 3, 1)`-SEDF. -/
theorem isNonDisjointPSEDF_zmod_nine_witness :
    IsNonDisjointPSEDF 9 2 3 1
      (![({0, 1, 2} : Finset (ZMod 9)), ({0, 3, 6} : Finset (ZMod 9))]) := by
  rw [isNonDisjointPSEDF_iff, ZMod.card 9, Fintype.card_fin]
  refine ⟨rfl, rfl, fun i ↦ by fin_cases i <;> decide, fun i j hij g ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (fin_cases g <;> decide)

/-- Positive GPSEDF witness: `({0..5}, {0,1,2,6,7,8}, {0,1,3,4,6,7,9,10})` in `ZMod 12` is a
non-disjoint `(12, 3; 6, 6, 8)`-GPSEDF. -/
theorem isNonDisjointGPSEDF_zmod_twelve_witness :
    IsNonDisjointGPSEDF 12 3 ![6, 6, 8]
      ![({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)),
        ({0, 1, 2, 6, 7, 8} : Finset (ZMod 12)),
        ({0, 1, 3, 4, 6, 7, 9, 10} : Finset (ZMod 12))] := by
  rw [isNonDisjointGPSEDF_iff, ZMod.card 12, Fintype.card_fin]
  refine ⟨rfl, rfl, fun i ↦ by fin_cases i <;> decide, fun i j hij g ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (fin_cases g <;> decide)

end Witnesses

end Finset
