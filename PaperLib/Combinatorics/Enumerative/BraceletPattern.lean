/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Order.Partition.Finpartition

/-!
# Dihedral Group Actions on Set Partitions and Bracelet Patterns

This module formalizes $k$-color bracelet patterns on $n$ cyclically ordered beads indexed by
`ZMod n`, modeled as dihedral group orbits of set partitions and equivalently as joint
dihedral-and-color-permutation orbits of surjective colorings. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Canonical dihedral action on `ZMod n`**: `Combinatorics.dihedralPermZMod n` maps
   `DihedralGroup.r i` to `Equiv.subRight i` (`fun x ↦ x - i`) and `DihedralGroup.sr j` to
   `Equiv.subLeft j` (`fun x ↦ j - x`), inducing the scoped action
   `Combinatorics.dihedralActionZMod n` and proving faithfulness for `3 ≤ n` (`n ≠ 1, 2`).
2. **Set partitions of `ZMod n` and $k$-color bracelet patterns**: dihedral transport
   `Combinatorics.mapFinpartition`, $k$-block partitions `Combinatorics.BlockPartition n k`,
   bracelet patterns `Combinatorics.BraceletPattern n k`, joint action on
   `Combinatorics.SurjectiveColoring n k`, the bijection
   `Combinatorics.braceletPatternEquivColoringOrbit`, and Burnside's formulas
   `Combinatorics.card_braceletPattern_mul_two_mul` and
   `Combinatorics.card_braceletPattern_mul_two_mul_mul_factorial`.
3. **Symmetry compatibility, general cardinalities, and benchmarks**:
   `Combinatorics.RespectsPartition`, `Combinatorics.HasExactPartition`,
   `Combinatorics.HasPattern`, general cardinality values (`k = 0`, `n < k`, `k = 1`, `k = n`),
   and small-`n` benchmarks.

## Main definitions

* `Combinatorics.dihedralPermZMod`, `Combinatorics.dihedralActionZMod`: canonical permutation
  representation and left `MulAction` of `DihedralGroup n` on `ZMod n`.
* `Combinatorics.mapFinpartition`, `Combinatorics.dihedralActionFinpartition`: dihedral transport
  of set partitions of `ZMod n`.
* `Combinatorics.BlockPartition`, `Combinatorics.BraceletPattern`: `k`-block set partitions of
  `ZMod n` and their `DihedralGroup n`-orbit quotient.
* `Combinatorics.SurjectiveColoring`, `Combinatorics.partitionOfColoring`,
  `Combinatorics.coloringOfBlockPartition`, `Combinatorics.braceletPatternEquivColoringOrbit`:
  surjective `k`-colorings under the joint `DihedralGroup n × Equiv.Perm (Fin k)` action and the
  canonical equivalence with `BraceletPattern n k`.
* `Combinatorics.RespectsPartition`, `Combinatorics.HasExactPartition`,
  `Combinatorics.HasPattern`: bead-tuple compatibility and exact realization of bracelet patterns.

## Main results

* `Combinatorics.dihedralPermZMod_injective_iff`, `Combinatorics.dihedralPermZMod_injective`:
  faithfulness of the dihedral action on `ZMod n` for `n ≠ 1, 2` (in particular `3 ≤ n`).
* `Combinatorics.card_braceletPattern_mul_two_mul`,
  `Combinatorics.card_braceletPattern_mul_two_mul_mul_factorial`: Burnside orbit-counting formulas
  for bracelet patterns via partitions and surjective colorings.
* `Combinatorics.HasExactPartition.unique`, `Combinatorics.HasExactPartition.card_parts_eq`,
  `Combinatorics.HasPattern.unique`, `Combinatorics.HasPattern.card_image_eq`,
  `Combinatorics.hasPattern_iff_equiv_coloringOrbit`: uniqueness, image cardinality, and
  coloring-orbit characterization of realized bracelet patterns.
* `Combinatorics.card_braceletPattern_zero_of_pos`,
  `Combinatorics.card_braceletPattern_eq_zero_of_lt`, `Combinatorics.card_braceletPattern_one`,
  `Combinatorics.card_braceletPattern_self`, `Combinatorics.card_braceletPattern_two_two`,
  `Combinatorics.card_braceletPattern_three_two`, `Combinatorics.card_braceletPattern_four_two`,
  `Combinatorics.card_braceletPattern_four_three`: general boundary cardinalities and
  small-parameter benchmarks.

## References

* G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische Verbindungen*,
  Acta Math. **68** (1937), 145–254, doi:10.1007/bf02546665.
* M. A. Harrison and R. G. High, *On the cycle index of a product of permutation groups*,
  J. Combinatorial Theory **4** (1968), no. 3, 277–299, doi:10.1016/s0021-9800(68)80008-0.
* G. Pólya and R. C. Read, *Combinatorial Enumeration of Groups, Graphs, and Chemical Compounds*,
  Springer, New York, 1987, doi:10.1007/978-1-4612-4664-0.
* J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, 2nd ed., Cambridge University
  Press, Cambridge, 2001, doi:10.1017/cbo9780511987045.
* Johnna Farnham, Thomas C. Hull, Aubrey Rumbolt, *Rigid folding equations of degree-6 origami
  vertices*, arXiv:2108.12483 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### 1. Canonical dihedral action on `ZMod n` -/

/-- The canonical group homomorphism `DihedralGroup n →* Equiv.Perm (ZMod n)` sending
`DihedralGroup.r i` to `Equiv.subRight i` (`fun x ↦ x - i`) and `DihedralGroup.sr j` to
`Equiv.subLeft j` (`fun x ↦ j - x`). -/
@[expose] def dihedralPermZMod (n : ℕ) : DihedralGroup n →* Equiv.Perm (ZMod n) where
  toFun
    | .r i => Equiv.subRight i
    | .sr j => Equiv.subLeft j
  map_one' := by ext x; change x - 0 = x; simp
  map_mul' g h := by
    rcases g with i | i <;> rcases h with j | j <;> ext x <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, Equiv.Perm.mul_apply, Equiv.subRight_apply,
        Equiv.subLeft_apply] <;> ring

/-- Definitional unfolding of `Combinatorics.dihedralPermZMod`. -/
theorem dihedralPermZMod_def (n : ℕ) (g : DihedralGroup n) :
    dihedralPermZMod n g = match g with
      | .r i => Equiv.subRight i
      | .sr j => Equiv.subLeft j := by cases g <;> rfl

/-- Evaluation of `Combinatorics.dihedralPermZMod` on a rotation `DihedralGroup.r i`. -/
@[simp]
theorem dihedralPermZMod_r (n : ℕ) (i : ZMod n) :
    dihedralPermZMod n (DihedralGroup.r i) = Equiv.subRight i := rfl

/-- Evaluation of `Combinatorics.dihedralPermZMod` on a reflection `DihedralGroup.sr j`. -/
@[simp]
theorem dihedralPermZMod_sr (n : ℕ) (j : ZMod n) :
    dihedralPermZMod n (DihedralGroup.sr j) = Equiv.subLeft j := rfl

/-- Canonical left `MulAction` of `DihedralGroup n` on `ZMod n` induced by `dihedralPermZMod n`. -/
scoped instance dihedralActionZMod (n : ℕ) : MulAction (DihedralGroup n) (ZMod n) :=
  MulAction.compHom (ZMod n) (dihedralPermZMod n)

/-- Definitional unfolding of the scoped dihedral scalar multiplication on `ZMod n`. -/
theorem dihedralActionZMod_smul_def (n : ℕ) (g : DihedralGroup n) (x : ZMod n) :
    g • x = dihedralPermZMod n g x := rfl

/-- Rotation action on `ZMod n`: `DihedralGroup.r i • x = x - i`. -/
@[simp]
theorem dihedralActionZMod_r_smul (n : ℕ) (i x : ZMod n) :
    DihedralGroup.r i • x = x - i := rfl

/-- Reflection action on `ZMod n`: `DihedralGroup.sr j • x = j - x`. -/
@[simp]
theorem dihedralActionZMod_sr_smul (n : ℕ) (j x : ZMod n) :
    DihedralGroup.sr j • x = j - x := rfl

/-- `Combinatorics.dihedralPermZMod n` is injective if and only if `n ≠ 1` and `n ≠ 2`. -/
theorem dihedralPermZMod_injective_iff (n : ℕ) :
    Function.Injective (dihedralPermZMod n) ↔ n ≠ 1 ∧ n ≠ 2 := by
  constructor
  · intro hinj
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact nomatch hinj (show dihedralPermZMod 1 (DihedralGroup.r 0) =
        dihedralPermZMod 1 (DihedralGroup.sr 0) from Equiv.ext fun _ ↦ Subsingleton.elim _ _)
    · rintro rfl
      exact nomatch hinj (show dihedralPermZMod 2 (DihedralGroup.r 0) =
        dihedralPermZMod 2 (DihedralGroup.sr 0) from Equiv.ext fun x ↦ by fin_cases x <;> rfl)
  · rintro ⟨hn1, hn2⟩ g h hgh
    have h2 : (2 : ZMod n) ≠ 0 := fun hz ↦ by
      rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff, Nat.dvd_prime Nat.prime_two] at hz
      rcases hz with rfl | rfl <;> contradiction
    have hrot_ne_refl : ∀ i j : ZMod n,
        dihedralPermZMod n (DihedralGroup.r i) ≠ dihedralPermZMod n (DihedralGroup.sr j) := by
      intro i j heq
      have h0 := congrArg (· (0 : ZMod n)) heq
      have h1 := congrArg (· (1 : ZMod n)) heq
      simp only [dihedralPermZMod_r, dihedralPermZMod_sr, Equiv.subRight_apply,
        Equiv.subLeft_apply, zero_sub, sub_zero] at h0 h1
      exact h2 (by calc (2 : ZMod n) = (1 - i) - (j - 1) + (j + i) := by ring
        _ = 0 := by rw [h1, ← h0]; ring)
    rcases g with i | i <;> rcases h with j | j
    · have h0 := congrArg (· (0 : ZMod n)) hgh
      simp only [dihedralPermZMod_r, Equiv.subRight_apply, zero_sub, neg_inj] at h0
      rw [h0]
    · exact absurd hgh (hrot_ne_refl i j)
    · exact absurd hgh.symm (hrot_ne_refl j i)
    · have h0 := congrArg (· (0 : ZMod n)) hgh
      simp only [dihedralPermZMod_sr, Equiv.subLeft_apply, sub_zero] at h0
      rw [h0]

/-- For `3 ≤ n`, `Combinatorics.dihedralPermZMod n` is injective. -/
theorem dihedralPermZMod_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (dihedralPermZMod n) :=
  (dihedralPermZMod_injective_iff n).2 ⟨by omega, by omega⟩

/-! ### 2. Set partitions of `ZMod n` and `k`-color bracelet patterns -/

/-- Transport a partition of `Finset.univ : Finset (ZMod n)` along the dihedral permutation
`dihedralPermZMod n g`. -/
@[expose] def mapFinpartition {n : ℕ} [NeZero n] (g : DihedralGroup n)
    (P : Finpartition (Finset.univ : Finset (ZMod n))) :
    Finpartition (Finset.univ : Finset (ZMod n)) :=
  (P.map ⟨(dihedralPermZMod n g).finsetCongr, by intro a b; exact Finset.map_subset_map⟩).copy
    (Finset.map_univ_equiv (dihedralPermZMod n g))

/-- Definitional unfolding of `Combinatorics.mapFinpartition`. -/
theorem mapFinpartition_def {n : ℕ} [NeZero n] (g : DihedralGroup n)
    (P : Finpartition (Finset.univ : Finset (ZMod n))) :
    mapFinpartition g P =
      (P.map ⟨(dihedralPermZMod n g).finsetCongr, by intro a b; exact Finset.map_subset_map⟩).copy
        (Finset.map_univ_equiv (dihedralPermZMod n g)) := rfl

/-- The parts of `mapFinpartition g P` are the images of the parts of `P` under
`dihedralPermZMod n g`. -/
@[simp]
theorem parts_mapFinpartition {n : ℕ} [NeZero n] (g : DihedralGroup n)
    (P : Finpartition (Finset.univ : Finset (ZMod n))) :
    (mapFinpartition g P).parts =
      P.parts.map (Equiv.finsetCongr (dihedralPermZMod n g)).toEmbedding := by
  ext b; change b ∈ (P.map _).parts ↔ _; rw [Finpartition.parts_map]; rfl

/-- Block membership characterization for `mapFinpartition g P`. -/
theorem mem_parts_mapFinpartition_iff {n : ℕ} [NeZero n] (g : DihedralGroup n)
    (P : Finpartition (Finset.univ : Finset (ZMod n))) (b : Finset (ZMod n)) :
    b ∈ (mapFinpartition g P).parts ↔
      b.map (dihedralPermZMod n g⁻¹).toEmbedding ∈ P.parts := by
  rw [parts_mapFinpartition, Finset.mem_map_equiv]
  simp [Equiv.finsetCongr_symm, Equiv.Perm.inv_def]

/-- Elementwise part membership characterization for `mapFinpartition g P`. -/
@[simp]
theorem mem_part_mapFinpartition_iff {n : ℕ} [NeZero n] (g : DihedralGroup n)
    (P : Finpartition (Finset.univ : Finset (ZMod n))) (x y : ZMod n) :
    y ∈ (mapFinpartition g P).part x ↔
      (dihedralPermZMod n g)⁻¹ y ∈ P.part ((dihedralPermZMod n g)⁻¹ x) := by
  rw [Finpartition.mem_part_iff_exists, Finpartition.mem_part_iff_exists]
  constructor
  · rintro ⟨b, hb, hyb, hxb⟩
    rw [mem_parts_mapFinpartition_iff] at hb
    exact ⟨b.map (dihedralPermZMod n g⁻¹).toEmbedding, hb,
      Finset.mem_map.2 ⟨y, hyb, by simp⟩, Finset.mem_map.2 ⟨x, hxb, by simp⟩⟩
  · rintro ⟨c, hc, hyc, hxc⟩
    refine ⟨c.map (dihedralPermZMod n g).toEmbedding, ?_,
      Finset.mem_map.2 ⟨_, hyc, by simp⟩, Finset.mem_map.2 ⟨_, hxc, by simp⟩⟩
    rw [mem_parts_mapFinpartition_iff, Finset.map_map]
    have hemb : (dihedralPermZMod n g).toEmbedding.trans (dihedralPermZMod n g⁻¹).toEmbedding =
        Function.Embedding.refl _ := by ext z; simp
    simpa [hemb] using hc

/-- Dihedral transport preserves the number of blocks of a set partition of `ZMod n`. -/
theorem card_parts_mapFinpartition {n : ℕ} [NeZero n] (g : DihedralGroup n)
    (P : Finpartition (Finset.univ : Finset (ZMod n))) :
    (mapFinpartition g P).parts.card = P.parts.card := by
  rw [parts_mapFinpartition, Finset.card_map]

/-- Acting by `1 : DihedralGroup n` leaves every set partition of `ZMod n` unchanged. -/
@[simp]
theorem mapFinpartition_one {n : ℕ} [NeZero n]
    (P : Finpartition (Finset.univ : Finset (ZMod n))) :
    mapFinpartition (1 : DihedralGroup n) P = P := by
  ext b
  rw [mem_parts_mapFinpartition_iff, inv_one, map_one]
  change b.map (Equiv.refl (ZMod n)).toEmbedding ∈ P.parts ↔ b ∈ P.parts; simp

/-- Transport along a product `g * h` equals iterated transport by `h` then `g`. -/
theorem mapFinpartition_mul {n : ℕ} [NeZero n] (g h : DihedralGroup n)
    (P : Finpartition (Finset.univ : Finset (ZMod n))) :
    mapFinpartition (g * h) P = mapFinpartition g (mapFinpartition h P) := by
  ext b
  rw [mem_parts_mapFinpartition_iff, mem_parts_mapFinpartition_iff,
    mem_parts_mapFinpartition_iff, Finset.map_map]
  have hemb : (dihedralPermZMod n g⁻¹).toEmbedding.trans (dihedralPermZMod n h⁻¹).toEmbedding =
      (dihedralPermZMod n (g * h)⁻¹).toEmbedding := by ext x; simp [mul_inv_rev]
  rw [hemb]

/-- Iterated dihedral transport simplifies to transport along the group product. -/
@[simp]
theorem mapFinpartition_mapFinpartition {n : ℕ} [NeZero n] (g h : DihedralGroup n)
    (P : Finpartition (Finset.univ : Finset (ZMod n))) :
    mapFinpartition g (mapFinpartition h P) = mapFinpartition (g * h) P :=
  (mapFinpartition_mul g h P).symm

/-- Scoped `MulAction` of `DihedralGroup n` on `Finpartition (Finset.univ : Finset (ZMod n))`
via `mapFinpartition`. -/
scoped instance dihedralActionFinpartition (n : ℕ) [NeZero n] :
    MulAction (DihedralGroup n) (Finpartition (Finset.univ : Finset (ZMod n))) where
  smul := mapFinpartition
  one_smul := mapFinpartition_one
  mul_smul := mapFinpartition_mul

/-- Definitional unfolding of the scoped dihedral action on `Finpartition`. -/
theorem dihedralActionFinpartition_smul_def {n : ℕ} [NeZero n] (g : DihedralGroup n)
    (P : Finpartition (Finset.univ : Finset (ZMod n))) : g • P = mapFinpartition g P := rfl

/-- A set partition of `ZMod n` into exactly `k` nonempty blocks. -/
abbrev BlockPartition (n k : ℕ) [NeZero n] : Type :=
  {P : Finpartition (Finset.univ : Finset (ZMod n)) // P.parts.card = k}

/-- Scoped `MulAction` of `DihedralGroup n` on `k`-block partitions of `ZMod n`. -/
scoped instance instMulActionDihedralBlockPartition (n k : ℕ) [NeZero n] :
    MulAction (DihedralGroup n) (BlockPartition n k) where
  smul g P := ⟨mapFinpartition g P.val, (card_parts_mapFinpartition g P.val).trans P.property⟩
  one_smul P := Subtype.ext (mapFinpartition_one P.val)
  mul_smul g h P := Subtype.ext (mapFinpartition_mul g h P.val)

/-- Coercing `g • P` for `P : BlockPartition n k` yields `mapFinpartition g P.1`. -/
@[simp]
theorem coe_smul_blockPartition {n k : ℕ} [NeZero n] (g : DihedralGroup n)
    (P : BlockPartition n k) : (g • P).val = mapFinpartition g P.val := rfl

/-- A `k`-color bracelet pattern on `n` beads: a `DihedralGroup n`-orbit of `k`-block partitions
of `ZMod n`. -/
abbrev BraceletPattern (n k : ℕ) [NeZero n] : Type :=
  MulAction.orbitRel.Quotient (DihedralGroup n) (BlockPartition n k)

/-- Scoped decidability of the dihedral orbit relation on `BlockPartition n k`. -/
scoped instance instDecidableRelOrbitBlockPartition (n k : ℕ) [NeZero n] :
    DecidableRel (MulAction.orbitRel (DihedralGroup n) (BlockPartition n k)).r :=
  fun P Q ↦ decidable_of_iff (∃ g : DihedralGroup n, g • Q = P) MulAction.orbitRel_apply.symm

/-- A surjective `k`-coloring of the `n` cyclically ordered beads `ZMod n`. -/
abbrev SurjectiveColoring (n k : ℕ) : Type :=
  {f : ZMod n → Fin k // Function.Surjective f}

/-- Scoped left `MulAction` of `DihedralGroup n × Equiv.Perm (Fin k)` on
`SurjectiveColoring n k`, sending `(g, σ) • f` to `σ ∘ f ∘ (dihedralPermZMod n g)⁻¹`. -/
scoped instance instMulActionDihedralPermSurjectiveColoring (n k : ℕ) :
    MulAction (DihedralGroup n × Equiv.Perm (Fin k)) (SurjectiveColoring n k) where
  smul p f := ⟨fun x ↦ p.2 (f.val ((dihedralPermZMod n p.1)⁻¹ x)),
    p.2.surjective.comp (f.property.comp (dihedralPermZMod n p.1)⁻¹.surjective)⟩
  one_smul f := Subtype.ext <| funext fun x ↦ by
    change (1 : Equiv.Perm (Fin k)) (f.val ((dihedralPermZMod n 1)⁻¹ x)) = f.val x; simp
  mul_smul p q f := Subtype.ext <| funext fun x ↦ by
    change (p.2 * q.2) (f.val ((dihedralPermZMod n (p.1 * q.1))⁻¹ x)) =
      p.2 (q.2 (f.val ((dihedralPermZMod n q.1)⁻¹ ((dihedralPermZMod n p.1)⁻¹ x))))
    simp [mul_inv_rev]

/-- Pointwise evaluation of the joint action `(g, σ) • f` on `SurjectiveColoring n k`. -/
@[simp]
theorem surjectiveColoring_smul_apply {n k : ℕ} (g : DihedralGroup n) (σ : Equiv.Perm (Fin k))
    (f : SurjectiveColoring n k) (x : ZMod n) :
    ((g, σ) • f).val x = σ (f.val ((dihedralPermZMod n g)⁻¹ x)) := rfl

private lemma color_fiber_injective {n k : ℕ} [NeZero n] {f : ZMod n → Fin k}
    (hf : Function.Surjective f) :
    Function.Injective (fun c ↦ Finset.univ.filter fun x ↦ f x = c) := by
  intro c₁ c₂ h
  obtain ⟨x, rfl⟩ := hf c₁
  have hx : x ∈ (fun c ↦ Finset.univ.filter fun y ↦ f y = c) (f x) := by simp
  rw [h] at hx; exact (Finset.mem_filter.1 hx).2

private lemma finpartition_eq_of_mem_part_iff {n : ℕ} [NeZero n]
    {P Q : Finpartition (Finset.univ : Finset (ZMod n))}
    (h : ∀ x y : ZMod n, y ∈ P.part x ↔ y ∈ Q.part x) : P = Q := by
  ext b
  constructor
  · intro hb
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hb
    rw [(P.part_eq_of_mem hb hx).symm, Finset.ext fun y ↦ h x y]
    exact Q.part_mem.2 (Finset.mem_univ x)
  · intro hb
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hb
    rw [(Q.part_eq_of_mem hb hx).symm, Finset.ext fun y ↦ (h x y).symm]
    exact P.part_mem.2 (Finset.mem_univ x)

/-- The `k`-block partition of `ZMod n` induced by the fibers of a surjective coloring
`f : SurjectiveColoring n k`. -/
@[expose] def partitionOfColoring {n k : ℕ} [NeZero n] (f : SurjectiveColoring n k) :
    BlockPartition n k :=
  ⟨Finpartition.ofExistsUnique
      ((Finset.univ : Finset (Fin k)).image (fun c ↦ Finset.univ.filter fun x ↦ f.val x = c))
      (fun _ _ _ _ ↦ Finset.mem_univ _)
      (fun x _ ↦ ⟨Finset.univ.filter (fun y ↦ f.val y = f.val x),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp⟩,
        fun _ ⟨hb, hxb⟩ ↦ by
          obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxb
          rw [← hxb]⟩)
      (fun h ↦ by
        obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h
        obtain ⟨x, hx⟩ := f.property c
        have hx' : x ∈ Finset.univ.filter (fun y ↦ f.val y = c) := by simp [hx]
        rw [hc] at hx'; exact Finset.notMem_empty _ hx'),
    by
      change ((Finset.univ : Finset (Fin k)).image
        (fun c ↦ Finset.univ.filter fun x ↦ f.val x = c)).card = k
      rw [Finset.card_image_of_injective _ (color_fiber_injective f.property), Finset.card_fin]⟩

/-- The parts of `(partitionOfColoring f).1` are the color fibers `Finset.univ.filter (f · = c)`.
-/
theorem parts_partitionOfColoring {n k : ℕ} [NeZero n] (f : SurjectiveColoring n k) :
    (partitionOfColoring f).val.parts =
      (Finset.univ : Finset (Fin k)).image (fun c ↦ Finset.univ.filter fun x ↦ f.val x = c) := rfl

/-- Elementwise part membership characterization for `partitionOfColoring f`. -/
@[simp]
theorem mem_part_partitionOfColoring_iff {n k : ℕ} [NeZero n] (f : SurjectiveColoring n k)
    (x y : ZMod n) :
    y ∈ (partitionOfColoring f).val.part x ↔ f.val y = f.val x := by
  have hmem : Finset.univ.filter (fun z ↦ f.val z =
    f.val x) ∈ (partitionOfColoring f).val.parts := by
    rw [parts_partitionOfColoring]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [(partitionOfColoring f).val.part_eq_of_mem hmem (by simp)]; simp

/-- Acting on a surjective coloring by `(g, σ)` transforms its fiber partition by `g`. -/
@[simp]
theorem partitionOfColoring_smul {n k : ℕ} [NeZero n] (g : DihedralGroup n)
    (σ : Equiv.Perm (Fin k)) (f : SurjectiveColoring n k) :
    partitionOfColoring ((g, σ) • f) = g • partitionOfColoring f := by
  apply Subtype.ext; apply finpartition_eq_of_mem_part_iff; intro x y
  rw [coe_smul_blockPartition, mem_part_mapFinpartition_iff,
    mem_part_partitionOfColoring_iff, mem_part_partitionOfColoring_iff,
    surjectiveColoring_smul_apply, surjectiveColoring_smul_apply]
  exact σ.injective.eq_iff

/-- Choose a canonical surjective coloring attached to a `k`-block partition `P` by enumerating
its `k` blocks via `Fin k`. -/
@[expose] noncomputable def coloringOfBlockPartition {n k : ℕ} [NeZero n] (P : BlockPartition n k) :
    SurjectiveColoring n k :=
  let e : P.val.parts ≃ Fin k :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe P.val.parts).trans P.property)
  ⟨fun x ↦ e ⟨P.val.part x, P.val.part_mem.2 (Finset.mem_univ x)⟩, fun c ↦ by
    obtain ⟨x, hx⟩ := P.val.nonempty_of_mem_parts (e.symm c).property
    refine ⟨x, ?_⟩
    have hpart : (⟨P.val.part x, P.val.part_mem.2 (Finset.mem_univ x)⟩ : P.val.parts) = e.symm c :=
      Subtype.ext (P.val.part_eq_of_mem (e.symm c).property hx)
    change e ⟨P.val.part x, P.val.part_mem.2 (Finset.mem_univ x)⟩ = c
    rw [hpart, e.apply_symm_apply]⟩

private lemma coloringOfBlockPartition_smul_rel {n k : ℕ} [NeZero n] (g : DihedralGroup n)
    (P : BlockPartition n k) :
    (MulAction.orbitRel (DihedralGroup n × Equiv.Perm (Fin k)) (SurjectiveColoring n k)).r
      (coloringOfBlockPartition (g • P)) (coloringOfBlockPartition P) := by
  let eP : P.val.parts ≃ Fin k :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe P.val.parts).trans P.property)
  let egP : (g • P).val.parts ≃ Fin k :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe (g • P).val.parts).trans (g • P).property)
  let hpartEquiv : P.val.parts ≃ (g • P).val.parts :=
    { toFun := fun ⟨b, hb⟩ ↦ ⟨b.map (dihedralPermZMod n g).toEmbedding, by
        rw [coe_smul_blockPartition, parts_mapFinpartition, Finset.mem_map]; exact ⟨b, hb, rfl⟩⟩
      invFun := fun ⟨b, hb⟩ ↦ ⟨b.map (dihedralPermZMod n g⁻¹).toEmbedding, by
        rw [coe_smul_blockPartition, mem_parts_mapFinpartition_iff] at hb; exact hb⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| by simp [Finset.map_map]
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| by simp [Finset.map_map] }
  let σ : Equiv.Perm (Fin k) := eP.symm.trans (hpartEquiv.trans egP)
  refine ⟨(g, σ), Subtype.ext <| funext fun x ↦ ?_⟩
  rw [surjectiveColoring_smul_apply]
  change egP (hpartEquiv (eP.symm ((coloringOfBlockPartition P).val
    ((dihedralPermZMod n g)⁻¹ x)))) =
    (coloringOfBlockPartition (g • P)).val x
  have h1 : (coloringOfBlockPartition P).val ((dihedralPermZMod n g)⁻¹ x) =
      eP ⟨P.val.part ((dihedralPermZMod n g)⁻¹ x), P.val.part_mem.2 (Finset.mem_univ _)⟩ := rfl
  have h2 : (coloringOfBlockPartition (g • P)).val x =
      egP ⟨(g • P).val.part x, (g • P).val.part_mem.2 (Finset.mem_univ x)⟩ := rfl
  rw [h1, h2, eP.symm_apply_apply]
  congr 1; apply Subtype.ext; apply Eq.symm
  refine (g • P).val.part_eq_of_mem (hpartEquiv ⟨P.val.part ((dihedralPermZMod n g)⁻¹ x),
    P.val.part_mem.2 (Finset.mem_univ _)⟩).property ?_
  change x ∈ (P.val.part ((dihedralPermZMod n g)⁻¹ x)).map (dihedralPermZMod n g).toEmbedding
  exact Finset.mem_map.2 ⟨(dihedralPermZMod n g)⁻¹ x, P.val.mem_part (Finset.mem_univ _), by simp⟩

private lemma partitionOfColoring_coloringOfBlockPartition {n k : ℕ} [NeZero n]
    (P : BlockPartition n k) :
    partitionOfColoring (coloringOfBlockPartition P) = P := by
  let e : P.val.parts ≃ Fin k :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe P.val.parts).trans P.property)
  apply Subtype.ext; apply finpartition_eq_of_mem_part_iff; intro x y
  rw [mem_part_partitionOfColoring_iff]
  have hx : (coloringOfBlockPartition P).val x =
    e ⟨P.val.part x, P.val.part_mem.2 (Finset.mem_univ x)⟩ :=
    rfl
  have hy : (coloringOfBlockPartition P).val y =
    e ⟨P.val.part y, P.val.part_mem.2 (Finset.mem_univ y)⟩ :=
    rfl
  rw [hy, hx, e.apply_eq_iff_eq, Subtype.ext_iff]
  exact (P.val.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x)).symm

private lemma coloringOfBlockPartition_partitionOfColoring_rel {n k : ℕ} [NeZero n]
    (f : SurjectiveColoring n k) :
    (MulAction.orbitRel (DihedralGroup n × Equiv.Perm (Fin k)) (SurjectiveColoring n k)).r
      (coloringOfBlockPartition (partitionOfColoring f)) f := by
  let eP : (partitionOfColoring f).val.parts ≃ Fin k :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (partitionOfColoring f).property)
  let e : Fin k ≃ (partitionOfColoring f).val.parts :=
    { toFun := fun c ↦ ⟨Finset.univ.filter (fun x ↦ f.val x = c), by
        rw [parts_partitionOfColoring]; exact Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩
      invFun := fun b ↦ f.val ((partitionOfColoring f).val.nonempty_of_mem_parts b.property).choose
      left_inv := fun c ↦ by
        have hmem : Finset.univ.filter (fun x ↦ f.val x =
          c) ∈ (partitionOfColoring f).val.parts := by
          rw [parts_partitionOfColoring]; exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
        exact (Finset.mem_filter.1
          ((partitionOfColoring f).val.nonempty_of_mem_parts hmem).choose_spec).2
      right_inv := fun ⟨b, hb⟩ ↦ Subtype.ext <| by
        have hb' : b ∈ (partitionOfColoring f).val.parts := hb
        rw [parts_partitionOfColoring, Finset.mem_image] at hb'
        obtain ⟨c, -, hc⟩ := hb'
        have hx : ((partitionOfColoring f).val.nonempty_of_mem_parts hb).choose ∈
            Finset.univ.filter (fun x ↦ f.val x = c) :=
          hc ▸ ((partitionOfColoring f).val.nonempty_of_mem_parts hb).choose_spec
        have hfx : f.val ((partitionOfColoring f).val.nonempty_of_mem_parts hb).choose = c :=
          (Finset.mem_filter.1 hx).2
        change Finset.univ.filter (fun x ↦ f.val x = f.val _) = b
        rw [hfx, hc] }
  refine ⟨(1, e.trans eP), Subtype.ext <| funext fun x ↦ ?_⟩
  rw [surjectiveColoring_smul_apply, map_one, inv_one, Equiv.Perm.coe_one, id_eq]
  change eP (e (f.val x)) =
    eP ⟨(partitionOfColoring f).val.part x,
      (partitionOfColoring f).val.part_mem.2 (Finset.mem_univ x)⟩
  congr 1
  exact Subtype.ext ((partitionOfColoring f).val.part_eq_of_mem (e (f.val x)).property (by simp
    [e])).symm

/-- Canonical bijection between `k`-color bracelet patterns (`BraceletPattern n k`) and joint
`DihedralGroup n × Equiv.Perm (Fin k)` orbits of surjective `k`-colorings
(`SurjectiveColoring n k`). -/
@[expose] noncomputable def braceletPatternEquivColoringOrbit (n k : ℕ) [NeZero n] :
    BraceletPattern n k ≃
      MulAction.orbitRel.Quotient (DihedralGroup n × Equiv.Perm (Fin k))
        (SurjectiveColoring n k) where
  toFun p := Quotient.liftOn p (fun P ↦ ⟦coloringOfBlockPartition P⟧) fun _ Q hPQ ↦ by
    obtain ⟨g, rfl⟩ := hPQ; exact Quotient.sound (coloringOfBlockPartition_smul_rel g Q)
  invFun q := Quotient.liftOn q (fun f ↦ ⟦partitionOfColoring f⟧) fun _ h hfh ↦ by
    obtain ⟨⟨g, σ⟩, rfl⟩ := hfh; rw [partitionOfColoring_smul]; exact Quotient.sound ⟨g, rfl⟩
  left_inv p := Quotient.inductionOn p fun P ↦ by
    change ⟦partitionOfColoring (coloringOfBlockPartition P)⟧ = (⟦P⟧ : BraceletPattern n k)
    rw [partitionOfColoring_coloringOfBlockPartition]
  right_inv q := Quotient.inductionOn q fun f ↦ by
    change ⟦coloringOfBlockPartition (partitionOfColoring f)⟧ =
      (⟦f⟧ : MulAction.orbitRel.Quotient (DihedralGroup n × Equiv.Perm (Fin k))
        (SurjectiveColoring n k))
    exact Quotient.sound (coloringOfBlockPartition_partitionOfColoring_rel f)

/-- Forward evaluation of `braceletPatternEquivColoringOrbit` on a quotient class `⟦P⟧`. -/
@[simp]
theorem braceletPatternEquivColoringOrbit_mk {n k : ℕ} [NeZero n] (P : BlockPartition n k) :
    braceletPatternEquivColoringOrbit n k ⟦P⟧ = ⟦coloringOfBlockPartition P⟧ := rfl

/-- Inverse evaluation of `braceletPatternEquivColoringOrbit` on a coloring orbit `⟦f⟧`. -/
@[simp]
theorem braceletPatternEquivColoringOrbit_symm_mk {n k : ℕ} [NeZero n]
    (f : SurjectiveColoring n k) :
    (braceletPatternEquivColoringOrbit n k).symm ⟦f⟧ = ⟦partitionOfColoring f⟧ := rfl

/-- Burnside's orbit-counting formula for `k`-color bracelet patterns on `n` beads:
`Fintype.card (BraceletPattern n k) * (2 * n)` equals the sum of fixed-point counts over
`DihedralGroup n`. -/
theorem card_braceletPattern_mul_two_mul (n k : ℕ) [NeZero n] :
    Fintype.card (BraceletPattern n k) * (2 * n) =
      ∑ g : DihedralGroup n, Fintype.card (MulAction.fixedBy (BlockPartition n k) g) := by
  rw [← DihedralGroup.card (n := n)]
  exact (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (DihedralGroup n) (BlockPartition n k)).symm

/-- Scoped decidability of the joint dihedral-and-color-permutation orbit relation on
`SurjectiveColoring n k`. -/
scoped instance instDecidableRelOrbitSurjectiveColoring (n k : ℕ) [NeZero n] :
    DecidableRel
      (MulAction.orbitRel (DihedralGroup n × Equiv.Perm (Fin k)) (SurjectiveColoring n k)).r :=
  fun f h ↦ decidable_of_iff
    (∃ p : DihedralGroup n × Equiv.Perm (Fin k), p • h = f) MulAction.orbitRel_apply.symm

/-- Dual Burnside orbit-counting formula on `SurjectiveColoring n k`:
`Fintype.card (BraceletPattern n k) * (2 * n * k!)` equals the sum of fixed-point counts over
`DihedralGroup n × Equiv.Perm (Fin k)`. -/
theorem card_braceletPattern_mul_two_mul_mul_factorial (n k : ℕ) [NeZero n] :
    Fintype.card (BraceletPattern n k) * (2 * n * k.factorial) =
      ∑ p : DihedralGroup n × Equiv.Perm (Fin k),
        Fintype.card (MulAction.fixedBy (SurjectiveColoring n k) p) := by
  have hcard : Fintype.card (DihedralGroup n × Equiv.Perm (Fin k)) = 2 * n * k.factorial := by
    rw [Fintype.card_prod, DihedralGroup.card, Fintype.card_perm, Fintype.card_fin]
  rw [Fintype.card_congr (braceletPatternEquivColoringOrbit n k), ← hcard]
  exact (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (DihedralGroup n × Equiv.Perm (Fin k)) (SurjectiveColoring n k)).symm

/-! ### 3. Symmetry compatibility for bead tuples, general cardinalities, and benchmarks -/

/-- A bead tuple `v : ZMod n → α` respects a partition `P` if `v` is constant on every block of
`P`. -/
@[expose] def RespectsPartition {n : ℕ} [NeZero n] {α : Type*}
    (P : Finpartition (Finset.univ : Finset (ZMod n))) (v : ZMod n → α) : Prop :=
  ∀ b ∈ P.parts, ∀ x ∈ b, ∀ y ∈ b, v x = v y

/-- Definitional iff characterization of `Combinatorics.RespectsPartition`. -/
theorem respectsPartition_iff {n : ℕ} [NeZero n] {α : Type*}
    (P : Finpartition (Finset.univ : Finset (ZMod n))) (v : ZMod n → α) :
    RespectsPartition P v ↔ ∀ b ∈ P.parts, ∀ x ∈ b, ∀ y ∈ b, v x = v y := Iff.rfl

/-- Characterization of `RespectsPartition` in terms of `Finpartition.part`. -/
theorem respectsPartition_iff_part_eq {n : ℕ} [NeZero n] {α : Type*}
    (P : Finpartition (Finset.univ : Finset (ZMod n))) (v : ZMod n → α) :
    RespectsPartition P v ↔ ∀ x y : ZMod n, P.part x = P.part y → v x = v y := by
  constructor
  · intro h x y hxy
    exact h (P.part x) (P.part_mem.2 (Finset.mem_univ x)) x (P.mem_part (Finset.mem_univ x))
      y (hxy ▸ P.mem_part (Finset.mem_univ y))
  · intro h b hb x hx y hy; apply h; rw [P.part_eq_of_mem hb hx, P.part_eq_of_mem hb hy]

/-- Dihedral transport compatibility for `RespectsPartition`. -/
@[simp]
theorem respectsPartition_mapFinpartition_iff {n : ℕ} [NeZero n] {α : Type*}
    (g : DihedralGroup n) (P : Finpartition (Finset.univ : Finset (ZMod n))) (v : ZMod n → α) :
    RespectsPartition (mapFinpartition g P) v ↔ RespectsPartition P (v ∘ dihedralPermZMod n g) := by
  simp only [respectsPartition_iff, parts_mapFinpartition, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h b hb x hx y hy
    exact h (b.map (dihedralPermZMod n g).toEmbedding) ⟨b, hb, rfl⟩
      (dihedralPermZMod n g x) (Finset.mem_map_of_mem _ hx)
      (dihedralPermZMod n g y) (Finset.mem_map_of_mem _ hy)
  · rintro h b ⟨c, hc, rfl⟩ x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
    exact h c hc x' hx' y' hy'

/-- If `P` refines `Q` and `v` respects `Q`, then `v` respects `P`. -/
theorem RespectsPartition.of_le {n : ℕ} [NeZero n] {α : Type*}
    {P Q : Finpartition (Finset.univ : Finset (ZMod n))} {v : ZMod n → α}
    (hPQ : P ≤ Q) (hQ : RespectsPartition Q v) : RespectsPartition P v := by
  intro b hb x hx y hy
  obtain ⟨c, hc, hbc⟩ := hPQ hb; exact hQ c hc x (hbc hx) y (hbc hy)

/-- A bead tuple `v : ZMod n → α` has `P` as its exact level-set partition if two beads have
equal value under `v` if and only if they belong to a common block of `P`. -/
@[expose] def HasExactPartition {n : ℕ} [NeZero n] {α : Type*}
    (P : Finpartition (Finset.univ : Finset (ZMod n))) (v : ZMod n → α) : Prop :=
  ∀ x y : ZMod n, v x = v y ↔ ∃ b ∈ P.parts, x ∈ b ∧ y ∈ b

/-- Definitional iff characterization of `Combinatorics.HasExactPartition`. -/
theorem hasExactPartition_iff {n : ℕ} [NeZero n] {α : Type*}
    (P : Finpartition (Finset.univ : Finset (ZMod n))) (v : ZMod n → α) :
    HasExactPartition P v ↔ ∀ x y : ZMod n, v x = v y ↔ ∃ b ∈ P.parts, x ∈ b ∧ y ∈ b := Iff.rfl

/-- Characterization of `HasExactPartition` in terms of `Finpartition.part`. -/
theorem hasExactPartition_iff_part_eq {n : ℕ} [NeZero n] {α : Type*}
    (P : Finpartition (Finset.univ : Finset (ZMod n))) (v : ZMod n → α) :
    HasExactPartition P v ↔ ∀ x y : ZMod n, v x = v y ↔ P.part x = P.part y := by
  refine forall₂_congr fun x y ↦ Iff.trans Iff.rfl ?_
  rw [← Finpartition.mem_part_iff_exists,
    P.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ y)]

/-- Dihedral transport compatibility for `HasExactPartition`. -/
@[simp]
theorem hasExactPartition_mapFinpartition_iff {n : ℕ} [NeZero n] {α : Type*}
    (g : DihedralGroup n) (P : Finpartition (Finset.univ : Finset (ZMod n))) (v : ZMod n → α) :
    HasExactPartition (mapFinpartition g P) v ↔
      HasExactPartition P (v ∘ dihedralPermZMod n g) := by
  rw [hasExactPartition_iff, hasExactPartition_iff]
  constructor
  · intro h x y
    simp only [Function.comp_apply]
    rw [h (dihedralPermZMod n g x) (dihedralPermZMod n g y), ← Finpartition.mem_part_iff_exists,
      mem_part_mapFinpartition_iff, Finpartition.mem_part_iff_exists]
    simp
  · intro h x y
    have hxy := h ((dihedralPermZMod n g)⁻¹ x) ((dihedralPermZMod n g)⁻¹ y)
    simp only [Function.comp_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at hxy
    rw [hxy, ← Finpartition.mem_part_iff_exists, ← Finpartition.mem_part_iff_exists,
      mem_part_mapFinpartition_iff]
    simp [Equiv.Perm.inv_def]

/-- Every tuple with exact partition `P` respects `P`. -/
theorem HasExactPartition.respectsPartition {n : ℕ} [NeZero n] {α : Type*}
    {P : Finpartition (Finset.univ : Finset (ZMod n))} {v : ZMod n → α}
    (h : HasExactPartition P v) : RespectsPartition P v := fun b hb x hx y hy ↦
  (h x y).2 ⟨b, hb, hx, hy⟩

/-- The exact partition of a tuple `v : ZMod n → α`, if it exists, is unique. -/
theorem HasExactPartition.unique {n : ℕ} [NeZero n] {α : Type*}
    {P Q : Finpartition (Finset.univ : Finset (ZMod n))} {v : ZMod n → α}
    (hP : HasExactPartition P v) (hQ : HasExactPartition Q v) : P = Q := by
  refine finpartition_eq_of_mem_part_iff fun x y ↦ ?_
  rw [P.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
    Q.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
    ← (hasExactPartition_iff_part_eq P v).1 hP y x,
    ← (hasExactPartition_iff_part_eq Q v).1 hQ y x]

/-- If `P` is the exact partition of `v`, then the number of blocks of `P` equals the number of
distinct values attained by `v`. -/
theorem HasExactPartition.card_parts_eq {n : ℕ} [NeZero n] {α : Type*} [DecidableEq α]
    {P : Finpartition (Finset.univ : Finset (ZMod n))} {v : ZMod n → α}
    (h : HasExactPartition P v) : P.parts.card = (Finset.univ.image v).card := by
  classical
  let e : P.parts ≃ (Finset.univ.image v : Finset α) :=
    { toFun := fun b ↦ ⟨v (P.nonempty_of_mem_parts b.property).choose,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      invFun := fun y ↦ ⟨P.part (Finset.mem_image.1 y.property).choose,
        P.part_mem.2 (Finset.mem_univ _)⟩
      left_inv := fun b ↦ Subtype.ext <| by
        set x := (P.nonempty_of_mem_parts b.property).choose
        set y := (Finset.mem_image.1 (Finset.mem_image_of_mem v (Finset.mem_univ x))).choose
        have hy : v y = v x :=
          (Finset.mem_image.1 (Finset.mem_image_of_mem v (Finset.mem_univ x))).choose_spec.2
        obtain ⟨c, hc, hyc, hxc⟩ := (h y x).1 hy
        exact P.part_eq_of_mem b.property ((P.eq_of_mem_parts hc b.property hxc
          (P.nonempty_of_mem_parts b.property).choose_spec) ▸ hyc)
      right_inv := fun y ↦ Subtype.ext <| by
        set x' := (Finset.mem_image.1 y.property).choose
        have hb : P.part x' ∈ P.parts := P.part_mem.2 (Finset.mem_univ x')
        exact (h.respectsPartition (P.part x') hb _ (P.nonempty_of_mem_parts hb).choose_spec
          x' (P.mem_part (Finset.mem_univ x'))).trans
          (Finset.mem_image.1 y.property).choose_spec.2 }
  rw [← Fintype.card_coe P.parts, ← Fintype.card_coe (Finset.univ.image v)]
  exact Fintype.card_congr e

/-- A bead tuple `v : ZMod n → α` realizes the `k`-color bracelet pattern `p` if some partition
`P` in the dihedral orbit `p` is the exact level-set partition of `v`. -/
@[expose] def HasPattern {n k : ℕ} [NeZero n] {α : Type*}
    (p : BraceletPattern n k) (v : ZMod n → α) : Prop :=
  ∃ P ∈ p.orbit, HasExactPartition P.val v

/-- Characterization of `HasPattern` by quotient representatives. -/
theorem hasPattern_iff {n k : ℕ} [NeZero n] {α : Type*}
    (p : BraceletPattern n k) (v : ZMod n → α) :
    HasPattern p v ↔ ∃ P : BlockPartition n k, ⟦P⟧ = p ∧ HasExactPartition P.val v :=
  exists_congr fun _ ↦ and_congr_left fun _ ↦ MulAction.orbitRel.Quotient.mem_orbit

/-- Evaluating `HasPattern` on a quotient representative `⟦P⟧`. -/
@[simp]
theorem hasPattern_mk {n k : ℕ} [NeZero n] {α : Type*}
    (P : BlockPartition n k) (v : ZMod n → α) :
    HasPattern (⟦P⟧ : BraceletPattern n k) v ↔
      ∃ g : DihedralGroup n, HasExactPartition (mapFinpartition g P.val) v := by
  rw [hasPattern_iff]
  constructor
  · rintro ⟨Q, hQ, hQv⟩; obtain ⟨g, rfl⟩ := Quotient.exact hQ; exact ⟨g, hQv⟩
  · rintro ⟨g, hg⟩; exact ⟨g • P, Quotient.sound ⟨g, rfl⟩, hg⟩

/-- Evaluating `HasPattern ⟦P⟧ v` by acting on `v` instead of `P`. -/
theorem hasPattern_mk_iff_comp {n k : ℕ} [NeZero n] {α : Type*}
    (P : BlockPartition n k) (v : ZMod n → α) :
    HasPattern (⟦P⟧ : BraceletPattern n k) v ↔
      ∃ g : DihedralGroup n, HasExactPartition P.val (v ∘ dihedralPermZMod n g) := by
  simp [hasPattern_mk]

/-- Every tuple realizing a bracelet pattern `p` respects some partition in the orbit `p`. -/
theorem HasPattern.respectsPartition {n k : ℕ} [NeZero n] {α : Type*}
    {p : BraceletPattern n k} {v : ZMod n → α} (h : HasPattern p v) :
    ∃ P ∈ p.orbit, RespectsPartition P.val v := by
  obtain ⟨P, hP, hex⟩ := h; exact ⟨P, hP, hex.respectsPartition⟩

/-- A bead tuple `v : ZMod n → α` realizes at most one `k`-color bracelet pattern. -/
theorem HasPattern.unique {n k : ℕ} [NeZero n] {α : Type*}
    {p q : BraceletPattern n k} {v : ZMod n → α}
    (hp : HasPattern p v) (hq : HasPattern q v) : p = q := by
  obtain ⟨P, hP, hexP⟩ := (hasPattern_iff p v).1 hp
  obtain ⟨Q, hQ, hexQ⟩ := (hasPattern_iff q v).1 hq
  rw [← hP, ← hQ, Subtype.ext (hexP.unique hexQ)]

/-- If `v : ZMod n → α` realizes a `k`-color bracelet pattern, then `v` attains exactly `k`
distinct values. -/
theorem HasPattern.card_image_eq {n k : ℕ} [NeZero n] {α : Type*} [DecidableEq α]
    {p : BraceletPattern n k} {v : ZMod n → α} (h : HasPattern p v) :
    (Finset.univ.image v).card = k := by
  obtain ⟨P, -, hex⟩ := h; rw [← hex.card_parts_eq, P.property]

/-- Precomposing a bead tuple by a dihedral symmetry preserves its realized bracelet pattern. -/
@[simp]
theorem hasPattern_comp_dihedralPermZMod_iff {n k : ℕ} [NeZero n] {α : Type*}
    (p : BraceletPattern n k) (v : ZMod n → α) (g : DihedralGroup n) :
    HasPattern p (v ∘ dihedralPermZMod n g) ↔ HasPattern p v := by
  induction p using Quotient.inductionOn with
  | h P =>
    simp only [hasPattern_mk_iff_comp]
    constructor
    · rintro ⟨h, hh⟩; refine ⟨g * h, ?_⟩; convert hh using 1; ext x; simp [map_mul]
    · rintro ⟨h, hh⟩; refine ⟨g⁻¹ * h, ?_⟩; convert hh using 1; ext x; simp [map_mul]

/-- Characterization of when a bead tuple `v` has `(partitionOfColoring f).1` as its exact
partition. -/
theorem hasExactPartition_partitionOfColoring_iff {n k : ℕ} [NeZero n]
    (f : SurjectiveColoring n k) {α : Type*} (v : ZMod n → α) :
    HasExactPartition (partitionOfColoring f).val v ↔
      ∀ x y : ZMod n, v x = v y ↔ f.val x = f.val y := by
  simp only [hasExactPartition_iff, ← Finpartition.mem_part_iff_exists,
    mem_part_partitionOfColoring_iff]

/-- A surjective coloring `f` realizes a bracelet pattern `p` if and only if
`braceletPatternEquivColoringOrbit n k p = ⟦f⟧`. -/
theorem hasPattern_iff_equiv_coloringOrbit {n k : ℕ} [NeZero n]
    {p : BraceletPattern n k} {f : SurjectiveColoring n k} :
    HasPattern p f.val ↔ braceletPatternEquivColoringOrbit n k p = ⟦f⟧ := by
  have hex : HasExactPartition (partitionOfColoring f).val f.val :=
    (hasExactPartition_partitionOfColoring_iff f f.val).2 fun _ _ ↦ Iff.rfl
  constructor
  · intro hp
    obtain ⟨P, hPp, hP⟩ := (hasPattern_iff p f.val).1 hp
    rw [← hPp, Subtype.ext (hP.unique hex), ← Equiv.eq_symm_apply]; rfl
  · intro heq
    rw [← Equiv.eq_symm_apply, braceletPatternEquivColoringOrbit_symm_mk] at heq
    exact (hasPattern_iff p f.val).2 ⟨partitionOfColoring f, heq.symm, hex⟩

/-! #### General cardinality formulas -/

/-- For `n > 0`, there are no `0`-color bracelet patterns on `n` beads. -/
theorem card_braceletPattern_zero_of_pos (n : ℕ) [NeZero n] :
    Fintype.card (BraceletPattern n 0) = 0 := by
  have hempty : IsEmpty (BlockPartition n 0) := ⟨fun P ↦ by
    have hpos : 0 < P.val.parts.card :=
      Finset.card_pos.2 (P.val.parts_nonempty Finset.univ_nonempty.ne_empty)
    omega⟩
  have hq : IsEmpty (BraceletPattern n 0) := ⟨fun p ↦ Quotient.inductionOn p hempty.elim⟩
  exact Fintype.card_eq_zero

/-- When `n < k`, there are no `k`-color bracelet patterns on `n` beads. -/
theorem card_braceletPattern_eq_zero_of_lt {n k : ℕ} [NeZero n] (h : n < k) :
    Fintype.card (BraceletPattern n k) = 0 := by
  have hempty : IsEmpty (BlockPartition n k) := ⟨fun P ↦ by
    have hle := P.val.card_parts_le_card; rw [Finset.card_univ, ZMod.card n,
      P.property] at hle; omega⟩
  have hq : IsEmpty (BraceletPattern n k) := ⟨fun p ↦ Quotient.inductionOn p hempty.elim⟩
  exact Fintype.card_eq_zero

/-- For `n > 0`, there is a unique `1`-color bracelet pattern on `n` beads. -/
theorem card_braceletPattern_one (n : ℕ) [NeZero n] :
    Fintype.card (BraceletPattern n 1) = 1 := by
  let P₀ : BlockPartition n 1 := ⟨Finpartition.indiscrete Finset.univ_nonempty.ne_empty, by simp⟩
  let huniq : Unique (BlockPartition n 1) :=
    { default := P₀
      uniq := fun P ↦ Subtype.ext <| Finpartition.ext <| by
        obtain ⟨b, hb⟩ := Finset.card_eq_one.1 P.property
        have hsup := P.val.sup_parts; rw [hb, Finset.sup_singleton, id_eq] at hsup
        rw [hb, hsup]; rfl }
  have hq : Unique (BraceletPattern n 1) :=
    { default := ⟦P₀⟧
      uniq := fun p ↦ Quotient.inductionOn p fun P ↦ congrArg Quotient.mk'' (huniq.uniq P) }
  exact Fintype.card_unique

/-- For `n > 0`, there is a unique `n`-color bracelet pattern on `n` beads. -/
theorem card_braceletPattern_self (n : ℕ) [NeZero n] :
    Fintype.card (BraceletPattern n n) = 1 := by
  let P₀ : BlockPartition n n := ⟨⊥, by simp [ZMod.card n]⟩
  let huniq : Unique (BlockPartition n n) :=
    { default := P₀
      uniq := fun P ↦ Subtype.ext <| by
        have hsum : ∑ b ∈ P.val.parts, b.card = n := by
          simpa [ZMod.card n] using P.val.sum_card_parts
        have hge : ∀ b ∈ P.val.parts, 1 ≤ b.card := fun b hb ↦
          Finset.card_pos.2 (P.val.nonempty_of_mem_parts hb)
        have hcard1 : ∀ b ∈ P.val.parts, b.card = 1 := by
          by_contra hnot; push Not at hnot; obtain ⟨b₀, hb₀, hne1⟩ := hnot
          have hgt : 2 ≤ b₀.card := by have := hge b₀ hb₀; omega
          have hlt : P.val.parts.card < ∑ b ∈ P.val.parts, b.card := by
            calc P.val.parts.card = ∑ _ ∈ P.val.parts, 1 := by simp
              _ = 1 + ∑ b ∈ P.val.parts.erase b₀, 1 := (Finset.add_sum_erase _ _ hb₀).symm
              _ < b₀.card + ∑ b ∈ P.val.parts.erase b₀, b.card := Nat.add_lt_add_of_lt_of_le
                (by omega) (Finset.sum_le_sum fun b hb ↦ hge b (Finset.mem_of_mem_erase hb))
              _ = ∑ b ∈ P.val.parts, b.card := Finset.add_sum_erase _ _ hb₀
          omega
        ext b; rw [Finpartition.parts_bot, Finset.mem_map]
        constructor
        · intro hb; obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hcard1 b hb)
          exact ⟨a, Finset.mem_univ a, ha.symm⟩
        · rintro ⟨a, -, rfl⟩
          obtain ⟨c, hc, hac⟩ := P.val.exists_mem (Finset.mem_univ a)
          obtain ⟨a', ha'⟩ := Finset.card_eq_one.1 (hcard1 c hc)
          have hca : c = {a'} := ha'; rw [hca, Finset.mem_singleton] at hac; subst hac
          change {a} ∈ P.val.parts; rw [← hca]; exact hc }
  have hq : Unique (BraceletPattern n n) :=
    { default := ⟦P₀⟧
      uniq := fun p ↦ Quotient.inductionOn p fun P ↦ congrArg Quotient.mk'' (huniq.uniq P) }
  exact Fintype.card_unique

/-! #### Small-parameter benchmarks -/

/-- For `n = 2` and `k = 2`, there is `1` bracelet pattern. -/
theorem card_braceletPattern_two_two : Fintype.card (BraceletPattern 2 2) = 1 :=
  card_braceletPattern_self 2

private lemma zmod3_cases (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  revert z; decide

private lemma zmod4_cases (z : ZMod 4) : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
  revert z; decide

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

private def colThreeTwo : SurjectiveColoring 3 2 :=
  ⟨fun x ↦ if x = 0 then 0 else 1, fun c ↦ by
    fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨1, by decide⟩]⟩

private lemma zmod3_coloring_eq {k : ℕ} {f g : SurjectiveColoring 3 k}
    (h0 : f.val 0 = g.val 0) (h1 : f.val 1 = g.val 1) (h2 : f.val 2 = g.val 2) : f = g := by
  refine Subtype.ext <| funext fun z ↦ ?_
  rcases zmod3_cases z with rfl | rfl | rfl <;> assumption

/-- For `n = 3` and `k = 2`, there is `1` bracelet pattern. -/
theorem card_braceletPattern_three_two : Fintype.card (BraceletPattern 3 2) = 1 := by
  rw [Fintype.card_congr (braceletPatternEquivColoringOrbit 3 2)]
  have huniq : Unique
      (MulAction.orbitRel.Quotient (DihedralGroup 3 × Equiv.Perm (Fin 2))
        (SurjectiveColoring 3 2)) :=
    { default := ⟦colThreeTwo⟧
      uniq := fun q ↦ Quotient.inductionOn q fun f ↦ Quotient.sound <| by
        have hstep : ∀ g : SurjectiveColoring 3 2,
            g.val 0 = 0 → ∃ p : DihedralGroup 3 × Equiv.Perm (Fin 2), p • colThreeTwo = g := by
          intro g hg0; obtain ⟨y1, hy1⟩ := g.property 1
          rcases fin2_cases (g.val 1) with hg1 | hg1 <;> rcases fin2_cases (g.val 2) with hg2 | hg2
          · exfalso; rcases zmod3_cases y1 with rfl | rfl | rfl <;> simp_all
          · exact ⟨(DihedralGroup.r 1, Equiv.swap 0 1), zmod3_coloring_eq
              (by rw [hg0]; decide) (by rw [hg1]; decide) (by rw [hg2]; decide)⟩
          · exact ⟨(DihedralGroup.r 2, Equiv.swap 0 1), zmod3_coloring_eq
              (by rw [hg0]; decide) (by rw [hg1]; decide) (by rw [hg2]; decide)⟩
          · exact ⟨(1, 1), zmod3_coloring_eq
              (by rw [hg0]; decide) (by rw [hg1]; decide) (by rw [hg2]; decide)⟩
        let σ₀ : Equiv.Perm (Fin 2) := Equiv.swap (f.val 0) 0
        obtain ⟨p, hp⟩ := hstep (((1 : DihedralGroup 3), σ₀) • f) (by simp [σ₀])
        exact ⟨((1 : DihedralGroup 3), σ₀)⁻¹ * p, by
          change (((1 : DihedralGroup 3), σ₀)⁻¹ * p) • colThreeTwo = f
          rw [mul_smul, hp, inv_smul_smul]⟩ }
  exact Fintype.card_unique

private def colFourTwo : Fin 3 → SurjectiveColoring 4 2
  | 0 => ⟨fun x ↦ if x = 0 then 0 else 1, fun c ↦ by
      fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨1, by decide⟩]⟩
  | 1 => ⟨fun x ↦ if x = 0 ∨ x = 1 then 0 else 1, fun c ↦ by
      fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨2, by decide⟩]⟩
  | 2 => ⟨fun x ↦ if x = 0 ∨ x = 2 then 0 else 1, fun c ↦ by
      fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨1, by decide⟩]⟩

private lemma zmod4_coloring_eq {k : ℕ} {f g : SurjectiveColoring 4 k}
    (h0 : f.val 0 = g.val 0) (h1 : f.val 1 = g.val 1) (h2 : f.val 2 = g.val 2) (h3 : f.val 3 =
      g.val 3) :
    f = g := by
  refine Subtype.ext <| funext fun z ↦ ?_
  rcases zmod4_cases z with rfl | rfl | rfl | rfl <;> assumption

private lemma dihedralPermZMod_four_add_two (g : DihedralGroup 4) (x : ZMod 4) :
    dihedralPermZMod 4 g (x + 2) = dihedralPermZMod 4 g x + 2 := by
  rcases g with i | i <;>
    simp only [dihedralPermZMod_r, dihedralPermZMod_sr, Equiv.subRight_apply, Equiv.subLeft_apply]
  · ring
  · have h2 : (2 : ZMod 4) = -2 := by decide
    calc i - (x + 2) = i - x + -2 := by ring
      _ = i - x + 2 := by rw [← h2]

private lemma not_orbitRel_four_of_add_two {k : ℕ} {f g : SurjectiveColoring 4 k}
    (hf : f.val (0 + 2) = f.val 0) (hg : ∀ y : ZMod 4, g.val y ≠ g.val (y + 2)) :
    ¬ (MulAction.orbitRel (DihedralGroup 4 × Equiv.Perm (Fin k))
      (SurjectiveColoring 4 k)).r f g := by
  rintro ⟨⟨d, σ⟩, h⟩
  have h0 := congrArg (fun c : SurjectiveColoring 4 k ↦ c.val 0) h
  have h2 := congrArg (fun c : SurjectiveColoring 4 k ↦ c.val (0 + 2)) h
  simp only [surjectiveColoring_smul_apply] at h0 h2
  have hd2 : (dihedralPermZMod 4 d)⁻¹ (0 + 2) = (dihedralPermZMod 4 d)⁻¹ 0 + 2 := by
    rw [← map_inv]; exact dihedralPermZMod_four_add_two d⁻¹ 0
  have heq : g.val ((dihedralPermZMod 4 d)⁻¹ 0) = g.val ((dihedralPermZMod 4 d)⁻¹ 0 + 2) :=
    σ.injective (h0.trans (hf.symm.trans (h2.symm.trans (by rw [hd2]))))
  exact absurd heq (hg _)

private lemma colFourTwo_not_rel_zero (j : Fin 3) (hj : j ≠ 0) :
    ¬ (MulAction.orbitRel (DihedralGroup 4 × Equiv.Perm (Fin 2)) (SurjectiveColoring 4 2)).r
      (colFourTwo j) (colFourTwo 0) := by
  rintro ⟨⟨g, σ⟩, h⟩
  have hcard :
      (Finset.univ.filter fun x ↦ (colFourTwo 0).val x = σ⁻¹ ((colFourTwo j).val 0)).card =
        (Finset.univ.filter fun x ↦ (colFourTwo j).val x = (colFourTwo j).val 0).card := by
    refine Finset.card_bij (fun x _ ↦ dihedralPermZMod 4 g x) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter] at hx ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      have h0 := congrArg (fun f : SurjectiveColoring 4 2 ↦ f.val (dihedralPermZMod 4 g x)) h
      simp only [surjectiveColoring_smul_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at h0
      rw [← h0, hx.2]; simp
    · intro _ _ _ _ hxy; exact (dihedralPermZMod 4 g).injective hxy
    · intro y hy; rw [Finset.mem_filter] at hy
      refine ⟨(dihedralPermZMod 4 g)⁻¹ y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      have hy0 := congrArg (fun f : SurjectiveColoring 4 2 ↦ f.val y) h
      simp only [surjectiveColoring_smul_apply] at hy0
      rw [← hy.2, ← hy0]; simp
  have hne2 : ∀ c : Fin 2, (Finset.univ.filter fun x ↦ (colFourTwo 0).val x = c).card ≠ 2 := by
    intro c; fin_cases c <;> decide
  have hj3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have h2 : (Finset.univ.filter fun x ↦ (colFourTwo j).val x = (colFourTwo j).val 0).card = 2 := by
    rcases hj3 j with rfl | rfl | rfl
    · exact absurd rfl hj
    · decide
    · decide
  exact hne2 _ (hcard.trans h2)

private lemma colFourTwo_not_rel_12 :
    ¬ (MulAction.orbitRel (DihedralGroup 4 × Equiv.Perm (Fin 2)) (SurjectiveColoring 4 2)).r
      (colFourTwo 2) (colFourTwo 1) :=
  not_orbitRel_four_of_add_two (by decide) (by decide)

/-- For `n = 4` and `k = 2`, there are `3` bracelet patterns (`1112`, `1122`, and `1212`). -/
theorem card_braceletPattern_four_two : Fintype.card (BraceletPattern 4 2) = 3 := by
  rw [Fintype.card_congr (braceletPatternEquivColoringOrbit 4 2)]
  refine (Fintype.card_of_bijective (f := fun i : Fin 3 ↦ ⟦colFourTwo i⟧) ⟨?_, ?_⟩).symm.trans
    (Fintype.card_fin 3)
  · intro i j hij
    have hrel := Quotient.exact hij
    fin_cases i <;> fin_cases j <;> simp only at hrel ⊢
    · exact absurd (Setoid.symm' _ hrel) (colFourTwo_not_rel_zero 1 (by decide))
    · exact absurd (Setoid.symm' _ hrel) (colFourTwo_not_rel_zero 2 (by decide))
    · exact absurd hrel (colFourTwo_not_rel_zero 1 (by decide))
    · exact absurd (Setoid.symm' _ hrel) colFourTwo_not_rel_12
    · exact absurd hrel (colFourTwo_not_rel_zero 2 (by decide))
    · exact absurd hrel colFourTwo_not_rel_12
  · intro q
    induction q using Quotient.inductionOn with
    | h f =>
      have hstep : ∀ g : SurjectiveColoring 4 2,
          g.val 0 = 0 → ∃ i : Fin 3, ∃ p : DihedralGroup 4 × Equiv.Perm (Fin 2),
            p • colFourTwo i = g := by
        intro g hg0
        rcases fin2_cases (g.val 1) with h1 | h1 <;> rcases fin2_cases (g.val 2) with h2' | h2' <;>
            rcases fin2_cases (g.val 3) with h3 | h3
        · exfalso; obtain ⟨x, hx⟩ := g.property 1
          rcases zmod4_cases x with rfl | rfl | rfl | rfl <;> simp_all
        · exact ⟨0, (DihedralGroup.r 1, Equiv.swap 0 1), zmod4_coloring_eq
            (by rw [hg0]; decide) (by rw [h1]; decide) (by rw [h2']; decide) (by rw [h3]; decide)⟩
        · exact ⟨0, (DihedralGroup.r 2, Equiv.swap 0 1), zmod4_coloring_eq
            (by rw [hg0]; decide) (by rw [h1]; decide) (by rw [h2']; decide) (by rw [h3]; decide)⟩
        · exact ⟨1, (DihedralGroup.r 2, Equiv.swap 0 1), zmod4_coloring_eq
            (by rw [hg0]; decide) (by rw [h1]; decide) (by rw [h2']; decide) (by rw [h3]; decide)⟩
        · exact ⟨0, (DihedralGroup.r 3, Equiv.swap 0 1), zmod4_coloring_eq
            (by rw [hg0]; decide) (by rw [h1]; decide) (by rw [h2']; decide) (by rw [h3]; decide)⟩
        · exact ⟨2, (1, 1), zmod4_coloring_eq
            (by rw [hg0]; decide) (by rw [h1]; decide) (by rw [h2']; decide) (by rw [h3]; decide)⟩
        · exact ⟨1, (DihedralGroup.r 1, 1), zmod4_coloring_eq
            (by rw [hg0]; decide) (by rw [h1]; decide) (by rw [h2']; decide) (by rw [h3]; decide)⟩
        · exact ⟨0, (1, 1), zmod4_coloring_eq
            (by rw [hg0]; decide) (by rw [h1]; decide) (by rw [h2']; decide) (by rw [h3]; decide)⟩
      let σ₀ : Equiv.Perm (Fin 2) := Equiv.swap (f.val 0) 0
      obtain ⟨i, p, hp⟩ := hstep (((1 : DihedralGroup 4), σ₀) • f) (by simp [σ₀])
      exact ⟨i, Eq.symm <| Quotient.sound ⟨((1 : DihedralGroup 4), σ₀)⁻¹ * p, by
        change (((1 : DihedralGroup 4), σ₀)⁻¹ * p) • colFourTwo i = f
        rw [mul_smul, hp, inv_smul_smul]⟩⟩

private def colFourThree : Fin 2 → SurjectiveColoring 4 3
  | 0 => ⟨fun x ↦ if x = 0 ∨ x = 1 then 0 else if x = 2 then 1 else 2, fun c ↦ by
      fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨2, by decide⟩; exact ⟨3, by decide⟩]⟩
  | 1 => ⟨fun x ↦ if x = 0 ∨ x = 2 then 0 else if x = 1 then 1 else 2, fun c ↦ by
      fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨1, by decide⟩; exact ⟨3, by decide⟩]⟩

private lemma colFourThree_not_rel :
    ¬ (MulAction.orbitRel (DihedralGroup 4 × Equiv.Perm (Fin 3)) (SurjectiveColoring 4 3)).r
      (colFourThree 1) (colFourThree 0) :=
  not_orbitRel_four_of_add_two (by decide) (by decide)

private def tripleFun (a b c : Fin 3) : Fin 3 → Fin 3
  | 0 => a
  | 1 => b
  | 2 => c

private noncomputable def permOfTriple {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.Perm (Fin 3) :=
  Equiv.symm <| Equiv.ofBijective (tripleFun a b c)
    (Finite.injective_iff_bijective.1 fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp_all [tripleFun])

private lemma ne_of_image_triple_eq_univ {g : ZMod 4 → Fin 3} (hg : Function.Surjective g)
    {x₀ x₁ x₂ : ZMod 4} (himg : ∀ z : ZMod 4, g z = g x₀ ∨ g z = g x₁ ∨ g z = g x₂) :
    g x₀ ≠ g x₁ ∧ g x₀ ≠ g x₂ ∧ g x₁ ≠ g x₂ := by
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆ {g x₀, g x₁, g x₂} := by
    intro c _; obtain ⟨z, rfl⟩ := hg c; rcases himg z with h | h | h <;> simp [h]
  have hcard : 3 ≤ ({g x₀, g x₁, g x₂} : Finset (Fin 3)).card := by
    simpa using Finset.card_le_card hsub
  have hle2 : ∀ a b : Fin 3, ({a, b} : Finset (Fin 3)).card ≤ 2 := fun a b ↦
    (Finset.card_insert_le _ _).trans (by simp)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : ({g x₀, g x₁, g x₂} : Finset (Fin 3)) = {g x₁, g x₂} := by ext z; simp [h]
    rw [heq] at hcard; have := hle2 (g x₁) (g x₂); omega
  · have heq : ({g x₀, g x₁, g x₂} : Finset (Fin 3)) = {g x₁, g x₂} := by ext z; simp [h]
    rw [heq] at hcard; have := hle2 (g x₁) (g x₂); omega
  · have heq : ({g x₀, g x₁, g x₂} : Finset (Fin 3)) = {g x₀, g x₂} := by ext z; simp [h]
    rw [heq] at hcard; have := hle2 (g x₀) (g x₂); omega

/-- For `n = 4` and `k = 3`, there are `2` bracelet patterns (`1123` and `1213`). -/
theorem card_braceletPattern_four_three : Fintype.card (BraceletPattern 4 3) = 2 := by
  rw [Fintype.card_congr (braceletPatternEquivColoringOrbit 4 3)]
  refine (Fintype.card_of_bijective (f := fun i : Fin 2 ↦ ⟦colFourThree i⟧) ⟨?_, ?_⟩).symm.trans
    (Fintype.card_fin 2)
  · intro i j hij
    have hrel := Quotient.exact hij
    fin_cases i <;> fin_cases j <;> simp only at hrel ⊢
    · exact absurd (Setoid.symm' _ hrel) colFourThree_not_rel
    · exact absurd hrel colFourThree_not_rel
  · intro q
    induction q using Quotient.inductionOn with
    | h f =>
      -- Step 1: By pigeonhole, pick two distinct beads with the same color.
      have hnotinj : ¬ Function.Injective f.val := by
        intro hinj; have hle := Fintype.card_le_of_injective f.val hinj; simp at hle
      simp only [Function.Injective, not_forall] at hnotinj
      obtain ⟨x, y, hxy, hne⟩ := hnotinj
      -- Step 2: Any normalized coloring with `g 0 = g 1` or `g 0 = g 2` lies in a canonical orbit.
      have hrot : ∀ g : SurjectiveColoring 4 3,
          (g.val 0 = g.val 1) ∨ (g.val 0 = g.val 2) →
            ∃ i : Fin 2, ∃ p : DihedralGroup 4 × Equiv.Perm (Fin 3),
              p • colFourThree i = g := by
        intro g hg
        rcases hg with h01 | h02
        · obtain ⟨hab, hac, hbc⟩ := ne_of_image_triple_eq_univ g.property (x₀ := 0) (x₁ := 2) (x₂ :=
          3)
            fun z ↦ by rcases zmod4_cases z with rfl | rfl | rfl | rfl <;> simp [h01]
          let σ := (permOfTriple hab hac hbc)⁻¹
          have hσ : σ 0 = g.val 0 ∧ σ 1 = g.val 2 ∧ σ 2 = g.val 3 := ⟨rfl, rfl, rfl⟩
          refine ⟨0, (1, σ), zmod4_coloring_eq ?_ ?_ ?_ ?_⟩
          · simp [colFourThree, hσ.1]
          · rw [← h01]; simp [colFourThree, hσ.1]
          · have h20 : ¬ ((2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 1) := by decide
            simp [colFourThree, h20, hσ.2.1]
          · have h30 : ¬ ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 1) := by decide
            have h32 : (3 : ZMod 4) ≠ 2 := by decide
            simp [colFourThree, h30, h32, hσ.2.2]
        · obtain ⟨hab, hac, hbc⟩ := ne_of_image_triple_eq_univ g.property (x₀ := 0) (x₁ := 1) (x₂ :=
          3)
            fun z ↦ by rcases zmod4_cases z with rfl | rfl | rfl | rfl <;> simp [h02]
          let σ := (permOfTriple hab hac hbc)⁻¹
          have hσ : σ 0 = g.val 0 ∧ σ 1 = g.val 1 ∧ σ 2 = g.val 3 := ⟨rfl, rfl, rfl⟩
          refine ⟨1, (1, σ), zmod4_coloring_eq ?_ ?_ ?_ ?_⟩
          · simp [colFourThree, hσ.1]
          · have h10 : ¬ ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) := by decide
            simp [colFourThree, h10, hσ.2.1]
          · rw [← h02]; simp [colFourThree, hσ.1]
          · have h30 : ¬ ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) := by decide
            have h31 : (3 : ZMod 4) ≠ 1 := by decide
            simp [colFourThree, h30, h31, hσ.2.2]
      -- Step 3: Rotate the repeated-color pair `(x, y)` to `(0, 1)` or `(0, 2)`.
      have h4 : ∀ d : ZMod 4, d ≠ 0 → d = 1 ∨ d = 2 ∨ d = 3 := by decide
      have hfind : ∃ g0 : DihedralGroup 4,
          (((g0, (1 : Equiv.Perm (Fin 3))) • f).val 0 =
              ((g0, (1 : Equiv.Perm (Fin 3))) • f).val 1) ∨
            (((g0, (1 : Equiv.Perm (Fin 3))) • f).val 0 =
              ((g0, (1 : Equiv.Perm (Fin 3))) • f).val 2) := by
        rcases h4 (y - x) (sub_ne_zero.2 (Ne.symm hne)) with hd | hd | hd
        · exact ⟨DihedralGroup.r x, Or.inl (by simp [show 1 + x = y by rw [← hd]; ring, hxy])⟩
        · exact ⟨DihedralGroup.r x, Or.inr (by simp [show 2 + x = y by rw [← hd]; ring, hxy])⟩
        · have h1y : 1 + y = x := by
            calc 1 + y = x + (1 + (y - x)) := by ring
              _ = x + (1 + 3) := by rw [hd]
              _ = x := by rw [show (1 + 3 : ZMod 4) = 0 from rfl, add_zero]
          exact ⟨DihedralGroup.r y, Or.inl (by simp [h1y, hxy])⟩
      obtain ⟨g0, hg0⟩ := hfind
      obtain ⟨i, p, hp⟩ := hrot ((g0, (1 : Equiv.Perm (Fin 3))) • f) hg0
      exact ⟨i, Eq.symm <| Quotient.sound ⟨(g0, (1 : Equiv.Perm (Fin 3)))⁻¹ * p, by
        change ((g0, (1 : Equiv.Perm (Fin 3)))⁻¹ * p) • colFourThree i = f
        rw [mul_smul, hp, inv_smul_smul]⟩⟩

/-- Positive pattern-compatibility witness on `ZMod 4`: the rotated tuple `(10, 20, 20, 10)`
realizes the adjacent `2`-color bracelet pattern `(0, 0, 1, 1)`. -/
theorem exists_hasPattern_adjacent_four_two :
    HasPattern
      (⟦partitionOfColoring ⟨fun x : ZMod 4 ↦ if x = 0 ∨ x = 1 then 0 else 1, fun c ↦ by
        fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨2, by decide⟩]⟩⟧ : BraceletPattern 4 2)
      (fun x : ZMod 4 ↦ if x = 0 ∨ x = 3 then (10 : ℤ) else 20) := by
  rw [hasPattern_mk_iff_comp]
  refine ⟨DihedralGroup.r 3, ?_⟩
  rw [hasExactPartition_partitionOfColoring_iff]
  decide

/-- Negative pattern-compatibility witness on `ZMod 4`: the alternating tuple `(0, 1, 0, 1)` does
not realize the adjacent `2`-color bracelet pattern `(0, 0, 1, 1)`. -/
theorem not_hasPattern_alternating_adjacent_four_two :
    ¬ HasPattern
      (⟦partitionOfColoring ⟨fun x : ZMod 4 ↦ if x = 0 ∨ x = 1 then 0 else 1, fun c ↦ by
        fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨2, by decide⟩]⟩⟧ : BraceletPattern 4 2)
      (fun x : ZMod 4 ↦ if x = 0 ∨ x = 2 then (0 : Fin 2) else 1) := by
  intro hp
  let f2 : SurjectiveColoring 4 2 :=
    ⟨fun x : ZMod 4 ↦ if x = 0 ∨ x = 2 then (0 : Fin 2) else 1, fun c ↦ by
      fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨1, by decide⟩]⟩
  change HasPattern (⟦partitionOfColoring (colFourTwo 1)⟧ : BraceletPattern 4 2) f2.val at hp
  rw [hasPattern_iff_equiv_coloringOrbit,
    ← braceletPatternEquivColoringOrbit_symm_mk (colFourTwo 1), Equiv.apply_symm_apply] at hp
  exact colFourTwo_not_rel_12 (Setoid.symm' _ (Quotient.exact hp))

end Combinatorics
