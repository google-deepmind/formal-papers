module

public import PaperLib.Combinatorics.BlockDesign.AffineLines
public import PaperLib.Combinatorics.BlockDesign.DifferenceMatrix
public import PaperLib.Combinatorics.BlockDesign.GroupDivisible
public import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
public import PaperLib.LinearAlgebra.Projectivization.Spread
public import PaperLib.LinearAlgebra.Projectivization.Subspace

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric Group Divisible Designs from BIBD Partitions, Spreads, Affine Flats, and OAs

This module constructs the classical geometric families of group divisible designs (GDDs) via
incidence matrices `BlockDesign.incidenceMatrix` on genuine finite vector-space and projective-space
carriers:

1. **BIBD $(0, 1, k)$-partition GDDs**: removing all blocks contained in a single group from a
   $(v, k, 1)$-BIBD whose blocks meet every group of size $n \ge 2$ in $0$, $1$, or $k$ points
   produces a $\mathrm{GD}_{0, 1}(k, n; v)$ with replication number $(v - n) / (k - 1)$
   (`BlockDesign.isGroupDivisibleDesign_of_isBIBD_partition`,
   `BlockDesign.isGroupDivisibleDesign_of_isBIBD_two`).
2. **Projective point--line designs and spread GDDs**: projective lines
   `Projectivization.lineFinset` and `Projectivization.lines` of $\mathrm{PG}(n, q)$ form a
   $(v, q + 1, 1)$-BIBD (`Projectivization.isBIBD_lines`); partitioning $\mathrm{PG}(n, q)$ along
   a $t$-spread via Segre's theorem yields $\mathrm{GD}_{0, 1}(q + 1, g; v)$ whenever
   $(t + 1) \mid (n + 1)$ (`Projectivization.exists_isGroupDivisibleDesign_of_dvd`,
   `BlockDesign.exists_isGroupDivisibleDesign_pg_spread`).
3. **Affine parallel-class $t$-flat GDDs**: partitioning $\mathrm{AG}(n, q)$ into cosets of a
   $t$-subspace $U \le V$ ($1 \le t < n$) and discarding affine lines contained in cosets of $U$
   yields $\mathrm{GD}_{0, 1}(q, q^t; q^n)$ (`BlockDesign.isGroupDivisibleDesign_ag_parallel`,
   `BlockDesign.exists_isGroupDivisibleDesign_ag_parallel`).
4. **Finite-field orthogonal-array GDDs**: the affine-plus-infinity block family
   `BlockDesign.fieldOABlocks` yields $\mathrm{GD}_{0, 1}(q + 1, q; q(q + 1))$
   (`BlockDesign.isGroupDivisibleDesign_fieldOABlocks`,
   `BlockDesign.exists_isGroupDivisibleDesign_oa_of_isPrimePow`).
5. **Affine hyperplane parallel-class GDDs**: deleting the parallel class of hyperplanes determined
   by a nonzero linear functional $\varphi_0 \in V^*$ in $\mathrm{AG}(n, q)$ ($n \ge 2$) produces a
   group divisible design `BlockDesign.agHyperplanesNonParallel` with $m = q$ groups of size
   $q^{n - 1}$, block size $k = q^{n - 1}$, $\lambda_2 = \lambda_1 + 1 = (q^{n - 1} - 1)/(q - 1)$,
   and $q^2 \lambda_2$ blocks (`BlockDesign.isGroupDivisibleDesign_agHyperplanesNonParallel`,
   `BlockDesign.exists_isGroupDivisibleDesign_ag_hyperplane`).
6. **Concrete positive and negative witnesses**: $\mathrm{GD}_{0, 1}(4, 3; 12)$ over $\mathbb{Z}/3$,
   $\mathrm{GD}_{0, 1}(3, 3; 9)$ in $\mathrm{AG}(2, 3)$, and counterexamples where $(0, 1, k)$
   intersection or uniform group size fails.

## Main declarations

- `BlockDesign.isGroupDivisibleDesign_of_isBIBD_partition`,
  `BlockDesign.isGroupDivisibleDesign_of_isBIBD_two`: GDDs from $(0, 1, k)$-group partitions of
  $(v, k, 1)$-BIBDs.
- `Projectivization.lineFinset`, `Projectivization.lines`, `Projectivization.card_eq_geomSum`,
  `Projectivization.card_lineFinset`, `Projectivization.isBIBD_lines`,
  `Projectivization.exists_isGroupDivisibleDesign_of_dvd`,
  `BlockDesign.exists_isGroupDivisibleDesign_pg_spread`: $\mathrm{PG}(n, q)$ point--line BIBD and
  spread GDDs.
- `BlockDesign.isGroupDivisibleDesign_ag_parallel`,
  `BlockDesign.exists_isGroupDivisibleDesign_ag_parallel`: $\mathrm{AG}(n, q)$ $t$-flat
  parallel-class GDDs.
- `BlockDesign.fieldOABlocks`, `BlockDesign.isGroupDivisibleDesign_fieldOABlocks`,
  `BlockDesign.exists_isGroupDivisibleDesign_oa_of_isPrimePow`: finite-field orthogonal-array
  $\mathrm{GD}_{0, 1}(q + 1, q; q(q + 1))$.
- `BlockDesign.agHyperplanesNonParallel`,
  `BlockDesign.isGroupDivisibleDesign_agHyperplanesNonParallel`,
  `BlockDesign.exists_isGroupDivisibleDesign_ag_hyperplane`: $\mathrm{AG}(n, q)$ hyperplane
  parallel-class GDDs and geometric-sum parameter identities.

## References

* Shoko Chisaki, Ryoh Fuji-Hara, Nobuko Miyamoto, *GDD type Spanning Bipartite Block Designs*,
  arXiv:2308.16402 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matrix

/-! ### Section 1: BIBD `(0, 1, k)`-Partition GDDs -/

namespace BlockDesign

section BIBDPartition

private lemma card_filter_le_one_of_not_forall {V ι : Type*} [DecidableEq ι]
    {g : V → ι} {β : Finset V} {k : ℕ} (hβcard : β.card = k)
    (hinter : ∀ i : ι, (β.filter fun x ↦ g x = i).card = 0 ∨
      (β.filter fun x ↦ g x = i).card = 1 ∨ (β.filter fun x ↦ g x = i).card = k)
    (hnot : ¬ ∃ i : ι, ∀ x ∈ β, g x = i) (i : ι) :
    (β.filter fun x ↦ g x = i).card ≤ 1 := by
  rcases hinter i with h0 | h1 | hk
  · omega
  · omega
  · exfalso; apply hnot; refine ⟨i, fun x hx ↦ ?_⟩
    have hsub : β.filter (fun x ↦ g x = i) = β :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hk, hβcard])
    exact (Finset.mem_filter.mp (hsub.symm ▸ hx : x ∈ β.filter (fun x ↦ g x = i))).2

private lemma ne_group_of_mem_of_mem_of_ne {V ι : Type*} [DecidableEq ι]
    {g : V → ι} {β : Finset V} {k : ℕ} (hβcard : β.card = k)
    (hinter : ∀ i : ι, (β.filter fun x ↦ g x = i).card = 0 ∨
      (β.filter fun x ↦ g x = i).card = 1 ∨ (β.filter fun x ↦ g x = i).card = k)
    (hnot : ¬ ∃ i : ι, ∀ x ∈ β, g x = i) {x y : V} (hx : x ∈ β) (hy : y ∈ β) (hxy : x ≠ y) :
    g x ≠ g y := by
  classical
  intro hg
  have hle := card_filter_le_one_of_not_forall hβcard hinter hnot (g x)
  have hsub : {x, y} ⊆ β.filter (fun z ↦ g z = g x) := fun z hz ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hx, rfl⟩
    · exact Finset.mem_filter.mpr ⟨hy, hg.symm⟩
  have h2 : 2 ≤ (β.filter fun z ↦ g z = g x).card :=
    (Finset.card_pair hxy).symm.trans_le (Finset.card_le_card hsub)
  omega

private lemma exists_finiteField_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = q := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  exact ⟨F, inferInstance, inferInstance, inferInstance, hcardF⟩

private lemma isGroupDivisibleDesign_of_finset_eq {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {g : V → ι} {B₁ : Finset (Finset V)} {r k lam₁ lam₂ m n : ℕ}
    (h : IsGroupDivisibleDesign g (BlockDesign.incidenceMatrix (fun b : B₁ ↦ b.val))ᵀ
      r k lam₁ lam₂ m n)
    (B₂ : Finset (Finset V)) (hB : B₁ = B₂) :
    IsGroupDivisibleDesign g (BlockDesign.incidenceMatrix (fun b : B₂ ↦ b.val))ᵀ
      r k lam₁ lam₂ m n := by
  subst hB; exact h

/-- Removing all blocks contained in a single group from a `(v, k, 1)`-BIBD whose blocks meet
every group of size `n ≥ 2` in `0`, `1`, or `k` points yields a `GD_{0, 1}(k, n; v)` with
`k - 1 ∣ v - n` and replication number `(v - n) / (k - 1)`. -/
theorem isGroupDivisibleDesign_of_isBIBD_partition {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {B : Finset (Finset V)} {g : V → ι} {v k m n : ℕ}
    (hB : B.IsBIBD v k 1) (hk : 2 ≤ k) (hm : Fintype.card ι = m) (hn : 2 ≤ n)
    (hfib : ∀ i : ι, (Finset.univ.filter fun x : V ↦ g x = i).card = n)
    (hinter : ∀ β ∈ B, ∀ i : ι, (β.filter fun x ↦ g x = i).card = 0 ∨
      (β.filter fun x ↦ g x = i).card = 1 ∨ (β.filter fun x ↦ g x = i).card = k) :
    let B' := B.filter fun β ↦ ¬ ∃ i : ι, ∀ x ∈ β, g x = i
    (k - 1 ∣ v - n) ∧
      IsGroupDivisibleDesign g (BlockDesign.incidenceMatrix (fun b : B' ↦ b.val))ᵀ
        ((v - n) / (k - 1)) k 0 1 m n := by
  intro B'
  have hmemB' : ∀ β : Finset V, β ∈ B' → β ∈ B ∧ ¬ ∃ i : ι, ∀ x ∈ β, g x = i := fun β hβ ↦
    Finset.mem_filter.mp hβ
  have hmkB' : ∀ β : Finset V, β ∈ B → (¬ ∃ i : ι, ∀ x ∈ β, g x = i) → β ∈ B' :=
    fun β hβ hnot ↦ Finset.mem_filter.mpr ⟨hβ, hnot⟩
  classical
  have hdeg_mul : ∀ x : V, (B'.filter (x ∈ ·)).card * (k - 1) = v - n := by
    intro x
    let Sx : Finset V := Finset.univ.filter (fun y : V ↦ g y ≠ g x)
    have hSx_card : Sx.card = v - n := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun y : V ↦ g y = g x)
      rw [Finset.card_univ, hB.card_ground, hfib (g x)] at hsplit
      change n + Sx.card = v at hsplit; omega
    have hbiUnion : Sx = (B'.filter (x ∈ ·)).biUnion (fun β ↦ β.erase x) := by
      ext y; rw [Finset.mem_filter, Finset.mem_biUnion]; constructor
      · rintro ⟨_, hy⟩
        have hxy : x ≠ y := fun heq ↦ hy (congrArg g heq.symm)
        obtain ⟨β, hβmem⟩ := Finset.card_pos.mp (hB.card_filter_pair_eq hxy ▸ Nat.one_pos)
        rw [Finset.mem_filter] at hβmem
        have hβB' : β ∈ B' := hmkB' β hβmem.1 fun ⟨i, hi⟩ ↦
          hy ((hi y hβmem.2.2).trans (hi x hβmem.2.1).symm)
        exact ⟨β, Finset.mem_filter.mpr ⟨hβB', hβmem.2.1⟩,
          Finset.mem_erase.mpr ⟨hxy.symm, hβmem.2.2⟩⟩
      · rintro ⟨β, hβmem, hyβ⟩
        rw [Finset.mem_filter] at hβmem; rw [Finset.mem_erase] at hyβ
        have hβ := hmemB' β hβmem.1
        exact ⟨Finset.mem_univ _, ne_group_of_mem_of_mem_of_ne (hB.card_block hβ.1)
          (hinter β hβ.1) hβ.2 hyβ.2 hβmem.2 hyβ.1⟩
    have hdisj : ((B'.filter (x ∈ ·)) : Set (Finset V)).PairwiseDisjoint (fun β ↦ β.erase x) := by
      intro β₁ hβ₁ β₂ hβ₂ hne
      rw [Finset.coe_filter, Set.mem_ofPred_eq] at hβ₁ hβ₂
      rw [Function.onFun, Finset.disjoint_left]; intro y hy₁ hy₂; rw [Finset.mem_erase] at hy₁ hy₂
      have hpair := hB.card_filter_pair_eq hy₁.1.symm
      exact hne (Finset.card_le_one.mp hpair.le β₁
        (Finset.mem_filter.mpr ⟨(hmemB' β₁ hβ₁.1).1, hβ₁.2, hy₁.2⟩) β₂
        (Finset.mem_filter.mpr ⟨(hmemB' β₂ hβ₂.1).1, hβ₂.2, hy₂.2⟩))
    have hcard_er : ∀ β ∈ B'.filter (x ∈ ·), (β.erase x).card = k - 1 := fun β hβ ↦ by
      rw [Finset.mem_filter] at hβ
      rw [Finset.card_erase_of_mem hβ.2, hB.card_block (hmemB' β hβ.1).1]
    rw [hbiUnion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_er, Finset.sum_const,
      smul_eq_mul] at hSx_card
    exact hSx_card
  have hdvd : k - 1 ∣ v - n := by
    by_cases hneV : Nonempty V
    · obtain ⟨x₀⟩ := hneV
      exact ⟨(B'.filter (x₀ ∈ ·)).card, (hdeg_mul x₀).symm.trans (mul_comm _ _)⟩
    · have hv0 : v = 0 := by
        rw [← hB.card_ground, Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hneV)]
      simp [hv0]
  refine ⟨hdvd,
    { isZeroOne := (isZeroOneMatrix_incidenceMatrix _).transpose
      card_groups := hm, two_le_n := hn, card_fiber := hfib
      row_sum := fun x ↦ ?_, col_sum := fun b ↦ ?_
      same_group_pair := fun x y hxy hg ↦ ?_, diff_group_pair := fun x y hg ↦ ?_ }⟩
  · have hsum : ∑ j : B', (incidenceMatrix fun b : B' ↦ b.val)ᵀ x j =
        ((B'.filter (x ∈ ·)).card : ℝ) := by
      calc ∑ j : B', (incidenceMatrix fun b : B' ↦ b.val)ᵀ x j
          = ∑ j : B', if x ∈ j.val then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun j _ ↦ BlockIncidence.incidenceMatrix_apply ℝ _ j x
        _ = ((Finset.univ.filter fun j : B' ↦ x ∈ j.val).card : ℝ) := by rw [Finset.sum_boole]
        _ = ((B'.filter (x ∈ ·)).card : ℝ) := by
              congr 1
              refine Finset.card_bij (fun b _ ↦ b.val) (fun b hb ↦ ?_)
                  (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun β hβ ↦ ?_)
              · rw [Finset.mem_filter]; exact ⟨b.property, (Finset.mem_filter.mp hb).2⟩
              · rw [Finset.mem_filter] at hβ
                exact ⟨⟨β, hβ.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ.2⟩, rfl⟩
    rw [hsum, ← hdeg_mul x, Nat.mul_div_cancel _ (by omega)]
  · have hcol := BlockIncidence.sum_incidenceMatrix_row ℝ (fun b : B' ↦ b.val) b
    change ∑ x : V, BlockIncidence.incidenceMatrix ℝ (fun b : B' ↦ b.val) b x = (k : ℝ)
    rw [hcol, hB.card_block (hmemB' b.val b.property).1]
  · have hmul : ((incidenceMatrix fun b : B' ↦ b.val)ᵀ *
        (incidenceMatrix fun b : B' ↦ b.val)ᵀᵀ) x y = 0 := by
      rw [Matrix.transpose_transpose, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hx : x ∈ b.val
      · by_cases hy : y ∈ b.val
        · exfalso; have hb := hmemB' b.val b.property
          exact ne_group_of_mem_of_mem_of_ne (hB.card_block hb.1) (hinter b.val hb.1)
            hb.2 hx hy hxy hg
        · simp [hy]
      · simp [hx]
    simpa using hmul
  · have hxy : x ≠ y := fun h ↦ hg (congrArg g h)
    have hpair := hB.card_filter_pair_eq hxy
    have hsub : (Finset.univ.filter fun b : B' ↦ x ∈ b.val ∧ y ∈ b.val).card =
        (B.filter (fun β ↦ x ∈ β ∧ y ∈ β)).card := by
      refine Finset.card_bij (fun b _ ↦ b.val) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun β hβ ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨(hmemB' b.val b.property).1, (Finset.mem_filter.mp hb).2⟩
      · rw [Finset.mem_filter] at hβ
        have hβB' : β ∈ B' := hmkB' β hβ.1 fun ⟨i, hi⟩ ↦
          hg ((hi x hβ.2.1).trans (hi y hβ.2.2).symm)
        exact ⟨⟨β, hβB'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ.2⟩, rfl⟩
    have hterm := transpose_mul_incidenceMatrix_apply (fun b : B' ↦ b.val) x y
    rw [hsub, hpair] at hterm; simpa using hterm

/-- Every `(v, 2, 1)`-BIBD automatically satisfies the `(0, 1, 2)` group intersection condition
for any uniform partition `g : V → ι` into `m` groups of size `n ≥ 2`, yielding a
`GD_{0, 1}(2, n; v)`. -/
theorem isGroupDivisibleDesign_of_isBIBD_two {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {B : Finset (Finset V)} {g : V → ι} {v m n : ℕ}
    (hB : B.IsBIBD v 2 1) (hm : Fintype.card ι = m) (hn : 2 ≤ n)
    (hfib : ∀ i : ι, (Finset.univ.filter fun x : V ↦ g x = i).card = n) :
    let B' := B.filter fun β ↦ ¬ ∃ i : ι, ∀ x ∈ β, g x = i
    IsGroupDivisibleDesign g (BlockDesign.incidenceMatrix (fun b : B' ↦ b.val))ᵀ
      (v - n) 2 0 1 m n := by
  have hinter : ∀ β ∈ B, ∀ i : ι, (β.filter fun x ↦ g x = i).card = 0 ∨
      (β.filter fun x ↦ g x = i).card = 1 ∨ (β.filter fun x ↦ g x = i).card = 2 := by
    intro β hβ i
    have hle : (β.filter fun x ↦ g x = i).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans (hB.card_block hβ).le
    omega
  simpa using (isGroupDivisibleDesign_of_isBIBD_partition hB (by decide) hm hn hfib hinter).2

end BIBDPartition

end BlockDesign

/-! ### Section 2: `PG(n, q)` Point--Line BIBD and Spread GDDs -/

namespace Projectivization

section ProjectiveLines

/-- The finite set of projective points lying on `joinLine p q` in `ℙ F V`. -/
noncomputable def lineFinset (F : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype (ℙ F V)] (p q : ℙ F V) : Finset (ℙ F V) := by
  classical
  exact Finset.univ.filter (· ∈ joinLine p q)

/-- Definitional unfolding of `Projectivization.lineFinset`. -/
lemma lineFinset_def (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype (ℙ F V)] (p q : ℙ F V) :
    lineFinset F p q = (by classical exact Finset.univ.filter (· ∈ joinLine p q)) :=
  rfl

/-- A point `x : ℙ F V` belongs to `Projectivization.lineFinset F p q` iff `x ∈ joinLine p q`. -/
@[simp, grind =]
lemma mem_lineFinset_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype (ℙ F V)] {p q x : ℙ F V} :
    x ∈ lineFinset F p q ↔ x ∈ joinLine p q := by
  classical
  simp [lineFinset_def]

/-- `Projectivization.lineFinset F p q` is symmetric in `p` and `q`. -/
lemma lineFinset_comm (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype (ℙ F V)] (p q : ℙ F V) :
    lineFinset F p q = lineFinset F q p := by
  ext x; simp [joinLine_comm]

/-- The left endpoint `p` belongs to `Projectivization.lineFinset F p q`. -/
lemma mem_lineFinset_left (F : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype (ℙ F V)] (p q : ℙ F V) : p ∈ lineFinset F p q :=
  mem_lineFinset_iff.mpr (mem_joinLine_left p q)

/-- The right endpoint `q` belongs to `Projectivization.lineFinset F p q`. -/
lemma mem_lineFinset_right (F : Type*) {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype (ℙ F V)] (p q : ℙ F V) : q ∈ lineFinset F p q :=
  mem_lineFinset_iff.mpr (mem_joinLine_right p q)

/-- Any two distinct points `x ≠ y` on `joinLine p q` span the same line `joinLine p q`. -/
theorem joinLine_eq_of_mem_of_mem_of_ne {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {p q x y : ℙ F V} (hx : x ∈ joinLine p q) (hy : y ∈ joinLine p q)
    (hxy : x ≠ y) : joinLine x y = joinLine p q := by
  have hle : (joinLine x y).submodule ≤ (joinLine p q).submodule :=
    Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨hx, hy⟩)
  have hfin : Module.finrank F (joinLine x y).submodule =
      Module.finrank F (joinLine p q).submodule := by
    have hpq : p ≠ q := by
      rintro rfl; rw [joinLine_self] at hx hy
      have hx' : x.submodule ≤ p.submodule := by
        simpa [Subspace.submodule_span_singleton] using Subspace.submodule.monotone
          (Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hx))
      have hy' : y.submodule ≤ p.submodule := by
        simpa [Subspace.submodule_span_singleton] using Subspace.submodule.monotone
          (Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hy))
      have hxp : x = p := submodule_injective (Submodule.eq_of_le_of_finrank_eq hx'
        (x.finrank_submodule.trans p.finrank_submodule.symm))
      have hyp : y = p := submodule_injective (Submodule.eq_of_le_of_finrank_eq hy'
        (y.finrank_submodule.trans p.finrank_submodule.symm))
      exact hxy (hxp.trans hyp.symm)
    rw [finrank_submodule_joinLine_eq_two_iff.mpr hxy,
      finrank_submodule_joinLine_eq_two_iff.mpr hpq]
  exact Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq hle hfin)

/-- Any two distinct points `x ≠ y` on `lineFinset F p q` determine the same line
`lineFinset F x y = lineFinset F p q`. -/
lemma lineFinset_eq_of_mem_of_mem_of_ne {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype (ℙ F V)] {p q x y : ℙ F V} (hx : x ∈ lineFinset F p q)
    (hy : y ∈ lineFinset F p q) (hxy : x ≠ y) :
    lineFinset F x y = lineFinset F p q := by
  ext z; rw [mem_lineFinset_iff, mem_lineFinset_iff,
    joinLine_eq_of_mem_of_mem_of_ne (mem_lineFinset_iff.mp hx) (mem_lineFinset_iff.mp hy) hxy]

/-- The finite set of all projective lines in `ℙ F V`. -/
noncomputable def lines (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Fintype (ℙ F V)] : Finset (Finset (ℙ F V)) := by
  classical
  exact (((Finset.univ : Finset (ℙ F V)) ×ˢ (Finset.univ : Finset (ℙ F V))).filter
    (fun pq ↦ pq.1 ≠ pq.2)).image (fun pq ↦ lineFinset F pq.1 pq.2)

/-- Definitional unfolding of `Projectivization.lines`. -/
lemma lines_def (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Fintype (ℙ F V)] :
    lines F V = (by classical exact
      (((Finset.univ : Finset (ℙ F V)) ×ˢ (Finset.univ : Finset (ℙ F V))).filter
        (fun pq ↦ pq.1 ≠ pq.2)).image (fun pq ↦ lineFinset F pq.1 pq.2)) := rfl

/-- Characterization of membership in `Projectivization.lines F V`. -/
@[simp, grind =]
lemma mem_lines_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype (ℙ F V)] {L : Finset (ℙ F V)} :
    L ∈ lines F V ↔ ∃ p q : ℙ F V, p ≠ q ∧ lineFinset F p q = L := by
  classical
  rw [lines_def, Finset.mem_image]; constructor
  · rintro ⟨⟨p, q⟩, hpq, rfl⟩; exact ⟨p, q, (Finset.mem_filter.mp hpq).2, rfl⟩
  · rintro ⟨p, q, hpq, rfl⟩; exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩, rfl⟩

/-- The cardinality of `ℙ F V` over a finite field `F` is the geometric sum
`∑ i ∈ Finset.range (Module.finrank F V), Fintype.card F ^ i`. -/
theorem card_eq_geomSum {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Fintype (ℙ F V)] :
    Fintype.card (ℙ F V) = ∑ i ∈ Finset.range (Module.finrank F V), Fintype.card F ^ i := by
  simpa [Nat.card_eq_fintype_card] using Projectivization.card_of_finrank F V rfl

private lemma equiv_projectivization_submodule_of_finrank {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] (U : Submodule F V) :
    Nonempty ({x : ℙ F V // x ∈ U.projectivization} ≃ ℙ F U) := by
  let f : ℙ F U → {x : ℙ F V // x ∈ U.projectivization} := fun y ↦
    ⟨Projectivization.map U.subtype U.injective_subtype y, by
      induction y using Projectivization.ind with | h u hu =>
      rw [Projectivization.map_mk, Submodule.mk_mem_projectivization_iff]; exact u.property⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun y₁ y₂ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · exact Projectivization.map_injective U.subtype U.injective_subtype (congrArg Subtype.val h)
    · induction x using Projectivization.ind with | h v hv =>
      have hvU : v ∈ U := (Submodule.mk_mem_projectivization_iff U hv).mp hx
      have hne : (⟨v, hvU⟩ : U) ≠ 0 := Subtype.coe_ne_coe.mp hv
      exact ⟨Projectivization.mk F ⟨v, hvU⟩ hne, Subtype.ext rfl⟩
  exact ⟨(Equiv.ofBijective f hf_bij).symm⟩

private lemma natCard_projectivization_submodule {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] {U : Submodule F V} {d : ℕ}
    (hU : Module.finrank F U = d) :
    Nat.card {x : ℙ F V // x ∈ U.projectivization} = ∑ i ∈ Finset.range d, Fintype.card F ^ i := by
  obtain ⟨e⟩ := equiv_projectivization_submodule_of_finrank U
  rw [Nat.card_congr e, Projectivization.card_of_finrank F U hU]; simp [Nat.card_eq_fintype_card]

/-- Every projective line `Projectivization.lineFinset F p q` (`p ≠ q`) has cardinality
`Fintype.card F + 1`. -/
theorem card_lineFinset {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Fintype (ℙ F V)] {p q : ℙ F V} (hpq : p ≠ q) :
    (lineFinset F p q).card = Fintype.card F + 1 := by
  classical
  have hsub : (lineFinset F p q).card =
      Nat.card {x : ℙ F V // x ∈ (joinLine p q).submodule.projectivization} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, lineFinset_def]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Submodule.projectivization, Projectivization.Subspace.submodule.symm_apply_apply]
  rw [hsub, natCard_projectivization_submodule (finrank_submodule_joinLine_eq_two_iff.mpr hpq)]
  simp [Finset.sum_range_succ, add_comm]

/-- The point--line family `Projectivization.lines F V` of `PG(n, q)` is a
`(Fintype.card (ℙ F V), Fintype.card F + 1, 1)`-BIBD. -/
theorem isBIBD_lines {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Fintype (ℙ F V)] :
    (lines F V).IsBIBD (Fintype.card (ℙ F V)) (Fintype.card F + 1) 1 := by
  classical
  rw [Finset.isBIBD_iff]; refine ⟨rfl, Nat.one_pos, ?_, fun T hT ↦ ?_⟩
  · intro L hL; rcases mem_lines_iff.mp hL with ⟨p, q, hpq, rfl⟩; exact card_lineFinset hpq
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hT
    have hfilter : (lines F V).filter ({p, q} ⊆ ·) = {lineFinset F p q} := by
      ext L; rw [Finset.mem_filter, Finset.mem_singleton]; constructor
      · rintro ⟨hL, hsub⟩; rcases mem_lines_iff.mp hL with ⟨p', q', _, rfl⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
        exact (lineFinset_eq_of_mem_of_mem_of_ne hsub.1 hsub.2 hpq).symm
      · rintro rfl
        exact ⟨mem_lines_iff.mpr ⟨p, q, hpq, rfl⟩,
          Finset.insert_subset_iff.mpr ⟨mem_lineFinset_left F p q,
            Finset.singleton_subset_iff.mpr (mem_lineFinset_right F p q)⟩⟩
    rw [hfilter, Finset.card_singleton]

/-- When `2 ≤ Module.finrank F V`, `Projectivization.lines F V` is nonempty. -/
lemma lines_nonempty {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [Fintype (ℙ F V)] (hdim : 2 ≤ Module.finrank F V) : (lines F V).Nonempty := by
  let _ : Fintype F := Fintype.ofFinite F
  have : Finite V := (finite_iff_of_finite F V).mp inferInstance
  have hcard : 2 ≤ Fintype.card (ℙ F V) := by
    rw [card_eq_geomSum]
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    calc 2 ≤ 1 + Fintype.card F := by omega
      _ = ∑ i ∈ Finset.range 2, Fintype.card F ^ i := by simp [Finset.sum_range_succ]
      _ ≤ ∑ i ∈ Finset.range (Module.finrank F V), Fintype.card F ^ i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hdim)
  exact (isBIBD_lines (F := F) (V := V)).nonempty hcard

/-- Partitioning `ℙ F V` along a `t`-spread obtained from Segre's theorem whenever `1 ≤ t` and
`t + 1 ∣ n + 1` produces a `GD_{0, 1}(q + 1, g; v)` with `g = ∑ i ∈ Finset.range (t + 1), q ^ i`
and `v = Fintype.card (ℙ F V)`. -/
theorem exists_isGroupDivisibleDesign_of_dvd {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Fintype (ℙ F V)] {n t : ℕ} (hdim : Module.finrank F V = n + 1)
    (ht : 1 ≤ t) (hdvd : t + 1 ∣ n + 1) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (gp : ℙ F V → ι)
      (B : Type) (_ : Fintype B) (M : Matrix B (ℙ F V) ℝ) (r m : ℕ),
      m * (∑ i ∈ Finset.range (t + 1), Fintype.card F ^ i) = Fintype.card (ℙ F V) ∧
      r * Fintype.card F =
        Fintype.card (ℙ F V) - ∑ i ∈ Finset.range (t + 1), Fintype.card F ^ i ∧
      BlockDesign.IsGroupDivisibleDesign gp Mᵀ r (Fintype.card F + 1) 0 1 m
        (∑ i ∈ Finset.range (t + 1), Fintype.card F ^ i) := by
  classical
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hdim
  obtain ⟨S, hS⟩ := exists_isSpread_of_dvd (F := F) (V := V) (t := t + 1) (by omega)
    (hdim ▸ hdvd)
  have : Fintype V := Module.fintypeOfFintype (Module.finBasis F V)
  have : Finite (Submodule F V) :=
    Finite.of_injective (fun U : Submodule F V ↦ (Finset.univ.filter (· ∈ U))) fun U₁ U₂ h ↦ by
      ext v; have hv := congrArg (v ∈ ·) h; simpa using hv
  have hSfin_set : S.Finite := Set.toFinite S
  let sf : Finset (Submodule F V) := hSfin_set.toFinset
  have hSfin : ∀ U : Submodule F V, U ∈ sf ↔ U ∈ S := fun U ↦ hSfin_set.mem_toFinset
  let m : ℕ := sf.card
  let eι : ↥sf ≃ Fin m :=
    (Fintype.equivFin sf).trans (Fin.castOrderIso (Fintype.card_coe sf)).toEquiv
  have hmem_sf : ∀ p : ℙ F V, ∃ U : Submodule F V, U ∈ sf ∧ p.rep ∈ U := fun p ↦ by
    obtain ⟨U, hUS, hpU⟩ := hS.2 p.rep p.rep_ne_zero; exact ⟨U, (hSfin U).mpr hUS, hpU⟩
  let pickU : ℙ F V → ↥sf := fun p ↦
    ⟨Classical.choose (hmem_sf p), (Classical.choose_spec (hmem_sf p)).1⟩
  let gp : ℙ F V → Fin m := fun p ↦ eι (pickU p)
  have hgp_iff : ∀ (p : ℙ F V) (U : ↥sf), gp p = eι U ↔ p ∈ U.val.projectivization := by
    intro p U; rw [eι.apply_eq_iff_eq, Subtype.ext_iff]; constructor
    · intro heq
      rw [← p.mk_rep, Submodule.mk_mem_projectivization_iff]
      exact heq ▸ (Classical.choose_spec (hmem_sf p)).2
    · intro hpU
      rw [← p.mk_rep, Submodule.mk_mem_projectivization_iff] at hpU
      by_contra hne
      exact p.rep_ne_zero (Submodule.disjoint_def.mp
        (hS.1.2 ((hSfin _).mp (pickU p).property) ((hSfin _).mp U.property) hne)
        p.rep (Classical.choose_spec (hmem_sf p)).2 hpU)
  set g : ℕ := ∑ i ∈ Finset.range (t + 1), Fintype.card F ^ i
  have hg2 : 2 ≤ g := by
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    calc 2 ≤ 1 + Fintype.card F := by omega
      _ = ∑ i ∈ Finset.range 2, Fintype.card F ^ i := by simp [Finset.sum_range_succ]
      _ ≤ g := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hfib : ∀ i : Fin m, (Finset.univ.filter fun p : ℙ F V ↦ gp p = i).card = g := fun i ↦ by
    let U := eι.symm i
    have heq : (Finset.univ.filter fun p : ℙ F V ↦ gp p = i).card =
        Nat.card {p : ℙ F V // p ∈ U.val.projectivization} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext p
      have hgp_eq : gp p = i ↔ gp p = eι U := by simp [U]
      rw [Finset.mem_filter, Finset.mem_filter, hgp_eq, hgp_iff]
    rw [heq, natCard_projectivization_submodule (hS.1.1 U.val ((hSfin U.val).mp U.property))]
  have hinter : ∀ L ∈ lines F V, ∀ i : Fin m,
      (L.filter fun p ↦ gp p = i).card = 0 ∨ (L.filter fun p ↦ gp p = i).card = 1 ∨
      (L.filter fun p ↦ gp p = i).card = Fintype.card F + 1 := by
    intro L hL i; rcases mem_lines_iff.mp hL with ⟨p, q, hpq, rfl⟩
    let U := eι.symm i
    have hcard_le := (Finset.card_filter_le (lineFinset F p q) (fun p ↦ gp p = i)).trans
      (card_lineFinset hpq).le
    by_cases hle1 : (Finset.filter (fun p_1 ↦ gp p_1 = i) (lineFinset F p q)).card ≤ 1
    · omega
    · push Not at hle1; obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hle1
      rw [Finset.mem_filter] at hx hy
      have hsub : joinLine p q ≤ U.val.projectivization := by
        rw [← joinLine_eq_of_mem_of_mem_of_ne (mem_lineFinset_iff.mp hx.1)
          (mem_lineFinset_iff.mp hy.1) hxy, joinLine_le_iff]
        exact ⟨(hgp_iff x U).mp (by simp [U, hx.2]), (hgp_iff y U).mp (by simp [U, hy.2])⟩
      have hfilt : (lineFinset F p q).filter (fun z ↦ gp z = i) = lineFinset F p q := by
        ext z; rw [Finset.mem_filter]
        refine ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, by
          simpa [U] using (hgp_iff z U).mpr (hsub (mem_lineFinset_iff.mp hz))⟩⟩
      rw [hfilt, card_lineFinset hpq]; exact Or.inr (Or.inr rfl)
  have hbibd := isBIBD_lines (F := F) (V := V)
  have hk2 : 2 ≤ Fintype.card F + 1 := by have : 2 ≤ Fintype.card F := Fintype.one_lt_card; omega
  obtain ⟨hdvd_r, hgdd⟩ := BlockDesign.isGroupDivisibleDesign_of_isBIBD_partition
    hbibd hk2 (Fintype.card_fin m) hg2 hfib hinter
  let B' := (lines F V).filter fun β ↦ ¬ ∃ i : Fin m, ∀ x ∈ β, gp x = i
  let eB : ↥B' ≃ Fin B'.card :=
    (Fintype.equivFin B').trans (Fin.castOrderIso (Fintype.card_coe B')).toEquiv
  let M : Matrix (Fin B'.card) (ℙ F V) ℝ :=
    BlockDesign.incidenceMatrix (fun b : Fin B'.card ↦ (eB.symm b).val)
  have hr_mul : ((Fintype.card (ℙ F V) - g) / (Fintype.card F + 1 - 1)) * Fintype.card F =
      Fintype.card (ℙ F V) - g := by
    have hdiv : ((Fintype.card (ℙ F V) - g) / Fintype.card F) * Fintype.card F =
        Fintype.card (ℙ F V) - g := by
      rw [Nat.mul_comm]; exact Nat.mul_div_cancel' (by simpa using hdvd_r)
    simpa using hdiv
  have hgdd' := BlockDesign.isGroupDivisibleDesign_of_finset_eq hgdd B' (by ext β; simp [B'])
  have hGDD_M : BlockDesign.IsGroupDivisibleDesign gp Mᵀ
      ((Fintype.card (ℙ F V) - g) / (Fintype.card F + 1 - 1))
      (Fintype.card F + 1) 0 1 m g :=
    { isZeroOne := (BlockDesign.isZeroOneMatrix_incidenceMatrix _).transpose
      card_groups := hgdd'.card_groups, two_le_n := hgdd'.two_le_n, card_fiber := hgdd'.card_fiber
      row_sum := fun p ↦ by
        have hrow := hgdd'.row_sum p
        change ∑ j : ↥B', (BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val))ᵀ p j = _ at hrow
        calc ∑ j : Fin B'.card, Mᵀ p j
            = ∑ j : Fin B'.card,
                (BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val))ᵀ p (eB.symm j) := rfl
          _ = ∑ j : ↥B', (BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val))ᵀ p j :=
                Equiv.sum_comp eB.symm _
          _ = _ := hrow
      col_sum := fun b ↦ hgdd'.col_sum (eB.symm b)
      same_group_pair := fun p₁ p₂ hne hg ↦ by
        have hsame := hgdd'.same_group_pair p₁ p₂ hne hg
        rw [Matrix.transpose_transpose, Matrix.mul_apply] at hsame ⊢
        calc ∑ j : Fin B'.card, Mᵀ p₁ j * (Mᵀ)ᵀ j p₂
            = ∑ j : Fin B'.card,
                (BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val))ᵀ p₁ (eB.symm j) *
                BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val) (eB.symm j) p₂ := rfl
          _ = ∑ j : ↥B',
                (BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val))ᵀ p₁ j *
                BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val) j p₂ :=
                  Equiv.sum_comp eB.symm (fun j : ↥B' ↦
                    (BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val))ᵀ p₁ j *
                    BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val) j p₂)
          _ = _ := by simpa [Matrix.transpose_transpose] using hsame
      diff_group_pair := fun p₁ p₂ hg ↦ by
        have hdiff := hgdd'.diff_group_pair p₁ p₂ hg
        rw [Matrix.transpose_transpose, Matrix.mul_apply] at hdiff ⊢
        calc ∑ j : Fin B'.card, Mᵀ p₁ j * (Mᵀ)ᵀ j p₂
            = ∑ j : Fin B'.card,
                (BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val))ᵀ p₁ (eB.symm j) *
                BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val) (eB.symm j) p₂ := rfl
          _ = ∑ j : ↥B',
                (BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val))ᵀ p₁ j *
                BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val) j p₂ :=
                  Equiv.sum_comp eB.symm (fun j : ↥B' ↦
                    (BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val))ᵀ p₁ j *
                    BlockDesign.incidenceMatrix (fun b : ↥B' ↦ b.val) j p₂)
          _ = _ := by simpa [Matrix.transpose_transpose] using hdiff }
  exact ⟨Fin m, inferInstance, inferInstance, gp, Fin B'.card, inferInstance, M,
    (Fintype.card (ℙ F V) - g) / (Fintype.card F + 1 - 1), m, (hgdd.card_points).symm,
    hr_mul, hGDD_M⟩

end ProjectiveLines

end Projectivization

namespace BlockDesign

/-- Prime-power existence theorem for projective spread GDDs: for every prime power `q`, `1 ≤ t`,
and `t + 1 ∣ n + 1`, there exists a `GD_{0, 1}(q + 1, g; v)` on
`v = ∑ i ∈ Finset.range (n + 1), q ^ i` points with `m` groups of size
`g = ∑ i ∈ Finset.range (t + 1), q ^ i`. -/
theorem exists_isGroupDivisibleDesign_pg_spread {q n t : ℕ} (hq : IsPrimePow q)
    (ht : 1 ≤ t) (hdvd : t + 1 ∣ n + 1) :
    ∃ (X ι B : Type) (_ : Fintype X) (_ : Fintype ι) (_ : Fintype B) (_ : DecidableEq ι)
      (gp : X → ι) (M : Matrix B X ℝ) (r m : ℕ),
      Fintype.card X = ∑ i ∈ Finset.range (n + 1), q ^ i ∧
      m * (∑ i ∈ Finset.range (t + 1), q ^ i) = Fintype.card X ∧
      r * q = Fintype.card X - ∑ i ∈ Finset.range (t + 1), q ^ i ∧
      IsGroupDivisibleDesign gp Mᵀ r (q + 1) 0 1 m (∑ i ∈ Finset.range (t + 1), q ^ i) := by
  classical
  obtain ⟨F, _, _, _, hcardF⟩ := exists_finiteField_of_isPrimePow hq
  let V := Fin (n + 1) → F
  let _ : Fintype (ℙ F V) := Fintype.ofFinite (ℙ F V)
  have hdim : Module.finrank F V = n + 1 := by
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  obtain ⟨ι, _, _, gp, B, _, M, r, m, hm, hr, hGDD⟩ :=
    Projectivization.exists_isGroupDivisibleDesign_of_dvd (F := F) (V := V) hdim ht hdvd
  have hcardX : Fintype.card (ℙ F V) = ∑ i ∈ Finset.range (n + 1), q ^ i := by
    rw [Projectivization.card_eq_geomSum, hdim, hcardF]
  rw [hcardF] at hm hr hGDD
  exact ⟨ℙ F V, ι, B, inferInstance, inferInstance, inferInstance, inferInstance,
    gp, M, r, m, hcardX, hm, hr, hGDD⟩

end BlockDesign

/-! ### Section 3: `AG(n, q)` $t$-Flat Parallel-Class GDDs -/

namespace BlockDesign

section AffineParallel

/-- Partitioning `AG(n, q)` into cosets of a `t`-dimensional subspace `U ≤ V` (`1 ≤ t < n`) and
discarding affine lines contained in cosets of `U` yields a `GD_{0, 1}(q, q^t; q^n)`. -/
theorem isGroupDivisibleDesign_ag_parallel {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    (U : Submodule F V) [Fintype (V ⧸ U)] [DecidableEq (V ⧸ U)] {t n : ℕ}
    (hV : Module.finrank F V = n) (hU : Module.finrank F U = t) (ht : 1 ≤ t) (htn : t < n) :
    let B' := (Finset.affineLines F V).filter fun β ↦ ¬ ∃ c : V ⧸ U, ∀ x ∈ β, U.mkQ x = c
    IsGroupDivisibleDesign U.mkQ (BlockDesign.incidenceMatrix (fun b : B' ↦ b.val))ᵀ
      ((Fintype.card F ^ n - Fintype.card F ^ t) / (Fintype.card F - 1))
      (Fintype.card F) 0 1 (Fintype.card F ^ (n - t)) (Fintype.card F ^ t) := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hVcard : Fintype.card V = Fintype.card F ^ n := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V), hV]
  have hbibd : (Finset.affineLines F V).IsBIBD (Fintype.card F ^ n) (Fintype.card F) 1 := by
    rw [← hVcard]; exact Finset.isBIBD_affineLines (by omega)
  have hdim_quot : Module.finrank F (V ⧸ U) = n - t := by
    have hadd := U.finrank_quotient_add_finrank; omega
  have hm : Fintype.card (V ⧸ U) = Fintype.card F ^ (n - t) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V ⧸ U), hdim_quot]
  have hn : 2 ≤ Fintype.card F ^ t := le_trans hq (Nat.le_self_pow (by omega) _)
  have hfib : ∀ c : V ⧸ U,
      (Finset.univ.filter fun x : V ↦ U.mkQ x = c).card = Fintype.card F ^ t := fun c ↦ by
    obtain ⟨x₀, rfl⟩ := Submodule.mkQ_surjective U c
    let _ : Fintype U := Fintype.ofFinite U
    have hcardU : Fintype.card U = Fintype.card F ^ t := by
      rw [Module.card_eq_pow_finrank (K := F) (V := U), hU]
    rw [← hcardU, ← Finset.card_univ (α := U)]
    refine Finset.card_bij (fun x hx ↦ ⟨x - x₀, ?_⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · rw [Finset.mem_filter] at hx
      rw [← Submodule.ker_mkQ U, LinearMap.mem_ker, map_sub, hx.2, sub_self]
    · intro x₁ _ x₂ _ h; exact sub_left_inj.mp (Subtype.ext_iff.mp h)
    · intro u _
      have hu0 : U.mkQ u.val = 0 := (Submodule.Quotient.mk_eq_zero U).mpr u.property
      exact ⟨x₀ + u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_add, hu0, add_zero]⟩,
        Subtype.ext (by simp)⟩
  have hinter : ∀ β ∈ Finset.affineLines F V, ∀ c : V ⧸ U,
      (β.filter fun x ↦ U.mkQ x = c).card = 0 ∨
      (β.filter fun x ↦ U.mkQ x = c).card = 1 ∨
      (β.filter fun x ↦ U.mkQ x = c).card = Fintype.card F := by
    intro β hβ c; rcases Finset.mem_affineLines_iff.mp hβ with ⟨a, v, hv, rfl⟩
    by_cases hvU : U.mkQ v = 0
    · have hconst : ∀ x ∈ Finset.affineLineFinset F a v, U.mkQ x = U.mkQ a := fun x hx ↦ by
        rcases Finset.mem_affineLineFinset_iff.mp hx with ⟨s, rfl⟩
        rw [map_add, map_smul, hvU, smul_zero, add_zero]
      by_cases hac : U.mkQ a = c
      · have heq : (Finset.affineLineFinset F a v).filter (fun x ↦ U.mkQ x = c) =
            Finset.affineLineFinset F a v := by
          ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          exact fun hx ↦ (hconst x hx).trans hac
        rw [heq, Finset.card_affineLineFinset F a hv]; exact Or.inr (Or.inr rfl)
      · have heq : (Finset.affineLineFinset F a v).filter (fun x ↦ U.mkQ x = c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; exact fun x hx hxc ↦ hac ((hconst x hx).symm.trans hxc)
        rw [heq, Finset.card_empty]; exact Or.inl rfl
    · have hle : ((Finset.affineLineFinset F a v).filter (fun x ↦ U.mkQ x = c)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
        rw [Finset.mem_filter] at hx₁ hx₂
        rcases Finset.mem_affineLineFinset_iff.mp hx₁.1 with ⟨s₁, rfl⟩
        rcases Finset.mem_affineLineFinset_iff.mp hx₂.1 with ⟨s₂, rfl⟩
        have h1 : U.mkQ a + s₁ • U.mkQ v = c := by simpa [map_add, map_smul] using hx₁.2
        have h2 : U.mkQ a + s₂ • U.mkQ v = c := by simpa [map_add, map_smul] using hx₂.2
        have hsub : (s₁ - s₂) • U.mkQ v = 0 := by
          rw [sub_smul, sub_eq_zero]; exact add_left_cancel (h1.trans h2.symm)
        rw [sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hvU)]
      omega
  have hres := (isGroupDivisibleDesign_of_isBIBD_partition hbibd hq hm hn hfib hinter).2
  exact isGroupDivisibleDesign_of_finset_eq hres _ (by ext β; simp)

/-- Prime-power existence theorem for `AG(n, q)` $t$-flat parallel-class GDDs: for every prime
power `q` and `1 ≤ t < n`, there exists a `GD_{0, 1}(q, q^t; q^n)` with `(q - 1) ∣ (q^n - q^t)`.
-/
theorem exists_isGroupDivisibleDesign_ag_parallel {q n t : ℕ} (hq : IsPrimePow q)
    (ht : 1 ≤ t) (htn : t < n) :
    ∃ (X ι B : Type) (_ : Fintype X) (_ : Fintype ι) (_ : Fintype B) (_ : DecidableEq ι)
      (gp : X → ι) (M : Matrix B X ℝ),
      Fintype.card X = q ^ n ∧
      (q - 1 ∣ q ^ n - q ^ t) ∧
      IsGroupDivisibleDesign gp Mᵀ ((q ^ n - q ^ t) / (q - 1)) q 0 1 (q ^ (n - t)) (q ^ t) := by
  classical
  obtain ⟨F, _, _, _, hcardF⟩ := exists_finiteField_of_isPrimePow hq
  let V := Fin n → F
  let _ : Fintype V := inferInstance
  let U : Submodule F V :=
    { carrier := {v | ∀ i : Fin n, t ≤ i.val → v i = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {u v} hu hv i hi ↦ by change u i + v i = 0; rw [hu i hi, hv i hi, add_zero]
      smul_mem' := fun c {v} hv i hi ↦ by change c * v i = 0; rw [hv i hi, mul_zero] }
  let eU : U ≃ₗ[F] (Fin t → F) :=
    { toFun := fun u j ↦ u.val ⟨j.val, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦
        ⟨fun i ↦ if hi : i.val < t then w ⟨i.val, hi⟩ else 0, fun i hi ↦ by
          have hnot : ¬ i.val < t := by omega
          simp [hnot]⟩
      left_inv := fun u ↦ by
        ext i; by_cases hi : i.val < t
        · simp [hi]
        · have hge : t ≤ i.val := by omega
          change (if h : i.val < t then u.val ⟨i.val, by omega⟩ else 0) = u.val i
          simp [hi, u.property i hge]
      right_inv := fun w ↦ by
        ext j; change (if h : (⟨j.val, by omega⟩ : Fin n).val < t then w ⟨j.val, h⟩ else 0) = w j
        simp [j.isLt] }
  have hUdim : Module.finrank F U = t := by
    rw [eU.finrank_eq, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hVdim : Module.finrank F V = n := by
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  let _ : Fintype (V ⧸ U) := Fintype.ofFinite (V ⧸ U)
  let B' := (Finset.affineLines F V).filter fun β ↦ ¬ ∃ c : V ⧸ U, ∀ x ∈ β, U.mkQ x = c
  have hGDD := isGroupDivisibleDesign_ag_parallel U hVdim hUdim ht htn
  have hcardV : Fintype.card V = q ^ n := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V), hVdim, hcardF]
  have hdvd : q - 1 ∣ q ^ n - q ^ t := by
    have hfactor : q ^ n - q ^ t = q ^ t * (q ^ (n - t) - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' htn.le]
    rw [hfactor]
    exact dvd_mul_of_dvd_right (Nat.sub_one_dvd_pow_sub_one q (n - t)) _
  rw [hcardF] at hGDD
  exact ⟨V, V ⧸ U, B', inferInstance, inferInstance, inferInstance, inferInstance,
    U.mkQ, BlockDesign.incidenceMatrix (fun b : B' ↦ b.val), hcardV, hdvd, hGDD⟩

end AffineParallel

end BlockDesign

/-! ### Section 4: Finite-Field Orthogonal Array `GD_{0, 1}(q + 1, q; q(q + 1))` -/

namespace BlockDesign

section FieldOABlocks

/-- The finite-field orthogonal-array block family on `Option F × F`, where block `(a, b)`
consists of `(none, a)` together with `(some x, a * x + b)` for all `x : F`. -/
def fieldOABlocks (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    F × F → Finset (Option F × F) :=
  fun (a, b) ↦ insert (none, a) (Finset.univ.image fun x : F ↦ (some x, a * x + b))

/-- Definitional unfolding of `BlockDesign.fieldOABlocks`. -/
lemma fieldOABlocks_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a b : F) :
    fieldOABlocks F (a, b) =
      insert (none, a) (Finset.univ.image fun x : F ↦ (some x, a * x + b)) :=
  rfl

/-- Characterization of membership in `BlockDesign.fieldOABlocks F (a, b)`. -/
@[simp, grind =]
lemma mem_fieldOABlocks_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b : F} {p : Option F × F} :
    p ∈ fieldOABlocks F (a, b) ↔ p = (none, a) ∨ ∃ x : F, p = (some x, a * x + b) := by
  simp [fieldOABlocks_def, eq_comm]

/-- Every block of `BlockDesign.fieldOABlocks F` has cardinality `Fintype.card F + 1`. -/
lemma card_fieldOABlocks (F : Type*) [Field F] [Fintype F] [DecidableEq F] (ab : F × F) :
    (fieldOABlocks F ab).card = Fintype.card F + 1 := by
  rcases ab with ⟨a, b⟩
  rw [fieldOABlocks_def, Finset.card_insert_of_notMem (by simp)]
  have hinj : Function.Injective (fun x : F ↦ (some x, a * x + b)) := fun x₁ x₂ h ↦ by
    simpa using congrArg Prod.fst h
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- Over any finite field `F` of order `q`, `BlockDesign.fieldOABlocks F` yields a
`GD_{0, 1}(q + 1, q; q(q + 1))` with groups `{none} × F` and `{some x} × F` (`x : F`). -/
theorem isGroupDivisibleDesign_fieldOABlocks (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    IsGroupDivisibleDesign (Prod.fst : Option F × F → Option F)
      (incidenceMatrix (fieldOABlocks F))ᵀ (Fintype.card F) (Fintype.card F + 1) 0 1
      (Fintype.card F + 1) (Fintype.card F) := by
  refine
    { isZeroOne := (isZeroOneMatrix_incidenceMatrix _).transpose
      card_groups := Fintype.card_option, two_le_n := Fintype.one_lt_card
      card_fiber := fun i ↦ ?_, row_sum := fun p ↦ ?_, col_sum := fun ab ↦ ?_
      same_group_pair := fun p₁ p₂ hne hg ↦ ?_, diff_group_pair := fun p₁ p₂ hg ↦ ?_ }
  · rw [← Finset.card_univ (α := F)]
    refine Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h2; rw [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
    · intro y _; exact ⟨(i, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · rcases p with ⟨ox, y⟩
    have hcard : (Finset.univ.filter fun ab : F × F ↦ (ox, y) ∈ fieldOABlocks F ab).card =
        Fintype.card F := by
      cases ox with
      | none =>
        rw [← Finset.card_univ (α := F)]
        refine Finset.card_bij (fun ab _ ↦ ab.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro ab₁ hab₁ ab₂ hab₂ h2; rw [Finset.mem_filter] at hab₁ hab₂
          have ha₁ : y = ab₁.1 := by simpa using (mem_fieldOABlocks_iff.mp hab₁.2)
          have ha₂ : y = ab₂.1 := by simpa using (mem_fieldOABlocks_iff.mp hab₂.2)
          exact Prod.ext (ha₁.symm.trans ha₂) h2
        · intro b _; exact ⟨(y, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            mem_fieldOABlocks_iff.mpr (Or.inl rfl)⟩, rfl⟩
      | some x =>
        rw [← Finset.card_univ (α := F)]
        refine Finset.card_bij (fun ab _ ↦ ab.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro ab₁ hab₁ ab₂ hab₂ h1; rw [Finset.mem_filter] at hab₁ hab₂
          have hb₁ : y = ab₁.1 * x + ab₁.2 := by simpa using (mem_fieldOABlocks_iff.mp hab₁.2)
          have hb₂ : y = ab₂.1 * x + ab₂.2 := by simpa using (mem_fieldOABlocks_iff.mp hab₂.2)
          exact Prod.ext h1 (by calc ab₁.2 = y - ab₁.1 * x := eq_sub_of_add_eq' hb₁.symm
            _ = y - ab₂.1 * x := by rw [h1]
            _ = ab₂.2 := (eq_sub_of_add_eq' hb₂.symm).symm)
        · intro a _; exact ⟨(a, y - a * x), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            mem_fieldOABlocks_iff.mpr (Or.inr ⟨x, by simp⟩)⟩, rfl⟩
    calc ∑ j : F × F, (incidenceMatrix (fieldOABlocks F))ᵀ (ox, y) j
        = ∑ j : F × F, if (ox, y) ∈ fieldOABlocks F j then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ BlockIncidence.incidenceMatrix_apply ℝ _ j (ox, y)
      _ = ((Finset.univ.filter fun ab : F × F ↦ (ox, y) ∈ fieldOABlocks F ab).card : ℝ) := by
            rw [Finset.sum_boole]
      _ = ((Fintype.card F : ℕ) : ℝ) := by rw [hcard]
  · have hcol := BlockIncidence.sum_incidenceMatrix_row ℝ (fieldOABlocks F) ab
    change ∑ x : Option F × F, BlockIncidence.incidenceMatrix ℝ (fieldOABlocks F) ab x =
        ((Fintype.card F + 1 : ℕ) : ℝ)
    rw [hcol, card_fieldOABlocks F ab]
  · rcases p₁ with ⟨ox₁, y₁⟩; rcases p₂ with ⟨ox₂, y₂⟩; dsimp at hg; subst hg
    have hy : y₁ ≠ y₂ := fun h ↦ hne (Prod.ext rfl h)
    have hmul : ((incidenceMatrix (fieldOABlocks F))ᵀ *
        (incidenceMatrix (fieldOABlocks F))ᵀᵀ) (ox₁, y₁) (ox₁, y₂) = 0 := by
      rw [Matrix.transpose_transpose, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_
      by_cases h1 : (ox₁, y₁) ∈ fieldOABlocks F (a, b)
      · by_cases h2 : (ox₁, y₂) ∈ fieldOABlocks F (a, b)
        · exfalso; cases ox₁ with
          | none =>
            have e1 : y₁ = a := by simpa using h1
            have e2 : y₂ = a := by simpa using h2
            exact hy (e1.trans e2.symm)
          | some x =>
            have e1 : y₁ = a * x + b := by simpa using h1
            have e2 : y₂ = a * x + b := by simpa using h2
            exact hy (e1.trans e2.symm)
        · simp [h2]
      · simp [h1]
    simpa using hmul
  · rcases p₁ with ⟨ox₁, y₁⟩; rcases p₂ with ⟨ox₂, y₂⟩; dsimp at hg
    have hex : ∃ ab₀ : F × F, (Finset.univ.filter fun ab : F × F ↦
        (ox₁, y₁) ∈ fieldOABlocks F ab ∧ (ox₂, y₂) ∈ fieldOABlocks F ab) = {ab₀} := by
      cases ox₁ with
      | none =>
        cases ox₂ with
        | none => exact (hg rfl).elim
        | some x₂ =>
          refine ⟨(y₁, y₂ - y₁ * x₂), ?_⟩; ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            mem_fieldOABlocks_iff, Prod.mk.injEq, reduceCtorEq, false_and, exists_false, or_false,
            Option.some.injEq, exists_eq_left']
          constructor
          · rintro ⟨h1, h2⟩
            have ha : a = y₁ := (by simpa using h1 : y₁ = a).symm
            have hb : y₂ = a * x₂ + b := by simpa using h2
            refine ⟨ha, ?_⟩; subst ha
            exact eq_sub_of_add_eq' hb.symm
          · rintro ⟨rfl, rfl⟩; simp
      | some x₁ =>
        cases ox₂ with
        | none =>
          refine ⟨(y₂, y₁ - y₂ * x₁), ?_⟩; ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            mem_fieldOABlocks_iff, Prod.mk.injEq, reduceCtorEq, false_and, exists_false, or_false,
            Option.some.injEq, exists_eq_left']
          constructor
          · rintro ⟨h1, h2⟩
            have ha : a = y₂ := (by simpa using h2 : y₂ = a).symm
            have hb : y₁ = a * x₁ + b := by simpa using h1
            refine ⟨ha, ?_⟩; subst ha
            exact eq_sub_of_add_eq' hb.symm
          · rintro ⟨rfl, rfl⟩; simp
        | some x₂ =>
          have hx : x₁ ≠ x₂ := fun h ↦ hg (congrArg some h)
          let a₀ : F := (y₁ - y₂) / (x₁ - x₂); let b₀ : F := y₁ - a₀ * x₁
          refine ⟨(a₀, b₀), ?_⟩; ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            mem_fieldOABlocks_iff, Prod.mk.injEq, reduceCtorEq, false_and, exists_eq_left',
            Option.some.injEq, false_or]
          constructor
          · rintro ⟨h1, h2⟩
            have ha : a = a₀ := (eq_div_iff (sub_ne_zero.mpr hx)).mpr <| by
              calc a * (x₁ - x₂) = (a * x₁ + b) - (a * x₂ + b) := by ring
                _ = y₁ - y₂ := by rw [← h1, ← h2]
            refine ⟨ha, ?_⟩; subst ha
            exact eq_sub_of_add_eq' h1.symm
          · rintro ⟨rfl, rfl⟩
            refine ⟨by simp [b₀], ?_⟩
            have hax := div_mul_cancel₀ (y₁ - y₂) (sub_ne_zero.mpr hx)
            dsimp [b₀]; calc y₂ = y₁ - (y₁ - y₂) := by ring
              _ = y₁ - a₀ * (x₁ - x₂) := by rw [hax]
              _ = a₀ * x₂ + (y₁ - a₀ * x₁) := by ring
    obtain ⟨ab₀, hab₀⟩ := hex
    have hterm := transpose_mul_incidenceMatrix_apply (fieldOABlocks F) (ox₁, y₁) (ox₂, y₂)
    rw [hab₀, Finset.card_singleton] at hterm; simpa using hterm

/-- Prime-power existence theorem for orthogonal-array GDDs: for every prime power `q`, there
exists a `GD_{0, 1}(q + 1, q; q(q + 1))`. -/
theorem exists_isGroupDivisibleDesign_oa_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (X ι B : Type) (_ : Fintype X) (_ : Fintype ι) (_ : Fintype B) (_ : DecidableEq ι)
      (gp : X → ι) (M : Matrix B X ℝ),
      Fintype.card X = q * (q + 1) ∧
      IsGroupDivisibleDesign gp Mᵀ q (q + 1) 0 1 (q + 1) q := by
  classical
  obtain ⟨F, _, _, _, hcardF⟩ := exists_finiteField_of_isPrimePow hq
  have hGDD := isGroupDivisibleDesign_fieldOABlocks F; rw [hcardF] at hGDD
  have hcardX : Fintype.card (Option F × F) = q * (q + 1) := by
    rw [Fintype.card_prod, Fintype.card_option, hcardF, mul_comm]
  exact ⟨Option F × F, Option F, F × F, inferInstance, inferInstance, inferInstance,
    inferInstance, Prod.fst, incidenceMatrix (fieldOABlocks F), hcardX, hGDD⟩

end FieldOABlocks

end BlockDesign

/-! ### Section 5: `AG(n, q)` Hyperplane Parallel-Class GDDs -/

namespace BlockDesign

section AGHyperplanes

/-- The finite family of all affine hyperplanes in `V` not parallel to `ker φ₀`, i.e., all
level sets `{x : V | φ x = c}` where `φ : Module.Dual F V` is nonzero and not a scalar multiple
of `φ₀`. -/
noncomputable def agHyperplanesNonParallel (F V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] (φ₀ : Module.Dual F V) :
    Finset (Finset V) := by
  classical
  have : Finite (Module.Dual F V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (Module.Dual F V) := Fintype.ofFinite (Module.Dual F V)
  exact ((Finset.univ.filter fun φ : Module.Dual F V ↦ φ ≠ 0 ∧ ¬ ∃ a : F, φ = a • φ₀) ×ˢ
    (Finset.univ : Finset F)).image (fun p ↦ Finset.univ.filter (fun x : V ↦ p.1 x = p.2))

/-- Definitional unfolding of `BlockDesign.agHyperplanesNonParallel`. -/
lemma agHyperplanesNonParallel_def (F V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] (φ₀ : Module.Dual F V) :
    agHyperplanesNonParallel F V φ₀ = by
      classical
      have : Finite (Module.Dual F V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      let _ : Fintype (Module.Dual F V) := Fintype.ofFinite (Module.Dual F V)
      exact ((Finset.univ.filter fun φ : Module.Dual F V ↦ φ ≠ 0 ∧ ¬ ∃ a : F, φ = a • φ₀) ×ˢ
        (Finset.univ : Finset F)).image (fun p ↦ Finset.univ.filter (fun x : V ↦ p.1 x = p.2)) :=
  rfl

/-- Characterization of membership in `BlockDesign.agHyperplanesNonParallel`. -/
@[simp, grind =]
lemma mem_agHyperplanesNonParallel_iff {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] {φ₀ : Module.Dual F V}
    {β : Finset V} :
    β ∈ agHyperplanesNonParallel F V φ₀ ↔
      ∃ (φ : Module.Dual F V) (c : F),
        φ ≠ 0 ∧ (¬ ∃ a : F, φ = a • φ₀) ∧
          (by classical exact Finset.univ.filter (fun x : V ↦ φ x = c)) = β := by
  classical
  have : Finite (Module.Dual F V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (Module.Dual F V) := Fintype.ofFinite (Module.Dual F V)
  rw [agHyperplanesNonParallel_def, Finset.mem_image]; constructor
  · rintro ⟨⟨φ, c⟩, hpc, rfl⟩; rw [Finset.mem_product, Finset.mem_filter] at hpc
    exact ⟨φ, c, hpc.1.2.1, hpc.1.2.2, by convert rfl⟩
  · rintro ⟨φ, c, hφ, hnot, rfl⟩
    refine ⟨(φ, c), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ, hnot⟩, Finset.mem_univ _⟩, ?_⟩; convert rfl

private lemma exists_apply_eq_one_of_ne_zero {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {φ : Module.Dual F V} (hφ : φ ≠ 0) : ∃ v : V, φ v = 1 := by
  have hne : ∃ w : V, φ w ≠ 0 := by by_contra h; push Not at h; exact hφ (LinearMap.ext h)
  obtain ⟨w, hw⟩ := hne; exact ⟨(φ w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩

private lemma card_filter_dual_eq {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Fintype V] {φ : Module.Dual F V} (hφ : φ ≠ 0) {n : ℕ}
    (hV : Module.finrank F V = n) (c : F) :
    (by classical exact (Finset.univ.filter fun x : V ↦ φ x = c).card) =
      Fintype.card F ^ (n - 1) := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_apply_eq_one_of_ne_zero hφ
  have hrange : Module.finrank F (LinearMap.range φ) = 1 := by
    have htop : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]; exact fun a _ ↦ ⟨a • v₀, by simp [hv₀]⟩
    rw [htop, finrank_top, Module.finrank_self]
  have hker_dim : Module.finrank F (LinearMap.ker φ) = n - 1 := by
    have hadd := LinearMap.finrank_range_add_finrank_ker φ; omega
  let _ : Fintype (LinearMap.ker φ) := Fintype.ofFinite (LinearMap.ker φ)
  have hker_card : Fintype.card (LinearMap.ker φ) = Fintype.card F ^ (n - 1) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker φ), hker_dim]
  rw [← hker_card, ← Finset.card_univ (α := LinearMap.ker φ)]
  refine Finset.card_bij (fun x hx ↦ ⟨x - c • v₀, ?_⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · rw [Finset.mem_filter] at hx
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hv₀, mul_one, hx.2, sub_self]
  · intro x₁ _ x₂ _ h; exact sub_left_inj.mp (Subtype.ext_iff.mp h)
  · intro u _; exact ⟨c • v₀ + u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [map_add, map_smul, smul_eq_mul, hv₀, mul_one, LinearMap.mem_ker.mp u.property, add_zero]⟩,
      Subtype.ext (by simp)⟩

private lemma hyperplane_eq_iff {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype V] {φ₁ φ₂ : Module.Dual F V} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0)
    {c₁ c₂ : F} :
    (by classical exact Finset.univ.filter fun x : V ↦ φ₁ x = c₁) =
        (by classical exact Finset.univ.filter fun x : V ↦ φ₂ x = c₂) ↔
      ∃ a : Fˣ, (a : F) • φ₁ = φ₂ ∧ (a : F) * c₁ = c₂ := by
  classical
  constructor
  · intro heq; obtain ⟨v₁, hv₁⟩ := exists_apply_eq_one_of_ne_zero h₁
    have hsub : ∀ x : V, φ₁ x = c₁ → φ₂ x = c₂ := fun x hx ↦ by
      have hm : x ∈ Finset.univ.filter (fun x : V ↦ φ₂ x = c₂) := by
        rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      exact (Finset.mem_filter.mp hm).2
    have hker : ∀ w : V, φ₁ w = 0 → φ₂ w = 0 := fun w hw ↦ by
      have ha := hsub (c₁ • v₁) (by simp [hv₁])
      have hb := hsub (c₁ • v₁ + w) (by simp [hv₁, hw])
      rw [map_add, ha] at hb; exact add_left_cancel (hb.trans (add_zero _).symm)
    have hsmul : (φ₂ v₁) • φ₁ = φ₂ := by
      ext w; have hw₂ := hker (w - (φ₁ w) • v₁) (by simp [hv₁])
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hw₂; simpa [mul_comm] using hw₂.symm
    have ha0 : φ₂ v₁ ≠ 0 := fun hz ↦ by rw [hz, zero_smul] at hsmul; exact h₂ hsmul.symm
    refine ⟨Units.mk0 (φ₂ v₁) ha0, hsmul, ?_⟩
    have hc := hsub (c₁ • v₁) (by simp [hv₁])
    rw [map_smul, smul_eq_mul] at hc; simpa [mul_comm] using hc
  · rintro ⟨a, rfl, rfl⟩; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.smul_apply, smul_eq_mul]
    exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ a.ne_zero h⟩

private lemma proj_dual_equiv_agHyperplanes {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Fintype V] [DecidableEq V] {φ₀ : Module.Dual F V} (hφ₀ : φ₀ ≠ 0) :
    let _ : Finite (Module.Dual F V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    let _ : Fintype (ℙ F (Module.Dual F V)) := Fintype.ofFinite (ℙ F (Module.Dual F V))
    let p₀ : ℙ F (Module.Dual F V) := Projectivization.mk F φ₀ hφ₀
    ∃ e : ({p : ℙ F (Module.Dual F V) // p ≠ p₀} × F) ≃ agHyperplanesNonParallel F V φ₀,
      ∀ (p : {p : ℙ F (Module.Dual F V) // p ≠ p₀}) (c : F) (x : V),
        x ∈ (e (p, c)).val ↔ p.val.rep x = c := by
  classical
  have : Finite (Module.Dual F V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (ℙ F (Module.Dual F V)) := Fintype.ofFinite (ℙ F (Module.Dual F V))
  let p₀ : ℙ F (Module.Dual F V) := Projectivization.mk F φ₀ hφ₀
  let f : ({p : ℙ F (Module.Dual F V) // p ≠ p₀} × F) → agHyperplanesNonParallel F V φ₀ :=
    fun ⟨p, c⟩ ↦ ⟨Finset.univ.filter (fun x : V ↦ p.val.rep x = c), by
      rw [mem_agHyperplanesNonParallel_iff]
      refine ⟨p.val.rep, c, p.val.rep_ne_zero, fun ⟨a, ha⟩ ↦ p.property ?_, rfl⟩
      rw [← p.val.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' F p.val.rep φ₀ p.val.rep_ne_zero hφ₀).mpr ⟨a, ha.symm⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun ⟨p₁, c₁⟩ ⟨p₂, c₂⟩ h ↦ ?_, fun ⟨β, hβ⟩ ↦ ?_⟩
    · have heq : Finset.univ.filter (fun x : V ↦ p₁.val.rep x = c₁) =
          Finset.univ.filter (fun x : V ↦ p₂.val.rep x = c₂) := congrArg Subtype.val h
      obtain ⟨a, haφ, hac⟩ := (hyperplane_eq_iff p₁.val.rep_ne_zero p₂.val.rep_ne_zero).mp heq
      have hp : p₁ = p₂ := Subtype.ext <| by
        rw [← p₁.val.mk_rep, ← p₂.val.mk_rep, Projectivization.mk_eq_mk_iff]
        exact ⟨a⁻¹, by rw [← haφ, ← Units.smul_def, inv_smul_smul]⟩
      subst hp
      have ha1 : (a : F) = 1 := by
        have hnz : ∃ v : V, p₁.val.rep v ≠ 0 := by
          by_contra h0; push Not at h0; exact p₁.val.rep_ne_zero (LinearMap.ext h0)
        obtain ⟨v, hv⟩ := hnz
        have hv' := congrArg (fun (ψ : Module.Dual F V) ↦ ψ v) haφ
        simp only [LinearMap.smul_apply, smul_eq_mul] at hv'
        exact mul_right_cancel₀ hv (hv'.trans (one_mul _).symm)
      rw [ha1, one_mul] at hac; exact Prod.ext rfl hac
    · rcases mem_agHyperplanesNonParallel_iff.mp hβ with ⟨φ, c, hφ, hnot, rfl⟩
      let p : ℙ F (Module.Dual F V) := Projectivization.mk F φ hφ
      have hp : p ≠ p₀ := fun hp0 ↦ by
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F φ φ₀ hφ hφ₀).mp hp0
        exact hnot ⟨a, ha.symm⟩
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F φ hφ
      refine ⟨(⟨p, hp⟩, (a : F) * c), Subtype.ext ?_⟩
      change Finset.univ.filter (fun x : V ↦ p.rep x = (a : F) * c) =
        Finset.univ.filter (fun x : V ↦ φ x = c)
      rw [← ha, Units.smul_def]
      exact ((hyperplane_eq_iff hφ (smul_ne_zero a.ne_zero hφ)).mpr ⟨a, rfl, rfl⟩).symm
  refine ⟨Equiv.ofBijective f hf_bij, fun p c x ↦ ?_⟩
  change x ∈ Finset.univ.filter (fun z : V ↦ p.val.rep z = c) ↔ p.val.rep x = c
  simp

private lemma pair_count_agHyperplanes {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Fintype V] [DecidableEq V] {φ₀ : Module.Dual F V} (hφ₀ : φ₀ ≠ 0)
    (hdim_dual : Module.finrank F (Module.Dual F V) = Module.finrank F V)
    (hdim_pos : 1 ≤ Module.finrank F V) {x y : V} (hxy : x - y ≠ 0) :
    let _ : Finite (Module.Dual F V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    let _ : Fintype (ℙ F (Module.Dual F V)) := Fintype.ofFinite (ℙ F (Module.Dual F V))
    let p₀ : ℙ F (Module.Dual F V) := Projectivization.mk F φ₀ hφ₀
    let ann : Submodule F (Module.Dual F V) := LinearMap.ker (Module.Dual.eval F V (x - y))
    (by classical exact (Finset.univ.filter fun b : agHyperplanesNonParallel F V φ₀ ↦
        x ∈ b.val ∧ y ∈ b.val).card) =
      (by classical exact (Finset.univ.filter fun p : {p : ℙ F (Module.Dual F V) // p ≠ p₀} ↦
        p.val ∈ ann.projectivization).card) ∧
      (by classical exact (Finset.univ.filter fun p : ℙ F (Module.Dual F V) ↦
        p ∈ ann.projectivization).card) =
        ∑ i ∈ Finset.range (Module.finrank F V - 1), Fintype.card F ^ i := by
  classical
  have : Finite (Module.Dual F V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (ℙ F (Module.Dual F V)) := Fintype.ofFinite (ℙ F (Module.Dual F V))
  let p₀ : ℙ F (Module.Dual F V) := Projectivization.mk F φ₀ hφ₀
  let ann : Submodule F (Module.Dual F V) := LinearMap.ker (Module.Dual.eval F V (x - y))
  obtain ⟨e, he⟩ := proj_dual_equiv_agHyperplanes hφ₀
  have hann_dim : Module.finrank F ann = Module.finrank F V - 1 := by
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero F hxy
    have hrange : Module.finrank F (LinearMap.range (Module.Dual.eval F V (x - y))) = 1 := by
      have htop : LinearMap.range (Module.Dual.eval F V (x - y)) = ⊤ := by
        rw [eq_top_iff]; refine fun a _ ↦ ⟨(a * (ψ (x - y))⁻¹) • ψ, ?_⟩
        rw [map_smul, smul_eq_mul, Module.Dual.eval_apply, mul_assoc, inv_mul_cancel₀ hψ, mul_one]
      rw [htop, finrank_top, Module.finrank_self]
    have hadd := LinearMap.finrank_range_add_finrank_ker (Module.Dual.eval F V (x - y))
    rw [hdim_dual, hrange] at hadd; change 1 + Module.finrank F ann = Module.finrank F V at hadd
    omega
  have hbij : (Finset.univ.filter fun b : agHyperplanesNonParallel F V φ₀ ↦
      x ∈ b.val ∧ y ∈ b.val).card =
      (Finset.univ.filter fun p : {p : ℙ F (Module.Dual F V) // p ≠ p₀} ↦
        p.val ∈ ann.projectivization).card := by
    refine Finset.card_bij (fun b _ ↦ (e.symm b).1) ?_ ?_ ?_
    · intro b hb; rw [Finset.mem_filter] at hb ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      have hmem1 : x ∈ (e (e.symm b)).val := by rw [e.apply_symm_apply]; exact hb.2.1
      have hmem2 : y ∈ (e (e.symm b)).val := by rw [e.apply_symm_apply]; exact hb.2.2
      have hx : (e.symm b).1.val.rep x = (e.symm b).2 := (he (e.symm b).1 (e.symm b).2 x).mp hmem1
      have hy : (e.symm b).1.val.rep y = (e.symm b).2 := (he (e.symm b).1 (e.symm b).2 y).mp hmem2
      rw [← (e.symm b).1.val.mk_rep, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker,
        Module.Dual.eval_apply, map_sub, hx, hy, sub_self]
    · intro b₁ hb₁ b₂ hb₂ h1; rw [Finset.mem_filter] at hb₁ hb₂
      have hmem1 : x ∈ (e (e.symm b₁)).val := by rw [e.apply_symm_apply]; exact hb₁.2.1
      have hmem2 : x ∈ (e (e.symm b₂)).val := by rw [e.apply_symm_apply]; exact hb₂.2.1
      have hc₁ : (e.symm b₁).2 = (e.symm b₁).1.val.rep x := ((he _ _ x).mp hmem1).symm
      have hc₂ : (e.symm b₂).2 = (e.symm b₂).1.val.rep x := ((he _ _ x).mp hmem2).symm
      exact e.symm.injective (Prod.ext h1 (hc₁.trans (by rw [h1]; exact hc₂.symm)))
    · intro p hp; rw [Finset.mem_filter] at hp
      refine ⟨e (p, p.val.rep x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        congrArg Prod.fst (e.symm_apply_apply (p, p.val.rep x))⟩
      have hker : p.val.rep (x - y) = 0 := by
        rw [← p.val.mk_rep, Submodule.mk_mem_projectivization_iff] at hp; exact hp.2
      rw [map_sub, sub_eq_zero] at hker
      exact ⟨(he p (p.val.rep x) x).mpr rfl, (he p (p.val.rep x) y).mpr hker.symm⟩
  have htot : (Finset.univ.filter fun p : ℙ F (Module.Dual F V) ↦ p ∈ ann.projectivization).card =
      ∑ i ∈ Finset.range (Module.finrank F V - 1), Fintype.card F ^ i := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Projectivization.natCard_projectivization_submodule hann_dim]
  exact ⟨hbij, htot⟩

/-- Deleting a parallel class of hyperplanes determined by `φ₀ ≠ 0` in `AG(n, q)` (`n ≥ 2`)
produces a group divisible design with `m = q` groups of size `q ^ (n - 1)`, block size
`q ^ (n - 1)`, replication number `∑ i ∈ Finset.Ico 1 n, q ^ i`, and pair concurrences
`lam₁ = ∑ i ∈ Finset.Ico 1 (n - 1), q ^ i` and `lam₂ = ∑ i ∈ Finset.range (n - 1), q ^ i`. -/
theorem isGroupDivisibleDesign_agHyperplanesNonParallel {F V : Type*} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    {φ₀ : Module.Dual F V} (hn : 2 ≤ Module.finrank F V) (hφ₀ : φ₀ ≠ 0) :
    let q := Fintype.card F
    let n := Module.finrank F V
    IsGroupDivisibleDesign φ₀
      (incidenceMatrix (fun b : agHyperplanesNonParallel F V φ₀ ↦ b.val))ᵀ
      (∑ i ∈ Finset.Ico 1 n, q ^ i) (q ^ (n - 1))
      (∑ i ∈ Finset.Ico 1 (n - 1), q ^ i) (∑ i ∈ Finset.range (n - 1), q ^ i)
      q (q ^ (n - 1)) := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F V
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hdim_dual : Module.finrank F (Module.Dual F V) = n :=
    (Module.finBasis F V).toDualEquiv.finrank_eq.symm
  have : Finite (Module.Dual F V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (ℙ F (Module.Dual F V)) := Fintype.ofFinite (ℙ F (Module.Dual F V))
  let p₀ : ℙ F (Module.Dual F V) := Projectivization.mk F φ₀ hφ₀
  obtain ⟨e, he⟩ := proj_dual_equiv_agHyperplanes hφ₀
  have hcard_proj : Fintype.card (ℙ F (Module.Dual F V)) = ∑ i ∈ Finset.range n, q ^ i := by
    rw [Projectivization.card_eq_geomSum, hdim_dual]
  have hsum_split : ∑ i ∈ Finset.range n, q ^ i = 1 + ∑ i ∈ Finset.Ico 1 n, q ^ i := by
    have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), pow_zero]
  refine
    { isZeroOne := (isZeroOneMatrix_incidenceMatrix _).transpose
      card_groups := rfl
      two_le_n := le_trans hq (Nat.le_self_pow (by omega) _)
      card_fiber := fun c ↦ by
        have hc := card_filter_dual_eq hφ₀ (rfl : Module.finrank F V = n) c
        convert hc using 2; ext x; simp
      row_sum := fun x ↦ ?_
      col_sum := fun b ↦ ?_
      same_group_pair := fun x y hxy hg ↦ ?_
      diff_group_pair := fun x y hg ↦ ?_ }
  · have hcount : (Finset.univ.filter fun b : agHyperplanesNonParallel F V φ₀ ↦ x ∈ b.val).card =
        ∑ i ∈ Finset.Ico 1 n, q ^ i := by
      have hbij : (Finset.univ.filter fun b : agHyperplanesNonParallel F V φ₀ ↦ x ∈ b.val).card =
          Fintype.card {p : ℙ F (Module.Dual F V) // p ≠ p₀} := by
        rw [← Finset.card_univ (α := {p : ℙ F (Module.Dual F V) // p ≠ p₀})]
        refine Finset.card_bij (fun b _ ↦ (e.symm b).1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro b₁ hb₁ b₂ hb₂ h1
          have hmem₁ : x ∈ (e (e.symm b₁)).val := by
            rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hb₁).2
          have hmem₂ : x ∈ (e (e.symm b₂)).val := by
            rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hb₂).2
          have hc₁ : (e.symm b₁).2 = (e.symm b₁).1.val.rep x := ((he _ _ x).mp hmem₁).symm
          have hc₂ : (e.symm b₂).2 = (e.symm b₂).1.val.rep x := ((he _ _ x).mp hmem₂).symm
          exact e.symm.injective (Prod.ext h1 (hc₁.trans (by rw [h1]; exact hc₂.symm)))
        · intro p _
          refine ⟨e (p, p.val.rep x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he p _ x).mpr rfl⟩,
            congrArg Prod.fst (e.symm_apply_apply (p, p.val.rep x))⟩
      rw [hbij, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard_proj, hsum_split]; omega
    calc ∑ j : agHyperplanesNonParallel F V φ₀,
          (incidenceMatrix (fun b : agHyperplanesNonParallel F V φ₀ ↦ b.val))ᵀ x j
        = ∑ j : agHyperplanesNonParallel F V φ₀, if x ∈ j.val then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ BlockIncidence.incidenceMatrix_apply ℝ _ j x
      _ = ((Finset.univ.filter fun b : agHyperplanesNonParallel F V φ₀ ↦ x ∈ b.val).card : ℝ) := by
            rw [Finset.sum_boole]
      _ = ((∑ i ∈ Finset.Ico 1 n, q ^ i : ℕ) : ℝ) := by rw [hcount]
  · have hcol := BlockIncidence.sum_incidenceMatrix_row ℝ
      (fun b : agHyperplanesNonParallel F V φ₀ ↦ b.val) b
    rcases mem_agHyperplanesNonParallel_iff.mp b.property with ⟨φ, c, hφ, _, hb⟩
    have hcard : b.val.card = q ^ (n - 1) := by
      have hc := card_filter_dual_eq hφ (rfl : Module.finrank F V = n) c
      rw [← hb]; exact hc
    change ∑ x : V, BlockIncidence.incidenceMatrix ℝ
      (fun b : agHyperplanesNonParallel F V φ₀ ↦ b.val) b x = ((q ^ (n - 1) : ℕ) : ℝ)
    rw [hcol, hcard]
  · obtain ⟨hbij, htot⟩ := pair_count_agHyperplanes hφ₀ hdim_dual (by omega) (sub_ne_zero.mpr hxy)
    let ann : Submodule F (Module.Dual F V) := LinearMap.ker (Module.Dual.eval F V (x - y))
    have hp₀_ann : p₀ ∈ ann.projectivization := by
      rw [Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker, Module.Dual.eval_apply,
        map_sub, hg, sub_self]
    have hann_count : (Finset.univ.filter fun p : {p : ℙ F (Module.Dual F V) // p ≠ p₀} ↦
        p.val ∈ ann.projectivization).card + 1 =
        (Finset.univ.filter fun p : ℙ F (Module.Dual F V) ↦ p ∈ ann.projectivization).card := by
      have hmap : ((Finset.univ.filter fun p : {p : ℙ F (Module.Dual F V) // p ≠ p₀} ↦
          p.val ∈ ann.projectivization).map ⟨Subtype.val, Subtype.val_injective⟩) =
          (Finset.univ.filter fun p : ℙ F (Module.Dual F V) ↦
            p ∈ ann.projectivization).erase p₀ := by ext p; simp [and_comm]
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap,
        Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀_ann⟩)]
    have hsplit2 : ∑ i ∈ Finset.range (n - 1), q ^ i = 1 + ∑ i ∈ Finset.Ico 1 (n - 1), q ^ i := by
      have hrange : Finset.range (n - 1) = insert 0 (Finset.Ico 1 (n - 1)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp), pow_zero]
    have hpair_eq : (Finset.univ.filter fun b : agHyperplanesNonParallel F V φ₀ ↦
        x ∈ b.val ∧ y ∈ b.val).card = ∑ i ∈ Finset.Ico 1 (n - 1), q ^ i := by
      have h1 : (Finset.univ.filter fun b : agHyperplanesNonParallel F V φ₀ ↦
          x ∈ b.val ∧ y ∈ b.val).card + 1 = ∑ i ∈ Finset.range (n - 1), q ^ i := by
        calc (Finset.univ.filter fun b : agHyperplanesNonParallel F V φ₀ ↦
              x ∈ b.val ∧ y ∈ b.val).card + 1
            = (Finset.univ.filter fun p : {p : ℙ F (Module.Dual F V) // p ≠ p₀} ↦
                p.val ∈ ann.projectivization).card + 1 := by rw [hbij]
          _ = (Finset.univ.filter fun p : ℙ F (Module.Dual F V) ↦
                p ∈ ann.projectivization).card := hann_count
          _ = ∑ i ∈ Finset.range (n - 1), q ^ i := htot
      omega
    have hterm := transpose_mul_incidenceMatrix_apply
      (fun b : agHyperplanesNonParallel F V φ₀ ↦ b.val) x y
    rw [hpair_eq] at hterm; simpa using hterm
  · obtain ⟨hbij, htot⟩ := pair_count_agHyperplanes hφ₀ hdim_dual (by omega)
      (sub_ne_zero.mpr (fun h ↦ hg (congrArg φ₀ h)))
    let ann : Submodule F (Module.Dual F V) := LinearMap.ker (Module.Dual.eval F V (x - y))
    have hp₀_not_ann : p₀ ∉ ann.projectivization := by
      rw [Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker, Module.Dual.eval_apply,
        map_sub, sub_eq_zero]; exact hg
    have hann_count : (Finset.univ.filter fun p : {p : ℙ F (Module.Dual F V) // p ≠ p₀} ↦
        p.val ∈ ann.projectivization).card =
        (Finset.univ.filter fun p : ℙ F (Module.Dual F V) ↦ p ∈ ann.projectivization).card := by
      have hmap : ((Finset.univ.filter fun p : {p : ℙ F (Module.Dual F V) // p ≠ p₀} ↦
          p.val ∈ ann.projectivization).map ⟨Subtype.val, Subtype.val_injective⟩) =
          Finset.univ.filter fun p : ℙ F (Module.Dual F V) ↦ p ∈ ann.projectivization := by
        ext p; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists]
        refine ⟨fun ⟨_, _, ha, heq⟩ ↦ heq ▸ ha,
          fun hp ↦ ⟨p, fun h ↦ hp₀_not_ann (h ▸ hp), hp, rfl⟩⟩
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
    have hterm := transpose_mul_incidenceMatrix_apply
      (fun b : agHyperplanesNonParallel F V φ₀ ↦ b.val) x y
    rw [hbij, hann_count, htot] at hterm; simpa using hterm

/-- Geometric sum identity `(q - 1) * (∑ i ∈ Finset.range m, q ^ i) = q ^ m - 1` for `1 ≤ q`. -/
lemma mul_sum_range_eq_pow_sub_one {q m : ℕ} (hq : 1 ≤ q) :
    (q - 1) * (∑ i ∈ Finset.range m, q ^ i) = q ^ m - 1 := by
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q hq; zify [hq, h1]; rw [mul_comm, geom_sum_mul]

/-- Quotient form `∑ i ∈ Finset.range m, q ^ i = (q ^ m - 1) / (q - 1)` for `2 ≤ q`. -/
lemma sum_range_eq_pow_sub_one_div {q m : ℕ} (hq : 2 ≤ q) :
    ∑ i ∈ Finset.range m, q ^ i = (q ^ m - 1) / (q - 1) := by
  rw [← mul_sum_range_eq_pow_sub_one (by omega), Nat.mul_div_cancel_left _ (by omega)]

/-- Geometric sum identity `(q - 1) * (∑ i ∈ Finset.Ico 1 m, q ^ i) = q ^ m - q` for `1 ≤ q`
and `1 ≤ m`. -/
lemma mul_sum_Ico_one_eq_pow_sub {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (q - 1) * (∑ i ∈ Finset.Ico 1 m, q ^ i) = q ^ m - q := by
  have hsplit : ∑ i ∈ Finset.range m, q ^ i = 1 + ∑ i ∈ Finset.Ico 1 m, q ^ i := by
    have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), pow_zero]
  have hpow : q ≤ q ^ m := Nat.le_self_pow (by omega) q
  have hfull := mul_sum_range_eq_pow_sub_one (m := m) hq
  rw [hsplit, Nat.mul_add, mul_one] at hfull; omega

/-- Quotient form `∑ i ∈ Finset.Ico 1 m, q ^ i = (q ^ m - q) / (q - 1)` for `2 ≤ q` and `1 ≤ m`.
-/
lemma sum_Ico_one_eq_pow_sub_div {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Ico 1 m, q ^ i = (q ^ m - q) / (q - 1) := by
  rw [← mul_sum_Ico_one_eq_pow_sub (by omega) hm, Nat.mul_div_cancel_left _ (by omega)]

/-- Relation `∑ i ∈ Finset.range (n - 1), q ^ i = (∑ i ∈ Finset.Ico 1 (n - 1), q ^ i) + 1` for
`2 ≤ n`. -/
lemma sum_range_eq_sum_Ico_one_add_one {q n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ Finset.range (n - 1), q ^ i = (∑ i ∈ Finset.Ico 1 (n - 1), q ^ i) + 1 := by
  have hrange : Finset.range (n - 1) = insert 0 (Finset.Ico 1 (n - 1)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), pow_zero, add_comm]

/-- Prime-power existence theorem for `AG(n, q)` hyperplane parallel-class GDDs: for every prime
power `q` and `n ≥ 2`, there exists a GDD with `q^n` points, `q^2 * lam₂` blocks, `m = q` groups
of size `q^(n - 1)`, block size `q^(n - 1)`, `r = ∑ i ∈ Finset.Ico 1 n, q ^ i`,
`lam₁ = ∑ i ∈ Finset.Ico 1 (n - 1), q ^ i`, and `lam₂ = lam₁ + 1`. -/
theorem exists_isGroupDivisibleDesign_ag_hyperplane {q n : ℕ} (hq : IsPrimePow q) (hn : 2 ≤ n) :
    ∃ (X ι B : Type) (_ : Fintype X) (_ : Fintype ι) (_ : Fintype B) (_ : DecidableEq ι)
      (gp : X → ι) (M : Matrix B X ℝ),
      Fintype.card X = q ^ n ∧
      Fintype.card B = q ^ 2 * (∑ i ∈ Finset.range (n - 1), q ^ i) ∧
      (∑ i ∈ Finset.range (n - 1), q ^ i) = (∑ i ∈ Finset.Ico 1 (n - 1), q ^ i) + 1 ∧
      IsGroupDivisibleDesign gp Mᵀ (∑ i ∈ Finset.Ico 1 n, q ^ i) (q ^ (n - 1))
        (∑ i ∈ Finset.Ico 1 (n - 1), q ^ i) (∑ i ∈ Finset.range (n - 1), q ^ i)
        q (q ^ (n - 1)) := by
  classical
  obtain ⟨F, _, _, _, hcardF⟩ := exists_finiteField_of_isPrimePow hq
  let V := Fin n → F
  let _ : Fintype V := inferInstance
  have hVdim : Module.finrank F V = n := by
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  let φ₀ : Module.Dual F V := LinearMap.proj (⟨0, by omega⟩ : Fin n)
  have hφ₀ : φ₀ ≠ 0 := fun h ↦ by
    have h1 := LinearMap.congr_fun h (fun _ ↦ (1 : F))
    change (1 : F) = 0 at h1; exact one_ne_zero h1
  have hGDD := isGroupDivisibleDesign_agHyperplanesNonParallel (F := F) (V := V)
    (hVdim.symm ▸ hn) hφ₀
  rw [hVdim, hcardF] at hGDD
  have hcardX : Fintype.card V = q ^ n := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V), hVdim, hcardF]
  have hcardB : Fintype.card (agHyperplanesNonParallel F V φ₀) =
      q ^ 2 * (∑ i ∈ Finset.range (n - 1), q ^ i) := by
    have hdim_dual : Module.finrank F (Module.Dual F V) = n :=
      (Module.finBasis F V).toDualEquiv.finrank_eq.symm.trans hVdim
    have : Finite (Module.Dual F V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    let _ : Fintype (ℙ F (Module.Dual F V)) := Fintype.ofFinite (ℙ F (Module.Dual F V))
    obtain ⟨e, _⟩ := proj_dual_equiv_agHyperplanes hφ₀
    have hcard_e := Fintype.card_congr e; rw [Fintype.card_coe] at hcard_e
    rw [Fintype.card_coe, ← hcard_e, Fintype.card_prod, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Projectivization.card_eq_geomSum, hdim_dual, hcardF]
    have hsplit : ∑ i ∈ Finset.range n, q ^ i = 1 + ∑ i ∈ Finset.Ico 1 n, q ^ i := by
      have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp), pow_zero]
    have hshift : ∑ i ∈ Finset.Ico 1 n, q ^ i = q * ∑ i ∈ Finset.range (n - 1), q ^ i := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add, pow_one]
    rw [hsplit, Nat.add_sub_cancel_left, hshift]; ring
  exact ⟨V, F, agHyperplanesNonParallel F V φ₀, inferInstance, inferInstance, inferInstance,
    inferInstance, φ₀, incidenceMatrix (fun b : agHyperplanesNonParallel F V φ₀ ↦ b.val),
    hcardX, hcardB, sum_range_eq_sum_Ico_one_add_one hn, hGDD⟩

end AGHyperplanes

end BlockDesign

/-! ### Section 6: Concrete Positive and Negative Witnesses -/

namespace BlockDesign

section GeometricGDDWitnesses

/-- Concrete orthogonal-array witness `GD_{0, 1}(4, 3; 12)` from `BlockDesign.fieldOABlocks` over
`ZMod 3`. -/
theorem isGroupDivisibleDesign_fieldOABlocks_zmodThree :
    IsGroupDivisibleDesign (Prod.fst : Option (ZMod 3) × ZMod 3 → Option (ZMod 3))
      (incidenceMatrix (fieldOABlocks (ZMod 3)))ᵀ 3 4 0 1 4 3 := by
  simpa [ZMod.card] using isGroupDivisibleDesign_fieldOABlocks (ZMod 3)

/-- Concrete hyperplane parallel-class witness `GD_{0, 1}(3, 3; 9)` in `AG(2, 3)` on
`Fin 2 → ZMod 3` with `φ₀ = LinearMap.proj 0`. -/
theorem isGroupDivisibleDesign_agHyperplanesNonParallel_zmodThree_finTwo :
    let φ₀ : Module.Dual (ZMod 3) (Fin 2 → ZMod 3) := LinearMap.proj 0
    IsGroupDivisibleDesign φ₀
      (incidenceMatrix (fun b : agHyperplanesNonParallel (ZMod 3) (Fin 2 → ZMod 3) φ₀ ↦ b.val))ᵀ
      3 3 0 1 3 3 := by
  intro φ₀
  have hdim : Module.finrank (ZMod 3) (Fin 2 → ZMod 3) = 2 := by
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hφ₀ : φ₀ ≠ 0 := fun h ↦ by
    have h1 := LinearMap.congr_fun h (fun _ ↦ (1 : ZMod 3))
    change (1 : ZMod 3) = 0 at h1; exact one_ne_zero h1
  have h := isGroupDivisibleDesign_agHyperplanesNonParallel (F := ZMod 3)
    (V := Fin 2 → ZMod 3) (hdim.symm ▸ le_rfl) hφ₀
  rw [hdim, ZMod.card] at h; simpa using h

/-- Negative witness when the `(0, 1, k)`-intersection condition fails: partitioning `Fin 4` into
two groups of size `2` via `x ↦ x.1 / 2` and taking the `(4, 3, 2)`-BIBD of all `3`-subsets
yields blocks meeting a group in `2` points, so the filtered blocks do not form a
`GD_{0, 1}(3, 2; 4)`. -/
theorem not_isGroupDivisibleDesign_powersetCard_three_finFour :
    let g : Fin 4 → Fin 2 := fun x ↦ ⟨x.val / 2, by omega⟩
    let B' := ((Finset.univ : Finset (Fin 4)).powersetCard 3).filter
      fun β ↦ ¬ ∃ i : Fin 2, ∀ x ∈ β, g x = i
    ∀ r lam₁ : ℕ, ¬ IsGroupDivisibleDesign g (incidenceMatrix (fun b : B' ↦ b.val))ᵀ
      r 3 lam₁ 1 2 2 := by
  intro g B' r lam₁ h
  have hdiff := h.diff_group_pair 0 2 (by decide)
  have hval : ((incidenceMatrix (fun b : B' ↦ b.val))ᵀ *
      (incidenceMatrix (fun b : B' ↦ b.val))ᵀᵀ) 0 2 = (2 : ℝ) := by
    rw [Matrix.transpose_transpose, transpose_mul_incidenceMatrix_apply]
    have hcount : (Finset.univ.filter fun b : B' ↦ (0 : Fin 4) ∈ b.val ∧ (2 : Fin 4) ∈ b.val).card =
        2 := by decide
    rw [hcount]; norm_num
  rw [hval] at hdiff; norm_num at hdiff

/-- Negative witness when fiber sizes are non-constant: partitioning `Fin 3` into groups of size
`2` and `1` via `i ↦ if i.1 < 2 then 0 else 1` cannot support a group divisible design for any
parameters. -/
theorem not_isGroupDivisibleDesign_nonConst_finThree :
    let g : Fin 3 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
    ∀ {b : Type*} [Fintype b] (M : Matrix (Fin 3) b ℝ) (r k lam₁ lam₂ m n : ℕ),
      ¬ IsGroupDivisibleDesign g M r k lam₁ lam₂ m n := by
  intro g b _ M r k lam₁ lam₂ m n h
  have h0 := h.card_fiber 0; have h1 := h.card_fiber 1
  have hc0 : (Finset.univ.filter fun x : Fin 3 ↦ g x = 0).card = 2 := by decide
  have hc1 : (Finset.univ.filter fun x : Fin 3 ↦ g x = 1).card = 1 := by decide
  omega

end GeometricGDDWitnesses
end BlockDesign
