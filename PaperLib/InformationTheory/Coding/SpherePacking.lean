module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.InformationSet

/-!
# Hamming Spheres, Covering Radius, Syndrome Decoding, and Sphere-Packing Bounds

This module develops sphere packing, covering radius, perfect codes, syndrome and coset-leader
decoding, and the Gilbert and Varshamov–Gilbert bounds on `Mathlib` and `TauCeti` carriers:
1. **Hamming spheres, balls, and exact volumes**: `TauCeti.hammingSphere`, `TauCeti.hammingBall`,
   `TauCeti.hammingSphereVolume`, `TauCeti.hammingBallVolume`, sphere decomposition, and exact
   center-independent cardinalities.
2. **Covering radius, sphere-packing bound, and perfect codes**: `TauCeti.hammingDistInf`,
   `TauCeti.coveringRadius`, `TauCeti.IsPerfectCode`, ball disjointness and unique decoding for
   `2 * t + 1 ≤ C.hammingMinDist`, sphere-packing and covering bounds, perfect-code equivalences
   and exact parameters, and `[Nontrivial]` witnesses on `Fin 3 → ZMod 2`.
3. **Syndrome decoding, coset leaders, and redundancy bound**: `TauCeti.LinearCode.cosetWeight`,
   `TauCeti.LinearCode.IsCosetLeader`, syndrome quotient equivalence, attainment and weight-`≤ t`
   uniqueness of coset leaders, and `coveringRadius ≤ n - dim C`.
4. **Nonlinear Gilbert and linear Varshamov–Gilbert bounds**: maximal-packing nonlinear existence
   and parity-check column construction of `k`-dimensional linear codes of minimum weight `≥ d`.

## Main declarations
* `TauCeti.hammingSphere`, `TauCeti.hammingBall`, `TauCeti.hammingSphereVolume`,
  `TauCeti.hammingBallVolume`, `TauCeti.hammingBall_eq_biUnion_hammingSphere`,
  `TauCeti.card_hammingSphere`, `TauCeti.card_hammingBall`,
  `TauCeti.sum_hammingSphereVolume_eq_pow`, `TauCeti.hammingBallVolume_self`.
* `TauCeti.hammingDistInf`, `TauCeti.coveringRadius`, `TauCeti.IsPerfectCode`,
  `TauCeti.two_mul_add_one_le_hammingMinDist_iff_pairwiseDisjoint`,
  `TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist`,
  `TauCeti.hammingDist_lt_of_mem_hammingBall_of_ne`,
  `TauCeti.natCard_mul_hammingBallVolume_le_pow_of_pairwiseDisjoint`,
  `TauCeti.sphere_packing_bound`, `TauCeti.coveringRadius_le_iff`,
  `TauCeti.pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le`,
  `TauCeti.isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq`,
  `TauCeti.isPerfectCode_iff_coveringRadius_le_and_pairwiseDisjoint`,
  `TauCeti.IsPerfectCode.hammingMinDist_eq`, `TauCeti.IsPerfectCode.coveringRadius_eq`,
  `TauCeti.isPerfectCode_repetitionCode_fin_three_zmod_two`,
  `TauCeti.not_isPerfectCode_singleParityCheckCode_fin_three_zmod_two`.
* `TauCeti.LinearCode.cosetWeight`, `TauCeti.LinearCode.IsCosetLeader`,
  `TauCeti.LinearCode.IsParityCheckMatrix.sub_mem_iff_mulVec_eq`,
  `TauCeti.LinearCode.IsParityCheckMatrix.syndromeQuotientEquiv`,
  `TauCeti.LinearCode.cosetWeight_mk_eq_hammingDistInf`,
  `TauCeti.LinearCode.exists_isCosetLeader_mk_eq`,
  `TauCeti.LinearCode.coveringRadius_eq_sSup_cosetWeight`,
  `TauCeti.LinearCode.eq_of_sub_mem_of_hammingNorm_le`,
  `TauCeti.LinearCode.exists_mem_hammingDist_le_card_sub_finrank`,
  `TauCeti.LinearCode.coveringRadius_le_card_sub_finrank`,
  `TauCeti.LinearCode.isCosetLeader_single_repetitionCode_fin_three_zmod_two`,
  `TauCeti.LinearCode.not_isCosetLeader_const_one_repetitionCode_fin_three_zmod_two`.
* `TauCeti.exists_code_gilbert_bound`, `TauCeti.LinearCode.exists_linearCode_varshamov_gilbert`,
  `TauCeti.LinearCode.exists_linearCode_hammingMinDist_varshamov_gilbert`.
-/

public section

open Finset Function Matrix Set

namespace TauCeti

/-! ### Hamming spheres, Hamming balls, and exact volume formulas -/

section CombinatorialVolumes
/-- The combinatorial sphere volume $V_q^\circ(n, r) = \binom{n}{r}(q - 1)^r$. -/
def hammingSphereVolume (q n r : ℕ) : ℕ := n.choose r * (q - 1) ^ r

/-- The combinatorial closed-ball volume $V_q(n, r) = \sum_{j = 0}^r \binom{n}{j}(q - 1)^j$. -/
def hammingBallVolume (q n r : ℕ) : ℕ := ∑ j ∈ Finset.range (r + 1), n.choose j * (q - 1) ^ j

/-- Definitional expansion of `TauCeti.hammingSphereVolume`. -/
theorem hammingSphereVolume_def (q n r : ℕ) :
    hammingSphereVolume q n r = n.choose r * (q - 1) ^ r := by rfl

/-- Definitional expansion of `TauCeti.hammingBallVolume`. -/
theorem hammingBallVolume_def (q n r : ℕ) :
    hammingBallVolume q n r = ∑ j ∈ Finset.range (r + 1), n.choose j * (q - 1) ^ j := by rfl

/-- Expresses `hammingBallVolume q n r` as the sum of combinatorial sphere volumes up to `r`. -/
theorem hammingBallVolume_eq_sum_hammingSphereVolume (q n r : ℕ) :
    hammingBallVolume q n r = ∑ j ∈ Finset.range (r + 1), hammingSphereVolume q n j := by rfl

/-- At radius `0`, the combinatorial sphere volume is `1`. -/
@[simp, grind =] theorem hammingSphereVolume_zero_right (q n : ℕ) :
    hammingSphereVolume q n 0 = 1 := by simp [hammingSphereVolume_def]

/-- At radius `0`, the combinatorial closed-ball volume is `1`. -/
@[simp, grind =] theorem hammingBallVolume_zero_right (q n : ℕ) : hammingBallVolume q n 0 = 1 := by
  simp [hammingBallVolume_def]

/-- One-step recursion for the combinatorial closed-ball volume in the radius `r`. -/
@[simp, grind =] theorem hammingBallVolume_succ (q n r : ℕ) :
    hammingBallVolume q n (r + 1) =
      hammingBallVolume q n r + hammingSphereVolume q n (r + 1) := by
  rw [hammingBallVolume_eq_sum_hammingSphereVolume, hammingBallVolume_eq_sum_hammingSphereVolume]
  exact Finset.sum_range_succ _ (r + 1)

/-- The combinatorial sphere volume vanishes whenever the radius strictly exceeds the length. -/
theorem hammingSphereVolume_eq_zero_of_lt (q : ℕ) {n r : ℕ} (hr : n < r) :
    hammingSphereVolume q n r = 0 := by simp [hammingSphereVolume_def, Nat.choose_eq_zero_of_lt hr]

/-- The combinatorial closed-ball volume is strictly positive for all parameters `q`, `n`, `r`. -/
theorem hammingBallVolume_pos (q n r : ℕ) : 0 < hammingBallVolume q n r := by
  induction r with
  | zero => simp
  | succ r ih => rw [hammingBallVolume_succ]; omega

/-- The combinatorial closed-ball volume is monotone in the coordinate length `n`. -/
theorem hammingBallVolume_mono_length {q n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (r : ℕ) :
    hammingBallVolume q n₁ r ≤ hammingBallVolume q n₂ r := by
  rw [hammingBallVolume_def, hammingBallVolume_def]
  exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (Nat.choose_le_choose j hn)

/-- Binomial identity summing combinatorial sphere volumes up to `n` when `1 ≤ q`. -/
theorem sum_hammingSphereVolume_eq_pow {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), hammingSphereVolume q n j = q ^ n := by
  have hpow := add_pow (q - 1) 1 n; rw [Nat.sub_add_cancel hq] at hpow; rw [hpow]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [hammingSphereVolume_def, mul_comm]

/-- At radius `r = n`, the combinatorial closed-ball volume equals `q ^ n` when `1 ≤ q`. -/
@[simp] theorem hammingBallVolume_self {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    hammingBallVolume q n n = q ^ n := by
  rw [hammingBallVolume_eq_sum_hammingSphereVolume]; exact sum_hammingSphereVolume_eq_pow hq n

end CombinatorialVolumes

section SpheresAndBalls
variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- The Hamming sphere $S_{\mathrm{H}}(x, r) = \{y \in \alpha^\iota : d_{\mathrm{H}}(x, y) = r\}$
of radius `r` centered at `x`. -/
noncomputable def hammingSphere (x : ι → α) (r : ℕ) : Finset (ι → α) := by
  classical exact Finset.univ.filter fun y ↦ hammingDist x y = r

/-- Closed Hamming ball
$B_{\mathrm{H}}(x, r) = \{y \in \alpha^\iota : d_{\mathrm{H}}(x, y) \le r\}$ of radius `r`. -/
noncomputable def hammingBall (x : ι → α) (r : ℕ) : Finset (ι → α) := by
  classical exact Finset.univ.filter fun y ↦ hammingDist x y ≤ r

/-- Definitional expansion of `TauCeti.hammingSphere`. -/
theorem hammingSphere_def [DecidableEq ι] (x : ι → α) (r : ℕ) :
    hammingSphere x r = Finset.univ.filter fun y ↦ hammingDist x y = r := by
  ext y; unfold hammingSphere; simp

/-- Definitional expansion of `TauCeti.hammingBall`. -/
theorem hammingBall_def [DecidableEq ι] (x : ι → α) (r : ℕ) :
    hammingBall x r = Finset.univ.filter fun y ↦ hammingDist x y ≤ r := by
  ext y; unfold hammingBall; simp

/-- Membership characterization of `hammingSphere x r`: `y ∈ hammingSphere x r` if and only if
`hammingDist x y = r`. -/
@[simp, grind =] theorem mem_hammingSphere {x y : ι → α} {r : ℕ} :
    y ∈ hammingSphere x r ↔ hammingDist x y = r := by
  classical
  rw [hammingSphere_def]
  simp

/-- Membership characterization of `hammingBall x r`: `y ∈ hammingBall x r` if and only if
`hammingDist x y ≤ r`. -/
@[simp, grind =] theorem mem_hammingBall {x y : ι → α} {r : ℕ} :
    y ∈ hammingBall x r ↔ hammingDist x y ≤ r := by
  classical
  rw [hammingBall_def]
  simp

/-- The Hamming sphere of radius `0` centered at `x` is the singleton `{x}`. -/
@[simp] theorem hammingSphere_zero (x : ι → α) : hammingSphere x 0 = {x} := by ext y; simp [eq_comm]

/-- The closed Hamming ball of radius `0` centered at `x` is the singleton `{x}`. -/
@[simp] theorem hammingBall_zero (x : ι → α) : hammingBall x 0 = {x} := by ext y; simp [eq_comm]

/-- Every word belongs to every closed Hamming ball centered at itself. -/
theorem self_mem_hammingBall (x : ι → α) (r : ℕ) : x ∈ hammingBall x r := by simp

/-- A Hamming sphere of radius strictly exceeding the coordinate length is empty. -/
theorem hammingSphere_eq_empty_of_lt (x : ι → α) {r : ℕ} (hr : Fintype.card ι < r) :
    hammingSphere x r = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hy ↦
    ((mem_hammingSphere.mp hy).symm.trans_le hammingDist_le_card_fintype).not_gt hr

/-- A closed Hamming ball of radius at least the coordinate length is the entire word space. -/
theorem hammingBall_eq_univ_of_le [DecidableEq ι] (x : ι → α) {r : ℕ} (hr : Fintype.card ι ≤ r) :
    hammingBall x r = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun y ↦
    mem_hammingBall.mpr ((hammingDist_le_card_fintype (x := x) (y := y)).trans hr)

/-- Concentric Hamming spheres around `x` of distinct radii are pairwise disjoint. -/
theorem pairwiseDisjoint_hammingSphere (x : ι → α) (s : Set ℕ) :
    s.PairwiseDisjoint (hammingSphere x) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦
    hne ((mem_hammingSphere.mp hy₁).symm.trans (mem_hammingSphere.mp hy₂))

/-- Every closed Hamming ball of radius `r` decomposes into the concentric Hamming spheres of
radii `0, …, r`. -/
theorem hammingBall_eq_biUnion_hammingSphere (x : ι → α) (r : ℕ) :
    hammingBall x r = (Finset.range (r + 1)).biUnion (hammingSphere x) := by
  ext y; rw [mem_hammingBall, Finset.mem_biUnion]; simp

/-- Every Hamming sphere of radius `r` in `ι → α` has exact cardinality
`hammingSphereVolume (Fintype.card α) (Fintype.card ι) r`. -/
@[simp] theorem card_hammingSphere (x : ι → α) (r : ℕ) :
    (hammingSphere x r).card = hammingSphereVolume (Fintype.card α) (Fintype.card ι) r := by
  classical
  have hpart : hammingSphere x r = (Finset.univ.powersetCard r).biUnion fun E ↦
      Fintype.piFinset fun i ↦ if i ∈ E then Finset.univ.erase (x i) else {x i} := by
    ext y; rw [mem_hammingSphere, Finset.mem_biUnion]; constructor
    · intro hy
      refine ⟨Finset.univ.filter fun i ↦ x i ≠ y i,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hy⟩, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
      by_cases hi : x i ≠ y i
      · simp [hi, eq_comm]
      · push Not at hi; simp [hi]
    · rintro ⟨E, hE, hy⟩
      rw [Finset.mem_powersetCard] at hE; rw [Fintype.mem_piFinset] at hy
      have hfilter : (Finset.univ.filter fun i ↦ x i ≠ y i) = E := by
        ext i; specialize hy i
        by_cases hi : i ∈ E
        · simp only [hi, ↓reduceIte, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at hy
          simp [hi, Ne.symm hy]
        · simp only [hi, ↓reduceIte, Finset.mem_singleton] at hy; simp [hi, hy]
      rw [hammingDist, hfilter, hE.2]
  rw [hpart, Finset.card_biUnion]
  · have hfiber : ∀ E ∈ (Finset.univ : Finset ι).powersetCard r,
        (Fintype.piFinset fun i ↦ if i ∈ E then Finset.univ.erase (x i) else {x i}).card =
          (Fintype.card α - 1) ^ r := fun E hE ↦ by
      rw [Fintype.card_piFinset]
      have hcard : ∀ i : ι,
          (if i ∈ E then (Finset.univ.erase (x i)).card else ({x i} : Finset α).card) =
            if i ∈ E then Fintype.card α - 1 else 1 := fun i ↦ by
        split_ifs <;> simp [Finset.card_erase_of_mem]
      simp_rw [apply_ite Finset.card, hcard, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
      rw [(Finset.mem_powersetCard.mp hE).2]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      smul_eq_mul, hammingSphereVolume_def]
  · intro E₁ _ E₂ _ hne; refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne (Finset.ext fun i ↦ ?_)
    have h₁ := Fintype.mem_piFinset.mp hy₁ i; have h₂ := Fintype.mem_piFinset.mp hy₂ i
    by_cases hi₁ : i ∈ E₁ <;> by_cases hi₂ : i ∈ E₂ <;> simp_all

/-- Every closed Hamming ball of radius `r` in `ι → α` has exact cardinality
`hammingBallVolume (Fintype.card α) (Fintype.card ι) r`. -/
@[simp] theorem card_hammingBall (x : ι → α) (r : ℕ) :
    (hammingBall x r).card = hammingBallVolume (Fintype.card α) (Fintype.card ι) r := by
  rw [hammingBall_eq_biUnion_hammingSphere, Finset.card_biUnion]
  · simp [hammingBallVolume_eq_sum_hammingSphereVolume]
  · exact (pairwiseDisjoint_hammingSphere x _).subset (Set.subset_univ _)

end SpheresAndBalls

/-! ### Covering radius, ball disjointness, sphere-packing bound, and perfect codes -/

section CoveringAndPerfect
section DistInf
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- The minimum Hamming distance $d_{\mathrm{H}}(y, C) = \inf_{c \in C} d_{\mathrm{H}}(y, c)$
from a word `y` to a code `C` (equal to `0` when `C = ∅`). -/
noncomputable def hammingDistInf (y : ι → α) (C : Set (ι → α)) : ℕ := sInf ((hammingDist y) '' C)

/-- Definitional expansion of `TauCeti.hammingDistInf`. -/
theorem hammingDistInf_def (y : ι → α) (C : Set (ι → α)) :
    hammingDistInf y C = sInf ((hammingDist y) '' C) := by rfl

/-- The distance from any word to the empty code is `0` by convention. -/
@[simp] theorem hammingDistInf_empty (y : ι → α) : hammingDistInf y (∅ : Set (ι → α)) = 0 := by
  simp [hammingDistInf_def]

/-- The point-to-code distance `hammingDistInf y C` is at most `hammingDist y c` for every
`c ∈ C`. -/
theorem hammingDistInf_le {y c : ι → α} {C : Set (ι → α)} (hc : c ∈ C) :
    hammingDistInf y C ≤ hammingDist y c := by
  rw [hammingDistInf_def]; exact Nat.sInf_le ⟨c, hc, rfl⟩

/-- Every codeword `y ∈ C` has distance `0` to `C`. -/
theorem hammingDistInf_eq_zero_of_mem {y : ι → α} {C : Set (ι → α)} (hy : y ∈ C) :
    hammingDistInf y C = 0 :=
  Nat.eq_zero_of_le_zero ((hammingDistInf_le hy).trans_eq (hammingDist_self y))

/-- For a nonempty code `C`, the minimum distance `hammingDistInf y C` is attained by some
codeword `c ∈ C`. -/
theorem exists_mem_hammingDist_eq_hammingDistInf (y : ι → α) {C : Set (ι → α)} (hC : C.Nonempty) :
    ∃ c ∈ C, hammingDist y c = hammingDistInf y C := by
  rw [hammingDistInf_def]; exact Nat.sInf_mem (hC.image (hammingDist y))

/-- For a nonempty code `C`, `hammingDistInf y C ≤ r` holds if and only if some codeword `c ∈ C`
lies within Hamming distance `r` of `y`. -/
theorem hammingDistInf_le_iff {y : ι → α} {C : Set (ι → α)} (hC : C.Nonempty) {r : ℕ} :
    hammingDistInf y C ≤ r ↔ ∃ c ∈ C, hammingDist y c ≤ r := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, hdist⟩ ↦ (hammingDistInf_le hc).trans hdist⟩
  obtain ⟨c, hc, heq⟩ := exists_mem_hammingDist_eq_hammingDistInf y hC
  exact ⟨c, hc, heq.trans_le h⟩

/-- The point-to-code distance `hammingDistInf y C` never exceeds the coordinate length
`Fintype.card ι`. -/
theorem hammingDistInf_le_card (y : ι → α) (C : Set (ι → α)) :
    hammingDistInf y C ≤ Fintype.card ι := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · simp
  · exact (hammingDistInf_le hc).trans hammingDist_le_card_fintype

end DistInf

section FiniteAlphabet
variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- The covering radius $\rho(C) = \max_{y \in \alpha^\iota} d_{\mathrm{H}}(y, C)$ of a code
`C ⊆ ι → α` (set to `0` when `C` or `ι → α` is empty). -/
noncomputable def coveringRadius (C : Set (ι → α)) : ℕ := by
  classical exact if C.Nonempty then Finset.univ.sup fun y : ι → α ↦ hammingDistInf y C else 0

/-- Definitional characterization of `TauCeti.coveringRadius` via `sSup`. -/
theorem coveringRadius_def (C : Set (ι → α)) :
    coveringRadius C = by
      classical
      exact if C.Nonempty then sSup (Set.range fun y : ι → α ↦ hammingDistInf y C) else 0 := by
  classical
  unfold coveringRadius; split_ifs with hC
  · rcases isEmpty_or_nonempty (ι → α) with hEmpty | hNonempty
    · simp [Set.range_eq_empty]
    · refine le_antisymm (Finset.sup_le fun y _ ↦ le_csSup ?_ ⟨y, rfl⟩)
        (csSup_le (Set.range_nonempty _) ?_)
      · refine ⟨Fintype.card ι, ?_⟩; rintro _ ⟨z, rfl⟩; exact hammingDistInf_le_card z C
      · rintro _ ⟨y, rfl⟩
        exact Finset.le_sup (f := fun y : ι → α ↦ hammingDistInf y C) (mem_univ y)
  · rfl

/-- The covering radius of the empty code is `0` by convention. -/
@[simp]
theorem coveringRadius_empty : coveringRadius (∅ : Set (ι → α)) = 0 := by simp [coveringRadius_def]

/-- For a nonempty code `C`, the point-to-code distance of every word `y` is bounded above by
`coveringRadius C`. -/
theorem hammingDistInf_le_coveringRadius {C : Set (ι → α)} (hC : C.Nonempty) (y : ι → α) :
    hammingDistInf y C ≤ coveringRadius C := by
  classical
  rw [coveringRadius_def, ite_eq_left_iff.mpr fun h ↦ absurd hC h]
  exact le_csSup ⟨Fintype.card ι, by rintro _ ⟨z, rfl⟩; exact hammingDistInf_le_card z C⟩ ⟨y, rfl⟩

/-- The covering radius of any code `C ⊆ ι → α` is at most the coordinate length
`Fintype.card ι`. -/
theorem coveringRadius_le_card (C : Set (ι → α)) : coveringRadius C ≤ Fintype.card ι := by
  classical
  rw [coveringRadius_def]; split_ifs with hC
  · rcases isEmpty_or_nonempty (ι → α) with hEmpty | hNonempty
    · simp [Set.range_eq_empty]
    · exact csSup_le (Set.range_nonempty _)
        (by rintro _ ⟨y, rfl⟩; exact hammingDistInf_le_card y C)
  · exact Nat.zero_le _

/-- A code `C ⊆ ι → α` is `t`-perfect if the closed Hamming balls `hammingBall c t` (`c ∈ C`) are
pairwise disjoint and cover the ambient word space `ι → α`. -/
def IsPerfectCode (C : Set (ι → α)) (t : ℕ) : Prop :=
  C.PairwiseDisjoint (fun c ↦ hammingBall c t) ∧ ∀ y : ι → α, ∃ c ∈ C, y ∈ hammingBall c t

/-- Definitional expansion of `TauCeti.IsPerfectCode`. -/
theorem isPerfectCode_def (C : Set (ι → α)) (t : ℕ) :
    IsPerfectCode C t = (C.PairwiseDisjoint (fun c ↦ hammingBall c t) ∧
      ∀ y : ι → α, ∃ c ∈ C, y ∈ hammingBall c t) := by rfl

/-- Equivalence characterization of `IsPerfectCode C t`: pairwise disjointness and full covering by
closed radius-`t` Hamming balls. -/
@[simp, grind =] theorem isPerfectCode_iff {C : Set (ι → α)} {t : ℕ} :
    IsPerfectCode C t ↔ C.PairwiseDisjoint (fun c ↦ hammingBall c t) ∧
      ∀ y : ι → α, ∃ c ∈ C, y ∈ hammingBall c t := by rfl

/-- Unique-ball characterization of `IsPerfectCode`: `C` is `t`-perfect if and only if every word
`y : ι → α` belongs to `hammingBall c t` for a unique codeword `c ∈ C`. -/
theorem isPerfectCode_iff_existsUnique {C : Set (ι → α)} {t : ℕ} :
    IsPerfectCode C t ↔ ∀ y : ι → α, ∃! c, c ∈ C ∧ y ∈ hammingBall c t := by
  rw [isPerfectCode_iff]; constructor
  · rintro ⟨hdisj, hcov⟩ y
    obtain ⟨c, hc, hy⟩ := hcov y
    exact ⟨c, ⟨hc, hy⟩, fun c' ⟨hc', hy'⟩ ↦
      by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj hc' hc hne) hy' hy⟩
  · intro h
    refine ⟨fun c₁ hc₁ c₂ hc₂ hne ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_, fun y ↦ ?_⟩
    · obtain ⟨_, -, huniq⟩ := h y
      exact (huniq c₁ ⟨hc₁, hy₁⟩).trans (huniq c₂ ⟨hc₂, hy₂⟩).symm
    · obtain ⟨c, ⟨hc, hy⟩, -⟩ := h y; exact ⟨c, hc, hy⟩

/-- Minimum distance `2 * t + 1 ≤ C.hammingMinDist` implies pairwise disjointness of closed
radius-`t` Hamming balls around codewords of `C`. -/
theorem pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist {C : Set (ι → α)} {t : ℕ}
    (hd : 2 * t + 1 ≤ C.hammingMinDist) : C.PairwiseDisjoint (fun c ↦ hammingBall c t) :=
  fun c₁ hc₁ c₂ hc₂ hne ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
    rw [mem_hammingBall] at hy₁ hy₂
    have hle : 2 * t + 1 ≤ hammingDist c₁ c₂ := hd.trans (Set.hammingMinDist_le hc₁ hc₂ hne)
    have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ y + hammingDist c₂ y := by
      simpa [hammingDist_comm y c₂] using hammingDist_triangle c₁ y c₂
    omega

/-- **Unique nearest-neighbor decoding**: if `2 * t + 1 ≤ C.hammingMinDist`, every word `y` lies in
at most one radius-`t` Hamming ball centered at `C`. -/
theorem eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist
    {C : Set (ι → α)} {t : ℕ} (hd : 2 * t + 1 ≤ C.hammingMinDist)
    {c₁ c₂ y : ι → α} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hy₁ : y ∈ hammingBall c₁ t) (hy₂ : y ∈ hammingBall c₂ t) : c₁ = c₂ :=
  by_contra fun hne ↦ Finset.disjoint_left.mp
    (pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist hd hc₁ hc₂ hne) hy₁ hy₂

/-- **Strict nearest-neighbor separation**: if `2 * t + 1 ≤ C.hammingMinDist` and
`y ∈ hammingBall c₁ t` with `c₁ ∈ C`, then `hammingDist y c₁ < hammingDist y c₂` for every distinct
codeword `c₂ ∈ C`. -/
theorem hammingDist_lt_of_mem_hammingBall_of_ne {C : Set (ι → α)} {t : ℕ}
    (hd : 2 * t + 1 ≤ C.hammingMinDist)
    {c₁ c₂ y : ι → α} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂)
    (hy₁ : y ∈ hammingBall c₁ t) : hammingDist y c₁ < hammingDist y c₂ := by
  have hy₁' : hammingDist c₁ y ≤ t := mem_hammingBall.mp hy₁
  have hle : 2 * t + 1 ≤ hammingDist c₁ c₂ := hd.trans (Set.hammingMinDist_le hc₁ hc₂ hne)
  have htri := hammingDist_triangle c₁ y c₂
  rw [hammingDist_comm y c₁]; omega

/-- **Packing characterization of minimum distance**: for any code `C` with at least two distinct
words, `2 * t + 1 ≤ C.hammingMinDist` holds if and only if the closed radius-`t` Hamming balls
centered at codewords of `C` are pairwise disjoint. -/
theorem two_mul_add_one_le_hammingMinDist_iff_pairwiseDisjoint {C : Set (ι → α)}
    (hC : C.Nontrivial) (t : ℕ) :
    2 * t + 1 ≤ C.hammingMinDist ↔ C.PairwiseDisjoint (fun c ↦ hammingBall c t) := by
  refine ⟨pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist, fun hdisj ↦ ?_⟩
  by_contra hlt; push Not at hlt
  obtain ⟨c₁, hc₁, c₂, hc₂, hne, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
  have hm : hammingDist c₁ c₂ ≤ 2 * t := by omega
  classical
  let E : Finset ι := Finset.univ.filter fun i ↦ c₁ i ≠ c₂ i
  have hE_card : E.card = hammingDist c₁ c₂ := rfl
  obtain ⟨E₁, hE₁_sub, hE₁_card⟩ := E.exists_subset_card_eq (Nat.min_le_right t E.card)
  let y : ι → α := fun i ↦ if i ∈ E₁ then c₂ i else c₁ i
  have hy₁ : y ∈ hammingBall c₁ t := by
    rw [mem_hammingBall]
    have hsub₁ : (Finset.univ.filter fun i ↦ c₁ i ≠ y i) ⊆ E₁ := fun i hi ↦
      by_contra fun hiE₁ ↦ (Finset.mem_filter.mp hi).2 (by simp [y, hiE₁])
    exact (Finset.card_le_card hsub₁).trans (hE₁_card.trans_le (Nat.min_le_left t E.card))
  have hy₂ : y ∈ hammingBall c₂ t := by
    rw [mem_hammingBall]
    have hsub₂ : (Finset.univ.filter fun i ↦ c₂ i ≠ y i) ⊆ E \ E₁ := fun i hi ↦ by
      have hne_i : c₂ i ≠ y i := (Finset.mem_filter.mp hi).2
      by_cases hiE₁ : i ∈ E₁
      · exact False.elim (hne_i (by simp [y, hiE₁]))
      · have hne_c : c₂ i ≠ c₁ i := by simpa [y, hiE₁] using hne_i
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_c.symm⟩, hiE₁⟩
    have hcard_sdiff : (E \ E₁).card ≤ t := by
      rw [Finset.card_sdiff_of_subset hE₁_sub, hE₁_card, hE_card]; omega
    exact (Finset.card_le_card hsub₂).trans hcard_sdiff
  exact Finset.disjoint_left.mp (hdisj hc₁ hc₂ hne) hy₁ hy₂

/-- Characterization of covering radius `coveringRadius C ≤ r` in terms of closed Hamming balls
covering `ι → α`. -/
theorem coveringRadius_le_iff {C : Set (ι → α)} (hC : C.Nonempty) {r : ℕ} :
    coveringRadius C ≤ r ↔ ∀ y : ι → α, ∃ c ∈ C, y ∈ hammingBall c r := by
  classical
  rw [coveringRadius_def, ite_eq_left_iff.mpr fun h ↦ absurd hC h]
  have hne : Nonempty (ι → α) := ⟨hC.some⟩
  have hbdd : BddAbove (Set.range fun y : ι → α ↦ hammingDistInf y C) :=
    ⟨Fintype.card ι, by rintro _ ⟨z, rfl⟩; exact hammingDistInf_le_card z C⟩
  rw [csSup_le_iff hbdd (Set.range_nonempty _)]
  refine ⟨fun h y ↦ ?_, fun h _ ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨c, hc, hdist⟩ := (hammingDistInf_le_iff hC).mp (h _ ⟨y, rfl⟩)
    exact ⟨c, hc, mem_hammingBall.mpr ((hammingDist_comm c y).trans_le hdist)⟩
  · subst hy
    obtain ⟨c, hc, hy⟩ := h y
    exact (hammingDistInf_le_iff hC).mpr
      ⟨c, hc, (hammingDist_comm y c).trans_le (mem_hammingBall.mp hy)⟩

/-- Set-union form of the covering-radius characterization `coveringRadius C ≤ r`. -/
theorem coveringRadius_le_iff_iUnion_eq_univ {C : Set (ι → α)} (hC : C.Nonempty) {r : ℕ} :
    coveringRadius C ≤ r ↔ (⋃ c ∈ C, (hammingBall c r : Set (ι → α))) = Set.univ := by
  rw [coveringRadius_le_iff hC, Set.eq_univ_iff_forall]; simp

/-- **Hamming sphere-packing bound (pairwise-disjoint ball form)**: whenever the closed radius-`t`
Hamming balls around `C` are pairwise disjoint, `|C| * V_q(n, t) ≤ q ^ n`. -/
theorem natCard_mul_hammingBallVolume_le_pow_of_pairwiseDisjoint {C : Set (ι → α)} {t : ℕ}
    (hdisj : C.PairwiseDisjoint (fun c ↦ hammingBall c t)) :
    Nat.card C * hammingBallVolume (Fintype.card α) (Fintype.card ι) t ≤
      Fintype.card α ^ Fintype.card ι := by
  classical
  have hdisj' : (C.toFinset : Set (ι → α)).PairwiseDisjoint (fun c ↦ hammingBall c t) := by
    simpa [Set.coe_toFinset] using hdisj
  have hcard_eq : (C.toFinset.biUnion fun c ↦ hammingBall c t).card =
      Nat.card C * hammingBallVolume (Fintype.card α) (Fintype.card ι) t := by
    rw [Finset.card_biUnion hdisj']; simp [Set.toFinset_card, Nat.card_eq_fintype_card]
  rw [← hcard_eq]; exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_pi])

/-- **Hamming sphere-packing bound**: for any code `C ⊆ ι → α` over a finite alphabet `α`, if either
`C.Subsingleton` or `2 * t + 1 ≤ C.hammingMinDist`, then `|C| * V_q(n, t) ≤ q ^ n`. -/
theorem sphere_packing_bound {C : Set (ι → α)} {t : ℕ}
    (h : C.Subsingleton ∨ 2 * t + 1 ≤ C.hammingMinDist) :
    Nat.card C * hammingBallVolume (Fintype.card α) (Fintype.card ι) t ≤
      Fintype.card α ^ Fintype.card ι :=
  natCard_mul_hammingBallVolume_le_pow_of_pairwiseDisjoint <|
    h.elim (fun hsub ↦ Set.Subsingleton.pairwise hsub _)
      pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist

/-- **Covering lower bound**: for a nonempty code `C ⊆ ι → α` over a finite alphabet `α`,
`coveringRadius C ≤ r` implies `q ^ n ≤ |C| * V_q(n, r)`. -/
theorem pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le {C : Set (ι → α)}
    (hC : C.Nonempty) {r : ℕ} (hr : coveringRadius C ≤ r) :
    Fintype.card α ^ Fintype.card ι ≤
      Nat.card C * hammingBallVolume (Fintype.card α) (Fintype.card ι) r := by
  classical
  have hcov := (coveringRadius_le_iff hC).mp hr
  have huniv : (Finset.univ : Finset (ι → α)) = C.toFinset.biUnion fun c ↦ hammingBall c r := by
    ext y; rw [Finset.mem_biUnion]; simpa [Set.mem_toFinset] using hcov y
  calc
    Fintype.card α ^ Fintype.card ι = (Finset.univ : Finset (ι → α)).card := by
      simp [Fintype.card_pi]
    _ = (C.toFinset.biUnion fun c ↦ hammingBall c r).card := by rw [huniv]
    _ ≤ ∑ c ∈ C.toFinset, (hammingBall c r).card := Finset.card_biUnion_le
    _ = Nat.card C * hammingBallVolume (Fintype.card α) (Fintype.card ι) r := by
      simp [Set.toFinset_card, Nat.card_eq_fintype_card]

section NonemptyAlphabet
variable [Nonempty α]

/-- Over a nonempty finite alphabet, every `t`-perfect code is nonempty. -/
theorem IsPerfectCode.nonempty {C : Set (ι → α)} {t : ℕ} (h : IsPerfectCode C t) : C.Nonempty :=
  let ⟨c, hc, _⟩ := (isPerfectCode_iff.mp h).2 (fun _ ↦ Classical.arbitrary α); ⟨c, hc⟩

/-- **Sphere-packing equality characterization of `t`-perfect codes**: `C` is `t`-perfect if and
only if its closed radius-`t` Hamming balls are pairwise disjoint and attain equality in the
Hamming sphere-packing bound `|C| * V_q(n, t) = q ^ n`. -/
theorem isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq {C : Set (ι → α)} {t : ℕ} :
    IsPerfectCode C t ↔
      C.PairwiseDisjoint (fun c ↦ hammingBall c t) ∧
        Nat.card C * hammingBallVolume (Fintype.card α) (Fintype.card ι) t =
          Fintype.card α ^ Fintype.card ι := by
  classical
  rw [isPerfectCode_iff]; constructor
  · rintro ⟨hdisj, hcov⟩
    have hne : C.Nonempty := ⟨_, (hcov (fun _ ↦ Classical.arbitrary α)).choose_spec.1⟩
    exact ⟨hdisj, le_antisymm (natCard_mul_hammingBallVolume_le_pow_of_pairwiseDisjoint hdisj)
      (pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le hne
        ((coveringRadius_le_iff hne).mpr hcov))⟩
  · rintro ⟨hdisj, heq⟩
    have hdisj' : (C.toFinset : Set (ι → α)).PairwiseDisjoint (fun c ↦ hammingBall c t) := by
      simpa [Set.coe_toFinset] using hdisj
    have hcard : (C.toFinset.biUnion fun c ↦ hammingBall c t).card =
        (Finset.univ : Finset (ι → α)).card := by
      rw [Finset.card_biUnion hdisj']
      simpa [Set.toFinset_card, Nat.card_eq_fintype_card, Fintype.card_pi] using heq
    have huniv : C.toFinset.biUnion (fun c ↦ hammingBall c t) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
    refine ⟨hdisj, fun y ↦ ?_⟩
    have hy : y ∈ C.toFinset.biUnion (fun c ↦ hammingBall c t) := huniv ▸ Finset.mem_univ y
    simpa [Finset.mem_biUnion] using hy

/-- **Covering-radius characterization of `t`-perfect codes**: `C` is `t`-perfect if and only if
`C` is nonempty, `coveringRadius C ≤ t`, and the closed radius-`t` Hamming balls centered at `C`
are pairwise disjoint. -/
theorem isPerfectCode_iff_coveringRadius_le_and_pairwiseDisjoint {C : Set (ι → α)} {t : ℕ} :
    IsPerfectCode C t ↔
      C.Nonempty ∧ coveringRadius C ≤ t ∧ C.PairwiseDisjoint (fun c ↦ hammingBall c t) :=
  ⟨fun h ↦ ⟨h.nonempty, (coveringRadius_le_iff h.nonempty).mpr (isPerfectCode_iff.mp h).2,
      (isPerfectCode_iff.mp h).1⟩,
    fun ⟨hne, hr, hdisj⟩ ↦ isPerfectCode_iff.mpr ⟨hdisj, (coveringRadius_le_iff hne).mp hr⟩⟩

end NonemptyAlphabet

section NontrivialAlphabet
variable [Nontrivial α]

private lemma hammingSphere_nonempty_of_le (c₀ : ι → α) {s : ℕ} (hs : s ≤ Fintype.card ι) :
    (hammingSphere c₀ s).Nonempty := by
  rw [← Finset.card_pos, card_hammingSphere, hammingSphereVolume_def]
  exact Nat.mul_pos (Nat.choose_pos hs)
    (pow_pos (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := α))) _)

/-- Every nontrivial `t`-perfect code over an alphabet of size at least `2` with
`t < Fintype.card ι` has exact minimum distance `2 * t + 1`. -/
theorem IsPerfectCode.hammingMinDist_eq {C : Set (ι → α)} {t : ℕ} (hperf : IsPerfectCode C t)
    (hC : C.Nontrivial) (ht : t < Fintype.card ι) : C.hammingMinDist = 2 * t + 1 := by
  obtain ⟨hdisj, hcov⟩ := isPerfectCode_iff.mp hperf
  refine le_antisymm ?_ ((two_mul_add_one_le_hammingMinDist_iff_pairwiseDisjoint hC t).mpr hdisj)
  obtain ⟨c₀, hc₀⟩ := hperf.nonempty
  obtain ⟨y, hy⟩ := hammingSphere_nonempty_of_le c₀ (Nat.succ_le_of_lt ht)
  have hy_dist : hammingDist c₀ y = t + 1 := mem_hammingSphere.mp hy
  obtain ⟨c₁, hc₁, hy_ball⟩ := hcov y
  have hy_le : hammingDist c₁ y ≤ t := mem_hammingBall.mp hy_ball
  have hne : c₀ ≠ c₁ := fun heq ↦ by subst heq; omega
  have htri : hammingDist c₀ c₁ ≤ hammingDist c₀ y + hammingDist c₁ y := by
    simpa [hammingDist_comm y c₁] using hammingDist_triangle c₀ y c₁
  exact (Set.hammingMinDist_le hc₀ hc₁ hne).trans (by omega)

/-- Every nontrivial `t`-perfect code over an alphabet of size at least `2` with
`t < Fintype.card ι` has exact covering radius `t`. -/
theorem IsPerfectCode.coveringRadius_eq {C : Set (ι → α)} {t : ℕ} (hperf : IsPerfectCode C t)
    (hC : C.Nontrivial) (ht : t < Fintype.card ι) : coveringRadius C = t := by
  refine le_antisymm ((isPerfectCode_iff_coveringRadius_le_and_pairwiseDisjoint.mp hperf).2).1 ?_
  have hd : 2 * t + 1 ≤ C.hammingMinDist :=
    (two_mul_add_one_le_hammingMinDist_iff_pairwiseDisjoint hC t).mpr (isPerfectCode_iff.mp hperf).1
  obtain ⟨c₀, hc₀⟩ := hperf.nonempty
  have hc_ne : C.Nonempty := ⟨c₀, hc₀⟩
  obtain ⟨z, hz⟩ := hammingSphere_nonempty_of_le c₀ ht.le
  have hz_dist : hammingDist c₀ z = t := mem_hammingSphere.mp hz
  have hz_inf : t ≤ hammingDistInf z C := by
    obtain ⟨c, hc, heq⟩ := exists_mem_hammingDist_eq_hammingDistInf z hc_ne
    rw [← heq]
    by_cases hcc : c = c₀
    · subst hcc; rw [hammingDist_comm, hz_dist]
    · have hlt := hammingDist_lt_of_mem_hammingBall_of_ne hd hc₀ hc (Ne.symm hcc)
        (mem_hammingBall.mpr hz_dist.le)
      rw [hammingDist_comm z c₀] at hlt; omega
  exact hz_inf.trans (hammingDistInf_le_coveringRadius hc_ne z)

end NontrivialAlphabet
end FiniteAlphabet

/-- **Positive `[Nontrivial]` witness for `IsPerfectCode`**: the binary triple-repetition code
`repetitionCode (ZMod 2) (Fin 3)` is `1`-perfect. -/
theorem isPerfectCode_repetitionCode_fin_three_zmod_two :
    IsPerfectCode (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) 1 := by
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  have hd : 2 * 1 + 1 ≤
      Set.hammingMinDist (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) := by
    simp [hammingMinDist_repetitionCode]
  have hcard : Nat.card (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) = 2 := by
    change Nat.card (repetitionCode (ZMod 2) (Fin 3)) = 2; rw [natCard_repetitionCode]; simp
  refine ⟨pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist hd, ?_⟩
  rw [hcard]; simp [hammingSphereVolume_def]

/-- **Negative `[Nontrivial]` witness for `IsPerfectCode`**: the binary length-`3`
single-parity-check code `singleParityCheckCode (ZMod 2) (Fin 3)` is not `1`-perfect. -/
theorem not_isPerfectCode_singleParityCheckCode_fin_three_zmod_two :
    ¬ IsPerfectCode (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) 1 := by
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  rintro ⟨-, heq⟩
  have hcard : Nat.card (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) = 4 := by
    change Nat.card (singleParityCheckCode (ZMod 2) (Fin 3)) = 4
    rw [natCard_singleParityCheckCode]; simp
  rw [hcard] at heq; simp [hammingSphereVolume_def] at heq

end CoveringAndPerfect

/-! ### Syndrome decoding, coset leaders, and the redundancy covering bound -/

namespace LinearCode
section SyndromeAndCosets
variable {F ι ρ : Type*} [Field F] [Fintype ι]

/-- Two words lie in the same coset of a linear code `C` checked by `H` if and only if they have
equal syndromes under `H`. -/
theorem IsParityCheckMatrix.sub_mem_iff_mulVec_eq {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (y₁ y₂ : ι → F) :
    y₁ - y₂ ∈ C ↔ H *ᵥ y₁ = H *ᵥ y₂ := by
  rw [isParityCheckMatrix_iff_mem.mp hH (y₁ - y₂), Matrix.mulVec_sub, sub_eq_zero]

/-- **Syndrome quotient linear isomorphism**: descending `y ↦ H *ᵥ y` identifies `(ι → F) ⧸ C`
linearly with the syndrome space `LinearMap.range H.mulVecLin`. -/
noncomputable def IsParityCheckMatrix.syndromeQuotientEquiv {C : LinearCode F ι} {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) : ((ι → F) ⧸ C) ≃ₗ[F] LinearMap.range H.mulVecLin :=
  (Submodule.quotEquivOfEq C (LinearMap.ker H.mulVecLin)
    (((isParityCheckMatrix_def C H).mp hH).symm.trans (Matrix.checkedBy_def H))).trans
    H.mulVecLin.quotKerEquivRange

/-- Applying `hH.syndromeQuotientEquiv` to a coset `Submodule.Quotient.mk y` yields the syndrome
`H *ᵥ y`. -/
@[simp] theorem IsParityCheckMatrix.coe_syndromeQuotientEquiv_mk {C : LinearCode F ι}
    {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H) (y : ι → F) :
    (hH.syndromeQuotientEquiv (Submodule.Quotient.mk y) : ρ → F) = H *ᵥ y := by rfl

/-- Applying `hH.syndromeQuotientEquiv.symm` to a syndrome `H *ᵥ y` recovers the coset
`Submodule.Quotient.mk y`. -/
@[simp] theorem IsParityCheckMatrix.syndromeQuotientEquiv_symm_apply {C : LinearCode F ι}
    {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H) (y : ι → F) :
    hH.syndromeQuotientEquiv.symm ⟨H *ᵥ y, LinearMap.mem_range_self H.mulVecLin y⟩ =
      Submodule.Quotient.mk y :=
  hH.syndromeQuotientEquiv.symm_apply_eq.mpr (Subtype.ext (hH.coe_syndromeQuotientEquiv_mk y).symm)

variable [DecidableEq F]

/-- The coset weight $\mathrm{wt}_{\mathrm{H}}(u) = \min\{\mathrm{wt}_{\mathrm{H}}(v) : v + C = u\}$
of a coset `u : (ι → F) ⧸ C`. -/
noncomputable def cosetWeight (C : LinearCode F ι) (u : (ι → F) ⧸ C) : ℕ :=
  sInf {w | ∃ v : ι → F, Submodule.Quotient.mk v = u ∧ hammingNorm v = w}

/-- Definitional expansion of `TauCeti.LinearCode.cosetWeight`. -/
theorem cosetWeight_def (C : LinearCode F ι) (u : (ι → F) ⧸ C) :
    cosetWeight C u = sInf {w | ∃ v : ι → F, Submodule.Quotient.mk v = u ∧ hammingNorm v = w} := by
  rfl

/-- The weight of the coset `Submodule.Quotient.mk e` is at most the Hamming weight of `e`. -/
theorem cosetWeight_mk_le (C : LinearCode F ι) (e : ι → F) :
    cosetWeight C (Submodule.Quotient.mk e) ≤ hammingNorm e := by
  rw [cosetWeight_def]
  exact Nat.sInf_le (s := {w | ∃ v : ι → F,
    Submodule.Quotient.mk v = (Submodule.Quotient.mk e : (ι → F) ⧸ C) ∧ hammingNorm v = w})
    ⟨e, rfl, rfl⟩

/-- The zero coset `0 : (ι → F) ⧸ C` has coset weight `0`. -/
@[simp] theorem cosetWeight_zero (C : LinearCode F ι) : cosetWeight C 0 = 0 :=
  Nat.eq_zero_of_le_zero ((Submodule.Quotient.mk_zero C ▸ cosetWeight_mk_le C 0).trans_eq
    hammingNorm_zero)

/-- A word `e : ι → F` is a coset leader for `C` if `e` has minimal Hamming weight in its coset
`e + C`, i.e. `hammingNorm e ≤ hammingNorm (e + c)` for every `c ∈ C`. -/
def IsCosetLeader (C : LinearCode F ι) (e : ι → F) : Prop :=
  ∀ c ∈ C, hammingNorm e ≤ hammingNorm (e + c)

/-- Definitional expansion of `TauCeti.LinearCode.IsCosetLeader`. -/
theorem isCosetLeader_def (C : LinearCode F ι) (e : ι → F) :
    IsCosetLeader C e = (∀ c ∈ C, hammingNorm e ≤ hammingNorm (e + c)) := by rfl

/-- Equivalence characterization of `IsCosetLeader C e`: minimal Hamming weight across all
translates `e + c` (`c ∈ C`). -/
@[simp, grind =] theorem isCosetLeader_iff {C : LinearCode F ι} {e : ι → F} :
    IsCosetLeader C e ↔ ∀ c ∈ C, hammingNorm e ≤ hammingNorm (e + c) := by rfl

/-- The zero word is a coset leader for every linear code `C`. -/
theorem isCosetLeader_zero (C : LinearCode F ι) : IsCosetLeader C 0 := by
  rw [isCosetLeader_iff]; intro c _; simp

/-- **Negative `[Nontrivial]` witness for `IsCosetLeader`**: the all-ones word in `Fin 3 → ZMod 2`
is not a coset leader for `repetitionCode (ZMod 2) (Fin 3)` (adding `-1` yields weight `0 < 3`). -/
theorem not_isCosetLeader_const_one_repetitionCode_fin_three_zmod_two :
    ¬ IsCosetLeader (repetitionCode (ZMod 2) (Fin 3)) (Function.const (Fin 3) 1) := by
  rw [isCosetLeader_iff]; intro h
  have hle := h _ ((mem_repetitionCode (ZMod 2) (Fin 3)).mpr ⟨-1, rfl⟩)
  have hsum : Function.const (Fin 3) (1 : ZMod 2) + Function.const (Fin 3) (-1 : ZMod 2) = 0 :=
    funext fun _ ↦ add_neg_cancel (1 : ZMod 2)
  rw [hsum, hammingNorm_zero, hammingNorm_const] at hle; simp at hle

/-- The coset weight of `y + C` equals the point-to-set Hamming distance `hammingDistInf y C`. -/
@[simp] theorem cosetWeight_mk_eq_hammingDistInf (C : LinearCode F ι) (y : ι → F) :
    cosetWeight C (Submodule.Quotient.mk y) = hammingDistInf y C := by
  rw [cosetWeight_def, hammingDistInf_def]; congr 1; ext w; constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨y - v, ?_, by rw [hammingDist_eq_hammingNorm_sub, sub_sub_cancel]⟩
    simpa using C.neg_mem ((Submodule.Quotient.eq C).mp hv)
  · rintro ⟨c, hc, rfl⟩
    refine ⟨y - c, ?_, (hammingDist_eq_hammingNorm_sub y c).symm⟩
    rw [Submodule.Quotient.eq]; simpa using C.neg_mem hc

/-- A word `e` is a coset leader for `C` if and only if its Hamming weight equals the weight of its
coset `Submodule.Quotient.mk e`. -/
theorem isCosetLeader_iff_cosetWeight {C : LinearCode F ι} {e : ι → F} :
    IsCosetLeader C e ↔ hammingNorm e = cosetWeight C (Submodule.Quotient.mk e) := by
  rw [isCosetLeader_iff, cosetWeight_mk_eq_hammingDistInf]; constructor
  · intro h
    obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf e ⟨0, C.zero_mem⟩
    refine le_antisymm ?_ ((hammingDistInf_le C.zero_mem).trans_eq (hammingDist_zero_right e))
    simpa [← hdist, hammingDist_eq_hammingNorm_sub, sub_eq_add_neg] using h (-c) (C.neg_mem hc)
  · intro heq c hc
    simpa [heq, hammingDist_eq_hammingNorm_sub, sub_neg_eq_add] using
      hammingDistInf_le (y := e) (C.neg_mem hc)

/-- Every coset `u : (ι → F) ⧸ C` admits at least one coset leader. -/
theorem exists_isCosetLeader_mk_eq (C : LinearCode F ι) (u : (ι → F) ⧸ C) :
    ∃ e : ι → F, Submodule.Quotient.mk e = u ∧ IsCosetLeader C e := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective C u
  obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf y ⟨0, C.zero_mem⟩
  have hmk : (Submodule.Quotient.mk (y - c) : (ι → F) ⧸ C) = Submodule.Quotient.mk y := by
    rw [Submodule.Quotient.eq]; simpa using C.neg_mem hc
  refine ⟨y - c, hmk, isCosetLeader_iff_cosetWeight.mpr ?_⟩
  rw [hmk, cosetWeight_mk_eq_hammingDistInf, ← hdist, hammingDist_eq_hammingNorm_sub]

/-- Over a finite field `F`, the covering radius of a linear code `C` equals the maximum coset
weight across `(ι → F) ⧸ C`. -/
theorem coveringRadius_eq_sSup_cosetWeight [Fintype F] (C : LinearCode F ι) :
    coveringRadius (C : Set (ι → F)) = sSup (Set.range (cosetWeight C)) := by
  have hne : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
  rw [coveringRadius_def]; classical
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]; congr 1; ext w; constructor
  · rintro ⟨y, rfl⟩; exact ⟨Submodule.Quotient.mk y, cosetWeight_mk_eq_hammingDistInf C y⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective C u
    exact ⟨y, (cosetWeight_mk_eq_hammingDistInf C y).symm⟩

/-- **Uniqueness of weight-`≤ t` coset leaders**: if `2 * t + 1 ≤ (C : Set (ι → F)).hammingMinDist`
(in particular for a nonzero code of minimum distance `≥ 2 * t + 1`), then any word `e` of Hamming
weight `≤ t` is the strictly unique minimum-weight representative in its coset `e + C`. -/
theorem eq_of_sub_mem_of_hammingNorm_le {C : LinearCode F ι} {t : ℕ}
    (hd : 2 * t + 1 ≤ (C : Set (ι → F)).hammingMinDist)
    {e e' : ι → F} (he : hammingNorm e ≤ t) (hcoset : e' - e ∈ C)
    (hle : hammingNorm e' ≤ hammingNorm e) : e' = e := by
  by_contra hne
  have hmin : 2 * t + 1 ≤ hammingNorm (e' - e) :=
    hd.trans (Set.hammingMinDist_le_hammingNorm C.zero_mem hcoset (sub_ne_zero.mpr hne))
  have htri : hammingNorm (e' - e) ≤ hammingNorm e' + hammingNorm e := by
    simpa [sub_eq_add_neg, hammingNorm_neg] using hammingNorm_add_le e' (-e)
  omega

/-- Every vector `e` of weight `≤ t` is a coset leader when
`2 * t + 1 ≤ (C : Set (ι → F)).hammingMinDist`. -/
theorem isCosetLeader_of_hammingNorm_le {C : LinearCode F ι} {t : ℕ}
    (hd : 2 * t + 1 ≤ (C : Set (ι → F)).hammingMinDist)
    {e : ι → F} (he : hammingNorm e ≤ t) : IsCosetLeader C e := by
  rw [isCosetLeader_iff]; intro c hc; by_contra hlt; push Not at hlt
  exact lt_irrefl _ (eq_of_sub_mem_of_hammingNorm_le hd he (by simpa using hc) hlt.le ▸ hlt)

/-- **Positive `[Nontrivial]` witness for `IsCosetLeader`**: the weight-`1` standard basis vector
`Pi.single 0 1` in `Fin 3 → ZMod 2` is a coset leader for `repetitionCode (ZMod 2) (Fin 3)`. -/
theorem isCosetLeader_single_repetitionCode_fin_three_zmod_two :
    IsCosetLeader (repetitionCode (ZMod 2) (Fin 3)) (Pi.single (0 : Fin 3) (1 : ZMod 2)) := by
  refine isCosetLeader_of_hammingNorm_le (t := 1) ?_ ?_
  · simp [hammingMinDist_repetitionCode]
  · simp only [hammingNorm, Pi.single_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not]
    decide

/-- **Redundancy bound (pointwise over any field)**: for every linear code `C ≤ ι → F` and every
received word `y : ι → F`, there exists a codeword `c ∈ C` within Hamming distance at most
`Fintype.card ι - Module.finrank F C`. -/
theorem exists_mem_hammingDist_le_card_sub_finrank (C : LinearCode F ι) (y : ι → F) :
    ∃ c ∈ C, hammingDist y c ≤ Fintype.card ι - Module.finrank F C := by
  classical
  obtain ⟨s, -, hs⟩ := exists_isInformationSet C
  let c := hs.equiv.symm (fun i : s ↦ y i.val)
  have hsub : (Finset.univ.filter fun i : ι ↦ y i ≠ (c : ι → F) i) ⊆ sᶜ.toFinset := fun i hi ↦
    Set.mem_toFinset.mpr fun his ↦
      (Finset.mem_filter.mp hi).2 (hs.equiv_symm_apply (fun j : s ↦ y j.val) ⟨i, his⟩).symm
  refine ⟨c.val, c.property, (Finset.card_le_card hsub).trans_eq ?_⟩
  rw [Set.toFinset_card, Fintype.card_compl_set, Set.fintypeCard_eq_ncard, hs.ncard_eq_finrank]

/-- **Redundancy upper bound on covering radius**: over a finite field `F`, the covering radius of
any linear code `C ≤ ι → F` satisfies `coveringRadius C ≤ Fintype.card ι - Module.finrank F C`. -/
theorem coveringRadius_le_card_sub_finrank [Fintype F] (C : LinearCode F ι) :
    coveringRadius (C : Set (ι → F)) ≤ Fintype.card ι - Module.finrank F C := by
  rw [coveringRadius_le_iff ⟨0, C.zero_mem⟩]; intro y
  obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_le_card_sub_finrank C y
  exact ⟨c, hc, mem_hammingBall.mpr ((hammingDist_comm c y).trans_le hdist)⟩

end SyndromeAndCosets
end LinearCode

/-! ### Nonlinear Gilbert bound and linear Varshamov–Gilbert bound -/

section GilbertVarshamov

/-- **Nonlinear Gilbert existence bound**: for any finite coordinate set `ι`, finite nonempty
alphabet `α`, and `1 ≤ d`, there exists a nonempty code `C ⊆ ι → α` with pairwise Hamming distance
at least `d` between distinct words, covering radius at most `d - 1`, and cardinality satisfying
`|α| ^ |ι| ≤ |C| * V_{|α|}(|ι|, d - 1)`. -/
theorem exists_code_gilbert_bound {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α] [DecidableEq α]
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : Set (ι → α), C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
      coveringRadius C ≤ d - 1 ∧ Fintype.card α ^ Fintype.card ι ≤
        Nat.card C * hammingBallVolume (Fintype.card α) (Fintype.card ι) (d - 1) := by
  classical
  let fam : Finset (Finset (ι → α)) :=
    Finset.univ.filter fun S : Finset (ι → α) ↦ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y
  have hsing_mem : ({fun _ ↦ Classical.arbitrary α} : Finset (ι → α)) ∈ fam :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx _ hy hne ↦
      False.elim (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))⟩
  obtain ⟨S, hS_mem, hS_max⟩ := fam.exists_max_image Finset.card ⟨_, hsing_mem⟩
  have hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y := (Finset.mem_filter.mp hS_mem).2
  have hS_ne : (S : Set (ι → α)).Nonempty :=
    Finset.coe_nonempty.mpr (Finset.card_pos.mp (by simpa using hS_max _ hsing_mem))
  have hcov : coveringRadius (S : Set (ι → α)) ≤ d - 1 := by
    rw [coveringRadius_le_iff hS_ne]; intro y; by_contra hnot; push Not at hnot
    have hy_notMem : y ∉ S := fun hyS ↦ hnot y hyS (self_mem_hammingBall y (d - 1))
    have hins_mem : insert y S ∈ fam := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu v hv huv ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huS <;>
        rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact False.elim (huv rfl)
      · have hnb := mt mem_hammingBall.mpr (hnot v hvS); rw [hammingDist_comm]; omega
      · have hnb := mt mem_hammingBall.mpr (hnot u huS); omega
      · exact hS_sep u huS v hvS huv
    have hle := hS_max (insert y S) hins_mem
    rw [Finset.card_insert_of_notMem hy_notMem] at hle; omega
  exact ⟨(S : Set (ι → α)), hS_ne, fun x hx y hy hne ↦ hS_sep x hx y hy hne, hcov,
    pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le hS_ne hcov⟩

private lemma exists_parityCheck_columns_step {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r m d : ℕ} (hd2 : 2 ≤ d) (hmn : m < n)
    (hvol : hammingBallVolume (Fintype.card F) (n - 1) (d - 2) < Fintype.card F ^ r)
    (h : Fin m → (Fin r → F))
    (hli : ∀ a : Fin m → F, hammingNorm a ≤ d - 1 → ∑ i, a i • h i = 0 → a = 0) :
    ∃ v : Fin r → F, ∀ b : Fin (m + 1) → F, hammingNorm b ≤ d - 1 →
      ∑ i, b i • Fin.snoc (α := fun _ ↦ Fin r → F) h v i = 0 → b = 0 := by
  let U : Finset (Fin r → F) := (hammingBall (0 : Fin m → F) (d - 2)).image fun a ↦ ∑ i, a i • h i
  have hU_lt : U.card < (Finset.univ : Finset (Fin r → F)).card := by
    have hcard_ball : (hammingBall (0 : Fin m → F) (d - 2)).card ≤
        hammingBallVolume (Fintype.card F) (n - 1) (d - 2) := by
      rw [card_hammingBall, Fintype.card_fin]; exact hammingBallVolume_mono_length (by omega) _
    have hle := Finset.card_image_le (s := hammingBall (0 : Fin m → F) (d - 2))
      (f := fun a ↦ ∑ i, a i • h i) |>.trans hcard_ball
    simpa [Fintype.card_pi, Fintype.card_fin] using hle.trans_lt hvol
  obtain ⟨v, -, hvU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_lt
  refine ⟨v, fun b hbw hb0 ↦ ?_⟩
  rw [Fin.sum_univ_castSucc] at hb0; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hb0
  by_cases hblast : b (Fin.last m) = 0
  · rw [hblast, zero_smul, add_zero] at hb0
    have hbw' : hammingNorm (b ∘ Fin.castSucc) ≤ d - 1 :=
      (Finset.card_le_card_of_injOn Fin.castSucc (fun i hi ↦ by simpa using hi)
        (Fin.castSucc_injective m).injOn).trans hbw
    have hb_init := hli (b ∘ Fin.castSucc) hbw' hb0
    ext i; exact Fin.lastCases hblast (fun j ↦ congrFun hb_init j) i
  · exfalso; apply hvU; rw [Finset.mem_image]
    let a : Fin m → F := fun i ↦ -(b (Fin.last m))⁻¹ * b (Fin.castSucc i)
    refine ⟨a, ?_, ?_⟩
    · rw [mem_hammingBall, hammingDist_zero_left]
      have hsupp : hammingNorm a ≤ hammingNorm (b ∘ Fin.castSucc) :=
        Finset.card_le_card fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, a] at hi ⊢
          exact right_ne_zero_of_mul hi
      have hcast_lt : hammingNorm (b ∘ Fin.castSucc) + 1 ≤ hammingNorm b := by
        rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp [hblast]
      omega
    · have h2 := congrArg ((b (Fin.last m))⁻¹ • ·) (eq_neg_of_add_eq_zero_right hb0)
      rw [inv_smul_smul₀ hblast, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
      exact Eq.symm (h2.trans (Finset.sum_congr rfl fun i _ ↦ by simp [a, smul_smul, neg_mul]))

private lemma exists_parityCheck_columns_fin {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r d : ℕ} (hrn : r ≤ n) (hd2 : 2 ≤ d)
    (hvol : hammingBallVolume (Fintype.card F) (n - 1) (d - 2) < Fintype.card F ^ r) :
    ∃ h : Fin n → (Fin r → F), (∀ i : Fin r, h ⟨i.val, i.isLt.trans_le hrn⟩ = Pi.single i 1) ∧
      (∀ a : Fin n → F, hammingNorm a ≤ d - 1 → ∑ j, a j • h j = 0 → a = 0) := by
  suffices ∀ m (hmn : m ≤ n) (hrm : r ≤ m),
      ∃ h : Fin m → (Fin r → F), (∀ i : Fin r, h ⟨i.val, i.isLt.trans_le hrm⟩ = Pi.single i 1) ∧
        (∀ a : Fin m → F, hammingNorm a ≤ d - 1 → ∑ j, a j • h j = 0 → a = 0) from this n le_rfl hrn
  intro m hmn hrm; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrm
  induction t with
  | zero =>
    simp only [Nat.add_zero] at hmn hrm ⊢
    exact ⟨fun i ↦ Pi.single i 1, fun _ ↦ rfl, fun a _ ha0 ↦
      funext fun i ↦ by simpa [Pi.single_apply] using congrFun ha0 i⟩
  | succ t ih =>
    have hrt : r ≤ r + t := Nat.le_add_right r t
    have htn : r + t < n := by omega
    obtain ⟨h, hbasis, hli⟩ := ih htn.le hrt
    obtain ⟨v, hv⟩ := exists_parityCheck_columns_step hd2 htn hvol h hli
    refine ⟨Fin.snoc (α := fun _ ↦ Fin r → F) h v, fun i ↦ ?_, hv⟩
    have hcast : (⟨i.val, i.isLt.trans_le hrm⟩ : Fin (r + (t + 1))) =
        Fin.castSucc ⟨i.val, i.isLt.trans_le hrt⟩ := rfl
    rw [hcast, Fin.snoc_castSucc, hbasis i]

namespace LinearCode

/-- **Linear Varshamov–Gilbert bound**: over a finite field `F` of size `q`, for `k ≤ n = |ι|` and
`1 ≤ d`, if either `d = 1` or `V_q(n - 1, d - 2) < q ^ (n - k)`, there exists a linear code
`C ≤ ι → F` of dimension `k` whose nonzero codewords all have Hamming weight `≥ d`. -/
theorem exists_linearCode_varshamov_gilbert {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {k d : ℕ} (hk : k ≤ Fintype.card ι) (hd1 : 1 ≤ d)
    (hvg : d = 1 ∨ hammingBallVolume (Fintype.card F) (Fintype.card ι - 1) (d - 2) <
      Fintype.card F ^ (Fintype.card ι - k)) :
    ∃ C : LinearCode F ι, Module.finrank F C = k ∧ ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := by
  classical
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  suffices ∃ C₀ : LinearCode F (Fin n),
      Module.finrank F C₀ = k ∧ ∀ x ∈ C₀, x ≠ 0 → d ≤ hammingNorm x by
    obtain ⟨C₀, hdim₀, hwt₀⟩ := this
    refine ⟨reindex C₀ e, by rw [finrank_reindex, hdim₀], fun y hy hy0 ↦ ?_⟩
    obtain ⟨x, hx, hxy⟩ := mem_reindex.mp hy
    have hy_eq : y = x ∘ e := funext fun i ↦ (hxy i).symm
    subst hy_eq; rw [Equiv.hammingNorm_comp]; exact hwt₀ x hx fun h0 ↦ hy0 (by simp [h0])
  rcases eq_or_lt_of_le hd1 with rfl | hd2
  · let G : Matrix (Fin k) (Fin n) F :=
      Matrix.of fun r j ↦ (Pi.single ⟨r.val, r.isLt.trans_le hk⟩ (1 : F) : Fin n → F) j
    have hli_row : LinearIndependent F G.row := by
      rw [Fintype.linearIndependent_iff]; intro c hc r
      have hsum : ∑ x : Fin k, c x * G x ⟨r.val, r.isLt.trans_le hk⟩ = 0 := by
        simpa [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, Matrix.row_apply] using
          congrFun hc ⟨r.val, r.isLt.trans_le hk⟩
      have hterm : ∀ x : Fin k,
          c x * G x ⟨r.val, r.isLt.trans_le hk⟩ = if x = r then c r else 0 := fun x ↦ by
        by_cases hxr : x = r
        · subst hxr; simp [G, Pi.single_apply]
        · have hval : (⟨r.val, r.isLt.trans_le hk⟩ : Fin n) ≠ ⟨x.val, x.isLt.trans_le hk⟩ :=
            fun heq ↦ hxr (Fin.ext (congrArg Fin.val heq).symm)
          simp [G, Pi.single_apply, hxr, hval]
      simp_rw [hterm] at hsum; rw [Finset.sum_ite_eq' Finset.univ r] at hsum; simpa using hsum
    refine ⟨G.generatedBy, ?_, fun x _ hx0 ↦ Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hx0)⟩
    rw [Matrix.finrank_generatedBy, hli_row.rank_matrix, Fintype.card_fin]
  · have hvol : hammingBallVolume (Fintype.card F) (n - 1) (d - 2) < Fintype.card F ^ (n - k) :=
      hvg.resolve_left (by omega)
    set r := n - k; have hrn : r ≤ n := Nat.sub_le n k
    obtain ⟨h, hbasis, hdep⟩ := exists_parityCheck_columns_fin hrn hd2 hvol
    let H : Matrix (Fin r) (Fin n) F := Matrix.of fun i j ↦ h j i
    have hsurj : Function.Surjective H.mulVecLin := fun y ↦ by
      refine ⟨fun j ↦ if hj : j.val < r then y ⟨j.val, hj⟩ else 0, ?_⟩
      ext i; rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      have hterm : ∀ j : Fin n, H i j * (if hj : j.val < r then y ⟨j.val, hj⟩ else 0) =
          if j = ⟨i.val, i.isLt.trans_le hrn⟩ then y i else 0 := fun j ↦ by
        by_cases hj : j.val < r
        · simp only [hj, ↓reduceDIte, H, Matrix.of_apply]
          rw [congrFun (hbasis ⟨j.val, hj⟩) i, Pi.single_apply]
          by_cases hij : i.val = j.val
          · have hij_fin : i = ⟨j.val, hj⟩ := Fin.ext hij
            have hji_fin : j = ⟨i.val, i.isLt.trans_le hrn⟩ := Fin.ext hij.symm
            rw [ite_eq_left_iff.mpr fun hne ↦ absurd hij_fin hne,
              ite_eq_left_iff.mpr fun hne ↦ absurd hji_fin hne, one_mul, hij_fin]
          · have hij_fin : i ≠ ⟨j.val, hj⟩ := fun heq ↦ hij (congrArg Fin.val heq)
            have hji_fin : j ≠ ⟨i.val, i.isLt.trans_le hrn⟩ := fun h ↦ hij (congrArg Fin.val h).symm
            rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hij_fin,
              ite_eq_right_iff.mpr fun heq ↦ absurd heq hji_fin, zero_mul]
        · simp [hj, show j ≠ ⟨i.val, i.isLt.trans_le hrn⟩ from fun heq ↦ hj (heq ▸ i.isLt)]
      simp_rw [hterm]; simp
    refine ⟨H.checkedBy, ?_, fun x hx hx0 ↦ ?_⟩
    · rw [Matrix.finrank_checkedBy, Fintype.card_fin]
      have hrank : H.rank = r :=
        (Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj).trans (Fintype.card_fin r)
      rw [hrank]; omega
    · by_contra hlt; push Not at hlt
      have hx_ker : H *ᵥ x = 0 := Matrix.mem_checkedBy_iff.mp hx
      have hsum : ∑ j : Fin n, x j • h j = 0 := funext fun i ↦ by
        simpa [H, Matrix.mulVec, dotProduct, mul_comm] using congrFun hx_ker i
      exact hx0 (hdep x (by omega) hsum)

/-- Minimum-distance corollary of the linear Varshamov–Gilbert bound when `1 ≤ k`. -/
theorem exists_linearCode_hammingMinDist_varshamov_gilbert {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {k d : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) (hd1 : 1 ≤ d)
    (hvg : d = 1 ∨ hammingBallVolume (Fintype.card F) (Fintype.card ι - 1) (d - 2) <
      Fintype.card F ^ (Fintype.card ι - k)) :
    ∃ C : LinearCode F ι, Module.finrank F C = k ∧ d ≤ (C : Set (ι → F)).hammingMinDist := by
  obtain ⟨C, hdim, hwt⟩ := exists_linearCode_varshamov_gilbert hk hd1 hvg
  have hC_ne : C.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have hc0 : C = ⊥ := by
      ext x; change x ∈ C.toAddSubgroup ↔ x ∈ (⊥ : LinearCode F ι)
      rw [hbot, AddSubgroup.mem_bot, Submodule.mem_bot]
    rw [hc0, finrank_bot] at hdim; omega
  exact ⟨C, hdim, (Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup) hC_ne).mpr hwt⟩

end LinearCode
end GilbertVarshamov

end TauCeti
