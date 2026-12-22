module

public import PaperLib.InformationTheory.Coding.SpherePacking

import PaperLib.Combinatorics.SetFamily.Katona
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Ring

/-!
# Hamming Anticodes, Kleitman's Binary Diametric Theorem, and Small-Diameter Bounds

This module develops the theory of Hamming anticodes (diameter-bounded codes) on canonical
`Mathlib` and `TauCeti` Hamming spaces `ι → α`:

1. **Hamming anticodes, extremal size, and maximal anticodes**: defines `TauCeti.IsAnticode`,
   `TauCeti.anticodes`, `TauCeti.maxAnticodeCard`, `TauCeti.IsMaximalAnticode`, and
   `TauCeti.maximalAnticodes`, together with monotonicity, Hamming-ball and coordinate-subcube
   lower bounds, inclusion-maximality and ball-intersection characterizations, maximal-extension
   existence, container-style upper and lower bounds on `#(anticodes ι α d)`, and transport across
   coordinate and alphabet equivalences.
2. **Kleitman (1966) / Ahlswede–Katona (1977) Binary Diametric Theorem**: proves the exact value
   of `maxAnticodeCard ι α d` whenever `Fintype.card α = 2` and `d < Fintype.card ι`:
   `∑ j ∈ Finset.range (r + 1), (Fintype.card ι).choose j` for even `d = 2 * r`, and
   `2 * ∑ j ∈ Finset.range (r + 1), (Fintype.card ι - 1).choose j` for odd `d = 2 * r + 1`.
   The upper bound identifies `ι → α` with `Finset ι`, applies iterated down-compression
   (`Down.compression`) while preserving cardinality and not increasing Hamming diameter, passes
   to complements to obtain a `(Fintype.card ι - d)`-intersecting family, and invokes Katona's
   non-uniform `t`-intersection theorem (`Finset.card_le_katonaBound_of_isTIntersecting`).
3. **Ahlswede–Khachatrian family `K_i(n, d)` and exact `q`-ary small-diameter bounds**: defines
   `TauCeti.akAnticode n α d i`, proves its anticode property and exact cardinality
   `q ^ (d - 2 * i) * hammingBallVolume q (n - d + 2 * i) i`, and establishes exact formulas for
   `maxAnticodeCard ι α d` at `d = 0, 1, 2` (for `Fintype.card α + 1 ≤ Fintype.card ι`) and
   `d = 3` (for all sufficiently large `Fintype.card ι`).
4. **Concrete `[Nontrivial]` witnesses**: proves that `{0000, 0001, 0010, 0011} ⊆ Fin 4 → ZMod 2`
   is an inclusion-maximal `2`-anticode of size `4 < 5 = maxAnticodeCard (Fin 4) (ZMod 2) 2`, and
   certifies Kleitman sharpness on `Fin 4 → Bool` (`d = 2`) and `Fin 5 → Bool` (`d = 3`).

## Main declarations

- `TauCeti.IsAnticode`, `TauCeti.isAnticode_def`, `TauCeti.isAnticode_iff`,
  `TauCeti.IsAnticode.mono`, `TauCeti.isAnticode_hammingBall`:
  Hamming `d`-anticode predicate and basic properties.
- `TauCeti.anticodes`, `TauCeti.anticodes_def`, `TauCeti.mem_anticodes`,
  `TauCeti.maxAnticodeCard`, `TauCeti.maxAnticodeCard_def`,
  `TauCeti.card_le_maxAnticodeCard`, `TauCeti.exists_isAnticode_card_eq_maxAnticodeCard`,
  `TauCeti.hammingBallVolume_le_maxAnticodeCard`, `TauCeti.pow_le_maxAnticodeCard`,
  `TauCeti.maxAnticodeCard_congr`, `TauCeti.card_anticodes_congr`:
  the finset of all `d`-anticodes, extremal cardinality `maxAnticodeCard`, lower bounds, and
  equivalence transport.
- `TauCeti.IsMaximalAnticode`, `TauCeti.isMaximalAnticode_def`, `TauCeti.isMaximalAnticode_iff`,
  `TauCeti.maximalAnticodes`, `TauCeti.maximalAnticodes_def`, `TauCeti.mem_maximalAnticodes`,
  `TauCeti.isMaximalAnticode_iff_forall_subset`,
  `TauCeti.isMaximalAnticode_iff_eq_biInter_hammingBall`,
  `TauCeti.exists_isMaximalAnticode_subset`,
  `TauCeti.two_pow_maxAnticodeCard_le_card_anticodes`,
  `TauCeti.card_anticodes_le_sum_two_pow`,
  `TauCeti.card_anticodes_le_card_maximalAnticodes_mul_two_pow`:
  inclusion-maximal anticodes and enumeration bounds.
- `TauCeti.maxAnticodeCard_binary_even`, `TauCeti.maxAnticodeCard_binary_odd`:
  Kleitman (1966) / Ahlswede–Katona (1977) binary diametric theorem.
- `TauCeti.akAnticode`, `TauCeti.akAnticode_def`, `TauCeti.mem_akAnticode`,
  `TauCeti.isAnticode_akAnticode`, `TauCeti.card_akAnticode`:
  Ahlswede–Khachatrian extremal anticode families `K_i(n, d)`.
- `TauCeti.maxAnticodeCard_zero`, `TauCeti.maxAnticodeCard_one`,
  `TauCeti.maxAnticodeCard_two`, `TauCeti.maxAnticodeCard_three_eventually`:
  exact `q`-ary small-diameter anticode cardinalities for `d = 0, 1, 2, 3`.
- `TauCeti.exists_isMaximalAnticode_fin_four_zmod_two`,
  `TauCeti.maxAnticodeCard_fin_four_bool_two`, `TauCeti.maxAnticodeCard_fin_five_bool_three`:
  nontrivial concrete witnesses.

## References

* Jiaqi Liao, Hong Liu, Guiying Yan, *Isodiametric inequality for vector spaces*,
  arXiv:2503.19239 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function
open scoped FinsetFamily

namespace TauCeti

/-! ### 1. Core definitions and API for Hamming anticodes -/

section BasicDefs

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- A finite code `A : Finset (ι → α)` is a `d`-anticode (has Hamming diameter at most `d`) if
every pair of words `x, y ∈ A` satisfies `hammingDist x y ≤ d`. -/
def IsAnticode (A : Finset (ι → α)) (d : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ d

/-- Definitional expansion of `TauCeti.IsAnticode`. -/
theorem isAnticode_def (A : Finset (ι → α)) (d : ℕ) :
    IsAnticode A d = (∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ d) := by rfl

/-- Equivalence characterization of `TauCeti.IsAnticode`. -/
@[simp, grind =] theorem isAnticode_iff {A : Finset (ι → α)} {d : ℕ} :
    IsAnticode A d ↔ ∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ d := by rfl

/-- The empty code is a `d`-anticode for every `d`. -/
theorem isAnticode_empty (d : ℕ) : IsAnticode (∅ : Finset (ι → α)) d := by
  simp [isAnticode_iff]

/-- Every singleton code `{x}` is a `d`-anticode for every `d`. -/
theorem isAnticode_singleton (x : ι → α) (d : ℕ) : IsAnticode ({x} : Finset (ι → α)) d := by
  simp [isAnticode_iff]

/-- Monotonicity of `IsAnticode` in the diameter bound `d`. -/
theorem IsAnticode.mono {A : Finset (ι → α)} {d₁ d₂ : ℕ} (hA : IsAnticode A d₁) (hd : d₁ ≤ d₂) :
    IsAnticode A d₂ :=
  fun x hx y hy ↦ (hA x hx y hy).trans hd

/-- Antitonicity of `IsAnticode` under subsets. -/
theorem IsAnticode.subset {A B : Finset (ι → α)} {d : ℕ} (hB : IsAnticode B d) (hAB : A ⊆ B) :
    IsAnticode A d :=
  fun x hx y hy ↦ hB x (hAB hx) y (hAB hy)

/-- Every `A : Finset (ι → α)` is a `d`-anticode whenever `Fintype.card ι ≤ d`. -/
theorem isAnticode_of_card_le (A : Finset (ι → α)) {d : ℕ} (hd : Fintype.card ι ≤ d) :
    IsAnticode A d :=
  fun _ _ _ _ ↦ hammingDist_le_card_fintype.trans hd

/-- A closed Hamming ball of radius `r` is a `(2 * r)`-anticode. -/
theorem isAnticode_hammingBall [Fintype α] (x : ι → α) (r : ℕ) :
    IsAnticode (hammingBall x r) (2 * r) := by
  intro y hy z hz
  rw [mem_hammingBall] at hy hz
  have htri : hammingDist y z ≤ hammingDist x y + hammingDist x z := by
    simpa [hammingDist_comm y x] using hammingDist_triangle y x z
  omega

/-- A `d`-anticode `A` is inclusion-maximal (`IsMaximalAnticode A d`) if it is a `d`-anticode and
every word `y` within Hamming distance `d` of every `x ∈ A` already belongs to `A`. -/
def IsMaximalAnticode (A : Finset (ι → α)) (d : ℕ) : Prop :=
  IsAnticode A d ∧ ∀ y : ι → α, (∀ x ∈ A, hammingDist y x ≤ d) → y ∈ A

/-- Definitional expansion of `TauCeti.IsMaximalAnticode`. -/
theorem isMaximalAnticode_def (A : Finset (ι → α)) (d : ℕ) :
    IsMaximalAnticode A d =
      (IsAnticode A d ∧ ∀ y : ι → α, (∀ x ∈ A, hammingDist y x ≤ d) → y ∈ A) := by rfl

/-- Equivalence characterization of `TauCeti.IsMaximalAnticode`. -/
@[simp, grind =] theorem isMaximalAnticode_iff {A : Finset (ι → α)} {d : ℕ} :
    IsMaximalAnticode A d ↔
      IsAnticode A d ∧ ∀ y : ι → α, (∀ x ∈ A, hammingDist y x ≤ d) → y ∈ A := by rfl

/-- Inclusion-maximality characterization: `A` is a maximal `d`-anticode if and only if `A` is a
`d`-anticode and every `d`-anticode containing `A` equals `A`. -/
theorem isMaximalAnticode_iff_forall_subset {A : Finset (ι → α)} {d : ℕ} :
    IsMaximalAnticode A d ↔
      IsAnticode A d ∧ ∀ B : Finset (ι → α), IsAnticode B d → A ⊆ B → B = A := by
  classical
  rw [isMaximalAnticode_iff]
  refine and_congr_right fun hA ↦
    ⟨fun hmax B hB hAB ↦ Finset.Subset.antisymm ?_ hAB, fun hsub y hy ↦ ?_⟩
  · intro y hyB
    exact hmax y fun x hxA ↦ hB y hyB x (hAB hxA)
  · have hins : IsAnticode (insert y A) d := by
      intro u hu v hv
      rcases mem_insert.mp hu with rfl | huA <;> rcases mem_insert.mp hv with rfl | hvA
      · simp
      · exact hy v hvA
      · rw [hammingDist_comm]; exact hy u huA
      · exact hA u huA v hvA
    have heq := hsub (insert y A) hins (subset_insert y A)
    exact heq ▸ mem_insert_self y A

/-- Ball-intersection characterization of maximal `d`-anticodes: for any `A : Finset (ι → α)`,
`IsMaximalAnticode A d` holds if and only if `A` is a `d`-anticode and `A` equals the intersection
of all closed Hamming balls `hammingBall x d` (`x ∈ A`). -/
theorem isMaximalAnticode_iff_eq_biInter_hammingBall [Fintype α] {A : Finset (ι → α)} {d : ℕ} :
    IsMaximalAnticode A d ↔
      IsAnticode A d ∧ (A : Set (ι → α)) = ⋂ x ∈ A, (hammingBall x d : Set (ι → α)) := by
  rw [isMaximalAnticode_iff]
  refine and_congr_right fun hA ↦ ⟨fun hmax ↦ ?_, fun heq y hy ↦ ?_⟩
  · ext y
    simp only [mem_coe, Set.mem_iInter, mem_hammingBall]
    refine ⟨fun hy x hx ↦ hA x hx y hy, fun hy ↦ hmax y fun x hx ↦ ?_⟩
    rw [hammingDist_comm]; exact hy x hx
  · have hmem : y ∈ (⋂ x ∈ A, (hammingBall x d : Set (ι → α))) := by
      simp only [Set.mem_iInter, mem_coe, mem_hammingBall]
      intro x hx; rw [hammingDist_comm]; exact hy x hx
    exact mem_coe.mp (heq ▸ hmem)

end BasicDefs

section FinsetAndMax

variable (ι α : Type*) [Fintype ι] [Fintype α] [DecidableEq α]

/-- The finite set of all `d`-anticodes in `ι → α`. -/
noncomputable def anticodes (d : ℕ) : Finset (Finset (ι → α)) := by
  classical exact Finset.univ.filter fun A : Finset (ι → α) ↦ IsAnticode A d

/-- Definitional expansion of `TauCeti.anticodes`. -/
theorem anticodes_def [DecidableEq ι] (d : ℕ) :
    anticodes ι α d =
      @Finset.filter (Finset (ι → α)) (fun A ↦ IsAnticode A d)
        (fun A ↦ inferInstanceAs (Decidable (∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ d)))
        Finset.univ := by
  classical ext A; unfold anticodes; simp

/-- The maximum cardinality of a `d`-anticode in `ι → α`. -/
noncomputable def maxAnticodeCard (d : ℕ) : ℕ :=
  (anticodes ι α d).sup Finset.card

/-- Definitional expansion of `TauCeti.maxAnticodeCard`. -/
theorem maxAnticodeCard_def (d : ℕ) :
    maxAnticodeCard ι α d = (anticodes ι α d).sup Finset.card := by rfl

/-- The finite set of all inclusion-maximal `d`-anticodes in `ι → α`. -/
noncomputable def maximalAnticodes (d : ℕ) : Finset (Finset (ι → α)) := by
  classical exact Finset.univ.filter fun A : Finset (ι → α) ↦ IsMaximalAnticode A d

/-- Definitional expansion of `TauCeti.maximalAnticodes`. -/
theorem maximalAnticodes_def [DecidableEq ι] (d : ℕ) :
    maximalAnticodes ι α d =
      @Finset.filter (Finset (ι → α)) (fun A ↦ IsMaximalAnticode A d)
        (Classical.decPred _) Finset.univ := by
  classical ext A; unfold maximalAnticodes; simp

end FinsetAndMax

section BasicAPI

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- Membership characterization for `TauCeti.anticodes`. -/
@[simp, grind =] theorem mem_anticodes {d : ℕ} {A : Finset (ι → α)} :
    A ∈ anticodes ι α d ↔ IsAnticode A d := by
  classical unfold anticodes; simp

/-- Membership characterization for `TauCeti.maximalAnticodes`. -/
@[simp, grind =] theorem mem_maximalAnticodes {d : ℕ} {A : Finset (ι → α)} :
    A ∈ maximalAnticodes ι α d ↔ IsMaximalAnticode A d := by
  classical unfold maximalAnticodes; simp

omit [DecidableEq α] in
private lemma card_piFinset_ite_univ [DecidableEq ι] (S : Finset ι) (x : ι → α) :
    #(Fintype.piFinset fun i : ι ↦ if i ∈ S then (Finset.univ : Finset α) else {x i}) =
      Fintype.card α ^ #S := by
  rw [Fintype.card_piFinset]
  have hterm : ∀ i : ι,
      #(if i ∈ S then (Finset.univ : Finset α) else {x i}) = if i ∈ S then Fintype.card α else 1 :=
    fun i ↦ by split_ifs <;> simp
  simp_rw [hterm, prod_ite, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter, prod_const]

/-- Every `d`-anticode has cardinality at most `maxAnticodeCard ι α d`. -/
theorem card_le_maxAnticodeCard {A : Finset (ι → α)} {d : ℕ} (hA : IsAnticode A d) :
    #A ≤ maxAnticodeCard ι α d :=
  Finset.le_sup (f := Finset.card) (mem_anticodes.mpr hA)

/-- Upper-bound characterization of `maxAnticodeCard ι α d`. -/
theorem maxAnticodeCard_le_iff {d k : ℕ} :
    maxAnticodeCard ι α d ≤ k ↔ ∀ A : Finset (ι → α), IsAnticode A d → #A ≤ k := by
  rw [maxAnticodeCard_def, Finset.sup_le_iff]; simp only [mem_anticodes]

/-- Attainment: there exists a `d`-anticode of exact cardinality `maxAnticodeCard ι α d`. -/
theorem exists_isAnticode_card_eq_maxAnticodeCard (d : ℕ) :
    ∃ A : Finset (ι → α), IsAnticode A d ∧ #A = maxAnticodeCard ι α d := by
  have hne : (anticodes ι α d).Nonempty := ⟨∅, mem_anticodes.mpr (isAnticode_empty d)⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image (anticodes ι α d) Finset.card hne
  refine ⟨A, mem_anticodes.mp hA, le_antisymm (card_le_maxAnticodeCard (mem_anticodes.mp hA)) ?_⟩
  exact maxAnticodeCard_le_iff.mpr fun B hB ↦ hmax B (mem_anticodes.mpr hB)

/-- Monotonicity of `maxAnticodeCard` in `d`. -/
theorem maxAnticodeCard_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    maxAnticodeCard ι α d₁ ≤ maxAnticodeCard ι α d₂ :=
  maxAnticodeCard_le_iff.mpr fun _ hA ↦ card_le_maxAnticodeCard (hA.mono hd)

/-- Lower bound from a closed Hamming ball of radius `r`:
`hammingBallVolume (Fintype.card α) (Fintype.card ι) r ≤ maxAnticodeCard ι α (2 * r)` whenever
`Nonempty α`. -/
theorem hammingBallVolume_le_maxAnticodeCard [Nonempty α] (r : ℕ) :
    hammingBallVolume (Fintype.card α) (Fintype.card ι) r ≤ maxAnticodeCard ι α (2 * r) := by
  let x₀ : ι → α := fun _ ↦ Classical.arbitrary α
  calc hammingBallVolume (Fintype.card α) (Fintype.card ι) r
      = #(hammingBall x₀ r) := (card_hammingBall x₀ r).symm
    _ ≤ maxAnticodeCard ι α (2 * r) := card_le_maxAnticodeCard (isAnticode_hammingBall x₀ r)

/-- Coordinate subcube lower bound: for `d ≤ Fintype.card ι` and `Nonempty α`,
`(Fintype.card α) ^ d ≤ maxAnticodeCard ι α d`. -/
theorem pow_le_maxAnticodeCard [Nonempty α] {d : ℕ} (hd : d ≤ Fintype.card ι) :
    Fintype.card α ^ d ≤ maxAnticodeCard ι α d := by
  classical
  obtain ⟨S, -, hS⟩ := (Finset.univ : Finset ι).exists_subset_card_eq (by simpa using hd)
  let x₀ : ι → α := fun _ ↦ Classical.arbitrary α
  let C : Finset (ι → α) :=
    Fintype.piFinset fun i : ι ↦ if i ∈ S then (Finset.univ : Finset α) else {x₀ i}
  have hC_anti : IsAnticode C d := fun x hx y hy ↦ by
    rw [Fintype.mem_piFinset] at hx hy
    have hsub : (Finset.univ.filter fun i : ι ↦ x i ≠ y i) ⊆ S := fun i hi ↦ by
      by_contra hiS
      have hx' := hx i; have hy' := hy i
      simp only [hiS, ↓reduceIte, mem_singleton] at hx' hy'
      exact (mem_filter.mp hi).2 (hx'.trans hy'.symm)
    exact (card_le_card hsub).trans hS.le
  exact (by rw [card_piFinset_ite_univ, hS] : #C = Fintype.card α ^ d) ▸
    card_le_maxAnticodeCard hC_anti

/-- Lower bound on the total number of `d`-anticodes:
`2 ^ maxAnticodeCard ι α d ≤ #(anticodes ι α d)`. -/
theorem two_pow_maxAnticodeCard_le_card_anticodes (d : ℕ) :
    2 ^ maxAnticodeCard ι α d ≤ #(anticodes ι α d) := by
  obtain ⟨A, hA, hcard⟩ := exists_isAnticode_card_eq_maxAnticodeCard (ι := ι) (α := α) d
  have hsub : A.powerset ⊆ anticodes ι α d := fun B hB ↦
    mem_anticodes.mpr (hA.subset (mem_powerset.mp hB))
  calc 2 ^ maxAnticodeCard ι α d = 2 ^ #A := by rw [hcard]
    _ = #A.powerset := (card_powerset A).symm
    _ ≤ #(anticodes ι α d) := card_le_card hsub

end BasicAPI

/-- Every `d`-anticode `A` in a finite alphabet space is contained in some inclusion-maximal
`d`-anticode `M`. -/
theorem exists_isMaximalAnticode_subset {ι α : Type*} [Fintype ι] [Finite α] [DecidableEq α]
    {A : Finset (ι → α)} {d : ℕ} (hA : IsAnticode A d) :
    ∃ M : Finset (ι → α), A ⊆ M ∧ IsMaximalAnticode M d := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let ℱ : Finset (Finset (ι → α)) := (anticodes ι α d).filter fun B ↦ A ⊆ B
  have hne : ℱ.Nonempty := ⟨A, mem_filter.mpr ⟨mem_anticodes.mpr hA, Subset.rfl⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image ℱ Finset.card hne
  obtain ⟨hM_anti, hAM⟩ := mem_filter.mp hM
  refine ⟨M, hAM, isMaximalAnticode_iff_forall_subset.mpr ⟨mem_anticodes.mp hM_anti, ?_⟩⟩
  intro B hB hMB
  have hBℱ : B ∈ ℱ := mem_filter.mpr ⟨mem_anticodes.mpr hB, hAM.trans hMB⟩
  exact (Finset.eq_of_subset_of_card_le hMB (hmax B hBℱ)).symm

section BasicAPI2

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- Upper bound on `#(anticodes ι α d)` as a sum of `2 ^ #M` over maximal `d`-anticodes `M`. -/
theorem card_anticodes_le_sum_two_pow (d : ℕ) :
    #(anticodes ι α d) ≤ ∑ M ∈ maximalAnticodes ι α d, 2 ^ #M := by
  classical
  have hsub : anticodes ι α d ⊆ (maximalAnticodes ι α d).biUnion Finset.powerset := fun A hA ↦ by
    obtain ⟨M, hAM, hM⟩ := exists_isMaximalAnticode_subset (mem_anticodes.mp hA)
    exact mem_biUnion.mpr ⟨M, mem_maximalAnticodes.mpr hM, mem_powerset.mpr hAM⟩
  calc #(anticodes ι α d)
      ≤ #((maximalAnticodes ι α d).biUnion Finset.powerset) := card_le_card hsub
    _ ≤ ∑ M ∈ maximalAnticodes ι α d, #M.powerset := card_biUnion_le
    _ = ∑ M ∈ maximalAnticodes ι α d, 2 ^ #M := by simp_rw [card_powerset]

/-- Container-style upper bound:
`#(anticodes ι α d) ≤ #(maximalAnticodes ι α d) * 2 ^ maxAnticodeCard ι α d`. -/
theorem card_anticodes_le_card_maximalAnticodes_mul_two_pow (d : ℕ) :
    #(anticodes ι α d) ≤ #(maximalAnticodes ι α d) * 2 ^ maxAnticodeCard ι α d := by
  calc #(anticodes ι α d)
      ≤ ∑ M ∈ maximalAnticodes ι α d, 2 ^ #M := card_anticodes_le_sum_two_pow d
    _ ≤ ∑ _M ∈ maximalAnticodes ι α d, 2 ^ maxAnticodeCard ι α d := by
        refine sum_le_sum fun M hM ↦ Nat.pow_le_pow_right (by omega) ?_
        exact card_le_maxAnticodeCard (isMaximalAnticode_iff.mp (mem_maximalAnticodes.mp hM)).1
    _ = #(maximalAnticodes ι α d) * 2 ^ maxAnticodeCard ι α d := by
        rw [sum_const, smul_eq_mul]

private lemma hammingDist_arrowCongr {ι₁ ι₂ α₁ α₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq α₁] [DecidableEq α₂] (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) (x y : ι₁ → α₁) :
    hammingDist (Equiv.arrowCongr eι eα x) (Equiv.arrowCongr eι eα y) = hammingDist x y := by
  classical
  rw [hammingDist, hammingDist]
  refine Finset.card_nbij (fun i₂ : ι₂ ↦ eι.symm i₂) ?_ ?_ ?_
  · intro i₂ hi₂
    rw [mem_coe, mem_filter] at hi₂ ⊢
    exact ⟨mem_univ _, fun h ↦ hi₂.2 (by simp [Equiv.arrowCongr, h])⟩
  · intro _ _ _ _ h; exact eι.symm.injective h
  · intro i₁ hi₁
    rw [mem_coe, mem_filter] at hi₁
    refine ⟨eι i₁, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun h ↦ hi₁.2 ?_⟩),
      eι.symm_apply_apply i₁⟩
    simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply] at h
    exact eα.injective h

private lemma isAnticode_map_arrowCongr {ι₁ ι₂ α₁ α₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq α₁] [DecidableEq α₂] (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) {A : Finset (ι₁ → α₁)}
    {d : ℕ} (hA : IsAnticode A d) :
    IsAnticode (A.map (Equiv.arrowCongr eι eα).toEmbedding) d := fun u hu v hv ↦ by
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hu; obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
  simpa [hammingDist_arrowCongr] using hA x hx y hy

/-- Equivalence transport for `maxAnticodeCard` under coordinate and alphabet bijections. -/
theorem maxAnticodeCard_congr {ι₁ ι₂ α₁ α₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) (d : ℕ) :
    maxAnticodeCard ι₁ α₁ d = maxAnticodeCard ι₂ α₂ d := by
  classical
  refine le_antisymm ?_ ?_ <;> (rw [maxAnticodeCard_le_iff]; intro A hA)
  · simpa [card_map] using card_le_maxAnticodeCard (isAnticode_map_arrowCongr eι eα hA)
  · simpa [card_map] using card_le_maxAnticodeCard (isAnticode_map_arrowCongr eι.symm eα.symm hA)

/-- Equivalence transport for `#(anticodes ι α d)` under coordinate and alphabet bijections. -/
theorem card_anticodes_congr {ι₁ ι₂ α₁ α₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) (d : ℕ) :
    #(anticodes ι₁ α₁ d) = #(anticodes ι₂ α₂ d) := by
  classical
  refine Finset.card_nbij' (fun A ↦ A.map (Equiv.arrowCongr eι eα).toEmbedding)
    (fun B ↦ B.map (Equiv.arrowCongr eι.symm eα.symm).toEmbedding)
    (fun A hA ↦ mem_coe.mpr (mem_anticodes.mpr
      (isAnticode_map_arrowCongr eι eα (mem_anticodes.mp (mem_coe.mp hA)))))
    (fun B hB ↦ mem_coe.mpr (mem_anticodes.mpr
      (isAnticode_map_arrowCongr eι.symm eα.symm (mem_anticodes.mp (mem_coe.mp hB)))))
    (fun _ _ ↦ by ext x; simp) (fun _ _ ↦ by ext y; simp)

end BasicAPI2

/-! ### 2. Kleitman (1966) / Ahlswede–Katona (1977) Binary Diametric Theorem -/

section Kleitman

private lemma symmDiff_erase_le_of_downCompress {ι : Type*} [DecidableEq ι]
    (a : ι) {ℱ : Finset (Finset ι)} {d : ℕ}
    (hℱ : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ d) :
    ∀ X ∈ 𝓓 a ℱ, ∀ Y ∈ 𝓓 a ℱ, #(symmDiff X Y) ≤ d := by
  intro X hX Y hY
  have hcase (U V : Finset ι) (hVa : a ∉ V) : #(symmDiff U V) ≤ #(symmDiff (insert a U) V) := by
    refine card_le_card fun x hx ↦ ?_
    rw [mem_symmDiff] at hx ⊢
    rcases hx with ⟨hxU, hxV⟩ | ⟨hxV, hxU⟩
    · exact Or.inl ⟨mem_insert_of_mem hxU, hxV⟩
    · refine Or.inr ⟨hxV, fun h ↦ ?_⟩
      rcases mem_insert.mp h with rfl | h'
      · exact hVa hxV
      · exact hxU h'
  have hins_eq (U V : Finset ι) (hUa : a ∉ U) (hVa : a ∉ V) :
      symmDiff (insert a U) (insert a V) = symmDiff U V := by
    ext x; simp only [mem_symmDiff, mem_insert]
    by_cases hxa : x = a
    · subst hxa; simp [hUa, hVa]
    · simp [hxa]
  have hcross (U V : Finset ι) (hUa : a ∈ U) (hVa : a ∉ V) :
      #(symmDiff U V) = #(symmDiff (U.erase a) (insert a V)) := by
    have h1 : symmDiff U V = insert a (symmDiff (U.erase a) V) := by
      ext x; simp only [mem_symmDiff, mem_insert, mem_erase]
      by_cases hxa : x = a
      · subst hxa; simp [hUa, hVa]
      · simp [hxa]
    have h2 : symmDiff (U.erase a) (insert a V) = insert a (symmDiff (U.erase a) V) := by
      ext x; simp only [mem_symmDiff, mem_insert, mem_erase]
      by_cases hxa : x = a
      · subst hxa; simp [hVa]
      · simp [hxa]
    rw [h1, h2]
  rcases Down.mem_compression.mp hX with ⟨hXℱ, hXe⟩ | ⟨hXn, hXins⟩ <;>
    rcases Down.mem_compression.mp hY with ⟨hYℱ, hYe⟩ | ⟨hYn, hYins⟩
  · exact hℱ X hXℱ Y hYℱ
  · have hYa : a ∉ Y := fun ha ↦ hYn (by rwa [← insert_eq_of_mem ha])
    by_cases hXa : a ∈ X
    · rw [hcross X Y hXa hYa]; exact hℱ (X.erase a) hXe (insert a Y) hYins
    · rw [symmDiff_comm]; exact (hcase Y X hXa).trans (hℱ (insert a Y) hYins X hXℱ)
  · have hXa : a ∉ X := fun ha ↦ hXn (by rwa [← insert_eq_of_mem ha])
    by_cases hYa : a ∈ Y
    · rw [symmDiff_comm, hcross Y X hYa hXa, symmDiff_comm]
      exact hℱ (insert a X) hXins (Y.erase a) hYe
    · exact (hcase X Y hYa).trans (hℱ (insert a X) hXins Y hYℱ)
  · have hXa : a ∉ X := fun ha ↦ hXn (by rwa [← insert_eq_of_mem ha])
    have hYa : a ∉ Y := fun ha ↦ hYn (by rwa [← insert_eq_of_mem ha])
    rw [← hins_eq X Y hXa hYa]; exact hℱ (insert a X) hXins (insert a Y) hYins

private lemma exists_isLowerSet_card_eq_diam_le {ι : Type*} [DecidableEq ι]
    (ℱ : Finset (Finset ι)) {d : ℕ}
    (hℱ : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ d) :
    ∃ 𝒢 : Finset (Finset ι), IsLowerSet (𝒢 : Set (Finset ι)) ∧ #𝒢 = #ℱ ∧
      ∀ X ∈ 𝒢, ∀ Y ∈ 𝒢, #(symmDiff X Y) ≤ d := by
  let w := ∑ X ∈ ℱ, #X
  have hw : ∑ X ∈ ℱ, #X = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing ℱ with
  | ind w ih =>
    by_cases hcomp : ∀ a : ι, Down.IsCompressed a ℱ
    · exact ⟨ℱ, Down.isLowerSet_iff_forall_isCompressed.mpr hcomp, rfl, hℱ⟩
    · push Not at hcomp; obtain ⟨a, ha⟩ := hcomp
      have hlt : ∑ X ∈ 𝓓 a ℱ, #X < w := hw ▸ Down.sum_card_compression_lt_of_not_isCompressed ha
      obtain ⟨𝒢, h𝒢low, h𝒢card, h𝒢diam⟩ :=
        ih _ hlt (𝓓 a ℱ) (symmDiff_erase_le_of_downCompress a hℱ) rfl
      exact ⟨𝒢, h𝒢low, h𝒢card.trans (Down.card_compression a ℱ), h𝒢diam⟩

private lemma card_le_katonaBound_of_symmDiff_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℱ : Finset (Finset ι)} {d : ℕ} (hd : d < Fintype.card ι)
    (hℱ : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ d) :
    #ℱ ≤ Finset.katonaBound (Fintype.card ι) (Fintype.card ι - d) := by
  obtain ⟨𝒢, h𝒢low, h𝒢card, h𝒢diam⟩ := exists_isLowerSet_card_eq_diam_le ℱ hℱ
  let ℋ : Finset (Finset ι) := 𝒢.image (·ᶜ)
  have hℋcard : #ℋ = #ℱ := by rw [card_image_of_injective _ compl_injective, h𝒢card]
  have hℋt : (ℋ : Set (Finset ι)).IsTIntersecting (Fintype.card ι - d) := by
    intro A hA B hB
    obtain ⟨X, hX, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    have hsd_eq : symmDiff (X \ Y) Y = X ∪ Y := by
      ext i; simp only [mem_symmDiff, mem_sdiff, mem_union]; tauto
    have hunion_le : #(X ∪ Y) ≤ d := hsd_eq ▸ h𝒢diam (X \ Y) (h𝒢low sdiff_subset hX) Y hY
    rw [← compl_union, card_compl]; omega
  rw [← hℋcard]
  exact Finset.card_le_katonaBound_of_isTIntersecting (by omega) (by omega) hℋt

private lemma sum_Icc_choose_eq_range {n r : ℕ} (hr : r ≤ n) :
    ∑ i ∈ Finset.Icc (n - r) n, n.choose i = ∑ j ∈ Finset.range (r + 1), n.choose j := by
  refine Finset.sum_nbij' (fun i ↦ n - i) (fun j ↦ n - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_Icc] at hi; rw [mem_range]; omega
  · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
  · intro i hi; rw [mem_Icc] at hi; omega
  · intro j hj; rw [mem_range] at hj; omega
  · intro i hi; rw [mem_Icc] at hi; exact (Nat.choose_symm hi.2).symm

private lemma katonaBound_sub_even {n r : ℕ} (hr : 2 * r < n) :
    Finset.katonaBound n (n - 2 * r) = ∑ j ∈ Finset.range (r + 1), n.choose j := by
  have heven : Even (n + (n - 2 * r)) := ⟨n - r, by omega⟩
  rw [Finset.katonaBound_of_even heven, show (n + (n - 2 * r)) / 2 = n - r by omega]
  exact sum_Icc_choose_eq_range (by omega)

private lemma katonaBound_sub_odd {n r : ℕ} (hr : 2 * r + 1 < n) :
    Finset.katonaBound n (n - (2 * r + 1)) = 2 * ∑ j ∈ Finset.range (r + 1), (n - 1).choose j := by
  have hodd : Odd (n + (n - (2 * r + 1))) := ⟨n - r - 1, by omega⟩
  rw [Finset.katonaBound_of_odd hodd,
    show (n + (n - (2 * r + 1)) + 1) / 2 = n - r by omega,
    show (n + (n - (2 * r + 1)) - 1) / 2 = n - r - 1 by omega,
    sum_Icc_choose_eq_range (by omega)]
  have hmid : (n - 1).choose (n - r - 1) = (n - 1).choose r := by
    rw [← Nat.choose_symm (by omega : r ≤ n - 1), show n - 1 - r = n - r - 1 by omega]
  rw [hmid]
  have hpascal : ∀ (m k : ℕ),
      (∑ j ∈ Finset.range (k + 1), (m + 1).choose j) + m.choose k =
        2 * ∑ j ∈ Finset.range (k + 1), m.choose j := fun m k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ (fun j ↦ (m + 1).choose j) (k + 1),
        Finset.sum_range_succ (fun j ↦ m.choose j) (k + 1),
        Nat.choose_succ_succ m k]
      simp only [Nat.succ_eq_add_one] at *
      omega
  have hn1 : (n - 1) + 1 = n := by omega
  simpa [hn1] using hpascal (n - 1) r

private lemma maxAnticodeCard_bool_le_katonaBound {ι : Type*} [Fintype ι]
    {d : ℕ} (hd : d < Fintype.card ι) :
    maxAnticodeCard ι Bool d ≤ Finset.katonaBound (Fintype.card ι) (Fintype.card ι - d) := by
  classical
  rw [maxAnticodeCard_le_iff]; intro A hA
  let supp : (ι → Bool) → Finset ι := fun x ↦ Finset.univ.filter fun i ↦ x i = true
  have hsupp_inj : Function.Injective supp := fun x y hxy ↦ funext fun i ↦ by
    have hmem : (i ∈ supp x) ↔ (i ∈ supp y) := by rw [hxy]
    simp only [supp, mem_filter, mem_univ, true_and] at hmem
    cases hx : x i <;> cases hy : y i <;> simp_all
  have hdist_eq : ∀ x y : ι → Bool, hammingDist x y = #(symmDiff (supp x) (supp y)) := fun x y ↦ by
    rw [hammingDist]; congr 1; ext i
    simp only [supp, mem_filter, mem_univ, true_and, mem_symmDiff]
    cases x i <;> cases y i <;> decide
  let ℱ : Finset (Finset ι) := A.image supp
  have hℱ_diam : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, #(symmDiff X Y) ≤ d := fun X hX Y hY ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hX; obtain ⟨y, hy, rfl⟩ := mem_image.mp hY
    rw [← hdist_eq x y]; exact hA x hx y hy
  rw [← card_image_of_injective A hsupp_inj]
  exact card_le_katonaBound_of_symmDiff_le hd hℱ_diam

/-- **Kleitman (1966) / Ahlswede–Katona (1977) Binary Diametric Theorem (even diameter)**:
over any binary alphabet `α` (`Fintype.card α = 2`), for every `2 * r < Fintype.card ι`,
`maxAnticodeCard ι α (2 * r) = ∑ j ∈ Finset.range (r + 1), (Fintype.card ι).choose j`. -/
theorem maxAnticodeCard_binary_even {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {r : ℕ} (hr : 2 * r < Fintype.card ι) :
    maxAnticodeCard ι α (2 * r) = ∑ j ∈ Finset.range (r + 1), (Fintype.card ι).choose j := by
  classical
  let eα : α ≃ Bool := Fintype.equivOfCardEq (by simp [hα])
  rw [maxAnticodeCard_congr (Equiv.refl ι) eα]
  refine le_antisymm
    ((maxAnticodeCard_bool_le_katonaBound hr).trans_eq (katonaBound_sub_even hr)) ?_
  simpa [hammingBallVolume_def] using hammingBallVolume_le_maxAnticodeCard (ι := ι) (α := Bool) r

private lemma card_cylinder_ball {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (i₀ : ι) (c : ι → α) (r : ℕ) :
    #(Finset.univ.filter fun z : ι → α ↦ #((Finset.univ.erase i₀).filter fun k ↦ z k ≠ c k) ≤ r) =
      Fintype.card α * hammingBallVolume (Fintype.card α) (Fintype.card ι - 1) r := by
  let B : Finset ({k : ι // k ≠ i₀} → α) := hammingBall (fun k : {k : ι // k ≠ i₀} ↦ c k.val) r
  have hdist (z : ι → α) : hammingDist (fun k : {k : ι // k ≠ i₀} ↦ c k.val)
      (fun k : {k : ι // k ≠ i₀} ↦ z k.val) =
      #((Finset.univ.erase i₀).filter fun k ↦ z k ≠ c k) := by
    rw [hammingDist]
    refine card_nbij (fun k : {k : ι // k ≠ i₀} ↦ k.val) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun k hk ↦ ?_)
    · rw [mem_coe, mem_filter] at hk ⊢; exact ⟨mem_erase.mpr ⟨k.property, mem_univ _⟩, Ne.symm hk.2⟩
    · rw [mem_coe, mem_filter] at hk
      exact ⟨⟨k, (mem_erase.mp hk.1).1⟩,
        mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, Ne.symm hk.2⟩), rfl⟩
  have hbij :
      #(Finset.univ.filter fun z : ι → α ↦ #((Finset.univ.erase i₀).filter fun k ↦ z k ≠ c k) ≤ r) =
      #((Finset.univ : Finset α) ×ˢ B) := by
    refine card_nbij' (fun z ↦ (z i₀, fun k : {k : ι // k ≠ i₀} ↦ z k.val))
      (fun p k ↦ if h : k = i₀ then p.1 else p.2 ⟨k, h⟩) ?_ ?_
      (fun _ _ ↦ funext fun k ↦ by by_cases hk : k = i₀ <;> simp [hk])
      (fun _ _ ↦ Prod.ext (by simp) (funext fun k ↦ by simp [k.property]))
    · intro z hz
      rw [mem_coe, mem_filter] at hz; rw [mem_coe, mem_product, mem_hammingBall]
      exact ⟨mem_univ _, (hdist z).trans_le hz.2⟩
    · intro p hp
      rw [mem_coe, mem_product, mem_hammingBall] at hp; rw [mem_coe, mem_filter]
      have h' := hdist (fun k ↦ if h : k = i₀ then p.1 else p.2 ⟨k, h⟩)
      have hsub : (fun k : {k : ι // k ≠ i₀} ↦
          if h : k.val = i₀ then p.1 else p.2 ⟨k.val, h⟩) = p.2 :=
        funext fun k ↦ by simp [k.property]
      rw [hsub] at h'
      exact ⟨mem_univ _, h'.symm.trans_le hp.2⟩
  rw [hbij, card_product, card_univ, card_hammingBall, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

/-- **Kleitman (1966) / Ahlswede–Katona (1977) Binary Diametric Theorem (odd diameter)**:
over any binary alphabet `α` (`Fintype.card α = 2`), for every `2 * r + 1 < Fintype.card ι`,
`maxAnticodeCard ι α (2 * r + 1) =
  2 * ∑ j ∈ Finset.range (r + 1), (Fintype.card ι - 1).choose j`. -/
theorem maxAnticodeCard_binary_odd {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {r : ℕ} (hr : 2 * r + 1 < Fintype.card ι) :
    maxAnticodeCard ι α (2 * r + 1) =
      2 * ∑ j ∈ Finset.range (r + 1), (Fintype.card ι - 1).choose j := by
  classical
  let eα : α ≃ Bool := Fintype.equivOfCardEq (by simp [hα])
  rw [maxAnticodeCard_congr (Equiv.refl ι) eα]
  refine le_antisymm
    ((maxAnticodeCard_bool_le_katonaBound hr).trans_eq (katonaBound_sub_odd hr)) ?_
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let C : Finset (ι → Bool) :=
    Finset.univ.filter fun x : ι → Bool ↦ #((Finset.univ.erase i₀).filter fun i ↦ x i ≠ false) ≤ r
  have hC_anti : IsAnticode C (2 * r + 1) := fun x hx y hy ↦ by
    have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
    have hsub : (Finset.univ.filter fun i : ι ↦ x i ≠ y i) ⊆
        insert i₀ (((Finset.univ.erase i₀).filter fun i ↦ x i ≠ false) ∪
          ((Finset.univ.erase i₀).filter fun i ↦ y i ≠ false)) := fun i hi ↦ by
      have hne_i : x i ≠ y i := (mem_filter.mp hi).2
      by_cases hi₀ : i = i₀
      · exact mem_insert.mpr (Or.inl hi₀)
      · refine mem_insert_of_mem (mem_union.mpr ?_)
        by_cases hxf : x i = false
        · exact Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hi₀, mem_univ i⟩,
            fun hyf ↦ hne_i (hxf.trans hyf.symm)⟩)
        · exact Or.inl (mem_filter.mpr ⟨mem_erase.mpr ⟨hi₀, mem_univ i⟩, hxf⟩)
    calc hammingDist x y ≤ #(insert i₀ (((Finset.univ.erase i₀).filter fun i ↦ x i ≠ false) ∪
          ((Finset.univ.erase i₀).filter fun i ↦ y i ≠ false))) := card_le_card hsub
      _ ≤ #(((Finset.univ.erase i₀).filter fun i ↦ x i ≠ false) ∪
          ((Finset.univ.erase i₀).filter fun i ↦ y i ≠ false)) + 1 := card_insert_le _ _
      _ ≤ #((Finset.univ.erase i₀).filter fun i ↦ x i ≠ false) +
          #((Finset.univ.erase i₀).filter fun i ↦ y i ≠ false) + 1 :=
        Nat.add_le_add_right (card_union_le _ _) 1
      _ ≤ 2 * r + 1 := by omega
  have hC_card : #C = 2 * ∑ j ∈ Finset.range (r + 1), (Fintype.card ι - 1).choose j := by
    simpa [C, hammingBallVolume_def] using card_cylinder_ball i₀ (fun _ : ι ↦ false) r
  exact hC_card ▸ card_le_maxAnticodeCard hC_anti

end Kleitman

/-! ### 3. Ahlswede–Khachatrian family `K_i(n, d)` and exact `q`-ary small-diameter bounds -/

section AhlswedeKhachatrian

/-- The Ahlswede–Khachatrian `d`-anticode family `K_i(n, d)` in `Fin n → α`: all words having at
most `i` nonzero entries among the first `n - d + 2 * i` coordinates. -/
def akAnticode (n : ℕ) (α : Type*) [Fintype α] [DecidableEq α] [Zero α] (d i : ℕ) :
    Finset (Fin n → α) :=
  Finset.univ.filter fun x : Fin n → α ↦
    #(Finset.univ.filter fun j : Fin n ↦ j.val < n - d + 2 * i ∧ x j ≠ 0) ≤ i

/-- Definitional expansion of `TauCeti.akAnticode`. -/
theorem akAnticode_def (n : ℕ) (α : Type*) [Fintype α] [DecidableEq α] [Zero α] (d i : ℕ) :
    akAnticode n α d i =
      Finset.univ.filter fun x : Fin n → α ↦
        #(Finset.univ.filter fun j : Fin n ↦ j.val < n - d + 2 * i ∧ x j ≠ 0) ≤ i := by rfl

/-- Membership characterization for `TauCeti.akAnticode`. -/
@[simp, grind =] theorem mem_akAnticode {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] [Zero α]
    {d i : ℕ} {x : Fin n → α} :
    x ∈ akAnticode n α d i ↔
      #(Finset.univ.filter fun j : Fin n ↦ j.val < n - d + 2 * i ∧ x j ≠ 0) ≤ i := by
  simp [akAnticode_def]

/-- For `2 * i ≤ d` and `d ≤ n`, `akAnticode n α d i` is a `d`-anticode. -/
theorem isAnticode_akAnticode {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] [Zero α]
    {d i : ℕ} (hi : 2 * i ≤ d) (hd : d ≤ n) :
    IsAnticode (akAnticode n α d i) d := by
  intro x hx y hy
  rw [mem_akAnticode] at hx hy
  set m := n - d + 2 * i
  have hsub : (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j) ⊆
      (Finset.univ.filter fun j : Fin n ↦ j.val < m ∧ x j ≠ 0) ∪
      (Finset.univ.filter fun j : Fin n ↦ j.val < m ∧ y j ≠ 0) ∪
      (Finset.univ.filter fun j : Fin n ↦ m ≤ j.val) := fun j hj ↦ by
    have hne : x j ≠ y j := (mem_filter.mp hj).2
    by_cases hjm : j.val < m
    · by_cases hxj : x j = 0
      · exact mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨mem_univ j, hjm, fun h ↦ hne (hxj.trans h.symm)⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ j, hjm, hxj⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ j, Nat.le_of_not_lt hjm⟩)
  have htail : #(Finset.univ.filter fun j : Fin n ↦ m ≤ j.val) = d - 2 * i := by
    have hbij : #(Finset.univ.filter fun j : Fin n ↦ m ≤ j.val) = #(Finset.Ico m n) := by
      refine card_nbij (fun j : Fin n ↦ j.val) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
      · rw [mem_coe, mem_filter] at hj; exact mem_coe.mpr (mem_Ico.mpr ⟨hj.2, j.isLt⟩)
      · intro k hk; rw [mem_coe, mem_Ico] at hk
        exact ⟨⟨k, hk.2⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hk.1⟩), rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  calc hammingDist x y
      ≤ #(Finset.univ.filter fun j : Fin n ↦ j.val < m ∧ x j ≠ 0) +
          #(Finset.univ.filter fun j : Fin n ↦ j.val < m ∧ y j ≠ 0) +
          #(Finset.univ.filter fun j : Fin n ↦ m ≤ j.val) :=
        ((card_le_card hsub).trans (card_union_le _ _)).trans
          (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ d := by rw [htail]; omega

/-- Exact cardinality of `akAnticode n α d i` for `2 * i ≤ d` and `d ≤ n`:
`#(akAnticode n α d i) =
  (Fintype.card α) ^ (d - 2 * i) * hammingBallVolume (Fintype.card α) (n - d + 2 * i) i`. -/
theorem card_akAnticode {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] [Zero α]
    {d i : ℕ} (hi : 2 * i ≤ d) (hd : d ≤ n) :
    #(akAnticode n α d i) =
      Fintype.card α ^ (d - 2 * i) * hammingBallVolume (Fintype.card α) (n - d + 2 * i) i := by
  classical
  set m := n - d + 2 * i
  set k := d - 2 * i
  have hmk : m + k = n := by omega
  let e : Fin m ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr hmk)
  let B : Finset (Fin m → α) := hammingBall (0 : Fin m → α) i
  have hcard_eq (x : Fin n → α) : hammingDist (0 : Fin m → α) (fun j : Fin m ↦ x (e (Sum.inl j))) =
      #(Finset.univ.filter fun j : Fin n ↦ j.val < m ∧ x j ≠ 0) := by
    rw [hammingDist]
    refine card_nbij (fun j : Fin m ↦ e (Sum.inl j))
      (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Sum.inl.inj (e.injective h)) (fun j hj ↦ ?_)
    · rw [mem_coe, mem_filter] at hj ⊢
      exact ⟨mem_univ _, by simp [e, finSumFinEquiv], Ne.symm hj.2⟩
    · rw [mem_coe, mem_filter] at hj
      have heq : e (Sum.inl ⟨j.val, hj.2.1⟩) = j := by ext; simp [e, finSumFinEquiv]
      exact ⟨⟨j.val, hj.2.1⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
        by rw [heq]; exact Ne.symm hj.2.2⟩), heq⟩
  have hbij : #(akAnticode n α d i) = #(B ×ˢ (Finset.univ : Finset (Fin k → α))) := by
    refine card_nbij'
      (fun x ↦ (fun j : Fin m ↦ x (e (Sum.inl j)), fun j : Fin k ↦ x (e (Sum.inr j))))
      (fun p j ↦ Sum.elim p.1 p.2 (e.symm j)) ?_ ?_ ?_ (fun _ _ ↦ by ext1 <;> funext j <;> simp)
    · intro x hx
      rw [mem_coe, mem_akAnticode] at hx; rw [mem_coe, mem_product]
      exact ⟨mem_hammingBall.mpr ((hcard_eq x).trans_le hx), mem_univ _⟩
    · intro p hp
      rw [mem_coe, mem_product, mem_hammingBall] at hp; rw [mem_coe, mem_akAnticode]
      have h' := hcard_eq (fun j ↦ Sum.elim p.1 p.2 (e.symm j))
      have hsub : (fun j : Fin m ↦ Sum.elim p.1 p.2 (e.symm (e (Sum.inl j)))) = p.1 :=
        funext fun j ↦ by simp
      rw [hsub] at h'; exact h'.symm.trans_le hp.1
    · intro x _; funext j; dsimp only
      cases hj : e.symm j with
      | inl a => rw [Sum.elim_inl, (e.symm_apply_eq).mp hj]
      | inr b => rw [Sum.elim_inr, (e.symm_apply_eq).mp hj]
  rw [hbij, card_product, card_hammingBall, Fintype.card_fin, card_univ, Fintype.card_pi,
    prod_const, card_univ, Fintype.card_fin, mul_comm]

/-- For `d = 0` and `Nonempty α`, `maxAnticodeCard ι α 0 = 1`. -/
theorem maxAnticodeCard_zero {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α] :
    maxAnticodeCard ι α 0 = 1 := by
  refine le_antisymm ?_
    (by simpa using pow_le_maxAnticodeCard (ι := ι) (α := α) (d := 0) (Nat.zero_le _))
  rw [maxAnticodeCard_le_iff]; intro A hA
  exact Finset.card_le_one.mpr fun x hx y hy ↦
    hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero (hA x hx y hy))

private lemma exists_unique_coord_of_isAnticode_one {ι α : Type*} [Fintype ι] [DecidableEq α]
    {A : Finset (ι → α)} (hA : IsAnticode A 1) (hcard : 1 < #A) :
    ∃ (i₀ : ι) (x : ι → α), x ∈ A ∧ ∀ z ∈ A, ∀ i ≠ i₀, z i = x i := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  have hdist1 : hammingDist x y = 1 := le_antisymm (hA x hx y hy) (hammingDist_pos.mpr hxy)
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hdist1
  have hxy_i₀ : x i₀ ≠ y i₀ := by
    have hmem : i₀ ∈ Finset.univ.filter (fun i ↦ x i ≠ y i) := hi₀ ▸ mem_singleton_self i₀
    exact (mem_filter.mp hmem).2
  have hxy_other : ∀ i ≠ i₀, x i = y i := fun i hi ↦ by
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun j ↦ x j ≠ y j) := mem_filter.mpr ⟨mem_univ i, hne⟩
    rw [hi₀, mem_singleton] at hmem; exact hi hmem
  refine ⟨i₀, x, hx, fun z hz i hi ↦ ?_⟩
  by_contra hne
  have hzx : hammingDist z x ≤ 1 := hA z hz x hx
  have hzy : hammingDist z y ≤ 1 := hA z hz y hy
  have hzi₀_x : z i₀ = x i₀ := by
    by_contra hne₀
    have hsub : ({i, i₀} : Finset ι) ⊆ Finset.univ.filter (fun j ↦ z j ≠ x j) := fun j hj ↦ by
      rcases mem_insert.mp hj with rfl | hj'
      · exact mem_filter.mpr ⟨mem_univ _, hne⟩
      · rw [mem_singleton.mp hj']; exact mem_filter.mpr ⟨mem_univ _, hne₀⟩
    have h2 : 2 ≤ hammingDist z x := (card_pair hi).symm ▸ card_le_card hsub
    omega
  have hsub : ({i, i₀} : Finset ι) ⊆ Finset.univ.filter (fun j ↦ z j ≠ y j) := fun j hj ↦ by
    rcases mem_insert.mp hj with rfl | hj'
    · exact mem_filter.mpr ⟨mem_univ _, by rwa [← hxy_other j hi]⟩
    · rw [mem_singleton.mp hj']; exact mem_filter.mpr ⟨mem_univ _, by rwa [hzi₀_x]⟩
  have h2 : 2 ≤ hammingDist z y := (card_pair hi).symm ▸ card_le_card hsub
  omega

/-- For `d = 1`, `1 ≤ Fintype.card ι`, and `Nonempty α`,
`maxAnticodeCard ι α 1 = Fintype.card α`. -/
theorem maxAnticodeCard_one {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α]
    (hι : 1 ≤ Fintype.card ι) :
    maxAnticodeCard ι α 1 = Fintype.card α := by
  classical
  refine le_antisymm ?_ (by simpa using pow_le_maxAnticodeCard (ι := ι) (α := α) (d := 1) hι)
  rw [maxAnticodeCard_le_iff]; intro A hA
  by_cases hcard : #A ≤ 1
  · exact hcard.trans (Fintype.card_pos_iff.mpr inferInstance)
  · obtain ⟨i₀, x, _, hAgree⟩ := exists_unique_coord_of_isAnticode_one hA (by omega)
    have hinj : Set.InjOn (fun z : ι → α ↦ z i₀) (A : Set (ι → α)) := fun z₁ hz₁ z₂ hz₂ heq ↦
      funext fun i ↦ if hi : i = i₀ then hi ▸ heq
        else (hAgree z₁ (mem_coe.mp hz₁) i hi).trans (hAgree z₂ (mem_coe.mp hz₂) i hi).symm
    calc #A = #(A.image fun z : ι → α ↦ z i₀) := (card_image_of_injOn hinj).symm
      _ ≤ #(Finset.univ : Finset α) := card_le_univ _
      _ = Fintype.card α := card_univ

private lemma card_hammingBall_one {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (c : ι → α) : #(hammingBall c 1) = 1 + (Fintype.card α - 1) * Fintype.card ι := by
  rw [card_hammingBall, hammingBallVolume_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [mul_comm]

private lemma card_le_ball_or_four_of_three_arms {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (hα : 2 ≤ Fintype.card α) {A : Finset (ι → α)} (hA : IsAnticode A 2)
    (c u₁ u₂ u₃ : ι → α) (j₁ j₂ j₃ : ι) (hj₁₂ : j₁ ≠ j₂) (hj₁₃ : j₁ ≠ j₃) (hj₂₃ : j₂ ≠ j₃)
    (hu₁ : u₁ ∈ A) (hu₂ : u₂ ∈ A) (hu₃ : u₃ ∈ A)
    (hc₁ : (Finset.univ.filter fun j ↦ c j ≠ u₁ j) = {j₁})
    (hc₂ : (Finset.univ.filter fun j ↦ c j ≠ u₂ j) = {j₂})
    (hc₃ : (Finset.univ.filter fun j ↦ c j ≠ u₃ j) = {j₃}) :
    #A ≤ max (1 + (Fintype.card α - 1) * Fintype.card ι) (Fintype.card α ^ 2) := by
  classical
  set q := Fintype.card α; set n := Fintype.card ι
  have hne_arm {u : ι → α} {j₀ : ι} (hcu : (Finset.univ.filter fun j ↦ c j ≠ u j) = {j₀}) :
      c j₀ ≠ u j₀ :=
    (mem_filter.mp (show j₀ ∈ Finset.univ.filter (fun j ↦ c j ≠ u j) from
      hcu ▸ mem_singleton_self j₀)).2
  have heq_other {u : ι → α} {j₀ : ι} (hcu : (Finset.univ.filter fun j ↦ c j ≠ u j) = {j₀}) :
      ∀ j ≠ j₀, u j = c j := fun j hj ↦ by
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun k ↦ c k ≠ u k) :=
      mem_filter.mpr ⟨mem_univ j, Ne.symm hne⟩
    rw [hcu, mem_singleton] at hmem; exact hj hmem
  have hstep (u : ι → α) (j₀ : ι) (hcu : (Finset.univ.filter fun j ↦ c j ≠ u j) = {j₀})
      (z : ι → α) :
      (j₀ ∉ (Finset.univ.filter fun j ↦ z j ≠ c j) →
        hammingDist z u = #(Finset.univ.filter fun j ↦ z j ≠ c j) + 1) ∧
      (j₀ ∈ (Finset.univ.filter fun j ↦ z j ≠ c j) → z j₀ ≠ u j₀ →
        hammingDist z u = #(Finset.univ.filter fun j ↦ z j ≠ c j)) ∧
      (j₀ ∈ (Finset.univ.filter fun j ↦ z j ≠ c j) → z j₀ = u j₀ →
        hammingDist z u = #(Finset.univ.filter fun j ↦ z j ≠ c j) - 1) := by
    have hcu_ne := hne_arm hcu; have hcu_eq := heq_other hcu
    refine ⟨fun hj₀ ↦ ?_, fun hj₀ hne ↦ ?_, fun hj₀ heq ↦ ?_⟩
    · rw [hammingDist, show (Finset.univ.filter fun j ↦ z j ≠ u j) =
          insert j₀ (Finset.univ.filter fun j ↦ z j ≠ c j) by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
        by_cases hj : j = j₀
        · subst hj
          have hzc : z j = c j := by by_contra h; exact hj₀ (mem_filter.mpr ⟨mem_univ j, h⟩)
          simp [hzc, hcu_ne]
        · simp [hj, hcu_eq j hj], card_insert_of_notMem hj₀]
    · rw [hammingDist, show (Finset.univ.filter fun j ↦ z j ≠ u j) =
          (Finset.univ.filter fun j ↦ z j ≠ c j) by
        ext j; simp only [mem_filter, mem_univ, true_and]
        by_cases hj : j = j₀
        · subst hj; exact iff_of_true hne (mem_filter.mp hj₀).2
        · rw [hcu_eq j hj]]
    · rw [hammingDist, show (Finset.univ.filter fun j ↦ z j ≠ u j) =
          (Finset.univ.filter fun j ↦ z j ≠ c j).erase j₀ by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_erase]
        by_cases hj : j = j₀
        · subst hj; simp [heq]
        · simp [hj, hcu_eq j hj], card_erase_of_mem hj₀]
  let z₀ : ι → α := fun j ↦
    if j = j₁ then u₁ j₁ else if j = j₂ then u₂ j₂ else if j = j₃ then u₃ j₃ else c j
  have hcard3 : #({j₁, j₂, j₃} : Finset ι) = 3 := by
    rw [card_insert_of_notMem, card_pair hj₂₃]; simp [hj₁₂, hj₁₃]
  have hA_sub : ∀ z ∈ A, z ∈ hammingBall c 1 ∨ z = z₀ := fun z hz ↦ by
    by_cases h1 : hammingDist c z ≤ 1
    · exact Or.inl (mem_hammingBall.mpr h1)
    · right
      have hE_ge2 : 2 ≤ #(Finset.univ.filter fun j ↦ z j ≠ c j) := by
        have : #(Finset.univ.filter fun j ↦ z j ≠ c j) = hammingDist c z := by
          rw [hammingDist_comm]; rfl
        omega
      have hd₁ := hA z hz u₁ hu₁; have hd₂ := hA z hz u₂ hu₂; have hd₃ := hA z hz u₃ hu₃
      have hs₁ := hstep u₁ j₁ hc₁ z; have hs₂ := hstep u₂ j₂ hc₂ z; have hs₃ := hstep u₃ j₃ hc₃ z
      have hmem1 : j₁ ∈ (Finset.univ.filter fun j ↦ z j ≠ c j) := by
        by_contra h; have := hs₁.1 h; omega
      have hmem2 : j₂ ∈ (Finset.univ.filter fun j ↦ z j ≠ c j) := by
        by_contra h; have := hs₂.1 h; omega
      have hmem3 : j₃ ∈ (Finset.univ.filter fun j ↦ z j ≠ c j) := by
        by_contra h; have := hs₃.1 h; omega
      have hsub3 : ({j₁, j₂, j₃} : Finset ι) ⊆ (Finset.univ.filter fun j ↦ z j ≠ c j) :=
        insert_subset hmem1 (insert_subset hmem2 (singleton_subset_iff.mpr hmem3))
      have hE_ge3 : 3 ≤ #(Finset.univ.filter fun j ↦ z j ≠ c j) := hcard3 ▸ card_le_card hsub3
      have hE_le3 : #(Finset.univ.filter fun j ↦ z j ≠ c j) ≤ 3 := by
        by_cases h : z j₁ = u₁ j₁
        · have := hs₁.2.2 hmem1 h; omega
        · have := hs₁.2.1 hmem1 h; omega
      have hE_eq : (Finset.univ.filter fun j ↦ z j ≠ c j) = {j₁, j₂, j₃} :=
        (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
      have hz1 : z j₁ = u₁ j₁ := by by_contra h; have := hs₁.2.1 hmem1 h; omega
      have hz2 : z j₂ = u₂ j₂ := by by_contra h; have := hs₂.2.1 hmem2 h; omega
      have hz3 : z j₃ = u₃ j₃ := by by_contra h; have := hs₃.2.1 hmem3 h; omega
      funext j
      by_cases h1j : j = j₁
      · subst h1j; simp [z₀, hz1]
      · by_cases h2j : j = j₂
        · subst h2j; simp [z₀, h1j, hz2]
        · by_cases h3j : j = j₃
          · subst h3j; simp [z₀, h1j, h2j, hz3]
          · simp only [z₀, h1j, h2j, h3j, ↓reduceIte]; by_contra hne
            have hmem : j ∈ Finset.univ.filter (fun k ↦ z k ≠ c k) :=
              mem_filter.mpr ⟨mem_univ j, hne⟩
            rw [hE_eq] at hmem; simp [h1j, h2j, h3j] at hmem
  by_cases hz₀A : z₀ ∈ A
  · have hA_four : A ⊆ {u₁, u₂, u₃, z₀} := fun v hv ↦ by
      rcases hA_sub v hv with hv_ball | rfl
      · have hv_le := mem_hammingBall.mp hv_ball; have hvz := hA v hv z₀ hz₀A
        have hne1 := hne_arm hc₁; have hne2 := hne_arm hc₂; have hne3 := hne_arm hc₃
        have hcz : hammingDist c z₀ = 3 := by
          rw [hammingDist, show (Finset.univ.filter fun j ↦ c j ≠ z₀ j) = {j₁, j₂, j₃} by
            ext j; simp only [z₀, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
            by_cases h1 : j = j₁
            · subst h1; simp [hne1]
            · by_cases h2 : j = j₂
              · subst h2; simp [h1, hne2]
              · by_cases h3 : j = j₃
                · subst h3; simp [h1, h2, hne3]
                · simp [h1, h2, h3], hcard3]
        have hcv1 : hammingDist c v = 1 := by have := hammingDist_triangle c v z₀; omega
        obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcv1
        have hv_other := heq_other hj_eq
        have hv_eq_u (k : ι) (u : ι → α) (hjk : j = k) (hvk : v k = u k)
            (hcu : (Finset.univ.filter fun i ↦ c i ≠ u i) = {k}) : v = u := by
          subst hjk; funext i
          exact if hi : i = j then hi ▸ hvk else (hv_other i hi).trans (heq_other hcu i hi).symm
        have hcontra (h1 : v j₁ ≠ u₁ j₁) (h2 : v j₂ ≠ u₂ j₂) (h3 : v j₃ ≠ u₃ j₃) : False := by
          have hsub : ({j₁, j₂, j₃} : Finset ι) ⊆ Finset.univ.filter (fun i ↦ v i ≠ z₀ i) := by
            intro i hi; rcases mem_insert.mp hi with rfl | hi'
            · exact mem_filter.mpr ⟨mem_univ _, by simpa [z₀] using h1⟩
            · rcases mem_insert.mp hi' with rfl | hi''
              · exact mem_filter.mpr ⟨mem_univ _, by simpa [z₀, hj₁₂.symm] using h2⟩
              · rw [mem_singleton.mp hi'']
                exact mem_filter.mpr ⟨mem_univ _, by simpa [z₀, hj₁₃.symm, hj₂₃.symm] using h3⟩
          have h3le : 3 ≤ hammingDist v z₀ := hcard3 ▸ card_le_card hsub; omega
        simp only [mem_insert, mem_singleton]
        by_cases hj1 : j = j₁
        · by_cases hv1 : v j₁ = u₁ j₁
          · exact Or.inl (hv_eq_u j₁ u₁ hj1 hv1 hc₁)
          · exact (hcontra hv1 (by rw [hv_other j₂ (hj1 ▸ hj₁₂).symm]; exact hne2)
              (by rw [hv_other j₃ (hj1 ▸ hj₁₃).symm]; exact hne3)).elim
        · by_cases hj2 : j = j₂
          · by_cases hv2 : v j₂ = u₂ j₂
            · exact Or.inr (Or.inl (hv_eq_u j₂ u₂ hj2 hv2 hc₂))
            · exact (hcontra (by rw [hv_other j₁ (Ne.symm hj1)]; exact hne1) hv2
                (by rw [hv_other j₃ (hj2 ▸ hj₂₃).symm]; exact hne3)).elim
          · by_cases hj3 : j = j₃
            · by_cases hv3 : v j₃ = u₃ j₃
              · exact Or.inr (Or.inr (Or.inl (hv_eq_u j₃ u₃ hj3 hv3 hc₃)))
              · exact (hcontra (by rw [hv_other j₁ (Ne.symm hj1)]; exact hne1)
                  (by rw [hv_other j₂ (Ne.symm hj2)]; exact hne2) hv3).elim
            · exact (hcontra (by rw [hv_other j₁ (Ne.symm hj1)]; exact hne1)
                (by rw [hv_other j₂ (Ne.symm hj2)]; exact hne2)
                (by rw [hv_other j₃ (Ne.symm hj3)]; exact hne3)).elim
      · simp
    have h4le : #({u₁, u₂, u₃, z₀} : Finset (ι → α)) ≤ 4 := by
      have h1 := card_insert_le u₁ {u₂, u₃, z₀}; have h2 := card_insert_le u₂ {u₃, z₀}
      have h3 := card_insert_le u₃ {z₀}; simp only [card_singleton] at h3; omega
    exact ((card_le_card hA_four).trans (h4le.trans (by nlinarith))).trans (le_max_right _ _)
  · have hsub : A ⊆ hammingBall c 1 := fun z hz ↦
      (hA_sub z hz).resolve_right fun h ↦ hz₀A (h ▸ hz)
    exact ((card_le_card hsub).trans_eq (card_hammingBall_one c)).trans (le_max_left _ _)

private lemma card_le_of_isAnticode_two_aux {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) {A : Finset (ι → α)} (hA : IsAnticode A 2) :
    #A ≤ max (1 + (Fintype.card α - 1) * Fintype.card ι) (Fintype.card α ^ 2) := by
  classical
  by_cases hne : A = ∅
  · subst hne; simp
  obtain ⟨x₀, hx₀⟩ := ne_empty_iff_nonempty.mp hne
  let A₂ : Finset (ι → α) := A.filter fun z ↦ hammingDist x₀ z = 2
  by_cases hA₂_empty : A₂ = ∅
  · have hsub : A ⊆ hammingBall x₀ 1 := fun z hz ↦ by
      have hd := hA x₀ hx₀ z hz
      have hne2 : hammingDist x₀ z ≠ 2 := fun h2 ↦
        notMem_empty z (hA₂_empty ▸ mem_filter.mpr ⟨hz, h2⟩)
      exact mem_hammingBall.mpr (by omega)
    exact ((card_le_card hsub).trans_eq (card_hammingBall_one x₀)).trans (le_max_left _ _)
  obtain ⟨y, hy₂⟩ := ne_empty_iff_nonempty.mp hA₂_empty
  have hyA := (mem_filter.mp hy₂).1; have hxy := (mem_filter.mp hy₂).2
  obtain ⟨i₁, i₂, hi₁₂, hsupp_y⟩ := Finset.card_eq_two.mp hxy
  have hagree_y : ∀ i, i ≠ i₁ → i ≠ i₂ → x₀ i = y i := fun i h1 h2 ↦ by
    by_contra hne_i
    have hmem : i ∈ Finset.univ.filter (fun j ↦ x₀ j ≠ y j) := mem_filter.mpr ⟨mem_univ i, hne_i⟩
    rw [hsupp_y] at hmem; simp [h1, h2] at hmem
  have hne_i₁ : x₀ i₁ ≠ y i₁ :=
    (mem_filter.mp (show i₁ ∈ Finset.univ.filter (fun j ↦ x₀ j ≠ y j) from
      hsupp_y ▸ mem_insert_self i₁ {i₂})).2
  have hne_i₂ : x₀ i₂ ≠ y i₂ :=
    (mem_filter.mp (show i₂ ∈ Finset.univ.filter (fun j ↦ x₀ j ≠ y j) from
      hsupp_y ▸ mem_insert_of_mem (mem_singleton_self i₂))).2
  by_cases hall : ∀ z ∈ A, ∀ i, i ≠ i₁ → i ≠ i₂ → z i = x₀ i
  · have hsub : A ⊆ Fintype.piFinset (fun i : ι ↦
        if i ∈ ({i₁, i₂} : Finset ι) then (Finset.univ : Finset α) else {x₀ i}) := fun z hz ↦ by
      rw [Fintype.mem_piFinset]; intro i; by_cases hi : i ∈ ({i₁, i₂} : Finset ι)
      · simp [hi]
      · simp only [hi, ↓reduceIte, mem_singleton]
        rw [mem_insert, mem_singleton, not_or] at hi; exact hall z hz i hi.1 hi.2
    exact ((card_le_card hsub).trans_eq
      (by rw [card_piFinset_ite_univ, card_pair hi₁₂])).trans (le_max_right _ _)
  · push Not at hall
    obtain ⟨w, hwA, i₃, hi₃₁, hi₃₂, hw₃⟩ := hall
    have hwx := hA x₀ hx₀ w hwA; have hwy := hA y hyA w hwA
    have hwy₃ : y i₃ ≠ w i₃ := by rw [← hagree_y i₃ hi₃₁ hi₃₂]; exact Ne.symm hw₃
    have hw_diff : w i₁ ≠ x₀ i₁ ∨ w i₂ ≠ x₀ i₂ := by
      by_contra h; push Not at h
      have hsub : ({i₁, i₂, i₃} : Finset ι) ⊆ Finset.univ.filter (fun j ↦ y j ≠ w j) := by
        intro j hj; rcases mem_insert.mp hj with rfl | hj'
        · exact mem_filter.mpr ⟨mem_univ _, by rw [h.1]; exact Ne.symm hne_i₁⟩
        · rcases mem_insert.mp hj' with rfl | hj''
          · exact mem_filter.mpr ⟨mem_univ _, by rw [h.2]; exact Ne.symm hne_i₂⟩
          · rw [mem_singleton.mp hj'']; exact mem_filter.mpr ⟨mem_univ _, hwy₃⟩
      have h3 : 3 ≤ hammingDist y w := by
        calc 3 = #({i₁, i₂, i₃} : Finset ι) := by
              rw [card_insert_of_notMem, card_pair hi₃₂.symm]; simp [hi₁₂, hi₃₁.symm]
          _ ≤ hammingDist y w := card_le_card hsub
      omega
    have build (j₁ j₂ : ι) (hj₁₂ : j₁ ≠ j₂) (hj₃₁ : i₃ ≠ j₁) (hj₃₂ : i₃ ≠ j₂)
        (hsuppy : (Finset.univ.filter fun j ↦ x₀ j ≠ y j) = {j₁, j₂})
        (hne1 : x₀ j₁ ≠ y j₁) (hne2 : x₀ j₂ ≠ y j₂) (hwj₁ : w j₁ ≠ x₀ j₁) :
        ∃ c : ι → α, (Finset.univ.filter fun j ↦ c j ≠ x₀ j) = {j₁} ∧
          (Finset.univ.filter fun j ↦ c j ≠ y j) = {j₂} ∧
          (Finset.univ.filter fun j ↦ c j ≠ w j) = {i₃} := by
      have hwx_eq : (Finset.univ.filter fun j ↦ x₀ j ≠ w j) = {j₁, i₃} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [card_pair hj₃₁.symm]; exact hwx)).symm
        intro j hj; rcases mem_insert.mp hj with rfl | hj'
        · exact mem_filter.mpr ⟨mem_univ _, Ne.symm hwj₁⟩
        · rw [mem_singleton.mp hj']; exact mem_filter.mpr ⟨mem_univ _, Ne.symm hw₃⟩
      have hwj₂ : w j₂ = x₀ j₂ := by
        by_contra hne
        have hmem : j₂ ∈ Finset.univ.filter (fun k ↦ x₀ k ≠ w k) :=
          mem_filter.mpr ⟨mem_univ j₂, Ne.symm hne⟩
        rw [hwx_eq] at hmem; simp [hj₁₂.symm, hj₃₂.symm] at hmem
      have hwy_eq : (Finset.univ.filter fun j ↦ y j ≠ w j) = {j₂, i₃} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [card_pair hj₃₂.symm]; exact hwy)).symm
        intro j hj; rcases mem_insert.mp hj with rfl | hj'
        · exact mem_filter.mpr ⟨mem_univ _, by rw [hwj₂]; exact Ne.symm hne2⟩
        · rw [mem_singleton.mp hj']; exact mem_filter.mpr ⟨mem_univ _, hwy₃⟩
      have hwj₁_y : w j₁ = y j₁ := by
        by_contra hne
        have hmem : j₁ ∈ Finset.univ.filter (fun k ↦ y k ≠ w k) :=
          mem_filter.mpr ⟨mem_univ j₁, Ne.symm hne⟩
        rw [hwy_eq] at hmem; simp [hj₁₂, hj₃₁.symm] at hmem
      refine ⟨Function.update x₀ j₁ (y j₁), ?_, ?_, ?_⟩
      · ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        by_cases hj : j = j₁
        · subst hj; simp [Function.update_self, Ne.symm hne1]
        · simp [hj]
      · ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        by_cases hj1 : j = j₁
        · subst hj1; simp [Function.update_self, hj₁₂]
        · rw [Function.update_of_ne hj1]
          have hmem' : x₀ j ≠ y j ↔ j ∈ Finset.univ.filter (fun k ↦ x₀ k ≠ y k) := by simp
          rw [hmem', hsuppy]; simp [hj1]
      · ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        by_cases hj1 : j = j₁
        · subst hj1; simp [Function.update_self, hwj₁_y, hj₃₁.symm]
        · rw [Function.update_of_ne hj1]
          have hmem' : x₀ j ≠ w j ↔ j ∈ Finset.univ.filter (fun k ↦ x₀ k ≠ w k) := by simp
          rw [hmem', hwx_eq]; simp [hj1]
    rcases hw_diff with hw1 | hw2
    · obtain ⟨c, hc1, hc2, hc3⟩ := build i₁ i₂ hi₁₂ hi₃₁ hi₃₂ hsupp_y hne_i₁ hne_i₂ hw1
      exact card_le_ball_or_four_of_three_arms hα hA c x₀ y w i₁ i₂ i₃ hi₁₂ hi₃₁.symm hi₃₂.symm
        hx₀ hyA hwA hc1 hc2 hc3
    · obtain ⟨c, hc1, hc2, hc3⟩ := build i₂ i₁ hi₁₂.symm hi₃₂ hi₃₁ (by rw [hsupp_y, pair_comm])
        hne_i₂ hne_i₁ hw2
      exact card_le_ball_or_four_of_three_arms hα hA c x₀ y w i₂ i₁ i₃ hi₁₂.symm hi₃₂.symm hi₃₁.symm
        hx₀ hyA hwA hc1 hc2 hc3

/-- Exact maximum cardinality of a `2`-anticode: for `2 ≤ Fintype.card α` and
`Fintype.card α + 1 ≤ Fintype.card ι`,
`maxAnticodeCard ι α 2 = 1 + (Fintype.card α - 1) * Fintype.card ι`. -/
theorem maxAnticodeCard_two {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) (hι : Fintype.card α + 1 ≤ Fintype.card ι) :
    maxAnticodeCard ι α 2 = 1 + (Fintype.card α - 1) * Fintype.card ι := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine le_antisymm ?_ ?_
  · rw [maxAnticodeCard_le_iff]; intro A hA
    have hcmp : Fintype.card α ^ 2 ≤ 1 + (Fintype.card α - 1) * Fintype.card ι := by
      have h1 : (Fintype.card α - 1) * (Fintype.card α + 1) ≤
          (Fintype.card α - 1) * Fintype.card ι := Nat.mul_le_mul_left _ hι
      have h2 : Fintype.card α ^ 2 = 1 + (Fintype.card α - 1) * (Fintype.card α + 1) := by
        zify [show 1 ≤ Fintype.card α by omega]; ring
      omega
    exact (card_le_of_isAnticode_two_aux hα hA).trans (max_le le_rfl hcmp)
  · have hlb := hammingBallVolume_le_maxAnticodeCard (ι := ι) (α := α) 1
    rw [hammingBallVolume_def, Finset.sum_range_succ, Finset.sum_range_one] at hlb
    simpa [mul_comm] using hlb

private lemma card_outSet_le_one_of_dist_three {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {u v z : ι → α} (huv : hammingDist u v = 3) (huz : hammingDist u z ≤ 3)
    (hvz : hammingDist v z ≤ 3) :
    #((Finset.univ \ (Finset.univ.filter fun i ↦ u i ≠ v i)).filter fun j ↦ z j ≠ u j) ≤ 1 := by
  set E : Finset ι := Finset.univ.filter fun i ↦ u i ≠ v i
  have hE_card : #E = 3 := huv
  have huv_agree : ∀ i, i ∉ E → u i = v i := fun i hi ↦ by
    by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ i, hne⟩)
  set outSet : Finset ι := (Finset.univ \ E).filter fun j ↦ z j ≠ u j
  set Eu : Finset ι := E.filter fun i ↦ z i = u i
  set Ev : Finset ι := E.filter fun i ↦ z i = v i
  have hdisj_uv : Disjoint Eu Ev := disjoint_left.mpr fun i hiu hiv ↦
    (mem_filter.mp (mem_filter.mp hiu).1).2 ((mem_filter.mp hiu).2.symm.trans (mem_filter.mp hiv).2)
  have hsum_uv : #Eu + #Ev ≤ 3 := by
    rw [← card_union_of_disjoint hdisj_uv, ← hE_card]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hbound (w : ι → α) (hw : ∀ i, i ∉ E → w i = u i) (hwz : hammingDist w z ≤ 3) :
      #outSet + (3 - #(E.filter fun i ↦ z i = w i)) ≤ 3 := by
    let Ew := E.filter fun i ↦ z i = w i
    have hdisj : Disjoint outSet (E \ Ew) := disjoint_left.mpr fun i ho he ↦
      (mem_sdiff.mp (mem_filter.mp ho).1).2 (mem_sdiff.mp he).1
    have hsub : outSet ∪ (E \ Ew) ⊆ Finset.univ.filter (fun i ↦ w i ≠ z i) := fun i hi ↦ by
      rcases mem_union.mp hi with ho | he
      · exact mem_filter.mpr ⟨mem_univ _,
          by rw [hw i (mem_sdiff.mp (mem_filter.mp ho).1).2]; exact Ne.symm (mem_filter.mp ho).2⟩
      · obtain ⟨hiE, hiEw⟩ := mem_sdiff.mp he
        exact mem_filter.mpr ⟨mem_univ _, fun h ↦ hiEw (mem_filter.mpr ⟨hiE, h.symm⟩)⟩
    have hsd : #(E \ Ew) = 3 - #Ew := by rw [card_sdiff_of_subset (filter_subset _ _), hE_card]
    calc #outSet + (3 - #Ew) = #(outSet ∪ (E \ Ew)) := by rw [card_union_of_disjoint hdisj, hsd]
      _ ≤ hammingDist w z := card_le_card hsub
      _ ≤ 3 := hwz
  have hle_u : #outSet + (3 - #Eu) ≤ 3 := hbound u (fun _ _ ↦ rfl) huz
  have hle_v : #outSet + (3 - #Ev) ≤ 3 := hbound v (fun i hi ↦ (huv_agree i hi).symm) hvz
  have hEu_le : #Eu ≤ 3 := hE_card ▸ card_le_card (filter_subset _ _)
  have hEv_le : #Ev ≤ 3 := hE_card ▸ card_le_card (filter_subset _ _)
  omega

private lemma card_fiber_single_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (E : Finset ι) (u : ι → α) (Aout : Finset (ι → α))
    (p : {i // i ∈ E} → α) (j₀ : ι) :
    #((Aout.filter fun z ↦ ∀ i : {i // i ∈ E}, z i.val = p i).filter fun z ↦
        ((Finset.univ \ E).filter fun j ↦ z j ≠ u j) = {j₀}) ≤ Fintype.card α - 1 := by
  let outSet (z : ι → α) : Finset ι := (Finset.univ \ E).filter fun j ↦ z j ≠ u j
  let Fj := (Aout.filter fun z ↦ ∀ i : {i // i ∈ E}, z i.val = p i).filter fun z ↦ outSet z = {j₀}
  have hout_eq {z : ι → α} (hz : outSet z = {j₀}) {i : ι} (hiE : i ∉ E) (hij : i ≠ j₀) :
      z i = u i := by
    by_contra hne
    have h : i ∈ outSet z := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i, hiE⟩, hne⟩
    rw [hz, mem_singleton] at h; exact hij h
  have hinj : Set.InjOn (fun z : ι → α ↦ z j₀) (Fj : Set (ι → α)) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hz₁' := mem_filter.mp (mem_coe.mp hz₁); have hz₂' := mem_filter.mp (mem_coe.mp hz₂)
    funext i
    by_cases hiE : i ∈ E
    · exact ((mem_filter.mp hz₁'.1).2 ⟨i, hiE⟩).trans ((mem_filter.mp hz₂'.1).2 ⟨i, hiE⟩).symm
    · by_cases hij : i = j₀
      · exact hij ▸ heq
      · exact (hout_eq hz₁'.2 hiE hij).trans (hout_eq hz₂'.2 hiE hij).symm
  have himg : Fj.image (fun z : ι → α ↦ z j₀) ⊆ Finset.univ.erase (u j₀) := fun a ha ↦ by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    have hmem : j₀ ∈ outSet z := (mem_filter.mp hz).2 ▸ mem_singleton_self j₀
    exact mem_erase.mpr ⟨(mem_filter.mp hmem).2, mem_univ _⟩
  calc #Fj = #(Fj.image fun z : ι → α ↦ z j₀) := (card_image_of_injOn hinj).symm
    _ ≤ #(Finset.univ.erase (u j₀)) := card_le_card himg
    _ = Fintype.card α - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ]

private lemma isAnticode_one_of_large_fibers {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (hα : 1 ≤ Fintype.card α) {A : Finset (ι → α)} (hA : IsAnticode A 3)
    (E : Finset ι) (u : ι → α) :
    let outSet (z : ι → α) := (Finset.univ \ E).filter fun j ↦ z j ≠ u j
    let Aout := A.filter fun z ↦ #(outSet z) = 1
    let S (p : {i // i ∈ E} → α) := Aout.filter fun z ↦ ∀ i : {i // i ∈ E}, z i.val = p i
    IsAnticode (Finset.univ.filter fun p : {i // i ∈ E} → α ↦ Fintype.card α ≤ #(S p)) 1 := by
  intro outSet Aout S p₁ hp₁ p₂ hp₂
  by_contra hgt; push Not at hgt
  have hSp₁ : Fintype.card α ≤ #(S p₁) := (mem_filter.mp hp₁).2
  have hSp₂ : Fintype.card α ≤ #(S p₂) := (mem_filter.mp hp₂).2
  obtain ⟨z₂, hz₂⟩ := card_pos.mp (by omega : 0 < #(S p₂))
  obtain ⟨j₂, hj₂⟩ := Finset.card_eq_one.mp (mem_filter.mp (mem_filter.mp hz₂).1).2
  have hfix : ∀ z₁ ∈ S p₁, outSet z₁ = {j₂} := fun z₁ hz₁ ↦ by
    obtain ⟨j₁, hj₁⟩ := Finset.card_eq_one.mp (mem_filter.mp (mem_filter.mp hz₁).1).2
    by_cases hj : j₁ = j₂
    · rwa [hj] at hj₁
    · exfalso
      have hmem₁ : j₁ ∈ outSet z₁ := hj₁ ▸ mem_singleton_self j₁
      have hmem₂ : j₂ ∈ outSet z₂ := hj₂ ▸ mem_singleton_self j₂
      have hj₁E : j₁ ∉ E := (mem_sdiff.mp (mem_filter.mp hmem₁).1).2
      have hj₂E : j₂ ∉ E := (mem_sdiff.mp (mem_filter.mp hmem₂).1).2
      have hz₂j₁ : z₂ j₁ = u j₁ := by
        by_contra hne
        have h : j₁ ∈ outSet z₂ := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ j₁, hj₁E⟩, hne⟩
        rw [hj₂, mem_singleton] at h; exact hj h
      have hz₁j₂ : z₁ j₂ = u j₂ := by
        by_contra hne
        have h : j₂ ∈ outSet z₁ := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ j₂, hj₂E⟩, hne⟩
        rw [hj₁, mem_singleton] at h; exact hj h.symm
      let D : Finset ι :=
        (Finset.univ.filter fun e : {i // i ∈ E} ↦ p₁ e ≠ p₂ e).image Subtype.val
      have hD_card : #D = hammingDist p₁ p₂ := card_image_of_injective _ Subtype.val_injective
      have hD_sub_E : D ⊆ E := fun i hi ↦ by obtain ⟨e, -, rfl⟩ := mem_image.mp hi; exact e.property
      have hsub4 : insert j₁ (insert j₂ D) ⊆ Finset.univ.filter (fun i ↦ z₁ i ≠ z₂ i) := by
        intro i hi; rcases mem_insert.mp hi with rfl | hi'
        · exact mem_filter.mpr ⟨mem_univ _, by rw [hz₂j₁]; exact (mem_filter.mp hmem₁).2⟩
        · rcases mem_insert.mp hi' with rfl | hiD
          · exact mem_filter.mpr ⟨mem_univ _, by rw [hz₁j₂]; exact Ne.symm (mem_filter.mp hmem₂).2⟩
          · obtain ⟨e, he, rfl⟩ := mem_image.mp hiD
            exact mem_filter.mpr ⟨mem_univ _, by
              rw [(mem_filter.mp hz₁).2 e, (mem_filter.mp hz₂).2 e]; exact (mem_filter.mp he).2⟩
      have hj₁D : j₁ ∉ D := fun h ↦ hj₁E (hD_sub_E h)
      have hj₂D : j₂ ∉ D := fun h ↦ hj₂E (hD_sub_E h)
      have h4le : 4 ≤ hammingDist z₁ z₂ := by
        calc 4 ≤ #D + 2 := by rw [hD_card]; omega
          _ = #(insert j₁ (insert j₂ D)) := by
              rw [card_insert_of_notMem (by simp [hj, hj₁D]), card_insert_of_notMem hj₂D]
          _ ≤ hammingDist z₁ z₂ := card_le_card hsub4
      have h3 := hA z₁ (mem_filter.mp (mem_filter.mp hz₁).1).1 z₂
        (mem_filter.mp (mem_filter.mp hz₂).1).1
      omega
  have hle_qm1 : #(S p₁) ≤ Fintype.card α - 1 :=
    (filter_true_of_mem hfix) ▸ card_fiber_single_le E u Aout p₁ j₂
  omega

private lemma card_isAnticode_three_le_of_large {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (hα : 2 ≤ Fintype.card α) (hι : Fintype.card α ^ 4 + 4 ≤ Fintype.card ι)
    {A : Finset (ι → α)} (hA : IsAnticode A 3) :
    #A ≤ Fintype.card α * (1 + (Fintype.card α - 1) * (Fintype.card ι - 1)) := by
  classical
  set q := Fintype.card α; set n := Fintype.card ι
  have hq4_ge : 16 ≤ q ^ 4 := by have := Nat.pow_le_pow_left hα 4; omega
  by_cases hdiam2 : IsAnticode A 2
  · have hle := card_le_of_isAnticode_two_aux hα hdiam2
    have h1 : 1 + (q - 1) * n ≤ q * (1 + (q - 1) * (n - 1)) := by
      have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hα
      have hn20 : (20 : ℤ) ≤ n := by exact_mod_cast (by omega : 20 ≤ n)
      zify [show 1 ≤ q by omega, show 1 ≤ n by omega]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ q - 1 by omega) (show (0 : ℤ) ≤ n - 2 by omega)]
    have h2 : q ^ 2 ≤ q * (1 + (q - 1) * (n - 1)) := by
      have hqn : q ≤ n - 1 := by have := Nat.le_self_pow (by omega : 4 ≠ 0) q; omega
      have hq_le : q ≤ 1 + (q - 1) * (n - 1) := by
        have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hα
        have hqn' : (q : ℤ) ≤ (n : ℤ) - 1 := by omega
        zify [show 1 ≤ q by omega, show 1 ≤ n by omega]; nlinarith
      exact (sq q).trans_le (Nat.mul_le_mul_left q hq_le)
    exact hle.trans (max_le h1 h2)
  · rw [isAnticode_iff] at hdiam2; push Not at hdiam2
    obtain ⟨u, hu, v, hv, huv_gt⟩ := hdiam2
    have huv : hammingDist u v = 3 := le_antisymm (hA u hu v hv) huv_gt
    let E : Finset ι := Finset.univ.filter fun i ↦ u i ≠ v i
    have hE_card : #E = 3 := huv
    let outSet (z : ι → α) : Finset ι := (Finset.univ \ E).filter fun j ↦ z j ≠ u j
    have hout_le : ∀ z ∈ A, #(outSet z) ≤ 1 := fun z hz ↦
      card_outSet_le_one_of_dist_three huv (hA u hu z hz) (hA v hv z hz)
    let Ain : Finset (ι → α) := A.filter fun z ↦ outSet z = ∅
    let Aout : Finset (ι → α) := A.filter fun z ↦ #(outSet z) = 1
    let S (p : {i // i ∈ E} → α) : Finset (ι → α) :=
      Aout.filter fun z ↦ ∀ i : {i // i ∈ E}, z i.val = p i
    let Pbig : Finset ({i // i ∈ E} → α) := Finset.univ.filter fun p ↦ q ≤ #(S p)
    have hPbig_anti : IsAnticode Pbig 1 := isAnticode_one_of_large_fibers (by omega) hA E u
    have hcard_Esub : Fintype.card {i // i ∈ E} = 3 := by rw [Fintype.card_coe, hE_card]
    have hPbig_card_le : #Pbig ≤ q := by
      have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      exact (card_le_maxAnticodeCard hPbig_anti).trans_eq (maxAnticodeCard_one (by omega))
    by_cases hPbig_lt : #Pbig ≤ q - 1
    · have hA_split : #A = #Ain + #Aout := by
        have hdisj : Disjoint Ain Aout := disjoint_left.mpr fun z h1 h2 ↦ by
          have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2
          rw [h1', card_empty] at h2'; omega
        have hunion : Ain ∪ Aout = A := by
          ext z; simp only [Ain, Aout, mem_union, mem_filter]
          refine ⟨fun h ↦ h.elim And.left And.left, fun hz ↦ ?_⟩
          have := hout_le z hz
          by_cases h0 : #(outSet z) = 0
          · exact Or.inl ⟨hz, card_eq_zero.mp h0⟩
          · exact Or.inr ⟨hz, by omega⟩
        rw [← hunion, card_union_of_disjoint hdisj]
      have hAin_le : #Ain ≤ q ^ 3 := by
        have hsub : Ain ⊆ Fintype.piFinset (fun i : ι ↦
            if i ∈ E then (Finset.univ : Finset α) else {u i}) := fun z hz ↦ by
          have hz0 := (mem_filter.mp hz).2; rw [Fintype.mem_piFinset]; intro i
          by_cases hi : i ∈ E
          · simp [hi]
          · simp only [hi, ↓reduceIte, mem_singleton]; by_contra hne
            exact notMem_empty i (hz0 ▸ mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i, hi⟩, hne⟩)
        exact (card_le_card hsub).trans_eq (by rw [card_piFinset_ite_univ, hE_card])
      have hS_le_all (p : {i // i ∈ E} → α) : #(S p) ≤ (q - 1) * (n - 3) := by
        have hsub : S p ⊆ (Finset.univ \ E).biUnion
            fun j ↦ (S p).filter fun z ↦ outSet z = {j} := fun z hz ↦ by
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (mem_filter.mp (mem_filter.mp hz).1).2
          exact mem_biUnion.mpr ⟨j, (mem_filter.mp (hj ▸ mem_singleton_self j)).1,
            mem_filter.mpr ⟨hz, hj⟩⟩
        calc #(S p) ≤ ∑ j ∈ Finset.univ \ E, #((S p).filter fun z ↦ outSet z = {j}) :=
              (card_le_card hsub).trans card_biUnion_le
          _ ≤ ∑ _j ∈ Finset.univ \ E, (q - 1) :=
              sum_le_sum fun j _ ↦ card_fiber_single_le E u Aout p j
          _ = (q - 1) * (n - 3) := by
              rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ E), card_univ, hE_card,
                mul_comm]
      have hAout_eq : #Aout = ∑ p : {i // i ∈ E} → α, #(S p) := by
        have hpart : Aout = (Finset.univ : Finset ({i // i ∈ E} → α)).biUnion S := by
          ext z; simp only [S, mem_biUnion, mem_univ, true_and, mem_filter]
          exact ⟨fun hz ↦ ⟨fun i ↦ z i.val, hz, fun _ ↦ rfl⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
        rw [hpart, card_biUnion]
        intro p₁ _ p₂ _ hne; rw [Function.onFun, disjoint_left]; intro z hz₁ hz₂
        exact hne (funext fun i ↦ ((mem_filter.mp hz₁).2 i).symm.trans ((mem_filter.mp hz₂).2 i))
      have hsum_split : ∑ p : {i // i ∈ E} → α, #(S p) =
          (∑ p ∈ Pbig, #(S p)) + (∑ p ∈ Finset.univ \ Pbig, #(S p)) := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ Pbig)]
      have hbig_le : ∑ p ∈ Pbig, #(S p) ≤ (q - 1) * ((q - 1) * (n - 3)) :=
        (sum_le_sum fun p _ ↦ hS_le_all p).trans
          (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hPbig_lt)
      have hsmall_le : ∑ p ∈ Finset.univ \ Pbig, #(S p) ≤ q ^ 3 * (q - 1) :=
        calc ∑ p ∈ Finset.univ \ Pbig, #(S p) ≤ ∑ _p ∈ Finset.univ \ Pbig, (q - 1) :=
              sum_le_sum fun p hp ↦ by
                have hnot := (mem_sdiff.mp hp).2
                simp only [Pbig, mem_filter, mem_univ, true_and, not_le] at hnot; omega
          _ ≤ #(Finset.univ : Finset ({i // i ∈ E} → α)) * (q - 1) := by
              rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
          _ = q ^ 3 * (q - 1) := by
              rw [card_univ, Fintype.card_pi, prod_const, card_univ, hcard_Esub]
      have htotal : #A ≤ q ^ 3 + (q - 1) * ((q - 1) * (n - 3)) + q ^ 3 * (q - 1) := by omega
      have hfinal : q ^ 3 + (q - 1) * ((q - 1) * (n - 3)) + q ^ 3 * (q - 1) ≤
          q * (1 + (q - 1) * (n - 1)) := by
        have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hα
        have hι' : (q : ℤ) ^ 4 + 4 ≤ n := by exact_mod_cast hι
        zify [show 1 ≤ q by omega, show 3 ≤ n by omega, show 1 ≤ n by omega]
        nlinarith [sq_nonneg ((q : ℤ) - 2)]
      exact htotal.trans hfinal
    · have hPbig_eq : #Pbig = q := by omega
      obtain ⟨e₀, p₀, -, hPbig_agree⟩ :=
        exists_unique_coord_of_isAnticode_one hPbig_anti (by omega)
      have hPbig_inj : Set.InjOn (fun p : {i // i ∈ E} → α ↦ p e₀) (Pbig : Set _) :=
        fun pa hpa pb hpb heq ↦ funext fun e ↦ if he : e = e₀ then he ▸ heq
          else (hPbig_agree pa (mem_coe.mp hpa) e he).trans
            (hPbig_agree pb (mem_coe.mp hpb) e he).symm
      have hPbig_surj : ∀ a : α, ∃ p ∈ Pbig, p e₀ = a := by
        have himg_eq : Pbig.image (fun p : {i // i ∈ E} → α ↦ p e₀) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (subset_univ _)
            (by rw [card_image_of_injOn hPbig_inj, hPbig_eq, card_univ])
        exact fun a ↦ mem_image.mp (himg_eq ▸ mem_univ a)
      let c : ι → α := fun i ↦ if h : i ∈ E then p₀ ⟨i, h⟩ else u i
      have hA_in_cyl : ∀ z ∈ A, #((Finset.univ.erase e₀.val).filter fun k ↦ z k ≠ c k) ≤ 1 := by
        intro z hz; by_contra hgt; push Not at hgt
        set D : Finset ι := (Finset.univ.erase e₀.val).filter fun k ↦ z k ≠ c k
        obtain ⟨a, ha⟩ := card_pos.mp
          (by rw [card_erase_of_mem (mem_univ (z e₀.val)), card_univ]; omega :
            0 < #(Finset.univ.erase (z e₀.val)))
        obtain ⟨p, hp_big, hpe₀⟩ := hPbig_surj a
        have hSp_ge : q ≤ #(S p) := (mem_filter.mp hp_big).2
        obtain ⟨y₁, hy₁⟩ := card_pos.mp (by omega : 0 < #(S p))
        obtain ⟨j₁, hj₁⟩ := Finset.card_eq_one.mp (mem_filter.mp (mem_filter.mp hy₁).1).2
        have hexists_y₂ : ∃ y₂ ∈ S p, outSet y₂ ≠ {j₁} := by
          by_contra hall_same; push Not at hall_same
          have hle := (filter_true_of_mem hall_same) ▸ card_fiber_single_le E u Aout p j₁; omega
        obtain ⟨y₂, hy₂, hy₂_ne⟩ := hexists_y₂
        obtain ⟨j₂, hj₂⟩ := Finset.card_eq_one.mp (mem_filter.mp (mem_filter.mp hy₂).1).2
        have hj₁₂ : j₁ ≠ j₂ := fun heq ↦ hy₂_ne (heq ▸ hj₂)
        have hchoose : ∃ (y : ι → α) (jy : ι), y ∈ S p ∧ outSet y = {jy} ∧ jy ∉ outSet z := by
          by_cases hj₁z : j₁ ∈ outSet z
          · refine ⟨y₂, j₂, hy₂, hj₂, fun hj₂z ↦ ?_⟩
            have h2 : 2 ≤ #(outSet z) := (card_pair hj₁₂).symm ▸
              card_le_card (insert_subset hj₁z (singleton_subset_iff.mpr hj₂z))
            have := hout_le z hz; omega
          · exact ⟨y₁, j₁, hy₁, hj₁, hj₁z⟩
        obtain ⟨y, jy, hy_Sp, hy_out, hjy_notz⟩ := hchoose
        have hyA : y ∈ A := (mem_filter.mp (mem_filter.mp hy_Sp).1).1
        have hjy_mem : jy ∈ outSet y := hy_out ▸ mem_singleton_self jy
        have hjyE : jy ∉ E := (mem_sdiff.mp (mem_filter.mp hjy_mem).1).2
        have hjy_ne_e₀ : jy ≠ e₀.val := fun h ↦ hjyE (h ▸ e₀.property)
        have hzjy : z jy = u jy := by
          by_contra hne; exact hjy_notz (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ jy, hjyE⟩, hne⟩)
        have hcjy : c jy = u jy := by simp [c, hjyE]
        have hy_other : ∀ k, k ≠ e₀.val → k ≠ jy → y k = c k := fun k hk1 hk2 ↦ by
          by_cases hkE : k ∈ E
          · have hke₀ : (⟨k, hkE⟩ : {i // i ∈ E}) ≠ e₀ := fun h ↦ hk1 (congrArg Subtype.val h)
            rw [(mem_filter.mp hy_Sp).2 ⟨k, hkE⟩, hPbig_agree p hp_big ⟨k, hkE⟩ hke₀]; simp [c, hkE]
          · simp only [c, hkE, ↓reduceDIte]; by_contra hne
            have h : k ∈ outSet y := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ k, hkE⟩, hne⟩
            rw [hy_out, mem_singleton] at h; exact hk2 h
        have he₀D : e₀.val ∉ D := fun h ↦ (mem_erase.mp (mem_filter.mp h).1).1 rfl
        have hjyD : jy ∉ D := fun h ↦ (mem_filter.mp h).2 (hzjy.trans hcjy.symm)
        have hsub4 : insert e₀.val (insert jy D) ⊆ Finset.univ.filter (fun k ↦ z k ≠ y k) := by
          intro k hk; rcases mem_insert.mp hk with rfl | hk'
          · exact mem_filter.mpr ⟨mem_univ _,
              by rw [(mem_filter.mp hy_Sp).2 e₀, hpe₀]; exact (mem_erase.mp ha).1.symm⟩
          · rcases mem_insert.mp hk' with rfl | hkD
            · exact mem_filter.mpr ⟨mem_univ _,
                by rw [hzjy]; exact Ne.symm (mem_filter.mp hjy_mem).2⟩
            · exact mem_filter.mpr ⟨mem_univ _, by
                rw [hy_other k (mem_erase.mp (mem_filter.mp hkD).1).1 (fun h ↦ hjyD (h ▸ hkD))]
                exact (mem_filter.mp hkD).2⟩
        have h4le : 4 ≤ hammingDist z y := by
          calc 4 ≤ #D + 2 := by omega
            _ = #(insert e₀.val (insert jy D)) := by
                rw [card_insert_of_notMem (by simp [hjy_ne_e₀.symm, he₀D]),
                  card_insert_of_notMem hjyD]
            _ ≤ hammingDist z y := card_le_card hsub4
        have hle3 : hammingDist z y ≤ 3 := hA z hz y hyA; omega
      have hsub : A ⊆ Finset.univ.filter
          (fun z : ι → α ↦ #((Finset.univ.erase e₀.val).filter fun k ↦ z k ≠ c k) ≤ 1) :=
        fun z hz ↦ mem_filter.mpr ⟨mem_univ z, hA_in_cyl z hz⟩
      calc #A ≤ q * hammingBallVolume q (n - 1) 1 :=
            (card_le_card hsub).trans_eq (card_cylinder_ball e₀.val c 1)
        _ = q * (1 + (q - 1) * (n - 1)) := by
            rw [hammingBallVolume_def, Finset.sum_range_succ, Finset.sum_range_one]
            simp [mul_comm]

/-- Exact maximum cardinality of a `3`-anticode for all sufficiently large coordinate length:
for every `q ≥ 2`, there exists `N₀` such that whenever `Fintype.card α = q` and
`N₀ ≤ Fintype.card ι`,
`maxAnticodeCard ι α 3 = Fintype.card α * (1 + (Fintype.card α - 1) * (Fintype.card ι - 1))`. -/
theorem maxAnticodeCard_three_eventually (q : ℕ) (hq : 2 ≤ q) :
    ∃ N₀ : ℕ, ∀ (ι α : Type*) [Fintype ι] [Fintype α] [DecidableEq α],
      Fintype.card α = q → N₀ ≤ Fintype.card ι →
      maxAnticodeCard ι α 3 =
        Fintype.card α * (1 + (Fintype.card α - 1) * (Fintype.card ι - 1)) := by
  refine ⟨q ^ 4 + 4, ?_⟩
  intro ι α _ _ _ hα hι
  classical
  have hα2 : 2 ≤ Fintype.card α := by omega
  have hι' : Fintype.card α ^ 4 + 4 ≤ Fintype.card ι := by rwa [hα]
  refine le_antisymm ?_ ?_
  · rw [maxAnticodeCard_le_iff]; intro A hA
    exact card_isAnticode_three_le_of_large hα2 hι' hA
  · let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let eα : Fin q ≃ α := (Fintype.equivFinOfCardEq hα).symm
    rw [← maxAnticodeCard_congr eι eα 3]
    have : NeZero q := ⟨by omega⟩
    have hq4_ge : 16 ≤ q ^ 4 := by
      have : 2 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq 4; omega
    have hanti := isAnticode_akAnticode (n := Fintype.card ι) (α := Fin q) (d := 3) (i := 1)
      (by omega) (by omega)
    have hcard := card_akAnticode (n := Fintype.card ι) (α := Fin q) (d := 3) (i := 1)
      (by omega) (by omega)
    have hvol : Fintype.card (Fin q) ^ (3 - 2 * 1) *
        hammingBallVolume (Fintype.card (Fin q)) (Fintype.card ι - 3 + 2 * 1) 1 =
        Fintype.card α * (1 + (Fintype.card α - 1) * (Fintype.card ι - 1)) := by
      rw [Fintype.card_fin, ← hα, hammingBallVolume_def, Finset.sum_range_succ,
        Finset.sum_range_one, show Fintype.card ι - 3 + 2 * 1 = Fintype.card ι - 1 by omega]
      simp [mul_comm]
    rw [hvol] at hcard
    exact hcard ▸ card_le_maxAnticodeCard hanti

end AhlswedeKhachatrian

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- **Non-maximum inclusion-maximal anticode witness**: in `Fin 4 → ZMod 2`, the `2`-subcube
`A = {0000, 0001, 0010, 0011}` is an inclusion-maximal `2`-anticode of size
`4 < 5 = maxAnticodeCard (Fin 4) (ZMod 2) 2`. -/
theorem exists_isMaximalAnticode_fin_four_zmod_two :
    ∃ A : Finset (Fin 4 → ZMod 2),
      Nontrivial (Fin 4 → ZMod 2) ∧
      IsMaximalAnticode A 2 ∧ #A = 4 ∧
      #A < maxAnticodeCard (Fin 4) (ZMod 2) 2 ∧
      maxAnticodeCard (Fin 4) (ZMod 2) 2 = 5 := by
  let A : Finset (Fin 4 → ZMod 2) :=
    Finset.univ.filter fun x : Fin 4 → ZMod 2 ↦ x 0 = 0 ∧ x 1 = 0
  have hmax_card : maxAnticodeCard (Fin 4) (ZMod 2) 2 = 5 := by
    have h :=
      maxAnticodeCard_binary_even (ι := Fin 4) (α := ZMod 2) (by decide) (r := 1) (by decide)
    rw [Fintype.card_fin] at h; exact h.trans (by decide)
  have hA_card : #A = 4 := by decide
  have hA_max : IsMaximalAnticode A 2 := by rw [isMaximalAnticode_iff, isAnticode_iff]; decide
  exact ⟨A, inferInstance, hA_max, hA_card, by omega, hmax_card⟩

/-- **Kleitman sharpness witness (even diameter)**: `maxAnticodeCard (Fin 4) Bool 2 = 5`. -/
theorem maxAnticodeCard_fin_four_bool_two :
    maxAnticodeCard (Fin 4) Bool 2 = 5 := by
  have h := maxAnticodeCard_binary_even (ι := Fin 4) (α := Bool) (by decide) (r := 1) (by decide)
  rw [Fintype.card_fin] at h; exact h.trans (by decide)

/-- **Kleitman sharpness witness (odd diameter)**: `maxAnticodeCard (Fin 5) Bool 3 = 10`. -/
theorem maxAnticodeCard_fin_five_bool_three :
    maxAnticodeCard (Fin 5) Bool 3 = 10 := by
  have h := maxAnticodeCard_binary_odd (ι := Fin 5) (α := Bool) (by decide) (r := 1) (by decide)
  rw [Fintype.card_fin] at h; exact h.trans (by decide)

end Witnesses

end TauCeti
