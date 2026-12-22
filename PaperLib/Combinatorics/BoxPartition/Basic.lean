module

public import PaperLib.Combinatorics.Young.MultidimDiagram

import PaperLib.Combinatorics.Young.NearBalanced
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Multidimensional Box Partitions, Symmetry Orbits, Hook Vectors, and Hawkes' Duality

Foundational theory of $d$-dimensional Young diagrams (`MultidimYoungDiagram d`) inside hypercube
boxes $[0, n - 1]^d$, minimal bounding-box side lengths, $S_d$-permutation symmetry and orbit
counts, coordinate arm lengths and strongly stable partitions, Hawkes' transpose duality
$T_d(n) = T_{n - 1}(d + 1)$, and exact low-dimensional enumerations for $d = 1, 2$ and
$(d, n) = (3, 2)$.

## Main declarations

- **One-step lower sets**: `MultidimYoungDiagram.isLowerSet_iff_forall_sub_mem`,
  `MultidimYoungDiagram.ofOneStepLower`, `MultidimYoungDiagram.mem_ofOneStepLower`.
- **Bounding boxes & minimal box side**: `MultidimYoungDiagram.FitsInBox`,
  `MultidimYoungDiagram.fitsInBox_def`, `MultidimYoungDiagram.fitsInBox_iff`,
  `MultidimYoungDiagram.fitsInBox_bot`, `MultidimYoungDiagram.fitsInBox_mono`,
  `MultidimYoungDiagram.fitsInBox_zero_iff`, `BoxMultidimDiagram`,
  `MultidimYoungDiagram.HasMinBoxSide`, `MultidimYoungDiagram.hasMinBoxSide_def`,
  `MultidimYoungDiagram.hasMinBoxSide_iff`, `MultidimYoungDiagram.hasMinBoxSide_unique`,
  `MultidimYoungDiagram.minBoxSide`, `MultidimYoungDiagram.hasMinBoxSide_minBoxSide`,
  `MultidimYoungDiagram.hasMinBoxSide_iff_minBoxSide_eq`,
  `MultidimYoungDiagram.card_boxMultidimDiagram_filter_eq_sum`.
- **$S_d$-symmetry & orbits**: `MultidimYoungDiagram.permEquiv`,
  `MultidimYoungDiagram.mem_permEquiv`, `MultidimYoungDiagram.permEquiv_one`,
  `MultidimYoungDiagram.permEquiv_mul`, `MultidimYoungDiagram.IsTotallySymmetric`,
  `MultidimYoungDiagram.isTotallySymmetric_def`, `MultidimYoungDiagram.isTotallySymmetric_iff`,
  `MultidimYoungDiagram.isTotallySymmetric_bot`, `MultidimYoungDiagram.isTotallySymmetric_unitBox`,
  `MultidimYoungDiagram.isTotallySymmetric_iff_permEquiv_eq`, `MultidimYoungDiagram.orbitSetoid`,
  `MultidimYoungDiagram.orbitCount`,
  `MultidimYoungDiagram.IsTotallySymmetric.orbitCount_eq_card_filter_monotone`.
- **Hook vectors & strong stability**: `MultidimYoungDiagram.armLength`,
  `MultidimYoungDiagram.armLength_eq_iff`, `MultidimYoungDiagram.mem_iff_le_armLength_of_mem`,
  `MultidimYoungDiagram.update_add_armLength_mem`,
  `MultidimYoungDiagram.update_add_armLength_add_one_notMem`, `MultidimYoungDiagram.hookVector`,
  `MultidimYoungDiagram.IsStronglyStable`, `MultidimYoungDiagram.isStronglyStable_def`,
  `MultidimYoungDiagram.isStronglyStable_iff`, `MultidimYoungDiagram.isStronglyStable_bot`,
  `MultidimYoungDiagram.isStronglyStable_unitBox`,
  `MultidimYoungDiagram.isStronglyStable_iff_forall_mem_imp`,
  `MultidimYoungDiagram.isStronglyStable_iff_notMem_exchange`.
- **Hawkes' duality**: `MultidimYoungDiagram.MonotoneBoxTuple`,
  `MultidimYoungDiagram.hawkesTupleOrderIso`,
  `MultidimYoungDiagram.boxTotallySymmetricEquivLowerSet`, `MultidimYoungDiagram.hawkesEquiv`,
  `MultidimYoungDiagram.card_boxTotallySymmetric_eq_swap`.
- **Exact counts & witnesses**: `MultidimYoungDiagram.card_boxTotallySymmetric_one`,
  `MultidimYoungDiagram.card_boxStronglyStable_one`,
  `MultidimYoungDiagram.card_boxTotallySymmetric_two`,
  `MultidimYoungDiagram.card_boxStronglyStable_two`,
  `MultidimYoungDiagram.card_boxTotallySymmetric_zero`,
  `MultidimYoungDiagram.card_boxStronglyStable_zero`,
  `MultidimYoungDiagram.card_boxTotallySymmetric_box_one`,
  `MultidimYoungDiagram.card_boxStronglyStable_box_one`,
  `MultidimYoungDiagram.equivBoxPlanePartition`,
  `MultidimYoungDiagram.card_boxTotallySymmetric_three_two`,
  `MultidimYoungDiagram.card_boxMultidimDiagram_three_two`,
  `MultidimYoungDiagram.exists_totallySymmetric_not_stronglyStable`,
  `MultidimYoungDiagram.exists_stronglyStable_not_totallySymmetric`.

## References

* Seth Ireland, *A bijection between strongly stable and totally symmetric partitions*,
  arXiv:2302.02505 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace MultidimYoungDiagram

/-! ### 1. One-step partition characterization -/

section OneStep

variable {d : ℕ}

private lemma update_sub_one_le {α : Fin d → ℕ} {j : Fin d} :
    Function.update α j (α j - 1) ≤ α := fun k ↦ by
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

/-- A subset $S \subseteq \mathbb{N}^d$ is downward closed in the coordinatewise partial order
if and only if decreasing any positive coordinate of an element of $S$ by $1$ remains in $S$. -/
theorem isLowerSet_iff_forall_sub_mem {S : Set (Fin d → ℕ)} :
    IsLowerSet S ↔
      ∀ α ∈ S, ∀ j : Fin d, 0 < α j → Function.update α j (α j - 1) ∈ S := by
  refine ⟨fun hS α hα j _ ↦ hS update_sub_one_le hα, fun hstep α β hβα hα ↦ ?_⟩
  suffices ∀ m : ℕ, ∀ α ∈ S, ∀ β ≤ α, (∑ j : Fin d, (α j - β j)) = m → β ∈ S from
    this (∑ j : Fin d, (α j - β j)) α hα β hβα rfl
  intro m
  induction m with
  | zero =>
    intro α hα β hβα hsum
    have hzero : ∀ j : Fin d, α j - β j = 0 := fun j ↦
      Nat.eq_zero_of_le_zero <|
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum.le
    have heq : β = α := funext fun j ↦ by
      have h1 : β j ≤ α j := hβα j
      have h2 : α j - β j = 0 := hzero j
      omega
    exact heq ▸ hα
  | succ m ih =>
    intro α hα β hβα hsum
    have hne : ∃ j : Fin d, β j < α j := by
      by_contra hnone; push Not at hnone
      have hzero : (∑ j : Fin d, (α j - β j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Nat.sub_eq_zero_of_le (hnone j)
      omega
    obtain ⟨j, hj⟩ := hne
    let α' : Fin d → ℕ := Function.update α j (α j - 1)
    have hβα' : β ≤ α' := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp only [α', Function.update_self]; omega
      · simp only [α', Function.update_of_ne hkj]; exact hβα k
    have hsum' : (∑ k : Fin d, (α' k - β k)) = m := by
      have hsplit (f : Fin d → ℕ) :
          (∑ k : Fin d, f k) = f j + ∑ k ∈ Finset.univ.erase j, f k :=
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)).symm
      rw [hsplit (fun k ↦ α k - β k)] at hsum
      have hsub : (∑ k ∈ Finset.univ.erase j, (α' k - β k)) =
          ∑ k ∈ Finset.univ.erase j, (α k - β k) :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp only [α', Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hsplit (fun k ↦ α' k - β k), hsub]; simp only [α', Function.update_self]; omega
    exact ih α' (hstep α hα j (Nat.zero_lt_of_lt hj)) β hβα' hsum'

/-- Construct a $d$-dimensional Young diagram from a finite set of cells closed under decrementing
any positive coordinate by $1$. -/
def ofOneStepLower (cells : Finset (Fin d → ℕ))
    (h : ∀ α ∈ cells, ∀ j : Fin d, 0 < α j → Function.update α j (α j - 1) ∈ cells) :
    MultidimYoungDiagram d where
  cells := cells
  isLowerSet := isLowerSet_iff_forall_sub_mem.mpr h

@[simp] theorem mem_ofOneStepLower {cells : Finset (Fin d → ℕ)}
    {h : ∀ α ∈ cells, ∀ j : Fin d, 0 < α j → Function.update α j (α j - 1) ∈ cells}
    {α : Fin d → ℕ} :
    α ∈ ofOneStepLower cells h ↔ α ∈ cells := Iff.rfl

end OneStep

/-! ### 2. Bounding boxes and minimal box side length -/

section BoundingBox

variable {d : ℕ}

/-- A $d$-dimensional Young diagram fits in the hypercube box $[0, n - 1]^d$ if every coordinate
of every cell is strictly less than $n$. -/
def FitsInBox (n : ℕ) (D : MultidimYoungDiagram d) : Prop :=
  ∀ α ∈ D, ∀ j : Fin d, α j < n

/-- Definitional unfolding of `MultidimYoungDiagram.FitsInBox`. -/
theorem fitsInBox_def (n : ℕ) (D : MultidimYoungDiagram d) :
    D.FitsInBox n = ∀ α ∈ D, ∀ j : Fin d, α j < n := by rfl

@[simp, grind =] theorem fitsInBox_iff {n : ℕ} {D : MultidimYoungDiagram d} :
    D.FitsInBox n ↔ ∀ α ∈ D, ∀ j : Fin d, α j < n := Iff.rfl

/-- Constructive decidability of `MultidimYoungDiagram.FitsInBox`. -/
instance instDecidableFitsInBox (n : ℕ) (D : MultidimYoungDiagram d) :
    Decidable (D.FitsInBox n) :=
  decidable_of_iff (∀ α ∈ D.cells, ∀ j : Fin d, α j < n) (by simp [fitsInBox_iff])

/-- The empty diagram `⊥` fits inside every bounding box. -/
theorem fitsInBox_bot (n : ℕ) : (⊥ : MultidimYoungDiagram d).FitsInBox n := by simp

/-- Box containment is monotone in the box side length $n$. -/
theorem fitsInBox_mono {m n : ℕ} {D : MultidimYoungDiagram d} (hmn : m ≤ n)
    (hD : D.FitsInBox m) : D.FitsInBox n := fun α hα j ↦ (hD α hα j).trans_le hmn

/-- In positive dimension $d > 0$, a diagram fits in the $0$-box if and only if it is empty. -/
theorem fitsInBox_zero_iff (hd : 0 < d) {D : MultidimYoungDiagram d} :
    D.FitsInBox 0 ↔ D = ⊥ := by
  refine ⟨fun h ↦ MultidimYoungDiagram.ext (Finset.eq_empty_iff_forall_notMem.mpr fun α hα ↦ ?_),
    fun h ↦ h ▸ fitsInBox_bot 0⟩
  exact Nat.not_lt_zero (α ⟨0, hd⟩) (h α hα ⟨0, hd⟩)

/-- Sharpness witness at $d = 0$: `unitBox 0` fits in the $0$-box without being empty. -/
theorem fitsInBox_zero_unitBox_zero : (unitBox 0).FitsInBox 0 := fun _ _ j ↦ Fin.elim0 j

end BoundingBox

end MultidimYoungDiagram

/-- The subtype of $d$-dimensional Young diagrams fitting inside $[0, n - 1]^d$. -/
abbrev BoxMultidimDiagram (d n : ℕ) : Type :=
  {D : MultidimYoungDiagram d // D.FitsInBox n}

namespace MultidimYoungDiagram

section BoxInstances

/-- Constructive `DecidableEq` on `BoxMultidimDiagram d n`. -/
instance instDecidableEqBoxMultidimDiagram (d n : ℕ) :
    DecidableEq (BoxMultidimDiagram d n) :=
  inferInstance

/-- Constructive `Fintype` instance on `BoxMultidimDiagram d n`, obtained by filtering the
powerset of `volumeBoundBox d n` for one-step lower sets. -/
instance instFintypeBoxMultidimDiagram (d n : ℕ) : Fintype (BoxMultidimDiagram d n) :=
  let valid : Finset (Finset (Fin d → ℕ)) :=
    (volumeBoundBox d n).powerset.filter fun S ↦
      ∀ α ∈ S, ∀ j : Fin d, 0 < α j → Function.update α j (α j - 1) ∈ S
  let eqv : BoxMultidimDiagram d n ≃ {S : Finset (Fin d → ℕ) // S ∈ valid} :=
    { toFun := fun D ↦ ⟨D.val.cells, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr fun α hα ↦ mem_volumeBoundBox.mpr fun j ↦
          (fitsInBox_iff.mp D.property) α hα j,
          fun α hα j hj ↦ (isLowerSet_iff_forall_sub_mem.mp D.val.isLowerSet) α hα j hj⟩⟩
      invFun := fun S ↦ ⟨ofOneStepLower S.val (Finset.mem_filter.mp S.property).2,
        fitsInBox_iff.mpr fun _ hα j ↦ (mem_volumeBoundBox.mp
          ((Finset.mem_powerset.mp (Finset.mem_filter.mp S.property).1)
            (mem_ofOneStepLower.mp hα))) j⟩
      left_inv := fun _ ↦ Subtype.ext (MultidimYoungDiagram.ext (Finset.ext fun _ ↦
        mem_cells.trans (mem_ofOneStepLower.trans mem_cells)))
      right_inv := fun _ ↦ Subtype.ext (Finset.ext fun _ ↦
        mem_cells.trans mem_ofOneStepLower) }
  Fintype.ofEquiv {S : Finset (Fin d → ℕ) // S ∈ valid} eqv.symm

/-- Predicate asserting that $n$ is the minimal bounding-box side length of $D$: $D$ fits in the
$n$-box, and when $n > 0$ some cell of $D$ attains coordinate $n - 1$. -/
def HasMinBoxSide {d : ℕ} (n : ℕ) (D : MultidimYoungDiagram d) : Prop :=
  D.FitsInBox n ∧ (0 < n → ∃ α ∈ D, ∃ j : Fin d, α j = n - 1)

/-- Definitional unfolding of `MultidimYoungDiagram.HasMinBoxSide`. -/
theorem hasMinBoxSide_def {d : ℕ} (n : ℕ) (D : MultidimYoungDiagram d) :
    D.HasMinBoxSide n = (D.FitsInBox n ∧ (0 < n → ∃ α ∈ D, ∃ j : Fin d, α j = n - 1)) := by rfl

@[simp, grind =] theorem hasMinBoxSide_iff {d n : ℕ} {D : MultidimYoungDiagram d} :
    D.HasMinBoxSide n ↔ D.FitsInBox n ∧ (0 < n → ∃ α ∈ D, ∃ j : Fin d, α j = n - 1) := Iff.rfl

/-- Constructive decidability of `MultidimYoungDiagram.HasMinBoxSide`. -/
instance instDecidableHasMinBoxSide {d : ℕ} (n : ℕ) (D : MultidimYoungDiagram d) :
    Decidable (D.HasMinBoxSide n) :=
  decidable_of_iff (D.FitsInBox n ∧ (0 < n → ∃ α ∈ D.cells, ∃ j : Fin d, α j = n - 1))
    (by simp [hasMinBoxSide_iff])

/-- Uniqueness of the minimal bounding-box side length. -/
theorem hasMinBoxSide_unique {d m n : ℕ} {D : MultidimYoungDiagram d}
    (hm : D.HasMinBoxSide m) (hn : D.HasMinBoxSide n) : m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · obtain ⟨α, hα, j, hj⟩ := hn.2 (Nat.zero_lt_of_lt hlt)
    have := hm.1 α hα j; omega
  · rfl
  · obtain ⟨α, hα, j, hj⟩ := hm.2 (Nat.zero_lt_of_lt hgt)
    have := hn.1 α hα j; omega

/-- The minimal bounding-box side length of a $d$-dimensional Young diagram $D$, defined as
$\sup_{\alpha \in D} \sup_{j} (\alpha_j + 1)$ (with value $0$ on `⊥` or when $d = 0$). -/
def minBoxSide {d : ℕ} (D : MultidimYoungDiagram d) : ℕ :=
  D.cells.sup fun α ↦ Finset.univ.sup fun j ↦ α j + 1

/-- Definitional unfolding of `MultidimYoungDiagram.minBoxSide`. -/
theorem minBoxSide_def {d : ℕ} (D : MultidimYoungDiagram d) :
    D.minBoxSide = D.cells.sup fun α ↦ Finset.univ.sup fun j ↦ α j + 1 := by rfl

@[simp] theorem minBoxSide_bot {d : ℕ} : (⊥ : MultidimYoungDiagram d).minBoxSide = 0 := by
  simp [minBoxSide]

/-- A diagram fits inside the $n$-box if and only if `D.minBoxSide ≤ n`. -/
theorem fitsInBox_iff_minBoxSide_le {d n : ℕ} {D : MultidimYoungDiagram d} :
    D.FitsInBox n ↔ D.minBoxSide ≤ n := by
  rw [fitsInBox_iff, minBoxSide_def]
  simp only [Finset.sup_le_iff, mem_cells, Finset.mem_univ, forall_const]
  exact ⟨fun h α hα j ↦ Nat.succ_le_of_lt (h α hα j),
    fun h α hα j ↦ Nat.lt_of_succ_le (h α hα j)⟩

/-- `D.minBoxSide` satisfies `HasMinBoxSide` for every diagram $D$ (even at $d = 0$). -/
theorem hasMinBoxSide_minBoxSide {d : ℕ} (D : MultidimYoungDiagram d) :
    D.HasMinBoxSide D.minBoxSide := by
  refine ⟨fitsInBox_iff_minBoxSide_le.mpr le_rfl, fun hpos ↦ ?_⟩
  have hcells : D.cells.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : D.minBoxSide = 0 := by simp [minBoxSide, hempty]
    omega
  obtain ⟨α, hα, hsup⟩ :=
    Finset.exists_mem_eq_sup D.cells hcells (fun α ↦ Finset.univ.sup fun j ↦ α j + 1)
  have hj_ne : (Finset.univ : Finset (Fin d)).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : D.minBoxSide = 0 := by rw [minBoxSide_def, hsup, hempty, Finset.sup_empty]; rfl
    omega
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hj_ne (fun j ↦ α j + 1)
  have hmin : D.minBoxSide = α j + 1 := by rw [minBoxSide_def, hsup, hj]
  exact ⟨α, hα, j, by omega⟩

/-- Characterization of `HasMinBoxSide n D` as `D.minBoxSide = n`. -/
theorem hasMinBoxSide_iff_minBoxSide_eq {d n : ℕ} {D : MultidimYoungDiagram d} :
    D.HasMinBoxSide n ↔ D.minBoxSide = n :=
  ⟨fun h ↦ hasMinBoxSide_unique (hasMinBoxSide_minBoxSide D) h,
    fun h ↦ h ▸ hasMinBoxSide_minBoxSide D⟩

/-- Constructive `Fintype` instance on diagrams of exact minimal box side length $k$. -/
instance instFintypeHasMinBoxSide (d k : ℕ) :
    Fintype {D : MultidimYoungDiagram d // D.HasMinBoxSide k} :=
  Fintype.ofEquiv {D : BoxMultidimDiagram d k // D.val.HasMinBoxSide k}
    ⟨fun D ↦ ⟨D.val.val, D.property⟩,
      fun D ↦ ⟨⟨D.val, (hasMinBoxSide_iff.mp D.property).1⟩, D.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Constructive `Fintype` instance on filtered diagrams of exact minimal box side length $k$. -/
instance instFintypeHasMinBoxSideAnd (d k : ℕ) (P : MultidimYoungDiagram d → Prop)
    [DecidablePred P] :
    Fintype {D : MultidimYoungDiagram d // D.HasMinBoxSide k ∧ P D} :=
  Fintype.ofEquiv {D : {D : MultidimYoungDiagram d // D.HasMinBoxSide k} // P D.val}
    ⟨fun D ↦ ⟨D.val.val, D.val.property, D.property⟩,
      fun D ↦ ⟨⟨D.val, D.property.1⟩, D.property.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Graded box decomposition: the number of diagrams satisfying $P$ in the $n$-box equals the
sum over $0 \le k \le n$ of the number of diagrams satisfying $P$ with minimal box side $k$. -/
theorem card_boxMultidimDiagram_filter_eq_sum {d : ℕ}
    (P : MultidimYoungDiagram d → Prop) [DecidablePred P] (n : ℕ) :
    Fintype.card {D : BoxMultidimDiagram d n // P D.val} =
      ∑ k ∈ Finset.range (n + 1),
        Fintype.card {D : MultidimYoungDiagram d // D.HasMinBoxSide k ∧ P D} := by
  let eqv : {D : BoxMultidimDiagram d n // P D.val} ≃
      Σ k : Fin (n + 1), {D : MultidimYoungDiagram d // D.HasMinBoxSide k.val ∧ P D} :=
    { toFun := fun D ↦
        ⟨⟨D.val.val.minBoxSide,
            Nat.lt_succ_of_le (fitsInBox_iff_minBoxSide_le.mp D.val.property)⟩,
          ⟨D.val.val, hasMinBoxSide_minBoxSide D.val.val, D.property⟩⟩
      invFun := fun ⟨k, D⟩ ↦
        ⟨⟨D.val, fitsInBox_mono (Nat.lt_succ_iff.mp k.isLt) D.property.1.1⟩, D.property.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨k, ⟨D, hmin, _⟩⟩ ↦ by
        have hk : (⟨D.minBoxSide, Nat.lt_succ_of_le
            (fitsInBox_iff_minBoxSide_le.mp (fitsInBox_mono (Nat.lt_succ_iff.mp k.isLt)
              hmin.1))⟩ : Fin (n + 1)) = k :=
          Fin.ext (hasMinBoxSide_iff_minBoxSide_eq.mp hmin)
        exact Sigma.subtype_ext hk rfl }
  rw [Fintype.card_congr eqv, Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card
      {D : MultidimYoungDiagram d // D.HasMinBoxSide k ∧ P D}) (n + 1)]

end BoxInstances

/-! ### 3. $S_d$-symmetry and orbit counts -/

section Symmetry

variable {d : ℕ}

private def permCellEquiv (σ : Equiv.Perm (Fin d)) : (Fin d → ℕ) ≃o (Fin d → ℕ) where
  toFun α := α ∘ ⇑σ⁻¹
  invFun α := α ∘ ⇑σ
  left_inv α := funext fun i ↦ by simp
  right_inv α := funext fun i ↦ by simp
  map_rel_iff' := ⟨fun h i ↦ by simpa using h (σ i), fun h i ↦ h (σ⁻¹ i)⟩

/-- Coordinate permutation order isomorphism on $d$-dimensional Young diagrams induced by
$\sigma \in S_d$, sending each cell $\alpha$ to $\alpha \circ \sigma^{-1}$. -/
def permEquiv (σ : Equiv.Perm (Fin d)) : MultidimYoungDiagram d ≃o MultidimYoungDiagram d where
  toFun D :=
    { cells := D.cells.map (permCellEquiv σ).toEquiv.toEmbedding
      isLowerSet := fun _ _ hβα hα ↦ by
        rw [Finset.mem_coe, Finset.mem_map_equiv] at hα ⊢
        exact D.isLowerSet ((permCellEquiv σ).symm.monotone hβα) hα }
  invFun D :=
    { cells := D.cells.map (permCellEquiv σ).symm.toEquiv.toEmbedding
      isLowerSet := fun _ _ hβα hα ↦ by
        rw [Finset.mem_coe, Finset.mem_map_equiv] at hα ⊢
        exact D.isLowerSet ((permCellEquiv σ).monotone hβα) hα }
  left_inv D := by ext x; simp [Finset.mem_map_equiv]
  right_inv D := by ext x; simp [Finset.mem_map_equiv]
  map_rel_iff' := by
    refine ⟨fun h α hα ↦ ?_, fun h β hβ ↦ ?_⟩
    · obtain ⟨γ, hγ, hγα⟩ := Finset.mem_map.mp (h (Finset.mem_map.mpr ⟨α, hα, rfl⟩))
      exact (permCellEquiv σ).injective hγα ▸ hγ
    · obtain ⟨α, hα, rfl⟩ := Finset.mem_map.mp hβ
      exact Finset.mem_map.mpr ⟨α, h hα, rfl⟩

@[simp, grind =] theorem mem_permEquiv {σ : Equiv.Perm (Fin d)} {D : MultidimYoungDiagram d}
    {α : Fin d → ℕ} : α ∈ D.permEquiv σ ↔ (α ∘ ⇑σ) ∈ D := by
  change α ∈ D.cells.map (permCellEquiv σ).toEquiv.toEmbedding ↔ _
  rw [Finset.mem_map_equiv]
  rfl

@[simp] theorem permEquiv_one (D : MultidimYoungDiagram d) : D.permEquiv 1 = D := by
  ext α; simp

@[simp] theorem permEquiv_mul (σ τ : Equiv.Perm (Fin d)) (D : MultidimYoungDiagram d) :
    D.permEquiv (σ * τ) = (D.permEquiv τ).permEquiv σ := by
  ext α; simp only [mem_cells, mem_permEquiv, Equiv.Perm.coe_mul]; rfl

/-- Volume preservation under coordinate permutations. -/
@[simp] theorem volume_permEquiv (σ : Equiv.Perm (Fin d)) (D : MultidimYoungDiagram d) :
    (D.permEquiv σ).volume = D.volume := by
  rw [volume_def, volume_def]
  refine Finset.card_bij (fun α _ ↦ α ∘ ⇑σ) (fun α hα ↦ ?_) (fun α₁ _ α₂ _ heq ↦ ?_)
    (fun β hβ ↦ ?_)
  · exact mem_cells.mpr (mem_permEquiv.mp (mem_cells.mp hα))
  · exact funext fun i ↦ by simpa using congrFun heq (σ⁻¹ i)
  · refine ⟨β ∘ ⇑σ⁻¹, mem_cells.mpr (mem_permEquiv.mpr ?_), funext fun i ↦ by simp⟩
    have heq : (β ∘ ⇑σ⁻¹) ∘ ⇑σ = β := funext fun i ↦ by simp
    rw [heq]; exact mem_cells.mp hβ

/-- Bounding-box preservation under coordinate permutations. -/
theorem fitsInBox_permEquiv_iff {σ : Equiv.Perm (Fin d)} {D : MultidimYoungDiagram d}
    {n : ℕ} : (D.permEquiv σ).FitsInBox n ↔ D.FitsInBox n := by
  refine ⟨fun h α hα j ↦ ?_, fun h α hα j ↦ ?_⟩
  · have hmem : (α ∘ ⇑σ⁻¹) ∈ D.permEquiv σ := mem_permEquiv.mpr <| by
      have heq : (α ∘ ⇑σ⁻¹) ∘ ⇑σ = α := funext fun k ↦ by simp
      rw [heq]; exact hα
    simpa using h (α ∘ ⇑σ⁻¹) hmem (σ j)
  · have hlt := h (α ∘ ⇑σ) (mem_permEquiv.mp hα) (σ⁻¹ j)
    change α (σ (σ⁻¹ j)) < n at hlt; simpa using hlt

/-- A $d$-dimensional Young diagram is **totally symmetric** if its cell set is invariant under
every coordinate permutation $\sigma \in S_d$. -/
def IsTotallySymmetric (D : MultidimYoungDiagram d) : Prop :=
  ∀ σ : Equiv.Perm (Fin d), ∀ α ∈ D, (α ∘ ⇑σ⁻¹) ∈ D

/-- Definitional unfolding of `MultidimYoungDiagram.IsTotallySymmetric`. -/
theorem isTotallySymmetric_def (D : MultidimYoungDiagram d) :
    D.IsTotallySymmetric = ∀ σ : Equiv.Perm (Fin d), ∀ α ∈ D, (α ∘ ⇑σ⁻¹) ∈ D := by rfl

@[simp, grind =] theorem isTotallySymmetric_iff {D : MultidimYoungDiagram d} :
    D.IsTotallySymmetric ↔ ∀ σ : Equiv.Perm (Fin d), ∀ α ∈ D, (α ∘ ⇑σ⁻¹) ∈ D := Iff.rfl

/-- Constructive decidability of `MultidimYoungDiagram.IsTotallySymmetric`. -/
instance instDecidableIsTotallySymmetric (D : MultidimYoungDiagram d) :
    Decidable D.IsTotallySymmetric :=
  decidable_of_iff (∀ σ : Equiv.Perm (Fin d), ∀ α ∈ D.cells, (α ∘ ⇑σ⁻¹) ∈ D.cells)
    (by simp [isTotallySymmetric_iff])

/-- The empty diagram `⊥` is totally symmetric. -/
theorem isTotallySymmetric_bot : (⊥ : MultidimYoungDiagram d).IsTotallySymmetric := by simp

/-- The single-box diagram `unitBox d` is totally symmetric. -/
theorem isTotallySymmetric_unitBox : (unitBox d).IsTotallySymmetric := fun _ α hα ↦ by
  rw [mem_unitBox] at hα ⊢; subst hα; rfl

/-- A diagram is totally symmetric if and only if it is fixed by every `permEquiv σ`. -/
theorem isTotallySymmetric_iff_permEquiv_eq {D : MultidimYoungDiagram d} :
    D.IsTotallySymmetric ↔ ∀ σ : Equiv.Perm (Fin d), D.permEquiv σ = D := by
  refine ⟨fun h σ ↦ MultidimYoungDiagram.ext (Finset.ext fun α ↦ ?_), fun h σ α hα ↦ ?_⟩
  · rw [mem_cells, mem_permEquiv, mem_cells]
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · have heq : (α ∘ ⇑σ) ∘ ⇑σ⁻¹ = α := funext fun i ↦ by simp
      exact heq ▸ h σ (α ∘ ⇑σ) hmem
    · have heq : α ∘ ⇑(σ⁻¹)⁻¹ = α ∘ ⇑σ := funext fun i ↦ by simp
      exact heq ▸ h σ⁻¹ α hmem
  · have heq := congrArg (fun E : MultidimYoungDiagram d ↦ α ∈ E) (h σ⁻¹)
    rw [mem_permEquiv] at heq
    have hcomp : α ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin d)) = α ∘ ⇑σ⁻¹ := rfl
    exact hcomp ▸ heq.mpr hα

/-- The $S_d$-orbit equivalence relation on the cells `D.cells` of a $d$-dimensional Young
diagram $D$. -/
def orbitSetoid (D : MultidimYoungDiagram d) : Setoid D.cells where
  r α β := ∃ σ : Equiv.Perm (Fin d), (α.val ∘ ⇑σ⁻¹) = β.val
  iseqv :=
    { refl := fun _ ↦ ⟨1, rfl⟩
      symm := fun ⟨σ, hσ⟩ ↦ ⟨σ⁻¹, by rw [← hσ]; ext i; simp⟩
      trans := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ ↦ ⟨τ * σ, by
        rw [← hτ, ← hσ]; ext i; simp⟩ }

/-- The number of $S_d$-orbits on the cells of $D$, defined as
`Nat.card (Quotient D.orbitSetoid)`. -/
noncomputable def orbitCount (D : MultidimYoungDiagram d) : ℕ :=
  Nat.card (Quotient D.orbitSetoid)

/-- For a totally symmetric diagram $D$, the number of $S_d$-orbits on $D$ equals the number
of weakly increasing (monotone) cells in $D$. -/
theorem IsTotallySymmetric.orbitCount_eq_card_filter_monotone {D : MultidimYoungDiagram d}
    (hD : D.IsTotallySymmetric) :
    D.orbitCount = (D.cells.filter fun α : Fin d → ℕ ↦ Monotone α).card := by
  classical
  let M := D.cells.filter fun α : Fin d → ℕ ↦ Monotone α
  let f : M → Quotient D.orbitSetoid := fun α ↦ ⟦⟨α.val, (Finset.mem_filter.mp α.property).1⟩⟧
  have hf_inj : Function.Injective f := fun α β hab ↦ by
    obtain ⟨σ, hσ⟩ := Quotient.exact hab
    have hmonoα : Monotone (α.val ∘ ⇑(1 : Equiv.Perm (Fin d))) :=
      (Finset.mem_filter.mp α.property).2
    have hmonoβ : Monotone (α.val ∘ ⇑σ⁻¹) := hσ ▸ (Finset.mem_filter.mp β.property).2
    exact Subtype.ext ((Tuple.unique_monotone hmonoα hmonoβ).trans hσ)
  have hf_surj : Function.Surjective f := fun q ↦ by
    induction q using Quotient.inductionOn with
    | h α =>
      let σ : Equiv.Perm (Fin d) := Tuple.sort α.val
      have hmem : α.val ∘ ⇑σ ∈ D := by simpa [Function.comp] using hD σ⁻¹ α.val α.property
      refine ⟨⟨α.val ∘ ⇑σ, Finset.mem_filter.mpr ⟨hmem, Tuple.monotone_sort α.val⟩⟩,
        Quotient.sound ⟨σ, by ext i; simp [σ]⟩⟩
  rw [orbitCount, ← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩),
    Nat.card_eq_fintype_card, Fintype.card_coe]

end Symmetry

/-! ### 4. Hook vectors and strongly stable partitions -/

section StronglyStable

variable {d : ℕ}

/-- The **$j$-th arm length** of a cell $\alpha \in D$: the largest $h \in \mathbb{N}$ such that
$\alpha + h e_j \in D$ (equal to $0$ if $\alpha \notin D$). -/
def armLength (D : MultidimYoungDiagram d) (α : Fin d → ℕ) (j : Fin d) : ℕ :=
  ((Finset.range (D.volume + 1)).filter fun h ↦ Function.update α j (α j + h) ∈ D).card - 1

/-- Definitional unfolding of `MultidimYoungDiagram.armLength`. -/
theorem armLength_def (D : MultidimYoungDiagram d) (α : Fin d → ℕ) (j : Fin d) :
    D.armLength α j =
      ((Finset.range (D.volume + 1)).filter fun h ↦
        Function.update α j (α j + h) ∈ D).card - 1 := by rfl

private lemma armSlice_eq_range {D : MultidimYoungDiagram d} {α : Fin d → ℕ}
    (hα : α ∈ D) (j : Fin d) :
    ((Finset.range (D.volume + 1)).filter fun h ↦ Function.update α j (α j + h) ∈ D) =
      Finset.range (D.armLength α j + 1) := by
  let S := (Finset.range (D.volume + 1)).filter fun h ↦ Function.update α j (α j + h) ∈ D
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simpa⟩
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hcard : S.card = D.armLength α j + 1 := by
    rw [armLength_def]; change S.card = S.card - 1 + 1; omega
  rw [← hcard]
  refine Finset.eq_of_subset_of_card_le (fun h hh ↦ ?_) (by rw [Finset.card_range])
  rw [Finset.mem_range]; by_contra hge
  have hle : S.card ≤ h := not_lt.mp hge
  have hsub : Finset.range (h + 1) ⊆ S := fun k hk ↦ by
    have hk_le : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmem_k : Function.update α j (α j + k) ∈ D := D.mem_of_le (fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp; omega
      · simp [hij]) (Finset.mem_filter.mp hh).2
    have hlt := D.lt_volume_of_mem hmem_k j; simp only [Function.update_self] at hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem_k⟩
  have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega

/-- Ray membership characterization for `armLength`: for $\alpha \in D$, moving $h$ steps along
axis $j$ stays in $D$ if and only if $h \le \mathrm{armLength}_D(\alpha, j)$. -/
theorem mem_iff_le_armLength_of_mem {D : MultidimYoungDiagram d} {α : Fin d → ℕ}
    (hα : α ∈ D) (j : Fin d) {h : ℕ} :
    Function.update α j (α j + h) ∈ D ↔ h ≤ D.armLength α j := by
  have hmem := Finset.ext_iff.mp (armSlice_eq_range hα j) h
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hmem
  refine ⟨fun hupd ↦ ?_, fun hle ↦ (hmem.mpr hle).2⟩
  have hlt := D.lt_volume_of_mem hupd j
  simp only [Function.update_self] at hlt
  exact hmem.mp ⟨by omega, hupd⟩

/-- Stepping by `D.armLength α j` along axis $j$ stays inside $D$ whenever $\alpha \in D$. -/
theorem update_add_armLength_mem {D : MultidimYoungDiagram d} {α : Fin d → ℕ}
    (hα : α ∈ D) (j : Fin d) :
    Function.update α j (α j + D.armLength α j) ∈ D :=
  (mem_iff_le_armLength_of_mem hα j).mpr le_rfl

/-- Stepping by `D.armLength α j + 1` along axis $j$ exits $D$ whenever $\alpha \in D$. -/
theorem update_add_armLength_add_one_notMem {D : MultidimYoungDiagram d} {α : Fin d → ℕ}
    (hα : α ∈ D) (j : Fin d) :
    Function.update α j (α j + D.armLength α j + 1) ∉ D := by
  rw [add_assoc, mem_iff_le_armLength_of_mem hα j]; omega

/-- Characterization of `D.armLength α j = h` for $\alpha \in D$ as the exact boundary between
membership at $+ h$ and non-membership at $+ h + 1$. -/
theorem armLength_eq_iff {D : MultidimYoungDiagram d} {α : Fin d → ℕ}
    (hα : α ∈ D) (j : Fin d) {h : ℕ} :
    D.armLength α j = h ↔
      Function.update α j (α j + h) ∈ D ∧ Function.update α j (α j + h + 1) ∉ D := by
  rw [mem_iff_le_armLength_of_mem hα j, add_assoc, mem_iff_le_armLength_of_mem hα j]; omega

/-- The **hook vector** of a cell $\alpha$ in $D$, collecting its coordinate arm lengths
$j \mapsto \mathrm{armLength}_D(\alpha, j)$. -/
def hookVector (D : MultidimYoungDiagram d) (α : Fin d → ℕ) : Fin d → ℕ :=
  fun j ↦ D.armLength α j

/-- Definitional unfolding of `MultidimYoungDiagram.hookVector`. -/
theorem hookVector_def (D : MultidimYoungDiagram d) (α : Fin d → ℕ) :
    D.hookVector α = fun j ↦ D.armLength α j := by rfl

@[simp, grind =] theorem hookVector_apply (D : MultidimYoungDiagram d) (α : Fin d → ℕ)
    (j : Fin d) : D.hookVector α j = D.armLength α j := by rfl

/-- A $d$-dimensional Young diagram $D$ is **strongly stable** if every cell $\alpha \in D$ has a
weakly increasing (monotone) hook vector. -/
def IsStronglyStable (D : MultidimYoungDiagram d) : Prop :=
  ∀ α ∈ D, Monotone (D.hookVector α)

/-- Definitional unfolding of `MultidimYoungDiagram.IsStronglyStable`. -/
theorem isStronglyStable_def (D : MultidimYoungDiagram d) :
    D.IsStronglyStable = ∀ α ∈ D, Monotone (D.hookVector α) := by rfl

@[simp, grind =] theorem isStronglyStable_iff {D : MultidimYoungDiagram d} :
    D.IsStronglyStable ↔ ∀ α ∈ D, Monotone (D.hookVector α) := Iff.rfl

/-- Constructive decidability of `MultidimYoungDiagram.IsStronglyStable`. -/
instance instDecidableIsStronglyStable (D : MultidimYoungDiagram d) :
    Decidable D.IsStronglyStable :=
  decidable_of_iff (∀ α ∈ D.cells, ∀ i j : Fin d, i ≤ j → D.hookVector α i ≤ D.hookVector α j)
    (by simp [isStronglyStable_iff, Monotone])

/-- The empty diagram `⊥` is strongly stable. -/
theorem isStronglyStable_bot : (⊥ : MultidimYoungDiagram d).IsStronglyStable := by simp

/-- The single-box diagram `unitBox d` is strongly stable. -/
theorem isStronglyStable_unitBox : (unitBox d).IsStronglyStable := fun α hα _ _ _ ↦ by
  rw [mem_unitBox] at hα; subst hα
  have h0 (k : Fin d) : (unitBox d).armLength 0 k = 0 := by
    rw [armLength_eq_iff (mem_unitBox.mpr rfl) k]
    refine ⟨by simp, fun hmem ↦ ?_⟩
    rw [mem_unitBox] at hmem
    have h1 := congrFun hmem k
    simp at h1
  simp [h0]

/-- Arm-length monotonicity characterization: $D$ is strongly stable if and only if for every
$\alpha \in D$, $i \le j$, and $h \in \mathbb{N}$, $\alpha + h e_i \in D \implies
\alpha + h e_j \in D$. -/
theorem isStronglyStable_iff_forall_mem_imp {D : MultidimYoungDiagram d} :
    D.IsStronglyStable ↔
      ∀ α ∈ D, ∀ ⦃i j : Fin d⦄, i ≤ j → ∀ h : ℕ,
        Function.update α i (α i + h) ∈ D → Function.update α j (α j + h) ∈ D := by
  refine ⟨fun hD α hα i j hij h hmem ↦ ?_, fun himp α hα i j hij ↦ ?_⟩
  · exact (mem_iff_le_armLength_of_mem hα j).mpr
      (((mem_iff_le_armLength_of_mem hα i).mp hmem).trans (hD α hα hij))
  · exact (mem_iff_le_armLength_of_mem hα j).mp
      (himp α hα hij (D.armLength α i) (update_add_armLength_mem hα i))

private lemma notMem_exchange_step {D : MultidimYoungDiagram d}
    (hstep : ∀ β : Fin d → ℕ, β ∉ D → ∀ ⦃i j : Fin d⦄, i < j → 0 < β j →
      Function.update (Function.update β j (β j - 1)) i (β i + 1) ∉ D)
    {α : Fin d → ℕ} {i j : Fin d} (hij : i < j) :
    ∀ h : ℕ, Function.update α j (α j + h) ∉ D → Function.update α i (α i + h) ∉ D := by
  intro h; induction h generalizing α with
  | zero => simp
  | succ h ih =>
    intro hnot
    let β := Function.update α j (α j + h + 1)
    have hβ_not : β ∉ D := by simpa [β, Nat.add_assoc] using hnot
    have hβ_ex := hstep β hβ_not hij (by simp [β])
    have hupd_eq : Function.update (Function.update β j (β j - 1)) i (β i + 1) =
        Function.update (Function.update α i (α i + 1)) j
          ((Function.update α i (α i + 1)) j + h) := funext fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp [β, hij.ne']
      · by_cases hki : k = i
        · subst hki; simp [β, hij.ne]
        · simp [β, hkj, hki]
    rw [hupd_eq] at hβ_ex
    have hih := ih (α := Function.update α i (α i + 1)) hβ_ex
    have hfinal : Function.update (Function.update α i (α i + 1)) i
        (Function.update α i (α i + 1) i + h) = Function.update α i (α i + (h + 1)) :=
      funext fun k ↦ by by_cases hki : k = i <;> [(subst hki; simp; omega); simp [hki]]
    rwa [hfinal] at hih

/-- Borel-exchange characterization of strongly stable diagrams: $D$ is strongly stable if and
only if its complement $\mathbb{N}^d \setminus D$ is closed under elementary Borel moves
$\beta \mapsto \beta - e_j + e_i$ ($i < j$, $\beta_j > 0$). -/
theorem isStronglyStable_iff_notMem_exchange {D : MultidimYoungDiagram d} :
    D.IsStronglyStable ↔
      ∀ β : Fin d → ℕ, β ∉ D → ∀ ⦃i j : Fin d⦄, i < j → 0 < β j →
        Function.update (Function.update β j (β j - 1)) i (β i + 1) ∉ D := by
  refine ⟨fun hD β hβ i j hij _ hmem ↦ ?_, fun hstep ↦ ?_⟩
  · let α := Function.update β j (β j - 1)
    by_cases hα : α ∈ D
    · have h0 : D.armLength α j = 0 := by
        rw [armLength_eq_iff hα j]; refine ⟨by simpa using hα, ?_⟩
        have heq : Function.update α j (α j + 0 + 1) = β := funext fun k ↦ by
          by_cases hkj : k = j <;> [(subst hkj; simp [α]; omega); simp [α, hkj]]
        rwa [heq]
      have hi0 : D.armLength α i = 0 := Nat.eq_zero_of_le_zero ((hD α hα hij.le).trans_eq h0)
      have hupd : Function.update α i (α i + 1) ∉ D := by
        simpa [hi0] using update_add_armLength_add_one_notMem hα i
      have hαi : α i = β i := by simp [α, hij.ne]
      exact hupd (hαi ▸ hmem)
    · exact hα (D.mem_of_le (fun k ↦ by
        by_cases hki : k = i <;> [(subst hki; simp [α, hij.ne]); simp [α, hki]]) hmem)
  · rw [isStronglyStable_iff_forall_mem_imp]
    intro α _ i j hij h hmem
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hmem
    · by_contra hnot; exact notMem_exchange_step hstep hlt h hnot hmem

end StronglyStable

/-! ### 5. Hawkes' duality ($T_d(n) = T_{n-1}(d+1)$) -/

section HawkesDuality

/-- The finite poset of weakly increasing (monotone) $d$-tuples with entries strictly less than
$n$, ordered coordinatewise. -/
abbrev MonotoneBoxTuple (d n : ℕ) : Type :=
  {a : Fin d → ℕ // Monotone a ∧ ∀ i : Fin d, a i < n}

private lemma le_card_filter_of_monotone {d : ℕ} {a : Fin d → ℕ} (ha : Monotone a)
    (t : ℕ) (j : Fin d) :
    d - j.val ≤ (Finset.univ.filter fun j' : Fin d ↦ t ≤ a j').card ↔ t ≤ a j := by
  refine ⟨fun hcard ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hlt
    have hlt' : a j < t := not_le.mp hlt
    have hsub : (Finset.univ.filter fun j' : Fin d ↦ t ≤ a j') ⊆ Finset.Ioi j := fun j' hj' ↦ by
      rw [Finset.mem_Ioi]; by_contra hle'
      have h1 : t ≤ a j' := (Finset.mem_filter.mp hj').2
      have h2 : a j' ≤ a j := ha (not_lt.mp hle')
      omega
    have hle_card := (Finset.card_le_card hsub).trans_eq (Finset.card_Ioi_eq_card_Ici_sub_one j)
    rw [Fin.card_Ici] at hle_card; have := j.isLt; omega
  · have hsub : Finset.Ici j ⊆ Finset.univ.filter fun j' : Fin d ↦ t ≤ a j' := fun j' hj' ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j', hle.trans (ha (Finset.mem_Ici.mp hj'))⟩
    simpa [Fin.card_Ici] using Finset.card_le_card hsub

private lemma card_filter_sub_le_eq {m a : ℕ} (ha : a ≤ m) :
    (Finset.univ.filter fun k : Fin m ↦ m - k.val ≤ a).card = a := by
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · have hemp : (Finset.univ.filter fun k : Fin m ↦ m - k.val ≤ 0) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; have := k.isLt; omega
    rw [hemp, Finset.card_empty]
  · have hfilt : (Finset.univ.filter fun k : Fin m ↦ m - k.val ≤ a) =
        Finset.Ici ⟨m - a, by omega⟩ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Fin.le_def]
      have := k.isLt; omega
    rw [hfilt, Fin.card_Ici]; dsimp; omega

private lemma hawkesMap_roundtrip {d m : ℕ} (a : Fin d → ℕ) (ha_mono : Monotone a)
    (ha_le : ∀ j : Fin d, a j ≤ m) (j : Fin d) :
    (Finset.univ.filter fun k : Fin m ↦ d - j.val ≤
      (Finset.univ.filter fun j' : Fin d ↦ m - k.val ≤ a j').card).card = a j := by
  have hfilt : (Finset.univ.filter fun k : Fin m ↦ d - j.val ≤
      (Finset.univ.filter fun j' : Fin d ↦ m - k.val ≤ a j').card) =
      Finset.univ.filter fun k : Fin m ↦ m - k.val ≤ a j := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_card_filter_of_monotone ha_mono (m - k.val) j
  rw [hfilt]; exact card_filter_sub_le_eq (ha_le j)

private def hawkesFwd {d n : ℕ} (a : MonotoneBoxTuple d n) : MonotoneBoxTuple (n - 1) (d + 1) :=
  ⟨fun k ↦ (Finset.univ.filter fun j : Fin d ↦ n - 1 - k.val ≤ a.val j).card,
    fun k₁ k₂ hk ↦ Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have : k₁.val ≤ k₂.val := hk; omega,
    fun _ ↦ Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d))⟩

private def hawkesBwd {d n : ℕ} (hn : 1 ≤ n) (c : MonotoneBoxTuple (n - 1) (d + 1)) :
    MonotoneBoxTuple d n :=
  ⟨fun j ↦ (Finset.univ.filter fun k : Fin (n - 1) ↦ d - j.val ≤ c.val k).card,
    fun j₁ j₂ hj ↦ Finset.card_le_card fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have : j₁.val ≤ j₂.val := hj; omega,
    fun _ ↦ Nat.lt_of_le_of_lt ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (n - 1)))
      (by omega)⟩

private theorem hawkesMap_eq_sub {d : ℕ} (a : Fin d → ℕ) (m : ℕ) (k : Fin m) :
    (Finset.univ.filter fun j : Fin d ↦ m - k.val ≤ a j).card =
      d - (Finset.univ.filter fun j : Fin d ↦ a j < m - k.val).card := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin d))) (p := fun j ↦ m - k.val ≤ a j)
  simp only [Finset.card_univ, Fintype.card_fin, not_le] at hpart; omega

/-- Hawkes' transpose order isomorphism `MonotoneBoxTuple d n ≃o MonotoneBoxTuple (n - 1) (d + 1)`
for $n \ge 1$, sending $a$ to $c_k = d - |\{j \mid a_j < n - 1 - k\}|$. -/
def hawkesTupleOrderIso (d n : ℕ) (hn : 1 ≤ n) :
    MonotoneBoxTuple d n ≃o MonotoneBoxTuple (n - 1) (d + 1) where
  toFun := hawkesFwd
  invFun := hawkesBwd hn
  left_inv a := Subtype.ext <| funext fun j ↦
    hawkesMap_roundtrip a.val a.property.1 (fun j ↦ by have := a.property.2 j; omega) j
  right_inv c := Subtype.ext <| funext fun k ↦
    hawkesMap_roundtrip c.val c.property.1 (fun k ↦ Nat.lt_succ_iff.mp (c.property.2 k)) k
  map_rel_iff' {a b} := by
    refine ⟨fun h j ↦ ?_, fun h k ↦ ?_⟩
    · have ha : a.val j = (Finset.univ.filter fun k : Fin (n - 1) ↦
          d - j.val ≤ (hawkesFwd a).val k).card :=
        (hawkesMap_roundtrip (m := n - 1) a.val a.property.1
          (fun j ↦ by have := a.property.2 j; omega) j).symm
      have hb : b.val j = (Finset.univ.filter fun k : Fin (n - 1) ↦
          d - j.val ≤ (hawkesFwd b).val k).card :=
        (hawkesMap_roundtrip (m := n - 1) b.val b.property.1
          (fun j ↦ by have := b.property.2 j; omega) j).symm
      rw [ha, hb]; exact Finset.card_le_card fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.trans (h k)
    · change (Finset.univ.filter fun j : Fin d ↦ n - 1 - k.val ≤ a.val j).card ≤
        (Finset.univ.filter fun j : Fin d ↦ n - 1 - k.val ≤ b.val j).card
      exact Finset.card_le_card fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans (h j)

@[simp] theorem hawkesTupleOrderIso_apply {d n : ℕ} (hn : 1 ≤ n)
    (a : MonotoneBoxTuple d n) (k : Fin (n - 1)) :
    (hawkesTupleOrderIso d n hn a).val k =
      d - (Finset.univ.filter fun j : Fin d ↦ a.val j < n - 1 - k.val).card :=
  hawkesMap_eq_sub a.val (n - 1) k

@[simp] theorem hawkesTupleOrderIso_symm_apply {d n : ℕ} (hn : 1 ≤ n)
    (c : MonotoneBoxTuple (n - 1) (d + 1)) (j : Fin d) :
    ((hawkesTupleOrderIso d n hn).symm c).val j =
      (n - 1) - (Finset.univ.filter fun k : Fin (n - 1) ↦ c.val k < d - j.val).card :=
  hawkesMap_eq_sub c.val d j

private lemma monotone_le_of_comp_perm_le {d : ℕ} {u v : Fin d → ℕ}
    (hu : Monotone u) (hv : Monotone v) (π : Equiv.Perm (Fin d)) (h : u ∘ ⇑π ≤ v) :
    u ≤ v := fun k ↦ by
  have hnot : ¬ (Finset.Iic k).image ⇑π ⊆ Finset.Iio k := fun hsub ↦ by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ π.injective, Fin.card_Iic, Fin.card_Iio] at hcard
    omega
  obtain ⟨y, hy_img, hy_not⟩ := Finset.not_subset.mp hnot
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy_img
  rw [Finset.mem_Iic] at hj
  rw [Finset.mem_Iio, not_lt] at hy_not
  exact (hu hy_not).trans ((h j).trans (hv hj))

private noncomputable def ofLowerSetMonotone {d n : ℕ} (L : LowerSet (MonotoneBoxTuple d n)) :
    {D : BoxMultidimDiagram d n // D.val.IsTotallySymmetric} := by
  classical
  let cells : Finset (Fin d → ℕ) := (volumeBoundBox d n).filter fun α ↦
    ∃ hbox : ∀ i : Fin d, α i < n,
      (⟨α ∘ ⇑(Tuple.sort α), Tuple.monotone_sort α, fun i ↦ hbox (Tuple.sort α i)⟩ :
        MonotoneBoxTuple d n) ∈ L
  have hlower : IsLowerSet (cells : Set (Fin d → ℕ)) := fun α β hβα hα ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hα ⊢
    obtain ⟨_, hα_box, hα_L⟩ := hα
    have hβ_box : ∀ i : Fin d, β i < n := fun i ↦ (hβα i).trans_lt (hα_box i)
    refine ⟨mem_volumeBoundBox.mpr hβ_box, hβ_box, L.lower ?_ hα_L⟩
    change β ∘ ⇑(Tuple.sort β) ≤ α ∘ ⇑(Tuple.sort α)
    refine monotone_le_of_comp_perm_le (Tuple.monotone_sort β) (Tuple.monotone_sort α)
      ((Tuple.sort β)⁻¹ * Tuple.sort α) fun i ↦ ?_
    simpa [Function.comp, Equiv.Perm.mul_apply] using hβα (Tuple.sort α i)
  refine ⟨⟨⟨cells, hlower⟩, fun α hα j ↦ (mem_volumeBoundBox.mp (Finset.mem_filter.mp hα).1) j⟩,
    fun σ α hα ↦ ?_⟩
  change α ∈ cells at hα
  change α ∘ ⇑σ⁻¹ ∈ cells
  obtain ⟨_, hbox, hL⟩ := Finset.mem_filter.mp hα
  have hbox' : ∀ i : Fin d, (α ∘ ⇑σ⁻¹) i < n := fun i ↦ hbox (σ⁻¹ i)
  refine Finset.mem_filter.mpr ⟨mem_volumeBoundBox.mpr hbox', hbox', ?_⟩
  have heq : (⟨(α ∘ ⇑σ⁻¹) ∘ ⇑(Tuple.sort (α ∘ ⇑σ⁻¹)), Tuple.monotone_sort (α ∘ ⇑σ⁻¹),
      fun i ↦ hbox' (Tuple.sort (α ∘ ⇑σ⁻¹) i)⟩ : MonotoneBoxTuple d n) =
      ⟨α ∘ ⇑(Tuple.sort α), Tuple.monotone_sort α, fun i ↦ hbox (Tuple.sort α i)⟩ :=
    Subtype.ext Tuple.comp_perm_comp_sort_eq_comp_sort
  rwa [heq]

/-- Order isomorphism identifying totally symmetric $d$-dimensional partitions inside the $n$-box
with lower sets of `MonotoneBoxTuple d n`. -/
noncomputable def boxTotallySymmetricEquivLowerSet (d n : ℕ) :
    {D : BoxMultidimDiagram d n // D.val.IsTotallySymmetric} ≃o
      LowerSet (MonotoneBoxTuple d n) where
  toFun D :=
    { carrier := {a : MonotoneBoxTuple d n | a.val ∈ D.val.val}
      lower' := fun a b hba hb ↦ D.val.val.mem_of_le hba hb }
  invFun L := ofLowerSetMonotone L
  left_inv D := by
    classical
    refine Subtype.ext (Subtype.ext (MultidimYoungDiagram.ext (Finset.ext fun α ↦ ?_)))
    change α ∈ (ofLowerSetMonotone _).val.val.cells ↔ α ∈ D.val.val.cells
    dsimp [ofLowerSetMonotone]; rw [Finset.mem_filter, mem_volumeBoundBox, mem_cells]
    refine ⟨fun ⟨_, _, hmem⟩ ↦ ?_,
      fun hα ↦ ⟨D.val.property α hα, D.val.property α hα, ?_⟩⟩
    · have heq : α = (α ∘ ⇑(Tuple.sort α)) ∘ ⇑(Tuple.sort α)⁻¹ := funext fun i ↦ by simp
      exact heq ▸ D.property (Tuple.sort α) (α ∘ ⇑(Tuple.sort α)) hmem
    · change (α ∘ ⇑(Tuple.sort α)) ∈ D.val.val
      simpa [Function.comp] using D.property (Tuple.sort α)⁻¹ α hα
  right_inv L := by
    classical
    ext a; change a.val ∈ (ofLowerSetMonotone L).val.val.cells ↔ a ∈ L
    dsimp [ofLowerSetMonotone]; rw [Finset.mem_filter, mem_volumeBoundBox]
    have hsort : a.val ∘ ⇑(Tuple.sort a.val) = a.val := by
      rw [Tuple.sort_eq_refl_iff_monotone.mpr a.property.1]; rfl
    have heq : (⟨a.val ∘ ⇑(Tuple.sort a.val), Tuple.monotone_sort a.val,
        fun i ↦ a.property.2 (Tuple.sort a.val i)⟩ : MonotoneBoxTuple d n) = a :=
      Subtype.ext hsort
    exact ⟨fun ⟨_, _, hmem⟩ ↦ heq ▸ hmem,
      fun ha ↦ ⟨a.property.2, a.property.2, heq.symm ▸ ha⟩⟩
  map_rel_iff' {D₁ D₂} := by
    refine ⟨fun h α hα ↦ ?_, fun h a ha ↦ h ha⟩
    have hsort : (α ∘ ⇑(Tuple.sort α)) ∈ D₁.val.val := by
      simpa [Function.comp] using D₁.property (Tuple.sort α)⁻¹ α hα
    have hmem2 : (α ∘ ⇑(Tuple.sort α)) ∈ D₂.val.val :=
      h (show (⟨α ∘ ⇑(Tuple.sort α), Tuple.monotone_sort α,
        fun i ↦ D₁.val.property α hα (Tuple.sort α i)⟩ : MonotoneBoxTuple d n) ∈
        ({ carrier := {a : MonotoneBoxTuple d n | a.val ∈ D₁.val.val},
           lower' := fun a b hba hb ↦ D₁.val.val.mem_of_le hba hb } :
          LowerSet (MonotoneBoxTuple d n)) from hsort)
    have heq : (α ∘ ⇑(Tuple.sort α)) ∘ ⇑(Tuple.sort α)⁻¹ = α := funext fun i ↦ by simp
    exact heq ▸ D₂.property (Tuple.sort α) (α ∘ ⇑(Tuple.sort α)) hmem2

/-- **Hawkes' box duality** as an order isomorphism between totally symmetric $d$-dimensional
partitions inside the $n$-box and totally symmetric $(n - 1)$-dimensional partitions inside the
$(d + 1)$-box for $n \ge 1$. -/
noncomputable def hawkesOrderIso (d n : ℕ) (hn : 1 ≤ n) :
    {D : BoxMultidimDiagram d n // D.val.IsTotallySymmetric} ≃o
      {D : BoxMultidimDiagram (n - 1) (d + 1) // D.val.IsTotallySymmetric} :=
  (boxTotallySymmetricEquivLowerSet d n).trans
    ((LowerSet.map (hawkesTupleOrderIso d n hn)).trans
      (boxTotallySymmetricEquivLowerSet (n - 1) (d + 1)).symm)

/-- **Hawkes' box duality equivalence**: bijection between totally symmetric $d$-dimensional
partitions in the $n$-box and totally symmetric $(n - 1)$-dimensional partitions in the
$(d + 1)$-box for $n \ge 1$. -/
noncomputable def hawkesEquiv (d n : ℕ) (hn : 1 ≤ n) :
    {D : BoxMultidimDiagram d n // D.val.IsTotallySymmetric} ≃
      {D : BoxMultidimDiagram (n - 1) (d + 1) // D.val.IsTotallySymmetric} :=
  (hawkesOrderIso d n hn).toEquiv

/-- **Hawkes' symmetry identity**: $T_d(n) = T_{n - 1}(d + 1)$ for all $n \ge 1$. -/
theorem card_boxTotallySymmetric_eq_swap (d n : ℕ) (hn : 1 ≤ n) :
    Fintype.card {D : BoxMultidimDiagram d n // D.val.IsTotallySymmetric} =
      Fintype.card {D : BoxMultidimDiagram (n - 1) (d + 1) // D.val.IsTotallySymmetric} :=
  Fintype.card_congr (hawkesEquiv d n hn)

end HawkesDuality

/-! ### 6. Exact counts for $d = 1, 2$ and concrete witnesses -/

section ExactCounts

private def lineDiagramOne (k : ℕ) : MultidimYoungDiagram 1 :=
  ofOneStepLower ((Finset.range k).image fun i _ ↦ i) fun α hα j _ ↦ by
    fin_cases j
    rw [Finset.mem_image] at hα ⊢
    obtain ⟨m, hm, rfl⟩ := hα
    rw [Finset.mem_range] at hm
    exact ⟨m - 1, Finset.mem_range.mpr (by omega), funext fun i ↦ by fin_cases i; simp⟩

@[simp] private theorem mem_lineDiagramOne {k : ℕ} {α : Fin 1 → ℕ} :
    α ∈ lineDiagramOne k ↔ α 0 < k := by
  change α ∈ (Finset.range k).image (fun i (_ : Fin 1) ↦ i) ↔ _
  rw [Finset.mem_image]
  refine ⟨fun ⟨m, hm, hmα⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have := congrFun hmα 0
    simpa [← this] using Finset.mem_range.mp hm
  · exact ⟨α 0, Finset.mem_range.mpr hlt, funext fun i ↦ by fin_cases i; rfl⟩

private def equivBoxOneFin (n : ℕ) : BoxMultidimDiagram 1 n ≃ Fin (n + 1) where
  toFun D := ⟨D.val.volume, Nat.lt_succ_of_le <| by
    have hsub : D.val.cells ⊆ (Finset.range n).image fun i _ ↦ i := fun α hα ↦
      Finset.mem_image.mpr ⟨α 0, Finset.mem_range.mpr (D.property α hα 0),
        funext fun i ↦ by fin_cases i; rfl⟩
    calc D.val.volume = D.val.cells.card := D.val.volume_def
      _ ≤ ((Finset.range n).image fun i _ ↦ i).card := Finset.card_le_card hsub
      _ ≤ (Finset.range n).card := Finset.card_image_le
      _ = n := Finset.card_range n⟩
  invFun k := ⟨lineDiagramOne k.val, fun α hα j ↦ by
    fin_cases j; exact (mem_lineDiagramOne.mp hα).trans_le (Nat.lt_succ_iff.mp k.isLt)⟩
  left_inv D := by
    refine Subtype.ext (MultidimYoungDiagram.ext (Finset.ext fun α ↦ ?_))
    rw [mem_cells, mem_cells, mem_lineDiagramOne]
    refine ⟨fun hlt ↦ ?_, fun hmem ↦ D.val.lt_volume_of_mem hmem 0⟩
    by_contra hnot
    have hsub : D.val.cells ⊆ (Finset.range (α 0)).image fun i _ ↦ i := fun β hβ ↦ by
      have hltβ : β 0 < α 0 := by
        by_contra hge
        exact hnot (D.val.mem_of_le (fun i ↦ by fin_cases i; exact not_lt.mp hge) hβ)
      exact Finset.mem_image.mpr ⟨β 0, Finset.mem_range.mpr hltβ,
        funext fun i ↦ by fin_cases i; rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrFun h 0), Finset.card_range,
      ← D.val.volume_def] at hcard
    change α 0 < D.val.volume at hlt; omega
  right_inv k := Fin.ext <| by
    change (lineDiagramOne k.val).volume = k.val; rw [volume_def]
    change ((Finset.range k.val).image fun i (_ : Fin 1) ↦ i).card = k.val
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrFun h 0), Finset.card_range]

/-- Exact $d = 1$ count for totally symmetric box partitions: $T_1(n) = n + 1$. -/
theorem card_boxTotallySymmetric_one (n : ℕ) :
    Fintype.card {D : BoxMultidimDiagram 1 n // D.val.IsTotallySymmetric} = n + 1 := by
  have heqv :
      {D : BoxMultidimDiagram 1 n // D.val.IsTotallySymmetric} ≃ BoxMultidimDiagram 1 n :=
    ⟨Subtype.val, fun D ↦ ⟨D, fun σ _ hα ↦ by rw [Subsingleton.elim σ 1]; simpa using hα⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr (heqv.trans (equivBoxOneFin n)), Fintype.card_fin]

/-- Exact $d = 1$ count for strongly stable box partitions: $B_1(n) = n + 1$. -/
theorem card_boxStronglyStable_one (n : ℕ) :
    Fintype.card {D : BoxMultidimDiagram 1 n // D.val.IsStronglyStable} = n + 1 := by
  have heqv :
      {D : BoxMultidimDiagram 1 n // D.val.IsStronglyStable} ≃ BoxMultidimDiagram 1 n :=
    ⟨Subtype.val, fun D ↦ ⟨D, fun _ _ ↦ Subsingleton.monotone _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr (heqv.trans (equivBoxOneFin n)), Fintype.card_fin]

private lemma perm_fin2_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h0 : (σ 0).val = 0 ∨ (σ 0).val = 1 := by omega
  have h1 : (σ 1).val = 0 ∨ (σ 1).val = 1 := by omega
  have hne : (σ 0).val ≠ (σ 1).val := fun hv ↦
    σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide) (Fin.ext hv)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; ext i; fin_cases i <;> simp [h0, h1]
  · exact absurd (h0.trans h1.symm) hne

private lemma isTotallySymmetric_two_iff_transpose {D : MultidimYoungDiagram 2} :
    D.IsTotallySymmetric ↔ (orderIsoYoungDiagram D).transpose = orderIsoYoungDiagram D := by
  refine ⟨fun h ↦ YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_), fun h σ α hα ↦ ?_⟩
  · simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap,
      mem_orderIsoYoungDiagram]
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · simpa [Function.comp] using h (Equiv.swap 0 1) ![j, i] hmem
    · simpa [Function.comp] using h (Equiv.swap 0 1) ![i, j] hmem
  · rcases perm_fin2_cases σ⁻¹ with h1 | hswap
    · rw [h1]; simpa using hα
    · have heq : α ∘ ⇑σ⁻¹ = ![α 1, α 0] := funext fun k ↦ by fin_cases k <;> simp [hswap]
      have hmem : (α 1, α 0) ∈ (orderIsoYoungDiagram D).transpose := by
        rw [YoungDiagram.mem_transpose, Prod.swap, mem_orderIsoYoungDiagram]
        simpa [show ![α 0, α 1] = α from funext fun k ↦ by fin_cases k <;> rfl] using hα
      rw [h, mem_orderIsoYoungDiagram] at hmem
      exact heq ▸ hmem

private lemma fitsInBox_two_iff {D : MultidimYoungDiagram 2} {n : ℕ} :
    D.FitsInBox n ↔
      (orderIsoYoungDiagram D).colLen 0 ≤ n ∧ (orderIsoYoungDiagram D).rowLen 0 ≤ n := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hc, hr⟩ α hα j ↦ ?_⟩
  · by_contra hgt
    have hmem : (n, 0) ∈ orderIsoYoungDiagram D := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    rw [mem_orderIsoYoungDiagram] at hmem
    have hlt := h ![n, 0] hmem 0; simp at hlt
  · by_contra hgt
    have hmem : (0, n) ∈ orderIsoYoungDiagram D := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    rw [mem_orderIsoYoungDiagram] at hmem
    have hlt := h ![0, n] hmem 1; simp at hlt
  · have hmem : (α 0, α 1) ∈ orderIsoYoungDiagram D := by
      rw [mem_orderIsoYoungDiagram]
      simpa [show ![α 0, α 1] = α from funext fun k ↦ by fin_cases k <;> rfl] using hα
    have h0 : α 0 < n := (YoungDiagram.lt_colLen_zero_of_mem hmem).trans_le hc
    have h1 : α 1 < n := (YoungDiagram.mem_iff_lt_rowLen.mp hmem).trans_le
      (((orderIsoYoungDiagram D).rowLen_anti 0 (α 0) (Nat.zero_le _)).trans hr)
    fin_cases j <;> assumption

private def frobArmRev {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) : ℕ :=
  (S.orderEmbOfFin rfl ⟨S.card - 1 - i.val, by omega⟩).val

private lemma strictAnti_frobArmRev {n : ℕ} (S : Finset (Fin n)) :
    StrictAnti (frobArmRev S) := fun i j hij ↦ by
  have hij' : i.val < j.val := hij
  exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))

private def selfConjOfFinset {n : ℕ} (S : Finset (Fin n)) :
    {μ : YoungDiagram // μ.transpose = μ ∧ μ.rowLen 0 ≤ n} :=
  let a := frobArmRev S
  let ha := strictAnti_frobArmRev S
  let μ := YoungDiagram.ofFrobenius a a ha ha
  have htr : μ.transpose = μ := by
    refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
    rw [YoungDiagram.mem_transpose, Prod.swap, YoungDiagram.mem_ofFrobenius_iff,
      YoungDiagram.mem_ofFrobenius_iff]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ite_eq_left hij.le, ite_eq_right (not_le.mpr hij)]
    · rw [ite_eq_left le_rfl]
    · rw [ite_eq_right (not_le.mpr hji), ite_eq_left hji.le]
  have hrow : μ.rowLen 0 ≤ n := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · have hd0 : μ.durfeeLen = 0 := (YoungDiagram.durfeeLen_ofFrobenius a a ha ha).trans h0
      rw [YoungDiagram.durfeeLen_eq_zero_iff.mp hd0, YoungDiagram.rowLen_bot]
      exact Nat.zero_le n
    · have h0 := YoungDiagram.rowLen_ofFrobenius_of_lt a a ha ha ⟨0, hpos⟩
      change μ.rowLen 0 = a ⟨0, hpos⟩ + 0 + 1 at h0
      have ha0 : a ⟨0, hpos⟩ < n := (S.orderEmbOfFin rfl _).isLt
      omega
  ⟨μ, htr, hrow⟩

private lemma coe_selfConjOfFinset {n : ℕ} (S : Finset (Fin n)) :
    (selfConjOfFinset S).val = YoungDiagram.ofFrobenius (frobArmRev S) (frobArmRev S)
      (strictAnti_frobArmRev S) (strictAnti_frobArmRev S) := rfl

private lemma frobArm_congr {μ ν : YoungDiagram} (h : μ = ν) (i : Fin μ.durfeeLen) :
    μ.frobArm i = ν.frobArm (i.cast (congrArg YoungDiagram.durfeeLen h)) := by
  subst h; rfl

private def boxTwoTotallySymmetricEquivSelfConj (n : ℕ) :
    {D : BoxMultidimDiagram 2 n // D.val.IsTotallySymmetric} ≃
      {μ : YoungDiagram // μ.transpose = μ ∧ μ.rowLen 0 ≤ n} where
  toFun D := ⟨orderIsoYoungDiagram D.val.val, isTotallySymmetric_two_iff_transpose.mp D.property,
    (fitsInBox_two_iff.mp D.val.property).2⟩
  invFun μ :=
    have hcol : μ.val.colLen 0 ≤ n := by
      have hc : μ.val.colLen 0 = μ.val.rowLen 0 := by
        simpa [YoungDiagram.rowLen_transpose] using
          congrArg (fun ν : YoungDiagram ↦ ν.rowLen 0) μ.property.1
      omega
    ⟨⟨orderIsoYoungDiagram.symm μ.val, fitsInBox_two_iff.mpr <| by
        simpa [orderIsoYoungDiagram.apply_symm_apply] using And.intro hcol μ.property.2⟩,
      isTotallySymmetric_two_iff_transpose.mpr <| by
        simpa [orderIsoYoungDiagram.apply_symm_apply] using μ.property.1⟩
  left_inv D := Subtype.ext (Subtype.ext (orderIsoYoungDiagram.symm_apply_apply D.val.val))
  right_inv μ := Subtype.ext (orderIsoYoungDiagram.apply_symm_apply μ.val)

private def selfConjBoxEquivFinset (n : ℕ) :
    {μ : YoungDiagram // μ.transpose = μ ∧ μ.rowLen 0 ≤ n} ≃ Finset (Fin n) where
  toFun μ := Finset.univ.image fun i : Fin μ.val.durfeeLen ↦ ⟨μ.val.frobArm i, by
    have hadd := μ.val.frobArm_add_succ i
    have hle := μ.val.rowLen_anti 0 i.val (Nat.zero_le _)
    have hrow := μ.property.2
    omega⟩
  invFun S := selfConjOfFinset S
  left_inv μ := by
    refine Subtype.ext ?_
    rw [coe_selfConjOfFinset]
    let S : Finset (Fin n) := Finset.univ.image fun i : Fin μ.val.durfeeLen ↦ ⟨μ.val.frobArm i, by
      have hadd := μ.val.frobArm_add_succ i
      have hle := μ.val.rowLen_anti 0 i.val (Nat.zero_le _)
      have hrow := μ.property.2
      omega⟩
    have hcard : S.card = μ.val.durfeeLen := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ fun i j h ↦
        μ.val.strictAnti_frobArm.injective (Fin.mk.inj h), Finset.card_fin]
    let f : Fin S.card → Fin n := fun k ↦
      ⟨μ.val.frobArm ⟨S.card - 1 - k.val, by omega⟩, by
        have hadd := μ.val.frobArm_add_succ ⟨S.card - 1 - k.val, by omega⟩
        have hle := μ.val.rowLen_anti 0 (S.card - 1 - k.val) (Nat.zero_le _)
        have hrow := μ.property.2
        dsimp only at hadd; omega⟩
    have hemb : f = S.orderEmbOfFin rfl := Finset.orderEmbOfFin_unique rfl
      (fun k ↦ Finset.mem_image.mpr ⟨⟨S.card - 1 - k.val, by omega⟩, Finset.mem_univ _, rfl⟩)
      fun k₁ k₂ hk ↦ μ.val.strictAnti_frobArm (Fin.mk_lt_mk.mpr (by
        change k₁.val < k₂.val at hk; omega))
    have ha_eq : ∀ i : Fin S.card, frobArmRev S i = μ.val.frobArm (i.cast hcard) := fun i ↦ by
      dsimp only [frobArmRev]; rw [← hemb]; dsimp only [f]
      congr 1; exact Fin.ext (by dsimp; have := i.isLt; omega)
    conv_rhs => rw [← YoungDiagram.ofFrobenius_frobArm_frobLeg μ.val]
    refine SetLike.ext fun ⟨r, c⟩ ↦ ?_
    simp only [YoungDiagram.mem_ofFrobenius_iff]
    have hfleg : ∀ i : Fin μ.val.durfeeLen, μ.val.frobLeg i = μ.val.frobArm i := fun i ↦ by
      rw [YoungDiagram.frobArm_apply, YoungDiagram.frobLeg_apply]
      have hcol : μ.val.colLen i.val = μ.val.rowLen i.val := by
        simpa [YoungDiagram.rowLen_transpose] using
          congrArg (fun ν : YoungDiagram ↦ ν.rowLen i.val) μ.property.1
      rw [hcol]
    split_ifs
    · refine ⟨fun ⟨hr, hc⟩ ↦ ⟨hr.trans_eq hcard, ?_⟩,
        fun ⟨hr, hc⟩ ↦ ⟨hr.trans_eq hcard.symm, ?_⟩⟩
      · have heq := ha_eq ⟨r, hr⟩; dsimp at heq; rwa [← heq]
      · have heq := ha_eq ⟨r, hr.trans_eq hcard.symm⟩; dsimp at heq; rwa [heq]
    · refine ⟨fun ⟨hc, hr⟩ ↦ ⟨hc.trans_eq hcard, ?_⟩,
        fun ⟨hc, hr⟩ ↦ ⟨hc.trans_eq hcard.symm, ?_⟩⟩
      · have heq := ha_eq ⟨c, hc⟩; dsimp at heq; rw [hfleg]; rwa [← heq]
      · have heq := ha_eq ⟨c, hc.trans_eq hcard.symm⟩; dsimp at heq; rw [hfleg] at hr; rwa [heq]
  right_inv S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hdurf : (selfConjOfFinset S).val.durfeeLen = S.card := by
      rw [coe_selfConjOfFinset]; exact YoungDiagram.durfeeLen_ofFrobenius _ _ _ _
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hval : (selfConjOfFinset S).val.frobArm i = x.val := congrArg Fin.val hi
      rw [frobArm_congr (coe_selfConjOfFinset S) i, YoungDiagram.frobArm_ofFrobenius] at hval
      dsimp only [frobArmRev] at hval
      have hi_lt : i.val < S.card := by rw [← hdurf]; exact i.isLt
      have hmem := Finset.orderEmbOfFin_mem S rfl ⟨S.card - 1 - i.val, by omega⟩
      exact (Fin.ext hval.symm) ▸ hmem
    · obtain ⟨idx, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin rfl) := by
        rwa [Finset.range_orderEmbOfFin]
      have hlt : S.card - 1 - idx.val < S.card := by have := idx.isLt; omega
      refine ⟨(⟨S.card - 1 - idx.val, hlt⟩ : Fin S.card).cast hdurf.symm, Fin.ext ?_⟩
      dsimp only
      rw [frobArm_congr (coe_selfConjOfFinset S), YoungDiagram.frobArm_ofFrobenius]
      dsimp only [frobArmRev]
      congr 2; exact Fin.ext (by dsimp; have := idx.isLt; omega)

/-- Exact $d = 2$ count for totally symmetric box partitions: $T_2(n) = 2^n$. -/
theorem card_boxTotallySymmetric_two (n : ℕ) :
    Fintype.card {D : BoxMultidimDiagram 2 n // D.val.IsTotallySymmetric} = 2 ^ n := by
  rw [Fintype.card_congr ((boxTwoTotallySymmetricEquivSelfConj n).trans
    (selfConjBoxEquivFinset n)), Fintype.card_finset, Fintype.card_fin]

private lemma armLength_two_zero {D : MultidimYoungDiagram 2} {r c : ℕ}
    (hmem : (r, c) ∈ orderIsoYoungDiagram D) :
    D.armLength ![r, c] 0 = (orderIsoYoungDiagram D).colLen c - 1 - r := by
  have hrc : ![r, c] ∈ D := mem_orderIsoYoungDiagram.mp hmem
  have hrlt : r < (orderIsoYoungDiagram D).colLen c := YoungDiagram.mem_iff_lt_colLen.mp hmem
  rw [armLength_eq_iff hrc 0]
  refine ⟨?_, fun hcontra ↦ ?_⟩
  · have heq : Function.update ![r, c] 0 (![r, c] 0 + ((orderIsoYoungDiagram D).colLen c - 1 - r)) =
        ![(orderIsoYoungDiagram D).colLen c - 1, c] := by
      ext k; fin_cases k <;> simp; omega
    rw [heq]; exact mem_orderIsoYoungDiagram.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  · have heq : Function.update ![r, c] 0
        (![r, c] 0 + ((orderIsoYoungDiagram D).colLen c - 1 - r) + 1) =
        ![(orderIsoYoungDiagram D).colLen c, c] := by
      ext k; fin_cases k <;> simp; omega
    rw [heq] at hcontra
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp (mem_orderIsoYoungDiagram.mpr hcontra))

private lemma armLength_two_one {D : MultidimYoungDiagram 2} {r c : ℕ}
    (hmem : (r, c) ∈ orderIsoYoungDiagram D) :
    D.armLength ![r, c] 1 = (orderIsoYoungDiagram D).rowLen r - 1 - c := by
  have hrc : ![r, c] ∈ D := mem_orderIsoYoungDiagram.mp hmem
  have hclt : c < (orderIsoYoungDiagram D).rowLen r := YoungDiagram.mem_iff_lt_rowLen.mp hmem
  rw [armLength_eq_iff hrc 1]
  refine ⟨?_, fun hcontra ↦ ?_⟩
  · have heq : Function.update ![r, c] 1 (![r, c] 1 + ((orderIsoYoungDiagram D).rowLen r - 1 - c)) =
        ![r, (orderIsoYoungDiagram D).rowLen r - 1] := by
      ext k; fin_cases k <;> simp; omega
    rw [heq]; exact mem_orderIsoYoungDiagram.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  · have heq : Function.update ![r, c] 1
        (![r, c] 1 + ((orderIsoYoungDiagram D).rowLen r - 1 - c) + 1) =
        ![r, (orderIsoYoungDiagram D).rowLen r] := by
      ext k; fin_cases k <;> simp; omega
    rw [heq] at hcontra
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp (mem_orderIsoYoungDiagram.mpr hcontra))

private lemma isStronglyStable_two_iff_isStrictPartition {D : MultidimYoungDiagram 2} :
    D.IsStronglyStable ↔ (orderIsoYoungDiagram D).IsStrictPartition := by
  refine ⟨fun hD ↦ YoungDiagram.isStrictPartition_iff_rowLen_succ_lt.mpr fun r hr ↦ ?_,
    fun hstrict α hα i j hij ↦ ?_⟩
  · by_contra hle
    have hle' : (orderIsoYoungDiagram D).rowLen r ≤ (orderIsoYoungDiagram D).rowLen (r + 1) :=
      not_lt.mp hle
    let c := (orderIsoYoungDiagram D).rowLen r - 1
    have hmem0 : (r, c) ∈ orderIsoYoungDiagram D :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (by dsimp [c]; omega)
    have hmem1 : (r + 1, c) ∈ orderIsoYoungDiagram D :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (by dsimp [c]; omega)
    have hcol : r + 2 ≤ (orderIsoYoungDiagram D).colLen c :=
      YoungDiagram.mem_iff_lt_colLen.mp hmem1
    have hmono := hD ![r, c] (mem_orderIsoYoungDiagram.mp hmem0) (show (0 : Fin 2) ≤ 1 by decide)
    rw [hookVector_apply, hookVector_apply, armLength_two_zero hmem0,
      armLength_two_one hmem0] at hmono
    dsimp [c] at hcol hmono; omega
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hi0 : i = 0 := by fin_cases i <;> fin_cases j <;> simp_all
      have hj1 : j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
      subst hi0 hj1
      have hα_eq : ![α 0, α 1] = α := funext fun k ↦ by fin_cases k <;> rfl
      have hmem : (α 0, α 1) ∈ orderIsoYoungDiagram D := mem_orderIsoYoungDiagram.mpr (hα_eq ▸ hα)
      rw [hookVector_apply, hookVector_apply, ← hα_eq, armLength_two_zero hmem,
        armLength_two_one hmem]
      let h := (orderIsoYoungDiagram D).colLen (α 1) - 1 - α 0
      have hclt : α 0 < (orderIsoYoungDiagram D).colLen (α 1) :=
        YoungDiagram.mem_iff_lt_colLen.mp hmem
      have hmem_bot : (α 0 + h, α 1) ∈ orderIsoYoungDiagram D :=
        YoungDiagram.mem_iff_lt_colLen.mpr (by dsimp [h]; omega)
      have hrow_pos : 0 < (orderIsoYoungDiagram D).rowLen (α 0 + h) :=
        Nat.zero_lt_of_lt (YoungDiagram.mem_iff_lt_rowLen.mp hmem_bot)
      have hadd := hstrict.add_rowLen_le_of_le (Nat.le_add_right (α 0) h) hrow_pos
      have hcol_le := YoungDiagram.mem_iff_lt_rowLen.mp hmem_bot
      dsimp [h] at hadd hcol_le; omega

private def boxTwoStronglyStableEquivStrictBox (n : ℕ) :
    {D : BoxMultidimDiagram 2 n // D.val.IsStronglyStable} ≃ YoungDiagram.StrictBoxDiagram n where
  toFun D :=
    let μ := orderIsoYoungDiagram D.val.val
    ⟨μ, YoungDiagram.fitsInStrictBox_iff.mpr
      ⟨isStronglyStable_two_iff_isStrictPartition.mp D.property,
        (fitsInBox_two_iff.mp D.val.property).2⟩⟩
  invFun σ :=
    ⟨⟨orderIsoYoungDiagram.symm σ.val, fitsInBox_two_iff.mpr <| by
        simpa [orderIsoYoungDiagram.apply_symm_apply] using
          And.intro σ.colLen_zero_le σ.rowLen_zero_le⟩,
      isStronglyStable_two_iff_isStrictPartition.mpr <| by
        simpa [orderIsoYoungDiagram.apply_symm_apply] using σ.isStrictPartition⟩
  left_inv D := Subtype.ext (Subtype.ext (orderIsoYoungDiagram.symm_apply_apply D.val.val))
  right_inv σ := Subtype.ext (orderIsoYoungDiagram.apply_symm_apply σ.val)

/-- Exact $d = 2$ count for strongly stable box partitions: $B_2(n) = 2^n$. -/
theorem card_boxStronglyStable_two (n : ℕ) :
    Fintype.card {D : BoxMultidimDiagram 2 n // D.val.IsStronglyStable} = 2 ^ n := by
  rw [Fintype.card_congr (boxTwoStronglyStableEquivStrictBox n),
    YoungDiagram.StrictBoxDiagram.card_strictBoxDiagram]

private lemma card_box_zero_of {d : ℕ} (hd : 0 < d) (P : MultidimYoungDiagram d → Prop)
    [DecidablePred P] (hbot : P ⊥) :
    Fintype.card {D : BoxMultidimDiagram d 0 // P D.val} = 1 := by
  have heqv : {D : BoxMultidimDiagram d 0 // P D.val} ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨⟨⊥, fitsInBox_bot 0⟩, hbot⟩,
      fun D ↦ Subtype.ext (Subtype.ext ((fitsInBox_zero_iff hd).mp D.val.property).symm),
      fun _ ↦ rfl⟩
  rw [Fintype.card_congr heqv, Fintype.card_unit]

/-- In positive dimension $d > 0$, there is a unique totally symmetric partition in the $0$-box:
$T_d(0) = 1$. -/
theorem card_boxTotallySymmetric_zero {d : ℕ} (hd : 0 < d) :
    Fintype.card {D : BoxMultidimDiagram d 0 // D.val.IsTotallySymmetric} = 1 :=
  card_box_zero_of hd _ isTotallySymmetric_bot

/-- In positive dimension $d > 0$, there is a unique strongly stable partition in the $0$-box:
$B_d(0) = 1$. -/
theorem card_boxStronglyStable_zero {d : ℕ} (hd : 0 < d) :
    Fintype.card {D : BoxMultidimDiagram d 0 // D.val.IsStronglyStable} = 1 :=
  card_box_zero_of hd _ isStronglyStable_bot

private lemma eq_bot_or_unitBox_of_fitsInBox_one {d : ℕ} {D : MultidimYoungDiagram d}
    (hD : D.FitsInBox 1) : D = ⊥ ∨ D = unitBox d := by
  by_cases h0 : (0 : Fin d → ℕ) ∈ D
  · right; ext α; rw [mem_cells, mem_cells, mem_unitBox]
    exact ⟨fun hα ↦ funext fun j ↦ Nat.lt_one_iff.mp (hD α hα j), fun hα ↦ hα ▸ h0⟩
  · left; refine MultidimYoungDiagram.ext (Finset.eq_empty_iff_forall_notMem.mpr fun α hα ↦ ?_)
    exact h0 ((funext fun j ↦ Nat.lt_one_iff.mp (hD α hα j) : α = 0) ▸ hα)

private lemma card_box_one_of (d : ℕ) (P : MultidimYoungDiagram d → Prop) [DecidablePred P]
    (hbot : P ⊥) (hunit : P (unitBox d)) :
    Fintype.card {D : BoxMultidimDiagram d 1 // P D.val} = 2 := by
  have hf : (unitBox d).FitsInBox 1 := fun _ hα _ ↦ by rw [mem_unitBox] at hα; subst hα; simp
  have heqv : {D : BoxMultidimDiagram d 1 // P D.val} ≃ Bool :=
    ⟨fun D ↦ decide ((0 : Fin d → ℕ) ∈ D.val.val),
      fun b ↦ if b then ⟨⟨unitBox d, hf⟩, hunit⟩ else ⟨⟨⊥, fitsInBox_bot 1⟩, hbot⟩,
      fun D ↦ by
        dsimp only
        rcases eq_bot_or_unitBox_of_fitsInBox_one D.val.property with h | h
        · have hf' : decide ((0 : Fin d → ℕ) ∈ D.val.val) = false := by simp [h]
          rw [hf']; exact Subtype.ext (Subtype.ext h.symm)
        · have ht' : decide ((0 : Fin d → ℕ) ∈ D.val.val) = true := by simp [h]
          rw [ht']; exact Subtype.ext (Subtype.ext h.symm),
      fun b ↦ by cases b <;> simp⟩
  rw [Fintype.card_congr heqv, Fintype.card_bool]

/-- In every dimension $d \in \mathbb{N}$, $T_d(1) = 2$ (witnessed by `⊥` and `unitBox d`). -/
theorem card_boxTotallySymmetric_box_one (d : ℕ) :
    Fintype.card {D : BoxMultidimDiagram d 1 // D.val.IsTotallySymmetric} = 2 :=
  card_box_one_of d _ isTotallySymmetric_bot isTotallySymmetric_unitBox

/-- In every dimension $d \in \mathbb{N}$, $B_d(1) = 2$ (witnessed by `⊥` and `unitBox d`). -/
theorem card_boxStronglyStable_box_one (d : ℕ) :
    Fintype.card {D : BoxMultidimDiagram d 1 // D.val.IsStronglyStable} = 2 :=
  card_box_one_of d _ isStronglyStable_bot isStronglyStable_unitBox

/-- Canonical equivalence identifying $3$-dimensional box diagrams `BoxMultidimDiagram 3 n` with
$n \times n \times n$ box plane partitions `BoxPlanePartition n n n`. -/
noncomputable def equivBoxPlanePartition (n : ℕ) :
    BoxMultidimDiagram 3 n ≃ BoxPlanePartition n n n where
  toFun D :=
    ⟨SolidYoungDiagram.equivPlanePartition (orderIsoSolidYoungDiagram D.val),
      PlanePartition.fitsInBox_iff_forall_mem_symm.mpr fun ⟨i, j, k⟩ hx ↦ by
        rw [OrderIso.symm_apply_apply, mem_orderIsoSolidYoungDiagram] at hx
        exact ⟨D.property ![i, j, k] hx 0, D.property ![i, j, k] hx 1,
          D.property ![i, j, k] hx 2⟩⟩
  invFun π :=
    ⟨orderIsoSolidYoungDiagram.symm (SolidYoungDiagram.equivPlanePartition.symm π.val),
      fun α hα m ↦ by
        rw [mem_orderIsoSolidYoungDiagram_symm] at hα
        have hbox :=
          (PlanePartition.fitsInBox_iff_forall_mem_symm.mp π.property) (α 0, α 1, α 2) hα
        fin_cases m <;> [exact hbox.1; exact hbox.2.1; exact hbox.2.2]⟩
  left_inv D := Subtype.ext (by simp)
  right_inv π := Subtype.ext (by simp)

/-- Witness in $(d, n) = (3, 2)$: there are $5$ totally symmetric plane partitions in the
$2 \times 2 \times 2$ box ($T_3(2) = T_1(4) = 5$). -/
theorem card_boxTotallySymmetric_three_two :
    Fintype.card {D : BoxMultidimDiagram 3 2 // D.val.IsTotallySymmetric} = 5 := by
  rw [card_boxTotallySymmetric_eq_swap 3 2 (by decide), card_boxTotallySymmetric_one]

/-- Witness in $(d, n) = (3, 2)$: there are $20$ total plane partitions in the
$2 \times 2 \times 2$ box. -/
theorem card_boxMultidimDiagram_three_two :
    Fintype.card (BoxMultidimDiagram 3 2) = 20 := by
  rw [Fintype.card_congr (equivBoxPlanePartition 2)]
  have hmul := BoxPlanePartition.card_mul_triple_prod_eq 2 2 2
  have h1 : (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range 2, ∏ k ∈ Finset.range 2,
      (i + j + k + 1)) = 864 := by decide
  have h2 : (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range 2, ∏ k ∈ Finset.range 2,
      (i + j + k + 2)) = 17280 := by decide
  rw [h1, h2] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 864) (hmul.trans (by decide))

/-- Concrete $2 \times 2$ square witness that is totally symmetric (and nontrivial) yet fails to be
strongly stable. -/
theorem exists_totallySymmetric_not_stronglyStable :
    ∃ D : MultidimYoungDiagram 2, D ≠ ⊥ ∧ D.IsTotallySymmetric ∧ ¬ D.IsStronglyStable := by
  let S : Finset (Fin 2 → ℕ) := {![0, 0], ![0, 1], ![1, 0], ![1, 1]}
  have hS : ∀ α ∈ S, ∀ j : Fin 2, 0 < α j → Function.update α j (α j - 1) ∈ S := by
    intro α hα j hj; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl <;> fin_cases j <;> simp at hj <;> decide
  let D := ofOneStepLower S hS
  refine ⟨D, fun hbot ↦ ?_, fun σ α hα ↦ ?_, fun hss ↦ ?_⟩
  · have hmem : (![0, 0] : Fin 2 → ℕ) ∈ D := mem_ofOneStepLower.mpr (by simp [S])
    rw [hbot] at hmem; exact notMem_bot _ hmem
  · rw [mem_ofOneStepLower] at hα ⊢
    rcases perm_fin2_cases σ⁻¹ with h1 | hswap
    · rw [h1]; simpa using hα
    · have heq : α ∘ ⇑σ⁻¹ = ![α 1, α 0] := funext fun k ↦ by fin_cases k <;> simp [hswap]
      rw [heq]; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hα
      rcases hα with rfl | rfl | rfl | rfl <;> decide
  · have h01 : (![0, 1] : Fin 2 → ℕ) ∈ D := mem_ofOneStepLower.mpr (by simp [S])
    have h11 : (![1, 1] : Fin 2 → ℕ) ∈ D := mem_ofOneStepLower.mpr (by simp [S])
    have h02 : (![0, 2] : Fin 2 → ℕ) ∉ D := by rw [mem_ofOneStepLower]; simp [S]
    have hmono := hss ![0, 1] h01 (show (0 : Fin 2) ≤ 1 by decide)
    have hupd1 : Function.update (![0, 1] : Fin 2 → ℕ) 0 (![0, 1] 0 + 1) = ![1, 1] := by
      ext k; fin_cases k <;> decide
    have hupd2 : Function.update (![0, 1] : Fin 2 → ℕ) 1 (![0, 1] 1 + 1) = ![0, 2] := by
      ext k; fin_cases k <;> decide
    have hle1 : 1 ≤ D.armLength ![0, 1] 0 := (mem_iff_le_armLength_of_mem h01 0).mp (hupd1 ▸ h11)
    have hlt1 : D.armLength ![0, 1] 1 < 1 := lt_of_not_ge fun hge ↦
      h02 (hupd2 ▸ (mem_iff_le_armLength_of_mem h01 1).mpr hge)
    dsimp [hookVector] at hmono; omega

/-- Concrete $2$-cell horizontal witness that is strongly stable (and nontrivial) yet fails to be
totally symmetric. -/
theorem exists_stronglyStable_not_totallySymmetric :
    ∃ D : MultidimYoungDiagram 2, D ≠ ⊥ ∧ D.IsStronglyStable ∧ ¬ D.IsTotallySymmetric := by
  let S : Finset (Fin 2 → ℕ) := {![0, 0], ![0, 1]}
  have hS : ∀ α ∈ S, ∀ j : Fin 2, 0 < α j → Function.update α j (α j - 1) ∈ S := by
    intro α hα j hj; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl <;> fin_cases j <;> simp at hj; decide
  let D := ofOneStepLower S hS
  refine ⟨D, fun hbot ↦ ?_, fun α hα i j hij ↦ ?_, fun hts ↦ ?_⟩
  · have hmem : (![0, 0] : Fin 2 → ℕ) ∈ D := mem_ofOneStepLower.mpr (by simp [S])
    rw [hbot] at hmem; exact notMem_bot _ hmem
  · rcases eq_or_lt_of_le hij with rfl | _
    · exact le_rfl
    · have hi0 : i = 0 := by fin_cases i <;> fin_cases j <;> simp_all
      subst hi0
      have h01 : (Function.update α 0 (α 0 + 1) : Fin 2 → ℕ) ∉ D := by
        rw [mem_ofOneStepLower] at hα ⊢
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hα ⊢
        rcases hα with rfl | rfl <;> rintro (h | h) <;> have h0 := congrFun h 0 <;> simp at h0
      have hle0 : D.armLength α 0 = 0 :=
        (armLength_eq_iff hα 0).mpr ⟨by simpa using hα, by simpa using h01⟩
      dsimp [hookVector]; rw [hle0]; exact Nat.zero_le _
  · have h01 : (![0, 1] : Fin 2 → ℕ) ∈ D := mem_ofOneStepLower.mpr (by simp [S])
    have h10 := hts (Equiv.swap 0 1) ![0, 1] h01
    rw [mem_ofOneStepLower] at h10
    have heq : (![0, 1] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)⁻¹) = ![1, 0] := by
      ext k; fin_cases k <;> decide
    rw [heq] at h10; simp [S] at h10

end ExactCounts

end MultidimYoungDiagram
