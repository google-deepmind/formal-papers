module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.PEquiv
public import Mathlib.Data.Multiset.Fintype

import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.Powerset

/-!
# Extended Persistence Barcodes, Bottleneck Distance, and Mendelsohn–Dulmage Matchings

This module develops extended persistence barcodes (finite and infinite birth–death intervals in
$\mathbb{R} \times (\mathbb{R} \cup \{\infty\})$), partial matchings between multisets of
intervals, the extended bottleneck pseudometric $d_B$, attainment of optimal matchings by
finiteness, the finiteness criterion via equal infinite-bar multiplicities, the Mendelsohn–Dulmage
theorem for finite partial equivalences and barcodes, and concrete benchmark witnesses.

## Main declarations

- `AlgebraicTopology.ExtendedPersistence.BarcodeInterval`,
  `AlgebraicTopology.ExtendedPersistence.BarcodeInterval.length`,
  `AlgebraicTopology.ExtendedPersistence.BarcodeInterval.diagCost`,
  `AlgebraicTopology.ExtendedPersistence.intervalDist`:
  extended persistence intervals, length, diagonal cost, and extended $L^\infty$ distance.
- `AlgebraicTopology.ExtendedPersistence.Barcode`,
  `AlgebraicTopology.ExtendedPersistence.Barcode.infiniteCount`,
  `AlgebraicTopology.ExtendedPersistence.Barcode.finitePart`,
  `AlgebraicTopology.ExtendedPersistence.PartialMatching`,
  `AlgebraicTopology.ExtendedPersistence.PartialMatching.cost`:
  multiset barcodes, infinite-bar count, partial matchings, and bottleneck matching cost.
- `AlgebraicTopology.ExtendedPersistence.bottleneckDist`,
  `AlgebraicTopology.ExtendedPersistence.exists_partialMatching_cost_eq`,
  `AlgebraicTopology.ExtendedPersistence.bottleneckDist_self`,
  `AlgebraicTopology.ExtendedPersistence.bottleneckDist_comm`,
  `AlgebraicTopology.ExtendedPersistence.bottleneckDist_triangle`,
  `AlgebraicTopology.ExtendedPersistence.bottleneckDist_lt_top_of_infiniteCount_eq`,
  `AlgebraicTopology.ExtendedPersistence.bottleneckDist_eq_top_of_infiniteCount_ne`,
  `AlgebraicTopology.ExtendedPersistence.bottleneckRealDist`:
  optimal matching attainment, extended pseudometric laws, finiteness characterization, and
  real-valued bottleneck distance.
- `AlgebraicTopology.ExtendedPersistence.exists_pequiv_covering_of_two_injections`,
  `AlgebraicTopology.ExtendedPersistence.exists_partialMatching_of_two_injections`:
  finite Mendelsohn–Dulmage covering theorem for `PEquiv` and its barcode partial-matching
  corollary.

## References

* David Beers, Gillian Grindstaff, *Intrinsic Bottleneck Distance for Merge Trees*,
  arXiv:2509.02755 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AlgebraicTopology

namespace ExtendedPersistence

open scoped ENNReal

/-! ### Extended barcode intervals and interval distance -/

section BarcodeIntervals

/-- An extended persistence barcode interval $[b, d)$ with real birth time $b \in \mathbb{R}$,
extended death time $d \in \mathbb{R} \cup \{\infty\}$, and $b \le d$. -/
@[ext] structure BarcodeInterval where
  /-- Birth time $b \in \mathbb{R}$ of the interval. -/
  birth : ℝ
  /-- Death time $d \in \mathbb{R} \cup \{\infty\}$ of the interval. -/
  death : WithTop ℝ
  /-- Birth-death order constraint $b \le d$. -/
  birth_le : (birth : WithTop ℝ) ≤ death

namespace BarcodeInterval

/-- Construct a finite barcode interval $[b, d)$ from $b \le d$ in $\mathbb{R}$. -/
def ofFinite (b d : ℝ) (h : b ≤ d) : BarcodeInterval := ⟨b, d, WithTop.coe_le_coe.mpr h⟩

@[simp, grind =] lemma ofFinite_birth (b d : ℝ) (h : b ≤ d) : (ofFinite b d h).birth = b := rfl

@[simp, grind =] lemma ofFinite_death (b d : ℝ) (h : b ≤ d) :
    (ofFinite b d h).death = (d : WithTop ℝ) := rfl

/-- Construct an infinite barcode interval $[b, \infty)$ from $b \in \mathbb{R}$. -/
def ofInfinite (b : ℝ) : BarcodeInterval := ⟨b, ⊤, le_top⟩

@[simp, grind =] lemma ofInfinite_birth (b : ℝ) : (ofInfinite b).birth = b := rfl

@[simp, grind =] lemma ofInfinite_death (b : ℝ) : (ofInfinite b).death = ⊤ := rfl

/-- Predicate asserting that an interval has infinite death time $d = \infty$. -/
def isInfinite (I : BarcodeInterval) : Prop := I.death = ⊤

@[simp, grind =] lemma isInfinite_iff (I : BarcodeInterval) : I.isInfinite ↔ I.death = ⊤ := Iff.rfl

/-- Predicate asserting that an interval has finite death time $d \neq \infty$. -/
def isFinite (I : BarcodeInterval) : Prop := I.death ≠ ⊤

@[simp, grind =] lemma isFinite_iff (I : BarcodeInterval) : I.isFinite ↔ I.death ≠ ⊤ := Iff.rfl

/-- Extended persistence length $d - b \in [0, \infty]$ of a barcode interval. -/
noncomputable def length (I : BarcodeInterval) : ℝ≥0∞ :=
  match I.death with | ⊤ => ⊤ | (d : ℝ) => ENNReal.ofReal (d - I.birth)

lemma length_def (I : BarcodeInterval) : I.length =
    match I.death with | ⊤ => ⊤ | (d : ℝ) => ENNReal.ofReal (d - I.birth) := rfl

@[simp] lemma length_of_death_eq_top {I : BarcodeInterval} (h : I.death = ⊤) :
    I.length = ⊤ := by rw [length_def, h]

@[simp] lemma length_of_death_eq_coe {I : BarcodeInterval} {d : ℝ} (h : I.death = d) :
    I.length = ENNReal.ofReal (d - I.birth) := by rw [length_def, h]

@[simp, grind =] lemma length_eq_top_iff (I : BarcodeInterval) :
    I.length = ⊤ ↔ I.death = ⊤ := by cases hd : I.death <;> simp [hd]

/-- Extended diagonal matching cost $(d - b) / 2 \in [0, \infty]$ of a barcode interval. -/
noncomputable def diagCost (I : BarcodeInterval) : ℝ≥0∞ :=
  match I.death with | ⊤ => ⊤ | (d : ℝ) => ENNReal.ofReal ((d - I.birth) / 2)

lemma diagCost_def (I : BarcodeInterval) : I.diagCost =
    match I.death with | ⊤ => ⊤ | (d : ℝ) => ENNReal.ofReal ((d - I.birth) / 2) := rfl

@[simp] lemma diagCost_of_death_eq_top {I : BarcodeInterval} (h : I.death = ⊤) :
    I.diagCost = ⊤ := by rw [diagCost_def, h]

@[simp] lemma diagCost_of_death_eq_coe {I : BarcodeInterval} {d : ℝ} (h : I.death = d) :
    I.diagCost = ENNReal.ofReal ((d - I.birth) / 2) := by rw [diagCost_def, h]

@[simp, grind =] lemma diagCost_eq_top_iff (I : BarcodeInterval) :
    I.diagCost = ⊤ ↔ I.death = ⊤ := by cases hd : I.death <;> simp [hd]

lemma diagCost_lt_top_iff (I : BarcodeInterval) : I.diagCost < ⊤ ↔ I.death ≠ ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, diagCost_eq_top_iff]

/-- Twice the diagonal cost of a barcode interval equals its length. -/
lemma two_mul_diagCost (I : BarcodeInterval) : 2 * I.diagCost = I.length := by
  cases hd : I.death with
  | top => simp [hd, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  | coe d =>
    rw [diagCost_of_death_eq_coe hd, length_of_death_eq_coe hd,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
    ring_nf

end BarcodeInterval

/-- Extended $L^\infty$ interval distance $d_\infty(I, J) \in [0, \infty]$ between extended
barcode intervals. -/
noncomputable def intervalDist (I J : BarcodeInterval) : ℝ≥0∞ :=
  match I.death, J.death with
  | ⊤, ⊤ => ENNReal.ofReal |I.birth - J.birth|
  | (d₁ : ℝ), (d₂ : ℝ) => ENNReal.ofReal (max |I.birth - J.birth| |d₁ - d₂|)
  | _, _ => ⊤

lemma intervalDist_def (I J : BarcodeInterval) :
    intervalDist I J = match I.death, J.death with
      | ⊤, ⊤ => ENNReal.ofReal |I.birth - J.birth|
      | (d₁ : ℝ), (d₂ : ℝ) => ENNReal.ofReal (max |I.birth - J.birth| |d₁ - d₂|)
      | _, _ => ⊤ := rfl

@[simp] lemma intervalDist_top_top {I J : BarcodeInterval} (hI : I.death = ⊤) (hJ : J.death = ⊤) :
    intervalDist I J = ENNReal.ofReal |I.birth - J.birth| := by rw [intervalDist_def, hI, hJ]

@[simp] lemma intervalDist_coe_coe {I J : BarcodeInterval} {d₁ d₂ : ℝ} (hI : I.death = d₁)
    (hJ : J.death = d₂) :
    intervalDist I J = ENNReal.ofReal (max |I.birth - J.birth| |d₁ - d₂|) := by
  rw [intervalDist_def, hI, hJ]

lemma intervalDist_top_coe {I J : BarcodeInterval} {d : ℝ} (hI : I.death = ⊤) (hJ : J.death = d) :
    intervalDist I J = ⊤ := by rw [intervalDist_def, hI, hJ]

lemma intervalDist_coe_top {I J : BarcodeInterval} {d : ℝ} (hI : I.death = d) (hJ : J.death = ⊤) :
    intervalDist I J = ⊤ := by rw [intervalDist_def, hI, hJ]

lemma intervalDist_eq_top_iff {I J : BarcodeInterval} :
    intervalDist I J = ⊤ ↔ (I.death = ⊤ ↔ J.death ≠ ⊤) := by
  cases hI : I.death <;> cases hJ : J.death <;>
    simp [intervalDist_top_coe, intervalDist_coe_top, hI, hJ]

/-- Reflexivity of `intervalDist`: `intervalDist I I = 0`. -/
@[simp, grind =] theorem intervalDist_self (I : BarcodeInterval) : intervalDist I I = 0 := by
  cases hI : I.death <;> simp [hI]

/-- Symmetry of `intervalDist`: `intervalDist I J = intervalDist J I`. -/
theorem intervalDist_comm (I J : BarcodeInterval) : intervalDist I J = intervalDist J I := by
  cases hI : I.death <;> cases hJ : J.death <;>
    simp [intervalDist_top_coe, intervalDist_coe_top, hI, hJ, abs_sub_comm]

/-- Triangle inequality for `intervalDist`. -/
theorem intervalDist_triangle (I J K : BarcodeInterval) :
    intervalDist I K ≤ intervalDist I J + intervalDist J K := by
  cases hI : I.death <;> cases hJ : J.death <;> cases hK : K.death
  · simp only [intervalDist_top_top hI hK, intervalDist_top_top hI hJ, intervalDist_top_top hJ hK]
    exact (ENNReal.ofReal_le_ofReal (abs_sub_le I.birth J.birth K.birth)).trans
      ENNReal.ofReal_add_le
  · simp [intervalDist_top_coe hI hK, intervalDist_top_coe hJ hK]
  · simp [intervalDist_top_coe hI hJ]
  · simp [intervalDist_top_coe hI hJ]
  · simp [intervalDist_coe_top hI hJ]
  · simp [intervalDist_coe_top hI hJ]
  · simp [intervalDist_coe_top hI hK, intervalDist_coe_top hJ hK]
  · rename_i d₁ d₂ d₃
    simp only [intervalDist_coe_coe hI hK, intervalDist_coe_coe hI hJ, intervalDist_coe_coe hJ hK]
    have hb : |I.birth - K.birth| ≤
        max |I.birth - J.birth| |d₁ - d₂| + max |J.birth - K.birth| |d₂ - d₃| :=
      (abs_sub_le I.birth J.birth K.birth).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    have hd : |d₁ - d₃| ≤
        max |I.birth - J.birth| |d₁ - d₂| + max |J.birth - K.birth| |d₂ - d₃| :=
      (abs_sub_le d₁ d₂ d₃).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    exact (ENNReal.ofReal_le_ofReal (max_le hb hd)).trans ENNReal.ofReal_add_le

/-- Diagonal-cost triangle inequality: `I.diagCost ≤ intervalDist I J + J.diagCost`. -/
theorem diagCost_le_intervalDist_add_diagCost (I J : BarcodeInterval) :
    I.diagCost ≤ intervalDist I J + J.diagCost := by
  cases hI : I.death <;> cases hJ : J.death
  · simp [hI, hJ]
  · simp [hI, intervalDist_top_coe hI hJ]
  · simp [hJ]
  · rename_i d₁ d₂
    simp only [BarcodeInterval.diagCost_of_death_eq_coe hI, intervalDist_coe_coe hI hJ,
      BarcodeInterval.diagCost_of_death_eq_coe hJ]
    have hb : J.birth - I.birth ≤ max |I.birth - J.birth| |d₁ - d₂| :=
      (neg_sub I.birth J.birth ▸ neg_le_abs (I.birth - J.birth)).trans (le_max_left _ _)
    have hd : d₁ - d₂ ≤ max |I.birth - J.birth| |d₁ - d₂| :=
      (le_abs_self (d₁ - d₂)).trans (le_max_right _ _)
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le

/-- Any interval has diagonal cost at most the diagonal cost of an infinite interval. -/
theorem diagCost_le_of_eq_top (I : BarcodeInterval) {J : BarcodeInterval} (hJ : J.death = ⊤) :
    I.diagCost ≤ J.diagCost := by rw [BarcodeInterval.diagCost_of_death_eq_top hJ]; exact le_top

end BarcodeIntervals

/-! ### Barcodes and partial matchings -/

section BarcodesAndMatchings

/-- An extended persistence barcode is a finite multiset of `BarcodeInterval`s. -/
abbrev Barcode := Multiset BarcodeInterval

namespace Barcode

/-- Number of infinite intervals ($d = \infty$) in a barcode `B`, counted with multiplicity. -/
noncomputable def infiniteCount (B : Barcode) : ℕ := by
  classical exact (B.filter (·.death = ⊤)).card

lemma infiniteCount_def [DecidablePred (fun I : BarcodeInterval ↦ I.death = ⊤)] (B : Barcode) :
    B.infiniteCount = (B.filter (·.death = ⊤)).card :=
  congrArg (fun inst : DecidablePred (fun I : BarcodeInterval ↦ I.death = ⊤) ↦
    (@Multiset.filter BarcodeInterval (fun I ↦ I.death = ⊤) inst B).card) (Subsingleton.elim _ _)

@[simp, grind =] lemma infiniteCount_zero : infiniteCount 0 = 0 := by
  classical simp [infiniteCount_def]

@[simp, grind =] lemma infiniteCount_singleton (I : BarcodeInterval) :
    infiniteCount {I} = if I.death = ⊤ then 1 else 0 := by
  classical rw [infiniteCount_def]
  by_cases h : I.death = ⊤ <;> simp [Multiset.filter_singleton, h]

@[simp, grind =] lemma infiniteCount_cons (I : BarcodeInterval) (B : Barcode) :
    infiniteCount (I ::ₘ B) = (if I.death = ⊤ then 1 else 0) + B.infiniteCount := by
  classical rw [infiniteCount_def, infiniteCount_def]
  by_cases h : I.death = ⊤
  · simp [Multiset.filter_cons_of_pos, h, add_comm]
  · simp [Multiset.filter_cons_of_neg, h]

@[simp, grind =] lemma infiniteCount_add (B₁ B₂ : Barcode) :
    infiniteCount (B₁ + B₂) = B₁.infiniteCount + B₂.infiniteCount := by
  classical simp [infiniteCount_def, Multiset.filter_add]

lemma infiniteCount_eq_zero_iff {B : Barcode} : B.infiniteCount = 0 ↔ ∀ I ∈ B, I.death ≠ ⊤ := by
  classical rw [infiniteCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]

lemma infiniteCount_pos_iff {B : Barcode} : 0 < B.infiniteCount ↔ ∃ I ∈ B, I.death = ⊤ := by
  rw [Nat.pos_iff_ne_zero, ne_eq, infiniteCount_eq_zero_iff]; push Not; rfl

/-- Submultiset of finite intervals ($d \neq \infty$) of a barcode `B`. -/
noncomputable def finitePart (B : Barcode) : Multiset BarcodeInterval := by
  classical exact B.filter (·.death ≠ ⊤)

lemma finitePart_def [DecidablePred (fun I : BarcodeInterval ↦ I.death ≠ ⊤)] (B : Barcode) :
    B.finitePart = B.filter (·.death ≠ ⊤) :=
  congrArg (fun inst : DecidablePred (fun I : BarcodeInterval ↦ I.death ≠ ⊤) ↦
    @Multiset.filter BarcodeInterval (fun I ↦ I.death ≠ ⊤) inst B) (Subsingleton.elim _ _)

@[simp, grind =] lemma finitePart_zero : finitePart 0 = 0 := by classical simp [finitePart_def]

@[simp, grind =] lemma finitePart_add (B₁ B₂ : Barcode) :
    finitePart (B₁ + B₂) = B₁.finitePart + B₂.finitePart := by
  classical simp [finitePart_def, Multiset.filter_add]

@[simp, grind =] lemma mem_finitePart {I : BarcodeInterval} {B : Barcode} :
    I ∈ B.finitePart ↔ I ∈ B ∧ I.death ≠ ⊤ := by classical rw [finitePart_def, Multiset.mem_filter]

/-- Total cardinality of `B` splits into `B.infiniteCount + B.finitePart.card`. -/
lemma card_eq_infiniteCount_add_card_finitePart (B : Barcode) :
    B.card = B.infiniteCount + B.finitePart.card := by
  classical rw [infiniteCount_def, finitePart_def, ← Multiset.card_add]
  exact congrArg Multiset.card (Multiset.filter_add_not (·.death = ⊤) B).symm

end Barcode

/-- A partial matching between two extended barcodes `B` and `B'`, given by a multiset `pairs` of
matched interval pairs whose left and right projections are submultisets of `B` and `B'`. -/
@[ext] structure PartialMatching (B B' : Barcode) where
  /-- Multiset of matched interval pairs $(I, J) \in B \times B'$. -/
  pairs : Multiset (BarcodeInterval × BarcodeInterval)
  /-- Multiplicity-respecting inclusion of matched left intervals in `B`. -/
  fst_le : pairs.map Prod.fst ≤ B
  /-- Multiplicity-respecting inclusion of matched right intervals in `B'`. -/
  snd_le : pairs.map Prod.snd ≤ B'

namespace PartialMatching

/-- The empty partial matching between two barcodes. -/
def empty (B B' : Barcode) : PartialMatching B B' :=
  ⟨0, by simp [Multiset.zero_le], by simp [Multiset.zero_le]⟩

/-- Canonical `Inhabited` witness given by `PartialMatching.empty`. -/
instance (B B' : Barcode) : Inhabited (PartialMatching B B') := ⟨empty B B'⟩

@[simp, grind =] lemma empty_pairs (B B' : Barcode) : (empty B B').pairs = 0 := rfl

/-- Multiset of unmatched intervals on the left barcode `B`. -/
noncomputable def unmatchedLeft {B B' : Barcode} (M : PartialMatching B B') : Barcode := by
  classical exact B - M.pairs.map Prod.fst

lemma unmatchedLeft_def {B B' : Barcode} (M : PartialMatching B B')
    [DecidableEq BarcodeInterval] : M.unmatchedLeft = B - M.pairs.map Prod.fst :=
  congrArg (fun inst : DecidableEq BarcodeInterval ↦ @HSub.hSub Barcode Barcode Barcode
    (@instHSub Barcode (@Multiset.instSub BarcodeInterval inst)) B (M.pairs.map Prod.fst))
    (Subsingleton.elim _ _)

/-- Multiset of unmatched intervals on the right barcode `B'`. -/
noncomputable def unmatchedRight {B B' : Barcode} (M : PartialMatching B B') : Barcode := by
  classical exact B' - M.pairs.map Prod.snd

lemma unmatchedRight_def {B B' : Barcode} (M : PartialMatching B B')
    [DecidableEq BarcodeInterval] : M.unmatchedRight = B' - M.pairs.map Prod.snd :=
  congrArg (fun inst : DecidableEq BarcodeInterval ↦ @HSub.hSub Barcode Barcode Barcode
    (@instHSub Barcode (@Multiset.instSub BarcodeInterval inst)) B' (M.pairs.map Prod.snd))
    (Subsingleton.elim _ _)

@[simp, grind =] lemma unmatchedLeft_empty (B B' : Barcode) : (empty B B').unmatchedLeft = B := by
  classical simp [unmatchedLeft_def]

@[simp, grind =] lemma unmatchedRight_empty (B B' : Barcode) :
    (empty B B').unmatchedRight = B' := by classical simp [unmatchedRight_def]

lemma fst_add_unmatchedLeft {B B' : Barcode} (M : PartialMatching B B') :
    M.pairs.map Prod.fst + M.unmatchedLeft = B := by
  classical rw [unmatchedLeft_def, add_comm]; exact Multiset.sub_add_cancel M.fst_le

lemma snd_add_unmatchedRight {B B' : Barcode} (M : PartialMatching B B') :
    M.pairs.map Prod.snd + M.unmatchedRight = B' := by
  classical rw [unmatchedRight_def, add_comm]; exact Multiset.sub_add_cancel M.snd_le

private lemma fold_max_zero_le_iff (s : Multiset ℝ≥0∞) (c : ℝ≥0∞) :
    s.fold max 0 ≤ c ↔ ∀ x ∈ s, x ≤ c := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ by simpa [bot_eq_zero] using Multiset.max_le_of_forall_le s c h⟩
  induction s using Multiset.induction with
  | empty => simp at hx
  | cons a s ih =>
    rw [Multiset.fold_cons_left] at h
    rcases Multiset.mem_cons.mp hx with rfl | hxs
    · exact (le_max_left _ _).trans h
    · exact ih ((le_max_right _ _).trans h) hxs

/-- Bottleneck cost of a partial matching `M`, defined via `Multiset.fold max 0` over paired
interval distances and unmatched diagonal costs. -/
noncomputable def cost {B B' : Barcode} (M : PartialMatching B B') : ℝ≥0∞ :=
  ((M.pairs.map fun p ↦ intervalDist p.1 p.2) +
    M.unmatchedLeft.map BarcodeInterval.diagCost +
    M.unmatchedRight.map BarcodeInterval.diagCost).fold max 0

lemma cost_def {B B' : Barcode} (M : PartialMatching B B') :
    M.cost = ((M.pairs.map fun p ↦ intervalDist p.1 p.2) +
      M.unmatchedLeft.map BarcodeInterval.diagCost +
      M.unmatchedRight.map BarcodeInterval.diagCost).fold max 0 := rfl

private lemma cost_terms_forall_iff {B B' : Barcode} (M : PartialMatching B B') (P : ℝ≥0∞ → Prop) :
    (∀ x ∈ ((M.pairs.map fun p ↦ intervalDist p.1 p.2) +
        M.unmatchedLeft.map BarcodeInterval.diagCost +
        M.unmatchedRight.map BarcodeInterval.diagCost), P x) ↔
      (∀ p ∈ M.pairs, P (intervalDist p.1 p.2)) ∧
      (∀ I ∈ M.unmatchedLeft, P I.diagCost) ∧ (∀ J ∈ M.unmatchedRight, P J.diagCost) := by
  simp only [Multiset.mem_add, Multiset.mem_map, Prod.exists]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h _ (.inl (.inl ⟨p.1, p.2, hp, rfl⟩)),
      fun I hI ↦ h _ (.inl (.inr ⟨I, hI, rfl⟩)), fun J hJ ↦ h _ (.inr ⟨J, hJ, rfl⟩)⟩,
    fun ⟨hp, hl, hr⟩ x hx ↦ by
      rcases hx with (⟨a, b, hab, rfl⟩ | ⟨I, hI, rfl⟩) | ⟨J, hJ, rfl⟩
      · exact hp (a, b) hab
      · exact hl I hI
      · exact hr J hJ⟩

lemma cost_le_iff {B B' : Barcode} (M : PartialMatching B B') (c : ℝ≥0∞) :
    M.cost ≤ c ↔ (∀ p ∈ M.pairs, intervalDist p.1 p.2 ≤ c) ∧
      (∀ I ∈ M.unmatchedLeft, I.diagCost ≤ c) ∧ (∀ J ∈ M.unmatchedRight, J.diagCost ≤ c) :=
  (fold_max_zero_le_iff _ c).trans (cost_terms_forall_iff M (· ≤ c))

lemma intervalDist_le_cost {B B' : Barcode} (M : PartialMatching B B')
    {p : BarcodeInterval × BarcodeInterval} (hp : p ∈ M.pairs) : intervalDist p.1 p.2 ≤ M.cost :=
  ((M.cost_le_iff M.cost).mp le_rfl).1 p hp

lemma diagCost_left_le_cost {B B' : Barcode} (M : PartialMatching B B')
    {I : BarcodeInterval} (hI : I ∈ M.unmatchedLeft) : I.diagCost ≤ M.cost :=
  ((M.cost_le_iff M.cost).mp le_rfl).2.1 I hI

lemma diagCost_right_le_cost {B B' : Barcode} (M : PartialMatching B B')
    {J : BarcodeInterval} (hJ : J ∈ M.unmatchedRight) : J.diagCost ≤ M.cost :=
  ((M.cost_le_iff M.cost).mp le_rfl).2.2 J hJ

lemma cost_lt_top_iff {B B' : Barcode} (M : PartialMatching B B') :
    M.cost < ⊤ ↔ (∀ p ∈ M.pairs, intervalDist p.1 p.2 < ⊤) ∧
      (∀ I ∈ M.unmatchedLeft, I.diagCost < ⊤) ∧ (∀ J ∈ M.unmatchedRight, J.diagCost < ⊤) := by
  have hlt : ∀ s : Multiset ℝ≥0∞, s.fold max 0 < ⊤ ↔ ∀ x ∈ s, x < ⊤ := fun s ↦ by
    induction s using Multiset.induction with
    | empty => simp | cons a s ih => rw [Multiset.fold_cons_left, max_lt_iff, ih]; simp [or_imp,
      forall_and]
  exact (hlt _).trans (cost_terms_forall_iff M (· < ⊤))

/-- Identity partial matching pairing every interval in `B` with itself. -/
def refl (B : Barcode) : PartialMatching B B := ⟨B.map fun I ↦ (I, I), by simp, by simp⟩

@[simp, grind =] lemma refl_pairs (B : Barcode) : (refl B).pairs = B.map fun I ↦ (I, I) := rfl

@[simp, grind =] lemma unmatchedLeft_refl (B : Barcode) : (refl B).unmatchedLeft = 0 := by
  classical rw [unmatchedLeft_def, refl_pairs, Multiset.map_map]; ext x; simp

@[simp, grind =] lemma unmatchedRight_refl (B : Barcode) : (refl B).unmatchedRight = 0 := by
  classical rw [unmatchedRight_def, refl_pairs, Multiset.map_map]; ext x; simp

@[simp, grind =] lemma cost_refl (B : Barcode) : (refl B).cost = 0 := by
  rw [← nonpos_iff_eq_zero, cost_le_iff]; refine ⟨fun p hp ↦ ?_, by simp, by simp⟩
  rcases Multiset.mem_map.mp (refl_pairs B ▸ hp) with ⟨I, _, rfl⟩; simp

/-- Symmetric (swapped) partial matching `B' ↔ B`. -/
def symm {B B' : Barcode} (M : PartialMatching B B') : PartialMatching B' B :=
  ⟨M.pairs.map Prod.swap, by simpa [Function.comp_def] using M.snd_le,
    by simpa [Function.comp_def] using M.fst_le⟩

@[simp, grind =] lemma symm_pairs {B B' : Barcode} (M : PartialMatching B B') :
    M.symm.pairs = M.pairs.map Prod.swap := rfl

@[simp, grind =] lemma unmatchedLeft_symm {B B' : Barcode} (M : PartialMatching B B') :
    M.symm.unmatchedLeft = M.unmatchedRight := by
  classical simp [unmatchedLeft_def, unmatchedRight_def]

@[simp, grind =] lemma unmatchedRight_symm {B B' : Barcode} (M : PartialMatching B B') :
    M.symm.unmatchedRight = M.unmatchedLeft := by
  classical simp [unmatchedLeft_def, unmatchedRight_def]

@[simp, grind =] lemma cost_symm {B B' : Barcode} (M : PartialMatching B B') :
    M.symm.cost = M.cost := by
  have hle : ∀ {X Y : Barcode} (N : PartialMatching X Y), N.symm.cost ≤ N.cost := fun N ↦ by
    rw [cost_le_iff]
    refine ⟨fun p hp ↦ ?_, fun I hI ↦ N.diagCost_right_le_cost (unmatchedLeft_symm N ▸ hI),
      fun J hJ ↦ N.diagCost_left_le_cost (unmatchedRight_symm N ▸ hJ)⟩
    rcases Multiset.mem_map.mp (symm_pairs N ▸ hp) with ⟨⟨a, b⟩, hab, rfl⟩
    simpa [intervalDist_comm] using N.intervalDist_le_cost hab
  refine le_antisymm (hle M) ?_; have hss : M.symm.symm = M := by ext1; simp
  simpa [hss] using hle M.symm

private lemma count_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Multiset α) (t : Multiset β) (a : α) (b : β) :
    (s.product t).count (a, b) = s.count a * t.count b := by
  induction s using Multiset.induction with
  | empty => change (0 ×ˢ t).count (a, b) = _; simp
  | cons x s ih =>
    change ((x ::ₘ s) ×ˢ t).count (a, b) = (x ::ₘ s).count a * t.count b
    rw [Multiset.cons_product, Multiset.count_add]
    change (t.map (Prod.mk x)).count (a, b) + (s.product t).count (a, b) = _; rw [ih]
    by_cases hx : x = a
    · subst hx; rw [Multiset.count_map_eq_count' _ _ (Prod.mk_right_injective x),
        Multiset.count_cons_self]; ring
    · have hnot : (a, b) ∉ t.map (Prod.mk x) := by
        rw [Multiset.mem_map]; rintro ⟨y, _, hy⟩; exact hx (congrArg Prod.fst hy)
      rw [Multiset.count_eq_zero_of_notMem hnot, zero_add, Multiset.count_cons_of_ne (Ne.symm hx)]

private lemma count_le_count_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Multiset α) (f : α → β) (x : α) : s.count x ≤ (s.map f).count (f x) := by
  have h1 : s.count x = (s.filter (x = ·)).card := by
    have hmap := congrArg (Multiset.count x) (Multiset.map_id s)
    rw [Multiset.count_map] at hmap; exact hmap.symm
  rw [h1, Multiset.count_map]
  exact Multiset.card_le_card (Multiset.monotone_filter_right s fun z hzx ↦ congrArg f hzx)

/-- Every partial matching `M : PartialMatching B B'` satisfies `M.pairs ≤ B.product B'`. -/
theorem pairs_le_product {B B' : Barcode} (M : PartialMatching B B') :
    M.pairs ≤ B.product B' := by
  classical
  rw [Multiset.le_iff_count]; rintro ⟨a, b⟩; rw [count_product]
  have h₁ :=
    (count_le_count_map M.pairs Prod.fst (a, b)).trans (Multiset.le_iff_count.mp M.fst_le a)
  have h₂ :=
    (count_le_count_map M.pairs Prod.snd (a, b)).trans (Multiset.le_iff_count.mp M.snd_le b)
  rcases Nat.eq_zero_or_pos (M.pairs.count (a, b)) with h0 | hpos
  · exact h0 ▸ Nat.zero_le _
  · exact h₁.trans (Nat.le_mul_of_pos_right _ (hpos.trans_le h₂))

/-- Every pair of barcodes `B B'` admits only finitely many partial matchings. -/
noncomputable instance instFinite (B B' : Barcode) : Finite (PartialMatching B B') := by
  classical
  refine Finite.of_injective (fun M : PartialMatching B B' ↦
    (⟨M.pairs, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr M.pairs_le_product)⟩ :
      (B.product B').powerset.toFinset)) fun M₁ M₂ h ↦ by ext1; exact congrArg Subtype.val h

end PartialMatching

end BarcodesAndMatchings

/-! ### Extended bottleneck distance and pseudometric laws -/

section BottleneckDistance

/-- Extended bottleneck distance $d_B(B, B') = \inf_{M} \mathrm{cost}(M) \in [0, \infty]$
between extended persistence barcodes. -/
noncomputable def bottleneckDist (B B' : Barcode) : ℝ≥0∞ := ⨅ (M : PartialMatching B B'), M.cost

lemma bottleneckDist_def (B B' : Barcode) :
    bottleneckDist B B' = ⨅ (M : PartialMatching B B'), M.cost := rfl

/-- Attainment of the bottleneck distance by an optimal partial matching. -/
theorem exists_partialMatching_cost_eq (B B' : Barcode) :
    ∃ M : PartialMatching B B', M.cost = bottleneckDist B B' := by
  classical
  have : Fintype (PartialMatching B B') := Fintype.ofFinite _
  obtain ⟨M, -, hM⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty (α := PartialMatching B B')) PartialMatching.cost
  refine ⟨M, le_antisymm ?_ (iInf_le PartialMatching.cost M)⟩
  rw [bottleneckDist_def]
  exact le_iInf fun N ↦ hM ▸ Finset.inf'_le PartialMatching.cost (Finset.mem_univ N)

lemma bottleneckDist_le_cost {B B' : Barcode} (M : PartialMatching B B') :
    bottleneckDist B B' ≤ M.cost := iInf_le PartialMatching.cost M

/-- Existential upper-bound characterization of `bottleneckDist B B' ≤ r`. -/
theorem bottleneckDist_le_iff (B B' : Barcode) (r : ℝ≥0∞) :
    bottleneckDist B B' ≤ r ↔ ∃ M : PartialMatching B B', M.cost ≤ r :=
  ⟨fun h ↦ let ⟨M, hM⟩ := exists_partialMatching_cost_eq B B'; ⟨M, hM.symm ▸ h⟩,
    fun ⟨M, hM⟩ ↦ (bottleneckDist_le_cost M).trans hM⟩

/-- Universal lower-bound characterization of `r ≤ bottleneckDist B B'`. -/
theorem le_bottleneckDist_iff (B B' : Barcode) (r : ℝ≥0∞) :
    r ≤ bottleneckDist B B' ↔ ∀ M : PartialMatching B B', r ≤ M.cost := le_iInf_iff

@[simp, grind =] theorem bottleneckDist_self (B : Barcode) : bottleneckDist B B = 0 :=
  nonpos_iff_eq_zero.mp ((bottleneckDist_le_cost (PartialMatching.refl B)).trans_eq
    (PartialMatching.cost_refl B))

/-- Symmetry of `bottleneckDist`: `bottleneckDist B B' = bottleneckDist B' B`. -/
theorem bottleneckDist_comm (B B' : Barcode) : bottleneckDist B B' = bottleneckDist B' B := by
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM⟩ := exists_partialMatching_cost_eq B' B
    rw [← hM, ← M.cost_symm]; exact bottleneckDist_le_cost M.symm
  · obtain ⟨M, hM⟩ := exists_partialMatching_cost_eq B B'
    rw [← hM, ← M.cost_symm]; exact bottleneckDist_le_cost M.symm

private lemma exists_partialMatching_compose_aux [DecidableEq BarcodeInterval]
    (P₁₂ : Multiset (BarcodeInterval × BarcodeInterval)) :
    ∀ {B₁ B₂ B₃ : Barcode}, P₁₂.map Prod.fst ≤ B₁ → P₁₂.map Prod.snd ≤ B₂ →
      ∀ (M₂₃ : PartialMatching B₂ B₃) {c₁₂ c₂₃ : ℝ≥0∞},
      (∀ p ∈ P₁₂, intervalDist p.1 p.2 ≤ c₁₂) →
      (∀ I ∈ B₁ - P₁₂.map Prod.fst, I.diagCost ≤ c₁₂) →
      (∀ J ∈ B₂ - P₁₂.map Prod.snd, J.diagCost ≤ c₁₂) → M₂₃.cost ≤ c₂₃ →
      ∃ M₁₃ : PartialMatching B₁ B₃, M₁₃.cost ≤ c₁₂ + c₂₃ := by
  induction P₁₂ using Multiset.induction with
  | empty =>
    intro B₁ B₂ B₃ _ _ M₂₃ c₁₂ c₂₃ _ hl₁₂ hr₁₂ hcost₂₃
    refine ⟨PartialMatching.empty B₁ B₃, (PartialMatching.cost_le_iff _ _).mpr ⟨by simp, ?_, ?_⟩⟩
    · intro I hI; rw [PartialMatching.unmatchedLeft_empty] at hI
      exact (hl₁₂ I (by simpa using hI)).trans le_self_add
    · intro K hK; rw [PartialMatching.unmatchedRight_empty] at hK
      rcases Multiset.mem_add.mp (M₂₃.snd_add_unmatchedRight.symm ▸ hK) with hKm | hKu
      · rcases Multiset.mem_map.mp hKm with ⟨⟨J, K'⟩, hJK, rfl⟩
        have hJ : J ∈ B₂ := Multiset.mem_of_le M₂₃.fst_le (Multiset.mem_map.mpr ⟨_, hJK, rfl⟩)
        exact (diagCost_le_intervalDist_add_diagCost K' J).trans ((add_le_add
          (intervalDist_comm K' J ▸ (M₂₃.intervalDist_le_cost hJK).trans hcost₂₃)
          (hr₁₂ J (by simpa using hJ))).trans_eq (add_comm c₂₃ c₁₂))
      · exact (M₂₃.diagCost_right_le_cost hKu).trans (hcost₂₃.trans le_add_self)
  | cons p P₁₂' ih =>
    rcases p with ⟨a, b⟩
    intro B₁ B₂ B₃ h₁ h₂ M₂₃ c₁₂ c₂₃ hp₁₂ hl₁₂ hr₁₂ hcost₂₃
    have ha : a ∈ B₁ := Multiset.mem_of_le h₁ (by simp)
    have hb : b ∈ B₂ := Multiset.mem_of_le h₂ (by simp)
    have h₁' : P₁₂'.map Prod.fst ≤ B₁.erase a :=
      (Multiset.cons_le_cons_iff a).mp (by simpa [Multiset.cons_erase ha] using h₁)
    have h₂' : P₁₂'.map Prod.snd ≤ B₂.erase b :=
      (Multiset.cons_le_cons_iff b).mp (by simpa [Multiset.cons_erase hb] using h₂)
    have hp₁₂' : ∀ q ∈ P₁₂', intervalDist q.1 q.2 ≤ c₁₂ :=
      fun _ hq ↦ hp₁₂ _ (Multiset.mem_cons_of_mem hq)
    have hl₁₂' : ∀ I ∈ B₁.erase a - P₁₂'.map Prod.fst, I.diagCost ≤ c₁₂ := fun _ hI ↦
      hl₁₂ _ (by simpa [Multiset.map_cons, Multiset.sub_cons] using hI)
    have hr₁₂' : ∀ J ∈ B₂.erase b - P₁₂'.map Prod.snd, J.diagCost ≤ c₁₂ := fun _ hJ ↦
      hr₁₂ _ (by simpa [Multiset.map_cons, Multiset.sub_cons] using hJ)
    by_cases hmatch : ∃ K : BarcodeInterval, (b, K) ∈ M₂₃.pairs
    · rcases hmatch with ⟨K, hbK⟩
      have hK : K ∈ B₃ := Multiset.mem_of_le M₂₃.snd_le (Multiset.mem_map.mpr ⟨_, hbK, rfl⟩)
      let M₂₃' : PartialMatching (B₂.erase b) (B₃.erase K) := ⟨M₂₃.pairs.erase (b, K),
        (Multiset.cons_le_cons_iff b).mp (by rw [show b = (b, K).1 from rfl, ← Multiset.map_cons,
          Multiset.cons_erase hbK, Multiset.cons_erase hb]; exact M₂₃.fst_le),
        (Multiset.cons_le_cons_iff K).mp (by rw [show K = (b, K).2 from rfl, ← Multiset.map_cons,
          Multiset.cons_erase hbK, Multiset.cons_erase hK]; exact M₂₃.snd_le)⟩
      have hunmL : M₂₃'.unmatchedLeft = M₂₃.unmatchedLeft := by
        rw [PartialMatching.unmatchedLeft_def, PartialMatching.unmatchedLeft_def]
        change B₂.erase b - (M₂₃.pairs.erase (b, K)).map Prod.fst = _
        rw [← Multiset.sub_cons, show b = (b, K).1 from rfl, ← Multiset.map_cons,
          Multiset.cons_erase hbK]
      have hunmR : M₂₃'.unmatchedRight = M₂₃.unmatchedRight := by
        rw [PartialMatching.unmatchedRight_def, PartialMatching.unmatchedRight_def]
        change B₃.erase K - (M₂₃.pairs.erase (b, K)).map Prod.snd = _
        rw [← Multiset.sub_cons, show K = (b, K).2 from rfl, ← Multiset.map_cons,
          Multiset.cons_erase hbK]
      obtain ⟨M₁₃', hM₁₃'⟩ := ih h₁' h₂' M₂₃' hp₁₂' hl₁₂' hr₁₂'
        ((PartialMatching.cost_le_iff _ _).mpr
          ⟨fun _ hq ↦ (M₂₃.intervalDist_le_cost
              (Multiset.mem_of_le (Multiset.erase_le _ _) hq)).trans hcost₂₃,
            fun _ hI ↦ (M₂₃.diagCost_left_le_cost (hunmL ▸ hI)).trans hcost₂₃,
            fun _ hJ ↦ (M₂₃.diagCost_right_le_cost (hunmR ▸ hJ)).trans hcost₂₃⟩)
      let M₁₃ : PartialMatching B₁ B₃ := ⟨(a, K) ::ₘ M₁₃'.pairs,
        by rw [Multiset.map_cons]
           exact (Multiset.cons_le_cons a M₁₃'.fst_le).trans (Multiset.cons_erase ha).le,
        by rw [Multiset.map_cons]
           exact (Multiset.cons_le_cons K M₁₃'.snd_le).trans (Multiset.cons_erase hK).le⟩
      have hL : M₁₃.unmatchedLeft = M₁₃'.unmatchedLeft := by
        rw [PartialMatching.unmatchedLeft_def, PartialMatching.unmatchedLeft_def]
        change B₁ - ((a, K) ::ₘ M₁₃'.pairs).map Prod.fst = _
        rw [Multiset.map_cons, Multiset.sub_cons]
      have hR : M₁₃.unmatchedRight = M₁₃'.unmatchedRight := by
        rw [PartialMatching.unmatchedRight_def, PartialMatching.unmatchedRight_def]
        change B₃ - ((a, K) ::ₘ M₁₃'.pairs).map Prod.snd = _
        rw [Multiset.map_cons, Multiset.sub_cons]
      refine ⟨M₁₃, (PartialMatching.cost_le_iff _ _).mpr ⟨fun q hq ↦ ?_,
        fun _ hI ↦ (M₁₃'.diagCost_left_le_cost (hL ▸ hI)).trans hM₁₃',
        fun _ hJ ↦ (M₁₃'.diagCost_right_le_cost (hR ▸ hJ)).trans hM₁₃'⟩⟩
      rcases Multiset.mem_cons.mp hq with rfl | hq'
      · exact (intervalDist_triangle a b K).trans (add_le_add (hp₁₂ _ (Multiset.mem_cons_self _ _))
          ((M₂₃.intervalDist_le_cost hbK).trans hcost₂₃))
      · exact (M₁₃'.intervalDist_le_cost hq').trans hM₁₃'
    · push Not at hmatch
      have hb_not : b ∉ M₂₃.pairs.map Prod.fst := by
        rw [Multiset.mem_map]; rintro ⟨⟨b', K⟩, hm, hEq⟩; dsimp at hEq; subst hEq; exact hmatch K hm
      let M₂₃' : PartialMatching (B₂.erase b) B₃ := ⟨M₂₃.pairs, by
        rw [Multiset.le_iff_count]; intro x; by_cases hx : x = b
        · subst hx; rw [Multiset.count_eq_zero_of_notMem hb_not]; exact Nat.zero_le _
        · rw [Multiset.count_erase_of_ne hx]; exact Multiset.le_iff_count.mp M₂₃.fst_le x,
        M₂₃.snd_le⟩
      have hunmL : M₂₃'.unmatchedLeft ≤ M₂₃.unmatchedLeft := by
        rw [PartialMatching.unmatchedLeft_def, PartialMatching.unmatchedLeft_def]
        exact Multiset.sub_le_sub_right (Multiset.erase_le b B₂)
      have hunmR : M₂₃'.unmatchedRight = M₂₃.unmatchedRight := by
        rw [PartialMatching.unmatchedRight_def, PartialMatching.unmatchedRight_def]
      obtain ⟨M₁₃', hM₁₃'⟩ := ih h₁' h₂' M₂₃' hp₁₂' hl₁₂' hr₁₂'
        ((PartialMatching.cost_le_iff _ _).mpr
          ⟨fun _ hq ↦ (M₂₃.intervalDist_le_cost hq).trans hcost₂₃,
            fun _ hI ↦ (M₂₃.diagCost_left_le_cost (Multiset.mem_of_le hunmL hI)).trans hcost₂₃,
            fun _ hJ ↦ (M₂₃.diagCost_right_le_cost (hunmR ▸ hJ)).trans hcost₂₃⟩)
      have hb_unm : b ∈ M₂₃.unmatchedLeft := by
        rw [PartialMatching.unmatchedLeft_def, Multiset.mem_sub,
          Multiset.count_eq_zero_of_notMem hb_not, Multiset.count_pos]; exact hb
      have ha_diag : a.diagCost ≤ c₁₂ + c₂₃ := (diagCost_le_intervalDist_add_diagCost a b).trans
        (add_le_add (hp₁₂ _ (Multiset.mem_cons_self _ _))
          ((M₂₃.diagCost_left_le_cost hb_unm).trans hcost₂₃))
      let M₁₃ : PartialMatching B₁ B₃ :=
        ⟨M₁₃'.pairs, M₁₃'.fst_le.trans (Multiset.erase_le a B₁), M₁₃'.snd_le⟩
      have hL : M₁₃.unmatchedLeft = a ::ₘ M₁₃'.unmatchedLeft := by
        rw [PartialMatching.unmatchedLeft_def, PartialMatching.unmatchedLeft_def]
        change B₁ - M₁₃'.pairs.map Prod.fst = a ::ₘ (B₁.erase a - M₁₃'.pairs.map Prod.fst)
        rw [← Multiset.cons_sub_of_le a M₁₃'.fst_le, Multiset.cons_erase ha]
      have hR : M₁₃.unmatchedRight = M₁₃'.unmatchedRight := by
        rw [PartialMatching.unmatchedRight_def, PartialMatching.unmatchedRight_def]
      refine ⟨M₁₃, (PartialMatching.cost_le_iff _ _).mpr
        ⟨fun _ hq ↦ (M₁₃'.intervalDist_le_cost hq).trans hM₁₃', fun _ hI ↦ ?_,
          fun _ hJ ↦ (M₁₃'.diagCost_right_le_cost (hR ▸ hJ)).trans hM₁₃'⟩⟩
      rcases Multiset.mem_cons.mp (hL ▸ hI) with rfl | hI'
      · exact ha_diag
      · exact (M₁₃'.diagCost_left_le_cost hI').trans hM₁₃'

/-- Triangle inequality for the extended bottleneck distance `bottleneckDist`. -/
theorem bottleneckDist_triangle (B₁ B₂ B₃ : Barcode) :
    bottleneckDist B₁ B₃ ≤ bottleneckDist B₁ B₂ + bottleneckDist B₂ B₃ := by
  classical
  obtain ⟨M₁₂, hM₁₂⟩ := exists_partialMatching_cost_eq B₁ B₂
  obtain ⟨M₂₃, hM₂₃⟩ := exists_partialMatching_cost_eq B₂ B₃
  obtain ⟨M₁₃, hM₁₃⟩ := exists_partialMatching_compose_aux M₁₂.pairs M₁₂.fst_le M₁₂.snd_le M₂₃
    (fun _ hp ↦ M₁₂.intervalDist_le_cost hp) (fun _ hI ↦ M₁₂.diagCost_left_le_cost hI)
    (fun _ hJ ↦ M₁₂.diagCost_right_le_cost hJ) le_rfl
  rw [← hM₁₂, ← hM₂₃]; exact (bottleneckDist_le_cost M₁₃).trans hM₁₃

private lemma exists_pairs_of_card_eq :
    ∀ (I I' : Barcode), I.card = I'.card →
      ∃ P : Multiset (BarcodeInterval × BarcodeInterval),
        P.map Prod.fst = I ∧ P.map Prod.snd = I' := by
  classical
  intro I; induction I using Multiset.induction with
  | empty => intro I' hc; exact ⟨0, by simp, by simp [Multiset.card_eq_zero.mp hc.symm]⟩
  | cons a I ih =>
    intro I' hc
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (s := I') fun h0 ↦ by rw [h0] at hc; simp at hc
    have hce : b ::ₘ I'.erase b = I' := Multiset.cons_erase hb
    have hc' : I.card = (I'.erase b).card := by
      rw [← hce, Multiset.card_cons, Multiset.card_cons] at hc; exact Nat.succ.inj hc
    obtain ⟨P, hP1, hP2⟩ := ih (I'.erase b) hc'
    exact ⟨(a, b) ::ₘ P, by simp [hP1], by rw [Multiset.map_cons, hP2, hce]⟩

/-- If `B` and `B'` have the same number of infinite intervals, then `bottleneckDist B B' < ⊤`. -/
theorem bottleneckDist_lt_top_of_infiniteCount_eq {B B' : Barcode}
    (h : B.infiniteCount = B'.infiniteCount) : bottleneckDist B B' < ⊤ := by
  classical
  rw [Barcode.infiniteCount_def, Barcode.infiniteCount_def] at h
  obtain ⟨P, hP1, hP2⟩ := exists_pairs_of_card_eq (B.filter (·.death = ⊤))
    (B'.filter (·.death = ⊤)) h
  let M : PartialMatching B B' := ⟨P, hP1 ▸ Multiset.filter_le _ _, hP2 ▸ Multiset.filter_le _ _⟩
  refine (bottleneckDist_le_cost M).trans_lt ((PartialMatching.cost_lt_top_iff M).mpr ⟨?_, ?_, ?_⟩)
  · intro p hp
    have hp1 := Multiset.mem_filter.mp (hP1 ▸ Multiset.mem_map_of_mem Prod.fst hp)
    have hp2 := Multiset.mem_filter.mp (hP2 ▸ Multiset.mem_map_of_mem Prod.snd hp)
    rw [intervalDist_top_top hp1.2 hp2.2]; exact ENNReal.ofReal_lt_top
  · intro I hI; rw [PartialMatching.unmatchedLeft_def, hP1, Multiset.mem_sub,
      Multiset.count_filter] at hI
    exact (BarcodeInterval.diagCost_lt_top_iff I).mpr fun htop ↦ by simp [htop] at hI
  · intro J hJ; rw [PartialMatching.unmatchedRight_def, hP2, Multiset.mem_sub,
      Multiset.count_filter] at hJ
    exact (BarcodeInterval.diagCost_lt_top_iff J).mpr fun htop ↦ by simp [htop] at hJ

/-- If `B` and `B'` have different numbers of infinite intervals, then `bottleneckDist B B' = ⊤`. -/
theorem bottleneckDist_eq_top_of_infiniteCount_ne {B B' : Barcode}
    (h : B.infiniteCount ≠ B'.infiniteCount) : bottleneckDist B B' = ⊤ := by
  classical
  rw [eq_top_iff, le_bottleneckDist_iff]; intro M
  by_cases hp : ∃ p ∈ M.pairs, ¬ (p.1.death = ⊤ ↔ p.2.death = ⊤)
  · rcases hp with ⟨p, hpm, hne⟩
    have htop : intervalDist p.1 p.2 = ⊤ := intervalDist_eq_top_iff.mpr (by tauto)
    exact htop ▸ M.intervalDist_le_cost hpm
  · push Not at hp
    have heq : Barcode.infiniteCount (M.pairs.map Prod.fst) =
        Barcode.infiniteCount (M.pairs.map Prod.snd) := by
      rw [Barcode.infiniteCount_def, Barcode.infiniteCount_def, Multiset.filter_map,
        Multiset.filter_map, Multiset.card_map, Multiset.card_map]
      exact congrArg Multiset.card (Multiset.filter_congr hp)
    have hL := M.fst_add_unmatchedLeft ▸ Barcode.infiniteCount_add (M.pairs.map Prod.fst)
      M.unmatchedLeft
    have hR := M.snd_add_unmatchedRight ▸ Barcode.infiniteCount_add (M.pairs.map Prod.snd)
      M.unmatchedRight
    have hpos : 0 < M.unmatchedLeft.infiniteCount ∨ 0 < M.unmatchedRight.infiniteCount := by omega
    rcases hpos with hposL | hposR
    · obtain ⟨I, hImem, hItop⟩ := Barcode.infiniteCount_pos_iff.mp hposL
      exact BarcodeInterval.diagCost_of_death_eq_top hItop ▸ M.diagCost_left_le_cost hImem
    · obtain ⟨J, hJmem, hJtop⟩ := Barcode.infiniteCount_pos_iff.mp hposR
      exact BarcodeInterval.diagCost_of_death_eq_top hJtop ▸ M.diagCost_right_le_cost hJmem

/-- Finiteness characterization of `bottleneckDist B B' < ⊤`. -/
theorem bottleneckDist_lt_top_iff {B B' : Barcode} :
    bottleneckDist B B' < ⊤ ↔ B.infiniteCount = B'.infiniteCount :=
  ⟨fun hlt ↦ by by_contra hne; exact hlt.ne (bottleneckDist_eq_top_of_infiniteCount_ne hne),
    bottleneckDist_lt_top_of_infiniteCount_eq⟩

/-- Characterization of `bottleneckDist B B' = ⊤`. -/
theorem bottleneckDist_eq_top_iff {B B' : Barcode} :
    bottleneckDist B B' = ⊤ ↔ B.infiniteCount ≠ B'.infiniteCount :=
  ⟨fun htop heq ↦ (bottleneckDist_lt_top_of_infiniteCount_eq heq).ne htop,
    bottleneckDist_eq_top_of_infiniteCount_ne⟩

/-- Real-valued bottleneck distance `(bottleneckDist B B').toReal` (returning `0` when
`bottleneckDist B B' = ⊤`, i.e., when infinite-bar multiplicities differ). -/
noncomputable def bottleneckRealDist (B B' : Barcode) : ℝ := (bottleneckDist B B').toReal

lemma bottleneckRealDist_def (B B' : Barcode) :
    bottleneckRealDist B B' = (bottleneckDist B B').toReal := rfl

lemma bottleneckRealDist_nonneg (B B' : Barcode) : 0 ≤ bottleneckRealDist B B' :=
  ENNReal.toReal_nonneg

/-- Exact `ENNReal.ofReal` recovery of `bottleneckDist` from `bottleneckRealDist` when `B` and
`B'` have equal infinite-bar counts. -/
theorem ofReal_bottleneckRealDist {B B' : Barcode} (h : B.infiniteCount = B'.infiniteCount) :
    ENNReal.ofReal (bottleneckRealDist B B') = bottleneckDist B B' :=
  ENNReal.ofReal_toReal (bottleneckDist_lt_top_of_infiniteCount_eq h).ne

@[simp, grind =] theorem bottleneckRealDist_self (B : Barcode) : bottleneckRealDist B B = 0 := by
  simp [bottleneckRealDist_def]

/-- Symmetry of `bottleneckRealDist`. -/
theorem bottleneckRealDist_comm (B B' : Barcode) :
    bottleneckRealDist B B' = bottleneckRealDist B' B := by
  rw [bottleneckRealDist_def, bottleneckRealDist_def, bottleneckDist_comm]

/-- Triangle inequality for `bottleneckRealDist` when pairwise infinite-bar counts agree. -/
theorem bottleneckRealDist_triangle {B₁ B₂ B₃ : Barcode}
    (h₁₂ : B₁.infiniteCount = B₂.infiniteCount) (h₂₃ : B₂.infiniteCount = B₃.infiniteCount) :
    bottleneckRealDist B₁ B₃ ≤ bottleneckRealDist B₁ B₂ + bottleneckRealDist B₂ B₃ := by
  have h12 := (bottleneckDist_lt_top_of_infiniteCount_eq h₁₂).ne
  have h23 := (bottleneckDist_lt_top_of_infiniteCount_eq h₂₃).ne
  rw [bottleneckRealDist_def, bottleneckRealDist_def, bottleneckRealDist_def,
    ← ENNReal.toReal_add h12 h23]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h12, h23⟩) (bottleneckDist_triangle B₁ B₂ B₃)

end BottleneckDistance

/-! ### Mendelsohn–Dulmage theorem for finite matchings and barcodes -/

section MendelsohnDulmage

private lemma exists_fixed_point_of_monotone_finset {ι : Type*} [Finite ι]
    (F : Finset ι → Finset ι) (hF : Monotone F) : ∃ A : Finset ι, F A = A := by
  have : Fintype ι := Fintype.ofFinite _
  let a : ℕ → Finset ι := fun k ↦ F^[k] ∅
  have ha_mono : ∀ k, a k ⊆ a (k + 1) := fun k ↦ by
    induction k with | zero => exact Finset.empty_subset _ | succ k ih =>
      simpa [a, Function.iterate_succ_apply'] using hF ih
  by_contra hnone; push Not at hnone
  have hlt : ∀ k : ℕ, k ≤ Fintype.card ι + 1 → k ≤ (a k).card := fun k hk ↦ by
    induction k with | zero => exact Nat.zero_le _ | succ k ih =>
      have hne : a k ≠ a (k + 1) := fun heq ↦
        hnone (a k) (by simpa [a, Function.iterate_succ_apply'] using heq.symm)
      exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hk)).trans_lt
        (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ha_mono k, hne⟩)))
  have hcontra := hlt (Fintype.card ι + 1) le_rfl
  have hle := Finset.card_le_univ (a (Fintype.card ι + 1)); omega

/-- Finite Mendelsohn–Dulmage covering theorem: given injections $f : S_1 \to \iota_2$ and
$g : S_2 \to \iota_1$ on finite types whose graphs lie in a relation $R$, there exists a single
partial equivalence $m : \iota_1 \simeq. \iota_2$ whose graph lies in $R$ and whose domain and
codomain cover $S_1$ and $S_2$. -/
theorem exists_pequiv_covering_of_two_injections {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (S₁ : Finset ι₁) (S₂ : Finset ι₂) (R : ι₁ → ι₂ → Prop)
    (f : S₁ → ι₂) (hf : Function.Injective f) (hfR : ∀ x : S₁, R x.val (f x))
    (g : S₂ → ι₁) (hg : Function.Injective g) (hgR : ∀ y : S₂, R (g y) y.val) :
    ∃ m : ι₁ ≃. ι₂, (∀ i j, m i = some j → R i j) ∧
      (∀ i ∈ S₁, (m i).isSome) ∧ (∀ j ∈ S₂, (m.symm j).isSome) := by
  classical
  have : Fintype ι₁ := Fintype.ofFinite _; have : Fintype ι₂ := Fintype.ofFinite _
  let fImg (A : Finset ι₁) := Finset.univ.filter fun j ↦ ∃ x : S₁, x.val ∈ A ∧ f x = j
  let gImg (B : Finset ι₂) := Finset.univ.filter fun i ↦ ∃ y : S₂, y.val ∈ B ∧ g y = i
  let F (A : Finset ι₁) : Finset ι₁ := S₁ \ gImg (S₂ \ fImg A)
  have hF_mono : Monotone F := fun A₁ A₂ hA₁₂ ↦
    Finset.sdiff_subset_sdiff Finset.Subset.rfl fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢; rcases hi.2 with ⟨y, hy, hgy⟩; rw [Finset.mem_sdiff] at hy
      refine ⟨Finset.mem_univ i, y, Finset.mem_sdiff.mpr ⟨hy.1, fun h1 ↦ hy.2 ?_⟩, hgy⟩
      rcases (Finset.mem_filter.mp h1).2 with ⟨x, hx, hfx⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hA₁₂ hx, hfx⟩
  obtain ⟨A, hA⟩ := exists_fixed_point_of_monotone_finset F hF_mono
  let B : Finset ι₂ := S₂ \ fImg A
  have hA_eq : A = S₁ \ gImg B := hA.symm
  have hA_sub : A ⊆ S₁ := hA_eq ▸ Finset.sdiff_subset
  have hB_sub : B ⊆ S₂ := Finset.sdiff_subset
  let toFun : ι₁ → Option ι₂ := fun i ↦ if hi : i ∈ A then some (f ⟨i, hA_sub hi⟩)
    else if hiB : ∃ y : S₂, y.val ∈ B ∧ g y = i then some (Classical.choose hiB).val else none
  let invFun : ι₂ → Option ι₁ := fun j ↦
    if hjA : ∃ x : S₁, x.val ∈ A ∧ f x = j then some (Classical.choose hjA).val
    else if hjB : j ∈ B then some (g ⟨j, hB_sub hjB⟩) else none
  have hinv : ∀ i j, invFun j = some i ↔ toFun i = some j := by
    intro i j; constructor <;> intro h
    · dsimp only [invFun] at h; split_ifs at h with hjA hjB <;> simp only [Option.some.injEq] at h
      · have hiA : i ∈ A := h ▸ (Classical.choose_spec hjA).1
        dsimp only [toFun]; rw [dite_eq_left hiA, show (⟨i, hA_sub hiA⟩ : S₁) =
          Classical.choose hjA from Subtype.ext h.symm, (Classical.choose_spec hjA).2]
      · have hiB : ∃ y : S₂, y.val ∈ B ∧ g y = i := ⟨⟨j, hB_sub hjB⟩, hjB, h⟩
        have hiA : i ∉ A := fun hiA' ↦ (Finset.mem_sdiff.mp (hA_eq ▸ hiA')).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiB⟩)
        dsimp only [toFun]; rw [dite_eq_right hiA, dite_eq_left hiB]
        exact congrArg (fun y : S₂ ↦ some y.val) (hg ((Classical.choose_spec hiB).2.trans h.symm))
    · dsimp only [toFun] at h; split_ifs at h with hiA hiB <;> simp only [Option.some.injEq] at h
      · have hjA : ∃ x : S₁, x.val ∈ A ∧ f x = j := ⟨⟨i, hA_sub hiA⟩, hiA, h⟩
        dsimp only [invFun]; rw [dite_eq_left hjA]
        exact congrArg (fun x : S₁ ↦ some x.val) (hf ((Classical.choose_spec hjA).2.trans h.symm))
      · have hjB : j ∈ B := h ▸ (Classical.choose_spec hiB).1
        have hnotA : ¬ ∃ x : S₁, x.val ∈ A ∧ f x = j := fun hx ↦ (Finset.mem_sdiff.mp hjB).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx⟩)
        dsimp only [invFun]
        rw [dite_eq_right hnotA, dite_eq_left hjB, show (⟨j, hB_sub hjB⟩ : S₂) =
          Classical.choose hiB from Subtype.ext h.symm, (Classical.choose_spec hiB).2]
  refine ⟨⟨toFun, invFun, hinv⟩, fun i j hij ↦ ?_, fun i hiS₁ ↦ ?_, fun j hjS₂ ↦ ?_⟩
  · change toFun i = some j at hij; dsimp only [toFun] at hij; split_ifs at hij with hiA hiB
    · exact (Option.some.inj hij) ▸ hfR ⟨i, hA_sub hiA⟩
    · rw [← (Classical.choose_spec hiB).2, ← Option.some.inj hij]; exact hgR (Classical.choose hiB)
  · change (toFun i).isSome; dsimp only [toFun]; by_cases hiA : i ∈ A
    · rw [dite_eq_left hiA]; rfl
    · have hig : i ∈ gImg B := by
        by_contra hn; exact hiA (hA_eq ▸ Finset.mem_sdiff.mpr ⟨hiS₁, hn⟩)
      rw [dite_eq_right hiA, dite_eq_left (Finset.mem_filter.mp hig).2]; rfl
  · change (invFun j).isSome; dsimp only [invFun]
    by_cases hjA : ∃ x : S₁, x.val ∈ A ∧ f x = j
    · rw [dite_eq_left hjA]; rfl
    · have hjB : j ∈ B := Finset.mem_sdiff.mpr ⟨hjS₂, fun hjf ↦ hjA (Finset.mem_filter.mp hjf).2⟩
      rw [dite_eq_right hjA, dite_eq_left hjB]; rfl

private lemma filterMap_le_map {α β : Type*} (s : Multiset α) (f : α → Option β) (g : α → β)
    (h : ∀ a b, f a = some b → b = g a) : s.filterMap f ≤ s.map g := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.filterMap_cons, Multiset.map_cons]
    cases hfa : f a with
    | none => simpa using ih.trans (Multiset.le_cons_self _ _)
    | some b =>
      simp only [Option.map_some, Option.getD_some, Multiset.singleton_add]
      exact (h a b hfa) ▸ Multiset.cons_le_cons (g a) ih

private lemma nodup_filterMap_of_inj {α β : Type*} {s : Multiset α} (hs : s.Nodup)
    {f : α → Option β} (hf : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (s.filterMap f).Nodup := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.nodup_cons] at hs; rw [Multiset.filterMap_cons]
    cases hfa : f a with
    | none => simpa using ih hs.2
    | some b =>
      simp only [Option.map_some, Option.getD_some, Multiset.singleton_add, Multiset.nodup_cons,
        Multiset.mem_filterMap]
      exact ⟨fun ⟨a', ha', hfa'⟩ ↦ hs.1 ((hf a' a b hfa' hfa) ▸ ha'), ih hs.2⟩

/-- Partial matching between indexed barcodes `Finset.univ.val.map b₁` and
`Finset.univ.val.map b₂` induced by a partial equivalence `m : ι₁ ≃. ι₂`. -/
noncomputable def PartialMatching.ofPEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : ι₁ → BarcodeInterval) (b₂ : ι₂ → BarcodeInterval) (m : ι₁ ≃. ι₂) :
    PartialMatching (Finset.univ.val.map b₁) (Finset.univ.val.map b₂) where
  pairs := Finset.univ.val.filterMap fun i : ι₁ ↦ (m i).map fun j : ι₂ ↦ (b₁ i, b₂ j)
  fst_le := by
    rw [Multiset.map_filterMap]; refine filterMap_le_map _ _ b₁ fun i x hx ↦ ?_
    simp only [Option.map_map, Function.comp_def, Option.map_eq_some_iff] at hx
    rcases hx with ⟨j, _, rfl⟩; rfl
  snd_le := by
    classical
    rw [Multiset.map_filterMap]
    have hmap : (Finset.univ.val.filterMap fun i : ι₁ ↦
        ((m i).map fun j : ι₂ ↦ (b₁ i, b₂ j)).map Prod.snd) =
        (Finset.univ.val.filterMap fun i : ι₁ ↦ m i).map b₂ := by
      rw [Multiset.map_filterMap]; congr 1; ext i; cases m i <;> rfl
    rw [hmap]; refine Multiset.map_le_map (Multiset.le_iff_count.mpr fun j ↦ ?_)
    have hnodup : (Finset.univ.val.filterMap fun i : ι₁ ↦ m i).Nodup :=
      nodup_filterMap_of_inj (Finset.univ : Finset ι₁).nodup fun _ _ _ h₁ h₂ ↦ m.inj h₁ h₂
    exact (Multiset.nodup_iff_count_le_one.mp hnodup j).trans (by simp)

private lemma mem_pairs_ofPEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : ι₁ → BarcodeInterval) (b₂ : ι₂ → BarcodeInterval) (m : ι₁ ≃. ι₂)
    {p : BarcodeInterval × BarcodeInterval} : p ∈ (PartialMatching.ofPEquiv b₁ b₂ m).pairs ↔
      ∃ i : ι₁, ∃ j : ι₂, m i = some j ∧ (b₁ i, b₂ j) = p := by
  rw [PartialMatching.ofPEquiv, Multiset.mem_filterMap]
  exact ⟨fun ⟨i, _, hi⟩ ↦ let ⟨j, hij, h⟩ := Option.map_eq_some_iff.mp hi; ⟨i, j, hij, h⟩,
    fun ⟨i, j, hij, h⟩ ↦ ⟨i, Finset.mem_univ i, by simp [hij, h]⟩⟩

private lemma pairs_map_fst_ofPEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : ι₁ → BarcodeInterval) (b₂ : ι₂ → BarcodeInterval) (m : ι₁ ≃. ι₂) :
    (PartialMatching.ofPEquiv b₁ b₂ m).pairs.map Prod.fst =
      (Finset.univ.filter fun i : ι₁ ↦ (m i).isSome).val.map b₁ := by
  classical
  rw [PartialMatching.ofPEquiv, Multiset.map_filterMap, Finset.filter_val,
    Multiset.map_filter_eq_filterMap]
  congr 1; ext i; cases m i <;> simp

private lemma pairs_map_snd_ofPEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : ι₁ → BarcodeInterval) (b₂ : ι₂ → BarcodeInterval) (m : ι₁ ≃. ι₂) :
    (PartialMatching.ofPEquiv b₁ b₂ m).pairs.map Prod.snd =
      (Finset.univ.filter fun j : ι₂ ↦ (m.symm j).isSome).val.map b₂ := by
  classical
  have h1 : (PartialMatching.ofPEquiv b₁ b₂ m).pairs.map Prod.snd =
      (Finset.univ.val.filterMap fun i : ι₁ ↦ m i).map b₂ := by
    rw [PartialMatching.ofPEquiv, Multiset.map_filterMap, Multiset.map_filterMap]
    congr 1; ext i; cases m i <;> rfl
  have hnodup₁ := nodup_filterMap_of_inj (Finset.univ : Finset ι₁).nodup
    fun _ _ _ h₁ h₂ ↦ m.inj h₁ h₂
  have heq : (Finset.univ.val.filterMap fun i : ι₁ ↦ m i) =
      (Finset.univ.filter fun j : ι₂ ↦ (m.symm j).isSome).val := by
    rw [Multiset.Nodup.ext hnodup₁ (Finset.univ.filter _).nodup]; intro j
    rw [Multiset.mem_filterMap, Finset.mem_val, Finset.mem_filter]
    exact ⟨fun ⟨i, _, hij⟩ ↦ ⟨Finset.mem_univ j, by rw [(m.eq_some_iff).mpr hij]; rfl⟩,
      fun ⟨_, hj⟩ ↦ let ⟨i, hi⟩ := Option.isSome_iff_exists.mp hj
        ⟨i, Finset.mem_univ i, (m.eq_some_iff).mp hi⟩⟩
  rw [h1, heq]

private lemma filter_univ_tsub_isSome {ι α : Type*} [Fintype ι] [DecidableEq BarcodeInterval]
    (b : ι → BarcodeInterval) (φ : ι → Option α) :
    Finset.univ.val.map b - (Finset.univ.filter fun i : ι ↦ (φ i).isSome).val.map b =
      (Finset.univ.filter fun i : ι ↦ φ i = none).val.map b := by
  classical
  have hpart : (Finset.univ.filter fun i : ι ↦ (φ i).isSome).val +
      (Finset.univ.filter fun i : ι ↦ φ i = none).val = Finset.univ.val := by
    ext i; simp only [Multiset.count_add, Finset.filter_val, Multiset.count_filter]
    cases φ i <;> simp
  rw [show Finset.univ.val.map b = ((Finset.univ.filter fun i : ι ↦ (φ i).isSome).val +
      (Finset.univ.filter fun i : ι ↦ φ i = none).val).map b from
      congrArg (Multiset.map b) hpart.symm, Multiset.map_add]
  exact _root_.add_tsub_cancel_left _ _

/-- Barcode Mendelsohn–Dulmage corollary for `B₁ B₂ : Barcode`: given injections matching a
chosen finite subcollection `S₁` of `B₁` into `B₂` and a chosen finite subcollection `S₂` of
`B₂` into `B₁` along `R`, there exists a partial matching `M : PartialMatching B₁ B₂` respecting `R`
and covering both `S₁` and `S₂`. -/
theorem exists_partialMatching_of_two_injections {B₁ B₂ : Barcode}
    (S₁ : Finset (@Multiset.ToType BarcodeInterval (Classical.decEq _) B₁))
    (S₂ : Finset (@Multiset.ToType BarcodeInterval (Classical.decEq _) B₂))
    (R : BarcodeInterval → BarcodeInterval → Prop)
    (f : S₁ → @Multiset.ToType BarcodeInterval (Classical.decEq _) B₂)
    (hf : Function.Injective f) (hfR : ∀ x : S₁, R x.val.1 (f x).1)
    (g : S₂ → @Multiset.ToType BarcodeInterval (Classical.decEq _) B₁)
    (hg : Function.Injective g) (hgR : ∀ y : S₂, R (g y).1 y.val.1) :
    ∃ M : PartialMatching B₁ B₂, (∀ p ∈ M.pairs, R p.1 p.2) ∧
      S₁.val.map Sigma.fst ≤ M.pairs.map Prod.fst ∧
      S₂.val.map Sigma.fst ≤ M.pairs.map Prod.snd ∧
      (∀ I ∈ M.unmatchedLeft,
        ∃ x : @Multiset.ToType BarcodeInterval (Classical.decEq _) B₁, x ∉ S₁ ∧ x.1 = I) ∧
      (∀ J ∈ M.unmatchedRight,
        ∃ y : @Multiset.ToType BarcodeInterval (Classical.decEq _) B₂, y ∉ S₂ ∧ y.1 = J) := by
  classical
  let b₁ : @Multiset.ToType BarcodeInterval (Classical.decEq _) B₁ → BarcodeInterval := Sigma.fst
  let b₂ : @Multiset.ToType BarcodeInterval (Classical.decEq _) B₂ → BarcodeInterval := Sigma.fst
  obtain ⟨m, hmR, hm₁, hm₂⟩ := exists_pequiv_covering_of_two_injections
    S₁ S₂ (fun i j ↦ R (b₁ i) (b₂ j)) f hf hfR g hg hgR
  let M₀ := PartialMatching.ofPEquiv b₁ b₂ m
  have hB₁ : Finset.univ.val.map b₁ = B₁ := Multiset.map_univ_coe B₁
  have hB₂ : Finset.univ.val.map b₂ = B₂ := Multiset.map_univ_coe B₂
  let M : PartialMatching B₁ B₂ := ⟨M₀.pairs, M₀.fst_le.trans_eq hB₁, M₀.snd_le.trans_eq hB₂⟩
  have hunmL : M.unmatchedLeft =
      (Finset.univ.filter fun i : @Multiset.ToType BarcodeInterval (Classical.decEq _) B₁ ↦
        m i = none).val.map b₁ := by
    rw [PartialMatching.unmatchedLeft_def]
    exact (congrArg (· - M₀.pairs.map Prod.fst) hB₁.symm).trans
      (by rw [pairs_map_fst_ofPEquiv, filter_univ_tsub_isSome])
  have hunmR : M.unmatchedRight =
      (Finset.univ.filter fun j : @Multiset.ToType BarcodeInterval (Classical.decEq _) B₂ ↦
        m.symm j = none).val.map b₂ := by
    rw [PartialMatching.unmatchedRight_def]
    exact (congrArg (· - M₀.pairs.map Prod.snd) hB₂.symm).trans
      (by rw [pairs_map_snd_ofPEquiv, filter_univ_tsub_isSome])
  refine ⟨M, fun p hp ↦ ?_, ?_, ?_, fun I hI ↦ ?_, fun J hJ ↦ ?_⟩
  · rcases (mem_pairs_ofPEquiv b₁ b₂ m).mp hp with ⟨i, j, hij, rfl⟩; exact hmR i j hij
  · change M₀.pairs.map Prod.fst ≥ _; rw [pairs_map_fst_ofPEquiv]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm₁ i hi⟩)
  · change M₀.pairs.map Prod.snd ≥ _; rw [pairs_map_snd_ofPEquiv]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hm₂ j hj⟩)
  · rw [hunmL, Multiset.mem_map] at hI; rcases hI with ⟨i, hi, rfl⟩
    exact ⟨i, fun hiS ↦ by simpa [(Finset.mem_filter.mp hi).2] using hm₁ i hiS, rfl⟩
  · rw [hunmR, Multiset.mem_map] at hJ; rcases hJ with ⟨j, hj, rfl⟩
    exact ⟨j, fun hjS ↦ by simpa [(Finset.mem_filter.mp hj).2] using hm₂ j hjS, rfl⟩

/-- Bottleneck-distance upper bound via Mendelsohn–Dulmage: two-sided threshold-`r` injections on
`S₁ ⊆ B₁` and `S₂ ⊆ B₂` together with diagonal bounds `≤ r` on uncovered bars imply
`bottleneckDist B₁ B₂ ≤ r`. -/
theorem bottleneckDist_le_of_two_injections {B₁ B₂ : Barcode}
    (S₁ : Finset (@Multiset.ToType BarcodeInterval (Classical.decEq _) B₁))
    (S₂ : Finset (@Multiset.ToType BarcodeInterval (Classical.decEq _) B₂))
    (r : ℝ≥0∞)
    (f : S₁ → @Multiset.ToType BarcodeInterval (Classical.decEq _) B₂)
    (hf : Function.Injective f) (hfR : ∀ x : S₁, intervalDist x.val.1 (f x).1 ≤ r)
    (g : S₂ → @Multiset.ToType BarcodeInterval (Classical.decEq _) B₁)
    (hg : Function.Injective g) (hgR : ∀ y : S₂, intervalDist (g y).1 y.val.1 ≤ r)
    (hL : ∀ x : @Multiset.ToType BarcodeInterval (Classical.decEq _) B₁,
      x ∉ S₁ → x.1.diagCost ≤ r)
    (hR : ∀ y : @Multiset.ToType BarcodeInterval (Classical.decEq _) B₂,
      y ∉ S₂ → y.1.diagCost ≤ r) :
    bottleneckDist B₁ B₂ ≤ r := by
  obtain ⟨M, hMR, _, _, hML, hMR'⟩ := exists_partialMatching_of_two_injections S₁ S₂
    (fun I J ↦ intervalDist I J ≤ r) f hf hfR g hg hgR
  refine (bottleneckDist_le_cost M).trans ((M.cost_le_iff r).mpr ⟨hMR, ?_, ?_⟩)
  · intro I hI; obtain ⟨x, hx, rfl⟩ := hML I hI; exact hL x hx
  · intro J hJ; obtain ⟨y, hy, rfl⟩ := hMR' J hJ; exact hR y hy

end MendelsohnDulmage

/-! ### Concrete benchmark witnesses -/

section Benchmarks

/-- Concrete 2-bar vs 1-bar benchmark: `bottleneckDist {[0, ∞), [1, 2)} {[0, ∞)} = 1 / 2`. -/
theorem bottleneckDist_benchmark_one_bar_dropped :
    let I₀ := BarcodeInterval.ofInfinite 0
    let I₁₂ := BarcodeInterval.ofFinite 1 2 (by norm_num)
    bottleneckDist ({I₀, I₁₂} : Barcode) ({I₀} : Barcode) = ENNReal.ofReal (1 / 2) := by
  classical
  intro I₀ I₁₂; let B₁ : Barcode := {I₀, I₁₂}; let B₂ : Barcode := {I₀}
  refine le_antisymm ?_ ((le_bottleneckDist_iff B₁ B₂ _).mpr fun M ↦ ?_)
  · let M : PartialMatching B₁ B₂ := ⟨{(I₀, I₀)}, by simp [B₁], by simp [B₂]⟩
    have hsub : B₁ = {I₀} + {I₁₂} := by simp [B₁, Multiset.insert_eq_cons]
    have hfst : M.pairs.map Prod.fst = {I₀} := by simp [M]
    have hsnd : M.pairs.map Prod.snd = {I₀} := by simp [M]
    refine (bottleneckDist_le_cost M).trans ((M.cost_le_iff _).mpr ⟨?_, ?_, ?_⟩)
    · intro p hp; simp only [M, Multiset.mem_singleton] at hp; subst hp; simp
    · intro I hI; rw [PartialMatching.unmatchedLeft_def, hfst, hsub, add_tsub_cancel_left] at hI
      rw [Multiset.mem_singleton.mp hI,
        BarcodeInterval.diagCost_of_death_eq_coe (BarcodeInterval.ofFinite_death _ _ _)]; norm_num
    · intro J hJ; rw [PartialMatching.unmatchedRight_def, hsnd] at hJ; simp [B₂] at hJ
  · rcases Multiset.mem_add.mp (M.fst_add_unmatchedLeft.symm ▸ (by simp [B₁] : I₁₂ ∈ B₁))
      with hmatch | hunm
    · rcases Multiset.mem_map.mp hmatch with ⟨⟨I, J⟩, hp, hEq⟩; dsimp at hEq; subst hEq
      have hJ : J = I₀ := by
        simpa [B₂] using Multiset.mem_of_le M.snd_le (Multiset.mem_map.mpr ⟨(I₁₂, J), hp, rfl⟩)
      subst hJ
      have htop : intervalDist I₁₂ I₀ = ⊤ := intervalDist_coe_top
        (BarcodeInterval.ofFinite_death _ _ _) (BarcodeInterval.ofInfinite_death _)
      exact le_top.trans (htop ▸ M.intervalDist_le_cost hp)
    · have hdiag : I₁₂.diagCost = ENNReal.ofReal (1 / 2) := by
        rw [BarcodeInterval.diagCost_of_death_eq_coe (BarcodeInterval.ofFinite_death _ _ _)]
        norm_num
      exact hdiag ▸ M.diagCost_left_le_cost hunm

/-- Concrete real-valued 2-bar vs 1-bar benchmark:
`0 < bottleneckRealDist {[0, ∞), [1, 2)} {[0, ∞)} = 1 / 2` and finite `bottleneckDist < ⊤`. -/
theorem bottleneckRealDist_benchmark_one_bar_dropped :
    let I₀ := BarcodeInterval.ofInfinite 0
    let I₁₂ := BarcodeInterval.ofFinite 1 2 (by norm_num)
    bottleneckRealDist ({I₀, I₁₂} : Barcode) ({I₀} : Barcode) = 1 / 2 ∧
      0 < bottleneckRealDist ({I₀, I₁₂} : Barcode) ({I₀} : Barcode) ∧
      bottleneckDist ({I₀, I₁₂} : Barcode) ({I₀} : Barcode) < ⊤ := by
  intro I₀ I₁₂; have hdist := bottleneckDist_benchmark_one_bar_dropped
  have hreal : bottleneckRealDist ({I₀, I₁₂} : Barcode) ({I₀} : Barcode) = 1 / 2 := by
    rw [bottleneckRealDist_def, hdist, ENNReal.toReal_ofReal (by norm_num)]
  exact ⟨hreal, by linarith, hdist ▸ ENNReal.ofReal_lt_top⟩

/-- Concrete 2-bar shifted benchmark: `bottleneckDist {[0, ∞), [1, 2)} {[0, ∞), [1, 3)} = 1`. -/
theorem bottleneckDist_benchmark_two_bars_shifted :
    let I₀ := BarcodeInterval.ofInfinite 0
    let I₁₂ := BarcodeInterval.ofFinite 1 2 (by norm_num)
    let I₁₃ := BarcodeInterval.ofFinite 1 3 (by norm_num)
    bottleneckDist ({I₀, I₁₂} : Barcode) ({I₀, I₁₃} : Barcode) = 1 := by
  classical
  intro I₀ I₁₂ I₁₃; let B₁ : Barcode := {I₀, I₁₂}; let B₂ : Barcode := {I₀, I₁₃}
  refine le_antisymm ?_ ((le_bottleneckDist_iff B₁ B₂ 1).mpr fun M ↦ ?_)
  · let M : PartialMatching B₁ B₂ := ⟨{(I₀, I₀), (I₁₂, I₁₃)},
      by simp [B₁, Multiset.insert_eq_cons], by simp [B₂, Multiset.insert_eq_cons]⟩
    have hfst : M.pairs.map Prod.fst = B₁ := by simp [B₁, M, Multiset.insert_eq_cons]
    have hsnd : M.pairs.map Prod.snd = B₂ := by simp [B₂, M, Multiset.insert_eq_cons]
    refine (bottleneckDist_le_cost M).trans ((M.cost_le_iff 1).mpr ⟨?_, ?_, ?_⟩)
    · intro p hp
      simp only [M, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp
      · rw [intervalDist_coe_coe (BarcodeInterval.ofFinite_death _ _ _)
          (BarcodeInterval.ofFinite_death _ _ _)]; norm_num
    · intro I hI; rw [PartialMatching.unmatchedLeft_def, hfst] at hI
      exact False.elim (lt_irrefl _ (Multiset.mem_sub.mp hI))
    · intro J hJ; rw [PartialMatching.unmatchedRight_def, hsnd] at hJ
      exact False.elim (lt_irrefl _ (Multiset.mem_sub.mp hJ))
  · rcases Multiset.mem_add.mp (M.snd_add_unmatchedRight.symm ▸
        (by simp [B₂, Multiset.insert_eq_cons] : I₁₃ ∈ B₂)) with hmatch | hunm
    · rcases Multiset.mem_map.mp hmatch with ⟨⟨I, J⟩, hp, hEq⟩; dsimp at hEq; subst hEq
      have hI : I = I₀ ∨ I = I₁₂ := by
        simpa [B₁, Multiset.insert_eq_cons] using
          Multiset.mem_of_le M.fst_le (Multiset.mem_map.mpr ⟨(I, I₁₃), hp, rfl⟩)
      rcases hI with rfl | rfl
      · have htop : intervalDist I₀ I₁₃ = ⊤ := intervalDist_top_coe
          (BarcodeInterval.ofInfinite_death _) (BarcodeInterval.ofFinite_death _ _ _)
        exact le_top.trans (htop ▸ M.intervalDist_le_cost hp)
      · have h1 : intervalDist I₁₂ I₁₃ = 1 := by
          rw [intervalDist_coe_coe (BarcodeInterval.ofFinite_death _ _ _)
            (BarcodeInterval.ofFinite_death _ _ _)]; norm_num
        exact h1 ▸ M.intervalDist_le_cost hp
    · have hdiag : I₁₃.diagCost = 1 := by
        rw [BarcodeInterval.diagCost_of_death_eq_coe (BarcodeInterval.ofFinite_death _ _ _)]
        norm_num
      exact hdiag ▸ M.diagCost_right_le_cost hunm

/-- Concrete real-valued 2-bar shifted benchmark:
`0 < bottleneckRealDist {[0, ∞), [1, 2)} {[0, ∞), [1, 3)} = 1` and finite `bottleneckDist < ⊤`. -/
theorem bottleneckRealDist_benchmark_two_bars_shifted :
    let I₀ := BarcodeInterval.ofInfinite 0
    let I₁₂ := BarcodeInterval.ofFinite 1 2 (by norm_num)
    let I₁₃ := BarcodeInterval.ofFinite 1 3 (by norm_num)
    bottleneckRealDist ({I₀, I₁₂} : Barcode) ({I₀, I₁₃} : Barcode) = 1 ∧
      0 < bottleneckRealDist ({I₀, I₁₂} : Barcode) ({I₀, I₁₃} : Barcode) ∧
      bottleneckDist ({I₀, I₁₂} : Barcode) ({I₀, I₁₃} : Barcode) < ⊤ := by
  intro I₀ I₁₂ I₁₃; have hdist := bottleneckDist_benchmark_two_bars_shifted
  have hreal : bottleneckRealDist ({I₀, I₁₂} : Barcode) ({I₀, I₁₃} : Barcode) = 1 := by
    rw [bottleneckRealDist_def, hdist, ENNReal.toReal_one]
  exact ⟨hreal, by linarith, hdist ▸ ENNReal.one_lt_top⟩

/-- Concrete infinite-count mismatch witness: `{[0, ∞), [1, 2)}` and `{[1, 2)}` have infinite
bottleneck distance `⊤`. -/
theorem bottleneckDist_benchmark_infiniteCount_ne :
    let I₀ := BarcodeInterval.ofInfinite 0
    let I₁₂ := BarcodeInterval.ofFinite 1 2 (by norm_num)
    bottleneckDist ({I₀, I₁₂} : Barcode) ({I₁₂} : Barcode) = ⊤ := by
  intro I₀ I₁₂; apply bottleneckDist_eq_top_of_infiniteCount_ne; simp [I₀, I₁₂]

end Benchmarks

end ExtendedPersistence

end AlgebraicTopology
