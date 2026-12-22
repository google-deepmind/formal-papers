module

public import TauCeti.Combinatorics.Young.HookLength.BetaNumbers
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.Partitions

import TauCeti.Data.Fin.StrictAnti

/-!
# First-Column Beta-Sets, Finite-Set Inversions, and Hook-Length Divisibility

This module develops the combinatorics of first-column hook $\beta$-sets of Young diagrams and
integer partitions, finite-set inversion statistics and $d$-quotient bounds, $M$-padded $\beta$-sets
and column gaps, and the unconditional and coprime-weighted hook-length divisibility bounds:

1. **First-column hook $\beta$-sets and bijective reconstruction**: `YoungDiagram.firstColHook`,
   `YoungDiagram.betaSet`, and `Nat.Partition.betaSet` package the first-column hook lengths of a
   Young diagram or integer partition, bridging directly to `YoungDiagram.betaNumber` at
   $r = \mu'_0$. Using the decreasing enumeration `YoungDiagram.betaDescElem`, the reconstruction
   map `YoungDiagram.ofBetaSet` furnishes the canonical equivalence `YoungDiagram.equivBetaSet`
   between Young diagrams and finite sets of positive natural numbers, together with the size
   identity $|\mu| + \binom{|\beta(\mu)|}{2} = \sum_{h \in \beta(\mu)} h$ and the James–Kerber
   abacus characterization of hook lengths (`YoungDiagram.exists_mem_hookLength_eq_iff_betaSet`).
2. **Finite-set inversions and $d$-core quotient bounds**: `Finset.invCount`, the $d$-core model
   set `Finset.coreSet`, and the residue quotient set `Finset.quotSet` satisfy the inversion-sum
   identity `Finset.invCount_add_choose_two` and the $d$-quotient bounds
   `Finset.mul_sum_invCount_quotSet_le` and `Finset.sum_card_range_div_sdiff_quotSet_le`.
3. **$M$-padded $\beta$-sets, column gaps, and hook-length divisibility**:
   `YoungDiagram.paddedBetaSet` and `YoungDiagram.gapOfCol` relate cell hook lengths to gaps in the
   $M$-padded $\beta$-set (`YoungDiagram.invCount_paddedBetaSet`), yielding the hook-divisibility
   bounds `YoungDiagram.card_filter_dvd_hookLength_le`,
   `YoungDiagram.card_filter_dvd_hookLength_mul_le`, `Nat.Partition.card_filter_dvd_hookLength_le`,
   and `Nat.Partition.card_filter_dvd_hookLength_mul_le`.

## Main declarations

- `YoungDiagram.firstColHook`, `YoungDiagram.betaSet`, `Nat.Partition.betaSet`,
  `YoungDiagram.betaDescElem`, `YoungDiagram.ofBetaSet`, `YoungDiagram.equivBetaSet`:
  first-column hook lengths, $\beta$-sets, diagram reconstruction, and canonical equivalence with
  finite subsets of $\mathbb{N}_{>0}$.
- `YoungDiagram.card_add_choose_two_betaSet`,
  `YoungDiagram.card_eq_sum_betaSet_sub_choose_two`, `YoungDiagram.card_ofBetaSet`: size identities
  for $\beta$-sets.
- `YoungDiagram.firstColHook_sub_hookLength_notMem_betaSet`,
  `YoungDiagram.exists_lt_rowLen_hookLength_eq_of_sub_notMem_betaSet`,
  `YoungDiagram.exists_mem_hookLength_eq_iff_betaSet`: James–Kerber abacus characterization of hook
  lengths.
- `Finset.invCount`, `Finset.coreSet`, `Finset.quotSet`, `Finset.invCount_add_choose_two`,
  `Finset.mul_sum_invCount_quotSet_le`, `Finset.sum_card_range_div_sdiff_quotSet_le`: finite-set
  inversion count, $d$-core model sets, residue quotient sets, and $d$-quotient inversion bounds.
- `YoungDiagram.paddedBetaSet`, `YoungDiagram.gapOfCol`, `YoungDiagram.invCount_paddedBetaSet`,
  `YoungDiagram.card_filter_dvd_hookLength_le`, `YoungDiagram.card_filter_dvd_hookLength_mul_le`,
  `Nat.Partition.card_filter_dvd_hookLength_le`,
  `Nat.Partition.card_filter_dvd_hookLength_mul_le`: $M$-padded $\beta$-sets, column gaps, and
  hook-length divisibility bounds on Young diagrams and integer partitions.
-/

@[expose] public section

open scoped BigOperators Finset

namespace YoungDiagram

/-! ### First-column hook lengths and $\beta$-sets -/

/-- The **first-column hook length** $h_i(\mu) = h_\mu(i, 0)$ of row $i$ in a Young diagram
`μ`. -/
def firstColHook (μ : YoungDiagram) (i : ℕ) : ℕ :=
  μ.hookLength (i, 0)

/-- Evaluation of `YoungDiagram.firstColHook` at row $i$ as the hook length at $(i, 0)$. -/
@[simp, grind =]
theorem firstColHook_apply (μ : YoungDiagram) (i : ℕ) :
    μ.firstColHook i = μ.hookLength (i, 0) := rfl

/-- For every non-empty row $i < \mu'_0$, `YoungDiagram.firstColHook` agrees with the
$\beta$-number `YoungDiagram.betaNumber` relative to the exact row count $\mu'_0$. -/
theorem firstColHook_eq_betaNumber {μ : YoungDiagram} {i : ℕ} (hi : i < μ.colLen 0) :
    μ.firstColHook i = μ.betaNumber (μ.colLen 0) i :=
  (betaNumber_eq_hookLength hi).symm

/-- For every non-empty row $i < \mu'_0$, the first-column hook length satisfies
$h_i(\mu) = \mu_i + (\mu'_0 - 1 - i)$. -/
theorem firstColHook_eq_rowLen_add {μ : YoungDiagram} {i : ℕ} (hi : i < μ.colLen 0) :
    μ.firstColHook i = μ.rowLen i + (μ.colLen 0 - 1 - i) := by
  rw [firstColHook_eq_betaNumber hi, betaNumber_def]

/-- For every non-empty row $i < \mu'_0$, the row length $\mu_i$ is recovered from the
first-column hook length by $\mu_i = h_i(\mu) - (\mu'_0 - 1 - i)$. -/
theorem rowLen_eq_firstColHook_sub {μ : YoungDiagram} {i : ℕ} (hi : i < μ.colLen 0) :
    μ.rowLen i = μ.firstColHook i - (μ.colLen 0 - 1 - i) := by
  rw [firstColHook_eq_rowLen_add hi, Nat.add_sub_cancel]

/-- Every first-column hook length is strictly positive. -/
theorem firstColHook_pos (μ : YoungDiagram) (i : ℕ) : 0 < μ.firstColHook i :=
  μ.hookLength_pos (i, 0)

/-- First-column hook lengths strictly decrease along the non-empty rows of a Young diagram:
for $i < j < \mu'_0$, $h_j(\mu) < h_i(\mu)$. -/
theorem firstColHook_lt_firstColHook {μ : YoungDiagram} {i j : ℕ} (hij : i < j)
    (hj : j < μ.colLen 0) :
    μ.firstColHook j < μ.firstColHook i := by
  rw [firstColHook_eq_betaNumber hj, firstColHook_eq_betaNumber (hij.trans hj)]
  exact μ.betaNumber_lt_betaNumber hij hj

/-- The map $i \mapsto h_i(\mu)$ is strictly antitone on $\{i \in \mathbb{N} \mid i < \mu'_0\}$. -/
theorem strictAntiOn_firstColHook (μ : YoungDiagram) :
    StrictAntiOn μ.firstColHook (Set.Iio (μ.colLen 0)) :=
  fun _ _ _ hj hij ↦ firstColHook_lt_firstColHook hij hj

/-- The map $i \mapsto h_i(\mu)$ is injective on $\{i \in \mathbb{N} \mid i < \mu'_0\}$. -/
theorem injOn_firstColHook (μ : YoungDiagram) :
    Set.InjOn μ.firstColHook (Set.Iio (μ.colLen 0)) :=
  μ.strictAntiOn_firstColHook.injOn

/-- The **$\beta$-set** $\beta(\mu) = \{h_i(\mu) \mid 0 \le i < \mu'_0\}$ of a Young diagram `μ`,
defined as the finite set of hook lengths of the cells in the first column of `μ`. -/
def betaSet (μ : YoungDiagram) : Finset ℕ :=
  (Finset.range (μ.colLen 0)).image μ.firstColHook

/-- Definitional formula for `YoungDiagram.betaSet`. -/
theorem betaSet_def (μ : YoungDiagram) :
    μ.betaSet = (Finset.range (μ.colLen 0)).image μ.firstColHook := rfl

/-- `YoungDiagram.betaSet` equals the image of `Finset.range (μ.colLen 0)` under
`YoungDiagram.betaNumber μ (μ.colLen 0)`. -/
theorem betaSet_eq_image_betaNumber (μ : YoungDiagram) :
    μ.betaSet = (Finset.range (μ.colLen 0)).image (μ.betaNumber (μ.colLen 0)) :=
  Finset.image_congr fun _ hi ↦ firstColHook_eq_betaNumber (Finset.mem_range.mp hi)

/-- A natural number $h$ belongs to $\beta(\mu)$ if and only if $h = h_i(\mu)$ for some
$i < \mu'_0$. -/
@[simp, grind =]
theorem mem_betaSet_iff {μ : YoungDiagram} {h : ℕ} :
    h ∈ μ.betaSet ↔ ∃ i < μ.colLen 0, μ.firstColHook i = h := by
  simp [betaSet]

/-- Every first-column hook length of a non-empty row $i < \mu'_0$ belongs to $\beta(\mu)$. -/
theorem firstColHook_mem_betaSet {μ : YoungDiagram} {i : ℕ} (hi : i < μ.colLen 0) :
    μ.firstColHook i ∈ μ.betaSet :=
  mem_betaSet_iff.mpr ⟨i, hi, rfl⟩

/-- Every element of $\beta(\mu)$ is strictly positive. -/
theorem pos_of_mem_betaSet {μ : YoungDiagram} {h : ℕ} (hh : h ∈ μ.betaSet) : 0 < h := by
  rcases mem_betaSet_iff.mp hh with ⟨i, -, rfl⟩
  exact μ.firstColHook_pos i

/-- Zero never belongs to the $\beta$-set of a Young diagram. -/
theorem zero_notMem_betaSet (μ : YoungDiagram) : 0 ∉ μ.betaSet :=
  fun h ↦ Nat.lt_irrefl 0 (pos_of_mem_betaSet h)

/-- The cardinality of $\beta(\mu)$ equals the number of rows $\mu'_0$. -/
@[simp, grind =]
theorem card_betaSet (μ : YoungDiagram) : μ.betaSet.card = μ.colLen 0 := by
  rw [betaSet, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  exact μ.injOn_firstColHook hi hj hij

/-- The $\beta$-set of the empty Young diagram $\bot$ is empty. -/
@[simp, grind =]
theorem betaSet_bot : (⊥ : YoungDiagram).betaSet = ∅ := by
  rw [betaSet, colLen_bot]; rfl

/-- The first column of a Young diagram `μ` has length $0$ if and only if $\mu = \bot$. -/
@[simp, grind =]
theorem colLen_zero_eq_zero_iff {μ : YoungDiagram} : μ.colLen 0 = 0 ↔ μ = ⊥ := by
  refine ⟨fun h ↦ rowLen_injective (funext fun i ↦ ?_), fun h ↦ by simp [h]⟩
  rw [rowLen_bot, rowLen_eq_zero_iff.mpr (h.symm ▸ Nat.zero_le i)]

/-- The $\beta$-set of a Young diagram `μ` is empty if and only if $\mu = \bot$. -/
@[simp, grind =]
theorem betaSet_eq_empty_iff {μ : YoungDiagram} : μ.betaSet = ∅ ↔ μ = ⊥ := by
  rw [← Finset.card_eq_zero, card_betaSet, colLen_zero_eq_zero_iff]

/-! ### Reconstruction of a Young diagram from its $\beta$-set -/

/-- The $r$-th element of a finite set $B \subseteq \mathbb{N}$ in strictly decreasing order,
defined for $r \in \mathrm{Fin}\, |B|$ by composing `Finset.orderEmbOfFin` with `Fin.rev`. -/
def betaDescElem (B : Finset ℕ) (r : Fin B.card) : ℕ :=
  B.orderEmbOfFin rfl (Fin.rev r)

/-- Evaluation of `YoungDiagram.betaDescElem` via `Finset.orderEmbOfFin` and `Fin.rev`. -/
@[simp, grind =]
theorem betaDescElem_apply (B : Finset ℕ) (r : Fin B.card) :
    betaDescElem B r = B.orderEmbOfFin rfl (Fin.rev r) := rfl

/-- Every element produced by `YoungDiagram.betaDescElem` on $B$ belongs to $B$. -/
theorem betaDescElem_mem (B : Finset ℕ) (r : Fin B.card) : betaDescElem B r ∈ B :=
  Finset.orderEmbOfFin_mem B rfl (Fin.rev r)

/-- For any finite set $B \subseteq \mathbb{N}$, `YoungDiagram.betaDescElem` is strictly
antitone. -/
theorem strictAnti_betaDescElem (B : Finset ℕ) : StrictAnti (betaDescElem B) :=
  fun _ _ h ↦ (B.orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr h)

/-- For any finite set $B \subseteq \mathbb{N}$ and $r \in \mathrm{Fin}\, |B|$,
$|B| - 1 - r \le \mathrm{betaDescElem}(B, r)$. -/
theorem le_betaDescElem (B : Finset ℕ) (r : Fin B.card) :
    B.card - 1 - (r : ℕ) ≤ betaDescElem B r := by
  let last : Fin B.card := ⟨B.card - 1, Nat.sub_lt r.pos Nat.one_pos⟩
  have h := (strictAnti_betaDescElem B).add_sub_le_nat
    (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt r.isLt) : r ≤ last)
  dsimp only [last] at h
  omega

/-- For any finite set $B \subseteq \mathbb{N}_{>0}$ of positive integers and
$r \in \mathrm{Fin}\, |B|$, $|B| - 1 - r < \mathrm{betaDescElem}(B, r)$. -/
theorem lt_betaDescElem_of_pos {B : Finset ℕ} (hB : ∀ x ∈ B, 0 < x) (r : Fin B.card) :
    B.card - 1 - (r : ℕ) < betaDescElem B r := by
  let last : Fin B.card := ⟨B.card - 1, Nat.sub_lt r.pos Nat.one_pos⟩
  have h := (strictAnti_betaDescElem B).add_sub_le_nat
    (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt r.isLt) : r ≤ last)
  have hpos : 0 < betaDescElem B last := hB _ (betaDescElem_mem B last)
  dsimp only [last] at h hpos
  omega

/-- For any finite set $B \subseteq \mathbb{N}$, the shifted sequence
$r \mapsto \mathrm{betaDescElem}(B, r) - (|B| - 1 - r)$ is antitone on $\mathrm{Fin}\, |B|$. -/
theorem antitone_betaDescElem_sub (B : Finset ℕ) :
    Antitone (fun r : Fin B.card ↦ betaDescElem B r - (B.card - 1 - (r : ℕ))) := by
  intro r₁ r₂ hr
  have hstep := (strictAnti_betaDescElem B).add_sub_le_nat hr
  have hle := le_betaDescElem B r₂
  have := r₁.isLt
  have := r₂.isLt
  dsimp only
  omega

/-- Reconstruct a Young diagram from a finite set $B \subseteq \mathbb{N}$ of first-column hook
lengths via `YoungDiagram.ofRowLensFin`: if $b_0 > b_1 > \dots > b_{m-1}$ are the elements of $B$
in decreasing order ($m = |B|$), row $r < m$ has length $b_r - (m - 1 - r)$ and row $r \ge m$ has
length $0$. -/
def ofBetaSet (B : Finset ℕ) : YoungDiagram :=
  ofRowLensFin (fun r : Fin B.card ↦ betaDescElem B r - (B.card - 1 - (r : ℕ)))
    (antitone_betaDescElem_sub B)

/-- Definitional formula for `YoungDiagram.ofBetaSet`. -/
theorem ofBetaSet_def (B : Finset ℕ) :
    ofBetaSet B =
      ofRowLensFin (fun r : Fin B.card ↦ betaDescElem B r - (B.card - 1 - (r : ℕ)))
        (antitone_betaDescElem_sub B) := rfl

/-- For $r < |B|$, the $r$-th row length of `YoungDiagram.ofBetaSet` at $B$ is
$\mathrm{betaDescElem}(B, r) - (|B| - 1 - r)$. -/
@[simp]
theorem rowLen_ofBetaSet_lt (B : Finset ℕ) {r : ℕ} (hr : r < B.card) :
    (ofBetaSet B).rowLen r = betaDescElem B ⟨r, hr⟩ - (B.card - 1 - r) :=
  rowLen_ofRowLensFin _ (antitone_betaDescElem_sub B) ⟨r, hr⟩

/-- For $|B| \le r$, the $r$-th row length of `YoungDiagram.ofBetaSet` at $B$ is $0$. -/
@[simp]
theorem rowLen_ofBetaSet_ge (B : Finset ℕ) {r : ℕ} (hr : B.card ≤ r) :
    (ofBetaSet B).rowLen r = 0 :=
  rowLen_ofRowLensFin_eq_zero_of_le _ (antitone_betaDescElem_sub B) hr

/-- For any finite set $B \subseteq \mathbb{N}_{>0}$ of positive integers, the first-column length
of `YoungDiagram.ofBetaSet` at $B$ equals $|B|$. -/
@[simp, grind =]
theorem colLen_zero_ofBetaSet {B : Finset ℕ} (hB : ∀ x ∈ B, 0 < x) :
    (ofBetaSet B).colLen 0 = B.card := by
  apply le_antisymm (colLen_zero_ofRowLensFin_le _ (antitone_betaDescElem_sub B))
  by_contra! hlt
  have hlt' : (ofBetaSet B).colLen 0 < B.card := hlt
  have hpos := lt_betaDescElem_of_pos hB ⟨(ofBetaSet B).colLen 0, hlt'⟩
  have hzero : (ofBetaSet B).rowLen ((ofBetaSet B).colLen 0) = 0 :=
    rowLen_eq_zero_iff.mpr le_rfl
  rw [rowLen_ofBetaSet_lt B hlt'] at hzero
  rw [Fin.val_mk] at hpos
  omega

/-- For every Young diagram `μ` and $r \in \mathrm{Fin}\, |\beta(\mu)|$, the $r$-th element of
$\beta(\mu)$ in decreasing order is $h_r(\mu)$. -/
theorem betaDescElem_betaSet (μ : YoungDiagram) (r : Fin μ.betaSet.card) :
    betaDescElem μ.betaSet r = μ.firstColHook r := by
  have hfun : (fun k : Fin μ.betaSet.card ↦ μ.firstColHook (Fin.rev k)) =
      ⇑(μ.betaSet.orderEmbOfFin rfl) := by
    refine Finset.orderEmbOfFin_unique rfl (fun k ↦ ?_) (fun k₁ k₂ hlt ↦ ?_)
    · exact firstColHook_mem_betaSet (card_betaSet μ ▸ (Fin.rev k).isLt)
    · exact firstColHook_lt_firstColHook (Fin.rev_lt_rev.mpr hlt)
        (card_betaSet μ ▸ (Fin.rev k₁).isLt)
  have hcongr := congrFun hfun (Fin.rev r)
  rw [Fin.rev_rev] at hcongr
  exact hcongr.symm

/-- Reconstructing a Young diagram from its $\beta$-set recovers the original Young diagram. -/
@[simp, grind =]
theorem ofBetaSet_betaSet (μ : YoungDiagram) : ofBetaSet μ.betaSet = μ := by
  refine rowLen_injective (funext fun r ↦ ?_)
  by_cases hr : r < μ.betaSet.card
  · rw [rowLen_ofBetaSet_lt μ.betaSet hr, betaDescElem_betaSet μ ⟨r, hr⟩]
    have hr' : r < μ.colLen 0 := by rwa [← card_betaSet]
    rw [Fin.val_mk, firstColHook_eq_rowLen_add hr', card_betaSet]
    omega
  · have hr' : μ.colLen 0 ≤ r := by
      rw [← card_betaSet]
      exact not_lt.mp hr
    rw [rowLen_ofBetaSet_ge μ.betaSet (not_lt.mp hr), rowLen_eq_zero_iff.mpr hr']

/-- A Young diagram is uniquely determined by its $\beta$-set: if $\beta(\mu_1) = \beta(\mu_2)$,
then $\mu_1 = \mu_2$. -/
theorem eq_of_betaSet_eq {μ₁ μ₂ : YoungDiagram} (h : μ₁.betaSet = μ₂.betaSet) : μ₁ = μ₂ := by
  rw [← ofBetaSet_betaSet μ₁, ← ofBetaSet_betaSet μ₂, h]

/-- For any finite set $B \subseteq \mathbb{N}_{>0}$ of positive integers, the $\beta$-set of
`YoungDiagram.ofBetaSet` at $B$ is $B$. -/
@[simp, grind =]
theorem betaSet_ofBetaSet {B : Finset ℕ} (hB : ∀ x ∈ B, 0 < x) :
    (ofBetaSet B).betaSet = B := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · rcases mem_betaSet_iff.mp hx with ⟨r, hr, rfl⟩
    have hr' : r < B.card := by rwa [← colLen_zero_ofBetaSet hB]
    rw [firstColHook_eq_rowLen_add hr, colLen_zero_ofBetaSet hB, rowLen_ofBetaSet_lt B hr']
    have hlt := lt_betaDescElem_of_pos hB ⟨r, hr'⟩
    rw [Fin.val_mk] at hlt
    have heq : betaDescElem B ⟨r, hr'⟩ - (B.card - 1 - r) + (B.card - 1 - r) =
        betaDescElem B ⟨r, hr'⟩ := by omega
    rw [heq]
    exact betaDescElem_mem B ⟨r, hr'⟩
  · rw [card_betaSet, colLen_zero_ofBetaSet hB]

/-- Reconstructing a Young diagram from the empty set yields $\bot$. -/
@[simp, grind =]
theorem ofBetaSet_empty : ofBetaSet ∅ = ⊥ := by
  rw [← betaSet_eq_empty_iff, betaSet_ofBetaSet (by simp)]

/-- **Canonical equivalence between Young diagrams and finite sets of positive integers**, sending
$\mu \mapsto \beta(\mu)$ and $B \mapsto \Phi(B)$. -/
def equivBetaSet : YoungDiagram ≃ {B : Finset ℕ // ∀ x ∈ B, 0 < x} where
  toFun μ := ⟨μ.betaSet, fun _ hx ↦ pos_of_mem_betaSet hx⟩
  invFun B := ofBetaSet B.val
  left_inv μ := ofBetaSet_betaSet μ
  right_inv B := Subtype.ext (betaSet_ofBetaSet B.property)

/-- Forward evaluation of `YoungDiagram.equivBetaSet`: the underlying finite set of
`equivBetaSet μ` is `μ.betaSet`. -/
@[simp, grind =]
theorem equivBetaSet_apply (μ : YoungDiagram) :
    (equivBetaSet μ : Finset ℕ) = μ.betaSet := rfl

/-- Inverse evaluation of `YoungDiagram.equivBetaSet`: `equivBetaSet.symm B` reconstructs the Young
diagram `YoungDiagram.ofBetaSet B.1`. -/
@[simp, grind =]
theorem equivBetaSet_symm_apply (B : {B : Finset ℕ // ∀ x ∈ B, 0 < x}) :
    equivBetaSet.symm B = ofBetaSet B.val := rfl

private theorem sum_range_sub_one_sub (M : ℕ) :
    ∑ i ∈ Finset.range M, (M - 1 - i) = M.choose 2 := by
  rw [Finset.sum_range_reflect (fun i ↦ i), Finset.sum_range_id, Nat.choose_two_right]

/-- **Size identity for $\beta(\mu)$**: for every Young diagram `μ`,
$|\mu| + \binom{|\beta(\mu)|}{2} = \sum_{h \in \beta(\mu)} h$. -/
theorem card_add_choose_two_betaSet (μ : YoungDiagram) :
    μ.card + μ.betaSet.card.choose 2 = ∑ h ∈ μ.betaSet, h := by
  have hinj : Set.InjOn μ.firstColHook (Finset.range (μ.colLen 0)) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact μ.injOn_firstColHook hi hj hij
  rw [card_betaSet, betaSet, Finset.sum_image hinj]
  have hcongr : ∑ i ∈ Finset.range (μ.colLen 0), μ.firstColHook i =
      ∑ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i + (μ.colLen 0 - 1 - i)) :=
    Finset.sum_congr rfl fun i hi ↦ μ.firstColHook_eq_rowLen_add (Finset.mem_range.mp hi)
  rw [hcongr, Finset.sum_add_distrib, ← card_eq_sum_range_rowLen μ le_rfl, sum_range_sub_one_sub]

/-- The size $|\mu|$ of a Young diagram `μ` equals
$(\sum_{h \in \beta(\mu)} h) - \binom{|\beta(\mu)|}{2}$. -/
theorem card_eq_sum_betaSet_sub_choose_two (μ : YoungDiagram) :
    μ.card = (∑ h ∈ μ.betaSet, h) - μ.betaSet.card.choose 2 := by
  rw [← card_add_choose_two_betaSet, Nat.add_sub_cancel]

/-- For any finite set $B \subseteq \mathbb{N}_{>0}$ of positive integers, the size of the
reconstructed Young diagram `YoungDiagram.ofBetaSet` at $B$ is
$(\sum_{h \in B} h) - \binom{|B|}{2}$. -/
theorem card_ofBetaSet {B : Finset ℕ} (hB : ∀ x ∈ B, 0 < x) :
    (ofBetaSet B).card = (∑ h ∈ B, h) - B.card.choose 2 := by
  rw [card_eq_sum_betaSet_sub_choose_two, betaSet_ofBetaSet hB]

/-! ### James–Kerber abacus characterization of hook lengths -/

/-- For any Young diagram `μ` and any coordinates $i, j \in \mathbb{N}$,
$\mu_i + \mu'_j \ne i + j + 1$. -/
theorem rowLen_add_colLen_ne_add_add_one (μ : YoungDiagram) (i j : ℕ) :
    μ.rowLen i + μ.colLen j ≠ i + j + 1 := by
  by_cases hc : (i, j) ∈ μ
  · have hrow : j < μ.rowLen i := mem_iff_lt_rowLen.mp hc
    have hcol : i < μ.colLen j := mem_iff_lt_colLen.mp hc
    omega
  · have hrow : μ.rowLen i ≤ j := not_lt.mp (mt mem_iff_lt_rowLen.mpr hc)
    have hcol : μ.colLen j ≤ i := not_lt.mp (mt mem_iff_lt_colLen.mpr hc)
    omega

/-- For every cell $(i, j) \in \mu$, the hook length at $(i, j)$ is at most the first-column hook
length $h_i(\mu)$ of row $i$. -/
theorem hookLength_le_firstColHook {μ : YoungDiagram} {i j : ℕ} (hc : (i, j) ∈ μ) :
    μ.hookLength (i, j) ≤ μ.firstColHook i := by
  rw [firstColHook_eq_betaNumber (lt_colLen_zero_of_mem hc)]
  exact hookLength_le_betaNumber (μ.colLen_anti 0 j j.zero_le) (mem_iff_lt_rowLen.mp hc)

/-- For every cell $(i, j) \in \mu$, the difference between the first-column hook length of row $i$
and the hook length at $(i, j)$ equals $\mu'_0 + j - \mu'_j$. -/
theorem firstColHook_sub_hookLength_eq {μ : YoungDiagram} {i j : ℕ} (hc : (i, j) ∈ μ) :
    μ.firstColHook i - μ.hookLength (i, j) = μ.colLen 0 + j - μ.colLen j := by
  have hi : i < μ.colLen 0 := lt_colLen_zero_of_mem hc
  rw [firstColHook_eq_betaNumber hi, betaNumber_sub_hookLength hi (mem_iff_lt_rowLen.mp hc),
    Nat.add_comm j (μ.colLen 0)]

/-- **Forward James–Kerber hook-difference avoidance**: for every cell $(i, j) \in \mu$, the
difference $h_i(\mu) - h_\mu(i, j)$ does not belong to $\beta(\mu)$. -/
theorem firstColHook_sub_hookLength_notMem_betaSet {μ : YoungDiagram} {i j : ℕ} (hc : (i, j) ∈ μ) :
    μ.firstColHook i - μ.hookLength (i, j) ∉ μ.betaSet := by
  rw [mem_betaSet_iff]
  rintro ⟨i', hi', heq⟩
  rw [firstColHook_eq_betaNumber (lt_colLen_zero_of_mem hc),
    firstColHook_eq_betaNumber hi'] at heq
  exact betaNumber_sub_hookLength_ne_betaNumber (mem_iff_lt_rowLen.mp hc) hi' heq.symm

/-- **Converse James–Kerber row lemma**: for any row $i < \mu'_0$ and $0 < t \le h_i(\mu)$, if
$h_i(\mu) - t \notin \beta(\mu)$, then there exists a column $j < \mu_i$ such that
$h_\mu(i, j) = t$. -/
theorem exists_lt_rowLen_hookLength_eq_of_sub_notMem_betaSet {μ : YoungDiagram} {i t : ℕ}
    (hi : i < μ.colLen 0) (ht : 0 < t) (hle : t ≤ μ.firstColHook i)
    (hnot : μ.firstColHook i - t ∉ μ.betaSet) :
    ∃ j < μ.rowLen i, μ.hookLength (i, j) = t := by
  have hmem : μ.betaNumber (μ.colLen 0) i - t ∈
      Finset.range (μ.betaNumber (μ.colLen 0) i) := by
    rw [← firstColHook_eq_betaNumber hi, Finset.mem_range]
    omega
  rw [← image_betaNumber_sub_hookLength_union_image_betaNumber (le_rfl : μ.colLen 0 ≤ μ.colLen 0),
    Finset.mem_union] at hmem
  rcases hmem with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨j, hj, heq⟩
    have hj' : j < μ.rowLen i := Finset.mem_range.mp hj
    have hle' := hookLength_le_firstColHook (mem_iff_lt_rowLen.mpr hj')
    rw [← firstColHook_eq_betaNumber hi] at heq
    exact ⟨j, hj', by omega⟩
  · rcases Finset.mem_image.mp h2 with ⟨i', hi', heq⟩
    have hi'' : i' < μ.colLen 0 := (Finset.mem_Ico.mp hi').2
    rw [← firstColHook_eq_betaNumber hi, ← firstColHook_eq_betaNumber hi''] at heq
    exact False.elim (hnot (heq ▸ firstColHook_mem_betaSet hi''))

/-- **James–Kerber hook characterization**: for any positive integer $0 < t$, a Young diagram `μ`
contains a cell of hook length $t$ if and only if there exists $h \in \beta(\mu)$ such that
$t \le h$ and $h - t \notin \beta(\mu)$. -/
theorem exists_mem_hookLength_eq_iff_betaSet {μ : YoungDiagram} {t : ℕ} (ht : 0 < t) :
    (∃ c ∈ μ, μ.hookLength c = t) ↔ ∃ h ∈ μ.betaSet, t ≤ h ∧ h - t ∉ μ.betaSet := by
  constructor
  · rintro ⟨⟨i, j⟩, hc, rfl⟩
    exact ⟨μ.firstColHook i, firstColHook_mem_betaSet (lt_colLen_zero_of_mem hc),
      hookLength_le_firstColHook hc, firstColHook_sub_hookLength_notMem_betaSet hc⟩
  · rintro ⟨h, hh, hle, hnot⟩
    rcases mem_betaSet_iff.mp hh with ⟨i, hi, rfl⟩
    obtain ⟨j, hj, heq⟩ := exists_lt_rowLen_hookLength_eq_of_sub_notMem_betaSet hi ht hle hnot
    exact ⟨(i, j), mem_iff_lt_rowLen.mpr hj, heq⟩

end YoungDiagram

namespace Nat.Partition

/-- The **$\beta$-set** of an integer partition $p \vdash n$, defined as the $\beta$-set of its
Young diagram `YoungDiagram.ofPartition p`. -/
def betaSet {n : ℕ} (p : n.Partition) : Finset ℕ :=
  (YoungDiagram.ofPartition p).betaSet

/-- Definitional formula for `Nat.Partition.betaSet`. -/
theorem betaSet_def {n : ℕ} (p : n.Partition) :
    p.betaSet = (YoungDiagram.ofPartition p).betaSet := rfl

/-- Membership in `Nat.Partition.betaSet` reduces to first-column hook lengths of
`YoungDiagram.ofPartition p`. -/
@[simp, grind =]
theorem mem_betaSet_iff {n : ℕ} {p : n.Partition} {h : ℕ} :
    h ∈ p.betaSet ↔ ∃ i < p.parts.card, (YoungDiagram.ofPartition p).hookLength (i, 0) = h := by
  rw [betaSet, YoungDiagram.mem_betaSet_iff, YoungDiagram.colLen_zero_ofPartition]; rfl

/-- The cardinality of the $\beta$-set of an integer partition $p \vdash n$ equals `p.parts.card`.
-/
@[simp, grind =]
theorem card_betaSet {n : ℕ} (p : n.Partition) : p.betaSet.card = p.parts.card := by
  rw [betaSet, YoungDiagram.card_betaSet, YoungDiagram.colLen_zero_ofPartition]

end Nat.Partition

/-! ### Finite-set inversions and $d$-core quotient bounds -/

namespace Finset

/-- The **inversion count** $\mathrm{inv}(B) = \sum_{b \in B} |\{0, 1, \dots, b - 1\} \setminus B|$
of a finite subset $B \subset \mathbb{N}$. -/
def invCount (B : Finset ℕ) : ℕ :=
  ∑ b ∈ B, (Finset.range b \ B).card

/-- Definitional formula for `Finset.invCount`. -/
theorem invCount_def (B : Finset ℕ) :
    B.invCount = ∑ b ∈ B, (Finset.range b \ B).card := rfl

/-- The inversion count of the empty finite set is $0$. -/
@[simp, grind =]
theorem invCount_empty : (∅ : Finset ℕ).invCount = 0 := rfl

private theorem range_sdiff_insert_of_le {B : Finset ℕ} {x m : ℕ} (hxm : x ≤ m) :
    Finset.range x \ insert m B = Finset.range x \ B := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert, not_or]
  exact ⟨fun ⟨hyx, _, hyB⟩ ↦ ⟨hyx, hyB⟩, fun ⟨hyx, hyB⟩ ↦ ⟨hyx, by omega, hyB⟩⟩

private theorem card_range_sdiff_add_card {B : Finset ℕ} {m : ℕ} (hB : ∀ x ∈ B, x < m) :
    #(Finset.range m \ B) + #B = m := by
  have hsub : B ⊆ Finset.range m := fun x hx ↦ Finset.mem_range.mpr (hB x hx)
  rw [Finset.card_sdiff_add_card_eq_card hsub, Finset.card_range]

private theorem invCount_insert_of_forall_lt {B : Finset ℕ} {m : ℕ} (hB : ∀ x ∈ B, x < m) :
    (insert m B).invCount = B.invCount + #(Finset.range m \ B) := by
  have hm : m ∉ B := fun h ↦ (hB m h).false
  rw [invCount, Finset.sum_insert hm, range_sdiff_insert_of_le le_rfl, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun x hx ↦ by rw [range_sdiff_insert_of_le (hB x hx).le]

/-- **Inversion-sum identity**: for every finite subset $B \subset \mathbb{N}$,
$\mathrm{inv}(B) + \binom{|B|}{2} = \sum_{b \in B} b$. -/
theorem invCount_add_choose_two (B : Finset ℕ) :
    B.invCount + B.card.choose 2 = ∑ b ∈ B, b := by
  induction B using Finset.induction_on_max with
  | empty => simp
  | insert m B hB ih =>
    have hm : m ∉ B := fun h ↦ (hB m h).false
    have hchoose : (B.card + 1).choose 2 = B.card.choose 2 + B.card := by
      rw [Nat.choose_succ_succ' B.card 1, Nat.choose_one_right, add_comm]
    rw [invCount_insert_of_forall_lt hB, Finset.card_insert_of_notMem hm,
      hchoose, Finset.sum_insert hm]
    have hcard := card_range_sdiff_add_card hB
    omega

/-- The inversion count of a singleton $\{b\} \subset \mathbb{N}$ equals $b$. -/
@[simp, grind =]
theorem invCount_singleton (b : ℕ) : ({b} : Finset ℕ).invCount = b := by
  simpa using invCount_add_choose_two {b}

/-- The inversion count of an initial interval $\{0, \dots, n - 1\}$ is $0$. -/
@[simp, grind =]
theorem invCount_range (n : ℕ) : (Finset.range n).invCount = 0 := by
  have h := invCount_add_choose_two (Finset.range n)
  rw [Finset.card_range, Finset.sum_range_id, ← Nat.choose_two_right] at h
  omega

/-- For every finite subset $B \subset \mathbb{N}$, $\binom{|B|}{2} \le \sum_{b \in B} b$. -/
theorem choose_two_card_le_sum (B : Finset ℕ) :
    B.card.choose 2 ≤ ∑ b ∈ B, b := by
  rw [← invCount_add_choose_two B]
  exact Nat.le_add_left _ _

/-- The **$d$-core model finite set** $\bigcup_{r=0}^{d-1} \{d q + r \mid 0 \le q < k(r)\}$
associated with a modulus $d \in \mathbb{N}$ and multiplicity function $k : \mathbb{N} \to
\mathbb{N}$. -/
def coreSet (d : ℕ) (k : ℕ → ℕ) : Finset ℕ :=
  (Finset.range d).biUnion fun r ↦ (Finset.range (k r)).image fun q ↦ d * q + r

/-- Definitional formula for `Finset.coreSet`. -/
theorem coreSet_def (d : ℕ) (k : ℕ → ℕ) :
    coreSet d k = (Finset.range d).biUnion fun r ↦ (Finset.range (k r)).image fun q ↦ d * q + r :=
  rfl

/-- At modulus $d = 0$, the $d$-core model set `Finset.coreSet` is empty. -/
@[simp, grind =]
theorem coreSet_zero (k : ℕ → ℕ) : coreSet 0 k = ∅ := rfl

/-- A natural number $x$ belongs to `Finset.coreSet` at $(d, k)$ if and only if $x = d q + r$ for
some $r < d$ and $q < k(r)$. -/
@[simp, grind =]
theorem mem_coreSet_iff {d : ℕ} {k : ℕ → ℕ} {x : ℕ} :
    x ∈ coreSet d k ↔ ∃ r < d, ∃ q < k r, d * q + r = x := by
  simp [coreSet]

private theorem pairwiseDisjoint_coreSet (d : ℕ) (k : ℕ → ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range d) : Set ℕ)
      (fun r ↦ (Finset.range (k r)).image fun q ↦ d * q + r) := by
  intro r₁ hr₁ r₂ hr₂ hne
  rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨q₁, _, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨q₂, _, hEq⟩
  have hmod₁ : (d * q₁ + r₁) % d = r₁ := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁]
  have hmod₂ : (d * q₂ + r₂) % d = r₂ := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂]
  exact hne (by rw [← hmod₁, ← hEq, hmod₂])

private theorem mul_add_injective {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    Function.Injective (fun q : ℕ ↦ d * q + r) :=
  fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h)

/-- For $1 \le d$, the cardinality of `Finset.coreSet` at $(d, k)$ equals
$\sum_{r=0}^{d-1} k(r)$. -/
theorem card_coreSet {d : ℕ} (hd : 1 ≤ d) (k : ℕ → ℕ) :
    (coreSet d k).card = ∑ r ∈ Finset.range d, k r := by
  rw [coreSet, Finset.card_biUnion (pairwiseDisjoint_coreSet d k)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.card_image_of_injective _ (mul_add_injective hd r), Finset.card_range]

/-- For $1 \le d$, the sum of elements of `Finset.coreSet` at $(d, k)$ equals
$\sum_{r=0}^{d-1} (d \binom{k(r)}{2} + r k(r))$. -/
theorem sum_coreSet {d : ℕ} (hd : 1 ≤ d) (k : ℕ → ℕ) :
    ∑ x ∈ coreSet d k, x = ∑ r ∈ Finset.range d, (d * (k r).choose 2 + r * k r) := by
  rw [coreSet, Finset.sum_biUnion (pairwiseDisjoint_coreSet d k)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_image (fun _ _ _ _ h ↦ mul_add_injective hd r h),
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_id, ← Nat.choose_two_right,
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm (k r) r]

/-- For $1 \le d$ and any multiplicity function $k : \mathbb{N} \to \mathbb{N}$,
$\binom{\sum_{r=0}^{d-1} k(r)}{2} \le \sum_{r=0}^{d-1} (d \binom{k(r)}{2} + r k(r))$. -/
theorem choose_two_sum_le_sum_mul_choose_two_add {d : ℕ} (hd : 1 ≤ d) (k : ℕ → ℕ) :
    (∑ r ∈ Finset.range d, k r).choose 2 ≤
      ∑ r ∈ Finset.range d, (d * (k r).choose 2 + r * k r) := by
  rw [← card_coreSet hd k, ← sum_coreSet hd k]
  exact choose_two_card_le_sum (coreSet d k)

/-- The **residue-class quotient set**
$Q_{d, r}(B) = \{\lfloor b / d \rfloor \mid b \in B,\; b \bmod d = r\}$ of elements of $B$
congruent to $r$ modulo $d$. -/
def quotSet (d r : ℕ) (B : Finset ℕ) : Finset ℕ :=
  ({b ∈ B | b % d = r}).image (· / d)

/-- Definitional formula for `Finset.quotSet`. -/
theorem quotSet_def (d r : ℕ) (B : Finset ℕ) :
    quotSet d r B = ({b ∈ B | b % d = r}).image (· / d) := rfl

/-- The residue-class quotient set `Finset.quotSet` of the empty finite set is empty. -/
@[simp, grind =]
theorem quotSet_empty (d r : ℕ) : quotSet d r ∅ = ∅ := rfl

/-- A natural number $q$ belongs to `Finset.quotSet` at $(d, r, B)$ if and only if
$q = \lfloor b / d \rfloor$ for some $b \in B$ with $b \bmod d = r$. -/
@[simp, grind =]
theorem mem_quotSet_iff {d r : ℕ} {B : Finset ℕ} {q : ℕ} :
    q ∈ quotSet d r B ↔ ∃ b ∈ B, b % d = r ∧ b / d = q := by
  simp [quotSet, and_assoc]

private theorem div_injOn_filter_mod_eq (d r : ℕ) (B : Finset ℕ) :
    Set.InjOn (· / d) (↑({b ∈ B | b % d = r}) : Set ℕ) := by
  intro b₁ hb₁ b₂ hb₂ hq
  rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
  dsimp only at hq
  rw [← Nat.div_add_mod b₁ d, ← Nat.div_add_mod b₂ d, hq, hb₁.2, hb₂.2]

/-- The cardinality of `Finset.quotSet` at $(d, r, B)$ equals $|\{b \in B \mid b \bmod d = r\}|$. -/
@[simp, grind =]
theorem card_quotSet (d r : ℕ) (B : Finset ℕ) :
    #(quotSet d r B) = #{b ∈ B | b % d = r} :=
  Finset.card_image_of_injOn (div_injOn_filter_mod_eq d r B)

/-- For $1 \le d$, summing the cardinality of `Finset.quotSet` at $(d, r, B)$ over $0 \le r < d$
recovers $|B|$. -/
theorem sum_card_quotSet {d : ℕ} (hd : 1 ≤ d) (B : Finset ℕ) :
    ∑ r ∈ Finset.range d, #(quotSet d r B) = #B := by
  simp_rw [card_quotSet]
  exact (Finset.card_eq_sum_card_fiberwise
    fun b _ ↦ Finset.mem_range.mpr (Nat.mod_lt b hd)).symm

private theorem sum_filter_mod_eq (d r : ℕ) (B : Finset ℕ) :
    ∑ b ∈ {b ∈ B | b % d = r}, b =
      d * (quotSet d r B).invCount +
        (d * (quotSet d r B).card.choose 2 + r * #(quotSet d r B)) := by
  have hsum_q : ∑ q ∈ quotSet d r B, q = ∑ b ∈ {b ∈ B | b % d = r}, b / d :=
    Finset.sum_image (div_injOn_filter_mod_eq d r B)
  have hinv := invCount_add_choose_two (quotSet d r B)
  have hdecomp : ∑ b ∈ {b ∈ B | b % d = r}, b =
      d * (∑ b ∈ {b ∈ B | b % d = r}, b / d) +
        r * #{b ∈ B | b % d = r} := by
    trans ∑ b ∈ {b ∈ B | b % d = r}, (d * (b / d) + r)
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hmod : b % d = r := (Finset.mem_filter.mp hb).2
      have hdiv := Nat.div_add_mod b d
      omega
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
        mul_comm _ r]
  rw [hdecomp, ← hsum_q, ← hinv, card_quotSet, mul_add, add_assoc]

/-- **$d$-quotient inversion bound**: for every integer $1 \le d$ and finite subset
$B \subset \mathbb{N}$, $d \sum_{r=0}^{d-1} \mathrm{inv}(Q_{d, r}(B)) \le \mathrm{inv}(B)$. -/
theorem mul_sum_invCount_quotSet_le {d : ℕ} (hd : 1 ≤ d) (B : Finset ℕ) :
    d * ∑ r ∈ Finset.range d, (quotSet d r B).invCount ≤ B.invCount := by
  have htot : ∑ b ∈ B, b = ∑ r ∈ Finset.range d, ∑ b ∈ {b ∈ B | b % d = r}, b :=
    (Finset.sum_fiberwise_of_maps_to
      (fun b _ ↦ Finset.mem_range.mpr (Nat.mod_lt b hd)) id).symm
  simp_rw [sum_filter_mod_eq] at htot
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← invCount_add_choose_two B] at htot
  have hchoose := choose_two_sum_le_sum_mul_choose_two_add hd fun r ↦ #(quotSet d r B)
  rw [sum_card_quotSet hd B] at hchoose
  omega

private theorem sum_filter_card_range_div_sdiff_quotSet (d r : ℕ) (B : Finset ℕ) :
    (∑ b ∈ {b ∈ B | b % d = r}, #(Finset.range (b / d) \ quotSet d r B)) =
      (quotSet d r B).invCount := by
  rw [invCount, quotSet, Finset.sum_image (div_injOn_filter_mod_eq d r B)]

/-- For every integer $1 \le d$ and finite subset $B \subset \mathbb{N}$, summing
$|\{0, \dots, \lfloor b / d \rfloor - 1\} \setminus Q_{d, b \bmod d}(B)|$ over $b \in B$ is at most
$\lfloor \mathrm{inv}(B) / d \rfloor$. -/
theorem sum_card_range_div_sdiff_quotSet_le {d : ℕ} (hd : 1 ≤ d) (B : Finset ℕ) :
    (∑ b ∈ B, #(Finset.range (b / d) \ quotSet d (b % d) B)) ≤ B.invCount / d := by
  rw [Nat.le_div_iff_mul_le hd, mul_comm]
  have hfib : (∑ b ∈ B, #(Finset.range (b / d) \ quotSet d (b % d) B)) =
      ∑ r ∈ Finset.range d, (quotSet d r B).invCount := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun b _ ↦ Finset.mem_range.mpr (Nat.mod_lt b hd))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← sum_filter_card_range_div_sdiff_quotSet d r B]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [(Finset.mem_filter.mp hb).2]
  rw [hfib]
  exact mul_sum_invCount_quotSet_le hd B

end Finset

/-! ### $M$-padded $\beta$-sets, column gaps, and hook-length divisibility bounds -/

namespace YoungDiagram

/-- The **$M$-padded $\beta$-set** $\beta(\mu, M) = \{\beta_i(\mu, M) \mid 0 \le i < M\}$ of a
Young diagram `μ` relative to $M$ rows, defined as the image of `Finset.range M` under
`YoungDiagram.betaNumber μ M`. -/
def paddedBetaSet (μ : YoungDiagram) (M : ℕ) : Finset ℕ :=
  (Finset.range M).image (μ.betaNumber M)

/-- Definitional formula for `YoungDiagram.paddedBetaSet`. -/
theorem paddedBetaSet_def (μ : YoungDiagram) (M : ℕ) :
    μ.paddedBetaSet M = (Finset.range M).image (μ.betaNumber M) := rfl

/-- At $M = 0$, the $M$-padded $\beta$-set `YoungDiagram.paddedBetaSet` is empty. -/
@[simp, grind =]
theorem paddedBetaSet_zero (μ : YoungDiagram) : μ.paddedBetaSet 0 = ∅ := rfl

/-- A natural number $b$ belongs to `YoungDiagram.paddedBetaSet` at $(\mu, M)$ if and only if
$b = \beta_i(\mu, M)$ for some $i < M$. -/
@[simp, grind =]
theorem mem_paddedBetaSet_iff {μ : YoungDiagram} {M b : ℕ} :
    b ∈ μ.paddedBetaSet M ↔ ∃ i < M, μ.betaNumber M i = b := by
  simp [paddedBetaSet]

/-- The **column gap** $g_j(\mu, M) = M - 1 + j - \mu'_j$ associated with a Young diagram `μ`, row
bound $M$, and column index $j$. -/
def gapOfCol (μ : YoungDiagram) (M j : ℕ) : ℕ :=
  M - 1 + j - μ.colLen j

/-- Evaluation of `YoungDiagram.gapOfCol` at $(\mu, M, j)$ as $M - 1 + j - \mu'_j$. -/
@[simp, grind =]
theorem gapOfCol_apply (μ : YoungDiagram) (M j : ℕ) :
    μ.gapOfCol M j = M - 1 + j - μ.colLen j := rfl

private theorem injOn_betaNumber_range (μ : YoungDiagram) (M : ℕ) :
    Set.InjOn (μ.betaNumber M) (↑(Finset.range M) : Set ℕ) :=
  (μ.injOn_betaNumber M).mono fun _ hi ↦ by simpa using hi

/-- For every Young diagram `μ` and $M \in \mathbb{N}$, the cardinality of
`YoungDiagram.paddedBetaSet` at $(\mu, M)$ equals $M$. -/
@[simp, grind =]
theorem card_paddedBetaSet (μ : YoungDiagram) (M : ℕ) :
    #(μ.paddedBetaSet M) = M := by
  rw [paddedBetaSet, Finset.card_image_of_injOn (μ.injOn_betaNumber_range M), Finset.card_range]

/-- At $M = \mu'_0$, the $M$-padded $\beta$-set `YoungDiagram.paddedBetaSet` coincides with the
unpadded first-column $\beta$-set `YoungDiagram.betaSet`. -/
@[simp, grind =]
theorem paddedBetaSet_colLen_zero (μ : YoungDiagram) :
    μ.paddedBetaSet (μ.colLen 0) = μ.betaSet :=
  (betaSet_eq_image_betaNumber μ).symm

/-- For $\mu'_0 \le M$, the inversion count `Finset.invCount` of `YoungDiagram.paddedBetaSet` at
$(\mu, M)$ equals $|\mu|$. -/
theorem invCount_paddedBetaSet {μ : YoungDiagram} {M : ℕ} (hM : μ.colLen 0 ≤ M) :
    (μ.paddedBetaSet M).invCount = μ.card := by
  have hinv := Finset.invCount_add_choose_two (μ.paddedBetaSet M)
  have hsum_img : ∑ b ∈ μ.paddedBetaSet M, b = ∑ i : Fin M, μ.betaNumber M i := by
    rw [paddedBetaSet, Finset.sum_image (μ.injOn_betaNumber_range M),
      Fin.sum_univ_eq_sum_range (μ.betaNumber M) M]
  have hstair : ∑ i : Fin M, (M - 1 - (i : ℕ)) = M.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ M - 1 - i) M, sum_range_sub_one_sub]
  rw [card_paddedBetaSet, hsum_img, μ.sum_betaNumber hM, hstair] at hinv
  omega

/-- The inversion count of the unpadded $\beta$-set $\beta(\mu)$ equals $|\mu|$. -/
@[simp, grind =]
theorem invCount_betaSet (μ : YoungDiagram) : μ.betaSet.invCount = μ.card := by
  rw [← paddedBetaSet_colLen_zero, invCount_paddedBetaSet le_rfl]

/-- Whenever $(i, j) \in \mu$, $\mu'_0 \le M$, and $\mu'_j < M + j$, adding $1$ to the column gap
`YoungDiagram.gapOfCol` gives the hook complement $\beta_i(\mu, M) - h_\mu(i, j) = M + j - \mu'_j$.
-/
theorem gapOfCol_add_one_eq_betaNumber_sub_hookLength {μ : YoungDiagram} {M i j : ℕ}
    (hM : μ.colLen 0 ≤ M) (hc : (i, j) ∈ μ) (hstrict : μ.colLen j < M + j) :
    μ.gapOfCol M j + 1 = μ.betaNumber M i - μ.hookLength (i, j) := by
  have hi : i < M := (lt_colLen_zero_of_mem hc).trans_le hM
  rw [betaNumber_sub_hookLength hi (mem_iff_lt_rowLen.mp hc), gapOfCol_apply]
  omega

/-- For $(i, j) \in \mu$ and $\mu'_0 \le M$, the hook complement
$\beta_i(\mu, M) - h_\mu(i, j) = j + M - \mu'_j$ does not belong to `YoungDiagram.paddedBetaSet` at
$(\mu, M)$. -/
theorem betaNumber_sub_hookLength_notMem_paddedBetaSet {μ : YoungDiagram} {M i j : ℕ}
    (hc : (i, j) ∈ μ) :
    μ.betaNumber M i - μ.hookLength (i, j) ∉ μ.paddedBetaSet M := by
  rw [mem_paddedBetaSet_iff]
  rintro ⟨k, hk, hEq⟩
  exact betaNumber_sub_hookLength_ne_betaNumber (mem_iff_lt_rowLen.mp hc) hk hEq.symm

private theorem card_filter_dvd_hookLength_row_le {μ : YoungDiagram} {M d i : ℕ}
    (hM : μ.colLen 0 ≤ M) (hd : 1 ≤ d) (hi : i < M) :
    #{j ∈ Finset.range (μ.rowLen i) | d ∣ μ.hookLength (i, j)} ≤
      #(Finset.range (μ.betaNumber M i / d) \
        Finset.quotSet d (μ.betaNumber M i % d) (μ.paddedBetaSet M)) := by
  set g : ℕ → ℕ := fun j ↦ μ.betaNumber M i - μ.hookLength (i, j)
  have hg_eq : ∀ {j : ℕ}, j < μ.rowLen i → g j = j + M - μ.colLen j :=
    fun hj ↦ betaNumber_sub_hookLength hi hj
  have hg_add : ∀ {j : ℕ}, j < μ.rowLen i → μ.hookLength (i, j) + g j = μ.betaNumber M i := by
    intro j hj
    rw [hg_eq hj]
    exact hookLength_add_eq_betaNumber ((μ.colLen_anti 0 _ (Nat.zero_le _)).trans hM) hj
  have hmod_eq : ∀ {j : ℕ},
      j ∈ ({j ∈ Finset.range (μ.rowLen i) | d ∣ μ.hookLength (i, j)}) →
        g j % d = μ.betaNumber M i % d := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj_range, k, hk⟩
    have hadd := hg_add (Finset.mem_range.mp hj_range)
    rw [← hadd, hk, mul_comm d k, add_comm, Nat.add_mul_mod_self_right]
  refine Finset.card_le_card_of_injOn (fun j ↦ g j / d) (fun j hj ↦ ?_)
    (fun j₁ hj₁ j₂ hj₂ hq ↦ ?_)
  · have hmod := hmod_eq hj
    rcases Finset.mem_filter.mp hj with ⟨hj_range, k, hk⟩
    have hj' : j < μ.rowLen i := Finset.mem_range.mp hj_range
    have hc : (i, j) ∈ μ := mem_iff_lt_rowLen.mpr hj'
    have hk_pos : 0 < k := by
      have hpos : 0 < μ.hookLength (i, j) := μ.hookLength_pos (i, j)
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [mul_zero] at hk; omega
      · exact Nat.pos_of_ne_zero hk0
    have hadd := hg_add hj'
    rw [hk, mul_comm d k, add_comm] at hadd
    have hdiv : μ.betaNumber M i / d = g j / d + k := by
      rw [← hadd, Nat.add_mul_div_right _ _ hd]
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_range, Finset.mem_quotSet_iff]
    refine ⟨by omega, ?_⟩
    rintro ⟨b', hb'_mem, hb'_mod, hdiv'⟩
    have hb'_eq : b' = g j := by
      rw [← Nat.div_add_mod b' d, ← Nat.div_add_mod (g j) d, hdiv', hb'_mod, hmod]
    exact betaNumber_sub_hookLength_notMem_paddedBetaSet hc (hb'_eq ▸ hb'_mem)
  · dsimp only at hq
    have hj₁' : j₁ < μ.rowLen i := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
    have hj₂' : j₂ < μ.rowLen i := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
    have hg_eq₁₂ : g j₁ = g j₂ := by
      rw [← Nat.div_add_mod (g j₁) d, ← Nat.div_add_mod (g j₂) d, hq, hmod_eq hj₁, hmod_eq hj₂]
    rw [hg_eq hj₁', hg_eq hj₂'] at hg_eq₁₂
    have hcol₁ : μ.colLen j₁ ≤ M := (μ.colLen_anti 0 j₁ j₁.zero_le).trans hM
    have hcol₂ : μ.colLen j₂ ≤ M := (μ.colLen_anti 0 j₂ j₂.zero_le).trans hM
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have := μ.colLen_anti j₁ j₂ hlt.le; omega
    · rfl
    · have := μ.colLen_anti j₂ j₁ hgt.le; omega

/-- **Unweighted hook-length divisibility bound**: for every Young diagram `μ` and every
$d \in \mathbb{N}$ (with $x / 0 = 0$), the number of cells $c \in \mu$ whose hook length is
divisible by $d$ is at most $\lfloor |\mu| / d \rfloor$. -/
theorem card_filter_dvd_hookLength_le (μ : YoungDiagram) (d : ℕ) :
    #{c ∈ μ.cells | d ∣ μ.hookLength c} ≤ μ.card / d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp only [Nat.div_zero, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ h0
    exact (μ.hookLength_pos c).ne' (zero_dvd_iff.mp h0)
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    let M := μ.colLen 0
    rw [μ.card_filter_cells (fun c ↦ d ∣ μ.hookLength c) (le_rfl : μ.colLen 0 ≤ M),
      ← invCount_paddedBetaSet (le_rfl : μ.colLen 0 ≤ M)]
    calc
      (∑ i ∈ Finset.range M, #{j ∈ Finset.range (μ.rowLen i) | d ∣ μ.hookLength (i, j)})
        ≤ ∑ i ∈ Finset.range M,
            #(Finset.range (μ.betaNumber M i / d) \
              Finset.quotSet d (μ.betaNumber M i % d) (μ.paddedBetaSet M)) :=
          Finset.sum_le_sum fun i hi ↦
            card_filter_dvd_hookLength_row_le le_rfl hd (Finset.mem_range.mp hi)
      _ = ∑ b ∈ μ.paddedBetaSet M,
            #(Finset.range (b / d) \ Finset.quotSet d (b % d) (μ.paddedBetaSet M)) := by
          rw [paddedBetaSet, Finset.sum_image (μ.injOn_betaNumber_range M)]
      _ ≤ (μ.paddedBetaSet M).invCount / d :=
          Finset.sum_card_range_div_sdiff_quotSet_le hd (μ.paddedBetaSet M)

/-- **Coprime-weighted hook-length divisibility bound**: for every Young diagram `μ` and
$d, a \in \mathbb{N}$ with $\gcd(d, a) = 1$, the number of cells $c \in \mu$ satisfying
$d \mid h_\mu(c) \cdot a$ is at most $\lfloor |\mu| / d \rfloor$. -/
theorem card_filter_dvd_hookLength_mul_le (μ : YoungDiagram) {d a : ℕ} (hcop : Nat.Coprime d a) :
    #{c ∈ μ.cells | d ∣ μ.hookLength c * a} ≤ μ.card / d := by
  have hfilter : {c ∈ μ.cells | d ∣ μ.hookLength c * a} = {c ∈ μ.cells | d ∣ μ.hookLength c} :=
    Finset.filter_congr fun c _ ↦ ⟨hcop.dvd_of_dvd_mul_right, fun h ↦ dvd_mul_of_dvd_left h a⟩
  rw [hfilter]
  exact μ.card_filter_dvd_hookLength_le d

end YoungDiagram

namespace Nat.Partition

/-- **Unweighted hook-length divisibility bound for partitions**: for every partition
$p \vdash n$ and $d \in \mathbb{N}$, the number of cells of `YoungDiagram.ofPartition p` whose hook
length is divisible by $d$ is at most $\lfloor n / d \rfloor$. -/
theorem card_filter_dvd_hookLength_le {n : ℕ} (p : n.Partition) (d : ℕ) :
    #{c ∈ (YoungDiagram.ofPartition p).cells | d ∣ (YoungDiagram.ofPartition p).hookLength c} ≤
      n / d := by
  simpa [YoungDiagram.card_ofPartition] using
    (YoungDiagram.ofPartition p).card_filter_dvd_hookLength_le d

/-- **Coprime-weighted hook-length divisibility bound for partitions**: for every partition
$p \vdash n$ and $d, a \in \mathbb{N}$ with $\gcd(d, a) = 1$, the number of cells of
`YoungDiagram.ofPartition p` satisfying $d \mid h(c) \cdot a$ is at most $\lfloor n / d \rfloor$. -/
theorem card_filter_dvd_hookLength_mul_le {n d a : ℕ} (p : n.Partition) (hcop : Nat.Coprime d a) :
    #{c ∈ (YoungDiagram.ofPartition p).cells |
      d ∣ (YoungDiagram.ofPartition p).hookLength c * a} ≤ n / d := by
  simpa [YoungDiagram.card_ofPartition] using
    (YoungDiagram.ofPartition p).card_filter_dvd_hookLength_mul_le hcop

end Nat.Partition

end
