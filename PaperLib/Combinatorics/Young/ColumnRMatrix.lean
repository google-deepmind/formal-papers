module

public import PaperLib.Combinatorics.Young.SymplecticTableau

/-!
# Combinatorial R-Matrix on Single-Column Bounded Semistandard Tableaux

This module formalizes the Nakayashiki–Yamada (1997) combinatorial $R$-matrix on single-column
bounded semistandard Young tableaux (`TauCeti.BoundedSSYT m (YoungDiagram.vertical k)`), together
with its order-reversal duality, involution law, and specialized identities (Watanabe 2025,
Section 4.1):

1. **Greedy cyclic pairing (`nyPickMin`, `nyPickMax`, `nyRemainMin`, `nyRemainMax`)**: iterative
   cyclic matching of elements of one finite set against a pool, proved permutation-invariant via
   pairwise commutation (`nyPickMin_comm`, `nyPickMax_comm`) and dual under order reversal
   `revFinset m` (`nyRemainMax_revFinset`).
2. **Finset combinatorial $R$-matrix (`columnRMatrixFinset`)**: maps `(a, b)` to
   `(a ∪ b'', b \ b'')` when `|a| ≤ |b|` and `(a \ a'', b ∪ a'')` when `|b| < |a|`, preserving
   cardinality swap, union containment, order-reversal duality (`columnRMatrixFinset_rev`),
   common-element cancellation (`columnRMatrixFinset_erase_mem`), and involutivity
   (`columnRMatrixFinset_involutive`), plus the subset swap, complement-max, complement-prefix, and
   camel identities.
3. **Lifted tableau combinatorial $R$-matrix (`columnRMatrix`, `columnRMatrixEquiv`)**: lifts
   `columnRMatrixFinset` via `SymplecticTableau.ofColFinset` to pairs of single-column bounded
   tableaux, together with concrete witnesses at $m = 4$.

## Main declarations

- `SymplecticTableau.nyPickMinVal`, `SymplecticTableau.nyPickMin`, `SymplecticTableau.nyRemainMin`,
  `SymplecticTableau.nyPickMaxVal`, `SymplecticTableau.nyPickMax`, `SymplecticTableau.nyRemainMax`:
  greedy cyclic pairing operations.
- `SymplecticTableau.revFinset`, `SymplecticTableau.columnRMatrixFinset`: order-reversal
  involution and finite-set combinatorial $R$-matrix.
- `SymplecticTableau.columnRMatrix`, `SymplecticTableau.columnRMatrixEquiv`: combinatorial
  $R$-matrix and equivalence on `TauCeti.BoundedSSYT m (YoungDiagram.vertical k)`.
- `SymplecticTableau.columnRMatrix_involutive`, `SymplecticTableau.columnRMatrix_eq_swap_of_subset`,
  `SymplecticTableau.columnRMatrix_complement_max`,
  `SymplecticTableau.columnRMatrix_complement_prefix`, `SymplecticTableau.columnRMatrix_camel`,
  `SymplecticTableau.columnRMatrix_camel_inv`: involution law and Watanabe's Section 4.1
  identities.

## References

* Olga Azenhas, *The inverse reduction map of a symplectic column by decreasing the rank by
  one*, arXiv:2607.25976 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SymplecticTableau

open Finset
open TauCeti (BoundedSSYT)
open YoungDiagram (vertical)

/-! ### Part 1: Greedy cyclic pairing and order-reversal duality -/

/-- Cyclically picks the smallest element of `pool` at least `x`, wrapping to `pool.min'`, or `0`
if `pool` is empty. -/
def nyPickMinVal (x : ℕ) (pool : Finset ℕ) : ℕ :=
  if h1 : (pool.filter (x ≤ ·)).Nonempty then (pool.filter (x ≤ ·)).min' h1
  else if h2 : pool.Nonempty then pool.min' h2 else 0

/-- Removes `nyPickMinVal x pool` from `pool`. -/
def nyPickMin (x : ℕ) (pool : Finset ℕ) : Finset ℕ :=
  pool.erase (nyPickMinVal x pool)

/-- Iterates `nyPickMin` along `xs`, returning the unpaired remainder of `pool`. -/
def nyRemainMin (xs : List ℕ) (p : Finset ℕ) : Finset ℕ :=
  xs.foldl (fun q x ↦ nyPickMin x q) p

@[simp, grind =]
theorem nyRemainMin_nil (p : Finset ℕ) : nyRemainMin [] p = p := rfl

@[simp, grind =]
theorem nyRemainMin_cons (x : ℕ) (xs : List ℕ) (p : Finset ℕ) :
    nyRemainMin (x :: xs) p = nyRemainMin xs (nyPickMin x p) := rfl

/-- Cyclically picks the largest element of `pool` at most `y`, wrapping to `pool.max'`, or `0` if
`pool` is empty. -/
def nyPickMaxVal (y : ℕ) (pool : Finset ℕ) : ℕ :=
  if h1 : (pool.filter (· ≤ y)).Nonempty then (pool.filter (· ≤ y)).max' h1
  else if h2 : pool.Nonempty then pool.max' h2 else 0

/-- Removes `nyPickMaxVal y pool` from `pool`. -/
def nyPickMax (y : ℕ) (pool : Finset ℕ) : Finset ℕ :=
  pool.erase (nyPickMaxVal y pool)

/-- Iterates `nyPickMax` along `ys`, returning the unpaired remainder of `pool`. -/
def nyRemainMax (ys : List ℕ) (p : Finset ℕ) : Finset ℕ :=
  ys.foldl (fun q y ↦ nyPickMax y q) p

@[simp, grind =]
theorem nyRemainMax_nil (p : Finset ℕ) : nyRemainMax [] p = p := rfl

@[simp, grind =]
theorem nyRemainMax_cons (y : ℕ) (ys : List ℕ) (p : Finset ℕ) :
    nyRemainMax (y :: ys) p = nyRemainMax ys (nyPickMax y p) := rfl

private theorem foldl_erase_sub (k : ℕ → Finset ℕ → ℕ) : ∀ (xs : List ℕ) (p : Finset ℕ),
    xs.foldl (fun q x ↦ q.erase (k x q)) p ⊆ p
  | [], _ => Subset.rfl
  | _ :: xs, _ => (foldl_erase_sub k xs _).trans (erase_subset _ _)

private theorem foldl_erase_card (k : ℕ → Finset ℕ → ℕ)
    (hm : ∀ x {q : Finset ℕ}, q.Nonempty → k x q ∈ q) :
    ∀ (xs : List ℕ) (p : Finset ℕ),
      (xs.foldl (fun q x ↦ q.erase (k x q)) p).card = p.card - xs.length
  | [], _ => by simp
  | x :: xs, p => by
    rw [List.foldl_cons, foldl_erase_card k hm]
    rcases p.eq_empty_or_nonempty with rfl | hp
    · simp
    · rw [card_erase_of_mem (hm x hp), List.length_cons]
      omega

private theorem foldl_erase_not_mem (k : ℕ → Finset ℕ → ℕ)
    (hf : ∀ x (q : Finset ℕ), x ∈ q → k x q = x) :
    ∀ {x : ℕ} {xs : List ℕ} {p : Finset ℕ},
      x ∈ xs → x ∉ xs.foldl (fun q y ↦ q.erase (k y q)) p
  | _, [], _, hx => by simp at hx
  | x, _ :: ys, p, hx => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · intro hm
      have hs := foldl_erase_sub k ys _ hm
      by_cases hp : x ∈ p
      · rw [hf x p hp] at hs
        exact (mem_erase.mp hs).1 rfl
      · exact hp (erase_subset _ _ hs)
    · exact foldl_erase_not_mem k hf hys

private theorem foldl_erase_of_sub (k : ℕ → Finset ℕ → ℕ)
    (hf : ∀ x (q : Finset ℕ), x ∈ q → k x q = x) :
    ∀ {xs : List ℕ} {p : Finset ℕ},
      xs.Nodup → xs.toFinset ⊆ p → xs.foldl (fun q x ↦ q.erase (k x q)) p = p \ xs.toFinset
  | [], _, _, _ => by simp
  | x :: xs, p, hnd, hsub => by
    rcases List.nodup_cons.mp hnd with ⟨hxns, hnd'⟩
    have hx : x ∈ p := hsub (by simp)
    rw [List.foldl_cons, hf x p hx, foldl_erase_of_sub k hf hnd' fun y hy ↦ mem_erase.mpr
      ⟨fun h ↦ hxns (by rwa [← h, ← List.mem_toFinset]), hsub (by simp [hy])⟩]
    ext y
    by_cases hyx : y = x <;> simp [hyx, hx]

private theorem foldl_erase_perm (k : ℕ → Finset ℕ → ℕ)
    (hc : ∀ x y (q : Finset ℕ),
      (q.erase (k y q)).erase (k x (q.erase (k y q))) =
        (q.erase (k x q)).erase (k y (q.erase (k x q))))
    {xs ys : List ℕ} (hp : xs.Perm ys) (p : Finset ℕ) :
    xs.foldl (fun q x ↦ q.erase (k x q)) p = ys.foldl (fun q x ↦ q.erase (k x q)) p := by
  induction hp generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap _ _ _ => simp only [List.foldl_cons, hc]
  | trans _ _ ih1 ih2 => exact (ih1 p).trans (ih2 p)

private theorem nyPickMinVal_mem (x : ℕ) {p : Finset ℕ} (hp : p.Nonempty) :
    nyPickMinVal x p ∈ p := by
  by_cases h1 : (p.filter (x ≤ ·)).Nonempty
  · simp only [nyPickMinVal, h1, ↓reduceDIte]
    exact filter_subset _ _ ((p.filter _).min'_mem h1)
  · simp only [nyPickMinVal, h1, hp, ↓reduceDIte]
    exact p.min'_mem hp

private theorem nyPickMinVal_ge {x y : ℕ} {p : Finset ℕ} (hy : y ∈ p) (hxy : x ≤ y)
    (hm : ∀ u ∈ p, x ≤ u → y ≤ u) : nyPickMinVal x p = y := by
  have h1 : (p.filter (x ≤ ·)).Nonempty := ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
  simp only [nyPickMinVal, h1, ↓reduceDIte]
  exact le_antisymm (min'_le _ _ (mem_filter.mpr ⟨hy, hxy⟩))
    (le_min' _ _ _ fun u hu ↦ hm u (mem_filter.mp hu).1 (mem_filter.mp hu).2)

private theorem nyPickMinVal_lt {x y : ℕ} {p : Finset ℕ} (hy : y ∈ p) (hlt : ∀ u ∈ p, u < x)
    (hm : ∀ u ∈ p, y ≤ u) : nyPickMinVal x p = y := by
  have h1 : ¬ (p.filter (x ≤ ·)).Nonempty :=
    fun ⟨u, hu⟩ ↦ not_le_of_gt (hlt u (mem_filter.mp hu).1) (mem_filter.mp hu).2
  simp only [nyPickMinVal, h1, show p.Nonempty from ⟨y, hy⟩, ↓reduceDIte]
  exact le_antisymm (min'_le _ _ hy) (le_min' _ _ _ hm)

private theorem nyPickMinVal_self {x : ℕ} {p : Finset ℕ} (hx : x ∈ p) :
    nyPickMinVal x p = x :=
  nyPickMinVal_ge hx le_rfl fun _ _ h ↦ h

/-- Removing the element selected by `nyPickMin` yields a subset of `p`. -/
theorem nyPickMin_subset (x : ℕ) (p : Finset ℕ) : nyPickMin x p ⊆ p := erase_subset _ _

/-- Iterating `nyPickMin` along `xs` yields a subset of `p`. -/
theorem nyRemainMin_subset (xs : List ℕ) (p : Finset ℕ) : nyRemainMin xs p ⊆ p :=
  foldl_erase_sub nyPickMinVal xs p

/-- Cardinality of the unpaired remainder `nyRemainMin xs p`. -/
theorem card_nyRemainMin (xs : List ℕ) (p : Finset ℕ) :
    (nyRemainMin xs p).card = p.card - xs.length :=
  foldl_erase_card _ nyPickMinVal_mem xs p

/-- Elements of `a` never remain in `nyRemainMin (a.sort (· ≤ ·)) p`. -/
theorem disjoint_nyRemainMin (a p : Finset ℕ) :
    Disjoint a (nyRemainMin (a.sort (· ≤ ·)) p) :=
  disjoint_left.mpr fun _ hx ↦
    foldl_erase_not_mem nyPickMinVal (fun _ _ h ↦ nyPickMinVal_self h) ((mem_sort _).mpr hx)

private theorem nyPickMinVal_erase_ne {x y : ℕ} {p : Finset ℕ} (hp : p.Nonempty)
    (hne : nyPickMinVal x p ≠ y) : nyPickMinVal x (p.erase y) = nyPickMinVal x p := by
  by_cases h1 : (p.filter (x ≤ ·)).Nonempty
  · have hm := mem_filter.mp ((p.filter (x ≤ ·)).min'_mem h1)
    simp only [nyPickMinVal, h1, ↓reduceDIte] at hne ⊢
    exact nyPickMinVal_ge (mem_erase.mpr ⟨hne, hm.1⟩) hm.2 fun u hu hxu ↦
      min'_le _ _ (mem_filter.mpr ⟨erase_subset _ _ hu, hxu⟩)
  · simp only [nyPickMinVal, h1, hp, ↓reduceDIte] at hne ⊢
    exact nyPickMinVal_lt (mem_erase.mpr ⟨hne, p.min'_mem hp⟩) (fun u hu ↦ not_le.mp fun h ↦
      h1 ⟨u, mem_filter.mpr ⟨erase_subset _ _ hu, h⟩⟩)
      fun u hu ↦ p.min'_le _ (erase_subset _ _ hu)

private theorem nyPickMin_comm_le {x y : ℕ} (hxy : x ≤ y) (p : Finset ℕ) :
    nyPickMin x (nyPickMin y p) = nyPickMin y (nyPickMin x p) := by
  simp only [nyPickMin]
  rcases p.eq_empty_or_nonempty with rfl | hp
  · simp
  set s := nyPickMinVal x p
  set t := nyPickMinVal y p
  by_cases hst : s = t
  · rw [← hst]
    rcases (p.erase s).eq_empty_or_nonempty with he | he
    · simp [he]
    congr 1
    by_cases h1y : (p.filter (y ≤ ·)).Nonempty
    · have hys : y ≤ s := by
        rw [hst]
        simp only [t, nyPickMinVal, h1y, ↓reduceDIte]
        exact (mem_filter.mp ((p.filter _).min'_mem h1y)).2
      have hflt : (p.erase s).filter (x ≤ ·) = (p.erase s).filter (y ≤ ·) := by
        ext u
        simp only [mem_filter, mem_erase]
        refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, hys.trans ?_⟩,
          fun ⟨h, hy⟩ ↦ ⟨h, hxy.trans hy⟩⟩
        have h1x : (p.filter (x ≤ ·)).Nonempty := ⟨u, mem_filter.mpr ⟨h2, h3⟩⟩
        simpa only [s, nyPickMinVal, h1x, ↓reduceDIte] using min'_le _ u (mem_filter.mpr ⟨h2, h3⟩)
      simp only [nyPickMinVal, hflt]
    · rw [nyPickMinVal_lt ((p.erase s).min'_mem he) (fun u hu ↦ not_le.mp fun h ↦
        h1y ⟨u, mem_filter.mpr ⟨erase_subset _ _ hu, h⟩⟩) fun _ hu ↦ min'_le _ _ hu]
      by_cases hfx : ((p.erase s).filter (x ≤ ·)).Nonempty
      · have h1x : (p.filter (x ≤ ·)).Nonempty := let ⟨u, hu⟩ := hfx
          ⟨u, mem_filter.mpr ⟨erase_subset _ _ (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩⟩
        have hm : p.min' hp = s := by
          rw [hst]
          simp only [t, nyPickMinVal, h1y, hp, ↓reduceDIte]
        have hx : x ≤ s := by
          simp only [s, nyPickMinVal, h1x, ↓reduceDIte]
          exact (mem_filter.mp ((p.filter _).min'_mem h1x)).2
        exact nyPickMinVal_ge ((p.erase s).min'_mem he) ((hx.trans_eq hm.symm).trans
          (p.min'_le _ (erase_subset _ _ ((p.erase s).min'_mem he)))) fun _ hu _ ↦ min'_le _ _ hu
      · simp only [nyPickMinVal, hfx, he, ↓reduceDIte]
  · rw [nyPickMinVal_erase_ne hp (Ne.symm hst), nyPickMinVal_erase_ne hp hst, erase_right_comm]

/-- Pairwise commutation of `nyPickMin`. -/
theorem nyPickMin_comm (x y : ℕ) (pool : Finset ℕ) :
    nyPickMin x (nyPickMin y pool) = nyPickMin y (nyPickMin x pool) := by
  rcases le_total x y with h | h
  exacts [nyPickMin_comm_le h pool, (nyPickMin_comm_le h pool).symm]

/-- `nyRemainMin` is invariant under list permutations. -/
theorem nyRemainMin_perm {xs ys : List ℕ} (hp : xs.Perm ys) (pool : Finset ℕ) :
    nyRemainMin xs pool = nyRemainMin ys pool :=
  foldl_erase_perm _ nyPickMin_comm hp pool

/-- Order-reversal involution `x ↦ m - 1 - x` on subsets of `Finset.range m`. -/
def revFinset (m : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.image (fun x ↦ m - 1 - x)

/-- Membership criterion for `revFinset m s`. -/
theorem mem_revFinset {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m) {y : ℕ} :
    y ∈ revFinset m s ↔ y < m ∧ m - 1 - y ∈ s := by
  rw [revFinset, mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ have := mem_range.mp (hs hx)
    ⟨by omega, by rwa [← hxy, show m - 1 - (m - 1 - x) = x by omega]⟩,
    fun ⟨_, hm⟩ ↦ ⟨m - 1 - y, hm, by omega⟩⟩

/-- `revFinset m s` stays inside `Finset.range m`. -/
theorem revFinset_subset_range {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m) :
    revFinset m s ⊆ range m :=
  fun _ hy ↦ mem_range.mpr ((mem_revFinset hs).mp hy).1

@[simp, grind =]
theorem revFinset_revFinset {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m) :
    revFinset m (revFinset m s) = s := by
  ext y
  simp only [mem_revFinset (revFinset_subset_range hs), mem_revFinset hs]
  refine ⟨fun ⟨_, _, h3⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rwa [show m - 1 - (m - 1 - y) = y by omega] at h3
  · have := mem_range.mp (hs hy)
    exact ⟨this, by omega, by rwa [show m - 1 - (m - 1 - y) = y by omega]⟩

@[simp, grind =]
theorem card_revFinset {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m) :
    (revFinset m s).card = s.card :=
  card_image_of_injOn fun _ hx _ hy _ ↦ by
    have := mem_range.mp (hs hx)
    have := mem_range.mp (hs hy)
    omega

private theorem max'_revFinset {m : ℕ} {A : Finset ℕ} (hs : A ⊆ range m) (hA : A.Nonempty) :
    (revFinset m A).max' (image_nonempty.mpr hA) = m - 1 - A.min' hA := by
  have := mem_range.mp (hs (A.min'_mem hA))
  have hqm := (mem_revFinset hs).mp ((revFinset m A).max'_mem (image_nonempty.mpr hA))
  have := le_max' (revFinset m A) (m - 1 - A.min' hA) (mem_image.mpr ⟨_, A.min'_mem hA, rfl⟩)
  have := A.min'_le _ hqm.2
  omega

private theorem nyPickMaxVal_revFinset {m x : ℕ} (hx : x < m) {p : Finset ℕ} (hs : p ⊆ range m)
    (hp : p.Nonempty) :
    nyPickMaxVal (m - 1 - x) (revFinset m p) = m - 1 - nyPickMinVal x p := by
  have hflt : (revFinset m p).filter (· ≤ m - 1 - x) = revFinset m (p.filter (x ≤ ·)) := by
    ext y
    simp only [mem_filter, mem_revFinset hs, mem_revFinset ((filter_subset _ _).trans hs)]
    exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2, by omega⟩, fun ⟨h1, h2, _⟩ ↦ ⟨⟨h1, h2⟩, by omega⟩⟩
  by_cases h1 : (p.filter (x ≤ ·)).Nonempty
  · have h1' : ((revFinset m p).filter (· ≤ m - 1 - x)).Nonempty :=
      hflt ▸ image_nonempty.mpr h1
    simp only [nyPickMinVal, nyPickMaxVal, h1, h1', ↓reduceDIte]
    convert max'_revFinset ((filter_subset _ _).trans hs) h1 using 1
    simp [hflt]
  · have h1' : ¬ ((revFinset m p).filter (· ≤ m - 1 - x)).Nonempty := by
      rw [hflt, revFinset, image_nonempty]
      exact h1
    have hne : (revFinset m p).Nonempty := image_nonempty.mpr hp
    simp only [nyPickMinVal, nyPickMaxVal, h1, h1', hp, hne, ↓reduceDIte]
    exact max'_revFinset hs hp

/-- Order-reversal duality between `nyPickMax` and `nyPickMin`. -/
theorem nyPickMax_revFinset {m x : ℕ} (hx : x < m) {pool : Finset ℕ} (hs : pool ⊆ range m) :
    nyPickMax (m - 1 - x) (revFinset m pool) = revFinset m (nyPickMin x pool) := by
  rcases pool.eq_empty_or_nonempty with rfl | hp
  · simp [nyPickMax, nyPickMin, revFinset]
  rw [nyPickMax, nyPickMaxVal_revFinset hx hs hp, nyPickMin]
  have := mem_range.mp (hs (nyPickMinVal_mem x hp))
  ext y
  simp only [mem_erase, mem_revFinset ((erase_subset _ _).trans hs), mem_revFinset hs]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, fun h ↦ h1 (by omega), h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun h ↦ h2 (by omega), h1, h3⟩⟩

/-- Order-reversal duality between `nyRemainMax` and `nyRemainMin`. -/
theorem nyRemainMax_revFinset {m : ℕ} {xs : List ℕ} (hxs : ∀ x ∈ xs, x < m) {pool : Finset ℕ}
    (hs : pool ⊆ range m) :
    nyRemainMax (xs.map (m - 1 - ·)) (revFinset m pool) =
      revFinset m (nyRemainMin xs pool) := by
  induction xs generalizing pool with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, nyRemainMax_cons, nyRemainMin_cons,
      nyPickMax_revFinset (hxs x List.mem_cons_self) hs]
    exact ih (fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)) ((nyPickMin_subset x pool).trans hs)

private theorem nyPickMaxVal_mem (y : ℕ) {p : Finset ℕ} (hp : p.Nonempty) :
    nyPickMaxVal y p ∈ p := by
  by_cases h1 : (p.filter (· ≤ y)).Nonempty
  · simp only [nyPickMaxVal, h1, ↓reduceDIte]
    exact filter_subset _ _ ((p.filter _).max'_mem h1)
  · simp only [nyPickMaxVal, h1, hp, ↓reduceDIte]
    exact p.max'_mem hp

private theorem nyPickMaxVal_le {x y : ℕ} {p : Finset ℕ} (hx : x ∈ p) (hxy : x ≤ y)
    (hm : ∀ u ∈ p, u ≤ y → u ≤ x) : nyPickMaxVal y p = x := by
  have h1 : (p.filter (· ≤ y)).Nonempty := ⟨x, mem_filter.mpr ⟨hx, hxy⟩⟩
  simp only [nyPickMaxVal, h1, ↓reduceDIte]
  exact le_antisymm (max'_le _ _ _ fun u hu ↦ hm u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
    (le_max' _ _ (mem_filter.mpr ⟨hx, hxy⟩))

private theorem nyPickMaxVal_gt {x y : ℕ} {p : Finset ℕ} (hx : x ∈ p) (hgt : ∀ u ∈ p, y < u)
    (hm : ∀ u ∈ p, u ≤ x) : nyPickMaxVal y p = x := by
  have h1 : ¬ (p.filter (· ≤ y)).Nonempty :=
    fun ⟨u, hu⟩ ↦ not_le_of_gt (hgt u (mem_filter.mp hu).1) (mem_filter.mp hu).2
  simp only [nyPickMaxVal, h1, show p.Nonempty from ⟨x, hx⟩, ↓reduceDIte]
  exact le_antisymm (max'_le _ _ _ hm) (le_max' _ _ hx)

private theorem nyPickMaxVal_self {y : ℕ} {p : Finset ℕ} (hy : y ∈ p) :
    nyPickMaxVal y p = y :=
  nyPickMaxVal_le hy le_rfl fun _ _ h ↦ h

/-- Removing the element selected by `nyPickMax` yields a subset of `p`. -/
theorem nyPickMax_subset (y : ℕ) (p : Finset ℕ) : nyPickMax y p ⊆ p := erase_subset _ _

/-- Iterating `nyPickMax` along `ys` yields a subset of `p`. -/
theorem nyRemainMax_subset (ys : List ℕ) (p : Finset ℕ) : nyRemainMax ys p ⊆ p :=
  foldl_erase_sub nyPickMaxVal ys p

/-- Cardinality of the unpaired remainder `nyRemainMax ys p`. -/
theorem card_nyRemainMax (ys : List ℕ) (p : Finset ℕ) :
    (nyRemainMax ys p).card = p.card - ys.length :=
  foldl_erase_card _ nyPickMaxVal_mem ys p

private theorem subset_range_sup {s : Finset ℕ} {m : ℕ} (h : s.sup id < m) : s ⊆ range m :=
  fun _ hx ↦ mem_range.mpr (lt_of_le_of_lt (le_sup (f := id) hx) h)

/-- Pairwise commutation of `nyPickMax` (via order-reversal duality from `nyPickMin_comm`). -/
theorem nyPickMax_comm (x y : ℕ) (pool : Finset ℕ) :
    nyPickMax x (nyPickMax y pool) = nyPickMax y (nyPickMax x pool) := by
  let m := max (max x y) (pool.sup id) + 1
  have hp : pool ⊆ range m := subset_range_sup (by omega)
  have hrev : ∀ z q, z < m → q ⊆ range m →
      nyPickMax z q = revFinset m (nyPickMin (m - 1 - z) (revFinset m q)) := fun z q _ hq ↦ by
    simpa [show m - 1 - (m - 1 - z) = z by omega, revFinset_revFinset hq] using
      nyPickMax_revFinset (by omega : m - 1 - z < m) (revFinset_subset_range hq)
  rw [hrev _ _ (by omega) ((nyPickMax_subset _ _).trans hp), hrev _ _ (by omega) hp,
    hrev _ _ (by omega) ((nyPickMax_subset _ _).trans hp), hrev _ _ (by omega) hp,
    revFinset_revFinset ((nyPickMin_subset _ _).trans (revFinset_subset_range hp)),
    revFinset_revFinset ((nyPickMin_subset _ _).trans (revFinset_subset_range hp)), nyPickMin_comm]

/-- `nyRemainMax` is invariant under list permutations. -/
theorem nyRemainMax_perm {xs ys : List ℕ} (hp : xs.Perm ys) (pool : Finset ℕ) :
    nyRemainMax xs pool = nyRemainMax ys pool :=
  foldl_erase_perm _ nyPickMax_comm hp pool

/-- Elements of `b` never remain in `nyRemainMax (b.sort (· ≤ ·)) p`. -/
theorem disjoint_nyRemainMax (b p : Finset ℕ) :
    Disjoint b (nyRemainMax (b.sort (· ≤ ·)) p) :=
  disjoint_left.mpr fun _ hx ↦
    foldl_erase_not_mem nyPickMaxVal (fun _ _ h ↦ nyPickMaxVal_self h) ((mem_sort _).mpr hx)

/-! ### Part 2: Combinatorial R-matrix on `Finset ℕ` -/

/-- The Nakayashiki–Yamada combinatorial $R$-matrix on pairs of finite subsets of $\mathbb{N}$. -/
def columnRMatrixFinset (a b : Finset ℕ) : Finset ℕ × Finset ℕ :=
  if a.card ≤ b.card then
    let b'' := nyRemainMin (a.sort (· ≤ ·)) b
    (a ∪ b'', b \ b'')
  else
    let a'' := nyRemainMax (b.sort (· ≤ ·)) a
    (a \ a'', b ∪ a'')

/-- Definitional formula for `columnRMatrixFinset`. -/
theorem columnRMatrixFinset_def (a b : Finset ℕ) :
    columnRMatrixFinset a b =
      if a.card ≤ b.card then
        let b'' := nyRemainMin (a.sort (· ≤ ·)) b
        (a ∪ b'', b \ b'')
      else
        let a'' := nyRemainMax (b.sort (· ≤ ·)) a
        (a \ a'', b ∪ a'') := rfl

/-- The first output component of `columnRMatrixFinset a b` is contained in `a ∪ b`. -/
theorem columnRMatrixFinset_fst_subset (a b : Finset ℕ) :
    (columnRMatrixFinset a b).1 ⊆ a ∪ b := by
  rw [columnRMatrixFinset_def]
  split_ifs
  exacts [union_subset subset_union_left ((nyRemainMin_subset _ _).trans subset_union_right),
    sdiff_subset.trans subset_union_left]

/-- The second output component of `columnRMatrixFinset a b` is contained in `a ∪ b`. -/
theorem columnRMatrixFinset_snd_subset (a b : Finset ℕ) :
    (columnRMatrixFinset a b).2 ⊆ a ∪ b := by
  rw [columnRMatrixFinset_def]
  split_ifs
  exacts [sdiff_subset.trans subset_union_right,
    union_subset subset_union_right ((nyRemainMax_subset _ _).trans subset_union_left)]

@[simp, grind =]
theorem columnRMatrixFinset_fst_card (a b : Finset ℕ) :
    (columnRMatrixFinset a b).1.card = b.card := by
  rw [columnRMatrixFinset_def]
  split_ifs
  · rw [card_union_of_disjoint (disjoint_nyRemainMin a b), card_nyRemainMin, length_sort]
    omega
  · rw [card_sdiff_of_subset (nyRemainMax_subset _ _), card_nyRemainMax, length_sort]
    omega

@[simp, grind =]
theorem columnRMatrixFinset_snd_card (a b : Finset ℕ) :
    (columnRMatrixFinset a b).2.card = a.card := by
  rw [columnRMatrixFinset_def]
  split_ifs
  · rw [card_sdiff_of_subset (nyRemainMin_subset _ _), card_nyRemainMin, length_sort]
    omega
  · rw [card_union_of_disjoint (disjoint_nyRemainMax b a), card_nyRemainMax, length_sort]
    omega

/-- Equal-cardinality columns are fixed by `columnRMatrixFinset`. -/
theorem columnRMatrixFinset_eq_self_of_card_eq {a b : Finset ℕ} (hc : a.card = b.card) :
    columnRMatrixFinset a b = (a, b) := by
  have he : nyRemainMin (a.sort (· ≤ ·)) b = ∅ :=
    card_eq_zero.mp (by rw [card_nyRemainMin, length_sort, hc, Nat.sub_self])
  simp [columnRMatrixFinset_def, hc.le, he]

private theorem columnRMatrixFinset_of_ge {a b : Finset ℕ} (hle : b.card ≤ a.card) :
    columnRMatrixFinset a b =
      (a \ nyRemainMax (b.sort (· ≤ ·)) a, b ∪ nyRemainMax (b.sort (· ≤ ·)) a) := by
  rcases eq_or_lt_of_le hle with hc | hlt
  · have he : nyRemainMax (b.sort (· ≤ ·)) a = ∅ :=
      card_eq_zero.mp (by rw [card_nyRemainMax, length_sort, hc, Nat.sub_self])
    simp [columnRMatrixFinset_eq_self_of_card_eq hc.symm, he]
  · simp [columnRMatrixFinset_def, not_le.mpr hlt]

@[simp, grind =]
theorem columnRMatrixFinset_self (a : Finset ℕ) :
    columnRMatrixFinset a a = (a, a) :=
  columnRMatrixFinset_eq_self_of_card_eq rfl

@[simp, grind =]
theorem columnRMatrixFinset_empty_left (b : Finset ℕ) :
    columnRMatrixFinset ∅ b = (b, ∅) := by
  simp [columnRMatrixFinset_def]

@[simp, grind =]
theorem columnRMatrixFinset_empty_right (a : Finset ℕ) :
    columnRMatrixFinset a ∅ = (∅, a) := by
  rw [columnRMatrixFinset_of_ge (Nat.zero_le _)]
  simp

private theorem sort_perm_cons_erase {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    (s.sort (· ≤ ·)).Perm (x :: (s.erase x).sort (· ≤ ·)) :=
  List.perm_of_nodup_nodup_toFinset_eq (s.sort_nodup _)
    (by simp [sort_nodup, mem_sort]) (by ext y; simp [hx])

private theorem sort_revFinset_perm {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m) :
    ((revFinset m s).sort (· ≤ ·)).Perm ((s.sort (· ≤ ·)).map (m - 1 - ·)) := by
  refine List.perm_of_nodup_nodup_toFinset_eq ((revFinset m s).sort_nodup _)
    ((s.sort_nodup _).map_on fun _ hx _ hy _ ↦ ?_) ?_
  · have := mem_range.mp (hs ((mem_sort _).mp hx))
    have := mem_range.mp (hs ((mem_sort _).mp hy))
    omega
  · ext y
    rw [List.mem_toFinset, mem_sort, mem_revFinset hs, List.mem_toFinset, List.mem_map]
    refine ⟨fun ⟨_, h2⟩ ↦ ⟨m - 1 - y, (mem_sort _).mpr h2, by omega⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
    have := mem_range.mp (hs ((mem_sort _).mp hx))
    exact ⟨by omega, by rwa [← hxy, show m - 1 - (m - 1 - x) = x by omega, ← mem_sort (· ≤ ·)]⟩

private theorem columnRMatrixFinset_rev_lt {m : ℕ} {a b : Finset ℕ} (ha : a ⊆ range m)
    (hb : b ⊆ range m) (hlt : a.card < b.card) :
    columnRMatrixFinset (revFinset m b) (revFinset m a) =
      (revFinset m (columnRMatrixFinset a b).2, revFinset m (columnRMatrixFinset a b).1) := by
  have h2 : ¬ (revFinset m b).card ≤ (revFinset m a).card := by
    rw [card_revFinset hb, card_revFinset ha]
    omega
  simp only [columnRMatrixFinset_def, hlt.le, h2, ↓reduceIte]
  have hrem : nyRemainMax ((revFinset m a).sort (· ≤ ·)) (revFinset m b) =
      revFinset m (nyRemainMin (a.sort (· ≤ ·)) b) :=
    (nyRemainMax_perm (sort_revFinset_perm ha) _).trans
      (nyRemainMax_revFinset (fun _ hx ↦ mem_range.mp (ha ((mem_sort _).mp hx))) hb)
  have hsdiff : revFinset m (b \ nyRemainMin (a.sort (· ≤ ·)) b) =
      revFinset m b \ revFinset m (nyRemainMin (a.sort (· ≤ ·)) b) := by
    ext y
    simp only [mem_sdiff, mem_revFinset (sdiff_subset.trans hb),
      mem_revFinset hb, mem_revFinset ((nyRemainMin_subset _ _).trans hb)]
    tauto
  rw [hrem, ← hsdiff]
  simp only [revFinset, image_union]

/-- Order-reversal duality of `columnRMatrixFinset`. -/
theorem columnRMatrixFinset_rev {m : ℕ} {a b : Finset ℕ} (ha : a ⊆ range m) (hb : b ⊆ range m) :
    columnRMatrixFinset (revFinset m b) (revFinset m a) =
      (revFinset m (columnRMatrixFinset a b).2, revFinset m (columnRMatrixFinset a b).1) := by
  rcases lt_trichotomy a.card b.card with hlt | heq | hgt
  · exact columnRMatrixFinset_rev_lt ha hb hlt
  · rw [columnRMatrixFinset_eq_self_of_card_eq heq,
      columnRMatrixFinset_eq_self_of_card_eq (by rw [card_revFinset hb, card_revFinset ha, heq])]
  · have hinv := columnRMatrixFinset_rev_lt (revFinset_subset_range hb) (revFinset_subset_range ha)
      (by rw [card_revFinset hb, card_revFinset ha]; exact hgt)
    rw [revFinset_revFinset ha, revFinset_revFinset hb] at hinv
    have hu := union_subset (revFinset_subset_range hb) (revFinset_subset_range ha)
    have h1 := congrArg (fun p ↦ (revFinset m p.2, revFinset m p.1)) hinv.symm
    dsimp only at h1
    rwa [revFinset_revFinset ((columnRMatrixFinset_fst_subset _ _).trans hu),
      revFinset_revFinset ((columnRMatrixFinset_snd_subset _ _).trans hu)] at h1

/-- Common-element cancellation for `columnRMatrixFinset`. -/
theorem columnRMatrixFinset_erase_mem {a b : Finset ℕ} {x : ℕ} (hxa : x ∈ a) (hxb : x ∈ b) :
    columnRMatrixFinset a b =
      (insert x (columnRMatrixFinset (a.erase x) (b.erase x)).1,
        insert x (columnRMatrixFinset (a.erase x) (b.erase x)).2) := by
  have hc : (a.erase x).card ≤ (b.erase x).card ↔ a.card ≤ b.card := by
    rw [card_erase_of_mem hxa, card_erase_of_mem hxb]
    have := card_pos.mpr ⟨x, hxa⟩
    have := card_pos.mpr ⟨x, hxb⟩
    omega
  rw [columnRMatrixFinset_def, columnRMatrixFinset_def]
  by_cases hle : a.card ≤ b.card
  · simp only [hle, hc.mpr hle, ↓reduceIte]
    rw [nyRemainMin_perm (sort_perm_cons_erase hxa), nyRemainMin_cons, nyPickMin,
      nyPickMinVal_self hxb]
    have hx : x ∉ nyRemainMin ((a.erase x).sort (· ≤ ·)) (b.erase x) :=
      fun h ↦ (mem_erase.mp (nyRemainMin_subset _ _ h)).1 rfl
    refine Prod.ext ?_ ?_ <;> ext y <;> by_cases hy : y = x <;> simp [hy, hxa, hxb, hx]
  · simp only [hle, mt hc.mp hle, ↓reduceIte]
    rw [nyRemainMax_perm (sort_perm_cons_erase hxb), nyRemainMax_cons, nyPickMax,
      nyPickMaxVal_self hxa]
    have hx : x ∉ nyRemainMax ((b.erase x).sort (· ≤ ·)) (a.erase x) :=
      fun h ↦ (mem_erase.mp (nyRemainMax_subset _ _ h)).1 rfl
    refine Prod.ext ?_ ?_ <;> ext y <;> by_cases hy : y = x <;> simp [hy, hxa, hxb, hx]

private theorem nyRemainMax_nyRemainMin :
    ∀ n (a b : Finset ℕ), a.card = n → a.card ≤ b.card →
      nyRemainMax ((b \ nyRemainMin (a.sort (· ≤ ·)) b).sort (· ≤ ·))
        (a ∪ nyRemainMin (a.sort (· ≤ ·)) b) = nyRemainMin (a.sort (· ≤ ·)) b
  | 0, a, b, ha, _ => by rw [card_eq_zero.mp ha]; simp
  | n + 1, a, b, ha, hle => by
    have hxy : ∃ x ∈ a, ∃ y ∈ b, nyPickMin x b = b.erase y ∧
        ∀ s ⊆ b.erase y, x ∉ s ∧ nyPickMaxVal y (a ∪ s) = x := by
      by_cases hinter : (a ∩ b).Nonempty
      · obtain ⟨x, hx⟩ := hinter
        obtain ⟨hxa, hxb⟩ := mem_inter.mp hx
        exact ⟨x, hxa, x, hxb, by rw [nyPickMin, nyPickMinVal_self hxb], fun s hs ↦
          ⟨fun h ↦ (mem_erase.mp (hs h)).1 rfl, nyPickMaxVal_self (mem_union_left _ hxa)⟩⟩
      · have hd : Disjoint a b :=
          disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hinter)
        have hnd : ∀ {u v}, u ∈ a → v ∈ b → u ≠ v :=
          fun hu hv h ↦ disjoint_left.mp hd hu (h ▸ hv)
        by_cases hlt : ∃ x ∈ a, ∃ y ∈ b, x < y
        · let S := b.filter fun y ↦ ∃ x ∈ a, x < y
          let y := S.min' (let ⟨x, hx, y, hy, h⟩ := hlt; ⟨y, mem_filter.mpr ⟨hy, x, hx, h⟩⟩)
          obtain ⟨hyb, x₀, hx₀, h₀⟩ := mem_filter.mp (S.min'_mem _)
          let x := (a.filter (· < y)).max' ⟨x₀, mem_filter.mpr ⟨hx₀, h₀⟩⟩
          obtain ⟨hxa, hxy⟩ := mem_filter.mp ((a.filter (· < y)).max'_mem _)
          refine ⟨x, hxa, y, hyb, congrArg (b.erase ·) (nyPickMinVal_ge hyb hxy.le fun u hu hxu ↦
            S.min'_le _ (mem_filter.mpr ⟨hu, x, hxa, lt_of_le_of_ne hxu (hnd hxa hu)⟩)),
            fun s hs ↦
            ⟨fun h ↦ disjoint_left.mp hd hxa (erase_subset _ _ (hs h)), nyPickMaxVal_le
              (mem_union_left _ hxa) hxy.le fun u hu huy ↦ (mem_union.mp hu).elim (fun hua ↦
                (a.filter (· < y)).le_max' u (mem_filter.mpr
                  ⟨hua, lt_of_le_of_ne huy (hnd hua hyb)⟩))
                fun hus ↦ by
                  obtain ⟨_, hub⟩ := mem_erase.mp (hs hus)
                  by_contra! hxu
                  exact absurd (S.min'_le u (mem_filter.mpr ⟨hub, x, hxa, hxu⟩)) (by omega)⟩⟩
        · push Not at hlt
          have ha_ne : a.Nonempty := card_pos.mp (by omega)
          have hb_ne : b.Nonempty := card_pos.mp (by omega)
          let x := a.max' ha_ne
          let y := b.min' hb_ne
          have hxa := a.max'_mem ha_ne
          have hyb := b.min'_mem hb_ne
          refine ⟨x, hxa, y, hyb, congrArg (b.erase ·) (nyPickMinVal_lt hyb (fun u hu ↦
            lt_of_le_of_ne (hlt x hxa u hu) (hnd hxa hu).symm) (b.min'_le ·)), fun s hs ↦
            ⟨fun h ↦ disjoint_left.mp hd hxa (erase_subset _ _ (hs h)), nyPickMaxVal_gt
              (mem_union_left _ hxa) (fun u hu ↦ (mem_union.mp hu).elim (fun hua ↦
                lt_of_le_of_ne (hlt u hua y hyb) (hnd hua hyb).symm) fun hus ↦ lt_of_le_of_ne
                (b.min'_le _ (erase_subset _ _ (hs hus))) (mem_erase.mp (hs hus)).1.symm)
              fun u hu ↦ (mem_union.mp hu).elim (a.le_max' u) fun hus ↦ hlt x hxa u
                (erase_subset _ _ (hs hus))⟩⟩
    obtain ⟨x, hxa, y, hyb, hmin, hmax⟩ := hxy
    set b'' := nyRemainMin ((a.erase x).sort (· ≤ ·)) (b.erase y)
    have hy : y ∈ b \ b'' := mem_sdiff.mpr ⟨hyb, fun h ↦ (mem_erase.mp
      (nyRemainMin_subset _ _ h)).1 rfl⟩
    obtain ⟨hxb, hpick⟩ := hmax b'' (nyRemainMin_subset _ _)
    have hsdiff : (b \ b'').erase y = b.erase y \ b'' := by ext; simp [mem_sdiff]; tauto
    rw [nyRemainMin_perm (sort_perm_cons_erase hxa), nyRemainMin_cons, hmin, nyRemainMax_perm
      (sort_perm_cons_erase hy), nyRemainMax_cons, nyPickMax, hpick, erase_union_distrib,
      erase_eq_of_notMem hxb, hsdiff]
    exact nyRemainMax_nyRemainMin n (a.erase x) (b.erase y)
      (by rw [card_erase_of_mem hxa, ha]; rfl)
      (by rw [card_erase_of_mem hxa, card_erase_of_mem hyb]; omega)

private theorem columnRMatrixFinset_involutive_le {a b : Finset ℕ} (hle : a.card ≤ b.card) :
    columnRMatrixFinset (columnRMatrixFinset a b).1 (columnRMatrixFinset a b).2 = (a, b) := by
  set b'' := nyRemainMin (a.sort (· ≤ ·)) b
  have hcd : columnRMatrixFinset a b = (a ∪ b'', b \ b'') := by
    simp only [columnRMatrixFinset_def, hle, ↓reduceIte]
    rfl
  have hge : (b \ b'').card ≤ (a ∪ b'').card := by
    rw [card_union_of_disjoint (disjoint_nyRemainMin a b),
      card_sdiff_of_subset (nyRemainMin_subset _ _), card_nyRemainMin, length_sort]
    omega
  rw [hcd]
  dsimp only
  rw [columnRMatrixFinset_of_ge hge, nyRemainMax_nyRemainMin a.card a b rfl hle]
  exact Prod.ext (union_sdiff_cancel_right (disjoint_nyRemainMin a b))
    (sdiff_union_of_subset (nyRemainMin_subset _ _))

@[simp, grind =]
theorem columnRMatrixFinset_involutive (a b : Finset ℕ) :
    columnRMatrixFinset (columnRMatrixFinset a b).1 (columnRMatrixFinset a b).2 = (a, b) := by
  by_cases hle : a.card ≤ b.card
  · exact columnRMatrixFinset_involutive_le hle
  let m := max (a.sup id) (b.sup id) + 1
  have ha : a ⊆ range m := subset_range_sup (by omega)
  have hb : b ⊆ range m := subset_range_sup (by omega)
  have hc := (columnRMatrixFinset_fst_subset a b).trans (union_subset ha hb)
  have hd := (columnRMatrixFinset_snd_subset a b).trans (union_subset ha hb)
  have hinv := columnRMatrixFinset_involutive_le (a := revFinset m b) (b := revFinset m a)
    (by rw [card_revFinset hb, card_revFinset ha]; omega)
  rw [columnRMatrixFinset_rev ha hb] at hinv
  dsimp only at hinv
  rw [columnRMatrixFinset_rev hc hd] at hinv
  have h1 := congrArg (fun p ↦ (revFinset m p.2, revFinset m p.1)) hinv
  dsimp only at h1
  rwa [revFinset_revFinset ((columnRMatrixFinset_fst_subset _ _).trans (union_subset hc hd)),
    revFinset_revFinset ((columnRMatrixFinset_snd_subset _ _).trans (union_subset hc hd)),
    revFinset_revFinset ha, revFinset_revFinset hb] at h1

/-- Watanabe Lemma 4.1.5: if `a ⊆ b`, then `columnRMatrixFinset` swaps `(a, b)` and `(b, a)`. -/
theorem columnRMatrixFinset_eq_swap_of_subset {a b : Finset ℕ} (hab : a ⊆ b) :
    columnRMatrixFinset a b = (b, a) ∧ columnRMatrixFinset b a = (a, b) := by
  have h1 : columnRMatrixFinset a b = (b, a) := by
    simp only [columnRMatrixFinset_def, card_le_card hab, ↓reduceIte, nyRemainMin]
    dsimp only [nyPickMin]
    rw [foldl_erase_of_sub nyPickMinVal (fun _ _ h ↦ nyPickMinVal_self h)
      (p := b) (a.sort_nodup _) (by simpa [sort_toFinset] using hab)]
    simp [sort_toFinset, union_sdiff_of_subset hab, Finset.sdiff_sdiff_eq_self hab]
  have h2 := columnRMatrixFinset_involutive a b
  rw [h1] at h2
  exact ⟨h1, h2⟩

private theorem nyRemainMax_erase_single {a b : Finset ℕ} {s : ℕ} (hsb : s ∈ b)
    (hsub : b.erase s ⊆ a) :
    nyRemainMax (b.sort (· ≤ ·)) a =
      (a \ b.erase s).erase (nyPickMaxVal s (a \ b.erase s)) := by
  rw [nyRemainMax_perm ((sort_perm_cons_erase hsb).trans (List.perm_append_singleton _ _).symm),
    nyRemainMax, List.foldl_append]
  dsimp only [nyPickMax]
  rw [foldl_erase_of_sub nyPickMaxVal (fun _ _ h ↦ nyPickMaxVal_self h) (p := a)
    ((b.erase s).sort_nodup _) (by simpa [sort_toFinset] using hsub)]
  simp [sort_toFinset, List.foldl_cons, List.foldl_nil]

/-- Watanabe Lemma 4.1.4: action of `columnRMatrixFinset` on
`((range m).erase (t - 1), range t)`. -/
theorem columnRMatrixFinset_complement_prefix {m t : ℕ} (ht : 0 < t) (htm : t < m) :
    columnRMatrixFinset ((range m).erase (t - 1)) (range t) =
      (insert (m - 1) (range (t - 1)), (range m).erase (m - 1)) := by
  have hc : (range t).card ≤ ((range m).erase (t - 1)).card := by
    rw [card_erase_of_mem (mem_range.mpr (by omega)), card_range, card_range]
    omega
  have hsub : (range t).erase (t - 1) ⊆ (range m).erase (t - 1) := fun _ hx ↦ by
    rw [mem_erase, mem_range] at hx
    exact mem_erase.mpr ⟨hx.1, mem_range.mpr (by omega)⟩
  have hpick : nyPickMaxVal (t - 1) ((range m).erase (t - 1) \ (range t).erase (t - 1)) = m - 1 :=
    nyPickMaxVal_gt (mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩, fun h ↦ by
      have := (mem_erase.mp h).2
      rw [mem_range] at this
      omega⟩)
      (fun u hu ↦ by simp only [mem_sdiff, mem_erase, mem_range] at hu; omega)
      (fun u hu ↦ by simp only [mem_sdiff, mem_erase, mem_range] at hu; omega)
  rw [columnRMatrixFinset_of_ge hc, nyRemainMax_erase_single (mem_range.mpr (by omega)) hsub, hpick]
  refine Prod.ext ?_ ?_ <;> ext y <;> simp [mem_sdiff] <;> omega

/-- Watanabe Lemma 4.1.3: action of `columnRMatrixFinset` on `({m - 1}, (range m).erase (m - 1))`.
-/
theorem columnRMatrixFinset_complement_max {m : ℕ} (hm : 1 ≤ m) :
    columnRMatrixFinset {m - 1} ((range m).erase (m - 1)) = ((range m).erase 0, {0}) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  have h := columnRMatrixFinset_involutive ((range m).erase 0) (range 1)
  rw [columnRMatrixFinset_complement_prefix (t := 1) Nat.one_pos hm2] at h
  simpa using h

/-- Watanabe Lemma 4.1.6 (camel identity, forward direction) on `Finset ℕ`. -/
theorem columnRMatrixFinset_camel {m r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsm : s < m)
    {a : Finset ℕ} (ha : a ⊆ range (r - 1)) :
    columnRMatrixFinset ((range m).erase s) (a ∪ Icc r s) =
      (a ∪ Icc (r - 1) (s - 1), (range m).erase (r - 1)) := by
  have ha_lt : ∀ x ∈ a, x < r - 1 := fun _ hx ↦ mem_range.mp (ha hx)
  have hR : a ∪ Icc r s ⊆ (range m).erase (r - 1) := union_subset
    (fun x hx ↦ have := ha_lt x hx; mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩)
    (fun x hx ↦ have := mem_Icc.mp hx; mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩)
  have hc : (a ∪ Icc r s).card ≤ ((range m).erase s).card := by
    have := card_le_card hR
    rw [card_erase_of_mem (mem_range.mpr (by omega)), card_range] at this
    rw [card_erase_of_mem (mem_range.mpr hsm), card_range]
    exact this
  have hpick : nyPickMaxVal s ((range m).erase s \ (a ∪ Icc r s).erase s) = r - 1 :=
    nyPickMaxVal_le (mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩, fun h ↦
      (mem_union.mp (erase_subset _ _ h)).elim (fun hx ↦ absurd (ha_lt _ hx) (by omega))
        (fun hx ↦ by have := mem_Icc.mp hx; omega)⟩) (by omega) fun u hu hus ↦ by
      simp only [mem_sdiff, mem_erase, mem_range, mem_union, mem_Icc] at hu
      by_contra! hgt
      exact hu.2 ⟨hu.1.1, Or.inr ⟨by omega, hus⟩⟩
  rw [columnRMatrixFinset_of_ge hc, nyRemainMax_erase_single (mem_union_right _ (mem_Icc.mpr
    ⟨hrs, le_rfl⟩)) (fun _ hx ↦ mem_erase.mpr ⟨(mem_erase.mp hx).1, erase_subset _ _ (hR
    (erase_subset _ _ hx))⟩), hpick]
  refine Prod.ext ?_ ?_ <;> ext x <;>
    (simp only [mem_sdiff, mem_union, mem_erase, mem_range, mem_Icc]
     by_cases hxa : x ∈ a <;> [have := ha_lt x hxa; skip] <;> simp [hxa] <;> omega)

/-- Watanabe Lemma 4.1.6 (camel identity, inverse direction) on `Finset ℕ`. -/
theorem columnRMatrixFinset_camel_inv {m r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsm : s < m)
    {a : Finset ℕ} (ha : a ⊆ range (r - 1)) :
    columnRMatrixFinset (a ∪ Icc (r - 1) (s - 1)) ((range m).erase (r - 1)) =
      ((range m).erase s, a ∪ Icc r s) := by
  have h := columnRMatrixFinset_involutive ((range m).erase s) (a ∪ Icc r s)
  rwa [columnRMatrixFinset_camel hr hrs hsm ha] at h

/-! ### Part 3: Lifting to `TauCeti.BoundedSSYT` and witness at `m = 4` -/

/-- The Nakayashiki–Yamada combinatorial $R$-matrix on pairs of single-column bounded tableaux. -/
def columnRMatrix {m k l : ℕ} (p : BoundedSSYT m (vertical k) × BoundedSSYT m (vertical l)) :
    BoundedSSYT m (vertical l) × BoundedSSYT m (vertical k) :=
  let r := columnRMatrixFinset (toColFinset p.1) (toColFinset p.2)
  let hu := union_subset (toColFinset_subset_range p.1) (toColFinset_subset_range p.2)
  (ofColFinset r.1 ((columnRMatrixFinset_fst_subset _ _).trans hu)
      ((columnRMatrixFinset_fst_card _ _).trans (card_toColFinset p.2)),
    ofColFinset r.2 ((columnRMatrixFinset_snd_subset _ _).trans hu)
      ((columnRMatrixFinset_snd_card _ _).trans (card_toColFinset p.1)))

@[simp, grind =]
theorem toColFinset_columnRMatrix_fst {m k l : ℕ}
    (p : BoundedSSYT m (vertical k) × BoundedSSYT m (vertical l)) :
    toColFinset (columnRMatrix p).1 =
      (columnRMatrixFinset (toColFinset p.1) (toColFinset p.2)).1 := by
  rw [columnRMatrix, toColFinset_ofColFinset]

@[simp, grind =]
theorem toColFinset_columnRMatrix_snd {m k l : ℕ}
    (p : BoundedSSYT m (vertical k) × BoundedSSYT m (vertical l)) :
    toColFinset (columnRMatrix p).2 =
      (columnRMatrixFinset (toColFinset p.1) (toColFinset p.2)).2 := by
  rw [columnRMatrix, toColFinset_ofColFinset]

@[simp, grind =]
theorem columnRMatrix_involutive {m k l : ℕ}
    (p : BoundedSSYT m (vertical k) × BoundedSSYT m (vertical l)) :
    columnRMatrix (columnRMatrix p) = p := by
  ext1 <;> apply toColFinset_injective <;> simp

/-- The combinatorial $R$-matrix as an equivalence between pairs of single-column tableaux. -/
def columnRMatrixEquiv (m k l : ℕ) :
    BoundedSSYT m (vertical k) × BoundedSSYT m (vertical l) ≃
      BoundedSSYT m (vertical l) × BoundedSSYT m (vertical k) where
  toFun := columnRMatrix
  invFun := columnRMatrix
  left_inv := columnRMatrix_involutive
  right_inv := columnRMatrix_involutive

@[simp, grind =]
theorem columnRMatrixEquiv_apply (m k l : ℕ)
    (p : BoundedSSYT m (vertical k) × BoundedSSYT m (vertical l)) :
    columnRMatrixEquiv m k l p = columnRMatrix p := rfl

@[simp, grind =]
theorem columnRMatrixEquiv_symm_apply (m k l : ℕ)
    (q : BoundedSSYT m (vertical l) × BoundedSSYT m (vertical k)) :
    (columnRMatrixEquiv m k l).symm q = columnRMatrix q := rfl

@[simp, grind =]
theorem columnRMatrix_self {m k : ℕ} (T : BoundedSSYT m (vertical k)) :
    columnRMatrix (T, T) = (T, T) := by
  ext1 <;> apply toColFinset_injective <;> simp

/-- Subset swap identity for `columnRMatrix`. -/
theorem columnRMatrix_eq_swap_of_subset {m k l : ℕ} {T₁ : BoundedSSYT m (vertical k)}
    {T₂ : BoundedSSYT m (vertical l)} (h : toColFinset T₁ ⊆ toColFinset T₂) :
    columnRMatrix (T₁, T₂) = (T₂, T₁) ∧ columnRMatrix (T₂, T₁) = (T₁, T₂) := by
  have hs := columnRMatrixFinset_eq_swap_of_subset h
  constructor <;> ext1 <;> apply toColFinset_injective <;> simp [hs.1, hs.2]

/-- Complementary maximum-letter identity for `columnRMatrix`. -/
theorem columnRMatrix_complement_max {m : ℕ} (hm : 1 ≤ m) :
    columnRMatrix (ofColFinset {m - 1} (by simp [singleton_subset_iff]; omega) (card_singleton _),
      colComplement (m - 1) (by omega)) =
      (colComplement 0 hm,
        ofColFinset {0} (by simp [singleton_subset_iff]; omega) (card_singleton _)) := by
  ext1 <;> apply toColFinset_injective <;> simp [columnRMatrixFinset_complement_max hm]

/-- Complementary prefix identity for `columnRMatrix`. -/
theorem columnRMatrix_complement_prefix {m t : ℕ} (ht : 0 < t) (htm : t < m) :
    columnRMatrix (colComplement (t - 1) (by omega),
      ofColFinset (range t) (range_mono htm.le) (card_range t)) =
      (ofColFinset (insert (m - 1) (range (t - 1)))
        (insert_subset (mem_range.mpr (by omega)) (range_mono (by omega)))
        (by rw [card_insert_of_notMem (by simp; omega), card_range]; omega),
        colComplement (m - 1) (by omega)) := by
  ext1 <;> apply toColFinset_injective <;>
    simp [columnRMatrixFinset_complement_prefix ht htm]

/-- Shifting a disjoint suffix interval `Icc r s` down by `1` preserves cardinality. -/
theorem card_union_Icc_eq {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) {a : Finset ℕ}
    (ha : a ⊆ range (r - 1)) : (a ∪ Icc (r - 1) (s - 1)).card = (a ∪ Icc r s).card := by
  have hd : ∀ u v, r - 1 ≤ u → Disjoint a (Icc u v) := fun _ _ _ ↦ disjoint_left.mpr
    fun _ hx hI ↦ by have := mem_range.mp (ha hx); have := mem_Icc.mp hI; omega
  rw [card_union_of_disjoint (hd _ _ le_rfl), card_union_of_disjoint (hd _ _ (by omega)),
    Nat.card_Icc, Nat.card_Icc]
  omega

/-- Watanabe's camel identity (forward direction) for `columnRMatrix`. -/
theorem columnRMatrix_camel {m r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsm : s < m)
    {a : Finset ℕ} (ha : a ⊆ range (r - 1)) :
    columnRMatrix (colComplement s hsm, ofColFinset (a ∪ Icc r s)
      (union_subset (ha.trans (range_mono (by omega))) fun _ h ↦ mem_range.mpr
        (by have := mem_Icc.mp h; omega)) rfl) =
      (ofColFinset (a ∪ Icc (r - 1) (s - 1))
        (union_subset (ha.trans (range_mono (by omega))) fun _ h ↦ mem_range.mpr
          (by have := mem_Icc.mp h; omega)) (card_union_Icc_eq hr hrs ha),
        colComplement (r - 1) (by omega)) := by
  ext1 <;> apply toColFinset_injective <;>
    simp [columnRMatrixFinset_camel hr hrs hsm ha]

/-- Watanabe's camel identity (inverse direction) for `columnRMatrix`. -/
theorem columnRMatrix_camel_inv {m r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsm : s < m)
    {a : Finset ℕ} (ha : a ⊆ range (r - 1)) :
    columnRMatrix (ofColFinset (a ∪ Icc (r - 1) (s - 1))
      (union_subset (ha.trans (range_mono (by omega))) fun _ h ↦ mem_range.mpr
        (by have := mem_Icc.mp h; omega)) rfl, colComplement (r - 1) (by omega)) =
      (colComplement s hsm, ofColFinset (a ∪ Icc r s)
        (union_subset (ha.trans (range_mono (by omega)))
          fun _ h ↦ mem_range.mpr (by have := mem_Icc.mp h; omega))
        (card_union_Icc_eq hr hrs ha).symm) := by
  ext1 <;> apply toColFinset_injective <;>
    simp [columnRMatrixFinset_camel_inv hr hrs hsm ha]

/-- Witness left input `{2}` at `m = 4`. -/
def witnessColA : BoundedSSYT 4 (vertical 1) :=
  ofColFinset {2} (by decide) (by decide)

/-- Witness right input `{0, 1}` at `m = 4`. -/
def witnessColB : BoundedSSYT 4 (vertical 2) :=
  ofColFinset {0, 1} (by decide) (by decide)

/-- Witness left output `{1, 2}` at `m = 4`. -/
def witnessColC : BoundedSSYT 4 (vertical 2) :=
  ofColFinset {1, 2} (by decide) (by decide)

/-- Witness right output `{0}` at `m = 4`. -/
def witnessColD : BoundedSSYT 4 (vertical 1) :=
  ofColFinset {0} (by decide) (by decide)

/-- Non-swapping concrete action of `columnRMatrix` at `m = 4`. -/
theorem columnRMatrix_witness :
    columnRMatrix (witnessColA, witnessColB) = (witnessColC, witnessColD) := by
  have hc : ({2} : Finset ℕ).card ≤ ({0, 1} : Finset ℕ).card := by decide
  have hfin : columnRMatrixFinset ({2} : Finset ℕ) {0, 1} = ({1, 2}, {0}) := by
    simp only [columnRMatrixFinset_def, hc, ↓reduceIte, sort_singleton, nyRemainMin_cons,
      nyRemainMin_nil, nyPickMin]
    rw [nyPickMinVal_lt (by decide : 0 ∈ ({0, 1} : Finset ℕ)) (by decide) (by decide)]
    refine Prod.ext ?_ ?_ <;> decide
  ext1 <;> apply toColFinset_injective <;>
    simp [witnessColA, witnessColB, witnessColC, witnessColD, hfin]

/-- Inverse concrete action of `columnRMatrix` at `m = 4`. -/
theorem columnRMatrix_witness_inv :
    columnRMatrix (witnessColC, witnessColD) = (witnessColA, witnessColB) := by
  rw [← columnRMatrix_witness, columnRMatrix_involutive]

/-- The witness columns `witnessColA` and `witnessColD` are distinct. -/
theorem witnessColA_ne_witnessColD : witnessColA ≠ witnessColD := fun h ↦ by
  have hs := congrArg toColFinset h
  simp only [witnessColA, witnessColD, toColFinset_ofColFinset] at hs
  exact absurd (hs ▸ (by decide : (2 : ℕ) ∈ ({2} : Finset ℕ))) (by decide)

end SymplecticTableau
