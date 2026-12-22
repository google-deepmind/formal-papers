module

public import PaperLib.Combinatorics.Young.CorePartition
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary

/-!
# King Symplectic Tableaux, Parity Swapping, and Single-Column Characterization

This module develops the foundational combinatorics of King symplectic semistandard Young tableaux
(King 1976; Watanabe 2025) on `TauCeti.BoundedSSYT`:

1. **Parity-swapping involutions** (`SymplecticTableau.paritySwapInt`,
   `SymplecticTableau.paritySwap`, `SymplecticTableau.paritySwapFin`): involutions exchanging
   $2q - 1 \leftrightarrow 2q$ on $\mathbb{Z}$ (1-indexed letters) and $2q \leftrightarrow 2q + 1$
   on $\mathbb{N}$ and $\mathrm{Fin}\,(2n)$ (0-indexed letters).
2. **King symplectic tableaux** (`SymplecticTableau.IsSymplectic`): a bounded semistandard
   tableau $T \in \mathrm{BoundedSSYT}(2n, \mu)$ is symplectic when $2i \le T(i, 0)$ for every
   row $i < \mu.\mathrm{colLen}(0)$ (equivalently, $T(i, 0) + 1 \ge 2i + 1$ in 1-indexed letters).
   We prove the height bound $\mu.\mathrm{colLen}(0) \le n$, unique minimal-violation structure,
   the parity-pair criterion, low-height criteria for heights $0, 1, 2$, and first-column
   reduction (`TauCeti.BoundedSSYT.firstCol`).
3. **Single-column finite-set and list bridges**: the canonical $\mathbb{N}$-finset equivalence
   `SymplecticTableau.colFinsetEquiv` between `BoundedSSYT m (YoungDiagram.vertical l)` and
   $l$-element subsets of `Finset.range m` (built directly on `TauCeti.BoundedSSYT.colFinsetEquiv`),
   order-embedding identification `SymplecticTableau.orderEmbOfFin_toColFinset`, symplectic finsets
   `SymplecticTableau.IsSymplecticFinset`, subset closure
   `SymplecticTableau.isSymplecticFinset_subset` and `SymplecticTableau.isSymplectic_of_subCol`,
   complementary columns `SymplecticTableau.colComplement`, canonical even/odd symplectic tableaux,
   `SymplecticTableau.nonempty_symplectic_iff`, and witnesses for $n = 2, t = 2$.

## Main declarations

- `SymplecticTableau.paritySwapInt`, `SymplecticTableau.paritySwap`,
  `SymplecticTableau.paritySwapFin`: parity-swapping involutions on $\mathbb{Z}$, $\mathbb{N}$, and
  $\mathrm{Fin}\,(2n)$.
- `SymplecticTableau.IsSymplectic`, `TauCeti.BoundedSSYT.firstCol`,
  `SymplecticTableau.colLen_le_of_isSymplectic`,
  `SymplecticTableau.two_mul_pred_le_last_of_isSymplectic`,
  `SymplecticTableau.existsUnique_min_not_isSymplectic`,
  `SymplecticTableau.minViolation_eq`,
  `SymplecticTableau.isSymplectic_of_no_consecutive_parityPair`: King's condition, bounds,
  minimal violation, and first-column reduction.
- `SymplecticTableau.toColFinset`, `SymplecticTableau.toColList`,
  `SymplecticTableau.IsSymplecticFinset`, `SymplecticTableau.ofColFinset`,
  `SymplecticTableau.colFinsetEquiv`, `SymplecticTableau.colComplement`: single-column encodings
  and subset closure.
- `SymplecticTableau.canonicalEvenSymplectic`, `SymplecticTableau.canonicalOddSymplecticCol`,
  `SymplecticTableau.nonempty_symplectic_iff`: canonical constructions, nonemptiness iff
  $\mu.\mathrm{colLen}(0) \le n$, and nontrivial witnesses at $n = 2, t = 2$.

## References

* Olga Azenhas, *The inverse reduction map of a symplectic column by decreasing the rank by
  one*, arXiv:2607.25976 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SymplecticTableau

/-! ### Part 1: Parity-swapping involutions -/

/-- The 1-indexed **parity-swapping involution** on $\mathbb{Z}$: maps even $2q$ to $2q - 1$
and odd $2q - 1$ to $2q$. -/
@[expose] def paritySwapInt (x : ℤ) : ℤ :=
  if Even x then x - 1 else x + 1

/-- Definitional formula for `SymplecticTableau.paritySwapInt`. -/
theorem paritySwapInt_def (x : ℤ) :
    paritySwapInt x = if Even x then x - 1 else x + 1 := rfl

/-- Applying `paritySwapInt` reverses parity on $\mathbb{Z}$. -/
theorem even_paritySwapInt_iff (x : ℤ) : Even (paritySwapInt x) ↔ ¬ Even x := by
  rw [paritySwapInt_def]
  split_ifs with hx
  · constructor
    · rintro ⟨m, hm⟩; rcases hx with ⟨k, rfl⟩; omega
    · exact fun h ↦ False.elim (h hx)
  · simp only [hx, not_false_eq_true, iff_true]
    rcases Int.not_even_iff_odd.mp hx with ⟨k, rfl⟩
    exact ⟨k + 1, by omega⟩

/-- `paritySwapInt` has no fixed points on $\mathbb{Z}$. -/
theorem paritySwapInt_ne (x : ℤ) : paritySwapInt x ≠ x := by
  rw [paritySwapInt_def]; split_ifs <;> omega

/-- `paritySwapInt` is an involution on $\mathbb{Z}$. -/
@[simp, grind =]
theorem paritySwapInt_paritySwapInt (x : ℤ) : paritySwapInt (paritySwapInt x) = x := by
  by_cases hx : Even x
  · have h1 : paritySwapInt x = x - 1 := by simp [paritySwapInt_def, hx]
    have h2 : ¬ Even (x - 1) := by rw [← h1, even_paritySwapInt_iff]; exact not_not.mpr hx
    rw [h1, paritySwapInt_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]; omega
  · have h1 : paritySwapInt x = x + 1 := by simp [paritySwapInt_def, hx]
    have h2 : Even (x + 1) := by rwa [← h1, even_paritySwapInt_iff]
    rw [h1, paritySwapInt_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2))]; omega

/-- `paritySwapInt` is involutive on $\mathbb{Z}$. -/
theorem paritySwapInt_involutive : Function.Involutive paritySwapInt :=
  paritySwapInt_paritySwapInt

/-- `paritySwapInt` is injective on $\mathbb{Z}$. -/
theorem paritySwapInt_injective : Function.Injective paritySwapInt :=
  paritySwapInt_involutive.injective

/-- The 0-indexed **parity-swapping involution** on $\mathbb{N}$: exchanges $2q$ and $2q + 1$. -/
@[expose] def paritySwap (x : ℕ) : ℕ :=
  if Even x then x + 1 else x - 1

/-- Definitional formula for `SymplecticTableau.paritySwap`. -/
theorem paritySwap_def (x : ℕ) :
    paritySwap x = if Even x then x + 1 else x - 1 := rfl

/-- Shifting by $+1$ intertwines `paritySwap` on $\mathbb{N}$ with `paritySwapInt` on
$\mathbb{Z}$. -/
theorem coe_paritySwap_add_one (x : ℕ) :
    (paritySwap x : ℤ) + 1 = paritySwapInt ((x : ℤ) + 1) := by
  by_cases hx : Even x
  · have h1 : paritySwap x = x + 1 := by simp [paritySwap_def, hx]
    have hnot : ¬ Even ((x : ℤ) + 1) := by
      rcases hx with ⟨k, rfl⟩; rintro ⟨m, hm⟩; omega
    simp [paritySwapInt_def, h1, hnot]
  · have h1 : paritySwap x = x - 1 := by simp [paritySwap_def, hx]
    rcases Nat.not_even_iff_odd.mp hx with ⟨k, rfl⟩
    simp [paritySwapInt_def, h1]

/-- Applying `paritySwap` reverses parity on $\mathbb{N}$. -/
theorem even_paritySwap_iff (x : ℕ) : Even (paritySwap x) ↔ ¬ Even x := by
  rw [paritySwap_def]
  split_ifs with hx
  · rcases hx with ⟨k, rfl⟩
    constructor
    · rintro ⟨m, hm⟩; omega
    · exact fun h ↦ False.elim (h ⟨k, rfl⟩)
  · rcases Nat.not_even_iff_odd.mp hx with ⟨k, rfl⟩
    simp only [hx, not_false_eq_true, iff_true]
    exact ⟨k, by omega⟩

/-- `paritySwap` has no fixed points on $\mathbb{N}$. -/
theorem paritySwap_ne (x : ℕ) : paritySwap x ≠ x := by
  rw [paritySwap_def]
  split_ifs with hx
  · omega
  · have hpos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ hx (h0 ▸ Even.zero); omega

/-- `paritySwap` is an involution on $\mathbb{N}$. -/
@[simp, grind =]
theorem paritySwap_paritySwap (x : ℕ) : paritySwap (paritySwap x) = x := by
  by_cases hx : Even x
  · have h1 : paritySwap x = x + 1 := by simp [paritySwap_def, hx]
    have h2 : ¬ Even (x + 1) := by rw [← h1, even_paritySwap_iff]; exact not_not.mpr hx
    rw [h1, paritySwap_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]; omega
  · have h1 : paritySwap x = x - 1 := by simp [paritySwap_def, hx]
    have h2 : Even (x - 1) := by rwa [← h1, even_paritySwap_iff]
    have hpos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ hx (h0 ▸ Even.zero)
    rw [h1, paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2))]; omega

/-- `paritySwap` preserves membership in `{0, …, 2 * n - 1}`. -/
@[simp, grind =]
theorem paritySwap_lt_two_mul_iff (x n : ℕ) : paritySwap x < 2 * n ↔ x < 2 * n := by
  rw [paritySwap_def]
  split_ifs with hx <;> rw [Nat.even_iff] at hx <;> omega

/-- `paritySwap` sends `2 * k` to `2 * k + 1`. -/
theorem paritySwap_two_mul (k : ℕ) : paritySwap (2 * k) = 2 * k + 1 := by
  rw [paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨k, by omega⟩))]

/-- `paritySwap` sends `2 * k + 1` to `2 * k`. -/
theorem paritySwap_two_mul_add_one (k : ℕ) : paritySwap (2 * k + 1) = 2 * k := by
  rw [paritySwap_def]
  have hodd : ¬ Even (2 * k + 1) := by rw [Nat.even_iff]; omega
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd h))]; omega

/-- `paritySwap` is involutive on $\mathbb{N}$. -/
theorem paritySwap_involutive : Function.Involutive paritySwap := paritySwap_paritySwap

/-- `paritySwap` is injective on $\mathbb{N}$. -/
theorem paritySwap_injective : Function.Injective paritySwap := paritySwap_involutive.injective

/-- The restricted **parity-swapping involution** on `Fin (2 * n)`. -/
@[expose] def paritySwapFin {n : ℕ} (x : Fin (2 * n)) : Fin (2 * n) :=
  ⟨paritySwap x.val, (paritySwap_lt_two_mul_iff x.val n).mpr x.isLt⟩

/-- Numeric value of `paritySwapFin`. -/
@[simp, grind =]
theorem val_paritySwapFin {n : ℕ} (x : Fin (2 * n)) :
    (paritySwapFin x : ℕ) = paritySwap (x : ℕ) := rfl

/-- `paritySwapFin` is an involution on `Fin (2 * n)`. -/
@[simp, grind =]
theorem paritySwapFin_paritySwapFin {n : ℕ} (x : Fin (2 * n)) :
    paritySwapFin (paritySwapFin x) = x := Fin.ext (paritySwap_paritySwap x.val)

/-- `paritySwapFin` has no fixed points on `Fin (2 * n)`. -/
theorem paritySwapFin_ne {n : ℕ} (x : Fin (2 * n)) : paritySwapFin x ≠ x := fun h ↦
  paritySwap_ne x.val (congrArg Fin.val h)

/-- `paritySwapFin` is involutive on `Fin (2 * n)`. -/
theorem paritySwapFin_involutive (n : ℕ) : Function.Involutive (@paritySwapFin n) :=
  paritySwapFin_paritySwapFin

/-- `paritySwapFin` is injective on `Fin (2 * n)`. -/
theorem paritySwapFin_injective (n : ℕ) : Function.Injective (@paritySwapFin n) :=
  (paritySwapFin_involutive n).injective

/-! ### Part 2: King symplectic tableaux and first-column structure -/

section IsSymplectic

open TauCeti (BoundedSSYT)

/-- King's **symplectic tableau condition** (0-indexed): a semistandard tableau
$T \in \mathrm{BoundedSSYT}(2n, \mu)$ is symplectic if every entry in its first column satisfies
$T(i, 0) \ge 2i$ for all $i < \mu.\mathrm{colLen}(0)$. -/
@[expose] def IsSymplectic {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) : Prop :=
  ∀ i < μ.colLen 0, 2 * i ≤ T.val i 0

/-- Definitional formula for `SymplecticTableau.IsSymplectic`. -/
theorem isSymplectic_def {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) :
    IsSymplectic T ↔ ∀ i < μ.colLen 0, 2 * i ≤ T.val i 0 := Iff.rfl

/-- Characterization of `SymplecticTableau.IsSymplectic`. -/
@[grind =]
theorem isSymplectic_iff {n : ℕ} {μ : YoungDiagram} {T : BoundedSSYT (2 * n) μ} :
    IsSymplectic T ↔ ∀ i < μ.colLen 0, 2 * i ≤ T.val i 0 := Iff.rfl

/-- Decidability of `SymplecticTableau.IsSymplectic`. -/
instance instDecidableIsSymplectic {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) :
    Decidable (IsSymplectic T) :=
  decidable_of_iff (∀ i ∈ Finset.range (μ.colLen 0), 2 * i ≤ T.val i 0) (by
    simp only [Finset.mem_range, isSymplectic_iff])

/-- 1-indexed King symplectic characterization: `IsSymplectic T` holds if and only if for every
1-based row $1 \le k \le \mu.\mathrm{colLen}(0)$, $T(k - 1, 0) + 1 \ge 2k - 1$. -/
theorem isSymplectic_iff_oneIndexed {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) :
    IsSymplectic T ↔ ∀ k, 1 ≤ k → k ≤ μ.colLen 0 → 2 * k - 1 ≤ T.val (k - 1) 0 + 1 := by
  rw [isSymplectic_iff]
  constructor
  · intro hT k hk1 hk2; have hi := hT (k - 1) (by omega); omega
  · intro hT i hi
    have hk := hT (i + 1) (Nat.succ_pos i) hi
    simp only [Nat.add_sub_cancel] at hk; omega

/-- In a King symplectic tableau, every cell `(i, j) ∈ μ` has entry at least `2 * i`. -/
theorem two_mul_le_entry_of_isSymplectic {n : ℕ} {μ : YoungDiagram}
    {T : BoundedSSYT (2 * n) μ} (hT : IsSymplectic T) {i j : ℕ} (hij : (i, j) ∈ μ) :
    2 * i ≤ T.val i j :=
  (isSymplectic_iff.mp hT i (YoungDiagram.lt_colLen_zero_of_mem hij)).trans
    (T.val.row_weak_of_le (Nat.zero_le j) hij)

/-- A King symplectic tableau in the alphabet `{0, …, 2 * n - 1}` has at most `n` rows. -/
theorem colLen_le_of_isSymplectic {n : ℕ} {μ : YoungDiagram}
    {T : BoundedSSYT (2 * n) μ} (hT : IsSymplectic T) : μ.colLen 0 ≤ n := by
  by_contra! hlt
  have h1 := isSymplectic_iff.mp hT n hlt
  have h2 := T.entry_lt (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
  omega

/-- For a non-empty symplectic single-column tableau of height $t$, both $t \le n$ and the last
entry satisfies $t \le (T(t - 1, 0) + 2) / 2$. -/
theorem two_mul_pred_le_last_of_isSymplectic {n t : ℕ}
    {T : BoundedSSYT (2 * n) (YoungDiagram.vertical t)} (ht : 0 < t) (hT : IsSymplectic T) :
    t ≤ n ∧ t ≤ (T.val (t - 1) 0 + 2) / 2 := by
  have hcol : t ≤ n := by
    simpa [YoungDiagram.colLen_vertical_zero] using colLen_le_of_isSymplectic hT
  have hlast := isSymplectic_iff.mp hT (t - 1) (by rw [YoungDiagram.colLen_vertical_zero]; omega)
  exact ⟨hcol, by omega⟩

/-- If a bounded tableau $T$ fails King's symplectic condition, it has a unique minimal violating
row index $i$, necessarily with $1 \le i < \mu.\mathrm{colLen}(0)$. -/
theorem existsUnique_min_not_isSymplectic {n : ℕ} {μ : YoungDiagram}
    (T : BoundedSSYT (2 * n) μ) (hnot : ¬ IsSymplectic T) :
    ∃! i, 1 ≤ i ∧ i < μ.colLen 0 ∧ T.val i 0 < 2 * i ∧ ∀ r < i, 2 * r ≤ T.val r 0 := by
  classical
  have hex : ∃ j, j < μ.colLen 0 ∧ T.val j 0 < 2 * j := by
    rw [isSymplectic_iff] at hnot; push Not at hnot; exact hnot
  let i := Nat.find hex
  have hi_spec : i < μ.colLen 0 ∧ T.val i 0 < 2 * i := Nat.find_spec hex
  have hi_pos : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · exfalso; have := hi_spec.2; omega
    · exact hpos
  have hprev : ∀ r < i, 2 * r ≤ T.val r 0 := by
    intro r hr; by_contra! hlt
    exact Nat.find_min hex hr ⟨hr.trans hi_spec.1, hlt⟩
  refine ⟨i, ⟨hi_pos, hi_spec.1, hi_spec.2, hprev⟩, ?_⟩
  rintro j ⟨_, _, hj3, hjprev⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hj3 (not_lt.mpr (hprev j hlt))
  · exact absurd hi_spec.2 (not_lt.mpr (hjprev i hgt))

/-- At the minimal violation row $i$ of a non-symplectic tableau, necessarily $i < 2n$, the prior
entry equals $2i - 2$, and the violating entry equals $2i - 1$. -/
theorem minViolation_eq {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < μ.colLen 0) (hviol : T.val i 0 < 2 * i)
    (hprev : 2 * (i - 1) ≤ T.val (i - 1) 0) :
    i < 2 * n ∧ T.val (i - 1) 0 = 2 * i - 2 ∧ T.val i 0 = 2 * i - 1 := by
  have hmem : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hi2
  have hle_i : i ≤ T.val i 0 := SemistandardYoungTableau.le_entry T.val hmem
  have hlt_2n : T.val i 0 < 2 * n := T.entry_lt hmem
  have hstrict : T.val (i - 1) 0 < T.val i 0 := T.val.col_strict (by omega) hmem
  refine ⟨hlt_2n.trans_le' hle_i, ?_, ?_⟩ <;> omega

/-- If no two adjacent entries in column $0$ form a consecutive parity pair $(2q, 2q + 1)$, then
$T$ is King symplectic. -/
theorem isSymplectic_of_no_consecutive_parityPair {n : ℕ} {μ : YoungDiagram}
    (T : BoundedSSYT (2 * n) μ)
    (h : ∀ i, i + 1 < μ.colLen 0 → ¬ (Even (T.val i 0) ∧ T.val (i + 1) 0 = T.val i 0 + 1)) :
    IsSymplectic T := by
  by_contra hnot
  obtain ⟨i, ⟨hi1, hi2, hviol, hprev⟩, _⟩ := existsUnique_min_not_isSymplectic T hnot
  obtain ⟨_, h1, h2⟩ := minViolation_eq T hi1 hi2 hviol (hprev (i - 1) (by omega))
  have hev : Even (T.val (i - 1) 0) := ⟨i - 1, by omega⟩
  have hsucc : T.val (i - 1 + 1) 0 = T.val (i - 1) 0 + 1 := by
    have heq : i - 1 + 1 = i := by omega
    rw [heq]; omega
  exact h (i - 1) (by omega) ⟨hev, hsucc⟩

/-- Every empty single-column tableau (`vertical 0`) is symplectic. -/
theorem isSymplectic_vertical_zero {n : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical 0)) : IsSymplectic T := by
  intro i hi; rw [YoungDiagram.colLen_vertical_zero] at hi; omega

/-- Every single-box column tableau (`vertical 1`) is symplectic. -/
theorem isSymplectic_vertical_one {n : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical 1)) : IsSymplectic T := by
  intro i hi; rw [YoungDiagram.colLen_vertical_zero] at hi
  obtain rfl : i = 0 := by omega
  simp

/-- A height-2 column tableau (`vertical 2`) is symplectic if and only if its entries are not
`(0, 1)`. -/
theorem isSymplectic_vertical_two_iff {n : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical 2)) :
    IsSymplectic T ↔ ¬ (T.val 0 0 = 0 ∧ T.val 1 0 = 1) := by
  rw [isSymplectic_iff]
  constructor
  · intro hT ⟨_, h1⟩
    have hge := hT 1 (by rw [YoungDiagram.colLen_vertical_zero]; omega); omega
  · intro hnot i hi
    rw [YoungDiagram.colLen_vertical_zero] at hi
    rcases i with _ | _ | i
    · simp
    · change 2 * 1 ≤ T.val 1 0
      by_contra! hlt
      have hstrict : T.val 0 0 < T.val 1 0 :=
        T.val.col_strict (by omega) (YoungDiagram.mem_vertical.mpr ⟨by omega, rfl⟩)
      exact hnot ⟨by omega, by omega⟩
    · omega

end IsSymplectic

end SymplecticTableau

namespace TauCeti.BoundedSSYT

/-- Restricting a bounded semistandard tableau `T` to its first column gives a single-column
bounded tableau of shape `YoungDiagram.vertical (μ.colLen 0)`. -/
@[expose] def firstCol {m : ℕ} {μ : YoungDiagram} (T : BoundedSSYT m μ) :
    BoundedSSYT m (YoungDiagram.vertical (μ.colLen 0)) :=
  BoundedSSYT.ofColFinset (by rw [YoungDiagram.rowLen_vertical]; split_ifs <;> omega) T.colFinset
    (by rw [T.card_colFinset, YoungDiagram.colLen_vertical_zero])

/-- Entry formula for `TauCeti.BoundedSSYT.firstCol`. -/
@[simp, grind =]
theorem firstCol_apply {m : ℕ} {μ : YoungDiagram} (T : BoundedSSYT m μ) (i j : ℕ) :
    T.firstCol.val i j = if i < μ.colLen 0 ∧ j = 0 then T.val i 0 else 0 := by
  rw [firstCol, BoundedSSYT.ofColFinset_apply]
  simp only [YoungDiagram.colLen_vertical_zero]
  split_ifs with h
  · obtain ⟨hi, _⟩ := h
    let f : Fin ((YoungDiagram.vertical (μ.colLen 0)).colLen 0) → Fin m := fun k ↦
      T.colEntry ⟨k.val, by simpa [YoungDiagram.colLen_vertical_zero] using k.isLt⟩
    have hf_mem : ∀ k, f k ∈ T.colFinset := fun k ↦ T.mem_colFinset.mpr ⟨_, rfl⟩
    have hf_mono : StrictMono f := fun a b hab ↦ T.colEntry_strictMono hab
    have huniq := Finset.orderEmbOfFin_unique (s := T.colFinset)
      (by rw [T.card_colFinset, YoungDiagram.colLen_vertical_zero]) hf_mem hf_mono
    have hval := congrArg (fun e ↦ (e ⟨i, by simpa [YoungDiagram.colLen_vertical_zero] using hi⟩ :
        ℕ)) huniq
    simpa [f, BoundedSSYT.colEntry_val] using hval.symm
  · rfl

/-- Column $0$ of a single-column tableau `T` is strictly increasing on `{0, …, l - 1}`. -/
theorem strictMono_colZero {m l : ℕ} (T : BoundedSSYT m (YoungDiagram.vertical l))
    {i j : ℕ} (hij : i < j) (hj : j < l) : T.val i 0 < T.val j 0 := by
  have hi : i < (YoungDiagram.vertical l).colLen 0 := by
    rw [YoungDiagram.colLen_vertical_zero]; omega
  have hj' : j < (YoungDiagram.vertical l).colLen 0 := by
    rw [YoungDiagram.colLen_vertical_zero]; omega
  rw [← T.colEntry_val ⟨i, hi⟩, ← T.colEntry_val ⟨j, hj'⟩]
  exact T.colEntry_strictMono (a := ⟨i, hi⟩) (b := ⟨j, hj'⟩) hij

end TauCeti.BoundedSSYT

namespace SymplecticTableau

open TauCeti (BoundedSSYT)

/-! ### Part 3: Single-column Finset and List bridges -/

/-- The finite set of $\mathbb{N}$-entries appearing in column $0$ of a single-column bounded
tableau, wrapping `TauCeti.BoundedSSYT.colFinset`. -/
@[expose] def toColFinset {m l : ℕ} (T : BoundedSSYT m (YoungDiagram.vertical l)) : Finset ℕ :=
  T.colFinset.image Fin.val

/-- Membership in `SymplecticTableau.toColFinset T`. -/
@[simp, grind =]
theorem mem_toColFinset {m l : ℕ} (T : BoundedSSYT m (YoungDiagram.vertical l)) {x : ℕ} :
    x ∈ toColFinset T ↔ ∃ i < l, T.val i 0 = x := by
  simp only [toColFinset, Finset.mem_image, BoundedSSYT.mem_colFinset]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i.val, by simpa [YoungDiagram.colLen_vertical_zero] using i.isLt,
        (T.colEntry_val i).symm⟩
  · rintro ⟨i, hi, rfl⟩
    let k : Fin ((YoungDiagram.vertical l).colLen 0) :=
      ⟨i, by simpa [YoungDiagram.colLen_vertical_zero] using hi⟩
    exact ⟨T.colEntry k, ⟨k, rfl⟩, T.colEntry_val k⟩

/-- Every entry of `toColFinset T` lies in `{0, …, m - 1}`. -/
theorem toColFinset_subset_range {m l : ℕ} (T : BoundedSSYT m (YoungDiagram.vertical l)) :
    toColFinset T ⊆ Finset.range m :=
  Finset.image_subset_iff.mpr fun y _ ↦ Finset.mem_range.mpr y.isLt

/-- The cardinality of `toColFinset T` equals the column height `l`. -/
@[simp, grind =]
theorem card_toColFinset {m l : ℕ} (T : BoundedSSYT m (YoungDiagram.vertical l)) :
    (toColFinset T).card = l := by
  rw [toColFinset, Finset.card_image_of_injective _ Fin.val_injective,
    T.card_colFinset, YoungDiagram.colLen_vertical_zero]

/-- The sorted enumeration `Finset.orderEmbOfFin` of `toColFinset T` recovers column $0$ of `T`. -/
@[simp, grind =]
theorem orderEmbOfFin_toColFinset {m l : ℕ} (T : BoundedSSYT m (YoungDiagram.vertical l))
    (i : Fin l) :
    (toColFinset T).orderEmbOfFin (card_toColFinset T) i = T.val i 0 := by
  have huniq := Finset.orderEmbOfFin_unique (card_toColFinset T)
    (f := fun k : Fin l ↦ T.val k 0) (fun k ↦ (mem_toColFinset T).mpr ⟨k.val, k.isLt, rfl⟩)
    (fun a b hab ↦ T.strictMono_colZero hab b.isLt)
  exact (congrFun huniq i).symm

/-- The list of column-$0$ entries of a single-column bounded tableau `T`. -/
@[expose] def toColList {m l : ℕ} (T : BoundedSSYT m (YoungDiagram.vertical l)) : List ℕ :=
  List.ofFn (fun i : Fin l ↦ T.val i 0)

/-- `toColList T` equals the ascending sort of `toColFinset T`. -/
theorem toColList_eq_sort {m l : ℕ} (T : BoundedSSYT m (YoungDiagram.vertical l)) :
    toColList T = (toColFinset T).sort (· ≤ ·) := by
  have hlen : (toColList T).length = ((toColFinset T).sort (· ≤ ·)).length := by
    simp [toColList, card_toColFinset]
  refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
  have hil : i < l := by simpa [toColList] using hi1
  have h1 : (toColList T)[i] = T.val i 0 := by simp [toColList]
  have h2 : ((toColFinset T).sort (· ≤ ·))[i] = T.val i 0 := by
    rw [← orderEmbOfFin_toColFinset T ⟨i, hil⟩, Finset.orderEmbOfFin_apply]; rfl
  exact h1.trans h2.symm

/-- The length of `toColList T` equals `l`. -/
@[simp, grind =]
theorem length_toColList {m l : ℕ} (T : BoundedSSYT m (YoungDiagram.vertical l)) :
    (toColList T).length = l := by simp [toColList]

/-- A bounded tableau is King symplectic if and only if its first-column restriction
`T.firstCol` is King symplectic. -/
theorem isSymplectic_iff_firstCol {n : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT (2 * n) μ) :
    IsSymplectic T ↔ IsSymplectic T.firstCol := by
  simp only [isSymplectic_iff, YoungDiagram.colLen_vertical_zero,
    TauCeti.BoundedSSYT.firstCol_apply]
  exact ⟨fun hT i hi ↦ by simp [hi, hT i hi], fun hT i hi ↦ by simpa [hi] using hT i hi⟩

/-- A finite subset $s \subseteq \mathbb{N}$ is **symplectic**
(`SymplecticTableau.IsSymplecticFinset`) if its $i$-th smallest element (0-indexed) is at least
$2i$ for every $i < |s|$. -/
@[expose] def IsSymplecticFinset (s : Finset ℕ) : Prop :=
  ∀ i (hi : i < s.card), 2 * i ≤ s.orderEmbOfFin rfl ⟨i, hi⟩

/-- Definitional formula for `SymplecticTableau.IsSymplecticFinset`. -/
theorem isSymplecticFinset_def (s : Finset ℕ) :
    IsSymplecticFinset s ↔ ∀ i (hi : i < s.card), 2 * i ≤ s.orderEmbOfFin rfl ⟨i, hi⟩ := Iff.rfl

/-- Characterization of `SymplecticTableau.IsSymplecticFinset`. -/
@[grind =]
theorem isSymplecticFinset_iff {s : Finset ℕ} :
    IsSymplecticFinset s ↔ ∀ i (hi : i < s.card), 2 * i ≤ s.orderEmbOfFin rfl ⟨i, hi⟩ := Iff.rfl

/-- Decidability of `SymplecticTableau.IsSymplecticFinset`. -/
instance instDecidableIsSymplecticFinset (s : Finset ℕ) : Decidable (IsSymplecticFinset s) :=
  decidable_of_iff (∀ i : Fin s.card, 2 * i.val ≤ s.orderEmbOfFin rfl i) (by
    simp only [isSymplecticFinset_iff, Fin.forall_iff])

/-- The empty finset is symplectic. -/
theorem isSymplecticFinset_empty : IsSymplecticFinset ∅ := fun _ hi ↦ absurd hi (by simp)

/-- Every singleton finset is symplectic. -/
theorem isSymplecticFinset_singleton (a : ℕ) : IsSymplecticFinset {a} := by
  intro i hi; simp only [Finset.card_singleton] at hi
  obtain rfl : i = 0 := by omega
  simp

/-- A two-element finset `{a, b}` with `a < b` is symplectic if and only if `2 ≤ b`. -/
theorem isSymplecticFinset_pair_iff {a b : ℕ} (hab : a < b) :
    IsSymplecticFinset ({a, b} : Finset ℕ) ↔ 2 ≤ b := by
  have hcard : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hab.ne
  have hlast := Finset.orderEmbOfFin_last (s := ({a, b} : Finset ℕ)) (h := rfl) (by omega)
  have heq : (⟨({a, b} : Finset ℕ).card - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ :
      Fin ({a, b} : Finset ℕ).card) = ⟨1, by omega⟩ := Fin.ext (by simp [hcard])
  have hmax : ({a, b} : Finset ℕ).max' (Finset.card_pos.mp (by omega)) = b := by simp [hab.le]
  rw [heq, hmax] at hlast
  rw [isSymplecticFinset_iff]
  constructor
  · intro h; have h1 := h 1 (by omega); rw [hlast] at h1; omega
  · intro hb i hi; rcases i with _ | _ | i
    · simp
    · change 2 * 1 ≤ ({a, b} : Finset ℕ).orderEmbOfFin rfl ⟨1, hi⟩; rw [hlast]; omega
    · omega

private theorem orderEmbOfFin_le_of_subset {s' s : Finset ℕ} (hsub : s' ⊆ s)
    {i : ℕ} (hi : i < s'.card) :
    s.orderEmbOfFin rfl ⟨i, lt_of_lt_of_le hi (Finset.card_le_card hsub)⟩ ≤
      s'.orderEmbOfFin rfl ⟨i, hi⟩ := by
  by_contra! hlt
  have hcard : i < s.card := lt_of_lt_of_le hi (Finset.card_le_card hsub)
  let g := s.orderIsoOfFin rfl
  let f : Fin (i + 1) → Fin i := fun r ↦
    let hr : r.val < s'.card := lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt hi)
    let y : s := ⟨s'.orderEmbOfFin rfl ⟨r.val, hr⟩, hsub (Finset.orderEmbOfFin_mem _ _ _)⟩
    have hy : g.symm y < ⟨i, hcard⟩ := by
      rw [← g.lt_iff_lt, g.apply_symm_apply, ← Subtype.coe_lt_coe,
        Finset.coe_orderIsoOfFin_apply]
      have hmono := (s'.orderEmbOfFin rfl).monotone
        (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ r.isLt) : (⟨r.val, hr⟩ : Fin s'.card) ≤ ⟨i, hi⟩)
      exact hmono.trans_lt hlt
    ⟨(g.symm y).val, hy⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have ha : a.val < s'.card := lt_of_lt_of_le a.isLt (Nat.succ_le_of_lt hi)
    have hb : b.val < s'.card := lt_of_lt_of_le b.isLt (Nat.succ_le_of_lt hi)
    have hval : (f a).val = (f b).val := congrArg Fin.val hab
    have h1 : g.symm ⟨s'.orderEmbOfFin rfl ⟨a.val, ha⟩,
        hsub (Finset.orderEmbOfFin_mem _ _ _)⟩ =
        g.symm ⟨s'.orderEmbOfFin rfl ⟨b.val, hb⟩,
        hsub (Finset.orderEmbOfFin_mem _ _ _)⟩ :=
      Fin.ext hval
    have h2 : s'.orderEmbOfFin rfl ⟨a.val, ha⟩ = s'.orderEmbOfFin rfl ⟨b.val, hb⟩ :=
      congrArg (Subtype.val : ↥s → ℕ) (g.symm.injective h1)
    have h3 : (⟨a.val, ha⟩ : Fin s'.card) = ⟨b.val, hb⟩ :=
      (s'.orderEmbOfFin rfl).injective h2
    have hval3 : a.val = b.val := congrArg (Fin.val : Fin s'.card → ℕ) h3
    exact Fin.ext hval3
  have hle := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fin] at hle; omega

/-- Every subset of a symplectic finset is symplectic. -/
theorem isSymplecticFinset_subset {s' s : Finset ℕ} (hsub : s' ⊆ s)
    (hs : IsSymplecticFinset s) : IsSymplecticFinset s' := fun i hi ↦
  (hs i (lt_of_lt_of_le hi (Finset.card_le_card hsub))).trans (orderEmbOfFin_le_of_subset hsub hi)

/-- Constructs a single-column bounded tableau of shape `YoungDiagram.vertical l` from an
$l$-element subset `s ⊆ Finset.range m`, wrapping `TauCeti.BoundedSSYT.ofColFinset`. -/
@[expose] def ofColFinset {m l : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hc : s.card = l) : TauCeti.BoundedSSYT m (YoungDiagram.vertical l) :=
  TauCeti.BoundedSSYT.ofColFinset (by rw [YoungDiagram.rowLen_vertical]; split_ifs <;> omega)
    (s.attachFin fun _ hx ↦ Finset.mem_range.mp (hs hx))
    (by rw [Finset.card_attachFin, hc, YoungDiagram.colLen_vertical_zero])

/-- Entry formula for `SymplecticTableau.ofColFinset`. -/
@[simp, grind =]
theorem ofColFinset_apply {m l : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hc : s.card = l) (i j : ℕ) :
    (ofColFinset s hs hc).val i j =
      if h : i < l ∧ j = 0 then s.orderEmbOfFin hc ⟨i, h.1⟩ else 0 := by
  rw [ofColFinset, TauCeti.BoundedSSYT.ofColFinset_apply]
  simp only [YoungDiagram.colLen_vertical_zero]
  split_ifs with hij
  · let f : Fin ((YoungDiagram.vertical l).colLen 0) → Fin m := fun k ↦
      ⟨s.orderEmbOfFin hc ⟨k.val, by simpa [YoungDiagram.colLen_vertical_zero] using k.isLt⟩,
        Finset.mem_range.mp (hs (Finset.orderEmbOfFin_mem s hc _))⟩
    have hf_mem : ∀ k, f k ∈ s.attachFin fun _ hx ↦ Finset.mem_range.mp (hs hx) := fun k ↦
      (Finset.mem_attachFin _).mpr (Finset.orderEmbOfFin_mem s hc _)
    have hf_mono : StrictMono f := fun a b hab ↦ (s.orderEmbOfFin hc).strictMono hab
    have huniq := Finset.orderEmbOfFin_unique
      (s := s.attachFin fun _ hx ↦ Finset.mem_range.mp (hs hx))
      (by rw [Finset.card_attachFin, hc, YoungDiagram.colLen_vertical_zero]) hf_mem hf_mono
    have hval := congrArg
      (fun e ↦ (e ⟨i, by simpa [YoungDiagram.colLen_vertical_zero] using hij.1⟩ : ℕ)) huniq
    simpa [f] using hval.symm
  · rfl

/-- Recovering the underlying finset from `ofColFinset`. -/
@[simp, grind =]
theorem toColFinset_ofColFinset {m l : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hc : s.card = l) : toColFinset (ofColFinset s hs hc) = s := by
  rw [toColFinset, ofColFinset, TauCeti.BoundedSSYT.colFinset_ofColFinset,
    Finset.image_val_attachFin]

/-- Canonical bijection between single-column bounded tableaux
`TauCeti.BoundedSSYT m (YoungDiagram.vertical l)` and $l$-element subsets of
`Finset.range m`, built by composing `TauCeti.BoundedSSYT.colFinsetEquiv`. -/
@[expose] def colFinsetEquiv (m l : ℕ) :
    TauCeti.BoundedSSYT m (YoungDiagram.vertical l) ≃
      {s : Finset ℕ // s ⊆ Finset.range m ∧ s.card = l} :=
  (TauCeti.BoundedSSYT.colFinsetEquiv (N := m) (μ := YoungDiagram.vertical l)
    (by rw [YoungDiagram.rowLen_vertical]; split_ifs <;> omega)).trans
    { toFun := fun s ↦ ⟨s.val.image Fin.val,
        Finset.image_subset_iff.mpr fun y _ ↦ Finset.mem_range.mpr y.isLt,
        by rw [Finset.card_image_of_injective _ Fin.val_injective, s.property,
          YoungDiagram.colLen_vertical_zero]⟩
      invFun := fun s ↦ ⟨s.val.attachFin fun _ hx ↦ Finset.mem_range.mp (s.property.1 hx),
        by rw [Finset.card_attachFin, s.property.2, YoungDiagram.colLen_vertical_zero]⟩
      left_inv := fun s ↦ Subtype.ext <| by
        ext ⟨x, hx⟩
        simp only [Finset.mem_attachFin, Finset.mem_image]
        exact ⟨fun ⟨a, ha, h⟩ ↦ (Fin.ext h : a = ⟨x, hx⟩) ▸ ha, fun ha ↦ ⟨⟨x, hx⟩, ha, rfl⟩⟩
      right_inv := fun s ↦ Subtype.ext (Finset.image_val_attachFin _) }

/-- Forward evaluation of `SymplecticTableau.colFinsetEquiv`. -/
@[simp, grind =]
theorem colFinsetEquiv_apply (m l : ℕ)
    (T : TauCeti.BoundedSSYT m (YoungDiagram.vertical l)) :
    (colFinsetEquiv m l T).val = toColFinset T := by
  simp [colFinsetEquiv, toColFinset]

/-- Inverse evaluation of `SymplecticTableau.colFinsetEquiv`. -/
@[simp, grind =]
theorem colFinsetEquiv_symm_apply (m l : ℕ)
    (s : {s : Finset ℕ // s ⊆ Finset.range m ∧ s.card = l}) :
    (colFinsetEquiv m l).symm s = ofColFinset s.val s.property.1 s.property.2 := by
  simp [colFinsetEquiv, ofColFinset]

/-- `SymplecticTableau.toColFinset` is injective on `BoundedSSYT m (YoungDiagram.vertical l)`. -/
theorem toColFinset_injective (m l : ℕ) :
    Function.Injective (toColFinset (m := m) (l := l)) := by
  intro T₁ T₂ h
  rw [← colFinsetEquiv_apply m l T₁, ← colFinsetEquiv_apply m l T₂] at h
  exact (colFinsetEquiv m l).injective (Subtype.ext h)

/-- Equality of single-column tableaux is equivalent to equality of their `toColFinset`. -/
@[simp, grind =]
theorem toColFinset_inj {m l : ℕ} {T₁ T₂ : BoundedSSYT m (YoungDiagram.vertical l)} :
    toColFinset T₁ = toColFinset T₂ ↔ T₁ = T₂ := (toColFinset_injective m l).eq_iff

/-- Rebuilding a single-column bounded tableau from its `toColFinset` recovers the tableau. -/
@[simp, grind =]
theorem ofColFinset_toColFinset {m l : ℕ}
    (T : TauCeti.BoundedSSYT m (YoungDiagram.vertical l)) :
    ofColFinset (toColFinset T) (toColFinset_subset_range T) (card_toColFinset T) = T :=
  toColFinset_injective m l (toColFinset_ofColFinset _ _ _)

/-- A tableau constructed via `ofColFinset` is King symplectic if and only if the underlying
finset is symplectic. -/
theorem isSymplectic_ofColFinset_iff {n l : ℕ} (s : Finset ℕ)
    (hs : s ⊆ Finset.range (2 * n)) (hc : s.card = l) :
    IsSymplectic (ofColFinset s hs hc) ↔ IsSymplecticFinset s := by
  subst hc
  rw [isSymplectic_iff, isSymplecticFinset_iff]
  simp only [YoungDiagram.colLen_vertical_zero]
  constructor <;> intro h i hi
  · simpa [ofColFinset_apply, hi] using h i hi
  · have h' : (ofColFinset s hs rfl).val i 0 = s.orderEmbOfFin rfl ⟨i, hi⟩ := by
      simp [ofColFinset_apply, hi]
    rw [h']
    exact h i hi

/-- A single-column tableau `T` is King symplectic if and only if `toColFinset T` is a
symplectic finset. -/
theorem isSymplectic_iff_isSymplecticFinset {n l : ℕ}
    (T : TauCeti.BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    IsSymplectic T ↔ IsSymplecticFinset (toColFinset T) := by
  rw [← isSymplectic_ofColFinset_iff (toColFinset T)
      (toColFinset_subset_range T) (card_toColFinset T),
    ofColFinset_toColFinset]

/-- Any sub-column extracted from a symplectic single-column tableau `T` is again symplectic. -/
theorem isSymplectic_of_subCol {n l : ℕ}
    {T : TauCeti.BoundedSSYT (2 * n) (YoungDiagram.vertical l)} (hT : IsSymplectic T)
    {s : Finset ℕ} (hs : s ⊆ toColFinset T) {k : ℕ} (hc : s.card = k) :
    IsSymplectic (ofColFinset s (hs.trans (toColFinset_subset_range T)) hc) := by
  rw [isSymplectic_ofColFinset_iff]
  exact isSymplecticFinset_subset hs ((isSymplectic_iff_isSymplecticFinset T).mp hT)

/-- The single-column bounded tableau of height $m - 1$ omitting the letter $x < m$ from the
alphabet $\{0, \dots, m - 1\}$. -/
@[expose] def colComplement {m : ℕ} (x : ℕ) (hx : x < m) :
    TauCeti.BoundedSSYT m (YoungDiagram.vertical (m - 1)) :=
  ofColFinset ((Finset.range m).erase x) (Finset.erase_subset x (Finset.range m)) (by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hx), Finset.card_range])

/-- The column finset of `colComplement x hx` is `(Finset.range m).erase x`. -/
@[simp, grind =]
theorem toColFinset_colComplement {m : ℕ} (x : ℕ) (hx : x < m) :
    toColFinset (colComplement x hx) = (Finset.range m).erase x :=
  toColFinset_ofColFinset _ _ _

/-- A height-$(m - 1)$ single-column tableau equals `colComplement x hx` if and only if its
column finset equals `(Finset.range m).erase x`. -/
theorem toColFinset_colComplement_eq {m : ℕ}
    {T : TauCeti.BoundedSSYT m (YoungDiagram.vertical (m - 1))}
    {x : ℕ} (hx : x < m) :
    toColFinset T = (Finset.range m).erase x ↔ T = colComplement x hx := by
  rw [← toColFinset_colComplement x hx, toColFinset_inj]

/-- The canonical even-letter King symplectic tableau of shape $\mu$ on `{0, …, 2 * n - 1}`,
placing `2 * i` in every cell `(i, j) ∈ μ` whenever `μ.colLen 0 ≤ n`. -/
@[expose] def canonicalEvenSymplectic (n : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    TauCeti.BoundedSSYT (2 * n) μ where
  val :=
    { entry i j := if (i, j) ∈ μ then 2 * i else 0
      row_weak' {i j1 j2} hj hcell := by
        have h1 := μ.up_left_mem le_rfl hj.le hcell
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcell))]
      col_strict' {i1 i2 j} hi hcell := by
        have h1 := μ.up_left_mem hi.le le_rfl hcell
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcell))]; omega
      zeros' {i j} hnot := ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)) }
  property i j hcell := by
    change (if (i, j) ∈ μ then 2 * i else 0) < 2 * n
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcell))]
    have hi : i < μ.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hcell
    omega

/-- Entry formula for `SymplecticTableau.canonicalEvenSymplectic`. -/
@[simp, grind =]
theorem canonicalEvenSymplectic_apply (n : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (i j : ℕ) :
    (canonicalEvenSymplectic n μ hμ).val i j = if (i, j) ∈ μ then 2 * i else 0 := rfl

/-- `canonicalEvenSymplectic n μ hμ` is always King symplectic. -/
theorem isSymplectic_canonicalEvenSymplectic (n : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    IsSymplectic (canonicalEvenSymplectic n μ hμ) := by
  intro i hi
  have hmem : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hi
  rw [canonicalEvenSymplectic_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem))]

/-- The canonical odd-letter King symplectic single-column tableau of height $t \le n$ on
`{0, …, 2 * n - 1}`, placing `2 * i + 1` in row `i < t`. -/
@[expose] def canonicalOddSymplecticCol (n t : ℕ) (ht : t ≤ n) :
    TauCeti.BoundedSSYT (2 * n) (YoungDiagram.vertical t) :=
  ofColFinset ((Finset.range t).image fun i ↦ 2 * i + 1)
    (Finset.image_subset_iff.mpr fun i hi ↦
      Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
    (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range])

/-- Entry formula for `SymplecticTableau.canonicalOddSymplecticCol`. -/
@[simp, grind =]
theorem canonicalOddSymplecticCol_apply (n t : ℕ) (ht : t ≤ n) (i j : ℕ) :
    (canonicalOddSymplecticCol n t ht).val i j = if i < t ∧ j = 0 then 2 * i + 1 else 0 := by
  rw [canonicalOddSymplecticCol, ofColFinset_apply]
  split_ifs with hij
  · have huniq := Finset.orderEmbOfFin_unique
      (s := (Finset.range t).image fun k ↦ 2 * k + 1)
      (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range])
      (f := fun k : Fin t ↦ 2 * k.val + 1)
      (fun k ↦ Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩)
      (fun a b hab ↦ by dsimp only; omega)
    exact (congrFun huniq ⟨i, hij.1⟩).symm
  · rfl

/-- `canonicalOddSymplecticCol n t ht` is always King symplectic. -/
theorem isSymplectic_canonicalOddSymplecticCol (n t : ℕ) (ht : t ≤ n) :
    IsSymplectic (canonicalOddSymplecticCol n t ht) := by
  intro i hi
  rw [YoungDiagram.colLen_vertical_zero] at hi
  rw [canonicalOddSymplecticCol_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hi, rfl⟩))]
  omega

/-- A shape $\mu$ admits a King symplectic tableau over the $2n$-letter alphabet if and only if
its first column has height at most $n$. -/
theorem nonempty_symplectic_iff {n : ℕ} {μ : YoungDiagram} :
    Nonempty {T : TauCeti.BoundedSSYT (2 * n) μ // IsSymplectic T} ↔ μ.colLen 0 ≤ n :=
  ⟨fun h ↦ h.elim fun x ↦ colLen_le_of_isSymplectic x.property,
    fun hμ ↦ ⟨⟨canonicalEvenSymplectic n μ hμ, isSymplectic_canonicalEvenSymplectic n μ hμ⟩⟩⟩

/-! ### Part 4: Concrete nontrivial positive and negative witnesses (`n = 2`, `t = 2`) -/

/-- Explicit even symplectic single-column witness `{0, 2}` for `n = 2, t = 2`. -/
@[expose] def witnessSymplecticEven : TauCeti.BoundedSSYT (2 * 2) (YoungDiagram.vertical 2) :=
  ofColFinset {0, 2} (by decide) (by decide)

/-- The column witness `{0, 2}` is King symplectic. -/
theorem isSymplectic_witnessSymplecticEven : IsSymplectic witnessSymplecticEven := by
  rw [witnessSymplecticEven, isSymplectic_ofColFinset_iff, isSymplecticFinset_pair_iff (by decide)]

/-- Explicit odd symplectic single-column witness `{1, 3}` for `n = 2, t = 2`. -/
@[expose] def witnessSymplecticOdd : TauCeti.BoundedSSYT (2 * 2) (YoungDiagram.vertical 2) :=
  ofColFinset {1, 3} (by decide) (by decide)

/-- The column witness `{1, 3}` is King symplectic. -/
theorem isSymplectic_witnessSymplecticOdd : IsSymplectic witnessSymplecticOdd := by
  rw [witnessSymplecticOdd, isSymplectic_ofColFinset_iff, isSymplecticFinset_pair_iff (by decide)]
  decide

/-- Explicit non-symplectic single-column witness `{0, 1}` for `n = 2, t = 2`. -/
@[expose] def witnessNonSymplectic : TauCeti.BoundedSSYT (2 * 2) (YoungDiagram.vertical 2) :=
  ofColFinset {0, 1} (by decide) (by decide)

/-- The column witness `{0, 1}` is not King symplectic. -/
theorem not_isSymplectic_witnessNonSymplectic : ¬ IsSymplectic witnessNonSymplectic := by
  rw [witnessNonSymplectic, isSymplectic_ofColFinset_iff, isSymplecticFinset_pair_iff (by decide)]
  decide

/-- The symplectic witness `{0, 2}` and non-symplectic witness `{0, 1}` are distinct. -/
theorem witnessSymplecticEven_ne_witnessNonSymplectic :
    witnessSymplecticEven ≠ witnessNonSymplectic := by
  intro h
  have hs := congrArg toColFinset h
  rw [witnessSymplecticEven, witnessNonSymplectic, toColFinset_ofColFinset,
    toColFinset_ofColFinset] at hs
  have : (2 : ℕ) ∈ ({0, 1} : Finset ℕ) := hs ▸ (by decide : (2 : ℕ) ∈ ({0, 2} : Finset ℕ))
  revert this; decide

private theorem exists_isSymplectic_witness :
    ∃ T : TauCeti.BoundedSSYT (2 * 2) (YoungDiagram.vertical 2), IsSymplectic T :=
  ⟨witnessSymplecticEven, isSymplectic_witnessSymplecticEven⟩

private theorem exists_not_isSymplectic_witness :
    ∃ T : TauCeti.BoundedSSYT (2 * 2) (YoungDiagram.vertical 2), ¬ IsSymplectic T :=
  ⟨witnessNonSymplectic, not_isSymplectic_witnessNonSymplectic⟩

end SymplecticTableau
