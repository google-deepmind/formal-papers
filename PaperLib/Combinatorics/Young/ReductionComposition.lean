module

public import PaperLib.Combinatorics.Young.ColumnRMatrix
public import PaperLib.Combinatorics.Young.IntervalReduction

/-!
# Watanabe's Inductive Decomposition and Injectivity of Symplectic Reduction

This module formalizes Watanabe's (2025, Section 4.4) inductive decomposition of the symplectic
reduction map on single-column bounded semistandard Young tableaux
`TauCeti.BoundedSSYT (2 * n) (YoungDiagram.vertical l)` in terms of top splitting, parity
complementation, combinatorial $R$-matrices, lower-height reduction, and top adjoining, and
deduces the injectivity of `redFinset` and `redCol`:

1. **Column decomposition operators (`colSplitTop`, `colAppendTop`, `colK`, `colKInv`, `colPi`)**:
   top-entry detachment $\bigvee$, top-entry adjunction $\bigwedge$, parity-swapped complement
   $K : \mathrm{SSYT}_{2n}(\varpi_1) \to \mathrm{SSYT}_{2n}(\varpi_{2n-1})$ and its inverse
   $K^{-1}$, and the terminal collapse $\pi$ mapping `(0, 1)` to `∅`.
2. **Watanabe Proposition 4.4.1 and Corollary 4.4.3 (`watanabeStepFinset_eq`,
   `watanabeStep_eq_redCol`)**: for every `2 ≤ l` and `T : BoundedSSYT (2 * n) (vertical l)`,
   applying `(colAppendTop ∘ (colKInv, id) ∘ R ∘ (redCol, id) ∘ R ∘ (colK, id) ∘ colSplitTop)`
   yields `{0, 1}` when `l` is even and `toColFinset T = Finset.range l`, and yields `redCol T`
   otherwise; applying `colPi` always recovers `redCol T`.
3. **Injectivity of symplectic reduction (`redFinset_injOn_card`, `redCol_sigma_injective`)**:
   by induction on column height `l`, `redFinset` is injective on sets of fixed cardinality and
   `redCol` is injective as a map into symplectic columns of height `t ≤ min l (2 * n - l)` with
   `Even (l - t)`.

## Main declarations

- `SymplecticTableau.colSplitTop`, `SymplecticTableau.colAppendTop`, `SymplecticTableau.colK`,
  `SymplecticTableau.colKInv`, `SymplecticTableau.colPi`: Watanabe's inductive decomposition
  operators on single-column bounded tableaux.
- `SymplecticTableau.watanabePreStepFinset_eq`, `SymplecticTableau.watanabeStepFinset_eq`,
  `SymplecticTableau.watanabeStep_eq_redCol`: Watanabe Proposition 4.4.1 and Corollary 4.4.3.
- `SymplecticTableau.redFinset_injOn_card`, `SymplecticTableau.redCol_toColFinset_injective`,
  `SymplecticTableau.redCol_sigma_injective`: injectivity of single-column symplectic reduction.

## References

* Olga Azenhas, *The inverse reduction map of a symplectic column by decreasing the rank by
  one*, arXiv:2607.25976 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SymplecticTableau

open Finset
open TauCeti (BoundedSSYT)
open YoungDiagram (vertical)

/-! ### Part 1: Watanabe's decomposition operators on columns -/

private theorem paritySwap_of_even {x : ℕ} (hx : Even x) : paritySwap x = x + 1 := by
  rw [paritySwap_def]
  split_ifs
  rfl

private theorem paritySwap_of_odd {x : ℕ} (hx : ¬ Even x) : paritySwap x = x - 1 := by
  rw [paritySwap_def]
  split_ifs
  rfl

private theorem ofColFinset_singleton_apply {m a : ℕ} (ha : a ∈ range m) :
    (ofColFinset {a} (singleton_subset_iff.mpr ha) (card_singleton a)).val 0 0 = a := by
  have hmem :
      (ofColFinset {a} (singleton_subset_iff.mpr ha) (card_singleton a)).val 0 0 ∈
        toColFinset (ofColFinset {a} (singleton_subset_iff.mpr ha) (card_singleton a)) :=
    (mem_toColFinset _).mpr ⟨0, by simp, rfl⟩
  rw [toColFinset_ofColFinset, mem_singleton] at hmem
  exact hmem

private theorem erase_unique_of_card_sdiff_one {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m)
    (hc : (range m \ s).card = 1) (hne : (range m \ s).Nonempty) :
    let y := (range m \ s).min' hne
    y < m ∧ s = (range m).erase y := by
  obtain ⟨y0, hy0⟩ := card_eq_one.mp hc
  have hy_min : (range m \ s).min' hne = y0 := by
    simp_rw [hy0]
    exact min'_singleton y0
  rw [hy_min]
  have hy_mem : y0 ∈ range m \ s := hy0 ▸ mem_singleton_self y0
  have hy_lt : y0 < m := mem_range.mp (sdiff_subset hy_mem)
  refine ⟨hy_lt, ?_⟩
  ext z
  have hzx : z ∈ range m \ s ↔ z = y0 := by rw [hy0, mem_singleton]
  simp only [mem_sdiff, mem_range, mem_erase] at hzx ⊢
  constructor
  · intro hz
    refine ⟨fun h ↦ ?_, mem_range.mp (hs hz)⟩
    subst h
    exact (hzx.mpr rfl).2 hz
  · rintro ⟨hne_z, hzr⟩
    by_contra hnot
    exact hne_z (hzx.mp ⟨hzr, hnot⟩)

private theorem heq_toColFinset_eq {m t₁ t₂ : ℕ} (ht : t₁ = t₂)
    (A : BoundedSSYT m (vertical t₁)) (B : BoundedSSYT m (vertical t₂)) (h : HEq A B) :
    toColFinset A = toColFinset B := by
  subst ht
  exact congrArg toColFinset (eq_of_heq h)

/-- Detaches the largest (bottom-most) entry of a nonempty single-column tableau `T` of height
`l + 1`, producing a pair `(a, T')` where `a` is a height-1 column strictly exceeding all entries of
`T'`. -/
@[expose] def colSplitTop {m l : ℕ} (T : BoundedSSYT m (vertical (l + 1))) :
    {p : BoundedSSYT m (vertical 1) × BoundedSSYT m (vertical l) //
      ∀ x ∈ toColFinset p.2, x < p.1.val 0 0} :=
  ⟨(ofColFinset {T.val l 0} (singleton_subset_iff.mpr (mem_range.mpr (T.property l 0 (by simp))))
      (card_singleton _),
    ofColFinset ((toColFinset T).erase (T.val l 0))
      ((erase_subset _ _).trans (toColFinset_subset_range T))
      (by
        rw [card_erase_of_mem ((mem_toColFinset T).mpr ⟨l, by simp, rfl⟩),
          card_toColFinset, Nat.add_sub_cancel])),
    fun x hx ↦ by
      rw [toColFinset_ofColFinset, mem_erase] at hx
      rw [ofColFinset_singleton_apply (mem_range.mpr (T.property l 0 (by simp)))]
      obtain ⟨i, hi, rfl⟩ := (mem_toColFinset T).mp hx.2
      rcases eq_or_lt_of_le (by omega : i ≤ l) with rfl | hlt
      · exact absurd rfl hx.1
      · exact T.strictMono_colZero hlt (by simp)⟩

/-- Entry finset of the top singleton column produced by `colSplitTop`. -/
@[simp, grind =]
theorem toColFinset_colSplitTop_fst {m l : ℕ} (T : BoundedSSYT m (vertical (l + 1))) :
    toColFinset (colSplitTop T).val.1 = {T.val l 0} := by
  simp [colSplitTop]

/-- Entry finset of the remaining sub-column produced by `colSplitTop`. -/
@[simp, grind =]
theorem toColFinset_colSplitTop_snd {m l : ℕ} (T : BoundedSSYT m (vertical (l + 1))) :
    toColFinset (colSplitTop T).val.2 = (toColFinset T).erase (T.val l 0) := by
  simp [colSplitTop]

private theorem colSplitTop_fst_apply {m l : ℕ} (T : BoundedSSYT m (vertical (l + 1))) :
    (colSplitTop T).val.1.val 0 0 = T.val l 0 := by
  have hmem : (colSplitTop T).val.1.val 0 0 ∈ toColFinset (colSplitTop T).val.1 :=
    (mem_toColFinset _).mpr ⟨0, by simp, rfl⟩
  rw [toColFinset_colSplitTop_fst, mem_singleton] at hmem
  exact hmem

/-- Adjoins a height-1 column `p.1` strictly below a height-`t` column `p.2` at the bottom,
producing a single-column tableau of height `t + 1`. -/
@[expose] def colAppendTop {m t : ℕ}
    (p : {p : BoundedSSYT m (vertical 1) × BoundedSSYT m (vertical t) //
      ∀ x ∈ toColFinset p.2, x < p.1.val 0 0}) :
    BoundedSSYT m (vertical (t + 1)) :=
  let a := p.val.1.val 0 0
  have ha_mem : a ∈ range m := mem_range.mpr (p.val.1.property 0 0 (by simp))
  have ha_not : a ∉ toColFinset p.val.2 := fun h ↦ lt_irrefl a (p.property a h)
  ofColFinset (insert a (toColFinset p.val.2))
    (insert_subset ha_mem (toColFinset_subset_range p.val.2))
    (by rw [card_insert_of_notMem ha_not, card_toColFinset])

/-- Entry finset of `colAppendTop p`. -/
@[simp, grind =]
theorem toColFinset_colAppendTop {m t : ℕ}
    (p : {p : BoundedSSYT m (vertical 1) × BoundedSSYT m (vertical t) //
      ∀ x ∈ toColFinset p.2, x < p.1.val 0 0}) :
    toColFinset (colAppendTop p) = insert (p.val.1.val 0 0) (toColFinset p.val.2) := by
  simp [colAppendTop]

/-- Left inverse relation between `colAppendTop` and `colSplitTop`. -/
@[simp, grind =]
theorem colAppendTop_colSplitTop {m l : ℕ} (T : BoundedSSYT m (vertical (l + 1))) :
    colAppendTop (colSplitTop T) = T := by
  apply toColFinset_injective
  rw [toColFinset_colAppendTop, colSplitTop_fst_apply, toColFinset_colSplitTop_snd, insert_erase]
  exact (mem_toColFinset T).mpr ⟨l, by simp, rfl⟩

/-- Right inverse relation between `colSplitTop` and `colAppendTop`. -/
@[simp, grind =]
theorem colSplitTop_colAppendTop {m t : ℕ}
    (p : {p : BoundedSSYT m (vertical 1) × BoundedSSYT m (vertical t) //
      ∀ x ∈ toColFinset p.2, x < p.1.val 0 0}) :
    colSplitTop (colAppendTop p) = p := by
  apply Subtype.ext
  have h_eq : (colAppendTop p).val t 0 = p.val.1.val 0 0 := by
    let T := colAppendTop p
    have ht : T.val t 0 ∈ insert (p.val.1.val 0 0) (toColFinset p.val.2) := by
      rw [← toColFinset_colAppendTop p]
      exact (mem_toColFinset T).mpr ⟨t, by simp, rfl⟩
    have ha : p.val.1.val 0 0 ∈ toColFinset T := by
      rw [toColFinset_colAppendTop]; exact mem_insert_self _ _
    obtain ⟨i, hi, hie⟩ := (mem_toColFinset T).mp ha
    rcases eq_or_lt_of_le (by omega : i ≤ t) with rfl | hlt
    · exact hie
    · have hlt2 := T.strictMono_colZero hlt (by simp)
      rw [hie] at hlt2
      rcases mem_insert.mp ht with h | h
      · omega
      · exact absurd (hlt2.trans (p.property _ h)) (lt_irrefl _)
  ext1 <;> apply toColFinset_injective
  · rw [toColFinset_colSplitTop_fst, h_eq]
    ext z
    rw [mem_singleton, mem_toColFinset]
    constructor
    · rintro rfl; exact ⟨0, by simp, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain rfl : i = 0 := by omega
      rfl
  · rw [toColFinset_colSplitTop_snd, toColFinset_colAppendTop, h_eq, erase_insert]
    exact fun h ↦ lt_irrefl _ (p.property _ h)

/-- Parity-swapped complement map `K : BoundedSSYT (2 * n) (vertical 1) →
BoundedSSYT (2 * n) (vertical (2 * n - 1))`. -/
@[expose] def colK {n : ℕ} (T : BoundedSSYT (2 * n) (vertical 1)) :
    BoundedSSYT (2 * n) (vertical (2 * n - 1)) :=
  colComplement (paritySwap (T.val 0 0))
    ((paritySwap_lt_two_mul_iff _ _).mpr (T.property 0 0 (by simp)))

/-- Entry finset of `colK T`. -/
@[simp, grind =]
theorem toColFinset_colK {n : ℕ} (T : BoundedSSYT (2 * n) (vertical 1)) :
    toColFinset (colK T) = (range (2 * n)).erase (paritySwap (T.val 0 0)) :=
  toColFinset_colComplement _ _

/-- Inverse of `colK`, extracting the parity swap of the unique missing element in
`Finset.range (2 * n)`. -/
@[expose] def colKInv {n : ℕ} (hn : 0 < n) (T : BoundedSSYT (2 * n) (vertical (2 * n - 1))) :
    BoundedSSYT (2 * n) (vertical 1) :=
  let miss := range (2 * n) \ toColFinset T
  have hmiss : miss.card = 1 := by
    rw [card_sdiff_of_subset (toColFinset_subset_range T), card_range, card_toColFinset]
    omega
  have hne : miss.Nonempty := card_pos.mp (by omega)
  let y := miss.min' hne
  have hy_lt : y < 2 * n := mem_range.mp (sdiff_subset (miss.min'_mem hne))
  ofColFinset {paritySwap y}
    (singleton_subset_iff.mpr (mem_range.mpr ((paritySwap_lt_two_mul_iff _ _).mpr hy_lt)))
    (card_singleton _)

/-- Entry finset of `colKInv hn T` when `T` omits `x < 2 * n`. -/
theorem toColFinset_colKInv {n : ℕ} (hn : 0 < n)
    (T : BoundedSSYT (2 * n) (vertical (2 * n - 1))) {x : ℕ} (hx : x < 2 * n)
    (hT : toColFinset T = (range (2 * n)).erase x) :
    toColFinset (colKInv hn T) = {paritySwap x} := by
  dsimp only [colKInv]
  rw [toColFinset_ofColFinset]
  have hmiss : range (2 * n) \ toColFinset T = {x} := by
    rw [hT]
    ext z; simp only [mem_sdiff, mem_range, mem_erase, mem_singleton]
    constructor
    · rintro ⟨hz, hnot⟩
      by_contra hne
      exact hnot ⟨hne, hz⟩
    · rintro rfl
      exact ⟨hx, fun h ↦ h.1 rfl⟩
  congr 1
  simp_rw [hmiss]
  exact congrArg paritySwap (min'_singleton x)

/-- Left inverse relation between `colKInv` and `colK`. -/
@[simp, grind =]
theorem colKInv_colK {n : ℕ} (hn : 0 < n) (T : BoundedSSYT (2 * n) (vertical 1)) :
    colKInv hn (colK T) = T := by
  apply toColFinset_injective
  have hx : paritySwap (T.val 0 0) < 2 * n :=
    (paritySwap_lt_two_mul_iff _ _).mpr (T.property 0 0 (by simp))
  rw [toColFinset_colKInv hn (colK T) hx (toColFinset_colK T), paritySwap_paritySwap]
  ext z
  rw [mem_toColFinset, mem_singleton]
  constructor
  · rintro rfl; exact ⟨0, by simp, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain rfl : i = 0 := by omega
    rfl

/-- Right inverse relation between `colK` and `colKInv`. -/
@[simp, grind =]
theorem colK_colKInv {n : ℕ} (hn : 0 < n) (T : BoundedSSYT (2 * n) (vertical (2 * n - 1))) :
    colK (colKInv hn T) = T := by
  have hmiss : (range (2 * n) \ toColFinset T).card = 1 := by
    rw [card_sdiff_of_subset (toColFinset_subset_range T), card_range, card_toColFinset]
    omega
  have hne : (range (2 * n) \ toColFinset T).Nonempty := card_pos.mp (by omega)
  obtain ⟨hx_lt, hT_eq⟩ :=
    erase_unique_of_card_sdiff_one (toColFinset_subset_range T) hmiss hne
  apply toColFinset_injective
  have h0 : (colKInv hn T).val 0 0 = paritySwap ((range (2 * n) \ toColFinset T).min' hne) := by
    have hmem : (colKInv hn T).val 0 0 ∈ toColFinset (colKInv hn T) :=
      (mem_toColFinset _).mpr ⟨0, by simp, rfl⟩
    rw [toColFinset_colKInv hn T hx_lt hT_eq, mem_singleton] at hmem
    exact hmem
  rw [toColFinset_colK, h0, paritySwap_paritySwap]
  exact hT_eq.symm

/-- Terminal projection `π` mapping the length-2 non-symplectic column `(0, 1)` to `∅` and
leaving all other single-column tableaux unchanged. -/
@[expose] def colPi {n : ℕ} (p : Σ t, BoundedSSYT (2 * n) (vertical t)) :
    Σ t, BoundedSSYT (2 * n) (vertical t) :=
  if _ : p.1 = 2 ∧ toColFinset p.2 = {0, 1} then
    ⟨0, ofColFinset ∅ (empty_subset _) card_empty⟩
  else
    p

/-- Every King symplectic column is fixed by `colPi`. -/
theorem colPi_eq_self_of_isSymplectic {n : ℕ} (p : Σ t, BoundedSSYT (2 * n) (vertical t))
    (hp : IsSymplectic p.2) : colPi p = p := by
  rw [colPi]
  split_ifs with h
  · exfalso
    have hs : IsSymplecticFinset ({0, 1} : Finset ℕ) :=
      h.2 ▸ ((isSymplectic_iff_isSymplecticFinset p.2).mp hp)
    rw [isSymplecticFinset_pair_iff (by decide : (0 : ℕ) < 1)] at hs
    omega
  · rfl

private theorem toColFinset_colPi {n : ℕ} (p : Σ t, BoundedSSYT (2 * n) (vertical t)) :
    toColFinset (colPi p).2 =
      if p.1 = 2 ∧ toColFinset p.2 = {0, 1} then ∅ else toColFinset p.2 := by
  by_cases h : p.1 = 2 ∧ toColFinset p.2 = {0, 1}
  · have hc : colPi p = ⟨0, ofColFinset ∅ (empty_subset _) card_empty⟩ := by
      rw [colPi]
      split_ifs
      rfl
    rw [hc]
    dsimp only
    rw [toColFinset_ofColFinset]
    simp [h]
  · have hc : colPi p = p := by
      rw [colPi]
      split_ifs
      rfl
    rw [hc]
    simp [h]

/-! ### Part 2: Watanabe Proposition 4.4.1 and Corollary 4.4.3 -/

/-- The pre-projection step of Watanabe's inductive decomposition on a finset `s ⊆ range (2 * n)`
(before applying `colPi`), computing `(a, s') ↦ (s(a)^∨, s') ↦ R ↦ (red, id) ↦ R ↦ (b_t, b')`. -/
@[expose] def watanabePreStepFinset (n : ℕ) (s : Finset ℕ) (hs : s.Nonempty) : ℕ × Finset ℕ :=
  let a := s.max' hs
  let s' := s.erase a
  let k0 := (range (2 * n)).erase (paritySwap a)
  let cd := columnRMatrixFinset k0 s'
  let kb := columnRMatrixFinset (redFinset cd.1) cd.2
  let miss := range (2 * n) \ kb.1
  if hne : miss.Nonempty then
    (paritySwap (miss.min' hne), kb.2)
  else
    (0, kb.2)

private theorem watanabePreStepFinset_pos {n : ℕ} {s : Finset ℕ} (hs : s.Nonempty)
    (hne : (range (2 * n) \ (let a := s.max' hs;
      let cd := columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) (s.erase a);
      columnRMatrixFinset (redFinset cd.1) cd.2).1).Nonempty) :
    watanabePreStepFinset n s hs =
      let a := s.max' hs
      let cd := columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) (s.erase a)
      let kb := columnRMatrixFinset (redFinset cd.1) cd.2
      (paritySwap ((range (2 * n) \ kb.1).min' hne), kb.2) := by
  rw [watanabePreStepFinset]
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd hne h

/-- The full Watanabe composition on finsets (applying `colPi`). -/
@[expose] def watanabeStepFinset (n : ℕ) (s : Finset ℕ) (hs : s.Nonempty) : Finset ℕ :=
  let res := watanabePreStepFinset n s hs
  let b := insert res.1 res.2
  if b.card = 2 ∧ b = {0, 1} then ∅ else b

private theorem watanabePreStepFinset_eq_of_miss {n x : ℕ} {s b : Finset ℕ}
    (hs : s.Nonempty) (hx : x < 2 * n)
    (hkb : let a := s.max' hs
      let cd := columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) (s.erase a)
      columnRMatrixFinset (redFinset cd.1) cd.2 = ((range (2 * n)).erase x, b)) :
    watanabePreStepFinset n s hs = (paritySwap x, b) := by
  have hdiff : range (2 * n) \ ((range (2 * n)).erase x) = {x} := by
    ext z; simp only [mem_sdiff, mem_range, mem_erase, mem_singleton]
    constructor
    · rintro ⟨hz, hnot⟩; by_contra hne; exact hnot ⟨hne, hz⟩
    · rintro rfl; exact ⟨hx, fun h ↦ h.1 rfl⟩
  have hne : (range (2 * n) \ ((range (2 * n)).erase x)).Nonempty :=
    hdiff ▸ singleton_nonempty x
  have hmin : ((range (2 * n) \ ((range (2 * n)).erase x)).min' hne) = x := by
    simp_rw [hdiff]
    exact min'_singleton x
  rw [watanabePreStepFinset]
  dsimp only at hkb ⊢
  rw [hkb]
  dsimp only
  split_ifs
  rw [hmin]

private theorem max'_mem_filter_Icc_nonempty {s' : Finset ℕ} {a : ℕ} (ha_pos : 0 < a)
    (ha : a - 1 ∈ s') :
    ((range a).filter fun z ↦ Icc z (a - 1) ⊆ s').Nonempty :=
  ⟨a - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), fun z hz ↦ by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hz
    have hzeq : z = a - 1 := le_antisymm h2 h1
    rwa [hzeq]⟩⟩

private theorem watanabePreStep_r_zero {n a : ℕ} (ha_lt : a < 2 * n) (ha_odd : ¬ Even a)
    (ha_pos : 0 < a) :
    let k0 := (range (2 * n)).erase (paritySwap a)
    let cd := columnRMatrixFinset k0 (range a)
    columnRMatrixFinset (redFinset cd.1) cd.2 = ((range (2 * n)).erase 0, {0}) := by
  have hpa : paritySwap a = a - 1 := paritySwap_of_odd ha_odd
  dsimp only
  rw [hpa, columnRMatrixFinset_complement_prefix ha_pos ha_lt]
  have hred : redFinset (insert (2 * n - 1) (range (a - 1))) = {2 * n - 1} := by
    have hlt : ∀ z ∈ range (a - 1), z < 2 * n - 1 := fun z hz ↦ by
      rw [mem_range] at hz; omega
    have hpre : 2 * n - 1 - 1 ∉ range (a - 1) := by
      rw [mem_range]; omega
    have hrem : remFinset (insert (2 * n - 1) (range (a - 1))) = range (a - 1) := by
      rw [remFinset_insert_gt_not_pred hlt hpre,
        remFinset_range_of_even (by rw [Nat.even_iff] at ha_odd ⊢; omega)]
    rw [redFinset_def, hrem]
    ext z; simp only [mem_sdiff, mem_insert, mem_range, mem_singleton]; omega
  rw [hred, columnRMatrixFinset_complement_max (by omega : 1 ≤ 2 * n)]

/-- Exact formula for `watanabePreStepFinset n s hs` (Watanabe Prop. 4.4.1):
it returns `(b_top, b')` with all elements of `b'` strictly below `b_top`, whose union
`insert b_top b'` equals `{0, 1}` when `s.card` is even and `s = Finset.range s.card`,
and equals `redFinset s` otherwise. -/
theorem watanabePreStepFinset_eq {n : ℕ} {s : Finset ℕ} (hs : s.Nonempty)
    (hs_sub : s ⊆ range (2 * n)) (hs_card : 2 ≤ s.card) :
    (∀ z ∈ (watanabePreStepFinset n s hs).2, z < (watanabePreStepFinset n s hs).1) ∧
      insert (watanabePreStepFinset n s hs).1 (watanabePreStepFinset n s hs).2 =
        if Even s.card ∧ s = range s.card then {0, 1} else redFinset s := by
  let a := s.max' hs
  let s' := s.erase a
  have ha_mem : a ∈ s := max'_mem s hs
  have ha_lt : a < 2 * n := mem_range.mp (hs_sub ha_mem)
  have hs'_lt : ∀ z ∈ s', z < a := fun z hz ↦
    lt_of_le_of_ne (le_max' s z (mem_of_mem_erase hz)) (mem_erase.mp hz).1
  have hs'_sub : s' ⊆ range (2 * n) := (erase_subset _ _).trans hs_sub
  by_cases hpa : paritySwap a ∉ s'
  · have hpa_lt : paritySwap a < 2 * n := (paritySwap_lt_two_mul_iff _ _).mpr ha_lt
    have hs'_k0 : s' ⊆ (range (2 * n)).erase (paritySwap a) :=
      subset_erase.mpr ⟨hs'_sub, hpa⟩
    have hred_k0 : redFinset s' ⊆ (range (2 * n)).erase (paritySwap a) :=
      (redFinset_subset s').trans hs'_k0
    have hrem_s : remFinset s = remFinset s' := by
      rw [← insert_erase ha_mem]
      change remFinset (insert a s') = remFinset s'
      by_cases ha_ev : Even a
      · exact remFinset_insert_gt_even hs'_lt ha_ev
      · have hpa_eq : paritySwap a = a - 1 := paritySwap_of_odd ha_ev
        exact remFinset_insert_gt_not_pred hs'_lt (hpa_eq ▸ hpa)
    have hred_s : redFinset s = insert a (redFinset s') := by
      rw [redFinset_def, hrem_s, redFinset_def]
      ext z
      simp only [mem_insert, mem_sdiff]
      constructor
      · rintro ⟨hzs, hzr⟩
        by_cases hza : z = a
        · exact Or.inl hza
        · exact Or.inr ⟨mem_erase.mpr ⟨hza, hzs⟩, hzr⟩
      · rintro (rfl | ⟨hzs', hzr⟩)
        · exact ⟨ha_mem, fun h ↦ absurd rfl (mem_erase.mp (remFinset_subset s' h)).1⟩
        · exact ⟨mem_of_mem_erase hzs', hzr⟩
    have hnot_range : ¬ (Even s.card ∧ s = range s.card) := by
      rintro ⟨hev, hrg⟩
      have hcard_pos : 0 < s.card := by omega
      have ha_eq : a = s.card - 1 := by
        have h1 : s.card - 1 ∈ range s.card := mem_range.mpr (by omega)
        rw [← hrg] at h1
        have hle := le_max' s (s.card - 1) h1
        have hlt : a < s.card := mem_range.mp (hrg ▸ ha_mem)
        omega
      have ha_odd : ¬ Even a := by rw [ha_eq, Nat.even_iff] at *; omega
      have hpa_eq : paritySwap a = a - 1 := paritySwap_of_odd ha_odd
      apply hpa
      rw [mem_erase, hrg, mem_range]
      exact ⟨by omega, by omega⟩
    have hkb_eq :
        columnRMatrixFinset
          (redFinset (columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) s').1)
          (columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) s').2 =
          ((range (2 * n)).erase (paritySwap a), redFinset s') := by
      rw [(columnRMatrixFinset_eq_swap_of_subset hs'_k0).2]
      exact (columnRMatrixFinset_eq_swap_of_subset hred_k0).1
    rw [watanabePreStepFinset_eq_of_miss hs hpa_lt hkb_eq, paritySwap_paritySwap, hred_s]
    split_ifs
    exact ⟨fun z hz ↦ hs'_lt z (redFinset_subset s' hz), rfl⟩
  · push Not at hpa
    have ha_odd : ¬ Even a := by
      intro ha_ev
      have hpa_eq : paritySwap a = a + 1 := paritySwap_of_even ha_ev
      have := hs'_lt _ hpa
      omega
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ ha_odd (h0 ▸ Even.zero)
    have hpa_eq : paritySwap a = a - 1 := paritySwap_of_odd ha_odd
    have ha1_mem : a - 1 ∈ s' := hpa_eq ▸ hpa
    let S := (range a).filter fun z ↦ Icc z (a - 1) ⊆ s'
    have hS_ne : S.Nonempty := max'_mem_filter_Icc_nonempty ha_pos ha1_mem
    let r := S.min' hS_ne
    have hr_mem := mem_filter.mp (S.min'_mem hS_ne)
    have hr_lt : r < a := mem_range.mp hr_mem.1
    have hr_sub : Icc r (a - 1) ⊆ s' := hr_mem.2
    by_cases hr0 : r = 0
    · have hs'_eq : s' = range a := by
        ext z
        constructor
        · intro hz; exact mem_range.mpr (hs'_lt z hz)
        · intro hz; exact hr_sub (mem_Icc.mpr ⟨by omega, by have := mem_range.mp hz; omega⟩)
      have hs_eq : s = range (a + 1) := by
        rw [← insert_erase ha_mem]
        change insert a s' = range (a + 1)
        rw [hs'_eq]
        ext z; simp only [mem_insert, mem_range]; omega
      have hcard_eq : s.card = a + 1 := by rw [hs_eq, card_range]
      have hev_card : Even s.card := by rw [hcard_eq, Nat.even_iff] at *; omega
      have hrg_eq : s = range s.card := by rw [hcard_eq, hs_eq]
      have hboth : Even s.card ∧ s = range s.card := ⟨hev_card, hrg_eq⟩
      have hkb_eq := watanabePreStep_r_zero ha_lt ha_odd ha_pos
      have hkb_eq' :
          columnRMatrixFinset
            (redFinset (columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) s').1)
            (columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) s').2 =
            ((range (2 * n)).erase 0, {0}) := by
        simpa [s', hs'_eq] using hkb_eq
      rw [watanabePreStepFinset_eq_of_miss hs (by omega : 0 < 2 * n) hkb_eq']
      have hp0 : paritySwap 0 = 1 := by simp [paritySwap_def]
      rw [hp0]
      split_ifs
      refine ⟨fun z hz ↦ by simp at hz; omega, by ext z; simp; tauto⟩
    · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have ha_ge3 : 3 ≤ a := by rw [Nat.even_iff] at ha_odd; omega
      have hr1_not : r - 1 ∉ s' := by
        intro hmem
        have hI : Icc (r - 1) (a - 1) ⊆ s' := fun z hz ↦ by
          rcases eq_or_lt_of_le (mem_Icc.mp hz).1 with hzr | hzr
          · rwa [← hzr]
          · exact hr_sub (mem_Icc.mpr ⟨by omega, (mem_Icc.mp hz).2⟩)
        have hle := S.min'_le (r - 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), hI⟩)
        omega
      let u := s'.filter (· < r - 1)
      have hu_sub : u ⊆ range (r - 1) := fun z hz ↦ mem_range.mpr (mem_filter.mp hz).2
      have hs'_eq : s' = u ∪ Icc r (a - 1) := by
        ext z
        simp only [u, mem_union, mem_filter, mem_Icc]
        constructor
        · intro hz
          by_cases hzr : z < r - 1
          · exact Or.inl ⟨hz, hzr⟩
          · have hlt := hs'_lt z hz
            have hne : z ≠ r - 1 := fun heq ↦ hr1_not (heq ▸ hz)
            exact Or.inr ⟨by omega, by omega⟩
        · rintro (⟨hz, _⟩ | hzI)
          · exact hz
          · exact hr_sub (mem_Icc.mpr hzI)
      have hs_eq : s = u ∪ Icc r a := by
        rw [← insert_erase ha_mem]
        change insert a s' = u ∪ Icc r a
        rw [hs'_eq]
        ext z
        by_cases hzu : z ∈ u
        · have := mem_range.mp (hu_sub hzu)
          simp [mem_insert, mem_union, hzu]
        · simp only [mem_insert, mem_union, mem_Icc, hzu, false_or]
          omega
      have hnot_range : ¬ (Even s.card ∧ s = range s.card) := by
        rintro ⟨_, hrg⟩
        have hr1_s : r - 1 ∈ s := by
          have : a ∈ s := ha_mem
          rw [hrg, mem_range] at this ⊢
          omega
        exact hr1_not (mem_erase.mpr ⟨by omega, hr1_s⟩)
      have hcamel : columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) s' =
          (u ∪ Icc (r - 1) (a - 2), (range (2 * n)).erase (r - 1)) := by
        rw [hpa_eq, hs'_eq]
        exact columnRMatrixFinset_camel hr_pos (by omega) (by omega) hu_sub
      let c := u ∪ Icc (r - 1) (a - 2)
      let d := (redFinset u).card + u.card
      have hu_sub_r : u ⊆ range r := hu_sub.trans (range_mono (by omega))
      have ha2_odd : ¬ Even (a - 2) := by rw [Nat.even_iff] at ha_odd ⊢; omega
      have hrem_c : remFinset c = remFinset u ∪ Icc (2 * (r - 1) - d) (a - 2) :=
        remFinset_union_Icc hu_sub (by omega) ha2_odd
      have hrem_s : remFinset s = remFinset u ∪ Icc (2 * r - d) a := by
        rw [hs_eq]
        exact remFinset_union_Icc hu_sub_r (by omega) ha_odd
      have hd_bound : (Even r → d ≤ r) ∧ (¬ Even r → d ≤ r - 1) := by
        refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
        · exact redFinset_add_card_le_of_subset_range_even (hu_sub.trans (range_mono (by omega))) hr
        · exact redFinset_add_card_le_of_subset_range_even hu_sub
            (by rw [Nat.even_iff] at hr ⊢; omega)
      have hd_le_r : d ≤ r := by
        by_cases hr : Even r
        · exact hd_bound.1 hr
        · exact (hd_bound.2 hr).trans (by omega)
      have hd_even : Even d := even_card_redFinset_add_card u
      let K := 2 * r - d
      have hK_def : 2 * r - d = K := rfl
      have hK_ge2 : 2 ≤ K := by
        rcases eq_or_lt_of_le hr_pos with hr1 | hr2
        · have h1_odd : ¬ Even (1 : ℕ) := by decide
          have := hd_bound.2 (hr1 ▸ h1_odd)
          omega
        · omega
      have hK_ge_r : r ≤ K := by omega
      have hK_even : Even K := by rcases hd_even with ⟨m, hm⟩; exact ⟨r - m, by omega⟩
      have hK_pred : 2 * (r - 1) - d = K - 2 := by omega
      rw [hK_pred] at hrem_c
      have hrem_u_sub : remFinset u ⊆ u := remFinset_subset u
      have hu_red_sub : redFinset u ⊆ range (r - 1) := (redFinset_subset u).trans hu_sub
      have hdisj_u_r1 : Disjoint u (Icc (r - 1) (a - 2)) := disjoint_left.mpr fun z hzu hzI ↦ by
        have := mem_range.mp (hu_sub hzu); have := (mem_Icc.mp hzI).1; omega
      have hdisj_u_r : Disjoint u (Icc r a) := disjoint_left.mpr fun z hzu hzI ↦ by
        have := mem_range.mp (hu_sub hzu); have := (mem_Icc.mp hzI).1; omega
      by_cases hKa : a < K
      · have hK_ge4 : 4 ≤ K := by omega
        have hrem_c_eq : remFinset c = remFinset u := by
          rw [hrem_c, Icc_eq_empty_of_lt (by omega), union_empty]
        have hrem_s_eq : remFinset s = remFinset u := by
          rw [hrem_s, Icc_eq_empty_of_lt (by omega), union_empty]
        have hred_c_eq : redFinset c = redFinset u ∪ Icc (r - 1) (a - 2) := by
          rw [redFinset_def, hrem_c_eq, redFinset_def]
          ext z; simp only [c, mem_sdiff, mem_union]
          constructor
          · rintro ⟨hzu | hzI, hnr⟩
            · exact Or.inl ⟨hzu, hnr⟩
            · exact Or.inr hzI
          · rintro (⟨hzu, hnr⟩ | hzI)
            · exact ⟨Or.inl hzu, hnr⟩
            · exact ⟨Or.inr hzI, fun h ↦ disjoint_left.mp hdisj_u_r1 (hrem_u_sub h) hzI⟩
        have hred_s_eq : redFinset s = redFinset u ∪ Icc r a := by
          rw [redFinset_def, hrem_s_eq, hs_eq, redFinset_def]
          ext z; simp only [mem_sdiff, mem_union]
          constructor
          · rintro ⟨hzu | hzI, hnr⟩
            · exact Or.inl ⟨hzu, hnr⟩
            · exact Or.inr hzI
          · rintro (⟨hzu, hnr⟩ | hzI)
            · exact ⟨Or.inl hzu, hnr⟩
            · exact ⟨Or.inr hzI, fun h ↦ disjoint_left.mp hdisj_u_r (hrem_u_sub h) hzI⟩
        have hstep2 := columnRMatrixFinset_camel_inv (m := 2 * n) hr_pos (by omega : r ≤ a - 1)
          (by omega : a - 1 < 2 * n) hu_red_sub
        rw [show a - 1 - 1 = a - 2 by omega] at hstep2
        have hkb_eq :
            columnRMatrixFinset
              (redFinset (columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) s').1)
              (columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) s').2 =
              ((range (2 * n)).erase (a - 1), redFinset u ∪ Icc r (a - 1)) := by
          rw [hcamel]
          dsimp only
          change columnRMatrixFinset (redFinset c) ((range (2 * n)).erase (r - 1)) = _
          rwa [hred_c_eq]
        rw [watanabePreStepFinset_eq_of_miss hs (by omega : a - 1 < 2 * n) hkb_eq]
        have ha1_even : Even (a - 1) := by rw [Nat.even_iff] at ha_odd ⊢; omega
        have hpa1 : paritySwap (a - 1) = a := by
          rw [paritySwap_of_even ha1_even]
          omega
        rw [hpa1]
        split_ifs
        rw [hred_s_eq]
        refine ⟨fun z hz ↦ ?_, ?_⟩
        · rcases mem_union.mp hz with hzu | hzI
          · exact (mem_range.mp (hu_red_sub hzu)).trans (by omega)
          · have := mem_Icc.mp hzI; omega
        · ext z
          by_cases hzu : z ∈ redFinset u
          · have := mem_range.mp (hu_red_sub hzu)
            simp [mem_insert, mem_union, hzu]
          · simp only [mem_insert, mem_union, mem_Icc, hzu, false_or]
            omega
      · have hKa_le : K ≤ a := not_lt.mp hKa
        have hKa_odd : K + 1 ≤ a := by rw [Nat.even_iff] at hK_even ha_odd; omega
        by_cases hKr : K = r
        · have hr_even : Even r := by rw [← hKr]; exact hK_even
          have hr_ge2 : 2 ≤ r := by rw [Nat.even_iff] at hr_even; omega
          have hr2_mem : r - 2 ∈ redFinset u := by
            have hr2_u : r - 2 ∈ u := by
              by_contra hnot
              have hus : u ⊆ range (r - 2) := fun z hz ↦ by
                have := mem_range.mp (hu_sub hz)
                have hne : z ≠ r - 2 := fun h ↦ hnot (h ▸ hz)
                exact mem_range.mpr (by omega)
              have hr2_even : Even (r - 2) := by rw [Nat.even_iff] at hr_even ⊢; omega
              have := redFinset_add_card_le_of_subset_range_even hus hr2_even
              omega
            have hr2_even : Even (r - 2) := by rw [Nat.even_iff] at hr_even ⊢; omega
            have hr2_not_rem : r - 2 ∉ remFinset u := fun h ↦ by
              rw [← paritySwap_mem_remFinset_iff] at h
              have hp2 : paritySwap (r - 2) = r - 1 := by
                rw [paritySwap_of_even hr2_even]
                omega
              rw [hp2] at h
              exact absurd (mem_range.mp (hu_sub (hrem_u_sub h))) (lt_irrefl _)
            exact mem_sdiff.mpr ⟨hr2_u, hr2_not_rem⟩
          have hred_c_eq : redFinset c = (redFinset u).erase (r - 2) := by
            rw [redFinset_def, hrem_c, hKr, redFinset_def]
            ext z; simp only [c, mem_sdiff, mem_union, mem_Icc, mem_erase]
            constructor
            · rintro ⟨hzu | hzI, hnr⟩
              · exact ⟨fun h ↦ hnr (Or.inr ⟨by omega, by omega⟩), hzu, fun h ↦ hnr (Or.inl h)⟩
              · exfalso; exact hnr (Or.inr ⟨by omega, hzI.2⟩)
            · rintro ⟨hne, hzu, hnr⟩
              have hzr : z < r - 1 := mem_range.mp (hu_sub hzu)
              exact ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦ hne (by omega)⟩
          have hred_s_eq : redFinset s = redFinset u := by
            rw [redFinset_def, hrem_s, hK_def, hKr, hs_eq, redFinset_def]
            ext z; simp only [mem_sdiff, mem_union, mem_Icc]
            constructor
            · rintro ⟨hzu | hzI, hnr⟩
              · exact ⟨hzu, fun h ↦ hnr (Or.inl h)⟩
              · exact absurd (Or.inr hzI) hnr
            · rintro ⟨hzu, hnr⟩
              have hzr : z < r - 1 := mem_range.mp (hu_sub hzu)
              exact ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦ by omega⟩
          have hred_sub_k : redFinset c ⊆ (range (2 * n)).erase (r - 1) := by
            rw [hred_c_eq]
            intro z hz
            have hz' := mem_range.mp (hu_red_sub (mem_of_mem_erase hz))
            exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
          have hkb_eq :
              columnRMatrixFinset
                (redFinset (columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) s').1)
                (columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) s').2 =
                ((range (2 * n)).erase (r - 1), (redFinset u).erase (r - 2)) := by
            rw [hcamel]
            dsimp only
            change columnRMatrixFinset (redFinset c) ((range (2 * n)).erase (r - 1)) = _
            rw [(columnRMatrixFinset_eq_swap_of_subset hred_sub_k).1, hred_c_eq]
          rw [watanabePreStepFinset_eq_of_miss hs (by omega : r - 1 < 2 * n) hkb_eq]
          have hr1_odd : ¬ Even (r - 1) := by rw [Nat.even_iff] at hr_even ⊢; omega
          have hp1 : paritySwap (r - 1) = r - 2 := paritySwap_of_odd hr1_odd
          rw [hp1]
          split_ifs
          rw [hred_s_eq]
          refine ⟨fun z hz ↦ ?_, insert_erase hr2_mem⟩
          have hz' := mem_range.mp (hu_red_sub (mem_of_mem_erase hz))
          have hne := (mem_erase.mp hz).1
          omega
        · by_cases hKr1 : K = r + 1
          · have hr_odd : ¬ Even r := by
              rw [hKr1] at hK_even; rw [Nat.even_iff] at hK_even ⊢; omega
            have hr1_even : Even (r - 1) := by rw [Nat.even_iff] at hr_odd ⊢; omega
            have hred_c_eq : redFinset c = redFinset u := by
              rw [redFinset_def, hrem_c, hKr1, redFinset_def]
              have hK2 : r + 1 - 2 = r - 1 := by omega
              rw [hK2]
              ext z; simp only [c, mem_sdiff, mem_union, mem_Icc]
              constructor
              · rintro ⟨hzu | hzI, hnr⟩
                · exact ⟨hzu, fun h ↦ hnr (Or.inl h)⟩
                · exact absurd (Or.inr hzI) hnr
              · rintro ⟨hzu, hnr⟩
                have hzr : z < r - 1 := mem_range.mp (hu_sub hzu)
                exact ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦ by omega⟩
            have hred_s_eq : redFinset s = insert r (redFinset u) := by
              rw [redFinset_def, hrem_s, hK_def, hKr1, hs_eq, redFinset_def]
              ext z; simp only [mem_insert, mem_sdiff, mem_union, mem_Icc]
              constructor
              · rintro ⟨hzu | hzI, hnr⟩
                · exact Or.inr ⟨hzu, fun h ↦ hnr (Or.inl h)⟩
                · exact Or.inl (by omega)
              · rintro (rfl | ⟨hzu, hnr⟩)
                · refine ⟨Or.inr ⟨le_rfl, by omega⟩,
                    fun h ↦ h.elim (fun hu_r ↦ ?_) (fun hI ↦ by omega)⟩
                  exact absurd (mem_range.mp (hu_sub (hrem_u_sub hu_r))) (by omega)
                · have hzr : z < r - 1 := mem_range.mp (hu_sub hzu)
                  exact ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦ by omega⟩
            have hred_sub_k : redFinset c ⊆ (range (2 * n)).erase (r - 1) := by
              rw [hred_c_eq]
              intro z hz
              have hz' := mem_range.mp (hu_red_sub hz)
              exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
            have hkb_eq :
                columnRMatrixFinset
                  (redFinset (columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) s').1)
                  (columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) s').2 =
                  ((range (2 * n)).erase (r - 1), redFinset u) := by
              rw [hcamel]
              dsimp only
              change columnRMatrixFinset (redFinset c) ((range (2 * n)).erase (r - 1)) = _
              rw [(columnRMatrixFinset_eq_swap_of_subset hred_sub_k).1, hred_c_eq]
            rw [watanabePreStepFinset_eq_of_miss hs (by omega : r - 1 < 2 * n) hkb_eq]
            have hp1 : paritySwap (r - 1) = r := by
              rw [paritySwap_of_even hr1_even]
              omega
            rw [hp1]
            split_ifs
            rw [hred_s_eq]
            exact ⟨fun z hz ↦ (mem_range.mp (hu_red_sub hz)).trans (by omega), rfl⟩
          · have hK_ge : r + 2 ≤ K := by omega
            have hK_ge3 : 3 ≤ K := by omega
            have hred_c_eq : redFinset c = redFinset u ∪ Icc (r - 1) (K - 3) := by
              rw [redFinset_def, hrem_c, redFinset_def]
              ext z; simp only [c, mem_sdiff, mem_union, mem_Icc]
              constructor
              · rintro ⟨hzu | hzI, hnr⟩
                · exact Or.inl ⟨hzu, fun h ↦ hnr (Or.inl h)⟩
                · exact Or.inr ⟨hzI.1, by omega⟩
              · rintro (⟨hzu, hnr⟩ | hzI)
                · have hzr := mem_range.mp (hu_sub hzu)
                  exact ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦ by omega⟩
                · refine ⟨Or.inr ⟨hzI.1, by omega⟩,
                    fun h ↦ h.elim (fun hu_r ↦ ?_) (fun hI ↦ by omega)⟩
                  have := mem_range.mp (hu_sub (hrem_u_sub hu_r))
                  omega
            have hred_s_eq : redFinset s = redFinset u ∪ Icc r (K - 1) := by
              rw [redFinset_def, hrem_s, hs_eq, redFinset_def]
              ext z; simp only [mem_sdiff, mem_union, mem_Icc]
              constructor
              · rintro ⟨hzu | hzI, hnr⟩
                · exact Or.inl ⟨hzu, fun h ↦ hnr (Or.inl h)⟩
                · exact Or.inr ⟨hzI.1, by omega⟩
              · rintro (⟨hzu, hnr⟩ | hzI)
                · have hzr := mem_range.mp (hu_sub hzu)
                  exact ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦ by omega⟩
                · refine ⟨Or.inr ⟨hzI.1, by omega⟩,
                    fun h ↦ h.elim (fun hu_r ↦ ?_) (fun hI ↦ by omega)⟩
                  have := mem_range.mp (hu_sub (hrem_u_sub hu_r))
                  omega
            have hstep2 := columnRMatrixFinset_camel_inv (m := 2 * n) hr_pos (by omega : r ≤ K - 2)
              (by omega : K - 2 < 2 * n) hu_red_sub
            rw [show K - 2 - 1 = K - 3 by omega] at hstep2
            have hkb_eq :
                columnRMatrixFinset
                  (redFinset (columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) s').1)
                  (columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) s').2 =
                  ((range (2 * n)).erase (K - 2), redFinset u ∪ Icc r (K - 2)) := by
              rw [hcamel]
              dsimp only
              change columnRMatrixFinset (redFinset c) ((range (2 * n)).erase (r - 1)) = _
              rwa [hred_c_eq]
            rw [watanabePreStepFinset_eq_of_miss hs (by omega : K - 2 < 2 * n) hkb_eq]
            have hK2_even : Even (K - 2) := by rw [Nat.even_iff] at hK_even ⊢; omega
            have hpK : paritySwap (K - 2) = K - 1 := by
              rw [paritySwap_of_even hK2_even]
              omega
            rw [hpK]
            split_ifs
            rw [hred_s_eq]
            refine ⟨fun z hz ↦ ?_, ?_⟩
            · rcases mem_union.mp hz with hzu | hzI
              · exact (mem_range.mp (hu_red_sub hzu)).trans (by omega)
              · have := mem_Icc.mp hzI; omega
            · ext z
              by_cases hzu : z ∈ redFinset u
              · have := mem_range.mp (hu_red_sub hzu)
                simp [mem_insert, mem_union, hzu]
              · simp only [mem_insert, mem_union, mem_Icc, hzu, false_or]
                omega

/-- Evaluation of `watanabeStepFinset n s hs`: it always coincides with `redFinset s` for
`s ⊆ Finset.range (2 * n)` and `2 ≤ s.card`. -/
theorem watanabeStepFinset_eq {n : ℕ} {s : Finset ℕ} (hs : s.Nonempty)
    (hs_sub : s ⊆ range (2 * n)) (hs_card : 2 ≤ s.card) :
    watanabeStepFinset n s hs = redFinset s := by
  have ⟨_, hpre⟩ := watanabePreStepFinset_eq hs hs_sub hs_card
  rw [watanabeStepFinset]
  dsimp only
  rw [hpre]
  by_cases h1 : Even s.card ∧ s = range s.card
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    have hcard01 : ({0, 1} : Finset ℕ).card = 2 ∧ ({0, 1} : Finset ℕ) = {0, 1} := by decide
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcard01 h]
    exact ((redFinset_eq_empty_iff s).mpr h1).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    split_ifs with h2
    · exfalso
      have hsym : IsSymplecticFinset (redFinset s) := isSymplecticFinset_redFinset s
      rw [h2.2, isSymplecticFinset_pair_iff (by decide : (0 : ℕ) < 1)] at hsym
      omega
    · rfl

private theorem max'_toColFinset {m l : ℕ} (T : BoundedSSYT m (vertical (l + 1)))
    (hne : (toColFinset T).Nonempty) : (toColFinset T).max' hne = T.val l 0 := by
  refine le_antisymm (max'_le _ _ _ fun z hz ↦ ?_)
    (le_max' _ _ ((mem_toColFinset T).mpr ⟨l, by simp, rfl⟩))
  obtain ⟨i, hi, rfl⟩ := (mem_toColFinset T).mp hz
  rcases eq_or_lt_of_le (by omega : i ≤ l) with rfl | hlt_i
  · exact le_rfl
  · exact (T.strictMono_colZero hlt_i (by simp)).le

private theorem watanabe_kb_subset_range {n : ℕ} {s : Finset ℕ} (hs : s.Nonempty)
    (hs_sub : s ⊆ range (2 * n)) :
    let a := s.max' hs
    let cd := columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) (s.erase a)
    (columnRMatrixFinset (redFinset cd.1) cd.2).1 ⊆ range (2 * n) := by
  intro a cd
  have h1 : (range (2 * n)).erase (paritySwap a) ⊆ range (2 * n) := erase_subset _ _
  have h2 : s.erase a ⊆ range (2 * n) := (erase_subset _ _).trans hs_sub
  have hcd1 : cd.1 ⊆ range (2 * n) :=
    (columnRMatrixFinset_fst_subset _ _).trans (union_subset h1 h2)
  have hcd2 : cd.2 ⊆ range (2 * n) :=
    (columnRMatrixFinset_snd_subset _ _).trans (union_subset h1 h2)
  exact (columnRMatrixFinset_fst_subset _ _).trans
    (union_subset ((redFinset_subset _).trans hcd1) hcd2)

private theorem watanabe_kb_card_sdiff {n : ℕ} {s : Finset ℕ} (hs : s.Nonempty)
    (hs_sub : s ⊆ range (2 * n)) :
    let a := s.max' hs
    let cd := columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) (s.erase a)
    (range (2 * n) \ (columnRMatrixFinset (redFinset cd.1) cd.2).1).card = 1 := by
  intro a cd
  have hsub := watanabe_kb_subset_range hs hs_sub
  have ha_lt : a < 2 * n := mem_range.mp (hs_sub (max'_mem s hs))
  have hpa_mem : paritySwap a ∈ range (2 * n) :=
    mem_range.mpr ((paritySwap_lt_two_mul_iff _ _).mpr ha_lt)
  rw [card_sdiff_of_subset hsub, card_range, columnRMatrixFinset_fst_card,
    columnRMatrixFinset_snd_card, card_erase_of_mem hpa_mem, card_range]
  have h2n : 1 ≤ 2 * n := by omega
  omega

private theorem watanabe_pre_step_cols_eq {n l : ℕ} (hn_pos : 0 < n)
    (T : BoundedSSYT (2 * n) (vertical (l + 2))) (hne : (toColFinset T).Nonempty) :
    let p := colSplitTop T
    let cd := columnRMatrix (colK p.val.1, p.val.2)
    let kb := columnRMatrix (redCol cd.1, cd.2)
    let btop := colKInv hn_pos kb.1
    watanabePreStepFinset n (toColFinset T) hne = (btop.val 0 0, toColFinset kb.2) := by
  intro p cd kb btop
  have hmax := max'_toColFinset T hne
  have htop_fst : p.val.1.val 0 0 = T.val (l + 1) 0 := colSplitTop_fst_apply T
  have hk_eq : toColFinset kb.1 =
      (columnRMatrixFinset (redFinset (columnRMatrixFinset
        ((range (2 * n)).erase (paritySwap (T.val (l + 1) 0)))
        ((toColFinset T).erase (T.val (l + 1) 0))).1)
        (columnRMatrixFinset
        ((range (2 * n)).erase (paritySwap (T.val (l + 1) 0)))
        ((toColFinset T).erase (T.val (l + 1) 0))).2).1 := by
    simp [kb, cd, p, htop_fst]
  have hb_eq : toColFinset kb.2 =
      (columnRMatrixFinset (redFinset (columnRMatrixFinset
        ((range (2 * n)).erase (paritySwap (T.val (l + 1) 0)))
        ((toColFinset T).erase (T.val (l + 1) 0))).1)
        (columnRMatrixFinset
        ((range (2 * n)).erase (paritySwap (T.val (l + 1) 0)))
        ((toColFinset T).erase (T.val (l + 1) 0))).2).2 := by
    simp [kb, cd, p, htop_fst]
  have hmiss : (range (2 * n) \ toColFinset kb.1).card = 1 := by
    rw [card_sdiff_of_subset (toColFinset_subset_range kb.1), card_range, card_toColFinset]
    omega
  have hmiss_ne : (range (2 * n) \ toColFinset kb.1).Nonempty := card_pos.mp (by omega)
  obtain ⟨hy_lt, hkb_er⟩ :=
    erase_unique_of_card_sdiff_one (toColFinset_subset_range kb.1) hmiss hmiss_ne
  have hbt_eq : btop.val 0 0 = paritySwap ((range (2 * n) \ toColFinset kb.1).min' hmiss_ne) := by
    have hmem : btop.val 0 0 ∈ toColFinset btop :=
      (mem_toColFinset _).mpr ⟨0, by simp, rfl⟩
    rw [toColFinset_colKInv hn_pos kb.1 hy_lt hkb_er, mem_singleton] at hmem
    exact hmem
  rw [hbt_eq, watanabePreStepFinset]
  simp_rw [hmax, ← hk_eq, ← hb_eq]
  split_ifs
  rfl

/-- Watanabe's inductive composition on a single-column tableau `T : BoundedSSYT (2 * n)
(vertical (l + 2))` (Watanabe Corollary 4.4.3), executing
`colPi ∘ colAppendTop ∘ (colKInv, id) ∘ columnRMatrix ∘ (redCol, id) ∘ columnRMatrix ∘ (colK, id) ∘
colSplitTop`. -/
@[expose] def watanabeStep (n : ℕ) {l : ℕ} (T : BoundedSSYT (2 * n) (vertical (l + 2))) :
    Σ t, BoundedSSYT (2 * n) (vertical t) :=
  have hn_pos : 0 < n := by
    have hlt0 : T.val 0 0 < T.val 1 0 := T.strictMono_colZero Nat.zero_lt_one (by simp)
    have hbd1 : T.val 1 0 < 2 * n := T.property 1 0 (by simp)
    omega
  let p := colSplitTop T
  let cd := columnRMatrix (colK p.val.1, p.val.2)
  let kb := columnRMatrix (redCol cd.1, cd.2)
  let btop := colKInv hn_pos kb.1
  have hlt : ∀ x ∈ toColFinset kb.2, x < btop.val 0 0 := by
    have hne : (toColFinset T).Nonempty := card_pos.mp (by rw [card_toColFinset]; omega)
    have ⟨hpre_lt, _⟩ := watanabePreStepFinset_eq hne (toColFinset_subset_range T)
      (by rw [card_toColFinset]; omega)
    have hpre := watanabe_pre_step_cols_eq hn_pos T hne
    intro x hx
    rw [hpre] at hpre_lt
    exact hpre_lt x hx
  colPi ⟨redColLen cd.1 + 1, colAppendTop ⟨(btop, kb.2), hlt⟩⟩

private theorem sigma_eq_of_toColFinset_eq {m t₁ t₂ : ℕ}
    {A : BoundedSSYT m (vertical t₁)} {B : BoundedSSYT m (vertical t₂)}
    (h : toColFinset A = toColFinset B) :
    (⟨t₁, A⟩ : Σ t, BoundedSSYT m (vertical t)) = ⟨t₂, B⟩ := by
  have ht : t₁ = t₂ := by rw [← card_toColFinset A, h, card_toColFinset B]
  subst ht
  congr 1
  exact toColFinset_injective _ _ h

private theorem eq_of_insert_lt_eq {a₁ a₂ : ℕ} {b₁ b₂ : Finset ℕ}
    (h₁ : ∀ z ∈ b₁, z < a₁) (h₂ : ∀ z ∈ b₂, z < a₂)
    (heq : insert a₁ b₁ = insert a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    have hm1 : a₁ ∈ insert a₂ b₂ := heq ▸ mem_insert_self _ _
    have hm2 : a₂ ∈ insert a₁ b₁ := heq.symm ▸ mem_insert_self _ _
    rcases mem_insert.mp hm1 with h1 | h1
    · exact h1
    · rcases mem_insert.mp hm2 with h2 | h2
      · exact h2.symm
      · exact absurd ((h₂ _ h1).trans (h₁ _ h2)) (lt_irrefl _)
  refine ⟨ha, ?_⟩
  subst ha
  have hn1 : a₁ ∉ b₁ := fun h ↦ lt_irrefl _ (h₁ _ h)
  have hn2 : a₁ ∉ b₂ := fun h ↦ lt_irrefl _ (h₂ _ h)
  have he := congrArg (·.erase a₁) heq
  rwa [erase_insert hn1, erase_insert hn2] at he

/-- Watanabe's inductive composition `watanabeStep n T` equals `⟨redColLen T, redCol T⟩`
(Watanabe Corollary 4.4.3). -/
theorem watanabeStep_eq_redCol {n l : ℕ} (T : BoundedSSYT (2 * n) (vertical (l + 2))) :
    watanabeStep n T = ⟨redColLen T, redCol T⟩ := by
  have hn_pos : 0 < n := by
    have hlt0 : T.val 0 0 < T.val 1 0 := T.strictMono_colZero Nat.zero_lt_one (by simp)
    have hbd1 : T.val 1 0 < 2 * n := T.property 1 0 (by simp)
    omega
  have hne : (toColFinset T).Nonempty := card_pos.mp (by rw [card_toColFinset]; omega)
  have hstep := watanabeStepFinset_eq hne (toColFinset_subset_range T)
    (by rw [card_toColFinset]; omega)
  have hpre := watanabe_pre_step_cols_eq hn_pos T hne
  have hb_col : toColFinset (watanabeStep n T).2 = redFinset (toColFinset T) := by
    rw [watanabeStep, toColFinset_colPi]
    dsimp only
    rw [toColFinset_colAppendTop]
    let p := colSplitTop T
    let cd := columnRMatrix (colK p.val.1, p.val.2)
    let kb := columnRMatrix (redCol cd.1, cd.2)
    let btop := colKInv hn_pos kb.1
    have hcard_b : (insert (btop.val 0 0) (toColFinset kb.2)).card = redColLen cd.1 + 1 := by
      rw [card_insert_of_notMem, card_toColFinset]
      have ⟨hpre_lt, _⟩ := watanabePreStepFinset_eq hne (toColFinset_subset_range T)
        (by rw [card_toColFinset]; omega)
      rw [hpre] at hpre_lt
      exact fun h ↦ lt_irrefl _ (hpre_lt _ h)
    dsimp only [p, cd, kb, btop] at hcard_b
    rw [watanabeStepFinset, hpre] at hstep
    dsimp only at hstep
    rw [hcard_b] at hstep
    exact hstep
  exact sigma_eq_of_toColFinset_eq (hb_col.trans (toColFinset_redCol T).symm)

/-! ### Part 3: Injectivity of `redFinset` and `redCol` -/

/-- `redFinset` is injective on finite sets of any fixed cardinality (Watanabe Cor. 4.4.3). -/
theorem redFinset_injOn_card (l : ℕ) :
    Set.InjOn redFinset {s : Finset ℕ | s.card = l} := by
  induction l with
  | zero =>
    intro s₁ hs₁ s₂ hs₂ _
    rw [Set.mem_ofPred_eq, card_eq_zero] at hs₁ hs₂
    rw [hs₁, hs₂]
  | succ l ih =>
    intro s₁ hs₁ s₂ hs₂ hred
    rcases eq_or_ne l 0 with rfl | hl_pos
    · have hc₁ : s₁.card = 1 := hs₁
      have hc₂ : s₂.card = 1 := hs₂
      have hr₁ : redFinset s₁ = s₁ := (redFinset_eq_self_iff s₁).mpr fun i hi ↦ by
        change i < s₁.card at hi; rw [hc₁] at hi
        obtain rfl : i = 0 := by omega
        exact Nat.zero_le _
      have hr₂ : redFinset s₂ = s₂ := (redFinset_eq_self_iff s₂).mpr fun i hi ↦ by
        change i < s₂.card at hi; rw [hc₂] at hi
        obtain rfl : i = 0 := by omega
        exact Nat.zero_le _
      rwa [hr₁, hr₂] at hred
    · have hs₁_card : s₁.card = l + 1 := hs₁
      have hs₂_card : s₂.card = l + 1 := hs₂
      by_cases hempty : redFinset s₁ = ∅
      · have h1 := (redFinset_eq_empty_iff s₁).mp hempty
        have h2 := (redFinset_eq_empty_iff s₂).mp (hred ▸ hempty)
        rw [h1.2, h2.2, hs₁_card, hs₂_card]
      · have hne1 : s₁.Nonempty := card_pos.mp (by omega)
        have hne2 : s₂.Nonempty := card_pos.mp (by omega)
        let n := max (s₁.sup id) (s₂.sup id) + 1
        have hn_def : n = max (s₁.sup id) (s₂.sup id) + 1 := rfl
        have hs₁_sub : s₁ ⊆ range (2 * n) := fun z hz ↦ by
          have hle1 : z ≤ s₁.sup id := le_sup (f := id) hz
          have hle2 : s₁.sup id ≤ max (s₁.sup id) (s₂.sup id) := le_max_left _ _
          exact mem_range.mpr (by omega)
        have hs₂_sub : s₂ ⊆ range (2 * n) := fun z hz ↦ by
          have hle1 : z ≤ s₂.sup id := le_sup (f := id) hz
          have hle2 : s₂.sup id ≤ max (s₁.sup id) (s₂.sup id) := le_max_right _ _
          exact mem_range.mpr (by omega)
        have hs₁_2 : 2 ≤ s₁.card := by rw [hs₁_card]; omega
        have hs₂_2 : 2 ≤ s₂.card := by rw [hs₂_card]; omega
        have hw1 := watanabePreStepFinset_eq hne1 hs₁_sub hs₁_2
        have hw2 := watanabePreStepFinset_eq hne2 hs₂_sub hs₂_2
        have hn1 : ¬ (Even s₁.card ∧ s₁ = range s₁.card) := fun h ↦
          hempty ((redFinset_eq_empty_iff s₁).mpr h)
        have hn2 : ¬ (Even s₂.card ∧ s₂ = range s₂.card) := fun h ↦
          hempty (hred ▸ (redFinset_eq_empty_iff s₂).mpr h)
        have hpre_eq : insert (watanabePreStepFinset n s₁ hne1).1
            (watanabePreStepFinset n s₁ hne1).2 =
            insert (watanabePreStepFinset n s₂ hne2).1
              (watanabePreStepFinset n s₂ hne2).2 := by
          rw [hw1.2, hw2.2]
          split_ifs
          exact hred
        obtain ⟨htop_eq, hbot_eq⟩ := eq_of_insert_lt_eq hw1.1 hw2.1 hpre_eq
        let a₁ := s₁.max' hne1
        let s₁' := s₁.erase a₁
        let k₁ := (range (2 * n)).erase (paritySwap a₁)
        let cd₁ := columnRMatrixFinset k₁ s₁'
        let a₂ := s₂.max' hne2
        let s₂' := s₂.erase a₂
        let k₂ := (range (2 * n)).erase (paritySwap a₂)
        let cd₂ := columnRMatrixFinset k₂ s₂'
        have hkb1_card := watanabe_kb_card_sdiff hne1 hs₁_sub
        have hkb2_card := watanabe_kb_card_sdiff hne2 hs₂_sub
        have hkb_ne1 :
            (range (2 * n) \ (columnRMatrixFinset (redFinset cd₁.1) cd₁.2).1).Nonempty :=
          card_pos.mp (hkb1_card ▸ Nat.zero_lt_one)
        have hkb_ne2 :
            (range (2 * n) \ (columnRMatrixFinset (redFinset cd₂.1) cd₂.2).1).Nonempty :=
          card_pos.mp (hkb2_card ▸ Nat.zero_lt_one)
        rw [watanabePreStepFinset_pos hne1 hkb_ne1,
          watanabePreStepFinset_pos hne2 hkb_ne2] at htop_eq hbot_eq
        dsimp only at htop_eq hbot_eq
        have hmin_eq :
            (range (2 * n) \ (columnRMatrixFinset (redFinset cd₁.1) cd₁.2).1).min' hkb_ne1 =
            (range (2 * n) \ (columnRMatrixFinset (redFinset cd₂.1) cd₂.2).1).min' hkb_ne2 :=
          paritySwap_injective htop_eq
        obtain ⟨_, hkb1_er⟩ := erase_unique_of_card_sdiff_one
          (watanabe_kb_subset_range hne1 hs₁_sub) hkb1_card hkb_ne1
        obtain ⟨_, hkb2_er⟩ := erase_unique_of_card_sdiff_one
          (watanabe_kb_subset_range hne2 hs₂_sub) hkb2_card hkb_ne2
        have hkb_fst : (columnRMatrixFinset (redFinset cd₁.1) cd₁.2).1 =
            (columnRMatrixFinset (redFinset cd₂.1) cd₂.2).1 := by
          rw [hkb1_er, hkb2_er, hmin_eq]
        have hkb_eq : columnRMatrixFinset (redFinset cd₁.1) cd₁.2 =
            columnRMatrixFinset (redFinset cd₂.1) cd₂.2 := Prod.ext hkb_fst hbot_eq
        have hinv := congrArg (fun p ↦ columnRMatrixFinset p.1 p.2) hkb_eq
        rw [columnRMatrixFinset_involutive, columnRMatrixFinset_involutive] at hinv
        have hred_cd : redFinset cd₁.1 = redFinset cd₂.1 := (Prod.ext_iff.mp hinv).1
        have hcd₂ : cd₁.2 = cd₂.2 := (Prod.ext_iff.mp hinv).2
        have hc_cd₁ : cd₁.1.card = l := by
          rw [columnRMatrixFinset_fst_card, card_erase_of_mem (max'_mem s₁ hne1), hs₁_card]
          omega
        have hc_cd₂ : cd₂.1.card = l := by
          rw [columnRMatrixFinset_fst_card, card_erase_of_mem (max'_mem s₂ hne2), hs₂_card]
          omega
        have hcd₁ : cd₁.1 = cd₂.1 := ih hc_cd₁ hc_cd₂ hred_cd
        have hcd_eq : columnRMatrixFinset k₁ s₁' = columnRMatrixFinset k₂ s₂' :=
          Prod.ext hcd₁ hcd₂
        have hinv0 := congrArg (fun p ↦ columnRMatrixFinset p.1 p.2) hcd_eq
        rw [columnRMatrixFinset_involutive, columnRMatrixFinset_involutive] at hinv0
        have hk_eq : k₁ = k₂ := (Prod.ext_iff.mp hinv0).1
        have hs'_eq : s₁' = s₂' := (Prod.ext_iff.mp hinv0).2
        have ha_eq : a₁ = a₂ := by
          apply paritySwap_injective
          have hpa1 : paritySwap a₁ < 2 * n :=
            (paritySwap_lt_two_mul_iff _ _).mpr (mem_range.mp (hs₁_sub (max'_mem s₁ hne1)))
          have hmem : paritySwap a₁ ∈ range (2 * n) \ k₂ := by
            rw [← hk_eq, mem_sdiff]
            exact ⟨mem_range.mpr hpa1, fun h ↦ (mem_erase.mp h).1 rfl⟩
          rw [mem_sdiff] at hmem
          by_contra hne
          exact hmem.2 (mem_erase.mpr ⟨hne, hmem.1⟩)
        rw [← insert_erase (max'_mem s₁ hne1), ← insert_erase (max'_mem s₂ hne2)]
        change insert a₁ s₁' = insert a₂ s₂'
        rw [ha_eq, hs'_eq]

/-- If `s₁.card = s₂.card` and `redFinset s₁ = redFinset s₂`, then `s₁ = s₂`. -/
theorem redFinset_eq_of_card_eq {s₁ s₂ : Finset ℕ} (hc : s₁.card = s₂.card)
    (hred : redFinset s₁ = redFinset s₂) : s₁ = s₂ :=
  redFinset_injOn_card s₁.card rfl hc.symm hred

/-- Injectivity of `redCol` via its underlying entry set. -/
theorem redCol_toColFinset_injective {n l : ℕ} {T₁ T₂ : BoundedSSYT (2 * n) (vertical l)}
    (h : toColFinset (redCol T₁) = toColFinset (redCol T₂)) : T₁ = T₂ := by
  apply toColFinset_injective
  rw [toColFinset_redCol, toColFinset_redCol] at h
  exact redFinset_eq_of_card_eq ((card_toColFinset T₁).trans (card_toColFinset T₂).symm) h

/-- Injectivity of Watanabe's symplectic reduction map on `TauCeti.BoundedSSYT (2 * n) (vertical l)`
into symplectic single-column tableaux of admissible reduced height `t ≤ min l (2 * n - l)` with
`Even (l - t)` (Watanabe Prop. 4.3.6 / Cor. 4.4.3). -/
theorem redCol_sigma_injective (n l : ℕ) :
    Function.Injective (fun T : BoundedSSYT (2 * n) (vertical l) ↦
      (⟨⟨redColLen T, redCol T⟩,
        ⟨redColLen_le_min T, even_sub_redColLen T, isSymplectic_redCol T⟩⟩ :
        {p : Σ t, BoundedSSYT (2 * n) (vertical t) //
          p.1 ≤ min l (2 * n - l) ∧ Even (l - p.1) ∧ IsSymplectic p.2})) := by
  intro T₁ T₂ h
  have hsig : (⟨redColLen T₁, redCol T₁⟩ : Σ t, BoundedSSYT (2 * n) (vertical t)) =
      ⟨redColLen T₂, redCol T₂⟩ := congrArg Subtype.val h
  rcases Sigma.ext_iff.mp hsig with ⟨hl, he⟩
  exact redCol_toColFinset_injective (heq_toColFinset_eq hl _ _ he)

end SymplecticTableau
