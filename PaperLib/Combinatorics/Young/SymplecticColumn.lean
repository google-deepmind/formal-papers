module

public import PaperLib.Combinatorics.Young.SymplecticTableau

import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.Fintype.Card

/-!
# Symplectic Young Tableaux, Column Correspondence, and Parity-Swapping Involution

This module develops King's symplectic Young tableaux on `{1, …, 2n}` (encoded in 0-based
`TauCeti.BoundedSSYT (2 * n) μ` over `{0, …, 2n - 1}`), the canonical 1-based column
correspondence for `YoungDiagram.vertical l`, King–Watanabe column existence and sublist
invariance properties, the parity-swapping involution `paritySwap` on `ℤ` and `ℕ`, and concrete
witnesses at `n = 2`, factored onto `SymplecticTableau.IsSymplectic`,
`SymplecticTableau.toColList`, `SymplecticTableau.ofColFinset`, and
`SymplecticTableau.paritySwap` / `SymplecticTableau.paritySwapInt`.

## Main declarations

- **Symplectic predicate and type**: `TauCeti.BoundedSSYT.IsKingSymplectic`,
  `Young.SymplecticTableau` (`instFintype`, `instUniqueBot`).
- **1-based column correspondence**: `TauCeti.BoundedSSYT.colList`, `Young.IsStrictBoundedColumn`,
  `Young.ofColList`, `Young.boundedSSYTColEquiv`, `Young.IsSymplecticCol`,
  `TauCeti.BoundedSSYT.isKingSymplectic_iff_isSymplecticCol`,
  `Young.SymplecticTableau.colEquiv`.
- **King–Watanabe column and shape properties**:
  `Young.SymplecticTableau.colLen_zero_le_of_nonempty`,
  `Young.IsSymplecticCol.le_last_add_one_div_two`, `Young.IsStrictBoundedColumn.sublist`,
  `Young.IsSymplecticCol.sublist`, `Young.SymplecticTableau.oddCol`,
  `Young.SymplecticTableau.evenCol`, `Young.SymplecticTableau.nonempty_vertical_iff`,
  `Young.SymplecticTableau.canonical`, `Young.SymplecticTableau.nonempty_iff_colLen_zero_le`,
  `Young.SymplecticTableau.of_colList_sublist`, `Young.SymplecticTableau.exists_of_colList_sublist`.
- **Parity-swapping involution**: `Int.paritySwap`, `Int.paritySwap_involutive`, `Nat.paritySwap`,
  `Nat.paritySwap_involutive_of_pos`, and min/max parity lemmas.
- **Concrete witnesses at `n = 2`**: `Young.SymplecticTableau.witnessOneThree`,
  `Young.SymplecticTableau.instNontrivialTwoVerticalTwo`,
  `Young.not_isSymplectic_ofColList_one_two`.

## References

- R. C. King, *Weight multiplicities for the classical groups*, in *Group Theoretical Methods in
  Physics*, Lecture Notes in Phys. 50, Springer (1976), 490–499.
- C. De Concini, *Symplectic standard tableaux*, Adv. Math. **34** (1979), no. 1, 1–27,
  doi:10.1016/0001-8708(79)90061-6.
- A. Nakayashiki and Y. Yamada, *Kostka polynomials and energy functions in solvable lattice
  models*, Selecta Math. **3** (1997), no. 4, 547–599, doi:10.1007/s000290050020.
- W. Fulton, *Young Tableaux*, Cambridge Univ. Press, Cambridge (1997),
  doi:10.1017/cbo9780511626241.
- S. Ariki, *Representations of Quantum Algebras and Combinatorics of Young Tableaux*,
  Amer. Math. Soc., Providence, RI (2002), doi:10.1090/ulect/026.
- H. Watanabe, *Crystal bases of modified quantum affine algebras of type $C_n$*, J. Comb. Algebra
  (2025), doi:10.4171/JCA/113.
* Olga Azenhas, *The inverse reduction map in the quantum Littlewood-Richardson bijection*,
  arXiv:2606.24840 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Symplectic predicate and 1-based column extraction on `TauCeti.BoundedSSYT` -/

namespace TauCeti.BoundedSSYT

/-- A bounded semistandard Young tableau `T : BoundedSSYT (2 * n) μ` is **King symplectic** if
every entry in its first column satisfies King's condition `2 * k ≤ T.1 k 0` for
`k < μ.colLen 0`. Aliases `SymplecticTableau.IsSymplectic`. -/
abbrev IsKingSymplectic {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) : Prop :=
  SymplecticTableau.IsSymplectic T

/-- Definitional characterization of `TauCeti.BoundedSSYT.IsKingSymplectic`. -/
theorem isKingSymplectic_def {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) :
    T.IsKingSymplectic ↔ ∀ k : ℕ, k < μ.colLen 0 → 2 * k ≤ T.val k 0 :=
  SymplecticTableau.isSymplectic_def T

/-- Characterization of `TauCeti.BoundedSSYT.IsKingSymplectic` via first-column entries. -/
@[grind =]
theorem isKingSymplectic_iff {n : ℕ} {μ : YoungDiagram} {T : BoundedSSYT (2 * n) μ} :
    T.IsKingSymplectic ↔ ∀ k : ℕ, k < μ.colLen 0 → 2 * k ≤ T.val k 0 :=
  SymplecticTableau.isSymplectic_iff

/-- 0-based first-column lower bound extracted from `TauCeti.BoundedSSYT.IsKingSymplectic`. -/
theorem le_entry_of_isKingSymplectic {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ)
    (hT : T.IsKingSymplectic) {k : ℕ} (hk : k < μ.colLen 0) : 2 * k ≤ T.val k 0 :=
  SymplecticTableau.isSymplectic_iff.mp hT k hk

/-- 1-based King lower bound: for `1 ≤ k ≤ μ.colLen 0`, `2 * k - 1 ≤ T.1 (k - 1) 0 + 1`. -/
theorem one_based_le_of_isKingSymplectic {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ)
    (hT : T.IsKingSymplectic) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ μ.colLen 0) :
    2 * k - 1 ≤ T.val (k - 1) 0 + 1 :=
  (SymplecticTableau.isSymplectic_iff_oneIndexed T).mp hT k hk1 hk

/-- Decidability of `TauCeti.BoundedSSYT.IsKingSymplectic`. -/
instance instDecidablePredIsKingSymplectic (n : ℕ) (μ : YoungDiagram) :
    DecidablePred (IsKingSymplectic (n := n) (μ := μ)) :=
  fun T ↦ SymplecticTableau.instDecidableIsSymplectic T

/-- The 1-based list of entries of a single-column tableau `T : BoundedSSYT (2 * n) (vertical l)`
of height `l`, factored onto `SymplecticTableau.toColList`. -/
@[expose] def colList {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    List ℕ :=
  (SymplecticTableau.toColList T).map (· + 1)

/-- Definitional formula for `TauCeti.BoundedSSYT.colList`. -/
theorem colList_def {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.colList = List.ofFn fun i : Fin l ↦ T.val i 0 + 1 := by
  simp [colList, SymplecticTableau.toColList, Function.comp_def]

/-- The list `T.colList` has length `l`. -/
@[simp, grind =]
theorem length_colList {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.colList.length = l := by simp [colList]

/-- The `i`-th entry of `T.colList` is `T.1 i 0 + 1`. -/
@[simp]
theorem getElem_colList {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l))
    (i : ℕ) (hi : i < T.colList.length) : T.colList[i] = T.val i 0 + 1 := by simp [colList_def]

/-- The 1-based column list `T.colList` is strictly increasing. -/
theorem pairwise_lt_colList {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    T.colList.Pairwise (· < ·) := by
  rw [colList_def, List.pairwise_ofFn]
  intro i j hij
  exact Nat.succ_lt_succ (T.strictMono_colZero (Fin.lt_def.mp hij) j.isLt)

/-- Every entry of `T.colList` lies in `[1, 2n]`. -/
theorem mem_colList_bounds {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    ∀ x ∈ T.colList, 1 ≤ x ∧ x ≤ 2 * n := by
  intro x hx
  rw [colList_def, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  have hlt : T.val i 0 < 2 * n := T.entry_lt (YoungDiagram.mem_vertical.mpr ⟨i.isLt, rfl⟩)
  omega

end TauCeti.BoundedSSYT

/-! ### 2. Symplectic tableaux and column predicates in `Young` -/

namespace Young

open TauCeti

/-- **King symplectic Young tableaux** of shape `μ` on `{0, …, 2n - 1}` (1-based `{1, …, 2n}`):
bounded semistandard tableaux `T : TauCeti.BoundedSSYT (2 * n) μ` satisfying
`SymplecticTableau.IsSymplectic T`. -/
abbrev SymplecticTableau (n : ℕ) (μ : YoungDiagram) : Type :=
  {T : TauCeti.BoundedSSYT (2 * n) μ // _root_.SymplecticTableau.IsSymplectic T}

namespace SymplecticTableau

/-- Finiteness of `Young.SymplecticTableau n μ`. -/
noncomputable instance instFintype (n : ℕ) (μ : YoungDiagram) :
    Fintype (SymplecticTableau n μ) := Subtype.fintype _

/-- The empty shape `⊥` has a unique symplectic tableau. -/
instance instUniqueBot (n : ℕ) : Unique (SymplecticTableau n (⊥ : YoungDiagram)) where
  default := ⟨default, fun k hk ↦ absurd hk (by simp)⟩
  uniq G := Subtype.ext (Unique.uniq _ G.val)

/-- The underlying tableau of the default symplectic tableau on `⊥` is `default`. -/
@[simp]
theorem default_bot_val (n : ℕ) :
    (default : SymplecticTableau n (⊥ : YoungDiagram)).val = default := rfl

/-- Every symplectic tableau on `⊥` equals `default`. -/
theorem eq_default_bot {n : ℕ} (G : SymplecticTableau n (⊥ : YoungDiagram)) : G = default :=
  Unique.eq_default G

/-- The underlying `BoundedSSYT` of a symplectic tableau satisfies `IsKingSymplectic`. -/
theorem isSymplectic {n : ℕ} {μ : YoungDiagram} (G : SymplecticTableau n μ) :
    G.val.IsKingSymplectic := G.property

/-- 0-based first-column lower bound for a symplectic tableau. -/
theorem le_entry {n : ℕ} {μ : YoungDiagram} (G : SymplecticTableau n μ) {k : ℕ}
    (hk : k < μ.colLen 0) : 2 * k ≤ G.val.val k 0 := G.property k hk

/-- 1-based King lower bound for a symplectic tableau. -/
theorem one_based_le {n : ℕ} {μ : YoungDiagram} (G : SymplecticTableau n μ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ μ.colLen 0) : 2 * k - 1 ≤ G.val.val (k - 1) 0 + 1 :=
  G.val.one_based_le_of_isKingSymplectic G.property hk1 hk

end SymplecticTableau

/-- A list `a : List ℕ` is a **strict bounded column** of length `l` in `{1, …, 2n}` if it has
length `l`, is strictly increasing, and has every entry in `[1, 2n]`. -/
@[expose] def IsStrictBoundedColumn (n l : ℕ) (a : List ℕ) : Prop :=
  a.length = l ∧ a.Pairwise (· < ·) ∧ ∀ x ∈ a, 1 ≤ x ∧ x ≤ 2 * n

/-- Definitional characterization of `Young.IsStrictBoundedColumn`. -/
theorem isStrictBoundedColumn_def (n l : ℕ) (a : List ℕ) :
    IsStrictBoundedColumn n l a ↔
      a.length = l ∧ a.Pairwise (· < ·) ∧ ∀ x ∈ a, 1 ≤ x ∧ x ≤ 2 * n := Iff.rfl

/-- Characterization of `Young.IsStrictBoundedColumn`. -/
@[grind =]
theorem isStrictBoundedColumn_iff {n l : ℕ} {a : List ℕ} :
    IsStrictBoundedColumn n l a ↔
      a.length = l ∧ a.Pairwise (· < ·) ∧ ∀ x ∈ a, 1 ≤ x ∧ x ≤ 2 * n := Iff.rfl

/-- Decidability of `Young.IsStrictBoundedColumn`. -/
instance instDecidablePredIsStrictBoundedColumn (n l : ℕ) :
    DecidablePred (IsStrictBoundedColumn n l) :=
  fun a ↦ inferInstanceAs
    (Decidable (a.length = l ∧ a.Pairwise (· < ·) ∧ ∀ x ∈ a, 1 ≤ x ∧ x ≤ 2 * n))

/-- Any sublist of a strict bounded column in `{1, …, 2n}` is a strict bounded column of its
own length in `{1, …, 2n}`. -/
theorem IsStrictBoundedColumn.sublist {n l : ℕ} {a b : List ℕ} (hsub : a.Sublist b)
    (hb : IsStrictBoundedColumn n l b) : IsStrictBoundedColumn n a.length a :=
  ⟨rfl, hb.2.1.sublist hsub, fun x hx ↦ hb.2.2 x (hsub.subset hx)⟩

/-- A 1-based column list `a : List ℕ` satisfies the **King symplectic column condition**
(`IsSymplecticCol`) if `2 * k + 1 ≤ a[k]` for every `k < a.length`. -/
@[expose] def IsSymplecticCol (a : List ℕ) : Prop :=
  ∀ k : ℕ, (hk : k < a.length) → 2 * k + 1 ≤ a[k]

/-- Definitional characterization of `Young.IsSymplecticCol`. -/
theorem isSymplecticCol_def (a : List ℕ) :
    IsSymplecticCol a ↔ ∀ k : ℕ, (hk : k < a.length) → 2 * k + 1 ≤ a[k] := Iff.rfl

/-- Characterization of `Young.IsSymplecticCol`. -/
@[grind =]
theorem isSymplecticCol_iff {a : List ℕ} :
    IsSymplecticCol a ↔ ∀ k : ℕ, (hk : k < a.length) → 2 * k + 1 ≤ a[k] := Iff.rfl

/-- Decidability of `Young.IsSymplecticCol`. -/
instance instDecidablePredIsSymplecticCol : DecidablePred IsSymplecticCol :=
  fun a ↦ Nat.decidableBallLT a.length fun k hk ↦ 2 * k + 1 ≤ a[k]

/-- For a nonempty symplectic column `a`, `a.length ≤ (a[a.length - 1] + 1) / 2`. -/
theorem IsSymplecticCol.le_last_add_one_div_two {a : List ℕ} (ha : IsSymplecticCol a)
    (hlen : 0 < a.length) :
    a.length ≤ (a[a.length - 1]'(Nat.sub_lt hlen Nat.one_pos) + 1) / 2 := by
  have hlast := ha (a.length - 1) (Nat.sub_lt hlen Nat.one_pos); omega

private theorem isSymplecticCol_shift_of_sublist {a b : List ℕ} (hsub : a.Sublist b) :
    ∀ m : ℕ, (∀ k : ℕ, (hk : k < b.length) → 2 * (m + k) + 1 ≤ b[k]) →
      ∀ k : ℕ, (hk : k < a.length) → 2 * (m + k) + 1 ≤ a[k] := by
  induction hsub with
  | slnil => intro _ _ k hk; simp at hk
  | @cons a b x _ ih =>
    intro m hb k hk
    have hb' : ∀ k' : ℕ, (hk' : k' < b.length) → 2 * (m + 1 + k') + 1 ≤ b[k'] := fun k' hk' ↦ by
      have h' := hb (k' + 1) (by simpa using Nat.succ_lt_succ hk')
      change 2 * (m + (k' + 1)) + 1 ≤ b[k'] at h'; omega
    have hres := ih (m + 1) hb' k hk; omega
  | @cons_cons a b x _ ih =>
    intro m hb k hk
    rcases k with _ | k
    · have h0 := hb 0 (by simp); simpa using h0
    · have hb' : ∀ k' : ℕ, (hk' : k' < b.length) → 2 * (m + 1 + k') + 1 ≤ b[k'] :=
        fun k' hk' ↦ by
          have h' := hb (k' + 1) (by simpa using Nat.succ_lt_succ hk')
          change 2 * (m + (k' + 1)) + 1 ≤ b[k'] at h'; omega
      have hk' : k < a.length := by simpa using hk
      have hres := ih (m + 1) hb' k hk'
      change 2 * (m + (k + 1)) + 1 ≤ a[k]'hk'; omega

/-- Any sublist of a list satisfying `IsSymplecticCol` also satisfies `IsSymplecticCol`. -/
theorem IsSymplecticCol.sublist {a b : List ℕ} (hsub : a.Sublist b) (hb : IsSymplecticCol b) :
    IsSymplecticCol a := fun k hk ↦ by
  have hb' : ∀ j : ℕ, (hj : j < b.length) → 2 * (0 + j) + 1 ≤ b[j] := fun j hj ↦ by
    simpa using hb j hj
  simpa using isSymplecticCol_shift_of_sublist hsub 0 hb' k hk

end Young

/-! ### 3. Column correspondence bridges on `TauCeti.BoundedSSYT` -/

namespace TauCeti.BoundedSSYT

open Young

/-- `T.colList` is a strict bounded column of length `l` in `{1, …, 2n}`. -/
theorem isStrictBoundedColumn_colList {n l : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    IsStrictBoundedColumn n l T.colList :=
  ⟨T.length_colList, T.pairwise_lt_colList, T.mem_colList_bounds⟩

/-- A single-column tableau `T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)` is symplectic
if and only if its 1-based column list `T.colList` satisfies `IsSymplecticCol`. -/
theorem isKingSymplectic_iff_isSymplecticCol {n l : ℕ}
    {T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)} :
    T.IsKingSymplectic ↔ IsSymplecticCol T.colList := by
  rw [isKingSymplectic_iff, isSymplecticCol_iff, YoungDiagram.colLen_vertical_zero]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have h' := h k (T.length_colList ▸ hk); rw [T.getElem_colList k hk]; omega
  · have h' := h k (T.length_colList.symm ▸ hk)
    rw [T.getElem_colList k (T.length_colList.symm ▸ hk)] at h'; omega

end TauCeti.BoundedSSYT

/-! ### 4. Column equivalence, King–Watanabe existence, and sublist invariance -/

namespace Young

open TauCeti

/-- Construct a single-column `BoundedSSYT (2 * n) (YoungDiagram.vertical l)` from a strict
bounded column list `a` in `{1, …, 2n}`, factored onto `SymplecticTableau.ofColFinset`. -/
@[expose] def ofColList {n l : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n l a) :
    BoundedSSYT (2 * n) (YoungDiagram.vertical l) :=
  _root_.SymplecticTableau.ofColFinset (a.map (· - 1)).toFinset
    (fun _ hx ↦ by
      rw [List.mem_toFinset, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rw [Finset.mem_range]
      have hb := ha.2.2 y hy
      omega)
    (by
      rw [List.toFinset_card_of_nodup, List.length_map, ha.1]
      exact ha.2.1.nodup.map_on fun x hx y hy hxy ↦ by
        have hbx := (ha.2.2 x hx).1
        have hby := (ha.2.2 y hy).1
        omega)

/-- Reading the 1-based column entries of `ofColList ha` recovers `a`. -/
@[simp, grind =]
theorem colList_ofColList {n l : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n l a) :
    (ofColList ha).colList = a := by
  refine List.ext_getElem (by simp [ha.1]) fun i hi₁ hi₂ ↦ ?_
  rw [BoundedSSYT.getElem_colList, ofColList, _root_.SymplecticTableau.ofColFinset_apply]
  have hil : i < l := by simpa [ha.1] using hi₂
  simp only [hil, and_self, ↓reduceDIte]
  have hnodup : (a.map (· - 1)).Nodup := ha.2.1.nodup.map_on fun x hx y hy hxy ↦ by
    have hbx := (ha.2.2 x hx).1
    have hby := (ha.2.2 y hy).1
    omega
  have hc : (a.map (· - 1)).toFinset.card = l := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, ha.1]
  have hlen : a.length = l := ha.1
  have huniq := Finset.orderEmbOfFin_unique hc
    (f := fun k : Fin l ↦ a[k.val]'(by omega) - 1)
    (fun k ↦ List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨a[k.val]'(by omega), List.getElem_mem (by omega), rfl⟩))
    (fun u v huv ↦ by
      have hu := (ha.2.2 _ (List.getElem_mem (by omega : u.val < a.length))).1
      have hlt := (List.pairwise_iff_getElem.mp ha.2.1) u.val v.val
        (by omega) (by omega) huv
      dsimp only; omega)
  have hval := congrFun huniq ⟨i, hil⟩
  have hpos : 1 ≤ a[i] := (ha.2.2 _ (List.getElem_mem hi₂)).1
  dsimp only at hval
  rw [← hval]
  omega

/-- Reconstructing from `T.colList` recovers `T`. -/
@[simp, grind =]
theorem ofColList_colList {n l : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    ofColList T.isStrictBoundedColumn_colList = T := by
  apply _root_.SymplecticTableau.toColFinset_injective (2 * n) l
  rw [ofColList, _root_.SymplecticTableau.toColFinset_ofColFinset]
  ext x
  simp only [List.mem_toFinset, List.mem_map, _root_.SymplecticTableau.mem_toColFinset,
    BoundedSSYT.colList_def, List.mem_ofFn]
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i.val, i.isLt, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨T.val i 0 + 1, ⟨⟨i, hi⟩, rfl⟩, by simp⟩

/-- Canonical equivalence between single-column bounded semistandard tableaux of height `l` in
`{0, …, 2n - 1}` and strict bounded columns of length `l` in `{1, …, 2n}`. -/
@[expose] def boundedSSYTColEquiv (n l : ℕ) :
    BoundedSSYT (2 * n) (YoungDiagram.vertical l) ≃
      {a : List ℕ // IsStrictBoundedColumn n l a} where
  toFun T := ⟨T.colList, T.isStrictBoundedColumn_colList⟩
  invFun a := ofColList a.property
  left_inv T := ofColList_colList T
  right_inv a := Subtype.ext (colList_ofColList a.property)

/-- Forward evaluation of `Young.boundedSSYTColEquiv`. -/
@[simp]
theorem boundedSSYTColEquiv_apply (n l : ℕ)
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    (boundedSSYTColEquiv n l T : List ℕ) = T.colList := rfl

/-- Inverse evaluation of `Young.boundedSSYTColEquiv`. -/
@[simp]
theorem boundedSSYTColEquiv_symm_apply (n l : ℕ)
    (a : {a : List ℕ // IsStrictBoundedColumn n l a}) :
    (boundedSSYTColEquiv n l).symm a = ofColList a.property := rfl

namespace SymplecticTableau

/-- Canonical equivalence between single-column symplectic tableaux of height `l` in `{1, …, 2n}`
and strict bounded symplectic column lists of length `l`. -/
@[expose] def colEquiv (n l : ℕ) :
    SymplecticTableau n (YoungDiagram.vertical l) ≃
      {a : List ℕ // IsStrictBoundedColumn n l a ∧ IsSymplecticCol a} where
  toFun G :=
    ⟨G.val.colList, G.val.isStrictBoundedColumn_colList,
      BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.property⟩
  invFun a :=
    ⟨ofColList a.property.1,
      BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mpr
        ((colList_ofColList a.property.1).symm ▸ a.property.2)⟩
  left_inv G := Subtype.ext (ofColList_colList G.val)
  right_inv a := Subtype.ext (colList_ofColList a.property.1)

/-- Forward evaluation of `Young.SymplecticTableau.colEquiv`. -/
@[simp]
theorem colEquiv_apply (n l : ℕ) (G : SymplecticTableau n (YoungDiagram.vertical l)) :
    (colEquiv n l G : List ℕ) = G.val.colList := rfl

/-- Inverse evaluation of `Young.SymplecticTableau.colEquiv`. -/
@[simp]
theorem colEquiv_symm_apply (n l : ℕ)
    (a : {a : List ℕ // IsStrictBoundedColumn n l a ∧ IsSymplecticCol a}) :
    ((colEquiv n l).symm a).val = ofColList a.property.1 := rfl

/-- If `SymplecticTableau n μ` is nonempty, then `μ` has at most `n` rows. -/
theorem colLen_zero_le_of_nonempty {n : ℕ} {μ : YoungDiagram}
    (h : Nonempty (SymplecticTableau n μ)) : μ.colLen 0 ≤ n :=
  h.elim fun G ↦ _root_.SymplecticTableau.colLen_le_of_isSymplectic G.property

private theorem stepTwoCol_mem {n t c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (ht : t ≤ n) :
    IsStrictBoundedColumn n t (List.ofFn fun i : Fin t ↦ 2 * i.val + c) ∧
      IsSymplecticCol (List.ofFn fun i : Fin t ↦ 2 * i.val + c) := by
  refine ⟨⟨List.length_ofFn, List.pairwise_ofFn.mpr fun i j hij ↦ ?_, fun x hx ↦ ?_⟩,
    fun k hk ↦ ?_⟩
  · have hij' : i.val < j.val := Fin.lt_def.mp hij; omega
  · rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; have hi := i.isLt; omega
  · simp only [List.length_ofFn] at hk; simp only [List.getElem_ofFn]; omega

/-- For `t ≤ n`, the odd column `(1, 3, …, 2t - 1)` is a valid strict bounded symplectic column
of length `t` in `{1, …, 2n}`. -/
theorem oddCol_mem {n t : ℕ} (ht : t ≤ n) :
    IsStrictBoundedColumn n t (List.ofFn fun i : Fin t ↦ 2 * i.val + 1) ∧
      IsSymplecticCol (List.ofFn fun i : Fin t ↦ 2 * i.val + 1) :=
  stepTwoCol_mem le_rfl (by decide) ht

/-- The odd symplectic column `(1, 3, …, 2t - 1)` in `SymplecticTableau n (vertical t)` for
`t ≤ n`, factored onto `SymplecticTableau.canonicalEvenSymplectic`. -/
@[expose] def oddCol {n t : ℕ} (ht : t ≤ n) :
    SymplecticTableau n (YoungDiagram.vertical t) :=
  ⟨_root_.SymplecticTableau.canonicalEvenSymplectic n (YoungDiagram.vertical t)
      (by simpa [YoungDiagram.colLen_vertical_zero] using ht),
    _root_.SymplecticTableau.isSymplectic_canonicalEvenSymplectic n (YoungDiagram.vertical t)
      (by simpa [YoungDiagram.colLen_vertical_zero] using ht)⟩

/-- The 1-based column entries of `Young.SymplecticTableau.oddCol`. -/
@[simp]
theorem colList_oddCol {n t : ℕ} (ht : t ≤ n) :
    (oddCol ht).val.colList = List.ofFn fun i : Fin t ↦ 2 * i.val + 1 := by
  rw [BoundedSSYT.colList_def]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp [oddCol]

/-- For `t ≤ n`, the even column `(2, 4, …, 2t)` is a valid strict bounded symplectic column
of length `t` in `{1, …, 2n}`. -/
theorem evenCol_mem {n t : ℕ} (ht : t ≤ n) :
    IsStrictBoundedColumn n t (List.ofFn fun i : Fin t ↦ 2 * i.val + 2) ∧
      IsSymplecticCol (List.ofFn fun i : Fin t ↦ 2 * i.val + 2) :=
  stepTwoCol_mem (by decide) le_rfl ht

/-- The even symplectic column `(2, 4, …, 2t)` in `SymplecticTableau n (vertical t)` for
`t ≤ n`, factored onto `SymplecticTableau.canonicalOddSymplecticCol`. -/
@[expose] def evenCol {n t : ℕ} (ht : t ≤ n) :
    SymplecticTableau n (YoungDiagram.vertical t) :=
  ⟨_root_.SymplecticTableau.canonicalOddSymplecticCol n t ht,
    _root_.SymplecticTableau.isSymplectic_canonicalOddSymplecticCol n t ht⟩

/-- The 1-based column entries of `Young.SymplecticTableau.evenCol`. -/
@[simp]
theorem colList_evenCol {n t : ℕ} (ht : t ≤ n) :
    (evenCol ht).val.colList = List.ofFn fun i : Fin t ↦ 2 * i.val + 2 := by
  rw [BoundedSSYT.colList_def]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp [evenCol]

/-- A single-column symplectic tableau type `SymplecticTableau n (YoungDiagram.vertical t)` is
nonempty if and only if `t ≤ n`. -/
theorem nonempty_vertical_iff {n t : ℕ} :
    Nonempty (SymplecticTableau n (YoungDiagram.vertical t)) ↔ t ≤ n :=
  ⟨fun h ↦ by simpa using colLen_zero_le_of_nonempty h, fun ht ↦ ⟨oddCol ht⟩⟩

/-- Explicit canonical symplectic tableau of shape `μ` whenever `μ.colLen 0 ≤ n`, filling row `k`
with `2 * k` (1-based `2 * k + 1`), factored onto `SymplecticTableau.canonicalEvenSymplectic`. -/
@[expose] def canonical {n : ℕ} {μ : YoungDiagram} (h : μ.colLen 0 ≤ n) :
    SymplecticTableau n μ :=
  ⟨_root_.SymplecticTableau.canonicalEvenSymplectic n μ h,
    _root_.SymplecticTableau.isSymplectic_canonicalEvenSymplectic n μ h⟩

/-- Entry evaluation of `Young.SymplecticTableau.canonical`. -/
@[simp]
theorem canonical_apply {n : ℕ} {μ : YoungDiagram} (h : μ.colLen 0 ≤ n) (i j : ℕ) :
    (canonical h).val.val i j = if (i, j) ∈ μ then 2 * i else 0 := rfl

/-- `SymplecticTableau n μ` is nonempty if and only if `μ.colLen 0 ≤ n`. -/
theorem nonempty_iff_colLen_zero_le {n : ℕ} {μ : YoungDiagram} :
    Nonempty (SymplecticTableau n μ) ↔ μ.colLen 0 ≤ n :=
  _root_.SymplecticTableau.nonempty_symplectic_iff

/-- Any single-column bounded semistandard tableau whose 1-based column entries form a sublist of
the 1-based column entries of a symplectic tableau `G` is itself symplectic. -/
theorem of_colList_sublist {n t t' : ℕ}
    (G : SymplecticTableau n (YoungDiagram.vertical t))
    {T' : BoundedSSYT (2 * n) (YoungDiagram.vertical t')}
    (hsub : T'.colList.Sublist G.val.colList) : T'.IsKingSymplectic :=
  BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mpr
    ((BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.property).sublist hsub)

/-- Any sublist `a` of the 1-based column entries of a single-column symplectic tableau `G`
realizes a symplectic tableau of shape `YoungDiagram.vertical a.length`. -/
theorem exists_of_colList_sublist {n t : ℕ}
    (G : SymplecticTableau n (YoungDiagram.vertical t))
    {a : List ℕ} (ha : a.Sublist G.val.colList) :
    ∃ G' : SymplecticTableau n (YoungDiagram.vertical a.length), G'.val.colList = a := by
  have hcol : IsStrictBoundedColumn n a.length a := G.val.isStrictBoundedColumn_colList.sublist ha
  have hsym : IsSymplecticCol a :=
    (BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.property).sublist ha
  exact ⟨(colEquiv n a.length).symm ⟨a, hcol, hsym⟩, by simp⟩

/-! ### 5. Concrete nontrivial and negative witnesses at `n = 2` -/

/-- Witness `(1, 3)` as a symplectic tableau of shape `YoungDiagram.vertical 2` on `{1, …, 4}`. -/
@[expose] def witnessOneThree : SymplecticTableau 2 (YoungDiagram.vertical 2) :=
  (colEquiv 2 2).symm ⟨[1, 3], by decide, by decide⟩

/-- The 1-based column entries of `witnessOneThree` are `[1, 3]`. -/
@[simp]
theorem colList_witnessOneThree : witnessOneThree.val.colList = [1, 3] := by simp [witnessOneThree]

/-- `SymplecticTableau 2 (YoungDiagram.vertical 2)` is nontrivial, witnessed by `(1, 3)` and
`(2, 4)`. -/
instance instNontrivialTwoVerticalTwo :
    Nontrivial (SymplecticTableau 2 (YoungDiagram.vertical 2)) := by
  refine ⟨⟨witnessOneThree, evenCol (le_refl 2), fun h ↦ ?_⟩⟩
  have hcol := congrArg (fun G : SymplecticTableau 2 (YoungDiagram.vertical 2) ↦ G.val.colList) h
  simp [List.ofFn_succ] at hcol

end SymplecticTableau

/-- The bounded semistandard tableau `(1, 2)` of shape `YoungDiagram.vertical 2` on
`{1, 2, 3, 4}` is not symplectic (`2 < 2 * 2 - 1`). -/
theorem not_isSymplectic_ofColList_one_two :
    ¬ (ofColList (n := 2) (l := 2) (a := [1, 2]) (by decide)).IsKingSymplectic := by
  intro h
  have hcol := BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp h
  have h1 := hcol 1 (by simp)
  simp at h1

end Young

/-! ### 6. Parity-swapping involution on `ℤ` and `ℕ` -/

namespace Int

/-- The **parity-swapping involution** `s : ℤ → ℤ`, sending even `x` to `x - 1` and odd `x` to
`x + 1`. Aliases `SymplecticTableau.paritySwapInt`. -/
abbrev paritySwap (x : ℤ) : ℤ := SymplecticTableau.paritySwapInt x

/-- Definitional formula for `Int.paritySwap`. -/
theorem paritySwap_def (x : ℤ) : paritySwap x = if Even x then x - 1 else x + 1 :=
  SymplecticTableau.paritySwapInt_def x

/-- Evaluation of `Int.paritySwap` on even integers. -/
@[simp]
theorem paritySwap_apply_even {x : ℤ} (hx : Even x) : paritySwap x = x - 1 :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot

/-- Evaluation of `Int.paritySwap` on odd integers. -/
@[simp]
theorem paritySwap_apply_odd {x : ℤ} (hx : ¬ Even x) : paritySwap x = x + 1 :=
  ite_eq_right_iff.mpr fun he ↦ absurd he hx

/-- `Int.paritySwap` reverses parity. -/
@[simp]
theorem even_paritySwap_iff {x : ℤ} : Even (paritySwap x) ↔ ¬ Even x :=
  SymplecticTableau.even_paritySwapInt_iff x

/-- `Int.paritySwap` is self-inverse. -/
theorem paritySwap_paritySwap (x : ℤ) : paritySwap (paritySwap x) = x :=
  SymplecticTableau.paritySwapInt_paritySwapInt x

/-- `Int.paritySwap` is an involution on `ℤ`. -/
theorem paritySwap_involutive : Function.Involutive paritySwap :=
  SymplecticTableau.paritySwapInt_involutive

end Int

namespace Nat

/-- The 1-indexed **parity-swapping involution** on `ℕ`, sending even `x` to `x - 1` and odd `x`
to `x + 1` (agreeing with `Int.paritySwap` for `1 ≤ x`, and returning `0` at `x = 0`), factored
onto `SymplecticTableau.paritySwap`. -/
@[expose] def paritySwap (x : ℕ) : ℕ :=
  if x = 0 then 0 else SymplecticTableau.paritySwap (x - 1) + 1

/-- Definitional formula for `Nat.paritySwap`. -/
theorem paritySwap_def (x : ℕ) : paritySwap x = if Even x then x - 1 else x + 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [paritySwap]
  · rw [paritySwap, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx.ne'),
      SymplecticTableau.paritySwap_def]
    rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have he : Even (k + k) := ⟨k, rfl⟩
      have ho : ¬ Even (k + k - 1) := by rw [Nat.even_iff]; omega
      simp [he, ho]
      omega
    · have ho : ¬ Even (2 * k + 1) := by rw [Nat.even_iff]; omega
      simp [ho]

/-- Evaluation of `Nat.paritySwap` on even natural numbers. -/
@[simp]
theorem paritySwap_apply_even {x : ℕ} (hx : Even x) : paritySwap x = x - 1 := by
  rw [paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

/-- Evaluation of `Nat.paritySwap` on odd natural numbers. -/
@[simp]
theorem paritySwap_apply_odd {x : ℕ} (hx : ¬ Even x) : paritySwap x = x + 1 := by
  rw [paritySwap_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]

/-- `Nat.paritySwap` preserves positivity: `0 < x → 0 < paritySwap x`. -/
theorem paritySwap_pos {x : ℕ} (hx : 0 < x) : 0 < paritySwap x := by
  rw [paritySwap, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx.ne')]; exact Nat.succ_pos _

/-- `Nat.paritySwap` preserves upper bounds of the form `≤ 2 * n`. -/
theorem paritySwap_le_two_mul {n x : ℕ} (hx : x ≤ 2 * n) : paritySwap x ≤ 2 * n := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [paritySwap]
  · rw [paritySwap, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx0.ne')]
    have hlt := (SymplecticTableau.paritySwap_lt_two_mul_iff (x - 1) n).mpr (by omega)
    omega

/-- On positive natural numbers, `Nat.paritySwap` never fixes its input. -/
theorem paritySwap_ne_self_of_pos {x : ℕ} (hx : 0 < x) : paritySwap x ≠ x := by
  rw [paritySwap, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx.ne')]
  intro h
  exact SymplecticTableau.paritySwap_ne (x - 1) (by omega)

/-- On positive natural numbers, `Nat.paritySwap` agrees with `Int.paritySwap` under `ℕ → ℤ`. -/
theorem paritySwap_cast {x : ℕ} (hx : 0 < x) : (paritySwap x : ℤ) = Int.paritySwap x := by
  rw [paritySwap, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx.ne'), Int.paritySwap]
  push_cast
  have h1 : ((x - 1 : ℕ) : ℤ) + 1 = x := by omega
  rw [SymplecticTableau.coe_paritySwap_add_one (x - 1), h1]

/-- On positive natural numbers, `Nat.paritySwap` is an involution. -/
theorem paritySwap_involutive_of_pos {x : ℕ} (hx : 0 < x) : paritySwap (paritySwap x) = x := by
  have hpos := paritySwap_pos hx
  rw [paritySwap, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hpos.ne'),
    paritySwap, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx.ne'), Nat.add_sub_cancel,
    SymplecticTableau.paritySwap_paritySwap]
  omega

/-- For `1 ≤ x`, `min x (Nat.paritySwap x)` is odd. -/
theorem not_even_min_paritySwap {x : ℕ} (hx : 1 ≤ x) : ¬ Even (min x (paritySwap x)) := by
  by_cases he : Even x
  · rw [paritySwap_apply_even he, min_eq_right (by omega), Nat.even_iff]
    rw [Nat.even_iff] at he; omega
  · rw [paritySwap_apply_odd he, min_eq_left (by omega)]; exact he

/-- For `1 ≤ x`, `min x (Nat.paritySwap x) - 1` is even. -/
theorem even_min_paritySwap_sub_one {x : ℕ} (hx : 1 ≤ x) :
    Even (min x (paritySwap x) - 1) := by
  have hodd := not_even_min_paritySwap hx; rw [Nat.even_iff] at hodd ⊢; omega

/-- For `1 ≤ x`, `max x (Nat.paritySwap x)` is even. -/
theorem even_max_paritySwap {x : ℕ} (hx : 1 ≤ x) : Even (max x (paritySwap x)) := by
  by_cases he : Even x
  · rw [paritySwap_apply_even he, max_eq_left (by omega)]; exact he
  · rw [paritySwap_apply_odd he, max_eq_right (by omega), Nat.even_add_one]; exact he

/-- For `1 ≤ x`, `max x (Nat.paritySwap x) + 1` is odd. -/
theorem not_even_max_paritySwap_add_one {x : ℕ} (hx : 1 ≤ x) :
    ¬ Even (max x (paritySwap x) + 1) := by
  rw [Nat.even_add_one, not_not]; exact even_max_paritySwap hx

end Nat
