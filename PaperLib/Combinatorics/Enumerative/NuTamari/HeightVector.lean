module

public import PaperLib.Combinatorics.Enumerative.NuTamari.Tree

/-!
# $\nu$-Tree Height Vectors and the $\nu$-Tamari Lattice

Every $\nu$-tree `T : NuTree ν` contains a unique row-leftmost node `(T.leftmostCol y, y.1)` in
each row `y : Fin (n + 1)` and a unique non-leftmost node `(x.1 + 1, T.heightVec x)` in each
column `x : Fin (NuPath.eastCount ν)`. This module develops the height-vector bijection and the
bounded lattice structure on `NuTreeTamari ν`:

- **Row-leftmost columns & column height vectors (`PaperLib.Combinatorics.NuTree.leftmostCol`,
  `PaperLib.Combinatorics.NuTree.heightVec`)**: extracts computable row-leftmost column indices and
  column height vectors from `NuTree`, proves `NuTree.heightVec_eq_iff`,
  `NuTree.leftmostCol_heightVec_lt`, and upper bounds on all node heights in each column.
- **Height-vector characterization (`PaperLib.Combinatorics.IsTreeHeightVec`,
  `PaperLib.Combinatorics.leftColOfHeightVec`, `PaperLib.Combinatorics.NuTree.ofHeightVec`,
  `PaperLib.Combinatorics.NuTree.heightEquiv`)**: characterizes valid height vectors inside the
  Ferrers diagram `F_ν`, establishes closure under pointwise minimum (`IsTreeHeightVec.inf`), and
  constructs the explicit bijection `NuTree.heightEquiv ν`.
- **Rotation order & bounded lattice (`PaperLib.Combinatorics.NuTree.tamariLE_iff_heightVec_le`,
  `PaperLib.Combinatorics.NuTree.botTree`, `PaperLib.Combinatorics.NuTreeTamari.instLattice`,
  `PaperLib.Combinatorics.NuTreeTamari.instBoundedOrder`,
  `PaperLib.Combinatorics.NuTreeTamari.heightOrderIso`)**: proves that
  `NuTree.TamariLE T₁ T₂ ↔ T₁.heightVec ≤ T₂.heightVec`, constructs `NuTree.botTree ν`, equips
  `NuTreeTamari ν` with computable `DecidableLE`, `DecidableLT`, `LocallyFiniteOrder`,
  `SemilatticeInf`, `BoundedOrder`, and `Lattice` instances, and establishes the order isomorphism
  `NuTreeTamari.heightOrderIso ν`.

## Main declarations

- `PaperLib.Combinatorics.NuTree.leftmostCol`, `PaperLib.Combinatorics.NuTree.heightVec`:
  row-leftmost columns and column height vector of a `NuTree ν`.
- `PaperLib.Combinatorics.IsTreeHeightVec`, `PaperLib.Combinatorics.IsTreeHeightVec.inf`,
  `PaperLib.Combinatorics.leftColOfHeightVec`, `PaperLib.Combinatorics.NuTree.ofHeightVec`,
  `PaperLib.Combinatorics.NuTree.heightEquiv`: height-vector characterization and bijection.
- `PaperLib.Combinatorics.NuTree.heightVec_rotateNW`,
  `PaperLib.Combinatorics.NuTree.exists_rotationStep_of_heightVec_lt`,
  `PaperLib.Combinatorics.NuTree.tamariLE_iff_heightVec_le`: characterization of `NuTree.TamariLE`
  via componentwise comparison of height vectors.
- `PaperLib.Combinatorics.NuTree.botTree`, `PaperLib.Combinatorics.NuTreeTamari.instDecidableLE`,
  `PaperLib.Combinatorics.NuTreeTamari.instDecidableLT`,
  `PaperLib.Combinatorics.NuTreeTamari.instLocallyFiniteOrder`,
  `PaperLib.Combinatorics.NuTreeTamari.instSemilatticeInf`,
  `PaperLib.Combinatorics.NuTreeTamari.instBoundedOrder`,
  `PaperLib.Combinatorics.NuTreeTamari.instLattice`,
  `PaperLib.Combinatorics.NuTreeTamari.heightOrderIso`: finite bounded lattice structure on
  `NuTreeTamari ν`.

## References

- C. Ceballos, A. Padrol, and C. Sarmiento, *Geometry of $\nu$-Tamari lattices in types $A$ and
  $B$*, Trans. Amer. Math. Soc. **371** (2019), no. 4, 2575–2622, doi:10.1090/tran/7405.
- L.-F. Préville-Ratelle and X. Viennot, *The enumeration of generalized Tamari intervals*,
  Trans. Amer. Math. Soc. **369** (2017), no. 7, 5219–5239, doi:10.1090/tran/7004.
- M. Bousquet-Mélou, É. Fusy, and L.-F. Préville-Ratelle, *The number of intervals in the
  $m$-Tamari lattices*, Electron. J. Combin. **18** (2011), no. 2, Paper 31,
  doi:10.37236/2027.
* Cesar Ceballos, Clément Chenevière, *On linear intervals in the alt $ν$-Tamari lattices*,
  arXiv:2305.02250 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

open Finset

/-! ### Row-Leftmost Columns and Column Height Vectors -/

section LeftmostAndHeight

namespace NuTree

/-- Column index of the unique row-leftmost node of `T` in row `y : Fin (n + 1)`. -/
@[expose] def leftmostCol {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (y : Fin (n + 1)) : ℕ :=
  ((T.rowFinset y).image Prod.fst).min' ((T.rowFinset_nonempty y).image Prod.fst)

/-- Definitional expansion of `NuTree.leftmostCol`. -/
theorem leftmostCol_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (y : Fin (n + 1)) :
    T.leftmostCol y =
      ((T.rowFinset y).image Prod.fst).min' ((T.rowFinset_nonempty y).image Prod.fst) := rfl

/-- The row-leftmost lattice point `(T.leftmostCol y, y.1)` belongs to `T.nodes`. -/
theorem leftmostCol_mem {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (y : Fin (n + 1)) :
    (T.leftmostCol y, y.val) ∈ T.nodes := by
  have hmem := Finset.min'_mem ((T.rowFinset y).image Prod.fst)
    ((T.rowFinset_nonempty y).image Prod.fst)
  rw [← leftmostCol_def] at hmem
  rcases mem_image.mp hmem with ⟨p, hp, hpx⟩
  rw [rowFinset_def, mem_filter] at hp
  have hpeq : p = (T.leftmostCol y, y.val) := Prod.ext hpx hp.2
  exact hpeq ▸ hp.1

/-- Every node `p` of `T` in row `y` satisfies `T.leftmostCol y ≤ p.1`. -/
theorem leftmostCol_le {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (y : Fin (n + 1))
    {p : ℕ × ℕ} (hp : p ∈ T.nodes) (hpy : p.2 = y.val) : T.leftmostCol y ≤ p.1 := by
  rw [leftmostCol_def]
  exact Finset.min'_le ((T.rowFinset y).image Prod.fst) p.1
    (mem_image.mpr ⟨p, by rw [rowFinset_def, mem_filter]; exact ⟨hp, hpy⟩, rfl⟩)

/-- Characterization of `T.leftmostCol y = x`. -/
theorem leftmostCol_eq_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (y : Fin (n + 1))
    (x : ℕ) :
    T.leftmostCol y = x ↔ (x, y.val) ∈ T.nodes ∧ ∀ p ∈ T.nodes, p.2 = y.val → x ≤ p.1 := by
  constructor
  · rintro rfl
    exact ⟨T.leftmostCol_mem y, fun p hp hpy ↦ T.leftmostCol_le y hp hpy⟩
  · rintro ⟨hx, hmin⟩
    exact le_antisymm (T.leftmostCol_le y hx rfl) (hmin _ (T.leftmostCol_mem y) rfl)

/-- Every row-leftmost column satisfies `T.leftmostCol y ≤ TauCeti.prefixSum (y.1 + 1) ν`. -/
theorem leftmostCol_le_prefixSum {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (y : Fin (n + 1)) :
    T.leftmostCol y ≤ TauCeti.prefixSum (y.val + 1) ν :=
  ((PaperLib.Combinatorics.mem_ferrersFinset.mp (T.mem_ferrersFinset (T.leftmostCol_mem y))).2)

/-- In the top row `Fin.last n`, the leftmost column is `0`. -/
@[simp, grind =] theorem leftmostCol_last {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) :
    T.leftmostCol (Fin.last n) = 0 := by
  have hle := T.leftmostCol_le (Fin.last n) T.topLeft_mem rfl
  omega

/-- Set of non-leftmost nodes of `T` in column `x.1 + 1`. -/
@[expose] def nonLeftmostColFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (x : Fin (NuPath.eastCount ν)) : Finset (ℕ × ℕ) :=
  T.nodes.filter fun p ↦ p.1 = x.val + 1 ∧ ∃ q ∈ T.nodes, q.2 = p.2 ∧ q.1 < p.1

/-- Definitional expansion of `NuTree.nonLeftmostColFinset`. -/
theorem nonLeftmostColFinset_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (x : Fin (NuPath.eastCount ν)) :
    T.nonLeftmostColFinset x =
      T.nodes.filter fun p ↦ p.1 = x.val + 1 ∧ ∃ q ∈ T.nodes, q.2 = p.2 ∧ q.1 < p.1 := rfl

/-- Membership characterization for `NuTree.nonLeftmostColFinset`. -/
@[simp, grind =] theorem mem_nonLeftmostColFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (x : Fin (NuPath.eastCount ν)) (p : ℕ × ℕ) :
    p ∈ T.nonLeftmostColFinset x ↔
      p ∈ T.nodes ∧ p.1 = x.val + 1 ∧ ∃ q ∈ T.nodes, q.2 = p.2 ∧ q.1 < p.1 := by
  rw [nonLeftmostColFinset_def, mem_filter]

/-- Every column `x.1 + 1` contains a non-leftmost node of `T`. -/
theorem nonLeftmostColFinset_nonempty {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (x : Fin (NuPath.eastCount ν)) : (T.nonLeftmostColFinset x).Nonempty := by
  obtain ⟨p, hp, -⟩ :=
    (ferrersFinset_isLeftBoundedShape ν).existsUnique_nonLeftmost_col_of_isMaximalCompatible
      T.isMaximal (by omega) x.isLt
  exact ⟨p, (T.mem_nonLeftmostColFinset x p).mpr ⟨hp.1, hp.2.1, hp.2.2⟩⟩

/-- Height of the unique non-leftmost node of `T` in column `x.1 + 1`. -/
@[expose] def heightVec {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (x : Fin (NuPath.eastCount ν)) : ℕ :=
  ((T.nonLeftmostColFinset x).image Prod.snd).min'
    ((T.nonLeftmostColFinset_nonempty x).image Prod.snd)

/-- Definitional expansion of `NuTree.heightVec`. -/
theorem heightVec_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (x : Fin (NuPath.eastCount ν)) :
    T.heightVec x =
      ((T.nonLeftmostColFinset x).image Prod.snd).min'
        ((T.nonLeftmostColFinset_nonempty x).image Prod.snd) := rfl

/-- Characterization of `T.heightVec x = y`: `(x.1 + 1, y)` is the non-leftmost node of `T` in
column `x.1 + 1`. -/
theorem heightVec_eq_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (x : Fin (NuPath.eastCount ν)) (y : ℕ) :
    T.heightVec x = y ↔
      (x.val + 1, y) ∈ T.nodes ∧ ∃ q ∈ T.nodes, q.2 = y ∧ q.1 < x.val + 1 := by
  obtain ⟨p, ⟨hpT, hpx, hqp⟩, huniq⟩ :=
    (ferrersFinset_isLeftBoundedShape ν).existsUnique_nonLeftmost_col_of_isMaximalCompatible
      T.isMaximal (by omega) x.isLt
  have hmem_filt : ∀ u, u ∈ T.nonLeftmostColFinset x ↔ u = p := by
    intro u
    rw [mem_nonLeftmostColFinset]
    exact ⟨fun ⟨huT, hux, huq⟩ ↦ huniq u ⟨huT, hux, huq⟩, fun h ↦ h ▸ ⟨hpT, hpx, hqp⟩⟩
  have himg : (T.nonLeftmostColFinset x).image Prod.snd = {p.2} := by
    ext z
    simp only [mem_image, hmem_filt, mem_singleton]
    exact ⟨fun ⟨u, hu, huz⟩ ↦ hu ▸ huz.symm, fun hz ↦ ⟨p, rfl, hz.symm⟩⟩
  have hval : T.heightVec x = p.2 := by
    have hmin := Finset.min'_mem ((T.nonLeftmostColFinset x).image Prod.snd)
      ((T.nonLeftmostColFinset_nonempty x).image Prod.snd)
    rw [← heightVec_def] at hmin
    rw [himg, mem_singleton] at hmin
    exact hmin
  have hpx' : p.1 = x.val + 1 := hpx
  constructor
  · rintro rfl
    rw [hval, ← hpx']
    exact ⟨hpT, hqp⟩
  · rintro ⟨hmem, hq⟩
    have hu := huniq (x.val + 1, y) ⟨hmem, rfl, hq⟩
    rw [hval, ← hu]

/-- The point `(x.1 + 1, T.heightVec x)` always belongs to `T.nodes`. -/
theorem heightVec_mem {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (x : Fin (NuPath.eastCount ν)) : (x.val + 1, T.heightVec x) ∈ T.nodes :=
  ((T.heightVec_eq_iff x (T.heightVec x)).mp rfl).1

/-- Every entry of `T.heightVec` is bounded by `n`. -/
theorem heightVec_le {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (x : Fin (NuPath.eastCount ν)) : T.heightVec x ≤ n :=
  T.snd_le (T.heightVec_mem x)

/-- In row `T.heightVec x`, the leftmost node of `T` lies strictly left of `x.1 + 1`. -/
theorem leftmostCol_heightVec_lt {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (x : Fin (NuPath.eastCount ν)) :
    T.leftmostCol ⟨T.heightVec x, Nat.lt_succ_of_le (T.heightVec_le x)⟩ < x.val + 1 := by
  obtain ⟨_, q, hqT, hqy, hqx⟩ := (T.heightVec_eq_iff x (T.heightVec x)).mp rfl
  exact lt_of_le_of_lt (T.leftmostCol_le ⟨T.heightVec x, Nat.lt_succ_of_le (T.heightVec_le x)⟩
    hqT hqy) hqx

/-- Every node `p ∈ T.nodes` with `1 ≤ p.1` satisfies `p.2 ≤ T.heightVec ⟨p.1 - 1, _⟩`. -/
theorem snd_le_heightVec {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p : ℕ × ℕ} (hp : p ∈ T.nodes) (hp1 : 1 ≤ p.1) :
    p.2 ≤ T.heightVec ⟨p.1 - 1, by have := T.fst_le hp; omega⟩ := by
  let x : Fin (NuPath.eastCount ν) := ⟨p.1 - 1, by have := T.fst_le hp; omega⟩
  have hx1 : x.val + 1 = p.1 := by dsimp [x]; omega
  obtain ⟨hmem_y, q, hqT, hqy, hqx⟩ := (T.heightVec_eq_iff x (T.heightVec x)).mp rfl
  rw [hx1] at hmem_y hqx
  by_contra hlt
  push Not at hlt
  have hlt' : T.heightVec x < p.2 := hlt
  have hincomp : NuIncompatible ν q p := by
    rw [nuIncompatible_iff_corners (T.mem_ferrersFinset hqT) (T.mem_ferrersFinset hp)]
    refine ⟨Or.inl ⟨hqx, by omega⟩, ?_⟩
    rw [max_eq_right hqx.le, min_eq_left (by omega)]
    have hbr := PaperLib.Combinatorics.mem_ferrersFinset.mp (T.mem_ferrersFinset hmem_y)
    simpa [hqy] using hbr
  exact T.compatible hqT hp hincomp

/-- If a node `p ∈ T.nodes` with `1 ≤ p.1` is leftmost in its row, then
`p.2 < T.heightVec ⟨p.1 - 1, _⟩`. -/
theorem snd_lt_heightVec_of_eq_leftmostCol {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p : ℕ × ℕ} (hp : p ∈ T.nodes) (hp1 : 1 ≤ p.1)
    (hleft : p.1 = T.leftmostCol ⟨p.2, Nat.lt_succ_of_le (T.snd_le hp)⟩) :
    p.2 < T.heightVec ⟨p.1 - 1, by have := T.fst_le hp; omega⟩ := by
  let x : Fin (NuPath.eastCount ν) := ⟨p.1 - 1, by have := T.fst_le hp; omega⟩
  have hle : p.2 ≤ T.heightVec x := T.snd_le_heightVec hp hp1
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hlt := T.leftmostCol_heightVec_lt x
  have hfin : (⟨T.heightVec x, Nat.lt_succ_of_le (T.heightVec_le x)⟩ : Fin (n + 1)) =
      ⟨p.2, Nat.lt_succ_of_le (T.snd_le hp)⟩ := Fin.ext heq.symm
  rw [hfin, ← hleft] at hlt
  dsimp [x] at hlt
  omega

/-- Every node of `T` is either row-leftmost or the unique non-leftmost node of its column. -/
theorem mem_nodes_iff_leftmostCol_or_heightVec {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (p : ℕ × ℕ) :
    p ∈ T.nodes ↔
      (∃ y : Fin (n + 1), p = (T.leftmostCol y, y.val)) ∨
        (∃ x : Fin (NuPath.eastCount ν), p = (x.val + 1, T.heightVec x)) := by
  constructor
  · intro hp
    let y : Fin (n + 1) := ⟨p.2, Nat.lt_succ_of_le (T.snd_le hp)⟩
    rcases eq_or_lt_of_le (T.leftmostCol_le y hp rfl) with hleft | hgt
    · exact Or.inl ⟨y, Prod.ext hleft.symm rfl⟩
    · have hx : p.1 - 1 < NuPath.eastCount ν := by have := T.fst_le hp; omega
      let x : Fin (NuPath.eastCount ν) := ⟨p.1 - 1, hx⟩
      have hx1 : x.val + 1 = p.1 := by dsimp [x]; omega
      have hhv : T.heightVec x = p.2 := (T.heightVec_eq_iff x p.2).mpr
        ⟨hx1.symm ▸ hp, (T.leftmostCol y, y.val), T.leftmostCol_mem y, rfl, hx1.symm ▸ hgt⟩
      exact Or.inr ⟨x, Prod.ext hx1.symm hhv.symm⟩
  · rintro (⟨y, rfl⟩ | ⟨x, rfl⟩)
    · exact T.leftmostCol_mem y
    · exact T.heightVec_mem x

end NuTree

end LeftmostAndHeight

/-! ### Height-Vector Characterization and Bijection -/

section HeightChar

/-- Predicate characterizing valid $\nu$-tree height vectors `h : Fin (NuPath.eastCount ν) → ℕ`:
every `(x.1 + 1, h x)` lies in `F_ν`, and whenever `x₁ < x₂` and `(x₂.1 + 1, h x₁) ∈ F_ν`, one
has `h x₂ ≤ h x₁`. -/
@[expose] def IsTreeHeightVec {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (h : Fin (NuPath.eastCount ν) → ℕ) : Prop :=
  (∀ x : Fin (NuPath.eastCount ν), IsFerrersPoint ν (x.val + 1, h x)) ∧
    ∀ x₁ x₂ : Fin (NuPath.eastCount ν), x₁ < x₂ →
      IsFerrersPoint ν (x₂.val + 1, h x₁) → h x₂ ≤ h x₁

/-- Computable decidability of `IsTreeHeightVec ν h`. -/
instance instDecidableIsTreeHeightVec {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (h : Fin (NuPath.eastCount ν) → ℕ) : Decidable (IsTreeHeightVec ν h) :=
  inferInstanceAs (Decidable
    ((∀ x : Fin (NuPath.eastCount ν), IsFerrersPoint ν (x.val + 1, h x)) ∧
      ∀ x₁ x₂ : Fin (NuPath.eastCount ν), x₁ < x₂ →
        IsFerrersPoint ν (x₂.val + 1, h x₁) → h x₂ ≤ h x₁))

/-- Definitional expansion of `IsTreeHeightVec`. -/
theorem isTreeHeightVec_def {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    IsTreeHeightVec ν = fun h ↦
      (∀ x : Fin (NuPath.eastCount ν), IsFerrersPoint ν (x.val + 1, h x)) ∧
        ∀ x₁ x₂ : Fin (NuPath.eastCount ν), x₁ < x₂ →
          IsFerrersPoint ν (x₂.val + 1, h x₁) → h x₂ ≤ h x₁ := rfl

/-- Characterization of `IsTreeHeightVec ν h`. -/
@[grind =] theorem isTreeHeightVec_iff {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (h : Fin (NuPath.eastCount ν) → ℕ) :
    IsTreeHeightVec ν h ↔
      (∀ x : Fin (NuPath.eastCount ν), IsFerrersPoint ν (x.val + 1, h x)) ∧
        ∀ x₁ x₂ : Fin (NuPath.eastCount ν), x₁ < x₂ →
          IsFerrersPoint ν (x₂.val + 1, h x₁) → h x₂ ≤ h x₁ := Iff.rfl

/-- Pointwise minimum preserves `IsTreeHeightVec ν`. -/
theorem IsTreeHeightVec.inf {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {h₁ h₂ : Fin (NuPath.eastCount ν) → ℕ}
    (hh₁ : IsTreeHeightVec ν h₁) (hh₂ : IsTreeHeightVec ν h₂) :
    IsTreeHeightVec ν (fun x ↦ min (h₁ x) (h₂ x)) := by
  refine ⟨fun x ↦ ?_, fun x₁ x₂ hx hfer ↦ ?_⟩
  · dsimp only
    rcases min_cases (h₁ x) (h₂ x) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; exact hh₁.1 x
    · rw [hmin]; exact hh₂.1 x
  · dsimp only at hfer ⊢
    rcases min_cases (h₁ x₁) (h₂ x₁) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hfer ⊢
      exact (min_le_left _ _).trans (hh₁.2 x₁ x₂ hx hfer)
    · rw [hmin] at hfer ⊢
      exact (min_le_right _ _).trans (hh₂.2 x₁ x₂ hx hfer)

/-- Every $\nu$-tree `T` has a valid height vector `T.heightVec`. -/
theorem NuTree.isTreeHeightVec {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) :
    IsTreeHeightVec ν T.heightVec := by
  refine ⟨fun x ↦ PaperLib.Combinatorics.mem_ferrersFinset.mp
      (T.mem_ferrersFinset (T.heightVec_mem x)),
    fun x₁ x₂ hx hfer ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  let y₁ := T.heightVec x₁
  let y₁f : Fin (n + 1) := ⟨y₁, Nat.lt_succ_of_le (T.heightVec_le x₁)⟩
  let q : ℕ × ℕ := (T.leftmostCol y₁f, y₁)
  let p : ℕ × ℕ := (x₂.val + 1, T.heightVec x₂)
  have hqT : q ∈ T.nodes := T.leftmostCol_mem y₁f
  have hpT : p ∈ T.nodes := T.heightVec_mem x₂
  have hq1 : q.1 < x₁.val + 1 := T.leftmostCol_heightVec_lt x₁
  have hqp1 : q.1 < p.1 := hq1.trans (Nat.add_lt_add_right hx 1)
  have hincomp : NuIncompatible ν q p := by
    rw [nuIncompatible_iff_corners (T.mem_ferrersFinset hqT) (T.mem_ferrersFinset hpT)]
    refine ⟨Or.inl ⟨hqp1, hlt⟩, ?_⟩
    rw [max_eq_right hqp1.le, min_eq_left hlt.le]
    exact hfer
  exact T.compatible hqT hpT hincomp

/-- Candidate leftmost columns at row `y` for a height vector `h`. -/
@[expose] def leftColFilter {n : ℕ} (ν : Fin (n + 1) → ℕ) (h : Fin (NuPath.eastCount ν) → ℕ)
    (y : Fin (n + 1)) : Finset ℕ :=
  (Finset.Icc 0 (TauCeti.prefixSum (y.val + 1) ν)).filter
    (fun x ↦ x = 0 ∨ ∃ x' : Fin (NuPath.eastCount ν), x = x'.val + 1 ∧ y.val < h x')

/-- Definitional expansion of `leftColFilter`. -/
theorem leftColFilter_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (h : Fin (NuPath.eastCount ν) → ℕ)
    (y : Fin (n + 1)) :
    leftColFilter ν h y =
      (Finset.Icc 0 (TauCeti.prefixSum (y.val + 1) ν)).filter
        (fun x ↦ x = 0 ∨ ∃ x' : Fin (NuPath.eastCount ν), x = x'.val + 1 ∧ y.val < h x') := rfl

/-- `0` always belongs to `leftColFilter ν h y`. -/
theorem zero_mem_leftColFilter {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (h : Fin (NuPath.eastCount ν) → ℕ) (y : Fin (n + 1)) :
    0 ∈ leftColFilter ν h y := by
  rw [leftColFilter_def, mem_filter]
  exact ⟨mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, Or.inl rfl⟩

/-- Reconstructed leftmost column index at row `y` from a height vector `h`. -/
@[expose] def leftColOfHeightVec {n : ℕ} (ν : Fin (n + 1) → ℕ) (h : Fin (NuPath.eastCount ν) → ℕ)
    (y : Fin (n + 1)) : ℕ :=
  (leftColFilter ν h y).max' ⟨0, zero_mem_leftColFilter ν h y⟩

/-- Definitional expansion of `leftColOfHeightVec`. -/
theorem leftColOfHeightVec_def {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (h : Fin (NuPath.eastCount ν) → ℕ) (y : Fin (n + 1)) :
    leftColOfHeightVec ν h y =
      (leftColFilter ν h y).max' ⟨0, zero_mem_leftColFilter ν h y⟩ := rfl

/-- `leftColOfHeightVec ν h y` lies in `[0, prefixSum (y.1 + 1) ν]` and satisfies the defining
height condition. -/
theorem leftColOfHeightVec_spec {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (h : Fin (NuPath.eastCount ν) → ℕ) (y : Fin (n + 1)) :
    leftColOfHeightVec ν h y ≤ TauCeti.prefixSum (y.val + 1) ν ∧
      (leftColOfHeightVec ν h y = 0 ∨
        ∃ x' : Fin (NuPath.eastCount ν), leftColOfHeightVec ν h y = x'.val + 1 ∧ y.val < h x') := by
  have hmem := Finset.max'_mem (leftColFilter ν h y) ⟨0, zero_mem_leftColFilter ν h y⟩
  rw [← leftColOfHeightVec_def, leftColFilter_def, mem_filter, mem_Icc] at hmem
  exact ⟨hmem.1.2, hmem.2⟩

/-- Any `x ≤ prefixSum (y.1 + 1) ν` satisfying `x = 0` or `∃ x', x = x'.1 + 1 ∧ y.1 < h x'`
is at most `leftColOfHeightVec ν h y`. -/
theorem le_leftColOfHeightVec {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (h : Fin (NuPath.eastCount ν) → ℕ) (y : Fin (n + 1)) {x : ℕ}
    (hx_bd : x ≤ TauCeti.prefixSum (y.val + 1) ν)
    (hx_cond : x = 0 ∨ ∃ x' : Fin (NuPath.eastCount ν), x = x'.val + 1 ∧ y.val < h x') :
    x ≤ leftColOfHeightVec ν h y :=
  Finset.le_max' (leftColFilter ν h y) x
    (by rw [leftColFilter_def, mem_filter]; exact ⟨mem_Icc.mpr ⟨Nat.zero_le _, hx_bd⟩, hx_cond⟩)

/-- `T.leftmostCol y` equals `leftColOfHeightVec ν T.heightVec y`. -/
theorem NuTree.leftmostCol_eq_leftColOfHeightVec {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (y : Fin (n + 1)) :
    T.leftmostCol y = leftColOfHeightVec ν T.heightVec y := by
  refine le_antisymm ?_ ?_
  · refine le_leftColOfHeightVec ν T.heightVec y (T.leftmostCol_le_prefixSum y) ?_
    rcases Nat.eq_zero_or_pos (T.leftmostCol y) with h0 | hpos
    · exact Or.inl h0
    · let x' : Fin (NuPath.eastCount ν) :=
        ⟨T.leftmostCol y - 1, by have := T.fst_le (T.leftmostCol_mem y); omega⟩
      have hx' : T.leftmostCol y = x'.val + 1 := by dsimp [x']; omega
      refine Or.inr ⟨x', hx', ?_⟩
      exact T.snd_lt_heightVec_of_eq_leftmostCol (T.leftmostCol_mem y) hpos rfl
  · obtain ⟨hx_bd, hx_cond⟩ := leftColOfHeightVec_spec ν T.heightVec y
    rcases hx_cond with h0 | ⟨x', hxeq, hyx⟩
    · rw [h0]; exact Nat.zero_le _
    · by_contra hlt
      push Not at hlt
      let q : ℕ × ℕ := (T.leftmostCol y, y.val)
      let p : ℕ × ℕ := (x'.val + 1, T.heightVec x')
      have hqT : q ∈ T.nodes := T.leftmostCol_mem y
      have hpT : p ∈ T.nodes := T.heightVec_mem x'
      have hqp1 : q.1 < p.1 := by dsimp [q, p]; omega
      have hincomp : NuIncompatible ν q p := by
        rw [nuIncompatible_iff_corners (T.mem_ferrersFinset hqT) (T.mem_ferrersFinset hpT)]
        refine ⟨Or.inl ⟨hqp1, hyx⟩, ?_⟩
        rw [max_eq_right hqp1.le, min_eq_left hyx.le]
        exact (isFerrersPoint_iff _ _).mpr
          ⟨Nat.lt_succ_iff.mp y.isLt, by simpa [p, hxeq] using hx_bd⟩
      exact T.compatible hqT hpT hincomp

/-- Nodes of the $\nu$-tree reconstructed from a height vector `h`. -/
@[expose] def ofHeightVecNodes {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (h : Fin (NuPath.eastCount ν) → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.univ.image fun y : Fin (n + 1) ↦ (leftColOfHeightVec ν h y, y.val)) ∪
    (Finset.univ.image fun x : Fin (NuPath.eastCount ν) ↦ (x.val + 1, h x))

/-- Definitional expansion of `ofHeightVecNodes`. -/
theorem ofHeightVecNodes_def {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (h : Fin (NuPath.eastCount ν) → ℕ) :
    ofHeightVecNodes ν h =
      (Finset.univ.image fun y : Fin (n + 1) ↦ (leftColOfHeightVec ν h y, y.val)) ∪
        (Finset.univ.image fun x : Fin (NuPath.eastCount ν) ↦ (x.val + 1, h x)) := rfl

/-- A valid height vector `h` yields a maximal pairwise $\nu$-compatible node set
`ofHeightVecNodes ν h` in `ferrersFinset ν`. -/
theorem isMaximalCompatible_ofHeightVecNodes {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (h : Fin (NuPath.eastCount ν) → ℕ) (hh : IsTreeHeightVec ν h) :
    IsMaximalCompatible ν (ferrersFinset ν) (ofHeightVecNodes ν h) := by
  let L := Finset.univ.image fun y : Fin (n + 1) ↦ (leftColOfHeightVec ν h y, y.val)
  let R := Finset.univ.image fun x : Fin (NuPath.eastCount ν) ↦ (x.val + 1, h x)
  have hsubL : L ⊆ ferrersFinset ν := by
    intro p hp
    rcases mem_image.mp hp with ⟨y, _, rfl⟩
    exact mem_ferrersFinset.mpr ⟨Nat.lt_succ_iff.mp y.isLt, (leftColOfHeightVec_spec ν h y).1⟩
  have hsubR : R ⊆ ferrersFinset ν := by
    intro p hp
    rcases mem_image.mp hp with ⟨x, _, rfl⟩
    exact mem_ferrersFinset.mpr (hh.1 x)
  have hsub : ofHeightVecNodes ν h ⊆ ferrersFinset ν := union_subset hsubL hsubR
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases mem_image.mp h1 with ⟨y, _, rfl⟩
    rcases mem_image.mp h2 with ⟨x, _, hxy⟩
    have hfst : leftColOfHeightVec ν h y = x.val + 1 := (congrArg Prod.fst hxy).symm
    have hsnd : y.val = h x := (congrArg Prod.snd hxy).symm
    rcases (leftColOfHeightVec_spec ν h y).2 with h0 | ⟨x', hx', hy'⟩
    · omega
    · have hxx' : x = x' := Fin.ext (by omega)
      subst hxx'
      omega
  have hinjL : Set.InjOn (fun y : Fin (n + 1) ↦ (leftColOfHeightVec ν h y, y.val))
      ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := fun y₁ _ y₂ _ h12 ↦
    Fin.ext (congrArg Prod.snd h12)
  have hinjR : Set.InjOn (fun x : Fin (NuPath.eastCount ν) ↦ (x.val + 1, h x))
      ((Finset.univ : Finset (Fin (NuPath.eastCount ν))) : Set (Fin (NuPath.eastCount ν))) :=
    fun x₁ _ x₂ _ h12 ↦ Fin.ext (by
      have hfst : x₁.val + 1 = x₂.val + 1 := congrArg Prod.fst h12
      omega)
  have hcard : (ofHeightVecNodes ν h).card = NuPath.eastCount ν + n + 1 := by
    rw [ofHeightVecNodes_def]
    change (L ∪ R).card = NuPath.eastCount ν + n + 1
    rw [card_union_of_disjoint hdisj, card_image_of_injOn hinjL, card_image_of_injOn hinjR,
      card_univ, Fintype.card_fin, card_univ, Fintype.card_fin]
    omega
  have hcomp : IsPairwiseNuCompatible ν (ofHeightVecNodes ν h) := by
    have hcontra : ∀ p q : ℕ × ℕ, p ∈ ofHeightVecNodes ν h → q ∈ ofHeightVecNodes ν h →
        p.1 < q.1 → p.2 < q.2 → IsFerrersPoint ν (q.1, p.2) → False := by
      intro p q hp hq h1 h2 hbr
      rw [ofHeightVecNodes_def, mem_union, mem_image, mem_image] at hp hq
      rcases hp with ⟨y₁, _, rfl⟩ | ⟨x₁, _, rfl⟩ <;>
        rcases hq with ⟨y₂, _, rfl⟩ | ⟨x₂, _, rfl⟩
      · rcases (leftColOfHeightVec_spec ν h y₂).2 with h0 | ⟨x₂, hx₂, hy₂⟩
        · omega
        · have hle := le_leftColOfHeightVec ν h y₁ hbr.2
            (Or.inr ⟨x₂, hx₂, h2.trans hy₂⟩)
          omega
      · have hle := le_leftColOfHeightVec ν h y₁ hbr.2 (Or.inr ⟨x₂, rfl, h2⟩)
        omega
      · rcases (leftColOfHeightVec_spec ν h y₂).2 with h0 | ⟨x₂, hx₂, hy₂⟩
        · omega
        · have hle := hh.2 x₁ x₂ (by dsimp only at h1; omega) (by simpa [hx₂] using hbr)
          dsimp only at h2
          omega
      · have hle := hh.2 x₁ x₂ (by dsimp only at h1; omega) hbr
        dsimp only at h2
        omega
    intro p hp q hq
    rw [nuCompatible_iff_corners (hsub hp) (hsub hq)]
    rintro ⟨hord, hbr⟩
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [max_eq_right h1.le, min_eq_left h2.le] at hbr
      exact hcontra p q hp hq h1 h2 hbr
    · rw [max_eq_left h1.le, min_eq_right h2.le] at hbr
      exact hcontra q p hq hp h1 h2 hbr
  exact isMaximalCompatible_of_card_eq hsub hcomp hcard

namespace NuTree

/-- Construct the unique $\nu$-tree having height vector `h` (given `hh : IsTreeHeightVec ν h`). -/
@[expose] def ofHeightVec {n : ℕ} {ν : Fin (n + 1) → ℕ} (h : Fin (NuPath.eastCount ν) → ℕ)
    (hh : IsTreeHeightVec ν h) : NuTree ν :=
  ⟨ofHeightVecNodes ν h, isMaximalCompatible_ofHeightVecNodes ν h hh⟩

/-- Node set of `NuTree.ofHeightVec h hh`. -/
theorem nodes_ofHeightVec {n : ℕ} {ν : Fin (n + 1) → ℕ} (h : Fin (NuPath.eastCount ν) → ℕ)
    (hh : IsTreeHeightVec ν h) :
    (ofHeightVec h hh).nodes = ofHeightVecNodes ν h := rfl

/-- Membership characterization for `NuTree.ofHeightVec h hh`. -/
theorem mem_ofHeightVec_iff {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (h : Fin (NuPath.eastCount ν) → ℕ) (hh : IsTreeHeightVec ν h) (p : ℕ × ℕ) :
    p ∈ (ofHeightVec h hh).nodes ↔
      (∃ y : Fin (n + 1), p = (leftColOfHeightVec ν h y, y.val)) ∨
        (∃ x : Fin (NuPath.eastCount ν), p = (x.val + 1, h x)) := by
  rw [nodes_ofHeightVec, ofHeightVecNodes_def, mem_union, mem_image, mem_image]
  simp only [mem_univ, true_and, eq_comm]

/-- Taking the height vector of `NuTree.ofHeightVec h hh` recovers `h`. -/
@[simp, grind =] theorem heightVec_ofHeightVec {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (h : Fin (NuPath.eastCount ν) → ℕ) (hh : IsTreeHeightVec ν h) :
    (ofHeightVec h hh).heightVec = h := by
  funext x
  rw [heightVec_eq_iff]
  have hx_mem : (x.val + 1, h x) ∈ (ofHeightVec h hh).nodes :=
    (mem_ofHeightVec_iff h hh _).mpr (Or.inr ⟨x, rfl⟩)
  let yf : Fin (n + 1) := ⟨h x, Nat.lt_succ_of_le (hh.1 x).1⟩
  have hl_mem : (leftColOfHeightVec ν h yf, yf.val) ∈ (ofHeightVec h hh).nodes :=
    (mem_ofHeightVec_iff h hh _).mpr (Or.inl ⟨yf, rfl⟩)
  have hl_lt : leftColOfHeightVec ν h yf < x.val + 1 := by
    by_contra hge
    push Not at hge
    rcases (leftColOfHeightVec_spec ν h yf).2 with h0 | ⟨x', hx', hy'⟩
    · omega
    · rcases eq_or_lt_of_le hge with heq | hlt
      · have hxx' : x = x' := Fin.ext (by omega)
        subst hxx'
        dsimp [yf] at hy'
        omega
      · have hfer : IsFerrersPoint ν (x'.val + 1, h x) :=
          ⟨(hh.1 x).1, hx' ▸ (leftColOfHeightVec_spec ν h yf).1⟩
        have hle := hh.2 x x' (by omega) hfer
        dsimp [yf] at hy'
        omega
  exact ⟨hx_mem, (leftColOfHeightVec ν h yf, yf.val), hl_mem, rfl, hl_lt⟩

/-- Reconstructing a $\nu$-tree from `T.heightVec` recovers `T`. -/
@[simp, grind =] theorem ofHeightVec_heightVec {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) :
    ofHeightVec T.heightVec T.isTreeHeightVec = T := by
  ext p
  rw [mem_ofHeightVec_iff, T.mem_nodes_iff_leftmostCol_or_heightVec]
  simp only [T.leftmostCol_eq_leftColOfHeightVec]

/-- Two $\nu$-trees with equal height vectors are equal. -/
theorem heightVec_injective {n : ℕ} {ν : Fin (n + 1) → ℕ} :
    Function.Injective (heightVec (ν := ν)) := by
  intro T₁ T₂ h
  have h1 := congrArg NuTree.nodes T₁.ofHeightVec_heightVec
  have h2 := congrArg NuTree.nodes T₂.ofHeightVec_heightVec
  ext p
  rw [← h1, ← h2]
  simp only [mem_ofHeightVec_iff, h]

/-- Equivalence between `NuTree ν` and valid height vectors `{ h // IsTreeHeightVec ν h }`. -/
@[expose] def heightEquiv {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    NuTree ν ≃ { h : Fin (NuPath.eastCount ν) → ℕ // IsTreeHeightVec ν h } where
  toFun T := ⟨T.heightVec, T.isTreeHeightVec⟩
  invFun h := ofHeightVec h.val h.property
  left_inv T := T.ofHeightVec_heightVec
  right_inv h := Subtype.ext (heightVec_ofHeightVec h.val h.property)

/-- Evaluation of `NuTree.heightEquiv`. -/
@[simp, grind =] theorem heightEquiv_apply {n : ℕ} (ν : Fin (n + 1) → ℕ) (T : NuTree ν) :
    (heightEquiv ν T).val = T.heightVec := rfl

/-- Evaluation of `(NuTree.heightEquiv ν).symm`. -/
@[simp, grind =] theorem heightEquiv_symm_apply {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (h : { h : Fin (NuPath.eastCount ν) → ℕ // IsTreeHeightVec ν h }) :
    (heightEquiv ν).symm h = ofHeightVec h.val h.property := rfl

end NuTree

end HeightChar

/-! ### Order Characterization via Height Vectors -/

section OrderChar

namespace NuTree

/-- Rotating `T` at an oriented NW/SE empty rectangle `p □ r` (`q = (p.1, r.2)`) leaves all
columns `x.1 + 1 ≠ r.1` unchanged and raises column `r.1` from `q.2` to `p.2`. -/
theorem heightVec_rotateNW {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p q r : ℕ × ℕ} (hp : p ∈ T.nodes) (hq : q ∈ T.nodes) (hr : r ∈ T.nodes)
    (hpx : p.1 = q.1) (hpy : q.2 < p.2) (hry : r.2 = q.2) (hrx : q.1 < r.1)
    (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r}) :
    let T' := T.rotateNW hp hq hr hpx hpy hry hrx hrect
    (∀ x : Fin (NuPath.eastCount ν), x.val + 1 ≠ r.1 → T'.heightVec x = T.heightVec x) ∧
      T'.heightVec ⟨r.1 - 1, by have := T.fst_le hr; omega⟩ = p.2 ∧
      T.heightVec ⟨r.1 - 1, by have := T.fst_le hr; omega⟩ = q.2 ∧
      T.heightVec ≤ T'.heightVec := by
  intro T'
  have hq_not_nonleftmost : ∀ u ∈ T.nodes, u.2 = q.2 → q.1 ≤ u.1 := by
    intro u hu huy
    by_contra hlt
    push Not at hlt
    have hincomp : NuIncompatible ν u p := by
      rw [nuIncompatible_iff_corners (T.mem_ferrersFinset hu) (T.mem_ferrersFinset hp)]
      refine ⟨Or.inl ⟨by omega, by omega⟩, ?_⟩
      rw [max_eq_right (by omega : u.1 ≤ p.1), min_eq_left (by omega : u.2 ≤ p.2)]
      have hqf := PaperLib.Combinatorics.mem_ferrersFinset.mp (T.mem_ferrersFinset hq)
      simpa [hpx, huy] using hqf
    exact T.compatible hu hp hincomp
  have hq_ne_height : ∀ x : Fin (NuPath.eastCount ν), (x.val + 1, T.heightVec x) ≠ q := by
    intro x hxq
    obtain ⟨_, v, hvT, hvy, hvx⟩ := (T.heightVec_eq_iff x (T.heightVec x)).mp rfl
    have hq2 : v.2 = q.2 := hvy.trans (congrArg Prod.snd hxq)
    have hle := hq_not_nonleftmost v hvT hq2
    have hq1 : x.val + 1 = q.1 := congrArg Prod.fst hxq
    omega
  have hother : ∀ x : Fin (NuPath.eastCount ν), x.val + 1 ≠ r.1 →
      T'.heightVec x = T.heightVec x := by
    intro x hxr
    rw [heightVec_eq_iff]
    obtain ⟨huT, v, hvT, hvy, hvx⟩ := (T.heightVec_eq_iff x (T.heightVec x)).mp rfl
    have hu_neq : (x.val + 1, T.heightVec x) ≠ q := hq_ne_height x
    have huT' : (x.val + 1, T.heightVec x) ∈ T'.nodes := by
      dsimp only [T']
      rw [nodes_rotateNW]
      exact mem_insert_of_mem (mem_erase.mpr ⟨hu_neq, huT⟩)
    refine ⟨huT', ?_⟩
    by_cases hvq : v = q
    · have hv2 : T.heightVec x = q.2 := by rw [← hvy, hvq]
      rw [hvq] at hvx hvy
      have hnot_lt : ¬ (x.val + 1 < r.1) := by
        intro hlt
        have hrect_mem : (x.val + 1, T.heightVec x) ∈ T.nodes ∩ rectFinset p r := by
          refine mem_inter.mpr ⟨huT, mem_rectFinset.mpr ?_⟩
          rw [min_eq_left (by omega), max_eq_right (by omega),
            min_eq_right (by omega), max_eq_left (by omega)]
          exact ⟨by omega, hlt.le, by omega, by omega⟩
        have hmem := hrect hrect_mem
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · have := congrArg Prod.fst h1; omega
        · exact hu_neq h2
        · have := congrArg Prod.fst h3; exact hxr this
      have hr_neq : r ≠ q := fun h ↦ by have := congrArg Prod.fst h; omega
      have hrT' : r ∈ T'.nodes := by
        dsimp only [T']
        rw [nodes_rotateNW]
        exact mem_insert_of_mem (mem_erase.mpr ⟨hr_neq, hr⟩)
      refine ⟨r, hrT', hry.trans hv2.symm, by omega⟩
    · have hvT' : v ∈ T'.nodes := by
        dsimp only [T']
        rw [nodes_rotateNW]
        exact mem_insert_of_mem (mem_erase.mpr ⟨hvq, hvT⟩)
      exact ⟨v, hvT', hvy, hvx⟩
  let xr : Fin (NuPath.eastCount ν) := ⟨r.1 - 1, by have := T.fst_le hr; omega⟩
  have hxr1 : xr.val + 1 = r.1 := by dsimp [xr]; omega
  have hT'_r : T'.heightVec xr = p.2 := by
    rw [heightVec_eq_iff]
    have hp_neq : p ≠ q := fun h ↦ by have := congrArg Prod.snd h; omega
    refine ⟨?_, p, ?_, rfl, by omega⟩
    · dsimp only [T']
      rw [nodes_rotateNW, hxr1]
      exact mem_insert_self _ _
    · dsimp only [T']
      rw [nodes_rotateNW]
      exact mem_insert_of_mem (mem_erase.mpr ⟨hp_neq, hp⟩)
  have hT_r : T.heightVec xr = q.2 := by
    rw [heightVec_eq_iff]
    refine ⟨?_, q, hq, rfl, by omega⟩
    have hr_eq : (xr.val + 1, q.2) = r := Prod.ext hxr1 hry.symm
    exact hr_eq ▸ hr
  refine ⟨hother, hT'_r, hT_r, fun x ↦ ?_⟩
  by_cases hxr : x.val + 1 = r.1
  · have hxeq : x = xr := Fin.ext (by dsimp [xr]; omega)
    rw [hxeq, hT_r, hT'_r]
    exact hpy.le
  · rw [hother x hxr]

/-- Any single rotation step weakly increases the column height vector. -/
theorem heightVec_le_of_rotationStep {n : ℕ} {ν : Fin (n + 1) → ℕ} {T₁ T₂ : NuTree ν}
    (h : RotationStep T₁ T₂) : T₁.heightVec ≤ T₂.heightVec := by
  rcases (rotationStep_iff_nw T₁ T₂).mp h with
    ⟨p, q, r, hp, hq, hr, hpx, hpy, hry, hrx, hrect, hT₂⟩
  have hT₂_eq : T₂ = T₁.rotateNW hp hq hr hpx hpy hry hrx hrect := by
    ext u
    rw [hT₂, nodes_rotateNW]
  rw [hT₂_eq]
  exact (T₁.heightVec_rotateNW hp hq hr hpx hpy hry hrx hrect).2.2.2

/-- Monotonicity of height vectors along `NuTree.TamariLE`. -/
theorem heightVec_le_of_tamariLE {n : ℕ} {ν : Fin (n + 1) → ℕ} {T₁ T₂ : NuTree ν}
    (h : TamariLE T₁ T₂) : T₁.heightVec ≤ T₂.heightVec := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (heightVec_le_of_rotationStep hstep)

private lemma exists_min_lt_leftmostCol_of_heightVec_lt {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {T₁ T₂ : NuTree ν} (hle : T₁.heightVec ≤ T₂.heightVec) (hne : T₁ ≠ T₂) :
    ∃ y₀ : Fin (n + 1),
      T₁.leftmostCol y₀ < T₂.leftmostCol y₀ ∧ y₀.val < n ∧
          (T₂.leftmostCol y₀, y₀.val) ∈ T₁.nodes := by
  have hne_hv : T₁.heightVec ≠ T₂.heightVec := fun heq ↦ hne (heightVec_injective heq)
  have hex_lt : ∃ x : Fin (NuPath.eastCount ν), T₁.heightVec x < T₂.heightVec x := by
    by_contra hnone; push Not at hnone
    exact hne_hv (funext fun x ↦ le_antisymm (hle x) (hnone x))
  have hex_row : ∃ y : Fin (n + 1), T₁.leftmostCol y < T₂.leftmostCol y := by
    obtain ⟨x, hx⟩ := hex_lt
    let y : Fin (n + 1) := ⟨T₁.heightVec x, Nat.lt_succ_of_le (T₁.heightVec_le x)⟩
    have hl1 : T₁.leftmostCol y < x.val + 1 := T₁.leftmostCol_heightVec_lt x
    have hl2 : x.val + 1 ≤ T₂.leftmostCol y := by
      rw [T₂.leftmostCol_eq_leftColOfHeightVec]
      have hfer :=
        PaperLib.Combinatorics.mem_ferrersFinset.mp (T₁.mem_ferrersFinset (T₁.heightVec_mem x))
      exact le_leftColOfHeightVec ν T₂.heightVec y hfer.2 (Or.inr ⟨x, rfl, hx⟩)
    exact ⟨y, hl1.trans_le hl2⟩
  let rows := Finset.univ.filter fun y : Fin (n + 1) ↦ T₁.leftmostCol y < T₂.leftmostCol y
  have hrows_ne : rows.Nonempty := by
    obtain ⟨y, hy⟩ := hex_row
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
  let y₀ := rows.min' hrows_ne
  have hy₀_lt : T₁.leftmostCol y₀ < T₂.leftmostCol y₀ :=
    (mem_filter.mp (rows.min'_mem hrows_ne)).2
  have hy₀_min : ∀ y : Fin (n + 1), y < y₀ → T₂.leftmostCol y ≤ T₁.leftmostCol y := by
    intro y hy; by_contra hlt; push Not at hlt
    exact absurd (rows.min'_le y (mem_filter.mpr ⟨mem_univ _, hlt⟩)) (not_le_of_gt hy)
  have hy₀_lt_n : y₀.val < n := by
    have hne_last : y₀ ≠ Fin.last n := by
      intro heq; rw [heq, T₁.leftmostCol_last, T₂.leftmostCol_last] at hy₀_lt
      exact lt_irrefl 0 hy₀_lt
    have := y₀.isLt
    have : y₀.val ≠ n := fun h ↦ hne_last (Fin.ext (by rw [Fin.val_last]; exact h))
    omega
  let x₂ := T₂.leftmostCol y₀
  have hx₂_pos : 1 ≤ x₂ := by omega
  let hx₂ : Fin (NuPath.eastCount ν) :=
    ⟨x₂ - 1, by have := T₂.fst_le (T₂.leftmostCol_mem y₀); omega⟩
  have hx₂_eq : hx₂.val + 1 = x₂ := by dsimp [hx₂]; omega
  have hy₀_lt_T₂ : y₀.val < T₂.heightVec hx₂ :=
    T₂.snd_lt_heightVec_of_eq_leftmostCol (T₂.leftmostCol_mem y₀) hx₂_pos rfl
  have hT₁_x₂ : T₁.heightVec hx₂ = y₀.val := by
    rcases lt_trichotomy (T₁.heightVec hx₂) y₀.val with hlt | heq | hgt
    · let yf' : Fin (n + 1) := ⟨T₁.heightVec hx₂, Nat.lt_succ_of_le (T₁.heightVec_le hx₂)⟩
      have hl1 : T₁.leftmostCol yf' < x₂ := by simpa [hx₂_eq] using T₁.leftmostCol_heightVec_lt hx₂
      have hl2 : x₂ ≤ T₂.leftmostCol yf' := by
        rw [T₂.leftmostCol_eq_leftColOfHeightVec]
        have hfer :=
          PaperLib.Combinatorics.mem_ferrersFinset.mp
            (T₁.mem_ferrersFinset (T₁.heightVec_mem hx₂))
        exact le_leftColOfHeightVec ν T₂.heightVec yf' (by simpa [hx₂_eq] using hfer.2)
          (Or.inr ⟨hx₂, hx₂_eq.symm, hlt.trans hy₀_lt_T₂⟩)
      have hmin := hy₀_min yf' (Fin.lt_def.mpr hlt)
      omega
    · exact heq
    · have hx₂_le : x₂ ≤ T₁.leftmostCol y₀ := by
        rw [T₁.leftmostCol_eq_leftColOfHeightVec]
        exact le_leftColOfHeightVec ν T₁.heightVec y₀ (T₂.leftmostCol_le_prefixSum y₀)
          (Or.inr ⟨hx₂, hx₂_eq.symm, hgt⟩)
      omega
  refine ⟨y₀, hy₀_lt, hy₀_lt_n, ?_⟩
  change (x₂, y₀.val) ∈ T₁.nodes
  rw [← hx₂_eq, ← hT₁_x₂]
  exact T₁.heightVec_mem hx₂

private lemma empty_rect_of_min_neighbors {n : ℕ} {ν : Fin (n + 1) → ℕ} (T₁ : NuTree ν)
    {p q r : ℕ × ℕ} (hq : q ∈ T₁.nodes) (hr : r ∈ T₁.nodes)
    (hpx : p.1 = q.1) (hpy : q.2 < p.2) (hry : r.2 = q.2) (hrx : q.1 < r.1)
    (hp_min : ∀ u ∈ T₁.nodes, u.1 = q.1 → q.2 < u.2 → p.2 ≤ u.2)
    (hr_min : ∀ u ∈ T₁.nodes, u.2 = q.2 → q.1 < u.1 → r.1 ≤ u.1) :
    T₁.nodes ∩ rectFinset p r ⊆ {p, q, r} := by
  intro u hu
  rw [mem_inter, mem_rectFinset] at hu
  rcases hu with ⟨huT, hurect⟩
  rw [min_eq_left (by omega), max_eq_right (by omega),
    min_eq_right (by omega), max_eq_left (by omega), hpx, hry] at hurect
  rcases eq_or_lt_of_le hurect.1 with hu1 | hu1
  · rcases eq_or_lt_of_le hurect.2.2.1 with hu2 | hu2
    · have huq : u = q := Prod.ext (by omega) (by omega)
      rw [huq]; exact mem_insert_of_mem (mem_insert_self _ _)
    · have hle_p := hp_min u huT (by omega) hu2
      have : u = p := Prod.ext (by omega) (le_antisymm hurect.2.2.2 hle_p)
      rw [this]; exact mem_insert_self _ _
  · rcases eq_or_lt_of_le hurect.2.2.1 with hu2 | hu2
    · have hle_r := hr_min u huT (by omega) hu1
      have : u = r := Prod.ext (le_antisymm hurect.2.1 hle_r) (by omega)
      rw [this]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    · have hincomp : NuIncompatible ν q u := by
        rw [nuIncompatible_iff_corners (T₁.mem_ferrersFinset hq) (T₁.mem_ferrersFinset huT)]
        refine ⟨Or.inl ⟨hu1, hu2⟩, ?_⟩
        rw [max_eq_right hu1.le, min_eq_left hu2.le, ← hry]
        exact (PaperLib.Combinatorics.mem_ferrersFinset.mp
          (T₁.mem_ferrersFinset hr)).mono_left hurect.2.1
      exact (T₁.compatible hq huT hincomp).elim

private lemma heightVec_rotateNW_le_of_min_row {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {T₁ T₂ : NuTree ν} (hle : T₁.heightVec ≤ T₂.heightVec) {y₀ : Fin (n + 1)}
    {p q r : ℕ × ℕ} (hp : p ∈ T₁.nodes) (hq : q ∈ T₁.nodes) (hr : r ∈ T₁.nodes)
    (hq_eq : q = (T₁.leftmostCol y₀, y₀.val))
    (hpx : p.1 = q.1) (hpy : q.2 < p.2) (hry : r.2 = q.2) (hrx : q.1 < r.1)
    (hxr_le_x₂ : r.1 ≤ T₂.leftmostCol y₀)
    (hp_min : ∀ u ∈ T₁.nodes, u.1 = q.1 → q.2 < u.2 → p.2 ≤ u.2)
    (hrect : T₁.nodes ∩ rectFinset p r ⊆ {p, q, r}) :
    (T₁.rotateNW hp hq hr hpx hpy hry hrx hrect).heightVec ≤ T₂.heightVec := by
  have hrot_hv := T₁.heightVec_rotateNW hp hq hr hpx hpy hry hrx hrect
  intro x
  by_cases hxr : x.val + 1 = r.1
  · let xr_fin : Fin (NuPath.eastCount ν) := ⟨r.1 - 1, by have := T₁.fst_le hr; omega⟩
    have hxeq : x = xr_fin := Fin.ext (by dsimp [xr_fin]; omega)
    rw [hxeq, hrot_hv.2.1]
    change p.2 ≤ T₂.heightVec xr_fin
    by_contra hlt; push Not at hlt
    let y₂ := T₂.heightVec xr_fin
    have hy₀_le_y₂ : y₀.val ≤ y₂ := by
      have h1 := T₁.snd_le_heightVec hr (by omega)
      have h2 := hle xr_fin
      have hfin : (⟨r.1 - 1, by have := T₁.fst_le hr; omega⟩ : Fin (NuPath.eastCount ν)) =
          xr_fin := rfl
      rw [hfin, hry, hq_eq] at h1
      exact h1.trans h2
    have hy₀_ne_y₂ : y₀.val ≠ y₂ := by
      intro heq
      have hlt2 := T₂.leftmostCol_heightVec_lt xr_fin
      have hfin : (⟨T₂.heightVec xr_fin, Nat.lt_succ_of_le (T₂.heightVec_le xr_fin)⟩ :
          Fin (n + 1)) = y₀ := Fin.ext heq.symm
      rw [hfin] at hlt2; dsimp [xr_fin] at hlt2
      have hx₂_lt : T₂.leftmostCol y₀ < r.1 := by omega
      exact absurd hx₂_lt (not_lt_of_ge hxr_le_x₂)
    have hy₀_lt_y₂ : y₀.val < y₂ := lt_of_le_of_ne hy₀_le_y₂ hy₀_ne_y₂
    let y₂f : Fin (n + 1) := ⟨y₂, Nat.lt_succ_of_le (T₂.heightVec_le xr_fin)⟩
    let s : ℕ × ℕ := (T₁.leftmostCol y₂f, y₂)
    have hs : s ∈ T₁.nodes := T₁.leftmostCol_mem y₂f
    have hs_neq : s.1 ≠ q.1 := fun heq ↦
      absurd hlt (not_lt_of_ge (hp_min s hs heq (by dsimp [s]; rw [hq_eq]; exact hy₀_lt_y₂)))
    have hs_nlt : ¬ (s.1 < q.1) := by
      intro hslt
      have hincomp : NuIncompatible ν s p := by
        rw [nuIncompatible_iff_corners (T₁.mem_ferrersFinset hs) (T₁.mem_ferrersFinset hp)]
        refine ⟨Or.inl ⟨by omega, hlt⟩, ?_⟩
        rw [max_eq_right (by omega : s.1 ≤ p.1), min_eq_left hlt.le]
        have hqf := PaperLib.Combinatorics.mem_ferrersFinset.mp (T₁.mem_ferrersFinset hq)
        have hpq_fer := hqf.mono_up (by rw [hq_eq]; exact hy₀_lt_y₂.le) (T₂.heightVec_le xr_fin)
        simpa [hpx] using hpq_fer
      exact T₁.compatible hs hp hincomp
    have hs_nmid : ¬ (q.1 < s.1 ∧ s.1 ≤ r.1) := by
      rintro ⟨hqs, hsr⟩
      have hincomp : NuIncompatible ν q s := by
        rw [nuIncompatible_iff_corners (T₁.mem_ferrersFinset hq) (T₁.mem_ferrersFinset hs)]
        refine ⟨Or.inl ⟨hqs, by dsimp [s]; rw [hq_eq]; exact hy₀_lt_y₂⟩, ?_⟩
        rw [max_eq_right hqs.le, min_eq_left (by dsimp [s]; rw [hq_eq]; exact hy₀_lt_y₂.le)]
        have hrf := PaperLib.Combinatorics.mem_ferrersFinset.mp (T₁.mem_ferrersFinset hr)
        simpa [hry] using hrf.mono_left hsr
      exact T₁.compatible hq hs hincomp
    have hs_pos : 1 ≤ s.1 := by omega
    let xs : Fin (NuPath.eastCount ν) := ⟨s.1 - 1, by have := T₁.fst_le hs; omega⟩
    have hxs_gt : xr_fin < xs := Fin.lt_def.mpr (by dsimp [xr_fin, xs]; omega)
    have hs_lt_T₂ : y₂ < T₂.heightVec xs :=
      (T₁.snd_lt_heightVec_of_eq_leftmostCol hs hs_pos rfl).trans_le (hle xs)
    have hfer_s : IsFerrersPoint ν (xs.val + 1, T₂.heightVec xr_fin) := by
      have hsf := PaperLib.Combinatorics.mem_ferrersFinset.mp (T₁.mem_ferrersFinset hs)
      have hseq : (xs.val + 1, T₂.heightVec xr_fin) = s := by
        ext
        · dsimp [xs]; omega
        · rfl
      exact hseq ▸ hsf
    exact absurd (T₂.isTreeHeightVec.2 xr_fin xs hxs_gt hfer_s) (not_le_of_gt hs_lt_T₂)
  · rw [hrot_hv.1 x hxr]
    exact hle x

/-- If `T₁.heightVec ≤ T₂.heightVec` and `T₁ ≠ T₂`, then there exists a single rotation step
`RotationStep T₁ T'` preserving `T'.heightVec ≤ T₂.heightVec`. -/
theorem exists_rotationStep_of_heightVec_lt {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {T₁ T₂ : NuTree ν} (hle : T₁.heightVec ≤ T₂.heightVec) (hne : T₁ ≠ T₂) :
    ∃ T' : NuTree ν, RotationStep T₁ T' ∧ T'.heightVec ≤ T₂.heightVec := by
  obtain ⟨y₀, hy₀_lt, hy₀_lt_n, hx₂_mem_T₁⟩ :=
    exists_min_lt_leftmostCol_of_heightVec_lt hle hne
  let q : ℕ × ℕ := (T₁.leftmostCol y₀, y₀.val)
  have hq : q ∈ T₁.nodes := T₁.leftmostCol_mem y₀
  let rset := T₁.nodes.filter fun u ↦ u.2 = q.2 ∧ q.1 < u.1
  have hrset_ne : rset.Nonempty :=
    ⟨(T₂.leftmostCol y₀, y₀.val), mem_filter.mpr ⟨hx₂_mem_T₁, rfl, hy₀_lt⟩⟩
  let xr := (rset.image Prod.fst).min' (hrset_ne.image Prod.fst)
  have hxr_mem : xr ∈ rset.image Prod.fst := Finset.min'_mem _ (hrset_ne.image Prod.fst)
  let r : ℕ × ℕ := (xr, q.2)
  have hr : r ∈ T₁.nodes := by
    rcases mem_image.mp hxr_mem with ⟨u, hu, hux⟩
    rw [mem_filter] at hu
    exact (Prod.ext hux hu.2.1 : u = r) ▸ hu.1
  have hrx : q.1 < r.1 := by
    rcases mem_image.mp hxr_mem with ⟨u, hu, hux⟩
    rw [mem_filter] at hu
    dsimp [r]; rw [← hux]; exact hu.2.2
  have hxr_le_x₂ : r.1 ≤ T₂.leftmostCol y₀ :=
    Finset.min'_le _ (T₂.leftmostCol y₀)
      (mem_image.mpr ⟨(T₂.leftmostCol y₀, y₀.val), mem_filter.mpr ⟨hx₂_mem_T₁, rfl, hy₀_lt⟩, rfl⟩)
  have hr_min : ∀ u ∈ T₁.nodes, u.2 = q.2 → q.1 < u.1 → r.1 ≤ u.1 := fun u hu huy hux ↦
    Finset.min'_le _ u.1 (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, huy, hux⟩, rfl⟩)
  let pset := T₁.nodes.filter fun u ↦ u.1 = q.1 ∧ q.2 < u.2
  have hpset_ne : pset.Nonempty := by
    rcases Nat.eq_zero_or_pos q.1 with hq0 | hqpos
    · refine ⟨(0, n), mem_filter.mpr ⟨T₁.topLeft_mem, hq0.symm, hy₀_lt_n⟩⟩
    · let hqx : Fin (NuPath.eastCount ν) := ⟨q.1 - 1, by have := T₁.fst_le hq; omega⟩
      have hqy : q.2 < T₁.heightVec hqx := T₁.snd_lt_heightVec_of_eq_leftmostCol hq hqpos rfl
      refine ⟨(q.1, T₁.heightVec hqx), mem_filter.mpr ⟨?_, rfl, hqy⟩⟩
      simpa [hqx, show q.1 - 1 + 1 = q.1 by omega] using T₁.heightVec_mem hqx
  let y₁ := (pset.image Prod.snd).min' (hpset_ne.image Prod.snd)
  have hy₁_mem : y₁ ∈ pset.image Prod.snd := Finset.min'_mem _ (hpset_ne.image Prod.snd)
  let p : ℕ × ℕ := (q.1, y₁)
  have hp : p ∈ T₁.nodes := by
    rcases mem_image.mp hy₁_mem with ⟨u, hu, huy⟩
    rw [mem_filter] at hu
    exact (Prod.ext hu.2.1 huy : u = p) ▸ hu.1
  have hpy : q.2 < p.2 := by
    rcases mem_image.mp hy₁_mem with ⟨u, hu, huy⟩
    rw [mem_filter] at hu
    dsimp [p]; rw [← huy]; exact hu.2.2
  have hp_min : ∀ u ∈ T₁.nodes, u.1 = q.1 → q.2 < u.2 → p.2 ≤ u.2 := fun u hu hux huy ↦
    Finset.min'_le _ u.2 (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, hux, huy⟩, rfl⟩)
  have hrect : T₁.nodes ∩ rectFinset p r ⊆ {p, q, r} :=
    empty_rect_of_min_neighbors T₁ hq hr rfl hpy rfl hrx hp_min hr_min
  exact ⟨T₁.rotateNW hp hq hr rfl hpy rfl hrx hrect,
    T₁.rotationStep_rotateNW hp hq hr rfl hpy rfl hrx hrect,
    heightVec_rotateNW_le_of_min_row hle hp hq hr rfl rfl hpy rfl hrx hxr_le_x₂ hp_min hrect⟩

/-- The rotation order `NuTree.TamariLE T₁ T₂` holds if and only if
`T₁.heightVec ≤ T₂.heightVec`. -/
theorem tamariLE_iff_heightVec_le {n : ℕ} {ν : Fin (n + 1) → ℕ} (T₁ T₂ : NuTree ν) :
    TamariLE T₁ T₂ ↔ T₁.heightVec ≤ T₂.heightVec := by
  constructor
  · exact heightVec_le_of_tamariLE
  · intro hle
    have hrec : ∀ k : ℕ, ∀ A : NuTree ν, A.heightVec ≤ T₂.heightVec →
        (∑ x : Fin (NuPath.eastCount ν), (T₂.heightVec x - A.heightVec x)) = k →
        TamariLE A T₂ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro A hAle hsum
        by_cases heq : A = T₂
        · subst heq; exact tamariLE_refl _
        · obtain ⟨A', hstep, hA'le⟩ := exists_rotationStep_of_heightVec_lt hAle heq
          have hAA'_le : A.heightVec ≤ A'.heightVec := heightVec_le_of_rotationStep hstep
          have hAA'_ne : A ≠ A' := fun h ↦ by
            have hlt := hstep.sum_coords_lt
            rw [h] at hlt
            exact lt_irrefl _ hlt
          have hAA'_hv_ne : A.heightVec ≠ A'.heightVec :=
            fun h ↦ hAA'_ne (heightVec_injective h)
          obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin (NuPath.eastCount ν), A.heightVec x₀ < A'.heightVec x₀ := by
            by_contra hnone; push Not at hnone
            exact hAA'_hv_ne (funext fun x ↦ le_antisymm (hAA'_le x) (hnone x))
          have hsum_lt :
              (∑ x : Fin (NuPath.eastCount ν), (T₂.heightVec x - A'.heightVec x)) < k := by
            rw [← hsum]
            refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, mem_univ _, ?_⟩
            · exact Nat.sub_le_sub_left (hAA'_le x) (T₂.heightVec x)
            · exact Nat.sub_lt_sub_left (hx₀.trans_le (hA'le x₀)) hx₀
          exact tamariLE_trans (Relation.ReflTransGen.single hstep)
            (ih _ hsum_lt A' hA'le rfl)
    exact hrec _ T₁ hle rfl

end NuTree

end OrderChar

/-! ### Minimal/Maximal Trees and Bounded Lattice Structure -/

section LatticeStruct

/-- Rows `y ≤ n` containing column `x.1 + 1` inside the Ferrers diagram `F_ν`. -/
@[expose] def botHeightFilter {n : ℕ} (ν : Fin (n + 1) → ℕ) (x : Fin (NuPath.eastCount ν)) :
    Finset ℕ :=
  (Finset.Icc 0 n).filter fun y ↦ x.val + 1 ≤ TauCeti.prefixSum (y + 1) ν

/-- Definitional expansion of `botHeightFilter`. -/
theorem botHeightFilter_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (x : Fin (NuPath.eastCount ν)) :
    botHeightFilter ν x =
      (Finset.Icc 0 n).filter fun y ↦ x.val + 1 ≤ TauCeti.prefixSum (y + 1) ν := rfl

/-- The top row `n` always belongs to `botHeightFilter ν x`. -/
theorem last_mem_botHeightFilter {n : ℕ} (ν : Fin (n + 1) → ℕ) (x : Fin (NuPath.eastCount ν)) :
    n ∈ botHeightFilter ν x := by
  rw [botHeightFilter_def, mem_filter]
  refine ⟨mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, ?_⟩
  rw [TauCeti.prefixSum_of_le le_rfl ν, ← NuPath.eastCount_def]
  exact x.isLt

/-- Height vector of the minimal $\nu$-tree, placing each non-leftmost node at the lowest row of
`F_ν` in its column. -/
@[expose] def botHeightVec {n : ℕ} (ν : Fin (n + 1) → ℕ) (x : Fin (NuPath.eastCount ν)) : ℕ :=
  (botHeightFilter ν x).min' ⟨n, last_mem_botHeightFilter ν x⟩

/-- Definitional expansion of `botHeightVec`. -/
theorem botHeightVec_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (x : Fin (NuPath.eastCount ν)) :
    botHeightVec ν x = (botHeightFilter ν x).min' ⟨n, last_mem_botHeightFilter ν x⟩ := rfl

/-- Every point `(x.1 + 1, botHeightVec ν x)` lies in the Ferrers diagram `F_ν`. -/
theorem isFerrersPoint_botHeightVec {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (x : Fin (NuPath.eastCount ν)) :
    IsFerrersPoint ν (x.val + 1, botHeightVec ν x) := by
  have hmem := Finset.min'_mem (botHeightFilter ν x) ⟨n, last_mem_botHeightFilter ν x⟩
  rw [← botHeightVec_def, botHeightFilter_def, mem_filter, mem_Icc] at hmem
  exact (isFerrersPoint_iff _ _).mpr ⟨hmem.1.2, hmem.2⟩

/-- Any row `y` with `(x.1 + 1, y) ∈ F_ν` satisfies `botHeightVec ν x ≤ y`. -/
theorem botHeightVec_le_of_isFerrersPoint {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {x : Fin (NuPath.eastCount ν)} {y : ℕ} (hy : IsFerrersPoint ν (x.val + 1, y)) :
    botHeightVec ν x ≤ y := by
  rw [botHeightVec_def]
  exact Finset.min'_le (botHeightFilter ν x) y
    (by rw [botHeightFilter_def, mem_filter]; exact ⟨mem_Icc.mpr ⟨Nat.zero_le _, hy.1⟩, hy.2⟩)

/-- `botHeightVec ν` is a valid height vector. -/
theorem isTreeHeightVec_botHeightVec {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    IsTreeHeightVec ν (botHeightVec ν) :=
  ⟨isFerrersPoint_botHeightVec ν, fun _ _ _ hfer ↦ botHeightVec_le_of_isFerrersPoint hfer⟩

namespace NuTree

/-- The minimal $\nu$-tree `botTree ν` in the rotation order. -/
@[expose] def botTree {n : ℕ} (ν : Fin (n + 1) → ℕ) : NuTree ν :=
  ofHeightVec (botHeightVec ν) (isTreeHeightVec_botHeightVec ν)

/-- Height vector of `NuTree.botTree ν` equals `botHeightVec ν`. -/
@[simp, grind =] theorem heightVec_botTree {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (botTree ν).heightVec = botHeightVec ν :=
  heightVec_ofHeightVec (botHeightVec ν) (isTreeHeightVec_botHeightVec ν)

/-- `NuTree.botTree ν` has the smallest height vector among all $\nu$-trees. -/
theorem heightVec_botTree_le {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) :
    (botTree ν).heightVec ≤ T.heightVec := by
  rw [heightVec_botTree]
  exact fun x ↦ botHeightVec_le_of_isFerrersPoint (T.isTreeHeightVec.1 x)

/-- Height vector of `NuTree.topTree ν` is constantly `n`. -/
@[simp, grind =] theorem heightVec_topTree {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (x : Fin (NuPath.eastCount ν)) :
    (topTree ν).heightVec x = n := by
  rw [heightVec_eq_iff]
  exact ⟨(mem_topTree_iff ν (x.val + 1, n)).mpr (Or.inr ⟨rfl, x.isLt⟩),
    (0, n), (topTree ν).topLeft_mem, rfl, Nat.succ_pos _⟩

/-- Every `NuTree ν` has height vector at most `(NuTree.topTree ν).heightVec`. -/
theorem heightVec_le_topTree {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) :
    T.heightVec ≤ (topTree ν).heightVec := by
  intro x
  rw [heightVec_topTree]
  exact T.heightVec_le x

end NuTree

namespace NuTreeTamari

/-- Computable `DecidableLE` on `NuTreeTamari ν` via componentwise comparison of height vectors. -/
instance instDecidableLE {n : ℕ} (ν : Fin (n + 1) → ℕ) : DecidableLE (NuTreeTamari ν) :=
  fun x y ↦ decidable_of_iff (x.tree.heightVec ≤ y.tree.heightVec)
    (by rw [NuTreeTamari.le_iff, NuTree.tamariLE_iff_heightVec_le])

/-- Computable `DecidableLT` on `NuTreeTamari ν`. -/
instance instDecidableLT {n : ℕ} (ν : Fin (n + 1) → ℕ) : DecidableLT (NuTreeTamari ν) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Computable `LocallyFiniteOrder` on `NuTreeTamari ν`. -/
instance instLocallyFiniteOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    LocallyFiniteOrder (NuTreeTamari ν) :=
  LocallyFiniteOrder.ofIcc' (NuTreeTamari ν)
    (fun a b ↦ Finset.univ.filter fun x ↦ a ≤ x ∧ x ≤ b)
    (fun a b x ↦ by simp only [mem_filter, mem_univ, true_and])

/-- Meet-semilattice structure on `NuTreeTamari ν` via pointwise minimum of height vectors. -/
instance instSemilatticeInf {n : ℕ} (ν : Fin (n + 1) → ℕ) : SemilatticeInf (NuTreeTamari ν) where
  inf x y :=
    ⟨NuTree.ofHeightVec (fun i ↦ min (x.tree.heightVec i) (y.tree.heightVec i))
      (x.tree.isTreeHeightVec.inf y.tree.isTreeHeightVec)⟩
  inf_le_left x y := by
    rw [NuTreeTamari.le_iff, NuTree.tamariLE_iff_heightVec_le, NuTree.heightVec_ofHeightVec]
    exact fun i ↦ min_le_left _ _
  inf_le_right x y := by
    rw [NuTreeTamari.le_iff, NuTree.tamariLE_iff_heightVec_le, NuTree.heightVec_ofHeightVec]
    exact fun i ↦ min_le_right _ _
  le_inf x y z hxy hxz := by
    rw [NuTreeTamari.le_iff, NuTree.tamariLE_iff_heightVec_le] at hxy hxz ⊢
    rw [NuTree.heightVec_ofHeightVec]
    exact fun i ↦ le_min (hxy i) (hxz i)

/-- Underlying $\nu$-tree of `x ⊓ y` in `NuTreeTamari ν`. -/
@[simp, grind =] theorem tree_inf {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuTreeTamari ν) :
    (x ⊓ y).tree =
      NuTree.ofHeightVec (fun i ↦ min (x.tree.heightVec i) (y.tree.heightVec i))
        (x.tree.isTreeHeightVec.inf y.tree.isTreeHeightVec) := rfl

/-- Height vector of `x ⊓ y` in `NuTreeTamari ν` is the pointwise minimum. -/
theorem heightVec_inf {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuTreeTamari ν) :
    (x ⊓ y).tree.heightVec = fun i ↦ min (x.tree.heightVec i) (y.tree.heightVec i) := by
  rw [tree_inf, NuTree.heightVec_ofHeightVec]

/-- Bounded order structure on `NuTreeTamari ν` with `⊥ = ⟨NuTree.botTree ν⟩` and
`⊤ = ⟨NuTree.topTree ν⟩`. -/
instance instBoundedOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) : BoundedOrder (NuTreeTamari ν) where
  bot := ⟨NuTree.botTree ν⟩
  bot_le x := by
    rw [NuTreeTamari.le_iff, NuTree.tamariLE_iff_heightVec_le]
    exact NuTree.heightVec_botTree_le x.tree
  top := ⟨NuTree.topTree ν⟩
  le_top x := by
    rw [NuTreeTamari.le_iff, NuTree.tamariLE_iff_heightVec_le]
    exact NuTree.heightVec_le_topTree x.tree

/-- Underlying $\nu$-tree of `⊥ : NuTreeTamari ν` is `NuTree.botTree ν`. -/
@[simp, grind =] theorem tree_bot {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (⊥ : NuTreeTamari ν).tree = NuTree.botTree ν := rfl

/-- Underlying $\nu$-tree of `⊤ : NuTreeTamari ν` is `NuTree.topTree ν`. -/
@[simp, grind =] theorem tree_top {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (⊤ : NuTreeTamari ν).tree = NuTree.topTree ν := rfl

/-- Lattice structure on `NuTreeTamari ν`, computing joins as meets of all common upper bounds. -/
instance instLattice {n : ℕ} (ν : Fin (n + 1) → ℕ) : Lattice (NuTreeTamari ν) where
  __ := instSemilatticeInf ν
  sup x y := (Finset.univ.filter fun z : NuTreeTamari ν ↦ x ≤ z ∧ y ≤ z).inf id
  le_sup_left _ _ := Finset.le_inf fun _ hz ↦ (mem_filter.mp hz).2.1
  le_sup_right _ _ := Finset.le_inf fun _ hz ↦ (mem_filter.mp hz).2.2
  sup_le _ _ z hxz hyz := Finset.inf_le (mem_filter.mpr ⟨mem_univ z, hxz, hyz⟩)

/-- Order isomorphism `NuTreeTamari ν ≃o { h // IsTreeHeightVec ν h }` under the componentwise
order on height vectors. -/
@[expose] def heightOrderIso {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    NuTreeTamari ν ≃o { h : Fin (NuPath.eastCount ν) → ℕ // IsTreeHeightVec ν h } where
  toFun x := ⟨x.tree.heightVec, x.tree.isTreeHeightVec⟩
  invFun h := ⟨NuTree.ofHeightVec h.val h.property⟩
  left_inv x := NuTreeTamari.ext x.tree.ofHeightVec_heightVec
  right_inv h := Subtype.ext (NuTree.heightVec_ofHeightVec h.val h.property)
  map_rel_iff' {x y} := (NuTree.tamariLE_iff_heightVec_le x.tree y.tree).symm

/-- Evaluation of `NuTreeTamari.heightOrderIso`. -/
@[simp, grind =] theorem heightOrderIso_apply {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (x : NuTreeTamari ν) :
    (heightOrderIso ν x).val = x.tree.heightVec := rfl

/-- Evaluation of `(NuTreeTamari.heightOrderIso ν).symm`. -/
@[simp, grind =] theorem heightOrderIso_symm_apply {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (h : { h : Fin (NuPath.eastCount ν) → ℕ // IsTreeHeightVec ν h }) :
    (heightOrderIso ν).symm h = ⟨NuTree.ofHeightVec h.val h.property⟩ := rfl

end NuTreeTamari

end LatticeStruct

/-! ### Benchmark Witnesses on $\nu = ENEEN = (1, 2, 0)$ -/

section Benchmarks

private lemma prefixSum_eneen_1 : TauCeti.prefixSum 1 ![1, 2, 0] = 1 := by
  rw [TauCeti.prefixSum_def]; decide

private lemma prefixSum_eneen_2 : TauCeti.prefixSum 2 ![1, 2, 0] = 3 := by
  rw [TauCeti.prefixSum_def]; decide

private lemma prefixSum_eneen_3 : TauCeti.prefixSum 3 ![1, 2, 0] = 3 := by
  rw [TauCeti.prefixSum_def]; decide

private lemma eastCount_eneen : NuPath.eastCount ![1, 2, 0] = 3 := by
  rw [NuPath.eastCount_def]; decide

private lemma fin_eastCount_eneen_cases (i : Fin (NuPath.eastCount ![1, 2, 0])) :
    i = ⟨0, by rw [eastCount_eneen]; decide⟩ ∨
      i = ⟨1, by rw [eastCount_eneen]; decide⟩ ∨
      i = ⟨2, by rw [eastCount_eneen]; decide⟩ := by
  have hi : i.val < 3 := lt_of_lt_of_eq i.isLt eastCount_eneen
  have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Or.inl (Fin.ext h1))
  · exact Or.inr (Or.inr (Fin.ext h2))

private lemma botHeightVec_eneen_pos (i : Fin (NuPath.eastCount ![1, 2, 0]))
    (hi : 1 ≤ i.val) : botHeightVec ![1, 2, 0] i = 1 := by
  have hle : botHeightVec ![1, 2, 0] i ≤ 1 := by
    refine botHeightVec_le_of_isFerrersPoint ?_
    rw [isFerrersPoint_iff, prefixSum_eneen_2]
    have : i.val < 3 := lt_of_lt_of_eq i.isLt eastCount_eneen
    omega
  have hfer := isFerrersPoint_botHeightVec ![1, 2, 0] i
  rw [isFerrersPoint_iff] at hfer
  by_contra hne
  have hz : botHeightVec ![1, 2, 0] i = 0 := by omega
  rw [hz, prefixSum_eneen_1] at hfer
  omega

private lemma botHeightVec_eneen_eq (i : Fin (NuPath.eastCount ![1, 2, 0])) :
    botHeightVec ![1, 2, 0] i = if i.val = 0 then 0 else 1 := by
  rcases fin_eastCount_eneen_cases i with rfl | rfl | rfl
  · have hle : botHeightVec ![1, 2, 0] ⟨0, by rw [eastCount_eneen]; decide⟩ ≤ 0 :=
      botHeightVec_le_of_isFerrersPoint (by rw [isFerrersPoint_iff, prefixSum_eneen_1]; decide)
    simpa using Nat.le_zero.mp hle
  · simpa using botHeightVec_eneen_pos ⟨1, by rw [eastCount_eneen]; decide⟩ (by decide)
  · simpa using botHeightVec_eneen_pos ⟨2, by rw [eastCount_eneen]; decide⟩ (by decide)

private lemma isTreeHeightVec_eneen_check (h : Fin (NuPath.eastCount ![1, 2, 0]) → ℕ)
    (v0 v1 v2 : ℕ)
    (hv0 : h ⟨0, by rw [eastCount_eneen]; decide⟩ = v0)
    (hv1 : h ⟨1, by rw [eastCount_eneen]; decide⟩ = v1)
    (hv2 : h ⟨2, by rw [eastCount_eneen]; decide⟩ = v2)
    (h0 : v0 ≤ 2) (h1a : 1 ≤ v1) (h1b : v1 ≤ 2) (h2a : 1 ≤ v2) (h2b : v2 ≤ 2)
    (hc1 : v0 = 1 → v1 ≤ 1 ∧ v2 ≤ 1) (hc2 : v1 = 1 → v2 ≤ 1) :
    IsTreeHeightVec ![1, 2, 0] h := by
  rw [isTreeHeightVec_iff]
  constructor
  · intro x
    rw [isFerrersPoint_iff]
    rcases fin_eastCount_eneen_cases x with rfl | rfl | rfl
    · rw [hv0]
      rcases Nat.eq_zero_or_pos v0 with hzero | hpos
      · rw [hzero, prefixSum_eneen_1]; decide
      · refine ⟨h0, ?_⟩
        have hv12 : v0 = 1 ∨ v0 = 2 := by omega
        rcases hv12 with h_one | h_two
        · rw [h_one, prefixSum_eneen_2]; decide
        · rw [h_two, prefixSum_eneen_3]; decide
    · rw [hv1]
      have hv12 : v1 = 1 ∨ v1 = 2 := by omega
      rcases hv12 with h_one | h_two
      · rw [h_one, prefixSum_eneen_2]; decide
      · rw [h_two, prefixSum_eneen_3]; decide
    · rw [hv2]
      have hv12 : v2 = 1 ∨ v2 = 2 := by omega
      rcases hv12 with h_one | h_two
      · rw [h_one, prefixSum_eneen_2]; decide
      · rw [h_two, prefixSum_eneen_3]; decide
  · intro x₁ x₂ hx hfer
    rw [isFerrersPoint_iff] at hfer
    have hcases : (x₁.val = 0 ∧ x₂.val = 1) ∨ (x₁.val = 0 ∧ x₂.val = 2) ∨ (x₁.val = 1 ∧
        x₂.val = 2) := by
      have hx₁ : x₁.val < 3 := lt_of_lt_of_eq x₁.isLt eastCount_eneen
      have hx₂ : x₂.val < 3 := lt_of_lt_of_eq x₂.isLt eastCount_eneen
      omega
    rcases hcases with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have ex1 : x₁ = ⟨0, by rw [eastCount_eneen]; decide⟩ := Fin.ext hx1
      have ex2 : x₂ = ⟨1, by rw [eastCount_eneen]; decide⟩ := Fin.ext hx2
      subst ex1; subst ex2
      rw [hv0] at hfer
      rw [hv0, hv1]
      have hnz : v0 ≠ 0 := by
        intro hzero
        rw [hzero, prefixSum_eneen_1] at hfer
        dsimp only at hfer; omega
      have hv01 : v0 = 1 ∨ v0 = 2 := by omega
      rcases hv01 with h_one | h_two
      · rw [h_one]; exact (hc1 h_one).1
      · omega
    · have ex1 : x₁ = ⟨0, by rw [eastCount_eneen]; decide⟩ := Fin.ext hx1
      have ex2 : x₂ = ⟨2, by rw [eastCount_eneen]; decide⟩ := Fin.ext hx2
      subst ex1; subst ex2
      rw [hv0] at hfer
      rw [hv0, hv2]
      have hnz : v0 ≠ 0 := by
        intro hzero
        rw [hzero, prefixSum_eneen_1] at hfer
        dsimp only at hfer; omega
      have hv01 : v0 = 1 ∨ v0 = 2 := by omega
      rcases hv01 with h_one | h_two
      · rw [h_one]; exact (hc1 h_one).2
      · omega
    · have ex1 : x₁ = ⟨1, by rw [eastCount_eneen]; decide⟩ := Fin.ext hx1
      have ex2 : x₂ = ⟨2, by rw [eastCount_eneen]; decide⟩ := Fin.ext hx2
      subst ex1; subst ex2
      rw [hv1, hv2]
      have hv11 : v1 = 1 ∨ v1 = 2 := by omega
      rcases hv11 with h_one | h_two
      · rw [h_one]; exact hc2 h_one
      · omega

/-- Positive benchmark on `ν = ![1, 2, 0]` (`ENEEN`): the bottom and top trees have height vectors
`(0, 1, 1)` and `(2, 2, 2)`, respectively. -/
theorem bot_top_heightVec_eneen_benchmark :
    (⊥ : NuTreeTamari ![1, 2, 0]).tree.heightVec =
      (fun i : Fin (NuPath.eastCount ![1, 2, 0]) ↦ if i.val = 0 then 0 else 1) ∧
    (⊤ : NuTreeTamari ![1, 2, 0]).tree.heightVec =
      (fun _ : Fin (NuPath.eastCount ![1, 2, 0]) ↦ 2) := by
  constructor
  · funext i
    rw [NuTreeTamari.tree_bot, NuTree.heightVec_botTree, botHeightVec_eneen_eq]
  · funext i
    rw [NuTreeTamari.tree_top, NuTree.heightVec_topTree]

/-- Negative benchmark on `ν = ![1, 2, 0]`: `(0, 1, 2)` fails `IsTreeHeightVec` because `(3, 1)`
lies in `F_ν` while `h 2 = 2 > 1 = h 1`, and `(0, 0, 1)` fails because `(2, 0) ∉ F_ν`. -/
private theorem isTreeHeightVec_eneen_negative_witness :
    ¬ IsTreeHeightVec ![1, 2, 0] (fun i : Fin (NuPath.eastCount ![1, 2, 0]) ↦ i.val) ∧
      ¬ IsTreeHeightVec ![1, 2, 0]
        (fun i : Fin (NuPath.eastCount ![1, 2, 0]) ↦ if i.val = 2 then 1 else 0) := by
  constructor
  · intro hh
    let x₁ : Fin (NuPath.eastCount ![1, 2, 0]) := ⟨1, by rw [eastCount_eneen]; decide⟩
    let x₂ : Fin (NuPath.eastCount ![1, 2, 0]) := ⟨2, by rw [eastCount_eneen]; decide⟩
    have hfer : IsFerrersPoint ![1, 2, 0] (x₂.val + 1, x₁.val) := by
      rw [isFerrersPoint_iff, prefixSum_eneen_2]; decide
    have hle := hh.2 x₁ x₂ (by decide) hfer
    dsimp [x₁, x₂] at hle
    omega
  · intro hh
    let x₁ : Fin (NuPath.eastCount ![1, 2, 0]) := ⟨1, by rw [eastCount_eneen]; decide⟩
    have hfer := hh.1 x₁
    rw [isFerrersPoint_iff] at hfer
    dsimp [x₁] at hfer
    rw [prefixSum_eneen_1] at hfer
    omega

/-- Positive lattice meet/join benchmark on `ν = ![1, 2, 0]`: `(0, 2, 1)` and `(2, 1, 1)`
satisfy `IsTreeHeightVec`, their meet is `⊥`, and their join has height vector `(2, 2, 1)`. -/
private theorem lattice_eneen_positive_witness :
    let hA : Fin (NuPath.eastCount ![1, 2, 0]) → ℕ :=
      fun i ↦ if i.val = 0 then 0 else if i.val = 1 then 2 else 1
    let hB : Fin (NuPath.eastCount ![1, 2, 0]) → ℕ :=
      fun i ↦ if i.val = 0 then 2 else 1
    ∃ (hhA : IsTreeHeightVec ![1, 2, 0] hA) (hhB : IsTreeHeightVec ![1, 2, 0] hB),
      let A : NuTreeTamari ![1, 2, 0] := ⟨NuTree.ofHeightVec hA hhA⟩
      let B : NuTreeTamari ![1, 2, 0] := ⟨NuTree.ofHeightVec hB hhB⟩
      (A ⊓ B) = ⊥ ∧
        (A ⊔ B).tree.heightVec =
          fun i ↦ if i.val = 2 then 1 else 2 := by
  intro hA hB
  have hhA : IsTreeHeightVec ![1, 2, 0] hA :=
    isTreeHeightVec_eneen_check hA 0 2 1 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hhB : IsTreeHeightVec ![1, 2, 0] hB :=
    isTreeHeightVec_eneen_check hB 2 1 1 rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  let A : NuTreeTamari ![1, 2, 0] := ⟨NuTree.ofHeightVec hA hhA⟩
  let B : NuTreeTamari ![1, 2, 0] := ⟨NuTree.ofHeightVec hB hhB⟩
  refine ⟨hhA, hhB, ?_, ?_⟩
  · apply NuTreeTamari.ext
    apply NuTree.heightVec_injective
    funext i
    rw [NuTreeTamari.heightVec_inf, NuTreeTamari.tree_bot, NuTree.heightVec_botTree,
      botHeightVec_eneen_eq, NuTree.heightVec_ofHeightVec, NuTree.heightVec_ofHeightVec]
    rcases fin_eastCount_eneen_cases i with rfl | rfl | rfl <;> simp [hA, hB]
  · let hJ : Fin (NuPath.eastCount ![1, 2, 0]) → ℕ :=
      fun i ↦ if i.val = 2 then 1 else 2
    have hhJ : IsTreeHeightVec ![1, 2, 0] hJ :=
      isTreeHeightVec_eneen_check hJ 2 2 1 rfl rfl rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    let J : NuTreeTamari ![1, 2, 0] := ⟨NuTree.ofHeightVec hJ hhJ⟩
    have hAJ : A ≤ J := by
      rw [NuTreeTamari.le_iff, NuTree.tamariLE_iff_heightVec_le,
        NuTree.heightVec_ofHeightVec, NuTree.heightVec_ofHeightVec]
      intro i
      rcases fin_eastCount_eneen_cases i with rfl | rfl | rfl <;> simp [hA, hJ]
    have hBJ : B ≤ J := by
      rw [NuTreeTamari.le_iff, NuTree.tamariLE_iff_heightVec_le,
        NuTree.heightVec_ofHeightVec, NuTree.heightVec_ofHeightVec]
      intro i
      rcases fin_eastCount_eneen_cases i with rfl | rfl | rfl <;> simp [hB, hJ]
    have hsup_le : A ⊔ B ≤ J := sup_le hAJ hBJ
    have hle_sup : J ≤ A ⊔ B := by
      rw [NuTreeTamari.le_iff, NuTree.tamariLE_iff_heightVec_le, NuTree.heightVec_ofHeightVec]
      have h1 : A.tree.heightVec ≤ (A ⊔ B).tree.heightVec :=
        (NuTree.tamariLE_iff_heightVec_le _ _).mp (le_sup_left (a := A) (b := B))
      have h2 : B.tree.heightVec ≤ (A ⊔ B).tree.heightVec :=
        (NuTree.tamariLE_iff_heightVec_le _ _).mp (le_sup_right (a := A) (b := B))
      rw [NuTree.heightVec_ofHeightVec] at h1 h2
      intro i
      rcases fin_eastCount_eneen_cases i with rfl | rfl | rfl
      · exact h2 ⟨0, by rw [eastCount_eneen]; decide⟩
      · exact h1 ⟨1, by rw [eastCount_eneen]; decide⟩
      · exact h1 ⟨2, by rw [eastCount_eneen]; decide⟩
    have hEq : A ⊔ B = J := le_antisymm hsup_le hle_sup
    rw [hEq, NuTree.heightVec_ofHeightVec]

end Benchmarks

end PaperLib.Combinatorics
