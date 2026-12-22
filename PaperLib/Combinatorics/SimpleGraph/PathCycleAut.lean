module

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

import Mathlib.Data.Fintype.Perm

/-!
# Automorphism Groups of Finite Path, Cycle, and Star Graphs

Complete classification of the full graph automorphism groups `G.Aut` (`G ≃g G`) and vertex
fixed-point loci for three fundamental families of simple graphs:

1. **Finite path graphs (`SimpleGraph.pathGraph n`)**:
   - For `n ≤ 1`, `(pathGraph n).Aut` is a subsingleton of cardinality `1`.
   - Every automorphism of `pathGraph n` is either the identity `Iso.refl` or the reversal
     `TauCeti.pathGraphRevIso n`; hence `(pathGraph n).Aut` is commutative for every `n : ℕ`.
   - For `2 ≤ n`, `SimpleGraph.pathGraphAutMulEquiv` establishes the canonical multiplicative
     isomorphism `Multiplicative (ZMod 2) ≃* (pathGraph n).Aut`, giving
     `Nat.card (pathGraph n).Aut = 2`, together with parity characterizations of the fixed points
     of `TauCeti.pathGraphRevIso n`.
2. **Finite cycle graphs (`SimpleGraph.cycleGraph n` for `3 ≤ n`)**:
   - `SimpleGraph.dihedralToCycleGraphAut` and `SimpleGraph.dihedralCycleGraphAutMulEquiv` realize
     the canonical isomorphism `DihedralGroup n ≃* (cycleGraph n).Aut`, where in `ZMod n`
     coordinates `DihedralGroup.r a` acts by `x ↦ x - a` and `DihedralGroup.sr a` acts by
     `x ↦ a - x`, giving `Nat.card (cycleGraph n).Aut = 2 * n` and exact fixed-point criteria for
     rotations and reflections.
3. **Star graphs (`SimpleGraph.starGraph r`)**:
   - Whenever `{v : V // v ≠ r}` is nontrivial (without finiteness or decidability hypotheses on
     `V`), `r` is the unique universal vertex of `starGraph r`, every automorphism fixes `r`, and
     `SimpleGraph.starGraphAutMulEquiv` gives `(starGraph r).Aut ≃* Equiv.Perm {v : V // v ≠ r}`.
   - Degenerate sharpness witnesses for `cycleGraph 2` (`|(cycleGraph 2).Aut| = 2 ≠ 4 = |D_2|`)
     and `starGraph (0 : Fin 2)` (`|(starGraph 0).Aut| = 2 ≠ 1 = |Perm {v : Fin 2 // v ≠ 0}|`).

## Main declarations

- Path graph automorphisms: `SimpleGraph.subsingleton_aut_pathGraph_of_le_one`,
  `SimpleGraph.natCard_aut_pathGraph_of_le_one`, `SimpleGraph.pathGraph_aut_eq_refl_or_rev`,
  `SimpleGraph.pathGraphRevIso_ne_refl`, `SimpleGraph.pathGraphRevIso_mul_self`,
  `SimpleGraph.aut_pathGraph_mul_comm`, `SimpleGraph.instIsMulCommutativeAutPathGraph`,
  `SimpleGraph.pathGraphAutMulEquiv`, `SimpleGraph.natCard_aut_pathGraph`,
  `SimpleGraph.pathGraphRevIso_apply_eq_self_iff`, `SimpleGraph.pathGraphRevIso_ne_self_of_even`,
  `SimpleGraph.pathGraphRevIso_eq_self_iff_of_odd`.
- Cycle graph automorphisms: `SimpleGraph.dihedralToCycleGraphAut`,
  `SimpleGraph.dihedralCycleGraphAutMulEquiv`, `SimpleGraph.natCard_aut_cycleGraph`,
  `SimpleGraph.dihedralCycleGraphAut_r_eq_self_iff`,
  `SimpleGraph.dihedralCycleGraphAut_r_ne_self_of_ne_zero`,
  `SimpleGraph.dihedralCycleGraphAut_sr_eq_self_iff`.
- Star graph automorphisms: `SimpleGraph.isUniversal_starGraph_iff`,
  `SimpleGraph.starGraph_aut_apply_center`, `SimpleGraph.starGraphAutMulEquiv`,
  `SimpleGraph.natCard_aut_starGraph`.
- Sharpness witnesses: `SimpleGraph.natCard_aut_cycleGraph_two`,
  `SimpleGraph.isEmpty_mulEquiv_dihedral_aut_cycleGraph_two`,
  `SimpleGraph.natCard_aut_starGraph_fin_two`, `SimpleGraph.natCard_perm_ne_zero_fin_two`,
  `SimpleGraph.isEmpty_mulEquiv_aut_starGraph_fin_two`.

## References

* Luc Ta, *Graph quandles: Generalized Cayley graphs of racks and right quasigroups*,
  arXiv:2506.04437 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Automorphism Group and Fixed Points of Finite Path Graphs -/

section PathGraphAut

/-- When `n ≤ 1`, the automorphism group `(pathGraph n).Aut` is a subsingleton. -/
theorem subsingleton_aut_pathGraph_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Subsingleton (pathGraph n).Aut :=
  ⟨fun _ _ ↦ RelIso.ext fun i ↦ Fin.ext (by have := i.isLt; omega)⟩

/-- When `n ≤ 1`, the automorphism group `(pathGraph n).Aut` has cardinality `1`. -/
theorem natCard_aut_pathGraph_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Nat.card (pathGraph n).Aut = 1 := by
  have : Subsingleton (pathGraph n).Aut := subsingleton_aut_pathGraph_of_le_one hn
  exact Nat.card_unique

private lemma pathGraph_subsingleton_neighbors_iff {n : ℕ} (v : Fin n) :
    (∀ x y : Fin n, (pathGraph n).Adj v x → (pathGraph n).Adj v y → x = y) ↔
      v.val = 0 ∨ v.val + 1 = n := by
  have hv := v.isLt
  refine ⟨fun h ↦ ?_, fun h x y hx hy ↦ ?_⟩
  · by_contra! hinterior
    have hx : (pathGraph n).Adj v ⟨v.val - 1, by omega⟩ := by
      rw [pathGraph_adj]; dsimp only; omega
    have hy : (pathGraph n).Adj v ⟨v.val + 1, by omega⟩ := by
      rw [pathGraph_adj]; dsimp only; omega
    have heq := congrArg Fin.val (h _ _ hx hy)
    dsimp only at heq
    omega
  · rw [pathGraph_adj] at hx hy
    ext
    omega

private lemma pathGraph_aut_val_eq_of_fix_zero {n : ℕ} (φ : (pathGraph n).Aut) (hn : 2 ≤ n)
    (h0 : (φ ⟨0, by omega⟩).val = 0) : ∀ k : ℕ, (hk : k < n) → (φ ⟨k, hk⟩).val = k
  | 0, _ => h0
  | 1, hk => by
    have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, hk⟩ := by
      rw [pathGraph_adj]; left; rfl
    have hmap := φ.map_adj_iff.mpr hadj
    rw [pathGraph_adj, h0] at hmap
    omega
  | k + 2, hk => by
    have ih0 : (φ ⟨k, by omega⟩).val = k := pathGraph_aut_val_eq_of_fix_zero φ hn h0 k (by omega)
    have ih1 : (φ ⟨k + 1, by omega⟩).val = k + 1 :=
      pathGraph_aut_val_eq_of_fix_zero φ hn h0 (k + 1) (by omega)
    have hadj : (pathGraph n).Adj ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩ := by
      rw [pathGraph_adj]; left; rfl
    have hmap := φ.map_adj_iff.mpr hadj
    rw [pathGraph_adj, ih1] at hmap
    rcases hmap with hnext | hprev
    · omega
    · exfalso
      have heq : φ ⟨k + 2, hk⟩ = φ ⟨k, by omega⟩ := Fin.ext (by omega)
      have hinj := congrArg Fin.val (φ.injective heq)
      simp only at hinj
      omega

private lemma pathGraph_aut_eq_refl_of_fix_zero {n : ℕ} (φ : (pathGraph n).Aut) (hn : 2 ≤ n)
    (h0 : (φ ⟨0, by omega⟩).val = 0) : φ = Iso.refl := by
  ext ⟨k, hk⟩
  exact pathGraph_aut_val_eq_of_fix_zero φ hn h0 k hk

/-- Every automorphism of the finite path graph `pathGraph n` is either the identity `Iso.refl`
or the path-reversal automorphism `TauCeti.pathGraphRevIso n`. -/
theorem pathGraph_aut_eq_refl_or_rev {n : ℕ} (φ : (pathGraph n).Aut) :
    φ = Iso.refl ∨ φ = TauCeti.pathGraphRevIso n := by
  by_cases hn : n ≤ 1
  · exact Or.inl ((subsingleton_aut_pathGraph_of_le_one hn).elim φ Iso.refl)
  · push Not at hn
    let z : Fin n := ⟨0, by omega⟩
    have hz_end : ∀ x y : Fin n, (pathGraph n).Adj (φ z) x → (pathGraph n).Adj (φ z) y → x = y := by
      intro x y hx hy
      have hx' : (pathGraph n).Adj z (φ.symm x) := by
        rw [← φ.map_adj_iff, RelIso.apply_symm_apply]; exact hx
      have hy' : (pathGraph n).Adj z (φ.symm y) := by
        rw [← φ.map_adj_iff, RelIso.apply_symm_apply]; exact hy
      have hsub := (pathGraph_subsingleton_neighbors_iff z).mpr (Or.inl rfl) _ _ hx' hy'
      exact φ.symm.injective hsub
    rcases (pathGraph_subsingleton_neighbors_iff (φ z)).mp hz_end with h0 | hlast
    · exact Or.inl (pathGraph_aut_eq_refl_of_fix_zero φ hn h0)
    · right
      let ψ : (pathGraph n).Aut := φ.trans (TauCeti.pathGraphRevIso n)
      have hψ0 : (ψ z).val = 0 := by
        change ((TauCeti.pathGraphRevIso n) (φ z)).val = 0
        rw [TauCeti.pathGraphRevIso_apply, Fin.val_rev]
        omega
      have hψ : ψ = Iso.refl := pathGraph_aut_eq_refl_of_fix_zero ψ hn hψ0
      refine RelIso.ext fun i ↦ ?_
      have hi : (ψ i).rev = (Iso.refl i).rev := congrArg Fin.rev (DFunLike.congr_fun hψ i)
      simpa [ψ, TauCeti.pathGraphRevIso_apply] using hi

/-- On at least two vertices, the reversal automorphism `TauCeti.pathGraphRevIso n` is distinct
from the identity automorphism `Iso.refl`. -/
theorem pathGraphRevIso_ne_refl {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.pathGraphRevIso n ≠ Iso.refl := by
  intro h
  have h0 := congrArg Fin.val (DFunLike.congr_fun h ⟨0, by omega⟩)
  simp only [TauCeti.pathGraphRevIso_apply, Fin.val_rev, RelIso.refl_apply] at h0
  omega

/-- Reversal `TauCeti.pathGraphRevIso n` is an involution in `(pathGraph n).Aut`. -/
theorem pathGraphRevIso_mul_self (n : ℕ) :
    (TauCeti.pathGraphRevIso n : (pathGraph n).Aut) * TauCeti.pathGraphRevIso n = 1 := by
  ext i
  simp [RelIso.mul_apply, RelIso.one_apply]

/-- Multiplication in `(pathGraph n).Aut` is commutative for every `n : ℕ`. -/
theorem aut_pathGraph_mul_comm {n : ℕ} (φ ψ : (pathGraph n).Aut) : φ * ψ = ψ * φ := by
  rcases pathGraph_aut_eq_refl_or_rev φ with rfl | rfl <;>
    rcases pathGraph_aut_eq_refl_or_rev ψ with rfl | rfl <;>
    simp [← RelIso.one_def]

/-- `(pathGraph n).Aut` is a commutative group for every `n : ℕ`. -/
theorem isMulCommutative_aut_pathGraph (n : ℕ) : IsMulCommutative (pathGraph n).Aut :=
  ⟨⟨fun φ ψ ↦ aut_pathGraph_mul_comm φ ψ⟩⟩

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma pathGraphRevIso_zero_val_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    (TauCeti.pathGraphRevIso n ⟨0, by omega⟩).val ≠ 0 := by
  rw [TauCeti.pathGraphRevIso_apply, Fin.val_rev]
  dsimp only
  omega

/-- For `2 ≤ n`, the canonical group isomorphism `Multiplicative (ZMod 2) ≃* (pathGraph n).Aut`
sending `1` (`Multiplicative.ofAdd 0`) to `1` (`Iso.refl`) and `Multiplicative.ofAdd 1` to
`TauCeti.pathGraphRevIso n`. -/
def pathGraphAutMulEquiv {n : ℕ} (hn : 2 ≤ n) :
    Multiplicative (ZMod 2) ≃* (pathGraph n).Aut where
  toFun x := if x.toAdd = 0 then 1 else TauCeti.pathGraphRevIso n
  invFun φ := if (φ ⟨0, by omega⟩).val = 0 then 1 else Multiplicative.ofAdd 1
  left_inv x := by
    rw [← ofAdd_toAdd x]
    rcases zmod_two_eq_zero_or_one x.toAdd with ha | ha
    · rw [ha]
      rfl
    · rw [ha]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hne := pathGraphRevIso_zero_val_ne_zero hn
      simp only [toAdd_ofAdd, h10, ↓reduceIte, hne]
  right_inv φ := by
    rcases pathGraph_aut_eq_refl_or_rev φ with rfl | rfl
    · rfl
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hne := pathGraphRevIso_zero_val_ne_zero hn
      simp only [hne, ↓reduceIte, toAdd_ofAdd, h10]
  map_mul' x y := by
    rw [← ofAdd_toAdd x, ← ofAdd_toAdd y]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod_two_eq_zero_or_one x.toAdd with ha | ha <;>
      rcases zmod_two_eq_zero_or_one y.toAdd with hb | hb <;>
      simp [ha, hb, ← ofAdd_add, h10, h11, pathGraphRevIso_mul_self]

/-- Definitional unfolding of `pathGraphAutMulEquiv`. -/
theorem pathGraphAutMulEquiv_def {n : ℕ} (hn : 2 ≤ n) (x : Multiplicative (ZMod 2)) :
    pathGraphAutMulEquiv hn x = if x.toAdd = 0 then 1 else TauCeti.pathGraphRevIso n := by
  rfl

/-- Evaluation of `pathGraphAutMulEquiv` on `Multiplicative.ofAdd a`. -/
@[simp, grind =]
theorem pathGraphAutMulEquiv_apply {n : ℕ} (hn : 2 ≤ n) (a : ZMod 2) :
    pathGraphAutMulEquiv hn (Multiplicative.ofAdd a) =
      if a = 0 then 1 else TauCeti.pathGraphRevIso n := by
  rfl

/-- `pathGraphAutMulEquiv` maps `Multiplicative.ofAdd 0` to `Iso.refl`. -/
theorem pathGraphAutMulEquiv_ofAdd_zero {n : ℕ} (hn : 2 ≤ n) :
    pathGraphAutMulEquiv hn (Multiplicative.ofAdd 0) = Iso.refl := by
  rfl

/-- `pathGraphAutMulEquiv` maps `Multiplicative.ofAdd 1` to `TauCeti.pathGraphRevIso n`. -/
theorem pathGraphAutMulEquiv_ofAdd_one {n : ℕ} (hn : 2 ≤ n) :
    pathGraphAutMulEquiv hn (Multiplicative.ofAdd 1) = TauCeti.pathGraphRevIso n := by
  simp

/-- Definitional unfolding of `(pathGraphAutMulEquiv hn).symm`. -/
theorem pathGraphAutMulEquiv_symm_def {n : ℕ} (hn : 2 ≤ n) (φ : (pathGraph n).Aut) :
    (pathGraphAutMulEquiv hn).symm φ =
      if (φ ⟨0, by omega⟩).val = 0 then 1 else Multiplicative.ofAdd 1 := by
  rfl

/-- `(pathGraphAutMulEquiv hn).symm` maps `Iso.refl` to `1`. -/
@[simp, grind =]
theorem pathGraphAutMulEquiv_symm_apply_refl {n : ℕ} (hn : 2 ≤ n) :
    (pathGraphAutMulEquiv hn).symm Iso.refl = 1 := by
  rfl

/-- `(pathGraphAutMulEquiv hn).symm` maps `TauCeti.pathGraphRevIso n` to
`Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem pathGraphAutMulEquiv_symm_apply_rev {n : ℕ} (hn : 2 ≤ n) :
    (pathGraphAutMulEquiv hn).symm (TauCeti.pathGraphRevIso n) = Multiplicative.ofAdd 1 := by
  rw [pathGraphAutMulEquiv_symm_def]
  have hne := pathGraphRevIso_zero_val_ne_zero hn
  simp only [hne, ↓reduceIte]

/-- For `2 ≤ n`, the automorphism group `(pathGraph n).Aut` has cardinality `2`. -/
theorem natCard_aut_pathGraph {n : ℕ} (hn : 2 ≤ n) : Nat.card (pathGraph n).Aut = 2 := by
  rw [← Nat.card_congr (pathGraphAutMulEquiv hn).toEquiv]
  change Nat.card (ZMod 2) = 2
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- A vertex `i : Fin n` is fixed by the reversal automorphism `TauCeti.pathGraphRevIso n` if and
only if `2 * i.val + 1 = n`. -/
theorem pathGraphRevIso_apply_eq_self_iff {n : ℕ} (i : Fin n) :
    TauCeti.pathGraphRevIso n i = i ↔ 2 * i.val + 1 = n := by
  rw [TauCeti.pathGraphRevIso_apply, Fin.ext_iff, Fin.val_rev]
  have hi := i.isLt
  omega

/-- When `n` is even, the reversal automorphism `TauCeti.pathGraphRevIso n` is fixed-point-free. -/
theorem pathGraphRevIso_ne_self_of_even {n : ℕ} (heven : Even n) (i : Fin n) :
    TauCeti.pathGraphRevIso n i ≠ i := by
  rw [ne_eq, pathGraphRevIso_apply_eq_self_iff]
  obtain ⟨k, rfl⟩ := heven
  omega

/-- When `n` is odd, a vertex `i : Fin n` is fixed by `TauCeti.pathGraphRevIso n` if and only if
`i` is the central vertex `i.val = n / 2`. -/
theorem pathGraphRevIso_eq_self_iff_of_odd {n : ℕ} (hodd : Odd n) (i : Fin n) :
    TauCeti.pathGraphRevIso n i = i ↔ i.val = n / 2 := by
  rw [pathGraphRevIso_apply_eq_self_iff]
  obtain ⟨k, rfl⟩ := hodd
  omega

end PathGraphAut

/-! ### 2. Automorphism Group and Fixed Points of Finite Cycle Graphs -/

section CycleGraphAut

private lemma fin_eq_iff_zmod_eq {n : ℕ} {u v : Fin n} :
    u = v ↔ (u.val : ZMod n) = (v.val : ZMod n) := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt u.isLt, ZMod.val_natCast_of_lt v.isLt] at hv
  exact Fin.ext hv

private lemma fin_sub_val_cast_zmod {n : ℕ} (x y : Fin n) :
    (((x - y : Fin n).val : ℕ) : ZMod n) = (x.val : ZMod n) - (y.val : ZMod n) := by
  by_cases hle : y.val ≤ x.val
  · have hsub : (x - y).val = x.val - y.val := Fin.sub_val_of_le hle
    rw [hsub, Nat.cast_sub hle]
  · push Not at hle
    have hx := x.isLt
    have hy := y.isLt
    have hsub : (x - y).val = n - y.val + x.val := by
      rw [Fin.sub_def]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsub, Nat.cast_add, Nat.cast_sub hy.le, ZMod.natCast_self, zero_sub, sub_eq_neg_add]

private lemma cycleGraph_adj_iff_zmod {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔
      (u.val : ZMod n) - (v.val : ZMod n) = 1 ∨ (v.val : ZMod n) - (u.val : ZMod n) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [cycleGraph_adj]
  have hsub : ∀ x y : Fin (m + 3),
      x - y = 1 ↔ (x.val : ZMod (m + 3)) - (y.val : ZMod (m + 3)) = 1 := by
    intro x y
    rw [fin_eq_iff_zmod_eq, fin_sub_val_cast_zmod]
    simp
  rw [hsub u v, hsub v u]

private def cycleGraphRotIso {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) : (cycleGraph n).Aut :=
  let _ : NeZero n := ⟨by omega⟩
  { toFun v := ⟨((v.val : ZMod n) - a).val, ZMod.val_lt _⟩
    invFun v := ⟨((v.val : ZMod n) + a).val, ZMod.val_lt _⟩
    left_inv v := by
      ext
      simp [ZMod.val_natCast_of_lt v.isLt]
    right_inv v := by
      ext
      simp [ZMod.val_natCast_of_lt v.isLt]
    map_rel_iff' {u v} := by
      simp only [Equiv.coe_fn_mk, cycleGraph_adj_iff_zmod hn, ZMod.natCast_zmod_val,
        sub_sub_sub_cancel_right] }

private def cycleGraphReflIso {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) : (cycleGraph n).Aut :=
  let _ : NeZero n := ⟨by omega⟩
  { toFun v := ⟨(a - (v.val : ZMod n)).val, ZMod.val_lt _⟩
    invFun v := ⟨(a - (v.val : ZMod n)).val, ZMod.val_lt _⟩
    left_inv v := by
      ext
      simp [ZMod.val_natCast_of_lt v.isLt]
    right_inv v := by
      ext
      simp [ZMod.val_natCast_of_lt v.isLt]
    map_rel_iff' {u v} := by
      simp only [Equiv.coe_fn_mk, cycleGraph_adj_iff_zmod hn, ZMod.natCast_zmod_val,
        sub_sub_sub_cancel_left]
      exact or_comm }

/-- For `3 ≤ n`, the canonical group homomorphism `DihedralGroup n →* (cycleGraph n).Aut` sending
`DihedralGroup.r a` to `x ↦ x - a` and `DihedralGroup.sr a` to `x ↦ a - x` in `ZMod n`
coordinates. -/
def dihedralToCycleGraphAut {n : ℕ} (hn : 3 ≤ n) : DihedralGroup n →* (cycleGraph n).Aut where
  toFun
    | .r a => cycleGraphRotIso hn a
    | .sr a => cycleGraphReflIso hn a
  map_one' := by
    let _ : NeZero n := ⟨by omega⟩
    ext v
    change ((v.val : ZMod n) - 0).val = v.val
    rw [sub_zero, ZMod.val_natCast_of_lt v.isLt]
  map_mul' g h := by
    let _ : NeZero n := ⟨by omega⟩
    ext v
    rw [RelIso.mul_apply, ← Fin.ext_iff, fin_eq_iff_zmod_eq]
    rcases g with a | a <;> rcases h with b | b
    · change (((v.val : ZMod n) - (a + b)).val : ZMod n) =
        (((((v.val : ZMod n) - b).val : ZMod n) - a).val : ZMod n)
      simp only [ZMod.natCast_zmod_val]; ring
    · change (((b - a - (v.val : ZMod n)).val : ZMod n)) =
        ((((b - (v.val : ZMod n)).val : ZMod n) - a).val : ZMod n)
      simp only [ZMod.natCast_zmod_val]; ring
    · change (((a + b - (v.val : ZMod n)).val : ZMod n)) =
        (((a - (((v.val : ZMod n) - b).val : ZMod n)).val : ZMod n))
      simp only [ZMod.natCast_zmod_val]; ring
    · change (((v.val : ZMod n) - (b - a)).val : ZMod n) =
        (((a - ((b - (v.val : ZMod n)).val : ZMod n)).val : ZMod n))
      simp only [ZMod.natCast_zmod_val]; ring

/-- Vertex value formula for `dihedralToCycleGraphAut hn (.r a)`. -/
theorem val_dihedralToCycleGraphAut_r_apply {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) (v : Fin n) :
    (dihedralToCycleGraphAut hn (.r a) v).val = ((v.val : ZMod n) - a).val := by
  rfl

/-- Vertex value formula for `dihedralToCycleGraphAut hn (.sr a)`. -/
theorem val_dihedralToCycleGraphAut_sr_apply {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) (v : Fin n) :
    (dihedralToCycleGraphAut hn (.sr a) v).val = (a - (v.val : ZMod n)).val := by
  rfl

/-- `ZMod n` coordinate formula for `dihedralToCycleGraphAut hn (.r a)`. -/
@[simp, grind =]
theorem coe_dihedralToCycleGraphAut_r_apply {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) (v : Fin n) :
    ((dihedralToCycleGraphAut hn (.r a) v).val : ZMod n) = (v.val : ZMod n) - a := by
  let _ : NeZero n := ⟨by omega⟩
  rw [val_dihedralToCycleGraphAut_r_apply, ZMod.natCast_zmod_val]

/-- `ZMod n` coordinate formula for `dihedralToCycleGraphAut hn (.sr a)`. -/
@[simp, grind =]
theorem coe_dihedralToCycleGraphAut_sr_apply {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) (v : Fin n) :
    ((dihedralToCycleGraphAut hn (.sr a) v).val : ZMod n) = a - (v.val : ZMod n) := by
  let _ : NeZero n := ⟨by omega⟩
  rw [val_dihedralToCycleGraphAut_sr_apply, ZMod.natCast_zmod_val]

private lemma two_ne_zero_zmod_of_three_le {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have hcast : ((2 : ℕ) : ZMod n) = 0 := by simpa using h
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

private lemma cycleGraph_aut_val_eq_of_fix_zero_one {n : ℕ} (hn : 3 ≤ n) (ψ : (cycleGraph n).Aut)
    (h0 : ψ ⟨0, by omega⟩ = ⟨0, by omega⟩) (h1 : ψ ⟨1, by omega⟩ = ⟨1, by omega⟩) :
    ∀ k : ℕ, (hk : k < n) → ψ ⟨k, hk⟩ = ⟨k, hk⟩
  | 0, _ => h0
  | 1, _ => h1
  | k + 2, hk => by
    let _ : NeZero n := ⟨by omega⟩
    have ih0 : ψ ⟨k, by omega⟩ = ⟨k, by omega⟩ :=
      cycleGraph_aut_val_eq_of_fix_zero_one hn ψ h0 h1 k (by omega)
    have ih1 : ψ ⟨k + 1, by omega⟩ = ⟨k + 1, by omega⟩ :=
      cycleGraph_aut_val_eq_of_fix_zero_one hn ψ h0 h1 (k + 1) (by omega)
    have hadj : (cycleGraph n).Adj ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩ := by
      rw [cycleGraph_adj_iff_zmod hn]
      right
      simp only
      push_cast
      ring
    have hmap := ψ.map_adj_iff.mpr hadj
    rw [ih1, cycleGraph_adj_iff_zmod hn] at hmap
    rcases hmap with hprev | hnext
    · exfalso
      have hz : ((ψ ⟨k + 2, hk⟩).val : ZMod n) = ((k : ℕ) : ZMod n) := by
        simp only [Nat.cast_add, Nat.cast_one] at hprev
        calc
          ((ψ ⟨k + 2, hk⟩).val : ZMod n) = ((k : ℕ) + 1 : ZMod n) -
              (((k : ℕ) + 1 : ZMod n) - ((ψ ⟨k + 2, hk⟩).val : ZMod n)) := by ring
          _ = ((k : ℕ) + 1 : ZMod n) - 1 := by rw [hprev]
          _ = ((k : ℕ) : ZMod n) := by ring
      have heq : ψ ⟨k + 2, hk⟩ = ⟨k, by omega⟩ := fin_eq_iff_zmod_eq.mpr hz
      have hinj := congrArg Fin.val (ψ.injective (heq.trans ih0.symm))
      simp only at hinj
      omega
    · refine fin_eq_iff_zmod_eq.mpr ?_
      simp only [Nat.cast_add, Nat.cast_one] at hnext
      simp only [Nat.cast_add, Nat.cast_ofNat]
      calc
        ((ψ ⟨k + 2, hk⟩).val : ZMod n) =
            (((ψ ⟨k + 2, hk⟩).val : ZMod n) - ((k : ℕ) + 1 : ZMod n)) +
              ((k : ℕ) + 1 : ZMod n) := by ring
        _ = 1 + ((k : ℕ) + 1 : ZMod n) := by rw [hnext]
        _ = (k : ZMod n) + 2 := by ring

private lemma cycleGraph_aut_eq_one_of_fix_zero_one {n : ℕ} (hn : 3 ≤ n) (ψ : (cycleGraph n).Aut)
    (h0 : ψ ⟨0, by omega⟩ = ⟨0, by omega⟩) (h1 : ψ ⟨1, by omega⟩ = ⟨1, by omega⟩) :
    ψ = 1 := by
  ext ⟨k, hk⟩
  exact congrArg Fin.val (cycleGraph_aut_val_eq_of_fix_zero_one hn ψ h0 h1 k hk)

/-- For `3 ≤ n`, the canonical multiplicative isomorphism
`DihedralGroup n ≃* (cycleGraph n).Aut` identifying the symmetry group of the `n`-cycle with the
dihedral group of order `2 * n`. -/
def dihedralCycleGraphAutMulEquiv {n : ℕ} (hn : 3 ≤ n) :
    DihedralGroup n ≃* (cycleGraph n).Aut where
  toFun := dihedralToCycleGraphAut hn
  invFun φ :=
    let x₀ : ZMod n := ((φ ⟨0, by omega⟩).val : ZMod n)
    let x₁ : ZMod n := ((φ ⟨1, by omega⟩).val : ZMod n)
    if x₁ = x₀ + 1 then .r (-x₀) else .sr x₀
  left_inv g := by
    rcases g with a | a
    · dsimp only
      rw [coe_dihedralToCycleGraphAut_r_apply, coe_dihedralToCycleGraphAut_r_apply]
      dsimp only
      have hcond : ((1 : ℕ) : ZMod n) - a = ((0 : ℕ) : ZMod n) - a + 1 := by
        simp only [Nat.cast_one, Nat.cast_zero]; ring
      simp only [hcond, ↓reduceIte, Nat.cast_zero, zero_sub, neg_neg]
    · dsimp only
      rw [coe_dihedralToCycleGraphAut_sr_apply, coe_dihedralToCycleGraphAut_sr_apply]
      dsimp only
      simp only [Nat.cast_zero, sub_zero]
      have hcond : a - ((1 : ℕ) : ZMod n) ≠ a + 1 := by
        intro h
        apply two_ne_zero_zmod_of_three_le hn
        simp only [Nat.cast_one] at h
        calc
          (2 : ZMod n) = (a - (a - 1)) + 1 := by ring
          _ = (a - (a + 1)) + 1 := by rw [h]
          _ = 0 := by ring
      simp only [hcond, ↓reduceIte]
  right_inv φ := by
    let _ : NeZero n := ⟨by omega⟩
    set v₀ : Fin n := ⟨0, by omega⟩
    set v₁ : Fin n := ⟨1, by omega⟩
    set x₀ : ZMod n := ((φ v₀).val : ZMod n)
    set x₁ : ZMod n := ((φ v₁).val : ZMod n)
    set g : DihedralGroup n := if x₁ = x₀ + 1 then .r (-x₀) else .sr x₀
    change dihedralToCycleGraphAut hn g = φ
    have hadj01 : (cycleGraph n).Adj v₀ v₁ := by
      rw [cycleGraph_adj_iff_zmod hn]
      right
      simp [v₀, v₁]
    have hmap01 := (cycleGraph_adj_iff_zmod hn).mp (φ.map_adj_iff.mpr hadj01)
    have hg0 : dihedralToCycleGraphAut hn g v₀ = φ v₀ := by
      rw [fin_eq_iff_zmod_eq]
      change ((dihedralToCycleGraphAut hn g v₀).val : ZMod n) = x₀
      by_cases hcond : x₁ = x₀ + 1
      · simp only [g, hcond, ↓reduceIte, coe_dihedralToCycleGraphAut_r_apply]
        have hv₀ : (v₀.val : ZMod n) = 0 := by simp [v₀]
        rw [hv₀, zero_sub, neg_neg]
      · simp only [g, hcond, ↓reduceIte, coe_dihedralToCycleGraphAut_sr_apply]
        have hv₀ : (v₀.val : ZMod n) = 0 := by simp [v₀]
        rw [hv₀, sub_zero]
    have hg1 : dihedralToCycleGraphAut hn g v₁ = φ v₁ := by
      rw [fin_eq_iff_zmod_eq]
      change ((dihedralToCycleGraphAut hn g v₁).val : ZMod n) = x₁
      have hv₁ : (v₁.val : ZMod n) = 1 := by simp [v₁]
      by_cases hcond : x₁ = x₀ + 1
      · simp only [g, hcond, ↓reduceIte, coe_dihedralToCycleGraphAut_r_apply]
        rw [hv₁]
        ring
      · simp only [g, hcond, ↓reduceIte, coe_dihedralToCycleGraphAut_sr_apply]
        rw [hv₁]
        rcases hmap01 with hdiff | hdiff
        · exact eq_of_sub_eq_zero (by rw [← hdiff]; ring)
        · exfalso
          apply hcond
          exact eq_of_sub_eq_zero (by rw [← hdiff]; ring)
    let ψ : (cycleGraph n).Aut := (dihedralToCycleGraphAut hn g)⁻¹ * φ
    have hψ0 : ψ v₀ = v₀ := by
      change (dihedralToCycleGraphAut hn g).symm (φ v₀) = v₀
      rw [← hg0, RelIso.symm_apply_apply]
    have hψ1 : ψ v₁ = v₁ := by
      change (dihedralToCycleGraphAut hn g).symm (φ v₁) = v₁
      rw [← hg1, RelIso.symm_apply_apply]
    have hψ : ψ = 1 := cycleGraph_aut_eq_one_of_fix_zero_one hn ψ hψ0 hψ1
    exact inv_mul_eq_one.mp hψ
  map_mul' := (dihedralToCycleGraphAut hn).map_mul

/-- Definitional unfolding of `dihedralCycleGraphAutMulEquiv`. -/
theorem dihedralCycleGraphAutMulEquiv_def {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup n) :
    dihedralCycleGraphAutMulEquiv hn g = dihedralToCycleGraphAut hn g := by
  rfl

/-- Vertex value formula for `dihedralCycleGraphAutMulEquiv hn (.r a)`. -/
theorem val_dihedralCycleGraphAutMulEquiv_r_apply {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) (v : Fin n) :
    (dihedralCycleGraphAutMulEquiv hn (.r a) v).val = ((v.val : ZMod n) - a).val := by
  rfl

/-- Vertex value formula for `dihedralCycleGraphAutMulEquiv hn (.sr a)`. -/
theorem val_dihedralCycleGraphAutMulEquiv_sr_apply {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) (v : Fin n) :
    (dihedralCycleGraphAutMulEquiv hn (.sr a) v).val = (a - (v.val : ZMod n)).val := by
  rfl

/-- `ZMod n` coordinate evaluation for `dihedralCycleGraphAutMulEquiv hn (.r a)`. -/
@[simp, grind =]
theorem coe_dihedralCycleGraphAutMulEquiv_r_apply {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) (v : Fin n) :
    ((dihedralCycleGraphAutMulEquiv hn (.r a) v).val : ZMod n) = (v.val : ZMod n) - a :=
  coe_dihedralToCycleGraphAut_r_apply hn a v

/-- `ZMod n` coordinate evaluation for `dihedralCycleGraphAutMulEquiv hn (.sr a)`. -/
@[simp, grind =]
theorem coe_dihedralCycleGraphAutMulEquiv_sr_apply {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) (v : Fin n) :
    ((dihedralCycleGraphAutMulEquiv hn (.sr a) v).val : ZMod n) = a - (v.val : ZMod n) :=
  coe_dihedralToCycleGraphAut_sr_apply hn a v

/-- Definitional unfolding of `(dihedralCycleGraphAutMulEquiv hn).symm`. -/
theorem dihedralCycleGraphAutMulEquiv_symm_def {n : ℕ} (hn : 3 ≤ n) (φ : (cycleGraph n).Aut) :
    (dihedralCycleGraphAutMulEquiv hn).symm φ =
      if ((φ ⟨1, by omega⟩).val : ZMod n) = ((φ ⟨0, by omega⟩).val : ZMod n) + 1 then
        .r (-((φ ⟨0, by omega⟩).val : ZMod n))
      else
        .sr ((φ ⟨0, by omega⟩).val : ZMod n) := by
  rfl

/-- Inverse evaluation of `dihedralCycleGraphAutMulEquiv` on `dihedralToCycleGraphAut hn (.r a)`. -/
@[simp, grind =]
theorem dihedralCycleGraphAutMulEquiv_symm_r {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) :
    (dihedralCycleGraphAutMulEquiv hn).symm (dihedralToCycleGraphAut hn (.r a)) = .r a :=
  (dihedralCycleGraphAutMulEquiv hn).symm_apply_apply (.r a)

/-- Inverse evaluation of `dihedralCycleGraphAutMulEquiv` on
`dihedralToCycleGraphAut hn (.sr a)`. -/
@[simp, grind =]
theorem dihedralCycleGraphAutMulEquiv_symm_sr {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) :
    (dihedralCycleGraphAutMulEquiv hn).symm (dihedralToCycleGraphAut hn (.sr a)) = .sr a :=
  (dihedralCycleGraphAutMulEquiv hn).symm_apply_apply (.sr a)

/-- For `3 ≤ n`, the automorphism group `(cycleGraph n).Aut` has cardinality `2 * n`. -/
theorem natCard_aut_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (cycleGraph n).Aut = 2 * n := by
  rw [← Nat.card_congr (dihedralCycleGraphAutMulEquiv hn).toEquiv, DihedralGroup.nat_card]

/-- For `3 ≤ n`, a rotation `dihedralCycleGraphAutMulEquiv hn (.r a)` fixes `v : Fin n` if and only
if `a = 0`. -/
theorem dihedralCycleGraphAut_r_eq_self_iff {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) (v : Fin n) :
    dihedralCycleGraphAutMulEquiv hn (.r a) v = v ↔ a = 0 := by
  let _ : NeZero n := ⟨by omega⟩
  rw [fin_eq_iff_zmod_eq, coe_dihedralCycleGraphAutMulEquiv_r_apply, sub_eq_self]

/-- Every nontrivial rotation (`a ≠ 0`) of `cycleGraph n` (`3 ≤ n`) is fixed-point-free. -/
theorem dihedralCycleGraphAut_r_ne_self_of_ne_zero {n : ℕ} (hn : 3 ≤ n) {a : ZMod n} (ha : a ≠ 0)
    (v : Fin n) : dihedralCycleGraphAutMulEquiv hn (.r a) v ≠ v :=
  mt (dihedralCycleGraphAut_r_eq_self_iff hn a v).mp ha

/-- For `3 ≤ n`, a reflection `dihedralCycleGraphAutMulEquiv hn (.sr a)` fixes `v : Fin n` if and
only if `a = 2 * (v.val : ZMod n)`. -/
theorem dihedralCycleGraphAut_sr_eq_self_iff {n : ℕ} (hn : 3 ≤ n) (a : ZMod n) (v : Fin n) :
    dihedralCycleGraphAutMulEquiv hn (.sr a) v = v ↔ a = 2 * (v.val : ZMod n) := by
  let _ : NeZero n := ⟨by omega⟩
  rw [fin_eq_iff_zmod_eq, coe_dihedralCycleGraphAutMulEquiv_sr_apply, sub_eq_iff_eq_add, two_mul]

end CycleGraphAut

/-! ### 3. Automorphism Group of Star Graphs -/

section StarGraphAut

variable {V : Type*}

/-- When `{v : V // v ≠ r}` is nontrivial, `r` is the unique universal vertex of `starGraph r`. -/
theorem isUniversal_starGraph_iff {r u : V} [Nontrivial {v : V // v ≠ r}] :
    (starGraph r).IsUniversal u ↔ u = r := by
  refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ isUniversal_starGraph_self⟩
  by_contra hur
  obtain ⟨⟨w, hwr⟩, hwu⟩ := exists_ne (⟨u, hur⟩ : {v : V // v ≠ r})
  have hadj : (starGraph r).Adj u w := hu (fun h ↦ hwu (Subtype.ext h.symm))
  rw [starGraph_adj] at hadj
  rcases hadj.2 with rfl | rfl
  · exact hur rfl
  · exact hwr rfl

/-- When `{v : V // v ≠ r}` is nontrivial, every automorphism of `starGraph r` fixes the center
vertex `r`. -/
theorem starGraph_aut_apply_center {r : V} [Nontrivial {v : V // v ≠ r}] (φ : (starGraph r).Aut) :
    φ r = r := by
  refine isUniversal_starGraph_iff.mp fun w hne ↦ ?_
  have hw : r ≠ φ.symm w := fun h ↦ hne ((congrArg φ h).trans (φ.apply_symm_apply w))
  have hadj : (starGraph r).Adj r (φ.symm w) := isUniversal_starGraph_self hw
  simpa using φ.map_adj_iff.mpr hadj

/-- When `{v : V // v ≠ r}` is nontrivial, the canonical group isomorphism
`(starGraph r).Aut ≃* Equiv.Perm {v : V // v ≠ r}` restricting each automorphism to the leaf
vertices and extending leaf permutations by fixing `r`. -/
noncomputable def starGraphAutMulEquiv (r : V) [Nontrivial {v : V // v ≠ r}] :
    (starGraph r).Aut ≃* Equiv.Perm {v : V // v ≠ r} where
  toFun φ :=
    { toFun v := ⟨φ v.val, fun h ↦ v.property (φ.injective (h.trans
        (starGraph_aut_apply_center φ).symm))⟩
      invFun v :=
        ⟨φ.symm v.val,
          fun h ↦ v.property (φ.symm.injective (h.trans (starGraph_aut_apply_center φ.symm).symm))⟩
      left_inv v := Subtype.ext (φ.symm_apply_apply v.val)
      right_inv v := Subtype.ext (φ.apply_symm_apply v.val) }
  invFun σ :=
    let _ : DecidableEq V := Classical.decEq V
    { toFun x := if hx : x = r then r else (σ ⟨x, hx⟩).val
      invFun x := if hx : x = r then r else (σ.symm ⟨x, hx⟩).val
      left_inv x := by
        by_cases hx : x = r
        · simp [hx]
        · simp [hx, (σ ⟨x, hx⟩).property]
      right_inv x := by
        by_cases hx : x = r
        · simp [hx]
        · simp [hx, (σ.symm ⟨x, hx⟩).property]
      map_rel_iff' {x y} := by
        dsimp only [Equiv.coe_fn_mk]
        have heq_r : ∀ z : V, (if hz : z = r then r else (σ ⟨z, hz⟩).val) = r ↔ z = r := by
          intro z
          by_cases hz : z = r
          · simp [hz]
          · simp [hz, (σ ⟨z, hz⟩).property]
        have hinj : ∀ a b : V,
            (if ha : a = r then r else (σ ⟨a, ha⟩).val) =
              (if hb : b = r then r else (σ ⟨b, hb⟩).val) ↔ a = b := by
          intro a b
          by_cases ha : a = r <;> by_cases hb : b = r
          · simp [ha, hb]
          · simp [ha, hb, eq_comm (a := r), (σ ⟨b, hb⟩).property]
          · simp [ha, hb, (σ ⟨a, ha⟩).property]
          · simp only [ha, hb, ↓reduceDIte]
            exact ⟨fun h ↦ congrArg Subtype.val (σ.injective (Subtype.ext h)),
              fun h ↦ by subst h; rfl⟩
        simp only [starGraph_adj, ne_eq, hinj, heq_r] }
  left_inv φ := by
    classical
    ext x
    by_cases hx : x = r
    · subst hx
      simp only [ne_eq, Equiv.coe_fn_mk, dite_eq_ite, Equiv.symm_mk, RelIso.coe_fn_mk, ↓reduceIte]
      exact (starGraph_aut_apply_center φ).symm
    · simp [hx]
  right_inv σ := by
    classical
    ext ⟨x, hx⟩
    simp [hx]
  map_mul' φ ψ := by
    ext v
    rfl

/-- Evaluation of `starGraphAutMulEquiv r φ` on a leaf `v : {v : V // v ≠ r}` as a subtype
element. -/
theorem starGraphAutMulEquiv_def (r : V) [Nontrivial {v : V // v ≠ r}] (φ : (starGraph r).Aut)
    (v : {v : V // v ≠ r}) :
    starGraphAutMulEquiv r φ v =
      ⟨φ v.val, fun h ↦ v.property (φ.injective (h.trans
          (starGraph_aut_apply_center φ).symm))⟩ := by
  rfl

/-- Underlying vertex value of `starGraphAutMulEquiv r φ v`. -/
@[simp, grind =]
theorem starGraphAutMulEquiv_apply (r : V) [Nontrivial {v : V // v ≠ r}] (φ : (starGraph r).Aut)
    (v : {v : V // v ≠ r}) : ((starGraphAutMulEquiv r φ v : {v : V // v ≠ r}) : V) = φ v.val := by
  rfl

/-- Evaluation of `(starGraphAutMulEquiv r).symm σ` on the subtype coercion of a leaf `v`. -/
@[simp, grind =]
theorem starGraphAutMulEquiv_symm_apply_coe (r : V) [Nontrivial {v : V // v ≠ r}]
    (σ : Equiv.Perm {v : V // v ≠ r}) (v : {v : V // v ≠ r}) :
    (starGraphAutMulEquiv r).symm σ v.val = (σ v).val := by
  classical
  change (if hx : v.val = r then r else (σ ⟨v.val, hx⟩).val) = (σ v).val
  simp [v.property]

/-- Evaluation of `(starGraphAutMulEquiv r).symm σ` on any non-center vertex `v ≠ r`. -/
theorem starGraphAutMulEquiv_symm_apply_of_ne (r : V) [Nontrivial {v : V // v ≠ r}]
    (σ : Equiv.Perm {v : V // v ≠ r}) {v : V} (hv : v ≠ r) :
    (starGraphAutMulEquiv r).symm σ v = (σ ⟨v, hv⟩).val :=
  starGraphAutMulEquiv_symm_apply_coe r σ ⟨v, hv⟩

/-- Evaluation of `(starGraphAutMulEquiv r).symm σ` at the center vertex `r`. -/
theorem starGraphAutMulEquiv_symm_apply_center (r : V) [Nontrivial {v : V // v ≠ r}]
    (σ : Equiv.Perm {v : V // v ≠ r}) : (starGraphAutMulEquiv r).symm σ r = r :=
  starGraph_aut_apply_center _

/-- On a finite vertex type `V` with `{v : V // v ≠ r}` nontrivial, `(starGraph r).Aut` has
cardinality `(Fintype.card V - 1)!`. -/
theorem natCard_aut_starGraph [Fintype V] (r : V) [Nontrivial {v : V // v ≠ r}] :
    Nat.card (starGraph r).Aut = (Fintype.card V - 1).factorial := by
  classical
  rw [Nat.card_congr (starGraphAutMulEquiv r).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_subtype_compl]
  simp only [Fintype.card_subtype_eq]

end StarGraphAut

/-! ### 4. Hypothesis-Sharpness Witnesses -/

section SharpnessWitnesses

/-- On `Fin 2`, `cycleGraph 2 = pathGraph 2`, so `Nat.card (cycleGraph 2).Aut = 2`, showing that
`3 ≤ n` is sharp in `natCard_aut_cycleGraph` (`2 * 2 = 4`). -/
theorem natCard_aut_cycleGraph_two : Nat.card (cycleGraph 2).Aut = 2 := by
  have heq : cycleGraph 2 = pathGraph 2 := by
    rw [cycleGraph_two_eq_top, pathGraph_two_eq_top]
  rw [heq]
  exact natCard_aut_pathGraph (by decide)

/-- `DihedralGroup 2` (of order `4`) and `(cycleGraph 2).Aut` (of order `2`) are not
multiplicatively isomorphic, witnessing sharpness of `3 ≤ n` in
`dihedralCycleGraphAutMulEquiv`. -/
theorem isEmpty_mulEquiv_dihedral_aut_cycleGraph_two :
    IsEmpty (DihedralGroup 2 ≃* (cycleGraph 2).Aut) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard := Nat.card_congr e.toEquiv
  rw [DihedralGroup.nat_card, natCard_aut_cycleGraph_two] at hcard
  omega

/-- On `Fin 2` (`K_{1, 1}`), `starGraph (0 : Fin 2) = pathGraph 2`, so its automorphism group has
cardinality `2`. -/
theorem natCard_aut_starGraph_fin_two : Nat.card (starGraph (0 : Fin 2)).Aut = 2 := by
  have heq : starGraph (0 : Fin 2) = pathGraph 2 := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [pathGraph_adj]
  rw [heq]
  exact natCard_aut_pathGraph (by decide)

/-- On `Fin 2`, the leaf subtype `{v : Fin 2 // v ≠ 0}` is a singleton, so its permutation group
has cardinality `1`. -/
theorem natCard_perm_ne_zero_fin_two : Nat.card (Equiv.Perm {v : Fin 2 // v ≠ 0}) = 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  have hcard : Fintype.card {v : Fin 2 // v ≠ 0} = 1 := by decide
  rw [hcard]
  rfl

/-- On `Fin 2` (`K_{1, 1}`), `(starGraph (0 : Fin 2)).Aut` (order `2`) is not isomorphic to
`Equiv.Perm {v : Fin 2 // v ≠ 0}` (order `1`), witnessing sharpness of
`[Nontrivial {v : V // v ≠ r}]` in `starGraphAutMulEquiv`. -/
theorem isEmpty_mulEquiv_aut_starGraph_fin_two :
    IsEmpty ((starGraph (0 : Fin 2)).Aut ≃* Equiv.Perm {v : Fin 2 // v ≠ 0}) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard := Nat.card_congr e.toEquiv
  rw [natCard_aut_starGraph_fin_two, natCard_perm_ne_zero_fin_two] at hcard
  omega

end SharpnessWitnesses

end SimpleGraph
