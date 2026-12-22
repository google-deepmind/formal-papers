module

public import PaperLib.Combinatorics.Enumerative.NuTamari.Tree

/-!
# Geometric Reversal on $\nu$-Trees and Benchmark Witnesses

Defines the lattice reflection `(x, y) ↦ (n - y, m - x)` (`PaperLib.Combinatorics.reversePoint`)
sending the Ferrers diagram $F_\nu$ of a lattice path $\nu : \mathrm{Fin}(n+1) \to \mathbb{N}$
with $m = \mathrm{NuPath.eastCount}\ \nu$ to the Ferrers diagram $F_{\overleftarrow{\nu}}$ of
`PaperLib.Combinatorics.reverseNuPath ν`. Proves that reversal preserves $\nu$-compatibility,
induces a bijection `PaperLib.Combinatorics.NuTree.reverseEquiv` identifying column counts with
reversed row counts (`PaperLib.Combinatorics.NuTree.row_reverseTree_eq_col`), anti-commutes with
rotations (`PaperLib.Combinatorics.NuTree.rotationStep_reverse_iff`), and gives the dual order
isomorphism `PaperLib.Combinatorics.NuTreeTamari.reverseOrderIso`.

## Main declarations

- `PaperLib.Combinatorics.reversePoint`,
  `PaperLib.Combinatorics.reversePoint_mem_ferrersFinset_iff`,
  `PaperLib.Combinatorics.nuIncompatible_reversePoint_iff`: grid reflection and $\nu$-compatibility
  preservation on `ferrersFinset ν`.
- `PaperLib.Combinatorics.NuTree.reverseTree`, `PaperLib.Combinatorics.NuTree.reverseEquiv`,
  `PaperLib.Combinatorics.NuTree.row_reverseTree_eq_col`: geometric reversal of $\nu$-trees and
  identification of row and column counts.
- `PaperLib.Combinatorics.NuTree.rotationStep_reverse_iff`,
  `PaperLib.Combinatorics.NuTree.tamariLE_reverse_iff`,
  `PaperLib.Combinatorics.NuTreeTamari.reverseOrderIso`: rotation anti-commutation and order
  duality `NuTreeTamari ν ≃o (NuTreeTamari (reverseNuPath ν))ᵒᵈ`.
- `PaperLib.Combinatorics.topTree_eneen_benchmark`: concrete benchmark evaluation of `topTree` and
  its geometric reversal on `ν = ![1, 2, 0]` (`ENEEN`).

## References

- C. Ceballos, A. Padrol, and C. Sarmiento, *Geometry of $\nu$-Tamari lattices in types $A$ and
  $B$*, Trans. Amer. Math. Soc. **371** (2019), no. 4, 2575–2622, doi:10.1090/tran/7405; see also
  *The $\nu$-Tamari lattice via $\nu$-trees, $\nu$-bracket vectors, and subword complexes*,
  J. Combin. Theory Ser. A **175** (2020), 105282.
- L.-F. Préville-Ratelle and X. Viennot, *The enumeration of generalized Tamari intervals*,
  Trans. Amer. Math. Soc. **369** (2017), no. 7, 5219–5239, doi:10.1090/tran/7004.
- W. Fang and L.-F. Préville-Ratelle, *The enumeration of generalized Tamari intervals*,
  European J. Combin. **61** (2017), 69–84, doi:10.1016/j.ejc.2016.10.003.
* Cesar Ceballos, Clément Chenevière, *On linear intervals in the alt $ν$-Tamari lattices*,
  arXiv:2305.02250 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

open Finset

/-! ### Private Counting and Monotonicity Helpers -/

section Helpers

private lemma card_filter_lt_fin {m r : ℕ} (hr : r ≤ m) :
    (Finset.univ.filter fun u : Fin m ↦ u.val < r).card = r := by
  have hid : (Finset.univ.filter fun u : Fin m ↦ u.val < r) =
      (Finset.range r).attachFin (fun _ ha ↦ lt_of_lt_of_le (Finset.mem_range.mp ha) hr) := by
    ext u; simp
  rw [hid, Finset.card_attachFin, Finset.card_range]

private lemma card_filter_le_fin {m r : ℕ} (hr : r < m) :
    (Finset.univ.filter fun u : Fin m ↦ u.val ≤ r).card = r + 1 := by
  have heq : (Finset.univ.filter fun u : Fin m ↦ u.val ≤ r) =
      Finset.univ.filter fun u : Fin m ↦ u.val < r + 1 := by
    ext u; simp only [mem_filter, mem_univ, true_and]; omega
  rw [heq, card_filter_lt_fin hr]

private lemma prefixSum_mono_nat' {n : ℕ} (ν : Fin (n + 1) → ℕ) {a b : ℕ} (hab : a ≤ b) :
    TauCeti.prefixSum a ν ≤ TauCeti.prefixSum b ν :=
  TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hab

end Helpers

/-! ### Grid Reflection and Ferrers Compatibility -/

section ReversePointSec

/-- Grid reflection `(x, y) ↦ (n - y, m - x)` sending points in `[0, m] × [0, n]` to points in
`[0, n] × [0, m]`. -/
@[expose] def reversePoint (m n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (n - p.2, m - p.1)

/-- Definitional expansion of `reversePoint`. -/
theorem reversePoint_def (m n : ℕ) :
    reversePoint m n = fun p ↦ (n - p.2, m - p.1) := rfl

/-- Evaluation of `reversePoint m n p`. -/
@[grind =] theorem reversePoint_apply (m n : ℕ) (p : ℕ × ℕ) :
    reversePoint m n p = (n - p.2, m - p.1) := rfl

/-- Double reflection recovers `p` whenever `p.1 ≤ m` and `p.2 ≤ n`. -/
theorem reversePoint_reversePoint {m n : ℕ} {p : ℕ × ℕ} (hx : p.1 ≤ m) (hy : p.2 ≤ n) :
    reversePoint n m (reversePoint m n p) = p := by
  ext <;> simp only [reversePoint_apply] <;> omega

/-- A lattice point `(x, y)` in `[0, eastCount ν] × [0, n]` lies in `ferrersFinset ν` if and
only if its reflection `(n - y, eastCount ν - x)` lies in `ferrersFinset (reverseNuPath ν)`. -/
theorem reversePoint_mem_ferrersFinset_iff {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {x y : ℕ} (hx : x ≤ NuPath.eastCount ν) (hy : y ≤ n) :
    (x, y) ∈ ferrersFinset ν ↔
      (n - y, NuPath.eastCount ν - x) ∈ ferrersFinset (reverseNuPath ν) := by
  simp only [mem_ferrersFinset, isFerrersPoint_iff, NuPath.eastCount_def] at hx ⊢
  let m : ℕ := ∑ r : Fin (n + 1), ν r
  let t : Fin (m + 1) := ⟨m - x, by omega⟩
  have hps : TauCeti.prefixSum (m - x + 1) (reverseNuPath ν) = n -
      (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) ν < x).card := by
    have h := prefixSum_reverseNuPath ν t
    change TauCeti.prefixSum (m - x + 1) (reverseNuPath ν) = n -
      (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) ν < m - (m - x)).card at h
    rwa [show m - (m - x) = x by omega] at h
  have hcard_le : (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val +
      1) ν < x).card ≤ n :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  rw [hps]
  have h_le_iff : n - y ≤ n -
      (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) ν < x).card ↔
      (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) ν < x).card ≤ y := by
    omega
  rw [h_le_iff]
  change (y ≤ n ∧ x ≤ TauCeti.prefixSum (y + 1) ν) ↔ (m - x ≤ m ∧
    (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) ν < x).card ≤ y)
  have hmx : m - x ≤ m := Nat.sub_le _ _
  simp only [hy, true_and, hmx]
  by_cases hyn : y < n
  · constructor
    · intro hxy
      have hsub : (Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) ν < x) ⊆
          Finset.univ.filter fun k : Fin n ↦ k.val < y := by
        intro k hk
        simp only [mem_filter, mem_univ, true_and] at hk ⊢
        by_contra hge
        have hmono := prefixSum_mono_nat' ν (Nat.add_le_add_right (Nat.le_of_not_lt hge) 1)
        omega
      exact (Finset.card_le_card hsub).trans_eq (card_filter_lt_fin hyn.le)
    · intro hcy
      by_contra hlt; push Not at hlt
      have hsub : (Finset.univ.filter fun k : Fin n ↦ k.val ≤ y) ⊆
          Finset.univ.filter fun k : Fin n ↦ TauCeti.prefixSum (k.val + 1) ν < x := by
        intro k hk
        simp only [mem_filter, mem_univ, true_and] at hk ⊢
        have hmono := prefixSum_mono_nat' ν (Nat.add_le_add_right hk 1)
        omega
      have hcard_ge := (card_filter_le_fin hyn).symm.trans_le (Finset.card_le_card hsub)
      omega
  · have hyn_eq : y = n := by omega
    rw [hyn_eq] at hy ⊢
    have hfull : x ≤ TauCeti.prefixSum (n + 1) ν := by
      rw [TauCeti.prefixSum_of_le le_rfl ν]; exact hx
    exact ⟨fun _ ↦ hcard_le, fun _ ↦ hfull⟩

/-- Version of `reversePoint_mem_ferrersFinset_iff` stated directly on `reversePoint`. -/
theorem reversePoint_mem_ferrersFinset {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {p : ℕ × ℕ} (hx : p.1 ≤ NuPath.eastCount ν) (hy : p.2 ≤ n) :
    reversePoint (NuPath.eastCount ν) n p ∈ ferrersFinset (reverseNuPath ν) ↔
      p ∈ ferrersFinset ν :=
  (reversePoint_mem_ferrersFinset_iff ν hx hy).symm

/-- Reflection `reversePoint (NuPath.eastCount ν) n` preserves $\nu$-incompatibility on
`ferrersFinset ν`. -/
theorem nuIncompatible_reversePoint_iff {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {p q : ℕ × ℕ} (hp : p ∈ ferrersFinset ν) (hq : q ∈ ferrersFinset ν) :
    NuIncompatible (reverseNuPath ν)
        (reversePoint (NuPath.eastCount ν) n p)
        (reversePoint (NuPath.eastCount ν) n q) ↔
      NuIncompatible ν p q := by
  let m : ℕ := NuPath.eastCount ν
  have hpf := mem_ferrersFinset.mp hp
  have hqf := mem_ferrersFinset.mp hq
  have hp1 : p.1 ≤ m := isFerrersPoint_fst_le_eastCount hpf
  have hq1 : q.1 ≤ m := isFerrersPoint_fst_le_eastCount hqf
  have hp' : reversePoint m n p ∈ ferrersFinset (reverseNuPath ν) :=
    (reversePoint_mem_ferrersFinset ν hp1 hpf.1).mpr hp
  have hq' : reversePoint m n q ∈ ferrersFinset (reverseNuPath ν) :=
    (reversePoint_mem_ferrersFinset ν hq1 hqf.1).mpr hq
  rw [nuIncompatible_iff_corners hp' hq', nuIncompatible_iff_corners hp hq]
  have hord_iff :
      (((reversePoint m n p).1 < (reversePoint m n q).1 ∧
          (reversePoint m n p).2 < (reversePoint m n q).2) ∨
        ((reversePoint m n q).1 < (reversePoint m n p).1 ∧
          (reversePoint m n q).2 < (reversePoint m n p).2)) ↔
        ((p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)) := by
    simp only [reversePoint_apply]
    dsimp only [m] at hp1 hq1
    have hp2 : p.2 ≤ n := hpf.1
    have hq2 : q.2 ≤ n := hqf.1
    omega
  have hbr_eq :
      (max (reversePoint m n p).1 (reversePoint m n q).1,
        min (reversePoint m n p).2 (reversePoint m n q).2) =
        reversePoint m n (max p.1 q.1, min p.2 q.2) := by
    simp only [reversePoint_apply]
    ext <;> dsimp only <;> omega
  have hbr_iff :
      IsFerrersPoint (reverseNuPath ν)
          (max (reversePoint m n p).1 (reversePoint m n q).1,
            min (reversePoint m n p).2 (reversePoint m n q).2) ↔
        IsFerrersPoint ν (max p.1 q.1, min p.2 q.2) := by
    rw [hbr_eq, ← mem_ferrersFinset, ← mem_ferrersFinset]
    exact reversePoint_mem_ferrersFinset ν (max_le hp1 hq1) (min_le_of_left_le hpf.1)
  exact and_congr hord_iff hbr_iff

/-- Reflection `reversePoint (NuPath.eastCount ν) n` preserves $\nu$-compatibility on
`ferrersFinset ν`. -/
theorem nuCompatible_reversePoint_iff {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {p q : ℕ × ℕ} (hp : p ∈ ferrersFinset ν) (hq : q ∈ ferrersFinset ν) :
    NuCompatible (reverseNuPath ν)
        (reversePoint (NuPath.eastCount ν) n p)
        (reversePoint (NuPath.eastCount ν) n q) ↔
      NuCompatible ν p q :=
  not_congr (nuIncompatible_reversePoint_iff ν hp hq)

end ReversePointSec

/-! ### Geometric Reversal of $\nu$-Trees and Rotations -/

section ReverseTreeSec

private lemma isMaximalCompatible_image_reversePoint {n₁ n₂ : ℕ}
    {ν₁ : Fin (n₁ + 1) → ℕ} {ν₂ : Fin (n₂ + 1) → ℕ} (a b : ℕ)
    (hbd₂ : ∀ w ∈ ferrersFinset ν₂, w.1 ≤ b ∧ w.2 ≤ a)
    (hmem₁ : ∀ p ∈ ferrersFinset ν₁, reversePoint a b p ∈ ferrersFinset ν₂)
    (hmem₂ : ∀ w ∈ ferrersFinset ν₂, reversePoint b a w ∈ ferrersFinset ν₁)
    (hcomp : ∀ {p q : ℕ × ℕ}, p ∈ ferrersFinset ν₁ → q ∈ ferrersFinset ν₁ →
      (NuCompatible ν₂ (reversePoint a b p) (reversePoint a b q) ↔ NuCompatible ν₁ p q))
    (T : NuTree ν₁) :
    IsMaximalCompatible ν₂ (ferrersFinset ν₂) (T.nodes.image (reversePoint a b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rcases mem_image.mp hu with ⟨p, hpT, rfl⟩
    exact hmem₁ p (T.mem_ferrersFinset hpT)
  · intro u hu v hv
    rcases mem_image.mp hu with ⟨p, hpT, rfl⟩
    rcases mem_image.mp hv with ⟨q, hqT, rfl⟩
    exact (hcomp (T.mem_ferrersFinset hpT) (T.mem_ferrersFinset hqT)).mpr
      (T.compatible hpT hqT)
  · intro w hw hins
    have hcomp_w := (isPairwiseNuCompatible_insert ν₂ w _).mp hins |>.1
    let u := reversePoint b a w
    have huF : u ∈ ferrersFinset ν₁ := hmem₂ w hw
    have hw_bd := hbd₂ w hw
    have hwu : reversePoint a b u = w := reversePoint_reversePoint hw_bd.1 hw_bd.2
    have hu_comp : ∀ p ∈ T.nodes, NuCompatible ν₁ u p := fun p hpT ↦ by
      have hp_img : reversePoint a b p ∈ T.nodes.image (reversePoint a b) :=
        mem_image.mpr ⟨p, hpT, rfl⟩
      have hcw := hcomp_w (reversePoint a b p) hp_img
      rw [← hwu] at hcw
      exact (hcomp huF (T.mem_ferrersFinset hpT)).mp hcw
    have huT : u ∈ T.nodes := T.isMaximal.mem_of_compatible huF hu_comp
    exact mem_image.mpr ⟨u, huT, hwu⟩

namespace NuTree

/-- Geometric reversal $\overleftarrow{T}$ of a $\nu$-tree `T : NuTree ν`, obtained by
reflecting all nodes via `(x, y) ↦ (n - y, NuPath.eastCount ν - x)`. -/
@[expose]
def reverseTree {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) : NuTree (reverseNuPath ν) where
  nodes := T.nodes.image (reversePoint (NuPath.eastCount ν) n)
  isMaximal := by
    refine isMaximalCompatible_image_reversePoint (NuPath.eastCount ν) n
      (fun w hw ↦ ?_) (fun p hp ↦ ?_) (fun w hw ↦ ?_) (nuCompatible_reversePoint_iff ν) T
    · have hwf := PaperLib.Combinatorics.mem_ferrersFinset.mp hw
      have h1 : w.1 ≤ NuPath.eastCount (reverseNuPath ν) := isFerrersPoint_fst_le_eastCount hwf
      rw [NuPath.eastCount_def, sum_reverseNuPath ν] at h1
      have h2 : w.2 ≤ NuPath.eastCount ν := by rw [NuPath.eastCount_def]; exact hwf.1
      exact ⟨h1, h2⟩
    · have hpf := PaperLib.Combinatorics.mem_ferrersFinset.mp hp
      exact (reversePoint_mem_ferrersFinset ν (isFerrersPoint_fst_le_eastCount hpf) hpf.1).mpr hp
    · have hwf := PaperLib.Combinatorics.mem_ferrersFinset.mp hw
      have h1 : w.1 ≤ NuPath.eastCount (reverseNuPath ν) := isFerrersPoint_fst_le_eastCount hwf
      rw [NuPath.eastCount_def, sum_reverseNuPath ν] at h1
      have h2 : w.2 ≤ NuPath.eastCount ν := by rw [NuPath.eastCount_def]; exact hwf.1
      have hsub1 : NuPath.eastCount ν - w.2 ≤ NuPath.eastCount ν := Nat.sub_le _ _
      have hsub2 : n - w.1 ≤ n := Nat.sub_le _ _
      have hiff := reversePoint_mem_ferrersFinset_iff ν hsub1 hsub2
      rw [show n - (n - w.1) = w.1 by omega,
        show NuPath.eastCount ν - (NuPath.eastCount ν - w.2) = w.2 by omega] at hiff
      exact hiff.mpr hw

/-- Node set of `T.reverseTree`. -/
theorem nodes_reverseTree {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) :
    T.reverseTree.nodes = T.nodes.image (reversePoint (NuPath.eastCount ν) n) := rfl

/-- Membership characterization for `T.reverseTree`. -/
theorem mem_reverseTree_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (w : ℕ × ℕ) :
    w ∈ T.reverseTree.nodes ↔
      ∃ p ∈ T.nodes, reversePoint (NuPath.eastCount ν) n p = w := by
  rw [nodes_reverseTree, mem_image]

/-- Canonical reversal bijection `NuTree ν ≃ NuTree (reverseNuPath ν)`. -/
@[expose]
def reverseEquiv {n : ℕ} (ν : Fin (n + 1) → ℕ) : NuTree ν ≃ NuTree (reverseNuPath ν) where
  toFun := reverseTree
  invFun T' :=
    { nodes := T'.nodes.image (reversePoint n (NuPath.eastCount ν))
      isMaximal := by
        refine isMaximalCompatible_image_reversePoint n (NuPath.eastCount ν)
          (fun p hp ↦ ?_) (fun w hw ↦ ?_) (fun p hp ↦ ?_) (fun hw₁ hw₂ ↦ ?_) T'
        · have hpf := PaperLib.Combinatorics.mem_ferrersFinset.mp hp
          exact ⟨isFerrersPoint_fst_le_eastCount hpf, hpf.1⟩
        · have hwf := PaperLib.Combinatorics.mem_ferrersFinset.mp hw
          have h1 : w.1 ≤ n := by
            have h := isFerrersPoint_fst_le_eastCount hwf
            rwa [NuPath.eastCount_def, sum_reverseNuPath ν] at h
          have h2 : w.2 ≤ NuPath.eastCount ν := by rw [NuPath.eastCount_def]; exact hwf.1
          have hiff := reversePoint_mem_ferrersFinset_iff ν
            (x := NuPath.eastCount ν - w.2) (y := n - w.1) (Nat.sub_le _ _) (Nat.sub_le _ _)
          rw [show n - (n - w.1) = w.1 by omega,
            show NuPath.eastCount ν - (NuPath.eastCount ν - w.2) = w.2 by omega] at hiff
          exact hiff.mpr hw
        · have hpf := PaperLib.Combinatorics.mem_ferrersFinset.mp hp
          exact (reversePoint_mem_ferrersFinset ν (isFerrersPoint_fst_le_eastCount hpf) hpf.1).mpr
            hp
        · rename_i w₁ w₂
          have hw₁f := PaperLib.Combinatorics.mem_ferrersFinset.mp hw₁
          have hw₂f := PaperLib.Combinatorics.mem_ferrersFinset.mp hw₂
          have h1₁ : w₁.1 ≤ n := by
            have h := isFerrersPoint_fst_le_eastCount hw₁f
            rwa [NuPath.eastCount_def, sum_reverseNuPath ν] at h
          have h1₂ : w₂.1 ≤ n := by
            have h := isFerrersPoint_fst_le_eastCount hw₂f
            rwa [NuPath.eastCount_def, sum_reverseNuPath ν] at h
          have h2₁ : w₁.2 ≤ NuPath.eastCount ν := by rw [NuPath.eastCount_def]; exact hw₁f.1
          have h2₂ : w₂.2 ≤ NuPath.eastCount ν := by rw [NuPath.eastCount_def]; exact hw₂f.1
          have hmem₁ : reversePoint n (NuPath.eastCount ν) w₁ ∈ ferrersFinset ν := by
            have hiff := reversePoint_mem_ferrersFinset_iff ν
              (x := NuPath.eastCount ν - w₁.2) (y := n - w₁.1) (Nat.sub_le _ _) (Nat.sub_le _ _)
            rw [show n - (n - w₁.1) = w₁.1 by omega,
              show NuPath.eastCount ν - (NuPath.eastCount ν - w₁.2) = w₁.2 by omega] at hiff
            exact hiff.mpr hw₁
          have hmem₂ : reversePoint n (NuPath.eastCount ν) w₂ ∈ ferrersFinset ν := by
            have hiff := reversePoint_mem_ferrersFinset_iff ν
              (x := NuPath.eastCount ν - w₂.2) (y := n - w₂.1) (Nat.sub_le _ _) (Nat.sub_le _ _)
            rw [show n - (n - w₂.1) = w₂.1 by omega,
              show NuPath.eastCount ν - (NuPath.eastCount ν - w₂.2) = w₂.2 by omega] at hiff
            exact hiff.mpr hw₂
          have heq := nuCompatible_reversePoint_iff ν hmem₁ hmem₂
          rw [reversePoint_reversePoint h1₁ h2₁, reversePoint_reversePoint h1₂ h2₂] at heq
          exact heq.symm }
  left_inv T := by
    ext p
    simp only [mem_image, mem_reverseTree_iff]
    constructor
    · rintro ⟨w, ⟨q, hqT, rfl⟩, rfl⟩
      rwa [reversePoint_reversePoint (T.fst_le hqT) (T.snd_le hqT)]
    · intro hpT
      exact ⟨reversePoint (NuPath.eastCount ν) n p, ⟨p, hpT, rfl⟩,
        reversePoint_reversePoint (T.fst_le hpT) (T.snd_le hpT)⟩
  right_inv T' := by
    ext w
    simp only [mem_reverseTree_iff, mem_image]
    constructor
    · rintro ⟨p, ⟨u, huT', rfl⟩, rfl⟩
      have huf := PaperLib.Combinatorics.mem_ferrersFinset.mp (T'.mem_ferrersFinset huT')
      have hu1 : u.1 ≤ n := by
        have h := isFerrersPoint_fst_le_eastCount huf
        rwa [NuPath.eastCount_def, sum_reverseNuPath ν] at h
      have hu2 : u.2 ≤ NuPath.eastCount ν := by rw [NuPath.eastCount_def]; exact huf.1
      rwa [reversePoint_reversePoint hu1 hu2]
    · intro hwT'
      have hwf := PaperLib.Combinatorics.mem_ferrersFinset.mp (T'.mem_ferrersFinset hwT')
      have hw1 : w.1 ≤ n := by
        have h := isFerrersPoint_fst_le_eastCount hwf
        rwa [NuPath.eastCount_def, sum_reverseNuPath ν] at h
      have hw2 : w.2 ≤ NuPath.eastCount ν := by rw [NuPath.eastCount_def]; exact hwf.1
      exact ⟨reversePoint n (NuPath.eastCount ν) w, ⟨w, hwT', rfl⟩,
        reversePoint_reversePoint hw1 hw2⟩

/-- Evaluation of `NuTree.reverseEquiv`. -/
@[simp, grind =] theorem reverseEquiv_apply {n : ℕ} (ν : Fin (n + 1) → ℕ) (T : NuTree ν) :
    NuTree.reverseEquiv ν T = T.reverseTree := rfl

/-- The row `i` of `T.reverseTree` has the same cardinality as column `NuPath.eastCount ν - i.1`
of `T`, and therefore `T.reverseTree.rowCount i = T.colCount i`. -/
theorem row_reverseTree_eq_col {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (i : Fin (NuPath.eastCount ν + 1)) :
    (T.reverseTree.rowFinset (Fin.cast (congrArg (· + 1) (NuPath.eastCount_def ν)) i)).card =
        (T.colFinset i).card ∧
      T.reverseTree.rowCount (Fin.cast (congrArg (· + 1) (NuPath.eastCount_def ν)) i) =
        T.colCount i := by
  let m := NuPath.eastCount ν
  let i' : Fin ((∑ r : Fin (n + 1), ν r) + 1) :=
    Fin.cast (congrArg (· + 1) (NuPath.eastCount_def ν)) i
  have himg : T.reverseTree.rowFinset i' = (T.colFinset i).image (reversePoint m n) := by
    ext w
    rw [rowFinset_def, colFinset_def, mem_filter, mem_image, mem_reverseTree_iff]
    constructor
    · rintro ⟨⟨p, hpT, rfl⟩, hwy⟩
      refine ⟨p, mem_filter.mpr ⟨hpT, ?_⟩, rfl⟩
      simp only [reversePoint_apply] at hwy
      have hp1 := T.fst_le hpT
      change p.1 = m - i.val
      have hi' : i'.val = i.val := Fin.val_cast _ _
      omega
    · rintro ⟨p, hp, rfl⟩
      rw [mem_filter] at hp
      refine ⟨⟨p, hp.1, rfl⟩, ?_⟩
      simp only [reversePoint_apply]
      have hpx : p.1 = m - i.val := hp.2
      have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
      have hi' : i'.val = i.val := Fin.val_cast _ _
      change m - p.1 = i'.val
      omega
  have hinj : Set.InjOn (reversePoint m n) (T.colFinset i : Set (ℕ × ℕ)) := by
    intro p hp q hq hpq
    rw [mem_coe, colFinset_def, mem_filter] at hp hq
    have := congrArg (reversePoint n m) hpq
    rwa [reversePoint_reversePoint (T.fst_le hp.1) (T.snd_le hp.1),
      reversePoint_reversePoint (T.fst_le hq.1) (T.snd_le hq.1)] at this
  have hcard : (T.reverseTree.rowFinset i').card = (T.colFinset i).card := by
    rw [himg, card_image_of_injOn hinj]
  refine ⟨hcard, ?_⟩
  rw [rowCount_def, colCount_def, hcard]

private lemma rotationStep_image_reversePoint {n₁ n₂ : ℕ}
    {ν₁ : Fin (n₁ + 1) → ℕ} {ν₂ : Fin (n₂ + 1) → ℕ} (a b : ℕ)
    (T₁ T₂ : NuTree ν₁) (T₁' T₂' : NuTree ν₂)
    (h1 : T₁'.nodes = T₁.nodes.image (reversePoint a b))
    (h2 : T₂'.nodes = T₂.nodes.image (reversePoint a b))
    (hbd₁ : ∀ u ∈ T₁.nodes, u.1 ≤ a ∧ u.2 ≤ b)
    (hrot : RotationStep T₁ T₂) : RotationStep T₂' T₁' := by
  rcases (rotationStep_iff_nw T₁ T₂).mp hrot with
    ⟨p, q, r, hp, hq, hr, hpx, hpy, hry, hrx, hrect, hT₂⟩
  have hp_bd := hbd₁ p hp
  have hr_bd := hbd₁ r hr
  let f := reversePoint a b
  let p' := f p
  let r' := f r
  let s := f (r.1, p.2)
  have hqp : q ≠ p := fun h ↦ by rw [h] at hpy; exact lt_irrefl _ hpy
  have hqr : q ≠ r := fun h ↦ by rw [h] at hrx; exact lt_irrefl _ hrx
  have hp2 : p ∈ T₂.nodes := by rw [hT₂]; exact mem_insert_of_mem (mem_erase.mpr ⟨hqp.symm, hp⟩)
  have hr2 : r ∈ T₂.nodes := by rw [hT₂]; exact mem_insert_of_mem (mem_erase.mpr ⟨hqr.symm, hr⟩)
  have hs2 : (r.1, p.2) ∈ T₂.nodes := by rw [hT₂]; exact mem_insert_self _ _
  refine (rotationStep_iff_nw T₂' T₁').mpr ⟨p', s, r', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2]; exact mem_image.mpr ⟨p, hp2, rfl⟩
  · rw [h2]; exact mem_image.mpr ⟨(r.1, p.2), hs2, rfl⟩
  · rw [h2]; exact mem_image.mpr ⟨r, hr2, rfl⟩
  · simp [p', s, f, reversePoint_apply]
  · simp only [p', s, f, reversePoint_apply]; omega
  · simp [r', s, f, reversePoint_apply]
  · simp only [r', s, f, reversePoint_apply]; omega
  · intro w' hw'
    rw [mem_inter, h2, mem_image, mem_rectFinset] at hw'
    rcases hw' with ⟨⟨w, hwT₂, rfl⟩, hrect'⟩
    have hw_bd : w.1 ≤ a ∧ w.2 ≤ b := by
      rw [hT₂, mem_insert, mem_erase] at hwT₂
      rcases hwT₂ with rfl | ⟨_, hwT₁⟩
      · exact ⟨hr_bd.1, hp_bd.2⟩
      · exact hbd₁ w hwT₁
    simp only [p', r', f, reversePoint_apply] at hrect'
    have hw_rect : w ∈ rectFinset p r := mem_rectFinset.mpr
      ⟨by omega, by omega, by omega, by omega⟩
    rw [hT₂, mem_insert, mem_erase] at hwT₂
    rcases hwT₂ with rfl | ⟨hwq, hwT₁⟩
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · have hmem := hrect (mem_inter.mpr ⟨hwT₁, hw_rect⟩)
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact mem_insert_self _ _
      · exact (hwq rfl).elim
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  · ext w'
    have hq'_notMem : (r.1, p.2) ∉ T₁.nodes := notMem_ne_of_rotation_nw T₁ hpx hpy hry hrx hrect
    rw [h1, h2, mem_insert, mem_erase, mem_image]
    constructor
    · rintro ⟨u, huT₁, rfl⟩
      by_cases huq : u = q
      · subst huq; left; apply Prod.ext <;> simp [r', p', f, hry, hpx, reversePoint_apply]
      · right
        have huT₂ : u ∈ T₂.nodes := by
          rw [hT₂]; exact mem_insert_of_mem (mem_erase.mpr ⟨huq, huT₁⟩)
        refine ⟨fun hfu ↦ ?_, mem_image.mpr ⟨u, huT₂, rfl⟩⟩
        have hbd_u := hbd₁ u huT₁
        have heq := congrArg (reversePoint b a) hfu
        dsimp only [s, f] at heq
        rw [reversePoint_reversePoint hbd_u.1 hbd_u.2,
          reversePoint_reversePoint (p := (r.1, p.2)) hr_bd.1 hp_bd.2] at heq
        rw [heq] at huT₁
        exact hq'_notMem huT₁
    · rintro (rfl | ⟨hws, hw_img⟩)
      · refine ⟨q, hq, ?_⟩
        apply Prod.ext <;> simp [r', p', f, hry, hpx, reversePoint_apply]
      · rcases mem_image.mp hw_img with ⟨u, huT₂, rfl⟩
        rw [hT₂, mem_insert, mem_erase] at huT₂
        rcases huT₂ with rfl | ⟨_, huT₁⟩
        · exact (hws rfl).elim
        · exact ⟨u, huT₁, rfl⟩

/-- Geometric reversal anti-commutes with $\nu$-tree rotations:
`RotationStep T₁ T₂ ↔ RotationStep T₂.reverseTree T₁.reverseTree`. -/
theorem rotationStep_reverse_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} (T₁ T₂ : NuTree ν) :
    RotationStep T₁ T₂ ↔ RotationStep T₂.reverseTree T₁.reverseTree := by
  constructor
  · intro h
    exact rotationStep_image_reversePoint (NuPath.eastCount ν) n T₁ T₂
      T₁.reverseTree T₂.reverseTree (T₁.nodes_reverseTree) (T₂.nodes_reverseTree)
      (fun u hu ↦ ⟨T₁.fst_le hu, T₁.snd_le hu⟩) h
  · intro h
    have heq₁ : T₁ = (NuTree.reverseEquiv ν).symm T₁.reverseTree :=
      ((NuTree.reverseEquiv ν).left_inv T₁).symm
    have heq₂ : T₂ = (NuTree.reverseEquiv ν).symm T₂.reverseTree :=
      ((NuTree.reverseEquiv ν).left_inv T₂).symm
    rw [heq₁, heq₂]
    refine rotationStep_image_reversePoint n (NuPath.eastCount ν)
      T₂.reverseTree T₁.reverseTree
      ((NuTree.reverseEquiv ν).symm T₂.reverseTree)
      ((NuTree.reverseEquiv ν).symm T₁.reverseTree) rfl rfl (fun u hu ↦ ?_) h
    have h1 := T₂.reverseTree.fst_le hu
    rw [NuPath.eastCount_def, sum_reverseNuPath ν] at h1
    have h2 : u.2 ≤ NuPath.eastCount ν := by
      rw [NuPath.eastCount_def]; exact T₂.reverseTree.snd_le hu
    exact ⟨h1, h2⟩

/-- Geometric reversal is an order anti-isomorphism with respect to `NuTree.TamariLE`. -/
theorem tamariLE_reverse_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} (T₁ T₂ : NuTree ν) :
    TamariLE T₁ T₂ ↔ TamariLE T₂.reverseTree T₁.reverseTree := by
  constructor
  · intro h
    induction h with
    | refl => exact tamariLE_refl _
    | tail _ hstep ih =>
      exact tamariLE_trans (Relation.ReflTransGen.single ((rotationStep_reverse_iff _ _).mp hstep))
        ih
  · intro h
    have hinv : ∀ R₁ R₂ : NuTree (reverseNuPath ν), TamariLE R₁ R₂ →
        TamariLE ((NuTree.reverseEquiv ν).symm R₂) ((NuTree.reverseEquiv ν).symm R₁) := by
      intro R₁ R₂ hr
      induction hr with
      | refl => exact tamariLE_refl _
      | tail _ hstep ih =>
        refine tamariLE_trans (Relation.ReflTransGen.single ?_) ih
        rw [rotationStep_reverse_iff, ← reverseEquiv_apply ν, ← reverseEquiv_apply ν,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hstep
    have hres := hinv T₂.reverseTree T₁.reverseTree h
    rwa [show (NuTree.reverseEquiv ν).symm T₁.reverseTree = T₁ from
        (NuTree.reverseEquiv ν).left_inv T₁,
      show (NuTree.reverseEquiv ν).symm T₂.reverseTree = T₂ from
        (NuTree.reverseEquiv ν).left_inv T₂] at hres

end NuTree

namespace NuTreeTamari

/-- Geometric reversal order isomorphism `NuTreeTamari ν ≃o (NuTreeTamari (reverseNuPath ν))ᵒᵈ`. -/
@[expose]
def reverseOrderIso {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    NuTreeTamari ν ≃o (NuTreeTamari (reverseNuPath ν))ᵒᵈ where
  toFun x := OrderDual.toDual ⟨x.tree.reverseTree⟩
  invFun y := ⟨(NuTree.reverseEquiv ν).symm (OrderDual.ofDual y).tree⟩
  left_inv x := NuTreeTamari.ext ((NuTree.reverseEquiv ν).left_inv x.tree)
  right_inv y := by
    apply OrderDual.ofDual.injective
    exact NuTreeTamari.ext ((NuTree.reverseEquiv ν).right_inv (OrderDual.ofDual y).tree)
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual]
    rw [NuTreeTamari.le_iff, NuTreeTamari.le_iff]
    exact (NuTree.tamariLE_reverse_iff x.tree y.tree).symm

/-- Evaluation of `NuTreeTamari.reverseOrderIso`. -/
@[simp, grind =] theorem reverseOrderIso_apply {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (x : NuTreeTamari ν) :
    NuTreeTamari.reverseOrderIso ν x = OrderDual.toDual ⟨x.tree.reverseTree⟩ := rfl

end NuTreeTamari

end ReverseTreeSec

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

/-- Negative compatibility benchmark on `ν = ![1, 2, 0]` (`ENEEN`): `(1, 0)` lies in
`ferrersFinset ![1, 2, 0]`, `(2, 0)` does not, `(0, 0)` and `(1, 1)` are `NuIncompatible`,
whereas `(1, 0)` and `(2, 1)` are `NuCompatible`. -/
private theorem nuIncompatible_eneen_negative_witness :
    (1, 0) ∈ ferrersFinset ![1, 2, 0] ∧
      (2, 0) ∉ ferrersFinset ![1, 2, 0] ∧
      NuIncompatible ![1, 2, 0] (0, 0) (1, 1) ∧
      NuCompatible ![1, 2, 0] (1, 0) (2, 1) := by
  have h10 : (1, 0) ∈ ferrersFinset ![1, 2, 0] := by
    rw [mem_ferrersFinset, isFerrersPoint_iff, prefixSum_eneen_1]; decide
  have h00 : (0, 0) ∈ ferrersFinset ![1, 2, 0] := by
    rw [mem_ferrersFinset, isFerrersPoint_iff, prefixSum_eneen_1]; decide
  have h11 : (1, 1) ∈ ferrersFinset ![1, 2, 0] := by
    rw [mem_ferrersFinset, isFerrersPoint_iff, prefixSum_eneen_2]; decide
  have h21 : (2, 1) ∈ ferrersFinset ![1, 2, 0] := by
    rw [mem_ferrersFinset, isFerrersPoint_iff, prefixSum_eneen_2]; decide
  refine ⟨h10, ?_, ?_, ?_⟩
  · rw [mem_ferrersFinset, isFerrersPoint_iff, prefixSum_eneen_1]; decide
  · rw [nuIncompatible_iff_corners h00 h11]
    refine ⟨Or.inl ⟨by decide, by decide⟩, ?_⟩
    rw [isFerrersPoint_iff, show min 0 1 + 1 = 1 by decide, prefixSum_eneen_1]; decide
  · rw [nuCompatible_iff_corners h10 h21]
    rintro ⟨_, hbr⟩
    rw [isFerrersPoint_iff, show min 0 1 + 1 = 1 by decide, prefixSum_eneen_1] at hbr
    omega

/-- Benchmark evaluation of `NuTree.topTree ![1, 2, 0]` and its geometric reversal. -/
theorem topTree_eneen_benchmark :
    (NuTree.topTree ![1, 2, 0]).nodes = {(1, 0), (3, 1), (0, 2), (1, 2), (2, 2), (3, 2)} ∧
      (NuTree.topTree ![1, 2, 0]).reverseTree.nodes =
        {(0, 0), (1, 0), (0, 1), (0, 2), (2, 2), (0, 3)} := by
  have htop : (NuTree.topTree ![1, 2, 0]).nodes =
      {(1, 0), (3, 1), (0, 2), (1, 2), (2, 2), (3, 2)} := by
    ext ⟨x, y⟩
    rw [NuTree.mem_topTree_iff (n := 2), eastCount_eneen]
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨hy, hx⟩ | ⟨rfl, hx⟩)
      · have hyc : y = 0 ∨ y = 1 := by omega
        rcases hyc with rfl | rfl
        · rw [prefixSum_eneen_1] at hx; exact Or.inl ⟨hx, rfl⟩
        · rw [prefixSum_eneen_2] at hx; exact Or.inr (Or.inl ⟨hx, rfl⟩)
      · have hxc : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
        rcases hxc with rfl | rfl | rfl | rfl <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨by decide, prefixSum_eneen_1.symm⟩
      · exact Or.inl ⟨by decide, prefixSum_eneen_2.symm⟩
      all_goals exact Or.inr ⟨rfl, by decide⟩
  refine ⟨htop, ?_⟩
  rw [NuTree.nodes_reverseTree, htop, eastCount_eneen]
  ext ⟨x, y⟩
  simp only [mem_image, mem_insert, mem_singleton, reversePoint_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨p, (rfl | rfl | rfl | rfl | rfl | rfl), h1, h2⟩ <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨(3, 2), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by decide, by decide⟩
    · exact ⟨(3, 1), Or.inr (Or.inl rfl), by decide, by decide⟩
    · exact ⟨(2, 2), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by decide, by decide⟩
    · exact ⟨(1, 2), Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide, by decide⟩
    · exact ⟨(1, 0), Or.inl rfl, by decide, by decide⟩
    · exact ⟨(0, 2), Or.inr (Or.inr (Or.inl rfl)), by decide, by decide⟩

/-- Positive rotation benchmark on `ν = ![1, 2, 0]`: rotating `(0, 0)` inside rectangle
`(0, 1) □ (1, 0)` of `{(0, 0), (1, 0), (0, 1), (2, 1), (3, 1), (0, 2)}` produces a valid
`NuTree.RotationStep` and strict relation in `NuTreeTamari ![1, 2, 0]`. -/
private theorem rotationStep_eneen_positive_witness :
    let S₀ : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1), (2, 1), (3, 1), (0, 2)}
    ∃ (hS₀ : IsMaximalCompatible ![1, 2, 0] (ferrersFinset ![1, 2, 0]) S₀),
      let T₀ : NuTree ![1, 2, 0] := ⟨S₀, hS₀⟩
      ∃ T₁ : NuTree ![1, 2, 0],
        T₁.nodes = {(1, 1), (1, 0), (0, 1), (2, 1), (3, 1), (0, 2)} ∧
        NuTree.RotationStep T₀ T₁ ∧
        (⟨T₀⟩ : NuTreeTamari ![1, 2, 0]) < ⟨T₁⟩ := by
  let S₀ : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1), (2, 1), (3, 1), (0, 2)}
  have hsub : S₀ ⊆ ferrersFinset ![1, 2, 0] := by
    intro p hp
    rw [mem_ferrersFinset, isFerrersPoint_iff]
    simp only [S₀, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceAdd, prefixSum_eneen_1, prefixSum_eneen_2, prefixSum_eneen_3] <;> decide
  have hcomp : IsPairwiseNuCompatible ![1, 2, 0] S₀ := by
    intro p hp q hq
    rw [nuCompatible_iff_corners (hsub hp) (hsub hq)]
    simp only [S₀, mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rintro ⟨hord, hbr⟩
    all_goals try exact absurd hord (by decide)
    all_goals
      rw [isFerrersPoint_iff, TauCeti.prefixSum_def] at hbr
      exact absurd hbr (by decide)
  have hmax : IsMaximalCompatible ![1, 2, 0] (ferrersFinset ![1, 2, 0]) S₀ :=
    isMaximalCompatible_of_card_eq hsub hcomp (by rw [eastCount_eneen]; decide)
  let T₀ : NuTree ![1, 2, 0] := ⟨S₀, hmax⟩
  let T₁ : NuTree ![1, 2, 0] :=
    T₀.rotateNW (p := (0, 1)) (q := (0, 0)) (r := (1, 0))
      (by simp [T₀, S₀]) (by simp [T₀, S₀]) (by simp [T₀, S₀])
      rfl (by decide) rfl (by decide)
      (by
        intro u hu
        rw [mem_inter, mem_rectFinset] at hu
        rcases hu with ⟨huS, hu_rect⟩
        simp only [T₀, S₀, mem_insert, mem_singleton] at huS ⊢
        rcases huS with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact absurd hu_rect (by decide)
        · exact absurd hu_rect (by decide)
        · exact absurd hu_rect (by decide))
  have hnodes : T₁.nodes = {(1, 1), (1, 0), (0, 1), (2, 1), (3, 1), (0, 2)} := by
    ext ⟨x, y⟩
    simp only [T₁, NuTree.nodes_rotateNW, T₀, S₀, mem_insert, mem_erase, mem_singleton,
      Prod.mk.injEq, ne_eq]
    omega
  have hrot : NuTree.RotationStep T₀ T₁ :=
    T₀.rotationStep_rotateNW (p := (0, 1)) (q := (0, 0)) (r := (1, 0)) _ _ _ _ _ _ _ _
  exact ⟨hmax, T₁, hnodes, hrot, NuTreeTamari.lt_of_rotationStep hrot⟩

end Benchmarks

end PaperLib.Combinatorics
