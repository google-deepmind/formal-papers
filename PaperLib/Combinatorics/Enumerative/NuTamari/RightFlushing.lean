module

public import PaperLib.Combinatorics.Enumerative.NuTamari.HeightVector
public import PaperLib.Combinatorics.Enumerative.NuTamari.TamariPoset

/-!
# Right Flushing Bijection, Order Isomorphism, and the $\nu$-Tamari Lattice

Following Ceballos, Padrol, and Sarmiento (*Transactions of the American Mathematical Society* 371
(2019), 2575–2622) and Préville-Ratelle and Viennot (*Transactions of the American Mathematical
Society* 369 (2017), 5219–5239), this module constructs the right flushing bijection
$\mathrm{flush}_\nu : \mathrm{NuPath}\,\nu \xrightarrow{\sim} \mathrm{NuTree}\,\nu$ sending each
$\nu$-path $\mu$ to the unique $\nu$-tree whose reduced row counts satisfy $r_i(T) = \mu_i$, proves
that right flushing is an order isomorphism `NuTamari ν ≃o NuTreeTamari ν`, characterizes covering
relations in `NuTreeTamari ν` as single $\nu$-tree rotations, and transports the finite bounded
lattice structure and decidable order instances to `NuTamari ν`:

- **Top-$k$ subset selection & right flushing (`PaperLib.Combinatorics.topK`,
  `PaperLib.Combinatorics.rightFlushForbidden`, `PaperLib.Combinatorics.rightFlushRow`,
  `PaperLib.Combinatorics.NuPath.rightFlush`, `PaperLib.Combinatorics.NuTree.leftFlush`,
  `PaperLib.Combinatorics.NuPath.rightFlushEquiv`)**: places $\mu_y + 1$ nodes at the rightmost
  available columns of row $y$ not lying directly above earlier non-leftmost nodes, constructs the
  inverse `NuTree.leftFlush` via reduced row counts, and establishes `NuPath.rightFlushEquiv`.
- **Open columns, rotation compatibility & order isomorphism
  (`PaperLib.Combinatorics.NuTree.openCols`, `PaperLib.Combinatorics.NuTree.openCols_card`,
  `PaperLib.Combinatorics.NuPath.rotationStep_rightFlush_iff`,
  `PaperLib.Combinatorics.NuPath.tamariLE_rightFlush_iff`,
  `PaperLib.Combinatorics.NuTamari.rightFlushOrderIso`,
  `PaperLib.Combinatorics.NuTreeTamari.covBy_iff`)**: identifies the cardinality of `T.openCols y`
  with the row-end $\nu$-altitude `nuEndAlt T.leftFlush y`, proves that right flushing intertwines
  classical $\nu$-rotations with $\nu$-tree rotations, constructs `NuTamari.rightFlushOrderIso`,
  and deduces `NuTreeTamari.covBy_iff`.
- **Bounded lattice structure on `NuTamari ν` (`PaperLib.Combinatorics.NuTamari.instDecidableLE`,
  `PaperLib.Combinatorics.NuTamari.instDecidableLT`,
  `PaperLib.Combinatorics.NuTamari.instLocallyFiniteOrder`,
  `PaperLib.Combinatorics.NuTamari.instLattice`)**: transports computable order decidability, local
  finiteness, and the bounded lattice structure (Préville-Ratelle and Viennot's lattice theorem)
  from `NuTreeTamari ν` along `NuTamari.rightFlushOrderIso`.

## Main declarations

- `PaperLib.Combinatorics.topK`, `PaperLib.Combinatorics.rightFlushForbidden`,
  `PaperLib.Combinatorics.rightFlushRow`, `PaperLib.Combinatorics.NuPath.rightFlush`,
  `PaperLib.Combinatorics.NuTree.rowCount_rightFlush`.
- `PaperLib.Combinatorics.NuTree.leftFlush`, `PaperLib.Combinatorics.NuTree.leftFlush_rightFlush`,
  `PaperLib.Combinatorics.NuTree.rightFlush_leftFlush`,
  `PaperLib.Combinatorics.NuPath.rightFlushEquiv`.
- `PaperLib.Combinatorics.NuTree.openCols`, `PaperLib.Combinatorics.NuTree.openCols_card`,
  `PaperLib.Combinatorics.NuTree.openCols_card_eq_nuEndAlt`,
  `PaperLib.Combinatorics.NuPath.rotationStep_rightFlush_iff`,
  `PaperLib.Combinatorics.NuPath.tamariLE_rightFlush_iff`,
  `PaperLib.Combinatorics.NuTamari.rightFlushOrderIso`,
  `PaperLib.Combinatorics.NuPath.rightFlush_bottom`,
  `PaperLib.Combinatorics.NuPath.rightFlush_top`, `PaperLib.Combinatorics.NuTreeTamari.covBy_iff`.
- `PaperLib.Combinatorics.NuTamari.le_iff_heightVec_rightFlush`,
  `PaperLib.Combinatorics.NuTamari.instDecidableLE`,
  `PaperLib.Combinatorics.NuTamari.instDecidableLT`,
  `PaperLib.Combinatorics.NuTamari.instLocallyFiniteOrder`,
  `PaperLib.Combinatorics.NuTamari.instLattice`,
  `PaperLib.Combinatorics.NuTamari.rightFlushOrderIso_inf`,
  `PaperLib.Combinatorics.NuTamari.rightFlushOrderIso_sup`,
  `PaperLib.Combinatorics.NuTamari.rightFlushOrderIso_bot`,
  `PaperLib.Combinatorics.NuTamari.rightFlushOrderIso_top`.

## References

- C. Ceballos, A. Padrol, and C. Sarmiento, *Geometry of $\nu$-Tamari lattices in types $A$ and
  $B$*, Trans. Amer. Math. Soc. **371** (2019), no. 4, 2575–2622, doi:10.1090/tran/7405.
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

/-! ### Top-$k$ Subset Selection -/

section TopK

/-- Select the `k` largest elements of a finite set `s : Finset ℕ`. -/
@[expose] def topK (s : Finset ℕ) (k : ℕ) : Finset ℕ :=
  s.filter fun x ↦ (s.filter (x < ·)).card < k

/-- Definitional expansion of `topK`. -/
theorem topK_def (s : Finset ℕ) (k : ℕ) :
    topK s k = s.filter fun x ↦ (s.filter (x < ·)).card < k := rfl

/-- Membership characterization for `topK s k`. -/
@[simp, grind =] theorem mem_topK {s : Finset ℕ} {k x : ℕ} :
    x ∈ topK s k ↔ x ∈ s ∧ (s.filter (x < ·)).card < k := by rw [topK_def, mem_filter]

/-- Selecting `0` elements yields the empty finset. -/
@[simp, grind =] theorem topK_zero (s : Finset ℕ) : topK s 0 = ∅ := by ext x; simp

/-- `topK s k` is always a subset of `s`. -/
theorem topK_subset (s : Finset ℕ) (k : ℕ) : topK s k ⊆ s := by
  rw [topK_def]; exact filter_subset _ _

/-- Every element of `topK s k` is strictly greater than every element of `s \ topK s k`. -/
theorem lt_of_mem_topK_of_mem_sdiff {s : Finset ℕ} {k x y : ℕ}
    (hx : x ∈ topK s k) (hy : y ∈ s \ topK s k) : y < x := by
  rw [mem_topK] at hx; rw [mem_sdiff, mem_topK] at hy
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hxy
  · exact hy.2 hx
  · have hsub : s.filter (y < ·) ⊆ s.filter (x < ·) := fun z hz ↦ by
      rw [mem_filter] at hz ⊢; exact ⟨hz.1, hxy.trans hz.2⟩
    exact hy.2 ⟨hy.1, (card_le_card hsub).trans_lt hx.2⟩

private lemma filter_lt_eq_insert_max' {s : Finset ℕ} (hne : s.Nonempty) {x : ℕ}
    (hxS : x ∈ s) (hxM : x ≠ s.max' hne) :
    s.filter (x < ·) = insert (s.max' hne) ((s.erase (s.max' hne)).filter (x < ·)) := by
  have hlt : x < s.max' hne := lt_of_le_of_ne (s.le_max' x hxS) hxM
  ext z; simp only [mem_filter, mem_insert, mem_erase]
  exact ⟨fun ⟨hzS, hxz⟩ ↦ if hzM : z = s.max' hne then Or.inl hzM else Or.inr ⟨⟨hzM, hzS⟩, hxz⟩,
    fun h ↦ h.elim (fun h' ↦ h' ▸ ⟨s.max'_mem hne, hlt⟩) fun ⟨⟨_, hzS⟩, hxz⟩ ↦ ⟨hzS, hxz⟩⟩

private lemma erase_max'_topK (s : Finset ℕ) (hne : s.Nonempty) (k : ℕ) :
    (topK s (k + 1)).erase (s.max' hne) = topK (s.erase (s.max' hne)) k := by
  ext x; simp only [mem_erase, mem_topK]
  constructor
  · rintro ⟨hxM, hxS, hcard⟩
    rw [filter_lt_eq_insert_max' hne hxS hxM, card_insert_of_notMem (by simp)] at hcard
    exact ⟨⟨hxM, hxS⟩, Nat.lt_of_succ_lt_succ hcard⟩
  · rintro ⟨⟨hxM, hxS⟩, hcard⟩; refine ⟨hxM, hxS, ?_⟩
    rw [filter_lt_eq_insert_max' hne hxS hxM, card_insert_of_notMem (by simp)]
    exact Nat.succ_lt_succ hcard

/-- When `k ≤ s.card`, `topK s k` has cardinality `k`. -/
theorem card_topK {s : Finset ℕ} {k : ℕ} (hk : k ≤ s.card) : (topK s k).card = k := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let M := s.max' hne
    have hM_mem : M ∈ topK s (k + 1) := by
      rw [mem_topK]; refine ⟨s.max'_mem hne, ?_⟩
      have hempty : s.filter (M < ·) = ∅ := by
        ext z; simp only [mem_filter, notMem_empty, iff_false, not_and, not_lt]
        exact fun hz ↦ s.le_max' z hz
      rw [hempty, card_empty]; exact Nat.succ_pos _
    have hih := ih (by rw [card_erase_of_mem (s.max'_mem hne)]; omega)
    rw [← erase_max'_topK s hne k, card_erase_of_mem hM_mem] at hih
    have hpos : 0 < (topK s (k + 1)).card := Finset.card_pos.mpr ⟨M, hM_mem⟩; omega

/-- If `1 ≤ k` and `k ≤ s.card`, then `topK s k` is nonempty. -/
theorem topK_nonempty {s : Finset ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ s.card) :
    (topK s k).Nonempty := Finset.card_pos.mp (by rw [card_topK hk2]; exact hk1)

/-- Uniqueness of `topK`: any `k`-element subset `t ⊆ s` lying strictly above `s \ t` equals
`topK s k`. -/
theorem eq_topK_of_subset_of_card_of_lt {s t : Finset ℕ} {k : ℕ}
    (ht_sub : t ⊆ s) (ht_card : t.card = k) (hlt : ∀ x ∈ t, ∀ y ∈ s \ t, y < x) :
    t = topK s k := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
    (by rw [card_topK (ht_card ▸ card_le_card ht_sub), ht_card])
  rw [mem_topK]; refine ⟨ht_sub hx, ?_⟩
  have hsub : s.filter (x < ·) ⊆ t.erase x := fun y hy ↦ by
    rw [mem_filter] at hy; refine mem_erase.mpr ⟨hy.2.ne', ?_⟩
    by_contra hnot; exact absurd (hlt x hx y (mem_sdiff.mpr ⟨hy.1, hnot⟩)) (not_lt_of_gt hy.2)
  have hpos : 0 < t.card := Finset.card_pos.mpr ⟨x, hx⟩
  exact (card_le_card hsub).trans_lt (by rw [card_erase_of_mem hx, ht_card]; omega)

end TopK

/-! ### Right Flushing Construction -/

section RightFlushDef

/-- Columns forbidden at height `y` during right flushing of `μ : NuPath ν` (the columns of all
non-leftmost nodes placed at heights strictly below `y`). -/
@[expose] def rightFlushForbidden {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) : ℕ → Finset ℕ
  | 0 => ∅
  | y + 1 =>
    if h : y < n + 1 then
      let forb := rightFlushForbidden μ y
      let row := topK (Finset.Icc 0 (TauCeti.prefixSum (y + 1) ν) \ forb)
        (μ.rowSteps ⟨y, h⟩ + 1)
      forb ∪ (if hne : row.Nonempty then row.erase (row.min' hne) else ∅)
    else rightFlushForbidden μ y

/-- Columns of the nodes placed at row `y : Fin (n + 1)` by right flushing `μ : NuPath ν`. -/
@[expose] def rightFlushRow {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (y : Fin (n + 1)) :
    Finset ℕ :=
  topK (Finset.Icc 0 (TauCeti.prefixSum (y.val + 1) ν) \ rightFlushForbidden μ y.val)
    (μ.rowSteps y + 1)

/-- At height `0`, no columns are forbidden. -/
@[simp, grind =] theorem rightFlushForbidden_zero {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) :
    rightFlushForbidden μ 0 = ∅ := rfl

/-- Definitional expansion of `rightFlushRow`. -/
theorem rightFlushRow_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (y : Fin (n + 1)) :
    rightFlushRow μ y =
      topK (Finset.Icc 0 (TauCeti.prefixSum (y.val + 1) ν) \ rightFlushForbidden μ y.val)
        (μ.rowSteps y + 1) := rfl

private lemma rightFlushForbidden_spec {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (k : ℕ) (hk : k ≤ n + 1) :
    (rightFlushForbidden μ k).card = TauCeti.prefixSum k μ.rowSteps ∧
      rightFlushForbidden μ k ⊆ Finset.Icc 1 (TauCeti.prefixSum k ν) := by
  induction k with
  | zero => simp [TauCeti.prefixSum_zero]
  | succ k ih =>
    have hk_lt : k < n + 1 := hk
    obtain ⟨hcard_k, hsub_k⟩ := ih (Nat.le_of_lt hk_lt)
    let y : Fin (n + 1) := ⟨k, hk_lt⟩
    let forb := rightFlushForbidden μ k
    let avail := Finset.Icc 0 (TauCeti.prefixSum (k + 1) ν) \ forb
    let row := topK avail (μ.rowSteps y + 1)
    have hmono : TauCeti.prefixSum k ν ≤ TauCeti.prefixSum (k + 1) ν :=
      TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ k)
    have hforb_sub_I : forb ⊆ Finset.Icc 0 (TauCeti.prefixSum (k + 1) ν) := fun x hx ↦
      mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp (hsub_k hx)).2.trans hmono⟩
    have havail_card : avail.card =
        TauCeti.prefixSum (k + 1) ν + 1 - TauCeti.prefixSum k μ.rowSteps := by
      rw [show avail = _ from rfl, card_sdiff_of_subset hforb_sub_I, Nat.card_Icc,
        tsub_zero, hcard_k]
    have hps_mu : TauCeti.prefixSum (k + 1) μ.rowSteps =
        TauCeti.prefixSum k μ.rowSteps + μ.rowSteps y :=
      TauCeti.prefixSum_succ hk_lt μ.rowSteps
    have hle_nu : TauCeti.prefixSum (k + 1) μ.rowSteps ≤ TauCeti.prefixSum (k + 1) ν :=
      μ.prefixSum_le y
    have hrow_le_avail : μ.rowSteps y + 1 ≤ avail.card := by omega
    have hrow_card : row.card = μ.rowSteps y + 1 := card_topK hrow_le_avail
    have hrow_ne : row.Nonempty := topK_nonempty (Nat.succ_pos _) hrow_le_avail
    have hstep_eq : rightFlushForbidden μ (k + 1) = forb ∪ row.erase (row.min' hrow_ne) := by
      rw [rightFlushForbidden, dite_eq_left hk_lt]; exact congrArg (forb ∪ ·) (dite_eq_left hrow_ne)
    rw [hstep_eq]
    have hdisj : Disjoint forb (row.erase (row.min' hrow_ne)) :=
      Finset.disjoint_left.mpr fun x hxf hxr ↦
        (mem_sdiff.mp (topK_subset avail _ (erase_subset _ _ hxr))).2 hxf
    refine ⟨?_, union_subset (fun x hx ↦ mem_Icc.mpr ⟨(mem_Icc.mp (hsub_k hx)).1,
        (mem_Icc.mp (hsub_k hx)).2.trans hmono⟩) (fun x hx ↦ ?_)⟩
    · rw [card_union_of_disjoint hdisj, card_erase_of_mem (row.min'_mem hrow_ne), hcard_k,
        hrow_card, hps_mu]; omega
    · have hmin_lt := lt_of_le_of_ne (row.min'_le x (erase_subset _ _ hx)) (mem_erase.mp hx).1.symm
      have hx_I := mem_Icc.mp (mem_sdiff.mp (topK_subset avail _ (erase_subset _ _ hx))).1
      exact mem_Icc.mpr ⟨by omega, hx_I.2⟩

/-- Cardinality of `rightFlushForbidden μ k` equals `TauCeti.prefixSum k μ.rowSteps` for
`k ≤ n + 1`. -/
theorem card_rightFlushForbidden {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    {k : ℕ} (hk : k ≤ n + 1) :
    (rightFlushForbidden μ k).card = TauCeti.prefixSum k μ.rowSteps :=
  (rightFlushForbidden_spec μ k hk).1

/-- For `k ≤ n + 1`, `rightFlushForbidden μ k` lies in `Finset.Icc 0 (TauCeti.prefixSum k ν)`. -/
theorem rightFlushForbidden_subset {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    {k : ℕ} (hk : k ≤ n + 1) :
    rightFlushForbidden μ k ⊆ Finset.Icc 0 (TauCeti.prefixSum k ν) := fun _ hx ↦
  mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp ((rightFlushForbidden_spec μ k hk).2 hx)).2⟩

/-- Every element of `rightFlushForbidden μ k` is strictly positive (`≥ 1`). -/
theorem pos_of_mem_rightFlushForbidden {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    {k x : ℕ} (hx : x ∈ rightFlushForbidden μ k) : 1 ≤ x := by
  induction k with
  | zero => simp at hx
  | succ k ih =>
    by_cases hk : k < n + 1
    · exact (mem_Icc.mp ((rightFlushForbidden_spec μ (k + 1) hk).2 hx)).1
    · rw [rightFlushForbidden, dite_eq_right hk] at hx; exact ih hx

/-- `rightFlushForbidden μ` is monotone with respect to row index. -/
theorem rightFlushForbidden_mono {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    {a b : ℕ} (hab : a ≤ b) : rightFlushForbidden μ a ⊆ rightFlushForbidden μ b := by
  refine monotone_nat_of_le_succ (fun k ↦ ?_) hab
  by_cases hk : k < n + 1
  · rw [rightFlushForbidden, dite_eq_left hk]; exact subset_union_left
  · rw [rightFlushForbidden, dite_eq_right hk]

/-- Every row `rightFlushRow μ y` lies in the available interval at height `y`. -/
theorem rightFlushRow_subset {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (y : Fin (n + 1)) :
    rightFlushRow μ y ⊆
      Finset.Icc 0 (TauCeti.prefixSum (y.val + 1) ν) \ rightFlushForbidden μ y.val :=
          topK_subset _ _

/-- Cardinality of `rightFlushRow μ y` equals `μ.rowSteps y + 1`. -/
theorem card_rightFlushRow {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (y : Fin (n + 1)) :
    (rightFlushRow μ y).card = μ.rowSteps y + 1 := by
  have hforb_sub : rightFlushForbidden μ y.val ⊆ Finset.Icc 0 (TauCeti.prefixSum (y.val + 1) ν) :=
    (rightFlushForbidden_subset μ (Nat.le_of_lt y.isLt)).trans fun _ hx ↦ mem_Icc.mpr
      ⟨(mem_Icc.mp hx).1, (mem_Icc.mp hx).2.trans
        (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ y.val))⟩
  have havail_card :
      (Finset.Icc 0 (TauCeti.prefixSum (y.val + 1) ν) \ rightFlushForbidden μ y.val).card =
        TauCeti.prefixSum (y.val + 1) ν + 1 - TauCeti.prefixSum y.val μ.rowSteps := by
    rw [card_sdiff_of_subset hforb_sub, Nat.card_Icc, tsub_zero,
      card_rightFlushForbidden μ (Nat.le_of_lt y.isLt)]
  have hps := TauCeti.prefixSum_succ y.isLt μ.rowSteps; rw [Fin.eta] at hps
  have hle := μ.prefixSum_le y
  exact card_topK (by rw [havail_card]; omega)

/-- Every row `rightFlushRow μ y` is nonempty. -/
theorem rightFlushRow_nonempty {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (y : Fin (n + 1)) :
    (rightFlushRow μ y).Nonempty :=
  Finset.card_pos.mp (by rw [card_rightFlushRow]; exact Nat.succ_pos _)

/-- Recursive step equation for `rightFlushForbidden` at `y.1 + 1`. -/
theorem rightFlushForbidden_succ {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (y : Fin (n + 1)) :
    rightFlushForbidden μ (y.val + 1) =
      rightFlushForbidden μ y.val ∪
        (rightFlushRow μ y).erase ((rightFlushRow μ y).min' (rightFlushRow_nonempty μ y)) := by
  rw [rightFlushForbidden, dite_eq_left y.isLt]
  exact congrArg (rightFlushForbidden μ y.val ∪ ·) (dite_eq_left (rightFlushRow_nonempty μ y))

/-- The node set produced by right flushing `μ` is maximal pairwise $\nu$-compatible inside
`ferrersFinset ν`. -/
theorem isMaximalCompatible_rightFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) :
    IsMaximalCompatible ν (ferrersFinset ν)
      (Finset.univ.biUnion fun y : Fin (n + 1) ↦ (rightFlushRow μ y).image (·, y.val)) := by
  let S := Finset.univ.biUnion fun y : Fin (n + 1) ↦ (rightFlushRow μ y).image (·, y.val)
  have hsub : S ⊆ ferrersFinset ν := fun p hp ↦ by
    rcases mem_biUnion.mp hp with ⟨y, _, hp_img⟩
    rcases mem_image.mp hp_img with ⟨x, hx, rfl⟩
    exact mem_ferrersFinset.mpr ⟨Nat.lt_succ_iff.mp y.isLt,
      (mem_Icc.mp (mem_sdiff.mp (rightFlushRow_subset μ y hx)).1).2⟩
  have hdisj :
      ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))).PairwiseDisjoint
        (fun y ↦ (rightFlushRow μ y).image (·, y.val)) := fun a _ b _ hab ↦
    Finset.disjoint_left.mpr fun p ha hb ↦ by
      rcases mem_image.mp ha with ⟨_, _, rfl⟩; rcases mem_image.mp hb with ⟨_, _, h2⟩
      exact hab (Fin.ext (congrArg Prod.snd h2).symm)
  have hcard : S.card = NuPath.eastCount ν + n + 1 := by
    dsimp only [S]; rw [card_biUnion hdisj]
    have hrow : ∀ y : Fin (n + 1),
        ((rightFlushRow μ y).image (·, y.val)).card = μ.rowSteps y + 1 := fun y ↦ by
      rw [card_image_of_injOn (fun _ _ _ _ h ↦ congrArg Prod.fst h), card_rightFlushRow]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, μ.sum_rowSteps]; omega
  have hcomp : IsPairwiseNuCompatible ν S := by
    have hcontra : ∀ p q : ℕ × ℕ, p ∈ S → q ∈ S → p.1 < q.1 → p.2 < q.2 →
        IsFerrersPoint ν (q.1, p.2) → False := by
      intro p q hp hq hx hy hbr
      rcases mem_biUnion.mp hp with ⟨y₁, _, hp_img⟩; rcases mem_image.mp hp_img with ⟨x₁, hx₁, rfl⟩
      rcases mem_biUnion.mp hq with ⟨y₂, _, hq_img⟩; rcases mem_image.mp hq_img with ⟨x₂, hx₂, rfl⟩
      have hx₂_nforb : x₂ ∉ rightFlushForbidden μ y₂.val :=
        (mem_sdiff.mp (rightFlushRow_subset μ y₂ hx₂)).2
      by_cases hx₂_row₁ : x₂ ∈ rightFlushRow μ y₁
      · have hne_min : x₂ ≠ (rightFlushRow μ y₁).min' (rightFlushRow_nonempty μ y₁) := by
          have := (rightFlushRow μ y₁).min'_le x₁ hx₁; dsimp only at hx; omega
        have hx₂_forb₁ : x₂ ∈ rightFlushForbidden μ (y₁.val + 1) := by
          rw [rightFlushForbidden_succ]; exact mem_union_right _ (mem_erase.mpr ⟨hne_min, hx₂_row₁⟩)
        exact hx₂_nforb (rightFlushForbidden_mono μ (Nat.succ_le_of_lt hy) hx₂_forb₁)
      · by_cases hx₂_forb₀ : x₂ ∈ rightFlushForbidden μ y₁.val
        · exact hx₂_nforb (rightFlushForbidden_mono μ hy.le hx₂_forb₀)
        · have hlt := lt_of_mem_topK_of_mem_sdiff hx₁ (mem_sdiff.mpr
            ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hbr.2⟩, hx₂_forb₀⟩, hx₂_row₁⟩)
          dsimp only at hx; omega
    intro p hp q hq; rw [nuCompatible_iff_corners (hsub hp) (hsub hq)]; rintro ⟨hord, hbr⟩
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [max_eq_right h1.le, min_eq_left h2.le] at hbr; exact hcontra p q hp hq h1 h2 hbr
    · rw [max_eq_left h1.le, min_eq_right h2.le] at hbr; exact hcontra q p hq hp h1 h2 hbr
  exact isMaximalCompatible_of_card_eq hsub hcomp hcard

namespace NuPath

/-- The right-flushed $\nu$-tree `μ.rightFlush` associated with `μ : NuPath ν`, built row-by-row
from `y = 0` to `n` using `rightFlushRow`. -/
@[expose] def rightFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) : NuTree ν where
  nodes := Finset.univ.biUnion fun y : Fin (n + 1) ↦ (rightFlushRow μ y).image (·, y.val)
  isMaximal := isMaximalCompatible_rightFlush μ

/-- Node set of `μ.rightFlush`. -/
theorem nodes_rightFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) :
    μ.rightFlush.nodes =
      Finset.univ.biUnion fun y : Fin (n + 1) ↦ (rightFlushRow μ y).image (·, y.val) := rfl

/-- Membership characterization for `μ.rightFlush`. -/
@[grind =] theorem mem_rightFlush_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (p : ℕ × ℕ) :
    p ∈ μ.rightFlush.nodes ↔
      ∃ h : p.2 ≤ n, p.1 ∈ rightFlushRow μ ⟨p.2, Nat.lt_succ_of_le h⟩ := by
  rw [nodes_rightFlush, mem_biUnion]
  exact ⟨fun ⟨y, _, hp_img⟩ ↦ by
      rcases mem_image.mp hp_img with ⟨x, hx, rfl⟩; exact ⟨Nat.lt_succ_iff.mp y.isLt, hx⟩,
    fun ⟨hp, hx⟩ ↦ ⟨⟨p.2, Nat.lt_succ_of_le hp⟩, mem_univ _, mem_image.mpr ⟨p.1, hx, rfl⟩⟩⟩

end NuPath

namespace NuTree

/-- Row `i` of `μ.rightFlush` is the image of `rightFlushRow μ i`. -/
theorem rowFinset_rightFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (i : Fin (n + 1)) :
    (μ.rightFlush).rowFinset i = (rightFlushRow μ i).image (·, i.val) := by
  ext ⟨x, y⟩; rw [rowFinset_def, mem_filter, NuPath.mem_rightFlush_iff, mem_image]
  constructor
  · rintro ⟨⟨_, hx⟩, rfl⟩; dsimp only at hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨_, hx', hxy⟩
    rcases Prod.mk.injEq .. |>.mp hxy with ⟨rfl, rfl⟩
    exact ⟨⟨Nat.lt_succ_iff.mp i.isLt, hx'⟩, rfl⟩

/-- The reduced row count of `μ.rightFlush` in row `i` equals `μ.rowSteps i`. -/
@[simp, grind =] theorem rowCount_rightFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (i : Fin (n + 1)) : (μ.rightFlush).rowCount i = μ.rowSteps i := by
  rw [rowCount_def, rowFinset_rightFlush,
    card_image_of_injOn (fun _ _ _ _ h ↦ congrArg Prod.fst h), card_rightFlushRow]; omega

/-- Leftmost column of `μ.rightFlush` in row `y` is `(rightFlushRow μ y).min' _`. -/
theorem leftmostCol_rightFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (y : Fin (n + 1)) :
    (μ.rightFlush).leftmostCol y =
      (rightFlushRow μ y).min' (rightFlushRow_nonempty μ y) := by
  rw [leftmostCol_def]; congr 1; ext x
  rw [rowFinset_rightFlush, mem_image]; simp only [mem_image, Prod.exists]
  exact ⟨fun ⟨a, _, ⟨u, hu, hab⟩, hax⟩ ↦ by
      have h1 : u = a := congrArg Prod.fst hab; rwa [← hax, ← h1],
    fun hx ↦ ⟨x, y.val, ⟨x, hx, rfl⟩, rfl⟩⟩

end NuTree

end RightFlushDef

/-! ### Left Flushing Inverse and Bijection -/

section LeftFlushAndBijection

namespace NuTree

/-- Prefix sum bound for `T.rowCount` from `card_filter_height_le_of_pairwise_nuCompatible`. -/
theorem prefixSum_rowCount_le {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (j : Fin (n + 1)) :
    TauCeti.prefixSum (j.val + 1) T.rowCount ≤ TauCeti.prefixSum (j.val + 1) ν := by
  have hbd := card_filter_height_le_of_pairwise_nuCompatible
    T.isMaximal.subset T.isMaximal.pairwise j.val
  have hpart : T.nodes.filter (fun p ↦ p.2 ≤ j.val) =
      (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < j.val + 1).biUnion T.rowFinset := by
    ext p; simp only [mem_filter, mem_biUnion, mem_univ, true_and, rowFinset_def]
    exact ⟨fun ⟨hp, hpj⟩ ↦ ⟨⟨p.2, Nat.lt_succ_of_le (T.snd_le hp)⟩, Nat.lt_succ_of_le hpj, hp, rfl⟩,
      fun ⟨i, hij, hp, hp2⟩ ↦ ⟨hp, by omega⟩⟩
  have hdisj :
      ((Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < j.val + 1) :
        Set (Fin (n + 1))).PairwiseDisjoint T.rowFinset := fun a _ b _ hab ↦
    Finset.disjoint_left.mpr fun p ha hb ↦ by
      rw [rowFinset_def, mem_filter] at ha hb; exact hab (Fin.ext (ha.2.symm.trans hb.2))
  have hcard_part : (T.nodes.filter fun p ↦ p.2 ≤ j.val).card =
      TauCeti.prefixSum (j.val + 1) T.rowCount + (j.val + 1) := by
    rw [hpart, card_biUnion hdisj]
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val < j.val + 1),
        (T.rowFinset i).card =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val < j.val + 1), T.rowCount i) +
        (Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val < j.val + 1)).card := by
      simp_rw [T.card_rowFinset, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < j.val + 1) =
        (Finset.range (j.val + 1)).attachFin (fun _ ha ↦
          lt_of_lt_of_le (Finset.mem_range.mp ha) j.isLt) := by ext i; simp
    rw [hsum, ← TauCeti.prefixSum_def, hfilt, Finset.card_attachFin, Finset.card_range]
  omega

/-- Left flushing map sending a $\nu$-tree `T` to the $\nu$-path with row steps `T.rowCount`. -/
@[expose] def leftFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) : NuPath ν where
  rowSteps := T.rowCount
  prefixSum_le := T.prefixSum_rowCount_le
  sum_eq := T.sum_rowCount.trans (NuPath.eastCount_def ν)

/-- Definitional expansion of `NuTree.leftFlush`. -/
theorem leftFlush_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) :
    T.leftFlush =
      ⟨T.rowCount, T.prefixSum_rowCount_le, T.sum_rowCount.trans (NuPath.eastCount_def ν)⟩ := rfl

/-- Row steps of `T.leftFlush` equal `T.rowCount`. -/
@[simp, grind =] theorem rowSteps_leftFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) :
    T.leftFlush.rowSteps = T.rowCount := rfl

/-- `NuTree.leftFlush` is a left inverse to `NuPath.rightFlush`. -/
@[simp, grind =] theorem leftFlush_rightFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) :
    (μ.rightFlush).leftFlush = μ := by
  ext i; rw [rowSteps_leftFlush, rowCount_rightFlush]

private lemma rowFinset_image_fst_card {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (y : Fin (n + 1)) :
    ((T.rowFinset y).image Prod.fst).card = T.rowCount y + 1 := by
  rw [← T.card_rowFinset y]
  refine card_image_of_injOn fun p hp q hq hfst ↦ ?_
  rw [mem_coe, rowFinset_def, mem_filter] at hp hq; exact Prod.ext hfst (hp.2.trans hq.2.symm)

private lemma rightFlushRow_leftFlush_of_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (y : Fin (n + 1))
    (hforb : rightFlushForbidden T.leftFlush y.val =
      (Finset.univ.filter fun y' : Fin (n + 1) ↦ y'.val < y.val).biUnion fun y' ↦
        ((T.rowFinset y').image Prod.fst).erase (T.leftmostCol y')) :
    rightFlushRow T.leftFlush y = (T.rowFinset y).image Prod.fst := by
  let forb := rightFlushForbidden T.leftFlush y.val
  rw [rightFlushRow_def, rowSteps_leftFlush]
  refine (eq_topK_of_subset_of_card_of_lt ?_ (rowFinset_image_fst_card T y) ?_).symm
  · intro x hx; rcases mem_image.mp hx with ⟨p, hp, rfl⟩
    rw [rowFinset_def, mem_filter] at hp
    have hpf := PaperLib.Combinatorics.mem_ferrersFinset.mp (T.mem_ferrersFinset hp.1)
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, by simpa [hp.2] using hpf.2⟩, fun hxf ↦ ?_⟩
    rw [hforb, mem_biUnion] at hxf; rcases hxf with ⟨y', hy', hxy'⟩
    simp only [mem_filter, mem_univ, true_and] at hy'
    rw [mem_erase, mem_image] at hxy'; rcases hxy' with ⟨hne, q, hq, hqx⟩
    rw [rowFinset_def, mem_filter] at hq
    have hq_left : T.leftmostCol y' < p.1 := by
      have := T.leftmostCol_le y' hq.1 hq.2; omega
    let xFin : Fin (NuPath.eastCount ν) := ⟨p.1 - 1, by have := T.fst_le hp.1; omega⟩
    have hxFin : xFin.val + 1 = p.1 := by dsimp [xFin]; omega
    have hq_eq : q = (xFin.val + 1, y'.val) := Prod.ext (by omega) hq.2
    have hhv : T.heightVec xFin = y'.val := (T.heightVec_eq_iff xFin y'.val).mpr
      ⟨hq_eq ▸ hq.1, (T.leftmostCol y', y'.val), T.leftmostCol_mem y', rfl, by omega⟩
    have hle := T.snd_le_heightVec hp.1 (by omega)
    change p.2 ≤ T.heightVec xFin at hle; omega
  · intro x hx x' hx'
    rw [mem_image] at hx; rcases hx with ⟨p, hp, rfl⟩
    rw [rowFinset_def, mem_filter] at hp
    rw [mem_sdiff, mem_sdiff, mem_Icc, mem_image] at hx'
    rcases hx' with ⟨⟨⟨_, hx'_bd⟩, hx'_nforb⟩, hx'_nrows⟩
    by_contra hle; push Not at hle
    have hx'_notT : (x', y.val) ∉ T.nodes := fun hmem ↦
      hx'_nrows ⟨(x', y.val), by rw [rowFinset_def, mem_filter]; exact ⟨hmem, rfl⟩, rfl⟩
    have hlt : p.1 < x' := lt_of_le_of_ne hle fun heq ↦ hx'_notT (heq ▸ hp.2 ▸ hp.1)
    have hx'_fer : (x', y.val) ∈ ferrersFinset ν :=
      PaperLib.Combinatorics.mem_ferrersFinset.mpr ⟨Nat.lt_succ_iff.mp y.isLt, hx'_bd⟩
    obtain ⟨s, hsT, hincomp⟩ := T.isMaximal.exists_incompatible_of_notMem hx'_fer hx'_notT
    rw [nuIncompatible_iff_corners hx'_fer (T.mem_ferrersFinset hsT)] at hincomp
    rcases hincomp with ⟨h12, hbr⟩
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hincomp_ps : NuIncompatible ν p s := by
        rw [nuIncompatible_iff_corners (T.mem_ferrersFinset hp.1) (T.mem_ferrersFinset hsT)]
        refine ⟨Or.inl ⟨hlt.trans h1, by omega⟩, ?_⟩
        rw [max_eq_right (hlt.trans h1).le, min_eq_left (by omega)]
        simpa [max_eq_right h1.le, min_eq_left h2.le, hp.2] using hbr
      exact T.compatible hp.1 hsT hincomp_ps
    · have hx'_ec : x' ≤ NuPath.eastCount ν :=
        isFerrersPoint_fst_le_eastCount (PaperLib.Combinatorics.mem_ferrersFinset.mp hx'_fer)
      let xFin : Fin (NuPath.eastCount ν) := ⟨x' - 1, by omega⟩
      have hx1 : xFin.val + 1 = x' := by dsimp [xFin]; omega
      let y' := T.heightVec xFin
      have hy'_mem : (x', y') ∈ T.nodes := hx1 ▸ T.heightVec_mem xFin
      rcases lt_trichotomy y' y.val with hy_lt | hy_eq | hy_gt
      · let yf : Fin (n + 1) := ⟨y', Nat.lt_succ_of_le (T.heightVec_le xFin)⟩
        have hx'_forb : x' ∈ forb := by
          dsimp only [forb]; rw [hforb, mem_biUnion]
          refine ⟨yf, mem_filter.mpr ⟨mem_univ _, hy_lt⟩, mem_erase.mpr ⟨?_, ?_⟩⟩
          · exact (T.leftmostCol_heightVec_lt xFin).ne' |> fun h ↦ by simpa [hx1, yf] using h
          · exact mem_image.mpr ⟨(x', y'), by
              rw [rowFinset_def, mem_filter]; exact ⟨hy'_mem, rfl⟩, rfl⟩
        exact hx'_nforb hx'_forb
      · exact hx'_notT (hy_eq ▸ hy'_mem)
      · have hincomp_sy : NuIncompatible ν s (x', y') := by
          rw [nuIncompatible_iff_corners (T.mem_ferrersFinset hsT) (T.mem_ferrersFinset hy'_mem)]
          refine ⟨Or.inl ⟨h1, h2.trans hy_gt⟩, ?_⟩
          rw [max_eq_right h1.le, min_eq_left (h2.trans hy_gt).le]
          simpa [max_eq_left h1.le, min_eq_right h2.le] using hbr
        exact T.compatible hsT hy'_mem hincomp_sy

private lemma rightFlushForbidden_leftFlush_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (k : ℕ) :
    rightFlushForbidden T.leftFlush k =
      (Finset.univ.filter fun y : Fin (n + 1) ↦ y.val < k).biUnion fun y ↦
        ((T.rowFinset y).image Prod.fst).erase (T.leftmostCol y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < n + 1
    · let y : Fin (n + 1) := ⟨k, hk⟩
      have hrow := rightFlushRow_leftFlush_of_eq T y ih
      have hm : (rightFlushRow T.leftFlush y).min' (rightFlushRow_nonempty T.leftFlush y) =
          T.leftmostCol y := by rw [T.leftmostCol_def]; congr 1
      change rightFlushForbidden T.leftFlush (y.val + 1) = _
      rw [rightFlushForbidden_succ, ih, hm]; ext z
      simp only [mem_union, mem_erase, hrow, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ h.elim (fun ⟨y', hy', hyz⟩ ↦ ⟨y', Nat.lt_succ_of_lt hy', hyz⟩)
          fun ⟨hne, hz⟩ ↦ ⟨y, Nat.lt_succ_self k, hne, hz⟩,
        fun ⟨y', hy', hne, hz⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hy').elim
          (fun hlt ↦ Or.inl ⟨y', hlt, hne, hz⟩)
          fun heq ↦ Or.inr ⟨(Fin.ext heq : y' = y) ▸ hne, (Fin.ext heq : y' = y) ▸ hz⟩⟩
    · rw [rightFlushForbidden, dite_eq_right hk, ih]
      congr 1; ext y'; simp only [mem_filter, mem_univ, true_and]; have := y'.isLt; omega

/-- `NuPath.rightFlush` is a left inverse to `NuTree.leftFlush`. -/
@[simp, grind =] theorem rightFlush_leftFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) :
    T.leftFlush.rightFlush = T := by
  ext p; rw [NuPath.mem_rightFlush_iff]
  constructor
  · rintro ⟨hp, hx⟩
    let y : Fin (n + 1) := ⟨p.2, Nat.lt_succ_of_le hp⟩
    rw [rightFlushRow_leftFlush_of_eq T y
        (rightFlushForbidden_leftFlush_eq T y.val), mem_image] at hx
    rcases hx with ⟨q, hq, hqx⟩; rw [rowFinset_def, mem_filter] at hq
    exact (Prod.ext hqx.symm hq.2.symm) ▸ hq.1
  · intro hp; let y : Fin (n + 1) := ⟨p.2, Nat.lt_succ_of_le (T.snd_le hp)⟩
    refine ⟨T.snd_le hp, ?_⟩
    rw [rightFlushRow_leftFlush_of_eq T y (rightFlushForbidden_leftFlush_eq T y.val), mem_image]
    exact ⟨p, by rw [rowFinset_def, mem_filter]; exact ⟨hp, rfl⟩, rfl⟩

/-- Characterization of membership in `rightFlushForbidden T.leftFlush k` via `T.heightVec`. -/
theorem mem_rightFlushForbidden_leftFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (k x : ℕ) :
    x ∈ rightFlushForbidden T.leftFlush k ↔
      ∃ x' : Fin (NuPath.eastCount ν), x = x'.val + 1 ∧ T.heightVec x' < k := by
  rw [rightFlushForbidden_leftFlush_eq, mem_biUnion]
  constructor
  · rintro ⟨y, hy, hx⟩; simp only [mem_filter, mem_univ, true_and] at hy
    rw [mem_erase, mem_image] at hx; rcases hx with ⟨hne, p, hp, rfl⟩
    rw [rowFinset_def, mem_filter] at hp
    have hlt := lt_of_le_of_ne (T.leftmostCol_le y hp.1 hp.2) hne.symm
    let x' : Fin (NuPath.eastCount ν) := ⟨p.1 - 1, by have := T.fst_le hp.1; omega⟩
    have hx'1 : x'.val + 1 = p.1 := by dsimp [x']; omega
    have hp_eq : p = (x'.val + 1, y.val) := Prod.ext hx'1.symm hp.2
    have hhv : T.heightVec x' = y.val := (T.heightVec_eq_iff x' y.val).mpr
      ⟨hp_eq ▸ hp.1, (T.leftmostCol y, y.val), T.leftmostCol_mem y, rfl, by omega⟩
    exact ⟨x', hx'1.symm, hhv ▸ hy⟩
  · rintro ⟨x', rfl, hx'⟩
    exact ⟨⟨T.heightVec x', Nat.lt_succ_of_le (T.heightVec_le x')⟩,
      mem_filter.mpr ⟨mem_univ _, hx'⟩, mem_erase.mpr ⟨(T.leftmostCol_heightVec_lt x').ne',
        mem_image.mpr ⟨_, by rw [rowFinset_def, mem_filter]; exact ⟨T.heightVec_mem x', rfl⟩, rfl⟩⟩⟩

end NuTree

namespace NuPath

/-- Canonical right flushing bijection `NuPath ν ≃ NuTree ν`. -/
@[expose] def rightFlushEquiv {n : ℕ} (ν : Fin (n + 1) → ℕ) : NuPath ν ≃ NuTree ν where
  toFun := rightFlush
  invFun := NuTree.leftFlush
  left_inv := NuTree.leftFlush_rightFlush
  right_inv := NuTree.rightFlush_leftFlush

/-- Forward evaluation of `NuPath.rightFlushEquiv`. -/
@[simp, grind =] theorem rightFlushEquiv_apply {n : ℕ} (ν : Fin (n + 1) → ℕ) (μ : NuPath ν) :
    rightFlushEquiv ν μ = μ.rightFlush := rfl

/-- Inverse evaluation of `NuPath.rightFlushEquiv`. -/
@[simp, grind =] theorem rightFlushEquiv_symm_apply {n : ℕ} (ν : Fin (n + 1) → ℕ) (T : NuTree ν) :
    (rightFlushEquiv ν).symm T = T.leftFlush := rfl

/-- `NuPath.rightFlush` is injective. -/
theorem rightFlush_injective {n : ℕ} {ν : Fin (n + 1) → ℕ} :
    Function.Injective (rightFlush (ν := ν)) :=
  (rightFlushEquiv ν).injective

end NuPath

/-- `NuTree.leftFlush` is injective. -/
theorem NuTree.leftFlush_injective {n : ℕ} {ν : Fin (n + 1) → ℕ} :
    Function.Injective (NuTree.leftFlush (ν := ν)) :=
  (NuPath.rightFlushEquiv ν).symm.injective

end LeftFlushAndBijection

/-! ### Open Columns, Rotation Compatibility, and Order Isomorphism -/

section OpenColsAndOrderIso

namespace NuTree

/-- Open columns `x ∈ [1, TauCeti.prefixSum (y.1 + 1) ν]` of `T : NuTree ν` at height
`y : Fin (n + 1)`: those columns whose unique non-leftmost node lies strictly above `y.1`. -/
@[expose] def openCols {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (y : Fin (n + 1)) : Finset ℕ :=
  (Finset.Icc 1 (TauCeti.prefixSum (y.val + 1) ν)).filter fun x ↦
    if h : x - 1 < NuPath.eastCount ν then y.val < T.heightVec ⟨x - 1, h⟩ else False

/-- Definitional expansion of `NuTree.openCols`. -/
theorem openCols_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (y : Fin (n + 1)) :
    T.openCols y = (Finset.Icc 1 (TauCeti.prefixSum (y.val + 1) ν)).filter fun x ↦
      if h : x - 1 < NuPath.eastCount ν then y.val < T.heightVec ⟨x - 1, h⟩ else False := rfl

private lemma prefixSum_le_eastCount_fin {n : ℕ} (ν : Fin (n + 1) → ℕ) (y : Fin (n + 1)) :
    TauCeti.prefixSum (y.val + 1) ν ≤ NuPath.eastCount ν := by
  rw [NuPath.eastCount_def, ← TauCeti.prefixSum_of_le (k := n + 1) le_rfl ν]
  exact TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) y.isLt

/-- Membership characterization for `NuTree.openCols`. -/
@[simp, grind =] theorem mem_openCols {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (y : Fin (n + 1)) (x : ℕ) :
    x ∈ T.openCols y ↔
      1 ≤ x ∧ x ≤ TauCeti.prefixSum (y.val + 1) ν ∧
        ∃ hx : x - 1 < NuPath.eastCount ν, y.val < T.heightVec ⟨x - 1, hx⟩ := by
  rw [openCols_def, mem_filter, mem_Icc]
  have hps_le := prefixSum_le_eastCount_fin ν y
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hif⟩
    have hx_lt : x - 1 < NuPath.eastCount ν := by omega
    rw [dite_eq_left hx_lt] at hif; exact ⟨hx1, hx2, hx_lt, hif⟩
  · rintro ⟨hx1, hx2, hx_lt, hlt⟩
    refine ⟨⟨hx1, hx2⟩, ?_⟩; rw [dite_eq_left hx_lt]; exact hlt

/-- `T.openCols y` is the complement of `rightFlushForbidden T.leftFlush (y.1 + 1)` inside
`Finset.Icc 1 (TauCeti.prefixSum (y.1 + 1) ν)`. -/
theorem openCols_eq_sdiff {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (y : Fin (n + 1)) :
    T.openCols y =
      Finset.Icc 1 (TauCeti.prefixSum (y.val + 1) ν) \ rightFlushForbidden T.leftFlush (y.val +
          1) := by
  ext x; rw [mem_openCols, mem_sdiff, mem_Icc, mem_rightFlushForbidden_leftFlush]
  have hps_le := prefixSum_le_eastCount_fin ν y
  constructor
  · rintro ⟨hx1, hx2, hx_lt, hlt⟩
    refine ⟨⟨hx1, hx2⟩, fun ⟨x', hxeq, hx'⟩ ↦ ?_⟩
    have hfx : (⟨x - 1, hx_lt⟩ : Fin (NuPath.eastCount ν)) = x' := Fin.ext (by dsimp only; omega)
    rw [← hfx] at hx'; omega
  · rintro ⟨⟨hx1, hx2⟩, hnot⟩
    have hx_lt : x - 1 < NuPath.eastCount ν := by omega
    refine ⟨hx1, hx2, hx_lt, ?_⟩; by_contra hle; push Not at hle
    exact hnot ⟨⟨x - 1, hx_lt⟩, by dsimp only; omega, Nat.lt_succ_of_le hle⟩

/-- Cardinality of `T.openCols y` equals
`TauCeti.prefixSum (y.1 + 1) ν - TauCeti.prefixSum (y.1 + 1) T.rowCount`. -/
theorem card_openCols {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν) (y : Fin (n + 1)) :
    (T.openCols y).card =
      TauCeti.prefixSum (y.val + 1) ν - TauCeti.prefixSum (y.val + 1) T.rowCount := by
  rw [openCols_eq_sdiff, card_sdiff_of_subset
    (rightFlushForbidden_spec T.leftFlush (y.val + 1) y.isLt).2,
    Nat.card_Icc, add_tsub_cancel_right,
    card_rightFlushForbidden T.leftFlush y.isLt, rowSteps_leftFlush]

/-- Cardinality of `(μ.rightFlush).openCols y` equals the $\nu$-altitude of `μ` at row-end `y`. -/
theorem openCols_card {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (y : Fin (n + 1)) :
    ((μ.rightFlush).openCols y).card =
      (nuAltitude ν ((TauCeti.prefixSum (y.val + 1) μ.rowSteps : ℕ) : ℤ) y.val).toNat := by
  have hrc : μ.rightFlush.rowCount = μ.rowSteps := funext (rowCount_rightFlush μ)
  rw [card_openCols, hrc, nuAltitude_def]
  have hle := μ.prefixSum_le y; omega

/-- Cast cardinality of `T.openCols y` equals the row-end $\nu$-altitude `nuEndAlt T.leftFlush y`.
-/
theorem openCols_card_eq_nuEndAlt {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (y : Fin (n + 1)) :
    ((T.openCols y).card : ℤ) = nuEndAlt T.leftFlush y := by
  rw [card_openCols, ← rowSteps_leftFlush, nuEndAlt_def, nuAltitude_def]
  have hle := T.leftFlush.prefixSum_le y; omega

end NuTree

private lemma openCols_sub_of_nw {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p q r : ℕ × ℕ} (hp : p ∈ T.nodes) (hq : q ∈ T.nodes) (hr : r ∈ T.nodes)
    (hpx : p.1 = q.1) (hpy : q.2 < p.2) (hry : r.2 = q.2) (hrx : q.1 < r.1)
    (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r}) :
    let y₀ : Fin (n + 1) := ⟨q.2, Nat.lt_succ_of_le (T.snd_le hq)⟩
    let s : Fin (n + 1) := ⟨p.2, Nat.lt_succ_of_le (T.snd_le hp)⟩
    T.openCols s ⊆ T.openCols y₀ ∧
      ∀ t : Fin (n + 1), y₀ < t → t < s → T.openCols y₀ ⊂ T.openCols t := by
  intro y₀ s
  have hqf := PaperLib.Combinatorics.mem_ferrersFinset.mp (T.mem_ferrersFinset hq)
  have hp2 : p.2 ≤ n := T.snd_le hp
  have hr2 : r.2 ≤ n := T.snd_le hr
  constructor
  · intro x hx; rw [NuTree.mem_openCols] at hx ⊢
    rcases hx with ⟨hx1, hx_bd, hx_lt, hlt⟩
    let xFin : Fin (NuPath.eastCount ν) := ⟨x - 1, hx_lt⟩
    have huT : (x, T.heightVec xFin) ∈ T.nodes := by
      simpa [xFin, show x - 1 + 1 = x by omega] using T.heightVec_mem xFin
    have hlt' : p.2 < T.heightVec xFin := hlt
    have hx_le_p : x ≤ p.1 := by
      by_contra hgt; push Not at hgt
      have hincomp : NuIncompatible ν p (x, T.heightVec xFin) := by
        rw [nuIncompatible_iff_corners (T.mem_ferrersFinset hp) (T.mem_ferrersFinset huT)]
        refine ⟨Or.inl ⟨hgt, hlt'⟩, ?_⟩
        rw [max_eq_right hgt.le, min_eq_left hlt'.le]; exact ⟨hp2, hx_bd⟩
      exact T.compatible hp huT hincomp
    exact ⟨hx1, hx_le_p.trans (hpx ▸ hqf.2), hx_lt, hpy.trans hlt'⟩
  · intro t hyt hts
    have hyt' : q.2 < t.val := hyt
    have hts' : t.val < p.2 := hts
    have hsub : T.openCols y₀ ⊆ T.openCols t := by
      intro x hx; rw [NuTree.mem_openCols] at hx ⊢
      rcases hx with ⟨hx1, hx_bd, hx_lt, hlt⟩
      have hlt' : q.2 < T.heightVec ⟨x - 1, hx_lt⟩ := hlt
      refine ⟨hx1, hx_bd.trans (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _)
        (Nat.add_le_add_right hyt'.le 1)), hx_lt, ?_⟩
      by_contra hle; push Not at hle
      let xFin : Fin (NuPath.eastCount ν) := ⟨x - 1, hx_lt⟩
      let u : ℕ × ℕ := (x, T.heightVec xFin)
      have huT : u ∈ T.nodes := by
        simpa [u, xFin, show x - 1 + 1 = x by omega] using T.heightVec_mem xFin
      have hu_lt_p : u.2 < p.2 := by dsimp [u, xFin]; omega
      have hq_lt_u : q.2 < u.2 := hlt'
      have hrect_mem_of : q.1 ≤ x → x ≤ r.1 → u ∈ T.nodes ∩ rectFinset p r := fun h1 h2 ↦ by
        refine mem_inter.mpr ⟨huT, mem_rectFinset.mpr ?_⟩
        rw [min_eq_left (by omega), max_eq_right (by omega),
          min_eq_right (by omega), max_eq_left (by omega)]
        exact ⟨by dsimp [u]; omega, by dsimp [u]; exact h2, by omega, hu_lt_p.le⟩
      rcases lt_trichotomy x q.1 with hxq | hxq | hxq
      · have hincomp : NuIncompatible ν u p := by
          rw [nuIncompatible_iff_corners (T.mem_ferrersFinset huT) (T.mem_ferrersFinset hp)]
          refine ⟨Or.inl ⟨by dsimp [u]; omega, hu_lt_p⟩, ?_⟩
          dsimp only [u]; rw [max_eq_right (by omega : x ≤ p.1), min_eq_left hu_lt_p.le]
          exact (hqf.mono_up hq_lt_u.le (T.snd_le huT)).mono_left (by rw [hpx])
        exact T.compatible huT hp hincomp
      · have hmem := hrect (hrect_mem_of hxq.ge (by omega))
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> omega
      · rcases le_or_gt x r.1 with hxr | hxr
        · have hmem := hrect (hrect_mem_of hxq.le hxr)
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl <;> omega
        · have hincomp : NuIncompatible ν r u := by
            rw [nuIncompatible_iff_corners (T.mem_ferrersFinset hr) (T.mem_ferrersFinset huT)]
            refine ⟨Or.inl ⟨by dsimp [u]; exact hxr, by omega⟩, ?_⟩
            dsimp only [u, xFin]
            rw [max_eq_right hxr.le, min_eq_left (by omega)]
            exact ⟨hr2, by rw [hry]; exact hx_bd⟩
          exact T.compatible hr huT hincomp
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
    let xt := T.leftmostCol t
    have hutT : (xt, t.val) ∈ T.nodes := T.leftmostCol_mem t
    have hq_lt_xt : q.1 < xt := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | hheq
      · have hincomp : NuIncompatible ν (xt, t.val) p := by
          rw [nuIncompatible_iff_corners (T.mem_ferrersFinset hutT) (T.mem_ferrersFinset hp)]
          refine ⟨Or.inl ⟨by dsimp; omega, hts'⟩, ?_⟩
          rw [max_eq_right (by dsimp; omega), min_eq_left hts'.le]
          exact (hqf.mono_up hyt'.le (Nat.lt_succ_iff.mp t.isLt)).mono_left (by rw [hpx])
        exact T.compatible hutT hp hincomp
      · have hrect_mem : (xt, t.val) ∈ T.nodes ∩ rectFinset p r := by
          refine mem_inter.mpr ⟨hutT, mem_rectFinset.mpr ?_⟩
          rw [min_eq_left (by omega), max_eq_right (by omega),
            min_eq_right (by omega), max_eq_left (by omega)]
          exact ⟨by omega, by omega, by omega, hts'.le⟩
        have hmem := hrect hrect_mem
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · have := congrArg Prod.snd h1; omega
        · have := congrArg Prod.snd h2; omega
        · have := congrArg Prod.fst h3; omega
    have hxt_open : xt ∈ T.openCols t := by
      rw [NuTree.mem_openCols]
      have hx_lt : xt - 1 < NuPath.eastCount ν := by have := T.fst_le hutT; omega
      exact ⟨by omega, T.leftmostCol_le_prefixSum t, hx_lt,
        T.snd_lt_heightVec_of_eq_leftmostCol hutT (by omega) rfl⟩
    rw [← heq, NuTree.mem_openCols] at hxt_open
    have hincomp : NuIncompatible ν q (xt, t.val) := by
      rw [nuIncompatible_iff_corners (T.mem_ferrersFinset hq) (T.mem_ferrersFinset hutT)]
      refine ⟨Or.inl ⟨hq_lt_xt, hyt'⟩, ?_⟩
      rw [max_eq_right hq_lt_xt.le, min_eq_left hyt'.le]
      exact ⟨hqf.1, hxt_open.2.1⟩
    exact T.compatible hq hutT hincomp

private lemma card_rowFinset_rotateNW {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p q r : ℕ × ℕ} (hp : p ∈ T.nodes) (hq : q ∈ T.nodes) (hr : r ∈ T.nodes)
    (hpx : p.1 = q.1) (hpy : q.2 < p.2) (hry : r.2 = q.2) (hrx : q.1 < r.1)
    (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r}) (i : Fin (n + 1)) :
    let y₀ : Fin (n + 1) := ⟨q.2, Nat.lt_succ_of_le (T.snd_le hq)⟩
    let s : Fin (n + 1) := ⟨p.2, Nat.lt_succ_of_le (T.snd_le hp)⟩
    ((T.rotateNW hp hq hr hpx hpy hry hrx hrect).rowFinset i).card =
      if i = y₀ then (T.rowFinset y₀).card - 1
      else if i = s then (T.rowFinset s).card + 1 else (T.rowFinset i).card := by
  intro y₀ s
  have hq'_not : (r.1, p.2) ∉ T.nodes := NuTree.notMem_ne_of_rotation_nw T hpx hpy hry hrx hrect
  have hrow' : (T.rotateNW hp hq hr hpx hpy hry hrx hrect).rowFinset i =
      if i = s then insert (r.1, p.2) (T.rowFinset s)
      else if i = y₀ then (T.rowFinset y₀).erase q else T.rowFinset i := by
    ext u; rw [NuTree.rowFinset_def, NuTree.nodes_rotateNW]
    by_cases his : i = s
    · subst his; rw [ite_eq_left rfl, mem_insert, mem_filter, mem_insert, mem_erase,
        NuTree.rowFinset_def, mem_filter]
      constructor
      · rintro ⟨(rfl | ⟨_, huT⟩), huy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨huT, huy⟩
      · rintro (rfl | ⟨huT, huy⟩)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr ⟨fun h ↦ by subst h; dsimp [s] at huy; omega, huT⟩, huy⟩
    · rw [ite_eq_right his]
      by_cases hiy : i = y₀
      · subst hiy; rw [ite_eq_left rfl, mem_filter, mem_insert, mem_erase, mem_erase,
          NuTree.rowFinset_def, mem_filter]
        exact ⟨fun ⟨h, huy⟩ ↦ h.elim (fun h' ↦ by rw [h'] at huy; dsimp [y₀, s] at *; omega)
            fun ⟨huq, huT⟩ ↦ ⟨huq, huT, huy⟩,
          fun ⟨huq, huT, huy⟩ ↦ ⟨Or.inr ⟨huq, huT⟩, huy⟩⟩
      · rw [ite_eq_right hiy, mem_filter, mem_insert, mem_erase, NuTree.rowFinset_def, mem_filter]
        constructor
        · rintro ⟨(rfl | ⟨_, huT⟩), huy⟩
          · exact absurd (Fin.ext huy.symm) his
          · exact ⟨huT, huy⟩
        · rintro ⟨huT, huy⟩
          exact ⟨Or.inr ⟨fun huq ↦ hiy (Fin.ext (by rw [huq] at huy; exact huy.symm)), huT⟩, huy⟩
  rw [hrow']
  have hne : s ≠ y₀ := Fin.ne_of_val_ne (by dsimp [s, y₀]; omega)
  by_cases hiy : i = y₀
  · subst hiy; rw [ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl,
      card_erase_of_mem (by rw [NuTree.rowFinset_def, mem_filter]; exact ⟨hq, rfl⟩)]
  · rw [ite_eq_right hiy]
    by_cases his : i = s
    · subst his; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hiy, card_insert_of_notMem
        (by rw [NuTree.rowFinset_def, mem_filter]; exact fun h ↦ hq'_not h.1)]
    · rw [ite_eq_right his, ite_eq_right his, ite_eq_right hiy]

private lemma leftFlush_rotateNW {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p q r : ℕ × ℕ} (hp : p ∈ T.nodes) (hq : q ∈ T.nodes) (hr : r ∈ T.nodes)
    (hpx : p.1 = q.1) (hpy : q.2 < p.2) (hry : r.2 = q.2) (hrx : q.1 < r.1)
    (hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r}) :
    let y₀ : Fin n := ⟨q.2, lt_of_lt_of_le hpy (T.snd_le hp)⟩
    let hk : 1 ≤ T.leftFlush.rowSteps y₀.castSucc := by
      rw [NuTree.rowSteps_leftFlush, NuTree.rowCount_def]
      have hcard : 2 ≤ (T.rowFinset y₀.castSucc).card :=
        Finset.one_lt_card.mpr ⟨q, mem_filter.mpr ⟨hq, rfl⟩, r, mem_filter.mpr ⟨hr, hry⟩,
          fun h ↦ by have := congrArg Prod.fst h; omega⟩
      omega
    (T.rotateNW hp hq hr hpx hpy hry hrx hrect).leftFlush = T.leftFlush.nuRotate y₀ hk := by
  intro y₀ hk
  let s : Fin (n + 1) := ⟨p.2, Nat.lt_succ_of_le (T.snd_le hp)⟩
  have hsub := openCols_sub_of_nw T hp hq hr hpx hpy hry hrx hrect
  have hexc : nuExcursionEndRow T.leftFlush y₀ = s := by
    refine (nuExcursionEndRow_eq_iff T.leftFlush y₀).mpr ⟨hpy, ?_, ?_⟩
    · have h1 := T.openCols_card_eq_nuEndAlt s
      have h2 := T.openCols_card_eq_nuEndAlt y₀.castSucc
      have hc := Finset.card_le_card hsub.1
      change (T.openCols s).card ≤ (T.openCols y₀.castSucc).card at hc; omega
    · intro t hyt hts
      have h1 := T.openCols_card_eq_nuEndAlt y₀.castSucc
      have h2 := T.openCols_card_eq_nuEndAlt t
      have hc := Finset.card_lt_card (hsub.2 t hyt hts)
      change (T.openCols y₀.castSucc).card < (T.openCols t).card at hc; omega
  have hrow_card := card_rowFinset_rotateNW T hp hq hr hpx hpy hry hrx hrect
  ext i
  rw [NuTree.rowSteps_leftFlush, NuPath.rowSteps_nuRotate, hexc, NuTree.rowSteps_leftFlush,
    NuTree.rowCount_def, hrow_card i, NuTree.rowCount_def, NuTree.rowCount_def, NuTree.rowCount_def]
  have h1 := (T.rowFinset_nonempty s).card_pos
  have hy_eq : (⟨q.2, Nat.lt_succ_of_le (T.snd_le hq)⟩ : Fin (n + 1)) = y₀.castSucc := rfl
  have hs_eq : (⟨p.2, Nat.lt_succ_of_le (T.snd_le hp)⟩ : Fin (n + 1)) = s := rfl
  rw [hy_eq, hs_eq]
  split_ifs <;> omega

/-- `NuTree.leftFlush` sends any $\nu$-tree rotation `RotationStep T T'` to a classical
$\nu$-rotation `NuPath.NuRotationStep`. -/
theorem NuTree.nuRotationStep_leftFlush_of_rotationStep {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {T T' : NuTree ν} (h : RotationStep T T') :
    NuPath.NuRotationStep T.leftFlush T'.leftFlush := by
  rcases (rotationStep_iff_nw T T').mp h with
    ⟨p, q, r, hp, hq, hr, hpx, hpy, hry, hrx, hrect, hT'⟩
  have hT'_eq : T' = T.rotateNW hp hq hr hpx hpy hry hrx hrect :=
    NuTree.ext (hT'.trans (T.nodes_rotateNW hp hq hr hpx hpy hry hrx hrect).symm)
  subst hT'_eq
  exact ⟨⟨q.2, lt_of_lt_of_le hpy (T.snd_le hp)⟩, _,
    leftFlush_rotateNW T hp hq hr hpx hpy hry hrx hrect⟩

private lemma empty_rect_of_min_nw {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    {p q r : ℕ × ℕ} (hq : q ∈ T.nodes) (hr : r ∈ T.nodes)
    (hpx : p.1 = q.1) (hpy : q.2 < p.2) (hry : r.2 = q.2) (hrx : q.1 < r.1)
    (hp_min : ∀ u ∈ T.nodes, u.1 = q.1 → q.2 < u.2 → p.2 ≤ u.2)
    (hr_min : ∀ u ∈ T.nodes, u.2 = q.2 → q.1 < u.1 → r.1 ≤ u.1) :
    T.nodes ∩ rectFinset p r ⊆ {p, q, r} := by
  intro u hu; rw [mem_inter, mem_rectFinset] at hu; rcases hu with ⟨huT, hurect⟩
  rw [min_eq_left (by omega), max_eq_right (by omega),
    min_eq_right (by omega), max_eq_left (by omega), hpx, hry] at hurect
  rcases eq_or_lt_of_le hurect.1 with hu1 | hu1
  · rcases eq_or_lt_of_le hurect.2.2.1 with hu2 | hu2
    · have huq : u = q := Prod.ext (by omega) (by omega)
      rw [huq]; exact mem_insert_of_mem (mem_insert_self _ _)
    · have hup : u = p :=
        Prod.ext (by omega) (le_antisymm hurect.2.2.2 (hp_min u huT (by omega) hu2))
      rw [hup]; exact mem_insert_self _ _
  · rcases eq_or_lt_of_le hurect.2.2.1 with hu2 | hu2
    · have hur : u = r :=
        Prod.ext (le_antisymm hurect.2.1 (hr_min u huT (by omega) hu1)) (by omega)
      rw [hur]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    · have hincomp : NuIncompatible ν q u := by
        rw [nuIncompatible_iff_corners (T.mem_ferrersFinset hq) (T.mem_ferrersFinset huT)]
        refine ⟨Or.inl ⟨hu1, hu2⟩, ?_⟩
        rw [max_eq_right hu1.le, min_eq_left hu2.le, ← hry]
        exact (mem_ferrersFinset.mp (T.mem_ferrersFinset hr)).mono_left hurect.2.1
      exact (T.compatible hq huT hincomp).elim

private lemma exists_rotateNW_at_row {n : ℕ} {ν : Fin (n + 1) → ℕ} (T : NuTree ν)
    (r₀ : Fin n) (hk : 1 ≤ T.leftFlush.rowSteps r₀.castSucc) :
    ∃ T' : NuTree ν, NuTree.RotationStep T T' ∧ T'.leftFlush = T.leftFlush.nuRotate r₀ hk := by
  let q : ℕ × ℕ := (T.leftmostCol r₀.castSucc, r₀.val)
  have hq : q ∈ T.nodes := T.leftmostCol_mem r₀.castSucc
  let rset := (T.rowFinset r₀.castSucc).erase q
  have hrset_ne : rset.Nonempty := by
    rw [NuTree.rowSteps_leftFlush, NuTree.rowCount_def] at hk
    refine Finset.card_pos.mp ?_
    rw [card_erase_of_mem (by rw [NuTree.rowFinset_def, mem_filter]; exact ⟨hq, rfl⟩)]; omega
  let xr := (rset.image Prod.fst).min' (hrset_ne.image Prod.fst)
  have hxr_mem : xr ∈ rset.image Prod.fst := Finset.min'_mem _ (hrset_ne.image Prod.fst)
  let r : ℕ × ℕ := (xr, q.2)
  have hr : r ∈ T.nodes := by
    rcases mem_image.mp hxr_mem with ⟨u, hu, hux⟩
    rw [mem_erase, NuTree.rowFinset_def, mem_filter] at hu
    exact (Prod.ext hux hu.2.2 : u = r) ▸ hu.2.1
  have hrx : q.1 < r.1 := by
    rcases mem_image.mp hxr_mem with ⟨u, hu, hux⟩
    rw [mem_erase, NuTree.rowFinset_def, mem_filter] at hu
    have hlt := lt_of_le_of_ne (T.leftmostCol_le r₀.castSucc hu.2.1 hu.2.2)
      fun h ↦ hu.1 (Prod.ext h.symm hu.2.2)
    change q.1 < xr; rw [← hux]; exact hlt
  have hr_min : ∀ u ∈ T.nodes, u.2 = q.2 → q.1 < u.1 → r.1 ≤ u.1 := fun u hu huy hux ↦
    Finset.min'_le _ u.1 (mem_image.mpr ⟨u, mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Prod.fst h; omega,
        by rw [NuTree.rowFinset_def, mem_filter]; exact ⟨hu, huy⟩⟩, rfl⟩)
  let pset := T.nodes.filter fun u ↦ u.1 = q.1 ∧ q.2 < u.2
  have hpset_ne : pset.Nonempty := by
    rcases Nat.eq_zero_or_pos q.1 with hq0 | hqpos
    · exact ⟨(0, n), mem_filter.mpr ⟨T.topLeft_mem, hq0.symm, r₀.isLt⟩⟩
    · let hqx : Fin (NuPath.eastCount ν) := ⟨q.1 - 1, by have := T.fst_le hq; omega⟩
      have hqy : q.2 < T.heightVec hqx := T.snd_lt_heightVec_of_eq_leftmostCol hq hqpos rfl
      refine ⟨(q.1, T.heightVec hqx), mem_filter.mpr ⟨?_, rfl, hqy⟩⟩
      simpa [hqx, show q.1 - 1 + 1 = q.1 by omega] using T.heightVec_mem hqx
  let y₁ := (pset.image Prod.snd).min' (hpset_ne.image Prod.snd)
  have hy₁_mem : y₁ ∈ pset.image Prod.snd := Finset.min'_mem _ (hpset_ne.image Prod.snd)
  let p : ℕ × ℕ := (q.1, y₁)
  have hp : p ∈ T.nodes := by
    rcases mem_image.mp hy₁_mem with ⟨u, hu, huy⟩; rw [mem_filter] at hu
    exact (Prod.ext hu.2.1 huy : u = p) ▸ hu.1
  have hpy : q.2 < p.2 := by
    rcases mem_image.mp hy₁_mem with ⟨u, hu, huy⟩; rw [mem_filter] at hu
    change q.2 < y₁; rw [← huy]; exact hu.2.2
  have hp_min : ∀ u ∈ T.nodes, u.1 = q.1 → q.2 < u.2 → p.2 ≤ u.2 := fun u hu hux huy ↦
    Finset.min'_le _ u.2 (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, hux, huy⟩, rfl⟩)
  have hrect : T.nodes ∩ rectFinset p r ⊆ {p, q, r} :=
    empty_rect_of_min_nw T hq hr rfl hpy rfl hrx hp_min hr_min
  exact ⟨T.rotateNW hp hq hr rfl hpy rfl hrx hrect,
    T.rotationStep_rotateNW hp hq hr rfl hpy rfl hrx hrect,
    leftFlush_rotateNW T hp hq hr rfl hpy rfl hrx hrect⟩

/-- Right flushing sends classical $\nu$-rotations identically to $\nu$-tree rotations:
`NuPath.NuRotationStep μ μ' ↔ NuTree.RotationStep μ.rightFlush μ'.rightFlush`. -/
theorem NuPath.rotationStep_rightFlush_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ μ' : NuPath ν} :
    NuPath.NuRotationStep μ μ' ↔ NuTree.RotationStep μ.rightFlush μ'.rightFlush := by
  constructor
  · rintro ⟨r₀, hk, rfl⟩
    have hk' : 1 ≤ μ.rightFlush.leftFlush.rowSteps r₀.castSucc := by
      rwa [NuTree.leftFlush_rightFlush]
    obtain ⟨T', hstep, hleft⟩ := exists_rotateNW_at_row μ.rightFlush r₀ hk'
    have heq_left : T'.leftFlush = μ.nuRotate r₀ hk := by
      rw [hleft]; ext i; simp only [NuPath.rowSteps_nuRotate, NuTree.leftFlush_rightFlush]
    have hT'_eq : T' = (μ.nuRotate r₀ hk).rightFlush := by
      rw [← heq_left, NuTree.rightFlush_leftFlush]
    rwa [← hT'_eq]
  · intro h; have h1 := NuTree.nuRotationStep_leftFlush_of_rotationStep h
    rwa [NuTree.leftFlush_rightFlush, NuTree.leftFlush_rightFlush] at h1

/-- Left flushing sends $\nu$-tree rotations identically to classical $\nu$-rotations. -/
theorem NuTree.rotationStep_iff_nuRotationStep_leftFlush {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {T T' : NuTree ν} :
    RotationStep T T' ↔ NuPath.NuRotationStep T.leftFlush T'.leftFlush := by
  have h := (NuPath.rotationStep_rightFlush_iff (μ := T.leftFlush) (μ' := T'.leftFlush)).symm
  rwa [T.rightFlush_leftFlush, T'.rightFlush_leftFlush] at h

/-- Right flushing a single `NuPath.nuRotate` yields a valid `NuTree.RotationStep`. -/
theorem NuTree.rightFlush_nuRotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n)
    (hk : 1 ≤ μ.rowSteps r.castSucc) :
    RotationStep μ.rightFlush (μ.nuRotate r hk).rightFlush :=
  NuPath.rotationStep_rightFlush_iff.mp ⟨r, hk, rfl⟩

/-- Order comparison on `NuPath.rightFlush` agrees with `NuPath.NuTamariLE`. -/
theorem NuPath.tamariLE_rightFlush_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ μ' : NuPath ν) :
    NuTree.TamariLE μ.rightFlush μ'.rightFlush ↔ NuPath.NuTamariLE μ μ' := by
  constructor
  · intro h
    have hgen : ∀ T₁ T₂ : NuTree ν, NuTree.TamariLE T₁ T₂ →
        NuPath.NuTamariLE T₁.leftFlush T₂.leftFlush := by
      intro T₁ T₂ hT; rw [NuTree.tamariLE_def] at hT
      induction hT with
      | refl => exact NuPath.NuTamariLE.refl _
      | tail _ hstep ih =>
        exact NuPath.NuTamariLE.trans ih
          (NuPath.NuTamariLE.single (NuTree.nuRotationStep_leftFlush_of_rotationStep hstep))
    have hres := hgen μ.rightFlush μ'.rightFlush h
    rwa [NuTree.leftFlush_rightFlush, NuTree.leftFlush_rightFlush] at hres
  · intro h; rw [NuPath.nuTamariLE_def] at h
    induction h with
    | refl => exact NuTree.tamariLE_refl _
    | tail _ hstep ih =>
      exact NuTree.tamariLE_trans ih
        (Relation.ReflTransGen.single (NuPath.rotationStep_rightFlush_iff.mp hstep))

namespace NuTamari

/-- Order isomorphism identifying the classical $\nu$-Tamari poset `NuTamari ν` with the
$\nu$-tree rotation poset `NuTreeTamari ν`. -/
@[expose] def rightFlushOrderIso {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    NuTamari ν ≃o NuTreeTamari ν where
  toFun x := ⟨x.path.rightFlush⟩
  invFun y := ⟨y.tree.leftFlush⟩
  left_inv x := NuTamari.ext (NuTree.leftFlush_rightFlush x.path)
  right_inv y := NuTreeTamari.ext (NuTree.rightFlush_leftFlush y.tree)
  map_rel_iff' {x y} := NuPath.tamariLE_rightFlush_iff x.path y.path

/-- Forward evaluation of `NuTamari.rightFlushOrderIso`. -/
@[simp, grind =] theorem rightFlushOrderIso_apply {n : ℕ} (ν : Fin (n + 1) → ℕ) (x : NuTamari ν) :
    rightFlushOrderIso ν x = ⟨x.path.rightFlush⟩ := rfl

/-- Inverse evaluation of `NuTamari.rightFlushOrderIso`. -/
@[simp, grind =] theorem rightFlushOrderIso_symm_apply {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (y : NuTreeTamari ν) : (rightFlushOrderIso ν).symm y = ⟨y.tree.leftFlush⟩ := rfl

end NuTamari

/-- Right flushing maps `NuPath.bottom ν` to `NuTree.botTree ν`. -/
@[simp, grind =] theorem NuPath.rightFlush_bottom {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (NuPath.bottom ν).rightFlush = NuTree.botTree ν := by
  have h := congrArg NuTreeTamari.tree (NuTamari.rightFlushOrderIso ν).map_bot
  simpa only [NuTamari.rightFlushOrderIso_apply, NuTamari.path_bot, NuTreeTamari.tree_bot] using h

/-- Right flushing maps `NuPath.top ν` to `NuTree.topTree ν`. -/
@[simp, grind =] theorem NuPath.rightFlush_top {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    (NuPath.top ν).rightFlush = NuTree.topTree ν := by
  have h := congrArg NuTreeTamari.tree (NuTamari.rightFlushOrderIso ν).map_top
  simpa only [NuTamari.rightFlushOrderIso_apply, NuTamari.path_top, NuTreeTamari.tree_top] using h

private lemma orderIso_covBy_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {a b : α} : e a ⋖ e b ↔ a ⋖ b := by
  simp only [CovBy, e.lt_iff_lt]
  refine and_congr_right fun _ ↦ ⟨fun h c hac hcb ↦ h (e.lt_iff_lt.mpr hac) (e.lt_iff_lt.mpr hcb),
    fun h c hac hcb ↦ h (by rwa [← e.lt_iff_lt, e.apply_symm_apply])
      (by rwa [← e.lt_iff_lt, e.apply_symm_apply])⟩

/-- Covering relations `x ⋖ y` in `NuTreeTamari ν` are precisely single $\nu$-tree rotations
`NuTree.RotationStep x.tree y.tree`. -/
theorem NuTreeTamari.covBy_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {x y : NuTreeTamari ν} :
    x ⋖ y ↔ NuTree.RotationStep x.tree y.tree := by
  have hcov := (orderIso_covBy_iff (NuTamari.rightFlushOrderIso ν).symm (a := x) (b := y)).symm
  rw [hcov, NuTamari.covBy_iff, NuTamari.rightFlushOrderIso_symm_apply,
    NuTamari.rightFlushOrderIso_symm_apply]
  exact NuTree.rotationStep_iff_nuRotationStep_leftFlush.symm

end OpenColsAndOrderIso

/-! ### Decidable Order and Bounded Lattice Structure on `NuTamari` -/

section NuTamariLattice

namespace NuTamari

/-- Order comparison on `NuTamari ν` reduces to componentwise height-vector comparison on
`x.path.rightFlush`. -/
theorem le_iff_heightVec_rightFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuTamari ν) :
    x ≤ y ↔ x.path.rightFlush.heightVec ≤ y.path.rightFlush.heightVec := by
  rw [← (rightFlushOrderIso ν).le_iff_le, rightFlushOrderIso_apply, rightFlushOrderIso_apply,
    NuTreeTamari.le_iff, NuTree.tamariLE_iff_heightVec_le]

/-- Computable `DecidableLE` on `NuTamari ν` via `rightFlush` and `heightVec`. -/
instance instDecidableLE {n : ℕ} (ν : Fin (n + 1) → ℕ) : DecidableLE (NuTamari ν) :=
  fun x y ↦ decidable_of_iff
    (x.path.rightFlush.heightVec ≤ y.path.rightFlush.heightVec)
    (le_iff_heightVec_rightFlush x y).symm

/-- Computable `DecidableLT` on `NuTamari ν`. -/
instance instDecidableLT {n : ℕ} (ν : Fin (n + 1) → ℕ) : DecidableLT (NuTamari ν) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Computable `LocallyFiniteOrder` on `NuTamari ν`. -/
instance instLocallyFiniteOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    LocallyFiniteOrder (NuTamari ν) :=
  LocallyFiniteOrder.ofIcc' (NuTamari ν)
    (fun a b ↦ Finset.univ.filter fun x ↦ a ≤ x ∧ x ≤ b)
    (fun a b x ↦ by simp only [mem_filter, mem_univ, true_and])

/-- Bounded lattice structure on `NuTamari ν` (Préville-Ratelle and Viennot's lattice theorem),
transported from `NuTreeTamari ν` along `NuTamari.rightFlushOrderIso`. -/
instance instLattice {n : ℕ} (ν : Fin (n + 1) → ℕ) : Lattice (NuTamari ν) where
  __ := instPartialOrder ν
  inf x y := (rightFlushOrderIso ν).symm (rightFlushOrderIso ν x ⊓ rightFlushOrderIso ν y)
  inf_le_left _ _ := (rightFlushOrderIso ν).symm_apply_le.mpr inf_le_left
  inf_le_right _ _ := (rightFlushOrderIso ν).symm_apply_le.mpr inf_le_right
  le_inf _ _ _ hxy hxz := (rightFlushOrderIso ν).le_symm_apply.mpr <| le_inf
    ((rightFlushOrderIso ν).le_iff_le.mpr hxy) ((rightFlushOrderIso ν).le_iff_le.mpr hxz)
  sup x y := (rightFlushOrderIso ν).symm (rightFlushOrderIso ν x ⊔ rightFlushOrderIso ν y)
  le_sup_left _ _ := (rightFlushOrderIso ν).le_symm_apply.mpr le_sup_left
  le_sup_right _ _ := (rightFlushOrderIso ν).le_symm_apply.mpr le_sup_right
  sup_le _ _ _ hxz hyz := (rightFlushOrderIso ν).symm_apply_le.mpr <| sup_le
    ((rightFlushOrderIso ν).le_iff_le.mpr hxz) ((rightFlushOrderIso ν).le_iff_le.mpr hyz)

/-- Definitional expansion of `x ⊓ y` in `NuTamari ν`. -/
theorem inf_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuTamari ν) :
    x ⊓ y = (rightFlushOrderIso ν).symm (rightFlushOrderIso ν x ⊓ rightFlushOrderIso ν y) := rfl

/-- Definitional expansion of `x ⊔ y` in `NuTamari ν`. -/
theorem sup_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuTamari ν) :
    x ⊔ y = (rightFlushOrderIso ν).symm (rightFlushOrderIso ν x ⊔ rightFlushOrderIso ν y) := rfl

/-- `NuTamari.rightFlushOrderIso` preserves meets. -/
theorem rightFlushOrderIso_inf {n : ℕ} (ν : Fin (n + 1) → ℕ) (x y : NuTamari ν) :
    rightFlushOrderIso ν (x ⊓ y) = rightFlushOrderIso ν x ⊓ rightFlushOrderIso ν y :=
  OrderIso.map_inf (rightFlushOrderIso ν) x y

/-- `NuTamari.rightFlushOrderIso` preserves joins. -/
theorem rightFlushOrderIso_sup {n : ℕ} (ν : Fin (n + 1) → ℕ) (x y : NuTamari ν) :
    rightFlushOrderIso ν (x ⊔ y) = rightFlushOrderIso ν x ⊔ rightFlushOrderIso ν y :=
  OrderIso.map_sup (rightFlushOrderIso ν) x y

/-- `NuTamari.rightFlushOrderIso` preserves `⊥`. -/
theorem rightFlushOrderIso_bot {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    rightFlushOrderIso ν ⊥ = ⊥ := OrderIso.map_bot (rightFlushOrderIso ν)

/-- `NuTamari.rightFlushOrderIso` preserves `⊤`. -/
theorem rightFlushOrderIso_top {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    rightFlushOrderIso ν ⊤ = ⊤ := OrderIso.map_top (rightFlushOrderIso ν)

/-- Right flushing the meet `(x ⊓ y).path` gives the meet of the right-flushed $\nu$-trees. -/
@[simp, grind =] theorem rightFlush_path_inf {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuTamari ν) :
    (x ⊓ y).path.rightFlush = (⟨x.path.rightFlush⟩ ⊓ ⟨y.path.rightFlush⟩ : NuTreeTamari ν).tree :=
  NuTree.rightFlush_leftFlush _

/-- Right flushing the join `(x ⊔ y).path` gives the join of the right-flushed $\nu$-trees. -/
@[simp, grind =] theorem rightFlush_path_sup {n : ℕ} {ν : Fin (n + 1) → ℕ} (x y : NuTamari ν) :
    (x ⊔ y).path.rightFlush = (⟨x.path.rightFlush⟩ ⊔ ⟨y.path.rightFlush⟩ : NuTreeTamari ν).tree :=
  NuTree.rightFlush_leftFlush _

end NuTamari

end NuTamariLattice

/-! ### Benchmark Witnesses on $\nu = ENEEN = (1, 2, 0)$ -/

section Benchmarks

private lemma prefixSum_eneen_fin (y : Fin 3) :
    TauCeti.prefixSum (y.val + 1) ![1, 2, 0] = ![1, 3, 3] y := by
  fin_cases y <;> (rw [TauCeti.prefixSum_def]; decide)

private lemma rightFlushForbidden_succ_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (k : ℕ) (hk : k < n + 1) (r : Finset ℕ) (hne : r.Nonempty)
    (hr : rightFlushRow μ ⟨k, hk⟩ = r) :
    rightFlushForbidden μ (k + 1) = rightFlushForbidden μ k ∪ r.erase (r.min' hne) := by
  change rightFlushForbidden μ ((⟨k, hk⟩ : Fin (n + 1)).val + 1) = _
  rw [rightFlushForbidden_succ]; subst hr; rfl

private lemma mem_rightFlush_eneen_iff (μ : NuPath ![1, 2, 0])
    (r₀ r₁ r₂ : Finset ℕ) (h0 : rightFlushRow μ 0 = r₀) (h1 : rightFlushRow μ 1 = r₁)
    (h2 : rightFlushRow μ 2 = r₂) (S : Finset (ℕ × ℕ))
    (hS : ∀ x y, (x, y) ∈ S ↔ (y = 0 ∧ x ∈ r₀) ∨ (y = 1 ∧ x ∈ r₁) ∨ (y = 2 ∧ x ∈ r₂)) :
    μ.rightFlush.nodes = S := by
  ext ⟨x, y⟩; rw [NuPath.mem_rightFlush_iff, hS]
  constructor
  · rintro ⟨hy, hx⟩
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, by simpa [← h0] using hx⟩
    · exact Or.inr (Or.inl ⟨rfl, by simpa [← h1] using hx⟩)
    · exact Or.inr (Or.inr ⟨rfl, by simpa [← h2] using hx⟩)
  · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩)
    · exact ⟨by omega, by simpa [h0] using hx⟩
    · exact ⟨by omega, by simpa [h1] using hx⟩
    · exact ⟨by omega, by simpa [h2] using hx⟩

private lemma rightFlush_111_eneen {μ₁ : NuPath ![1, 2, 0]} (h1 : μ₁.rowSteps = ![1, 1, 1]) :
    μ₁.rightFlush.nodes = {(0, 0), (1, 0), (2, 1), (3, 1), (0, 2), (2, 2)} := by
  have hrow0 : rightFlushRow μ₁ 0 = {0, 1} := by
    rw [rightFlushRow_def, prefixSum_eneen_fin 0, h1]
    simp only [Fin.val_zero, rightFlushForbidden_zero, sdiff_empty]; decide
  have hforb1 : rightFlushForbidden μ₁ 1 = {1} := by
    rw [rightFlushForbidden_succ_eq μ₁ 0 (by decide) {0, 1} ⟨0, by decide⟩ hrow0,
      rightFlushForbidden_zero, empty_union]; decide
  have hrow1 : rightFlushRow μ₁ 1 = {2, 3} := by
    rw [rightFlushRow_def, prefixSum_eneen_fin 1, h1]; simp only [Fin.val_one]; rw [hforb1]; decide
  have hforb2 : rightFlushForbidden μ₁ 2 = {1, 3} := by
    rw [rightFlushForbidden_succ_eq μ₁ 1 (by decide) {2, 3} ⟨2, by decide⟩ hrow1, hforb1]; decide
  have hrow2 : rightFlushRow μ₁ 2 = {0, 2} := by
    rw [rightFlushRow_def, prefixSum_eneen_fin 2, h1]; simp only [Fin.val_two]; rw [hforb2]; decide
  exact mem_rightFlush_eneen_iff μ₁ {0, 1} {2, 3} {0, 2} hrow0 hrow1 hrow2 _ fun _ _ ↦ by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega

private lemma rightFlush_012_eneen {μ₅ : NuPath ![1, 2, 0]} (h5 : μ₅.rowSteps = ![0, 1, 2]) :
    μ₅.rightFlush.nodes = {(1, 0), (2, 1), (3, 1), (0, 2), (1, 2), (2, 2)} := by
  have hrow0 : rightFlushRow μ₅ 0 = {1} := by
    rw [rightFlushRow_def, prefixSum_eneen_fin 0, h5]
    simp only [Fin.val_zero, rightFlushForbidden_zero, sdiff_empty]; decide
  have hforb1 : rightFlushForbidden μ₅ 1 = ∅ := by
    rw [rightFlushForbidden_succ_eq μ₅ 0 (by decide) {1} ⟨1, by decide⟩ hrow0,
      rightFlushForbidden_zero, empty_union]; decide
  have hrow1 : rightFlushRow μ₅ 1 = {2, 3} := by
    rw [rightFlushRow_def, prefixSum_eneen_fin 1, h5]
    simp only [Fin.val_one]; rw [hforb1, sdiff_empty]; decide
  have hforb2 : rightFlushForbidden μ₅ 2 = {3} := by
    rw [rightFlushForbidden_succ_eq μ₅ 1 (by decide) {2, 3} ⟨2, by decide⟩ hrow1, hforb1]; decide
  have hrow2 : rightFlushRow μ₅ 2 = {0, 1, 2} := by
    rw [rightFlushRow_def, prefixSum_eneen_fin 2, h5]; simp only [Fin.val_two]; rw [hforb2]; decide
  exact mem_rightFlush_eneen_iff μ₅ {1} {2, 3} {0, 1, 2} hrow0 hrow1 hrow2 _ fun _ _ ↦ by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega

/-- Extremal right flushing identities on `ν = ![1, 2, 0]` (`ENEEN`): `rightFlush` maps
`NuPath.bottom` to `NuTree.botTree` and `NuPath.top` to `NuTree.topTree`. -/
theorem rightFlush_extremal_eneen_benchmark :
    (NuPath.bottom ![1, 2, 0]).rightFlush = NuTree.botTree ![1, 2, 0] ∧
      (NuPath.top ![1, 2, 0]).rightFlush = NuTree.topTree ![1, 2, 0] :=
  ⟨NuPath.rightFlush_bottom _, NuPath.rightFlush_top _⟩

private lemma nuTamari_eneen_cover_aux :
    ∃ (μ₁ μ₅ : NuPath ![1, 2, 0]),
      μ₁.rowSteps = ![1, 1, 1] ∧ μ₅.rowSteps = ![0, 1, 2] ∧
      nuExcursionEndRow μ₁ 0 = 2 ∧
      (⟨μ₁⟩ : NuTamari ![1, 2, 0]) ⋖ ⟨μ₅⟩ ∧
      (⊥ : NuTamari ![1, 2, 0]) < ⟨μ₅⟩ ∧
      ¬ ((⊥ : NuTamari ![1, 2, 0]) ⋖ ⟨μ₅⟩) := by
  let μ₁ : NuPath ![1, 2, 0] := ⟨![1, 1, 1],
    fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
    by decide⟩
  let μ₅ : NuPath ![1, 2, 0] := ⟨![0, 1, 2],
    fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
    by decide⟩
  have h1 : μ₁.rowSteps = ![1, 1, 1] := rfl
  have h5 : μ₅.rowSteps = ![0, 1, 2] := rfl
  have hexc : nuExcursionEndRow μ₁ 0 = 2 := by
    refine (nuExcursionEndRow_eq_iff μ₁ 0).mpr ⟨by decide, ?_, ?_⟩
    · simp only [nuEndAlt_def, nuAltitude_def, TauCeti.prefixSum_def, h1]; decide
    · intro t ht1 ht2; fin_cases t
      · exact absurd ht1 (by decide)
      · simp only [nuEndAlt_def, nuAltitude_def, TauCeti.prefixSum_def, h1]; decide
      · exact absurd ht2 (by decide)
  have hstep : NuPath.NuRotationStep μ₁ μ₅ := ⟨0, by rw [h1]; decide, by
    ext i; rw [NuPath.rowSteps_nuRotate, hexc, h1, h5]; fin_cases i <;> decide⟩
  have hcov : (⟨μ₁⟩ : NuTamari ![1, 2, 0]) ⋖ ⟨μ₅⟩ := NuTamari.covBy_iff.mpr hstep
  have hbot_lt : (⊥ : NuTamari ![1, 2, 0]) < ⟨μ₅⟩ := lt_of_le_of_ne bot_le fun h ↦ by
    have hr := congrArg (fun x : NuTamari ![1, 2, 0] ↦ x.path.rowSteps 0) h
    rw [NuTamari.path_bot, NuPath.rowSteps_bottom, h5] at hr; revert hr; decide
  have hnot_cov : ¬ ((⊥ : NuTamari ![1, 2, 0]) ⋖ ⟨μ₅⟩) := by
    intro hc
    have hc' : NuPath.NuRotationStep (NuPath.bottom ![1, 2, 0]) μ₅ := NuTamari.covBy_iff.mp hc
    rcases hc' with ⟨r, hk, hrot⟩
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · have hex0 : nuExcursionEndRow (NuPath.bottom ![1, 2, 0]) 0 = 1 := by
        refine (nuExcursionEndRow_eq_iff _ 0).mpr ⟨by decide, ?_, ?_⟩
        · simp only [nuEndAlt_def, nuAltitude_def, TauCeti.prefixSum_def,
            NuPath.rowSteps_bottom]; decide
        · intro t ht1 ht2; have ht1' : 0 < t.val := ht1; have ht2' : t.val < 1 := ht2; omega
      have heq := congrArg (fun p : NuPath ![1, 2, 0] ↦ p.rowSteps 1) hrot
      rw [NuPath.rowSteps_nuRotate, hex0, NuPath.rowSteps_bottom, h5] at heq
      revert heq; decide
    · have hr'0 : r' = 0 := Subsingleton.elim r' 0; subst hr'0
      have heq := congrArg (fun p : NuPath ![1, 2, 0] ↦ p.rowSteps 0) hrot
      rw [NuPath.rowSteps_nuRotate, NuPath.rowSteps_bottom, h5] at heq
      have hne0 : (0 : Fin 3) ≠ (0 : Fin 1).succ.castSucc := by decide
      have hne_exc : (0 : Fin 3) ≠
          nuExcursionEndRow (NuPath.bottom ![1, 2, 0]) (0 : Fin 1).succ := by
        have hlt := lt_nuExcursionEndRow (NuPath.bottom ![1, 2, 0]) (0 : Fin 1).succ
        intro h; rw [← h] at hlt; revert hlt; decide
      rw [ite_eq_right hne0, ite_eq_right hne_exc] at heq; revert heq; decide
  exact ⟨μ₁, μ₅, h1, h5, hexc, hcov, hbot_lt, hnot_cov⟩

/-- Concrete `rightFlush` / `leftFlush` evaluation and rotation-preservation witness on
`ν = ![1, 2, 0]` (`ENEEN`): verifies `μ₁.rightFlush.nodes`, `μ₁.rightFlush.leftFlush = μ₁`,
`NuTree.RotationStep μ₁.rightFlush μ₅.rightFlush`, `⟨μ₁.rightFlush⟩ ⋖ ⟨μ₅.rightFlush⟩`, and
`¬ (⊥ ⋖ ⟨μ₅.rightFlush⟩)`. -/
private theorem rightFlush_eneen_rotation_witness :
    ∃ (μ₁ μ₅ : NuPath ![1, 2, 0]),
      μ₁.rowSteps = ![1, 1, 1] ∧ μ₅.rowSteps = ![0, 1, 2] ∧
      μ₁.rightFlush.nodes = {(0, 0), (1, 0), (2, 1), (3, 1), (0, 2), (2, 2)} ∧
      μ₅.rightFlush.nodes = {(1, 0), (2, 1), (3, 1), (0, 2), (1, 2), (2, 2)} ∧
      μ₁.rightFlush.leftFlush = μ₁ ∧ NuTree.RotationStep μ₁.rightFlush μ₅.rightFlush ∧
      (⟨μ₁.rightFlush⟩ : NuTreeTamari ![1, 2, 0]) ⋖ ⟨μ₅.rightFlush⟩ ∧
      ¬ ((⊥ : NuTreeTamari ![1, 2, 0]) ⋖ ⟨μ₅.rightFlush⟩) := by
  obtain ⟨μ₁, μ₅, h1, h5, _, hcov, _, hnot_cov⟩ := nuTamari_eneen_cover_aux
  have hrot_tree : NuTree.RotationStep μ₁.rightFlush μ₅.rightFlush :=
    NuPath.rotationStep_rightFlush_iff.mp (NuTamari.covBy_iff.mp hcov)
  have hnot_tree_cov : ¬ ((⊥ : NuTreeTamari ![1, 2, 0]) ⋖ ⟨μ₅.rightFlush⟩) := by
    intro hc
    rw [NuTreeTamari.covBy_iff, NuTreeTamari.tree_bot, ← NuPath.rightFlush_bottom,
      ← NuPath.rotationStep_rightFlush_iff] at hc
    exact hnot_cov (NuTamari.covBy_iff.mpr hc)
  exact ⟨μ₁, μ₅, h1, h5, rightFlush_111_eneen h1, rightFlush_012_eneen h5,
    NuTree.leftFlush_rightFlush μ₁, hrot_tree, NuTreeTamari.covBy_iff.mpr hrot_tree,
    hnot_tree_cov⟩

/-- Lattice meet and join witness on `NuTamari ![1, 2, 0]`: the incomparable $\nu$-paths
`μ₁ = (1, 1, 1)` and `μ₂ = (0, 3, 0)` satisfy `⟨μ₁⟩ ⊓ ⟨μ₂⟩ = ⊥` and `⟨μ₁⟩ ⊔ ⟨μ₂⟩ = ⟨(0, 1, 2)⟩`. -/
theorem nuTamari_lattice_eneen_benchmark :
    let ν : Fin 3 → ℕ := ![1, 2, 0]
    ∃ (μ₁ μ₂ μ₅ : NuPath ν),
      μ₁.rowSteps = ![1, 1, 1] ∧ μ₂.rowSteps = ![0, 3, 0] ∧ μ₅.rowSteps = ![0, 1, 2] ∧
      ((⟨μ₁⟩ : NuTamari ν) ⊓ ⟨μ₂⟩) = ⊥ ∧
      ((⟨μ₁⟩ : NuTamari ν) ⊔ ⟨μ₂⟩) = ⟨μ₅⟩ := by
  let ν : Fin 3 → ℕ := ![1, 2, 0]
  obtain ⟨μ₁, μ₅, h1r, h5r, hexc0, hcov15, _, _⟩ := nuTamari_eneen_cover_aux
  let μ₂ : NuPath ν := ⟨![0, 3, 0],
    fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
    by decide⟩
  let μ₃ : NuPath ν := ⟨![0, 2, 1],
    fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
    by decide⟩
  have h2r : μ₂.rowSteps = ![0, 3, 0] := rfl
  have h3r : μ₃.rowSteps = ![0, 2, 1] := rfl
  have hinf : (⟨μ₁⟩ : NuTamari ν) ⊓ ⟨μ₂⟩ = ⊥ := by
    suffices ∀ z : NuTamari ν, z ≤ ⟨μ₁⟩ → z ≤ ⟨μ₂⟩ → z = ⊥ from this _ inf_le_left inf_le_right
    intro z hz1 hz2
    have hhiA := NuDyck.le_iff.mp hz1.nuDyck_le 0
    have hhiB := NuDyck.le_iff.mp hz2.nuDyck_le 1
    dsimp only at hhiA hhiB; simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd] at hhiA hhiB
    have hps1 : TauCeti.prefixSum 1 μ₁.rowSteps = 1 := by rw [TauCeti.prefixSum_def, h1r]; decide
    have hps2 : TauCeti.prefixSum 2 μ₂.rowSteps = 3 := by rw [TauCeti.prefixSum_def, h2r]; decide
    refine NuTamari.ext <| NuPath.ext_of_prefixSum fun j ↦ ?_
    fin_cases j
    · have hle := z.path.prefixSum_le 0
      have hpsn : TauCeti.prefixSum 1 ν = 1 := by rw [TauCeti.prefixSum_def]; decide
      simp only [Fin.val_zero, Nat.reduceAdd] at hle
      rw [NuTamari.path_bot, NuPath.rowSteps_bottom]; dsimp only; simp only [Nat.reduceAdd]; omega
    · have hle := z.path.prefixSum_le 1
      have hpsn : TauCeti.prefixSum 2 ν = 3 := by rw [TauCeti.prefixSum_def]; decide
      simp only [Fin.val_one, Nat.reduceAdd] at hle
      rw [NuTamari.path_bot, NuPath.rowSteps_bottom]; dsimp only; simp only [Nat.reduceAdd]; omega
    · dsimp only
      rw [NuTamari.path_bot, NuPath.rowSteps_bottom, TauCeti.prefixSum_of_le le_rfl,
        TauCeti.prefixSum_of_le le_rfl, z.path.sum_eq]
  have hexc1 : ∀ p : NuPath ν, nuExcursionEndRow p 1 = 2 := fun p ↦ Fin.ext <| by
    have h1 := lt_nuExcursionEndRow p 1
    simp only [Fin.val_one] at h1; rw [Fin.val_two]; omega
  have hstep23 : NuPath.NuRotationStep μ₂ μ₃ := ⟨1, by rw [h2r]; decide, by
    ext i; rw [NuPath.rowSteps_nuRotate, hexc1 μ₂, h2r, h3r]; fin_cases i <;> decide⟩
  have hstep35 : NuPath.NuRotationStep μ₃ μ₅ := ⟨1, by rw [h3r]; decide, by
    ext i; rw [NuPath.rowSteps_nuRotate, hexc1 μ₃, h3r, h5r]; fin_cases i <;> decide⟩
  have hB5 : (⟨μ₂⟩ : NuTamari ν) ≤ ⟨μ₅⟩ :=
    (NuPath.NuTamariLE.single hstep23).trans (NuPath.NuTamariLE.single hstep35)
  have hsup : (⟨μ₁⟩ : NuTamari ν) ⊔ ⟨μ₂⟩ = ⟨μ₅⟩ := by
    suffices ∀ u : NuTamari ν, ⟨μ₁⟩ ≤ u → ⟨μ₂⟩ ≤ u → u ≤ ⟨μ₅⟩ → u = ⟨μ₅⟩ from
      this _ le_sup_left le_sup_right (sup_le hcov15.le hB5)
    intro u huA huB hu5
    have hu1_le := NuDyck.le_iff.mp huB.nuDyck_le 0
    have hu2_ge := NuDyck.le_iff.mp hu5.nuDyck_le 1
    dsimp only at hu1_le hu2_ge
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd] at hu1_le hu2_ge
    have hps_b1 : TauCeti.prefixSum 1 μ₂.rowSteps = 0 := by rw [TauCeti.prefixSum_def, h2r]; decide
    have hps_51 : TauCeti.prefixSum 1 μ₅.rowSteps = 0 := by rw [TauCeti.prefixSum_def, h5r]; decide
    have hps_52 : TauCeti.prefixSum 2 μ₅.rowSteps = 1 := by rw [TauCeti.prefixSum_def, h5r]; decide
    have hps_11 : TauCeti.prefixSum 1 μ₁.rowSteps = 1 := by rw [TauCeti.prefixSum_def, h1r]; decide
    have hps_12 : TauCeti.prefixSum 2 μ₁.rowSteps = 2 := by rw [TauCeti.prefixSum_def, h1r]; decide
    have hAle : NuPath.NuTamariLE μ₁ u.path := NuTamari.le_iff.mp huA
    rw [NuPath.nuTamariLE_def] at hAle
    have hu2_le : TauCeti.prefixSum 2 u.path.rowSteps ≤ 1 := by
      rcases Relation.ReflTransGen.cases_head hAle with heq | ⟨η, ⟨r, hk, hrot⟩, hrest⟩
      · exfalso; rw [heq] at hps_11; omega
      · have hexr : nuExcursionEndRow μ₁ r = 2 := by
          fin_cases r
          · exact hexc0
          · exact hexc1 μ₁
        have hps_eta : TauCeti.prefixSum 2 η.rowSteps = 1 := by
          rw [hrot, NuPath.prefixSum_nuRotate, hexr,
            ite_eq_left ⟨by have := r.isLt; omega, by decide⟩, hps_12]
        have hle_eta := NuDyck.le_iff.mp (NuPath.NuTamariLE.nuDyck_le hrest) 1
        simp only [Fin.val_one, Nat.reduceAdd] at hle_eta; omega
    refine NuTamari.ext <| NuPath.ext_of_prefixSum fun j ↦ ?_
    fin_cases j
    · dsimp only; simp only [Nat.reduceAdd]; omega
    · dsimp only; simp only [Nat.reduceAdd]; omega
    · dsimp only
      rw [TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl, u.path.sum_eq, μ₅.sum_eq]
  exact ⟨μ₁, μ₂, μ₅, h1r, h2r, h5r, hinf, hsup⟩

end Benchmarks

end PaperLib.Combinatorics
