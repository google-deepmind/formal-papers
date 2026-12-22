module
public import PaperLib.RepresentationTheory.GrothendieckGroup.ModularDecomposition.Map
public import PaperLib.RepresentationTheory.Modular.BrauerSimpleCount
public import PaperLib.RepresentationTheory.SymmetricGroup.IntegralSpecht
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis
public import TauCeti.RingTheory.CompositionSeries.Multiplicity

import PaperLib.RepresentationTheory.SymmetricGroup.IntegralSpecht
import PaperLib.RepresentationTheory.SymmetricGroup.CoreSpecht
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Artinian.Module
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.GrothendieckGroup.CompositionFactors
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Symmetric.Partitions
import TauCeti.RingTheory.CompositionSeries.Additivity

/-!
# Classification of Simple Modular Symmetric-Group Modules and Multiplicity One
For any prime $p$, $n \in \mathbb{N}$, and field $k$ of characteristic $p$, this module proves
James's modular classification theorem (Chapters 6 and 11) under standard Lean axioms:

1. **$p$-regular partitions & Glaisher's identity**
   (`IsPRegular`, `card_pRegularPartition_eq_card_pRegularConjClasses`):
   cardinality identity with $p$-regular conjugacy classes via Mathlib's Glaisher theorem.
2. **Horizontal-mirror pairing (all primes including $p = 2$)** (`horizontalMirror`,
   `tabloidForm_polytabloid_horizontalMirror`, `isSimpleModule_spechtHead_of_isPRegular`):
   $\langle e_t, e_{\bar{t}} \rangle = \prod_m (a_m!)^m$ over $R$, so $D_k^\mu$ is simple.
3. **Triangularity, distinctness, multiplicity one & Brauer–Nesbitt**
   (`dominates_of_subquotient_permutationModule`, `eq_of_spechtHead_linearEquiv`,
   `jordanHolderMultiplicity_spechtHead_spechtModule_eq_one`, `decompositionMapK0_spechtModule`):
   occurrences in $M_k^\mu, S_k^\mu$ force $\lambda \trianglerighteq \mu$, giving distinctness,
   $[S_k^\lambda : D_k^\lambda] = 1$, and `TauCeti.decompositionMapK0` transfer.
4. **Exhaustion over algebraically closed fields** (`simpleSpechtEquivSimpleClasses`,
   `isExhaustiveSimpleFamily_spechtHead`, `existsUnique_isPRegular_linearEquiv_spechtHead`):
   classification of simple $k[\mathfrak{S}_n]$-modules by $p$-regular partitions.
## References
* Nate Harman, Christopher Ryba, *A Tensor-Cube Version of the Saxl Conjecture*,
  arXiv:2206.13769 (2022) (CC BY 4.0). -/

public section

open CategoryTheory TauCeti TauCeti.YoungTableau
open scoped BigOperators MonoidAlgebra

namespace RepresentationTheory.SymmetricGroup

universe u v w

/-! ### Part 1: $p$-Regular Partitions and Glaisher's Bijection -/

section PRegularGlaisher

/-- A partition `μ` of `n` is **`p`-regular** if every part multiplicity `μ.parts.count m` is
strictly less than `p`. -/
def IsPRegular (p : ℕ) {n : ℕ} (μ : n.Partition) : Prop := ∀ m : ℕ, μ.parts.count m < p

/-- Unfolding lemma for `IsPRegular`. -/
theorem isPRegular_def (p : ℕ) {n : ℕ} (μ : n.Partition) :
    IsPRegular p μ ↔ ∀ m : ℕ, μ.parts.count m < p := Iff.rfl

/-- Characterization of `IsPRegular p μ` by part multiplicities. -/
@[simp, grind =]
theorem isPRegular_iff (p : ℕ) {n : ℕ} (μ : n.Partition) :
    IsPRegular p μ ↔ ∀ m : ℕ, μ.parts.count m < p := Iff.rfl

/-- For `0 < p`, `IsPRegular p μ` need only be checked on parts occurring in `μ`. -/
theorem isPRegular_iff_forall_mem {p n : ℕ} (hp : 0 < p) (μ : n.Partition) :
    IsPRegular p μ ↔ ∀ m ∈ μ.parts, μ.parts.count m < p :=
  ⟨fun h m _ ↦ h m, fun h m ↦
    if hm : m ∈ μ.parts then h m hm else (Multiset.count_eq_zero.mpr hm).symm ▸ hp⟩

/-- A partition is `2`-regular (distinct parts) if and only if its parts multiset is `Nodup`. -/
theorem isPRegular_two_iff_nodup {n : ℕ} (μ : n.Partition) : IsPRegular 2 μ ↔ μ.parts.Nodup := by
  rw [isPRegular_def, Multiset.nodup_iff_count_le_one]; exact forall_congr' fun _ ↦ Nat.lt_succ_iff

private theorem prime_dvd_multiset_lcm_iff {p : ℕ} (hp : p.Prime) (m : Multiset ℕ) :
    p ∣ m.lcm ↔ ∃ k ∈ m, p ∣ k := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk, hpk⟩ ↦ hpk.trans (Multiset.dvd_lcm hk)⟩
  induction m using Multiset.induction_on with
  | empty => simp only [Multiset.lcm_zero, Nat.dvd_one] at h; exact absurd h hp.ne_one
  | @cons a m ih =>
    rcases hp.dvd_mul.mp ((Multiset.lcm_cons a m ▸ h).trans (Nat.lcm_dvd_mul a m.lcm)) with
      ha | hm
    · exact ⟨a, Multiset.mem_cons_self a m, ha⟩
    · obtain ⟨k, hk, hpk⟩ := ih hm; exact ⟨k, Multiset.mem_cons_of_mem hk, hpk⟩

/-- Explicit bijection between partitions of `n` with no part divisible by `p` and `p`-regular
conjugacy classes of `Equiv.Perm (Fin n)`. -/
private noncomputable def noModPPartitionEquivPRegularConjClasses (p n : ℕ) [Fact p.Prime] :
    {ν : n.Partition // ∀ m ∈ ν.parts, ¬ p ∣ m} ≃
      RepresentationTheory.Modular.PRegularConjClasses p (Equiv.Perm (Fin n)) :=
  Equiv.subtypeEquiv (TauCeti.partitionEquivConjClasses n) fun ν ↦ by
    have hp : p.Prime := Fact.out
    obtain ⟨σ, hσ⟩ := ConjClasses.exists_rep (TauCeti.partitionEquivConjClasses n ν)
    have hparts : ν.parts = σ.partition.parts := by
      have h1 := TauCeti.parts_partitionEquivConjClasses_symm_mk n σ
      rwa [hσ, Equiv.symm_apply_apply] at h1
    rw [← hσ, RepresentationTheory.Modular.isPRegularConjClass_mk_iff,
      MonoidAlgebra.isPRegularElem_of_prime_iff hp]
    simp only [isOfFinOrder_of_finite, true_and, ← Equiv.Perm.lcm_parts_partition,
      prime_dvd_multiset_lcm_iff hp, hparts, not_exists, not_and]

/-- For any prime `p` and `n : ℕ`, the number of `p`-regular partitions of `n` equals the number
of `p`-regular conjugacy classes of `Equiv.Perm (Fin n)`. -/
theorem card_pRegularPartition_eq_card_pRegularConjClasses (p n : ℕ) [Fact p.Prime] :
    Nat.card {μ : n.Partition // IsPRegular p μ} =
      Nat.card (RepresentationTheory.Modular.PRegularConjClasses p (Equiv.Perm (Fin n))) := by
  classical
  have hp : p.Prime := Fact.out
  calc
    Nat.card {μ : n.Partition // IsPRegular p μ} = (Nat.Partition.countRestricted n p).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.Partition.countRestricted]
      congr 1; ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isPRegular_iff_forall_mem hp.pos μ
    _ = (Nat.Partition.restricted n (fun m ↦ ¬ p ∣ m)).card :=
      (Nat.Partition.card_restricted_eq_card_countRestricted n hp.pos).symm
    _ = Nat.card {ν : n.Partition // ∀ m ∈ ν.parts, ¬ p ∣ m} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.Partition.restricted]
    _ = Nat.card (RepresentationTheory.Modular.PRegularConjClasses p (Equiv.Perm (Fin n))) :=
      Nat.card_congr (noModPPartitionEquivPRegularConjClasses p n)

end PRegularGlaisher

/-! ### Part 2: Horizontal-Mirror Pairing Theorem and Simplicity -/

section HorizontalMirror

private lemma mem_cells_mirror {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ.cells) :
    (i, μ.rowLen i - 1 - j) ∈ μ.cells :=
  (YoungDiagram.mem_cells _).mpr <| YoungDiagram.mem_iff_lt_rowLen.mpr <|
    have := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp h); by omega

private lemma mirror_cell_involutive (μ : YoungDiagram) (c : ↥μ.cells) :
    (⟨(c.val.1, μ.rowLen c.val.1 - 1 - (μ.rowLen c.val.1 - 1 - c.val.2)),
      mem_cells_mirror (mem_cells_mirror c.property)⟩ : ↥μ.cells) = c := by
  rcases c with ⟨⟨i, j⟩, hc⟩
  have := YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp hc)
  exact Subtype.ext <| Prod.ext rfl (by dsimp; omega)

/-- Reflection of the cells of a Young diagram `μ` across each row:
`(i, j) ↦ (i, μ.rowLen i - 1 - j)`. -/
def horizontalMirrorCell (μ : YoungDiagram) : ↥μ.cells ≃ ↥μ.cells where
  toFun c := ⟨(c.val.1, μ.rowLen c.val.1 - 1 - c.val.2), mem_cells_mirror c.property⟩
  invFun c := ⟨(c.val.1, μ.rowLen c.val.1 - 1 - c.val.2), mem_cells_mirror c.property⟩
  left_inv := mirror_cell_involutive μ
  right_inv := mirror_cell_involutive μ

private lemma horizontalMirrorCell_symm_coe (μ : YoungDiagram) (c : ↥μ.cells) :
    ((horizontalMirrorCell μ).symm c).val = (c.val.1, μ.rowLen c.val.1 - 1 - c.val.2) := rfl

/-- The **horizontal-mirror tableau** `horizontalMirror t` reverses the order of entries in each
row of `t`: `horizontalMirror t (i, j) = t (i, μ.rowLen i - 1 - j)`. -/
def horizontalMirror {μ : YoungDiagram} (t : YoungTableau μ) : YoungTableau μ :=
  (horizontalMirrorCell μ).trans t

/-- Evaluation formula for `horizontalMirror t` at a cell `c`. -/
@[simp]
theorem horizontalMirror_apply {μ : YoungDiagram} (t : YoungTableau μ) (c : ↥μ.cells) :
    horizontalMirror t c = t (horizontalMirrorCell μ c) := by rw [horizontalMirror]; rfl

/-- Applying `horizontalMirror` twice recovers the original tableau. -/
@[simp]
theorem horizontalMirror_horizontalMirror {μ : YoungDiagram} (t : YoungTableau μ) :
    horizontalMirror (horizontalMirror t) = t :=
  Equiv.ext fun c ↦ by
    rw [horizontalMirror_apply, horizontalMirror_apply]
    exact congrArg t
      (show horizontalMirrorCell μ (horizontalMirrorCell μ c) = c from mirror_cell_involutive μ c)

/-- `horizontalMirror t` keeps every label in the same row as `t`. -/
@[simp]
theorem rowIndex_horizontalMirror {μ : YoungDiagram} (t : YoungTableau μ) (k : Fin μ.card) :
    rowIndex (horizontalMirror t) k = rowIndex t k := by
  rw [rowIndex_def, rowIndex_def, horizontalMirror, Equiv.symm_trans_apply,
    horizontalMirrorCell_symm_coe]

/-- In row `i = rowIndex t k`, `horizontalMirror t` moves `k` to column
`μ.rowLen i - 1 - colIndex t k`. -/
@[simp]
theorem colIndex_horizontalMirror {μ : YoungDiagram} (t : YoungTableau μ) (k : Fin μ.card) :
    colIndex (horizontalMirror t) k = μ.rowLen (rowIndex t k) - 1 - colIndex t k := by
  rw [colIndex_def, colIndex_def, rowIndex_def, horizontalMirror, Equiv.symm_trans_apply,
    horizontalMirrorCell_symm_coe]

/-- `horizontalMirror t` defines the same tabloid as `t`. -/
@[simp]
theorem tabloid_horizontalMirror {μ : YoungDiagram} (t : YoungTableau μ) :
    tabloid (horizontalMirror t) = tabloid t :=
  tabloid_eq_iff_rowIndex_eq.mpr (funext (rowIndex_horizontalMirror t))

private lemma lt_of_colIndex_rowLen_maps_to {μ : YoungDiagram} (u : YoungTableau μ)
    {q : Equiv.Perm (Fin μ.card)} (hq : q ∈ colSubgroup u) (P : ℕ → Prop) (c : ℕ)
    (hmaps : ∀ y : Fin μ.card, colIndex u y = c → P (rowIndex u y) → P (rowIndex u (q⁻¹ y)))
    {x : Fin μ.card} (hcx : colIndex u x = c) (hxP : ¬ P (rowIndex u x)) :
    ¬ P (rowIndex u (q⁻¹ x)) := by
  classical
  let F : Fin μ.card → ℕ := fun y ↦ rowIndex u (q⁻¹ y)
  let S₀ : Finset (Fin μ.card) := Finset.univ.filter fun y ↦ colIndex u y = c ∧ P (rowIndex u y)
  let T₀ : Finset ℕ := (Finset.range (μ.colLen 0)).filter fun i ↦ c < μ.rowLen i ∧ P i
  have hqinv := mem_colSubgroup.mp (inv_mem hq)
  have hF_inj : Set.InjOn F (Finset.univ.filter fun y ↦ colIndex u y = c) := fun a ha b hb h ↦
    q⁻¹.injective <| rowIndex_colIndex_injective u <| Prod.ext h ((hqinv a).trans
      ((Finset.mem_filter.mp ha).2.trans ((Finset.mem_filter.mp hb).2.symm.trans (hqinv b).symm)))
  have hcard : S₀.card = T₀.card := Finset.card_bij (fun y _ ↦ rowIndex u y)
    (fun y hy ↦ let h := (Finset.mem_filter.mp hy).2; Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (rowIndex_lt_colLen_zero u y), h.1 ▸ colIndex_lt_rowLen u y, h.2⟩)
    (fun a ha b hb h ↦ rowIndex_colIndex_injective u
      (Prod.ext h ((Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm)))
    (fun i hi ↦ by
      obtain ⟨_, hci, hPi⟩ := Finset.mem_filter.mp hi
      obtain ⟨y, hyr, hyc⟩ := exists_rowIndex_colIndex u (YoungDiagram.mem_iff_lt_rowLen.mpr hci)
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc, hyr ▸ hPi⟩, hyr⟩)
  have himg : S₀.image F = T₀ := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun y hy ↦ let h := (Finset.mem_filter.mp hy).2
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (rowIndex_lt_colLen_zero u _),
        by rw [← h.1, ← hqinv y]; exact colIndex_lt_rowLen u _, hmaps y h.1 h.2⟩)
    (by rw [Finset.card_image_iff.mpr (hF_inj.mono fun _ hy ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩), hcard])
  intro hPx
  have hxT₀ : F x ∈ T₀ := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (rowIndex_lt_colLen_zero u _),
      by rw [← hcx, ← hqinv x]; exact colIndex_lt_rowLen u _, hPx⟩
  obtain ⟨y, hyS₀, hyx⟩ := Finset.mem_image.mp (himg.symm ▸ hxT₀)
  exact hxP ((hF_inj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyS₀).2.1⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩) hyx) ▸ (Finset.mem_filter.mp hyS₀).2.2)

private lemma rowLen_rowIndex_relabel_eq_of_tabloid_eq {μ : YoungDiagram} (t : YoungTableau μ)
    {q₁ q₂ : Equiv.Perm (Fin μ.card)} (hq₁ : q₁ ∈ colSubgroup t)
    (hq₂ : q₂ ∈ colSubgroup (horizontalMirror t))
    (htab : tabloid (relabel q₁ t) = tabloid (relabel q₂ (horizontalMirror t))) :
    ∀ x : Fin μ.card, μ.rowLen (rowIndex (relabel q₁ t) x) = μ.rowLen (rowIndex t x) := by
  let s₂ := horizontalMirror t; let r : Fin μ.card → ℕ := rowIndex (relabel q₁ t)
  have hr_t x : r x = rowIndex t (q₁⁻¹ x) := rowIndex_relabel q₁ t x
  have hr_s₂ x : r x = rowIndex s₂ (q₂⁻¹ x) :=
    (congrFun (tabloid_eq_iff_rowIndex_eq.mp htab) x).trans (rowIndex_relabel q₂ s₂ x)
  have hstep : ∀ step ≤ μ.rowLen 0, ∀ x : Fin μ.card,
      μ.rowLen 0 - step < μ.rowLen (rowIndex t x) → μ.rowLen (r x) = μ.rowLen (rowIndex t x) := by
    intro step; induction step with
    | zero => intro _ x hx; have := μ.rowLen_anti 0 (rowIndex t x) (Nat.zero_le _); omega
    | succ step ihOuter =>
      intro hstep_le; have ihO := ihOuter (Nat.le_of_succ_le hstep_le)
      set m : ℕ := μ.rowLen 0 - step
      have hrow_eq_m : ∀ (k : ℕ) (_ : k < m) (x : Fin μ.card),
          μ.rowLen (rowIndex t x) = m → colIndex t x = m - 1 - k → μ.rowLen (r x) = m := by
        intro k; induction k using Nat.strong_induction_on with | _ k ihInner =>
        intro hk_lt_m
        have hstep2a (d : ℕ) (hdk : d < k) (x : Fin μ.card) (hcol_d : colIndex s₂ x = d)
            (hlt_m : μ.rowLen (rowIndex t x) < m) : μ.rowLen (r x) < m := by
          have hnot := lt_of_colIndex_rowLen_maps_to s₂ hq₂ (fun i ↦ m ≤ μ.rowLen i) d
            (fun y hcy hmy ↦ by
              rw [rowIndex_horizontalMirror] at hmy; rw [← hr_s₂ y]
              rcases eq_or_lt_of_le hmy with hmy_eq | hmy_gt
              · have := colIndex_horizontalMirror t y; have hct := colIndex_lt_rowLen t y
                rw [← hmy_eq] at this hct; rw [hcy] at this
                exact le_of_eq (ihInner d hdk (hdk.trans hk_lt_m) y hmy_eq.symm (by omega)).symm
              · rw [ihO y hmy_gt]; exact hmy_gt.le)
            hcol_d (by rw [rowIndex_horizontalMirror]; omega)
          rw [← hr_s₂ x] at hnot; omega
        intro x hxm hxj
        have hnot := lt_of_colIndex_rowLen_maps_to t hq₁ (fun i ↦ μ.rowLen i ≠ m) (m - 1 - k)
          (fun y hcy hne_y ↦ by
            rw [← hr_t y]
            rcases lt_or_gt_of_ne hne_y with hlt | hgt
            · have := hcy ▸ colIndex_lt_rowLen t y
              exact (hstep2a _ (by simp only [s₂, colIndex_horizontalMirror, hcy]; omega)
                y rfl hlt).ne
            · rw [ihO y hgt]; exact hgt.ne') hxj (not_not.mpr hxm)
        rw [← hr_t x] at hnot; exact not_not.mp hnot
      intro x hx
      rcases (by omega : m < μ.rowLen (rowIndex t x) ∨ μ.rowLen (rowIndex t x) = m) with hgt | heq
      · exact ihO x hgt
      · have := heq ▸ colIndex_lt_rowLen t x
        exact (hrow_eq_m (m - 1 - colIndex t x) (by omega) x heq (by omega)).trans heq.symm
  exact fun x ↦ hstep (μ.rowLen 0) le_rfl x
    (by simpa only [Nat.sub_self] using Nat.lt_of_le_of_lt (Nat.zero_le _) (colIndex_lt_rowLen t x))

private lemma card_colFiber_rowLen_eq {μ : YoungDiagram} (j : Fin (μ.rowLen 0))
    (m : Fin (μ.rowLen 0 + 1)) :
    (Finset.univ.filter fun c : ↥(μ.col j.val) ↦ μ.rowLen c.val.1 = m.val).card =
      if j.val < m.val then (shapePartition μ).parts.count m.val else 0 := by
  classical
  have hcount : (shapePartition μ).parts.count m.val =
      ((Finset.range (μ.colLen 0)).filter fun i ↦ μ.rowLen i = m.val).card := by
    rw [shapePartition_parts, YoungDiagram.coe_rowLens, Multiset.count_map]
    simp only [eq_comm (a := m.val)]; rw [← Finset.filter_val, Finset.card_val]
  by_cases hjm : j.val < m.val
  · simp only [hjm, ↓reduceIte, hcount]
    exact Finset.card_bij (fun c _ ↦ c.val.1)
      (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_col_iff.mp c.property).1),
        (Finset.mem_filter.mp hc).2⟩)
      (fun c₁ _ c₂ _ hfst ↦ Subtype.ext (Prod.ext hfst
        ((YoungDiagram.mem_col_iff.mp c₁.property).2.trans
          (YoungDiagram.mem_col_iff.mp c₂.property).2.symm)))
      (fun i hi ↦ let him := (Finset.mem_filter.mp hi).2
        ⟨⟨(i, j.val), YoungDiagram.mem_col_iff.mpr
          ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (him ▸ hjm), rfl⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, him⟩, rfl⟩)
  · simp only [hjm, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨⟨i, j'⟩, hc⟩ _ hcm; obtain ⟨hlt, heq⟩ := YoungDiagram.mem_col_iff.mp hc
    have := YoungDiagram.mem_iff_lt_rowLen.mp hlt; dsimp only at hcm heq; omega

private def colRowMap (μ : YoungDiagram) (j : ℕ) (c : ↥(μ.col j)) : Fin (μ.rowLen 0 + 1) :=
  ⟨μ.rowLen c.val.1, Nat.lt_succ_of_le (μ.rowLen_anti 0 c.val.1 (Nat.zero_le _))⟩

private lemma card_colSubgroup_preserve_rowLen {μ : YoungDiagram} (t : YoungTableau μ) :
    Nat.card {q : colSubgroup t //
        ∀ x, μ.rowLen (rowIndex t (q.val x)) = μ.rowLen (rowIndex t x)} =
      ∏ m ∈ (shapePartition μ).parts.toFinset,
        ((shapePartition μ).parts.count m).factorial ^ m := by
  classical
  let e1 : {q : colSubgroup t //
        ∀ x, μ.rowLen (rowIndex t (q.val x)) = μ.rowLen (rowIndex t x)} ≃
      (∀ j : ℕ, fiberSubgroup (colRowMap μ j)) :=
    (Equiv.subtypeEquiv (q := fun f ↦ ∀ j, f j ∈ fiberSubgroup (colRowMap μ j))
      (colSubgroupMulEquiv t).toEquiv fun q ↦
        ⟨fun hq j ↦ mem_fiberSubgroup.mpr fun c ↦ Fin.ext <| by
          obtain ⟨k, rfl⟩ := (colFiberEquiv t j).surjective c
          change (colRowMap μ j ((colSubgroupMulEquiv t q j) _)).val = (colRowMap μ j _).val
          dsimp [colRowMap]
          rw [colSubgroupMulEquiv_apply_coe, colFiberEquiv_apply_coe, ← rowIndex_def,
            ← rowIndex_def, hq k.val],
        fun hq x ↦ by
          let j := colIndex t x
          have hj := congrArg Fin.val (mem_fiberSubgroup.mp (hq j) (colFiberEquiv t j ⟨x, rfl⟩))
          dsimp [colRowMap] at hj
          rwa [colSubgroupMulEquiv_apply_coe, colFiberEquiv_apply_coe, ← rowIndex_def,
            ← rowIndex_def] at hj⟩).trans
      ⟨fun f j ↦ ⟨f.val j, f.property j⟩, fun g ↦ ⟨fun j ↦ (g j).val, fun j ↦ (g j).property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e2 : (∀ j : ℕ, fiberSubgroup (colRowMap μ j)) ≃
      (∀ j : Fin (μ.rowLen 0), fiberSubgroup (colRowMap μ j.val)) :=
    ⟨fun f j ↦ f j.val, fun g j ↦ if hj : j < μ.rowLen 0 then g ⟨j, hj⟩ else 1,
      fun f ↦ funext fun j ↦ by
        by_cases hj : j < μ.rowLen 0
        · simp [hj]
        · have : IsEmpty ↥(μ.col j) := ⟨fun ⟨⟨i, j'⟩, hc⟩ ↦ by
            obtain ⟨hlt, rfl⟩ := YoungDiagram.mem_col_iff.mp hc
            have := YoungDiagram.mem_iff_lt_rowLen.mp hlt
            have := μ.rowLen_anti 0 i (Nat.zero_le _); omega⟩
          simp only [hj, ↓reduceDIte]; exact Subsingleton.elim _ _,
      fun g ↦ funext fun j ↦ by simp [j.isLt]⟩
  rw [Nat.card_congr (e1.trans e2), Nat.card_pi]
  have hfactor (j : Fin (μ.rowLen 0)) :
      Nat.card (fiberSubgroup (colRowMap μ j.val)) = ∏ m : Fin (μ.rowLen 0 + 1),
        (if j.val < m.val then ((shapePartition μ).parts.count m.val).factorial else 1) := by
    rw [TauCeti.natCard_fiberSubgroup]; refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [show (Finset.univ.filter fun c : ↥(μ.col j.val) ↦ colRowMap μ j.val c = m) =
        Finset.univ.filter fun c : ↥(μ.col j.val) ↦ μ.rowLen c.val.1 = m.val from
      Finset.ext fun _ ↦ by simp [colRowMap, Fin.ext_iff], card_colFiber_rowLen_eq j m]
    split_ifs <;> simp
  simp_rw [hfactor]; rw [Finset.prod_comm]
  have hswap (m : Fin (μ.rowLen 0 + 1)) :
      (∏ j : Fin (μ.rowLen 0),
        if j.val < m.val then ((shapePartition μ).parts.count m.val).factorial else 1) =
        ((shapePartition μ).parts.count m.val).factorial ^ m.val := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1; exact (Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.val, i.isLt.trans_le (Nat.lt_succ_iff.mp m.isLt)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)).trans (Fintype.card_fin m.val)
  simp_rw [hswap]
  rw [← Finset.prod_image (f := fun m ↦ ((shapePartition μ).parts.count m).factorial ^ m)
    (fun _ _ _ _ h ↦ Fin.ext h)]
  exact (Finset.prod_subset (fun m hm ↦ by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp
      (by rwa [shapePartition_parts, Multiset.mem_toFinset, YoungDiagram.coe_rowLens] at hm)
    exact Finset.mem_image.mpr ⟨⟨μ.rowLen i,
      Nat.lt_succ_of_le (μ.rowLen_anti 0 i (Nat.zero_le _))⟩, Finset.mem_univ _, rfl⟩)
    fun m _ hm ↦ by
      rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hm), Nat.factorial_zero,
        one_pow]).symm

/-- **Horizontal-mirror pairing theorem** over any commutative ring `R` (including
characteristic `2`): `⟨e_t, e_{horizontalMirror t}⟩ = ∏ m, (a_m!)^m`. -/
theorem tabloidForm_polytabloid_horizontalMirror (R : Type u) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) :
    tabloidForm (R := R) (shapePartition μ) (polytabloid (R := R) t)
        (polytabloid (R := R) (horizontalMirror t)) =
      ((∏ m ∈ (shapePartition μ).parts.toFinset,
        ((shapePartition μ).parts.count m).factorial ^ m : ℕ) : R) := by
  classical
  set s₂ := horizontalMirror t
  rw [polytabloid_eq_sum (t := t), map_sum, LinearMap.sum_apply]
  have hterm (q₁ : colSubgroup t) :
      tabloidForm (R := R) (shapePartition μ)
          (((Equiv.Perm.sign (q₁ : Equiv.Perm (Fin μ.card)) : ℤ) : R) •
            MonoidAlgebra.single (q₁.val • tabloid t) (1 : R)) (polytabloid (R := R) s₂) =
        if ∀ x, μ.rowLen (rowIndex t (q₁.val x)) = μ.rowLen (rowIndex t x) then 1 else 0 := by
    rw [map_smul, LinearMap.smul_apply, tabloidForm, permutationForm_single_left, smul_eq_mul,
      one_mul]
    by_cases hpres : ∀ x, μ.rowLen (rowIndex t (q₁.val x)) = μ.rowLen (rowIndex t x)
    · have hq₁_s₂ : q₁.val ∈ colSubgroup s₂ := mem_colSubgroup.mpr fun x ↦ by
        simp only [s₂, colIndex_horizontalMirror, hpres x, mem_colSubgroup.mp q₁.property x]
      simp only [hpres]
      rw [show q₁.val • tabloid t = q₁.val • tabloid s₂ by
            simp only [s₂, tabloid_horizontalMirror],
        polytabloid_coeff_smul_tabloid (R := R) s₂ ⟨q₁.val, hq₁_s₂⟩, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self]; simp
    · simp only [hpres, ↓reduceIte]
      rw [polytabloid_coeff_eq_zero_of_forall_ne (R := R) s₂ fun q₂ hq₂ htab ↦ by
        rw [← tabloid_relabel, ← tabloid_relabel] at htab
        have hlen := rowLen_rowIndex_relabel_eq_of_tabloid_eq t q₁.property hq₂ htab.symm
        exact hpres fun x ↦ by simpa [rowIndex_relabel] using (hlen (q₁.val x)).symm, mul_zero]
  rw [Finset.sum_congr rfl fun q₁ _ ↦ hterm q₁, Finset.sum_boole, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, card_colSubgroup_preserve_rowLen]

private lemma shapePartition_ofPartition_count {n : ℕ} (μ : n.Partition) (m : ℕ) :
    (shapePartition (YoungDiagram.ofPartition μ)).parts.count m = μ.parts.count m := by
  rw [shapePartition_parts, YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

/-- For a `p`-regular partition `μ` over a field `k` of prime characteristic `p`, the
horizontal-mirror pairing `⟨e_t, e_{horizontalMirror t}⟩` is nonzero in `k`. -/
theorem tabloidForm_polytabloid_horizontalMirror_ne_zero (k : Type u) {p n : ℕ} [Field k]
    [CharP k p] [Fact p.Prime] {μ : n.Partition} (hμ : IsPRegular p μ)
    (t : YoungTableau (YoungDiagram.ofPartition μ)) :
    tabloidForm (R := k) (shapePartition (YoungDiagram.ofPartition μ))
      (polytabloid (R := k) t) (polytabloid (R := k) (horizontalMirror t)) ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [tabloidForm_polytabloid_horizontalMirror k t]; intro h0
  rw [CharP.cast_eq_zero_iff k p, hp.prime.dvd_finsetProd_iff] at h0
  obtain ⟨m, _, hdm⟩ := h0; have hfac := hp.dvd_of_dvd_pow hdm
  rw [hp.dvd_factorial, shapePartition_ofPartition_count] at hfac
  exact absurd (hμ m) (Nat.not_lt.mpr hfac)

/-- For every `p`-regular partition `μ`, the radical `spechtModuleRadical k μ` is a proper
subrepresentation of `spechtModule (R := k) μ`. -/
theorem spechtModuleRadical_ne_top_of_isPRegular (k : Type u) {p n : ℕ} [Field k] [CharP k p]
    [Fact p.Prime] {μ : n.Partition} (hμ : IsPRegular p μ) : spechtModuleRadical k μ ≠ ⊤ := by
  obtain ⟨t⟩ := YoungTableau.nonempty (YoungDiagram.ofPartition μ)
  exact (spechtModuleRadical_ne_top_iff_exists_tabloidForm_ne_zero k μ).mpr
    ⟨t, horizontalMirror t, tabloidForm_polytabloid_horizontalMirror_ne_zero k hμ t⟩

/-- For every `p`-regular partition `μ`, `D_k^μ = spechtHead k μ` is a simple `k[S_n]`-module. -/
theorem isSimpleModule_spechtHead_of_isPRegular (k : Type u) {p n : ℕ} [Field k] [CharP k p]
    [Fact p.Prime] {μ : n.Partition} (hμ : IsPRegular p μ) :
    IsSimpleModule k[Equiv.Perm (Fin n)] (_root_.Representation.asModule (spechtHead k μ)) :=
  isSimpleModule_spechtHead k μ (spechtModuleRadical_ne_top_of_isPRegular k hμ)

/-- For every `p`-regular partition `μ`, `spechtHead k μ` is an irreducible representation. -/
theorem isIrreducible_spechtHead_of_isPRegular (k : Type u) {p n : ℕ} [Field k] [CharP k p]
    [Fact p.Prime] {μ : n.Partition} (hμ : IsPRegular p μ) :
    _root_.Representation.IsIrreducible (spechtHead k μ) :=
  isIrreducible_spechtHead k μ (spechtModuleRadical_ne_top_of_isPRegular k hμ)

/-- The modular simple head `D_k^μ` bundled as an object of `FDRep k (Equiv.Perm (Fin n))`. -/
noncomputable def spechtHeadFDRep (k : Type u) [Field k] {n : ℕ} (μ : n.Partition) :
    FDRep k (Equiv.Perm (Fin n)) :=
  have : FiniteDimensional k
      ((spechtModule (R := k) μ).V ⧸ (spechtModuleRadical k μ).toSubmodule) :=
    Module.Finite.quotient k _
  FDRep.of (spechtHead k μ)

/-- For every `p`-regular partition `μ`, `spechtHeadFDRep k μ` is simple in `FDRep k S_n`. -/
theorem simple_spechtHeadFDRep_of_isPRegular (k : Type u) {p n : ℕ} [Field k] [CharP k p]
    [Fact p.Prime] {μ : n.Partition} (hμ : IsPRegular p μ) : Simple (spechtHeadFDRep k μ) :=
  have : _root_.Representation.IsIrreducible (spechtHeadFDRep k μ).ρ :=
    (FDRep.of_ρ' (spechtHead k μ)).symm ▸ isIrreducible_spechtHead_of_isPRegular k hμ
  FDRep.simple_of_isIrreducible (spechtHeadFDRep k μ)

end HorizontalMirror

/-! ### Part 3: Triangularity, Distinctness, Multiplicity One, and Brauer–Nesbitt Transfer -/

section TriangularityAndMultiplicityOne

private noncomputable def transportedColAntisym (R : Type u) [CommRing R] {n : ℕ}
    (lam : n.Partition) (t : YoungTableau (YoungDiagram.ofPartition lam)) :
    R[Equiv.Perm (Fin n)] :=
  MonoidAlgebra.mapDomain
    ((finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.symm.toMonoidHom)
    (columnAntisymmetrizer (R := R) t)

private theorem asAlgebraHom_comp_transportedColAntisym {R : Type u} [CommRing R] {n : ℕ}
    (lam : n.Partition) (t : YoungTableau (YoungDiagram.ofPartition lam))
    {V : Type*} [AddCommGroup V] [Module R V]
    (σ : _root_.Representation R (Equiv.Perm (Fin (YoungDiagram.ofPartition lam).card)) V) :
    _root_.Representation.asAlgebraHom
        (σ.comp (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom)
        (transportedColAntisym R lam t) =
      _root_.Representation.asAlgebraHom σ (columnAntisymmetrizer (R := R) t) := by
  rw [transportedColAntisym, _root_.Representation.asAlgebraHom_def, MonoidAlgebra.lift_mapDomain,
    show (σ.comp (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom).comp
        (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.symm.toMonoidHom = σ from
      by ext g u; exact congrArg (fun τ ↦ σ τ u) (by ext i; simp),
    ← _root_.Representation.asAlgebraHom_def]

private noncomputable def permutationModuleShapeEquiv (R : Type u) [CommRing R]
    {m : ℕ} {μ₁ μ₂ : m.Partition} (h : μ₁ = μ₂) :
    _root_.Representation.Equiv (permutationModule (R := R) μ₁).ρ
      (permutationModule (R := R) μ₂).ρ := by subst h; exact _root_.Representation.Equiv.refl _

private noncomputable def permutationModuleCastEquiv (R : Type u) [CommRing R] {m n : ℕ}
    (hm : m = n) (μ : n.Partition) : _root_.Representation.Equiv
      ((permutationModule (R := R) (Equiv.cast (congrArg Nat.Partition hm.symm) μ)).ρ.comp
        (finCongr hm.symm).permCongrHom.toMonoidHom) (permutationModule (R := R) μ).ρ := by
  subst hm
  exact _root_.Representation.Equiv.mk (LinearEquiv.refl R _) fun σ ↦ LinearMap.ext fun v ↦
    congrArg (fun τ ↦ (permutationModule (R := R) μ).ρ τ v) (by ext i; rfl)

private theorem shapePartition_ofPartition_eq_cast {n : ℕ} (μ : n.Partition) :
    shapePartition (YoungDiagram.ofPartition μ) =
      Equiv.cast (congrArg Nat.Partition (YoungDiagram.card_ofPartition μ).symm) μ :=
  Nat.Partition.ext <| by
    rw [TauCeti.parts_equivCast (YoungDiagram.card_ofPartition μ).symm μ, shapePartition_parts,
      YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

private theorem dominates_cast_iff {m n : ℕ} (hm : m = n) (lam μ : n.Partition) :
    (Equiv.cast (congrArg Nat.Partition hm.symm) lam).Dominates
        (Equiv.cast (congrArg Nat.Partition hm.symm) μ) ↔ lam.Dominates μ := by subst hm; rfl

private theorem transportedColAntisym_smul_spechtModule (R : Type u) [CommRing R] {n : ℕ}
    (lam : n.Partition) (t : YoungTableau (YoungDiagram.ofPartition lam))
    (v : _root_.Representation.asModule (spechtModule (R := R) lam).ρ) :
    ((_root_.Representation.asModuleEquiv (spechtModule (R := R) lam).ρ
        (transportedColAntisym R lam t • v) : (spechtModule (R := R) lam).V) :
        (permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition lam))).V) =
      tabloidForm (R := R) (shapePartition (YoungDiagram.ofPartition lam))
          (polytabloid (R := R) t)
          (_root_.Representation.asModuleEquiv (spechtModule (R := R) lam).ρ v).val •
        polytabloid (R := R) t := by
  rw [_root_.Representation.asModuleEquiv_map_smul, show (spechtModule (R := R) lam).ρ =
      (spechtSubrepresentation (R := R) (YoungDiagram.ofPartition lam)).toRepresentation.comp
        (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom from
      FDRep.of_ρ' _, asAlgebraHom_comp_transportedColAntisym,
    Subrepresentation.coe_toRepresentation_asAlgebraHom_apply,
    asAlgebraHom_columnAntisymmetrizer_eq_tabloidForm_smul_polytabloid]

private theorem transportedColAntisym_smul_permutationModule_eq_zero_of_not_dominates
    (R : Type u) [CommRing R] {n : ℕ} {lam μ : n.Partition} (hnot : ¬ lam.Dominates μ)
    (t : YoungTableau (YoungDiagram.ofPartition lam))
    (v : _root_.Representation.asModule (permutationModule (R := R) μ).ρ) :
    transportedColAntisym R lam t • v = 0 := by
  let D := YoungDiagram.ofPartition lam; let hm := YoungDiagram.card_ofPartition lam
  let μ' : D.card.Partition := Equiv.cast (congrArg Nat.Partition hm.symm) μ
  let eCast := permutationModuleCastEquiv R hm μ
  have hnot' : ¬ (shapePartition D).Dominates μ' := by
    rwa [shapePartition_ofPartition_eq_cast lam, dominates_cast_iff hm lam μ]
  apply (_root_.Representation.asModuleEquiv (permutationModule (R := R) μ).ρ).injective
  rw [map_zero, _root_.Representation.asModuleEquiv_map_smul, ← eCast.toLinearEquiv.apply_symm_apply
    (_root_.Representation.asModuleEquiv (permutationModule (R := R) μ).ρ v)]
  change _root_.Representation.asAlgebraHom (permutationModule (R := R) μ).ρ
    (transportedColAntisym R lam t) (eCast _) = 0
  rw [← _root_.Representation.Equiv.coe_toIntertwiningMap,
    ← eCast.toIntertwiningMap.apply_asAlgebraHom, asAlgebraHom_comp_transportedColAntisym,
    asAlgebraHom_columnAntisymmetrizer_apply_eq_zero_of_not_dominates_ring R t μ' hnot' _, map_zero]

private noncomputable def spechtModuleInclusion (R : Type u) [CommRing R] {n : ℕ}
    (μ : n.Partition) :
    _root_.Representation.asModule (spechtModule (R := R) μ).ρ →ₗ[R[Equiv.Perm (Fin n)]]
      _root_.Representation.asModule (permutationModule (R := R) μ).ρ :=
  let D := YoungDiagram.ofPartition μ; let hm := YoungDiagram.card_ofPartition μ
  let eμ := (finCongr hm.symm).permCongrHom
  let eqShape := permutationModuleShapeEquiv R (shapePartition_ofPartition_eq_cast μ)
  let eCast := permutationModuleCastEquiv R hm μ
  _root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _
    { toLinearMap := (eCast.toLinearMap.comp eqShape.toLinearMap).comp
        (spechtSubrepresentation (R := R) D).toSubmodule.subtype
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
        dsimp only [LinearMap.comp_apply]
        rw [show (spechtModule (R := R) μ).ρ =
          (spechtSubrepresentation (R := R) D).toRepresentation.comp eμ.toMonoidHom from
          FDRep.of_ρ' _]
        exact (congrArg eCast (LinearMap.congr_fun (eqShape.isIntertwining' (eμ g)) _)).trans
          (LinearMap.congr_fun (eCast.isIntertwining' g) _) }

private theorem spechtModuleInclusion_injective (R : Type u) [CommRing R] {n : ℕ}
    (μ : n.Partition) : Function.Injective (spechtModuleInclusion R μ) := fun x y h ↦ by
  let D := YoungDiagram.ofPartition μ; let hm := YoungDiagram.card_ofPartition μ
  let sub := (spechtSubrepresentation (R := R) D).toSubmodule.subtype
  let eqS := permutationModuleShapeEquiv R (shapePartition_ofPartition_eq_cast μ)
  let eC := permutationModuleCastEquiv R hm μ
  let eM := _root_.Representation.asModuleEquiv (spechtModule (R := R) μ).ρ
  have h1 := congrArg (_root_.Representation.asModuleEquiv (permutationModule (R := R) μ).ρ) h
  change eC (eqS (sub (eM x))) = eC (eqS (sub (eM y))) at h1
  exact eM.injective <| Subtype.ext <| eqS.toLinearEquiv.injective (eC.toLinearEquiv.injective h1)

private theorem exists_transportedColAntisym_smul_ne_zero_spechtHead (k : Type u) {p n : ℕ}
    [Field k] [CharP k p] [Fact p.Prime] {lam : n.Partition} (hlam : IsPRegular p lam)
    (t : YoungTableau (YoungDiagram.ofPartition lam)) :
    ∃ s : _root_.Representation.asModule (spechtHead k lam),
      transportedColAntisym k lam t • s ≠ 0 := by
  let v₂ : (spechtModule (R := k) lam).V :=
    ⟨polytabloid (R := k) (horizontalMirror t), polytabloid_mem_spechtSubrepresentation _⟩
  let w := (_root_.Representation.asModuleEquiv (spechtModule (R := k) lam).ρ).symm v₂
  let eQ := spechtHeadAsModuleEquivQuotient k lam
  refine ⟨eQ.symm (Submodule.Quotient.mk w), fun h0 ↦ ?_⟩
  have hact := congrArg eQ h0
  rw [eQ.map_smul, LinearEquiv.apply_symm_apply, map_zero, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero] at hact
  have hrad := (mem_spechtModuleRadical_iff k lam
    (_root_.Representation.asModuleEquiv (spechtModule (R := k) lam).ρ
      (transportedColAntisym k lam t • w))).mp hact v₂
  rw [spechtModuleForm_apply, transportedColAntisym_smul_spechtModule k lam t w,
    LinearEquiv.apply_symm_apply, map_smul, smul_eq_mul,
    TauCeti.permutationForm_comm v₂.val (polytabloid (R := k) t)] at hrad
  exact tabloidForm_polytabloid_horizontalMirror_ne_zero k hlam t (mul_self_eq_zero.mp hrad)

private theorem transportedColAntisym_smul_spechtModuleRadical_eq_zero (k : Type u) [Field k]
    {n : ℕ} (lam : n.Partition) (t : YoungTableau (YoungDiagram.ofPartition lam))
    (v : (spechtModuleRadical k lam).asSubmodule) : transportedColAntisym k lam t • v = 0 := by
  have h0 := (mem_spechtModuleRadical_iff k lam
    (_root_.Representation.asModuleEquiv (spechtModule (R := k) lam).ρ v.val)).mp v.property
    ⟨polytabloid (R := k) t, polytabloid_mem_spechtSubrepresentation t⟩
  have hcoe := transportedColAntisym_smul_spechtModule k lam t v.val
  rw [spechtModuleForm_apply] at h0; rw [h0, zero_smul] at hcoe
  exact Subtype.ext <| (_root_.Representation.asModuleEquiv
    (spechtModule (R := k) lam).ρ).injective <| Subtype.ext <| by
      simpa only [Submodule.coe_smul, ZeroMemClass.coe_zero, map_zero] using hcoe

private theorem smul_subquotient_eq_zero_of_forall_smul_eq_zero {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] {b : R} (hb : ∀ x : M, b • x = 0)
    (W₁ W₂ : Submodule R M) (q : ↥W₂ ⧸ W₁.submoduleOf W₂) : b • q = 0 := by
  induction q using Submodule.Quotient.induction_on with | H x =>
  rw [← Submodule.Quotient.mk_smul, show b • x = 0 from Subtype.ext (hb x.val),
    Submodule.Quotient.mk_zero]

private theorem smul_eq_zero_of_isCompositionFactorAt {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] {b : R} (hb : ∀ x : M, b • x = 0)
    {s : CompositionSeries (Submodule R M)} {i : Fin s.length}
    {S : Type*} [AddCommGroup S] [Module R S] (hi : TauCeti.IsCompositionFactorAt s i S)
    (u : S) : b • u = 0 := by
  obtain ⟨e⟩ := TauCeti.isCompositionFactorAt_iff.mp hi
  apply e.symm.injective; rw [e.symm.map_smul, map_zero]
  rcases Submodule.Quotient.mk_surjective _ (e.symm u) with ⟨x, hx⟩
  rw [← hx, ← Submodule.Quotient.mk_smul, show b • x = 0 from Subtype.ext (hb x.val),
    Submodule.Quotient.mk_zero]

private lemma rep_na {k : Type u} [Field k] {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (ρ : _root_.Representation k (Equiv.Perm (Fin n)) V) :
    IsNoetherian k[Equiv.Perm (Fin n)] ρ.asModule ∧ IsArtinian k[Equiv.Perm (Fin n)] ρ.asModule :=
  ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩
private lemma grpAlg_fin (k : Type u) [Field k] (n : ℕ) : Module.Finite k k[Equiv.Perm (Fin n)] :=
  Module.Finite.of_basis (MonoidAlgebra.basis _ k)
private lemma grpAlg_artRing (k : Type u) [Field k] (n : ℕ) :
    IsArtinianRing k[Equiv.Perm (Fin n)] := have := grpAlg_fin k n; IsArtinianRing.of_finite k _

/-- **Triangularity on subquotients of permutation modules**: if `lam` is `p`-regular and `D_k^lam`
is isomorphic to a subquotient `W₂ ⧸ W₁.submoduleOf W₂` of `M_k^μ`, then `lam.Dominates μ`. -/
theorem dominates_of_subquotient_permutationModule {k : Type u} {p n : ℕ} [Field k] [CharP k p]
    [Fact p.Prime] {lam μ : n.Partition} (hlam : IsPRegular p lam)
    {W₁ W₂ : Submodule k[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (permutationModule (R := k) μ).ρ)}
    (e : _root_.Representation.asModule (spechtHead k lam) ≃ₗ[k[Equiv.Perm (Fin n)]]
      (↥W₂ ⧸ W₁.submoduleOf W₂)) : lam.Dominates μ := by
  by_contra hnot; obtain ⟨t⟩ := YoungTableau.nonempty (YoungDiagram.ofPartition lam)
  obtain ⟨s, hs⟩ := exists_transportedColAntisym_smul_ne_zero_spechtHead k hlam t
  have h0 := smul_subquotient_eq_zero_of_forall_smul_eq_zero
    (transportedColAntisym_smul_permutationModule_eq_zero_of_not_dominates k hnot t) W₁ W₂ (e s)
  rw [← e.map_smul, map_eq_zero_iff _ e.injective] at h0; exact hs h0

/-- **Hom triangularity**: if `lam` is `p`-regular and there is a nonzero `k[S_n]`-linear map from
`S_k^μ` to `D_k^lam`, then `lam.Dominates μ`. -/
theorem dominates_of_nonzero_hom_spechtModule_spechtHead {k : Type u} {p n : ℕ} [Field k]
    [CharP k p] [Fact p.Prime] {lam μ : n.Partition} (hlam : IsPRegular p lam)
    {f : _root_.Representation.asModule (spechtModule (R := k) μ).ρ →ₗ[k[Equiv.Perm (Fin n)]]
      _root_.Representation.asModule (spechtHead k lam)} (hf : f ≠ 0) : lam.Dominates μ := by
  by_contra hnot; have := isSimpleModule_spechtHead_of_isPRegular k hlam
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp <|
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot ↦ hf (LinearMap.range_eq_bot.mp hbot)
  obtain ⟨t⟩ := YoungTableau.nonempty (YoungDiagram.ofPartition lam)
  obtain ⟨s, hs⟩ := exists_transportedColAntisym_smul_ne_zero_spechtHead k hlam t
  obtain ⟨x, rfl⟩ := hsurj s
  have hx0 : transportedColAntisym k lam t • x = 0 := spechtModuleInclusion_injective k μ (by
    rw [map_smul, map_zero]
    exact transportedColAntisym_smul_permutationModule_eq_zero_of_not_dominates k hnot t _)
  exact hs (by rw [← f.map_smul, hx0, map_zero])

/-- If `D_k^lam` (`p`-regular) has nonzero Jordan–Hölder multiplicity in `M_k^μ`, then
`lam.Dominates μ`. -/
theorem dominates_of_jordanHolderMultiplicity_permutationModule_ne_zero {k : Type u} {p n : ℕ}
    [Field k] [CharP k p] [Fact p.Prime] {lam μ : n.Partition} (hlam : IsPRegular p lam)
    (h : have : IsNoetherian k[Equiv.Perm (Fin n)]
             (_root_.Representation.asModule (permutationModule (R := k) μ).ρ) :=
           isNoetherian_of_tower k inferInstance
         have : IsArtinian k[Equiv.Perm (Fin n)]
             (_root_.Representation.asModule (permutationModule (R := k) μ).ρ) :=
           isArtinian_of_tower k inferInstance
         TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
           (_root_.Representation.asModule (permutationModule (R := k) μ).ρ)
           (_root_.Representation.asModule (spechtHead k lam)) ≠ 0) : lam.Dominates μ := by
  have hna := rep_na (permutationModule (R := k) μ).ρ; have := hna.1; have := hna.2
  obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian
    k[Equiv.Perm (Fin n)] (_root_.Representation.asModule (permutationModule (R := k) μ).ρ)
  obtain ⟨i, hi⟩ := (TauCeti.jordanHolderMultiplicity_ne_zero_iff s hbot htop _).mp h
  exact dominates_of_subquotient_permutationModule hlam
    (TauCeti.isCompositionFactorAt_iff.mp hi).some.symm

/-- If `D_k^lam` (`p`-regular) has nonzero Jordan–Hölder multiplicity in `S_k^μ`, then
`lam.Dominates μ`. -/
theorem dominates_of_jordanHolderMultiplicity_spechtModule_ne_zero {k : Type u} {p n : ℕ}
    [Field k] [CharP k p] [Fact p.Prime] {lam μ : n.Partition} (hlam : IsPRegular p lam)
    (h : have : IsNoetherian k[Equiv.Perm (Fin n)]
             (_root_.Representation.asModule (spechtModule (R := k) μ).ρ) :=
           isNoetherian_of_tower k inferInstance
         have : IsArtinian k[Equiv.Perm (Fin n)]
             (_root_.Representation.asModule (spechtModule (R := k) μ).ρ) :=
           isArtinian_of_tower k inferInstance
         TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
           (_root_.Representation.asModule (spechtModule (R := k) μ).ρ)
           (_root_.Representation.asModule (spechtHead k lam)) ≠ 0) : lam.Dominates μ := by
  have hpna := rep_na (permutationModule (R := k) μ).ρ; have := hpna.1; have := hpna.2
  have hsna := rep_na (spechtModule (R := k) μ).ρ; have := hsna.1; have := hsna.2
  exact dominates_of_jordanHolderMultiplicity_permutationModule_ne_zero hlam <| Nat.ne_of_gt <|
    lt_of_lt_of_le (Nat.pos_of_ne_zero h) <| TauCeti.jordanHolderMultiplicity_le_of_injective
      (S := _root_.Representation.asModule (spechtHead k lam))
      (spechtModuleInclusion k μ) (spechtModuleInclusion_injective k μ)

/-- If `¬ lam.Dominates μ` and `lam` is `p`-regular, then `[M_k^μ : D_k^lam] = 0`. -/
theorem jordanHolderMultiplicity_permutationModule_eq_zero_of_not_dominates {k : Type u} {p n : ℕ}
    [Field k] [CharP k p] [Fact p.Prime] {lam μ : n.Partition} (hlam : IsPRegular p lam)
    (hnot : ¬ lam.Dominates μ) :
    have : IsNoetherian k[Equiv.Perm (Fin n)]
        (_root_.Representation.asModule (permutationModule (R := k) μ).ρ) :=
      isNoetherian_of_tower k inferInstance
    have : IsArtinian k[Equiv.Perm (Fin n)]
        (_root_.Representation.asModule (permutationModule (R := k) μ).ρ) :=
      isArtinian_of_tower k inferInstance
    TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (permutationModule (R := k) μ).ρ)
      (_root_.Representation.asModule (spechtHead k lam)) = 0 :=
  by_contra fun h ↦ hnot (dominates_of_jordanHolderMultiplicity_permutationModule_ne_zero hlam h)

/-- If `¬ lam.Dominates μ` and `lam` is `p`-regular, then `[S_k^μ : D_k^lam] = 0`. -/
theorem jordanHolderMultiplicity_spechtModule_eq_zero_of_not_dominates {k : Type u} {p n : ℕ}
    [Field k] [CharP k p] [Fact p.Prime] {lam μ : n.Partition} (hlam : IsPRegular p lam)
    (hnot : ¬ lam.Dominates μ) :
    have : IsNoetherian k[Equiv.Perm (Fin n)]
        (_root_.Representation.asModule (spechtModule (R := k) μ).ρ) :=
      isNoetherian_of_tower k inferInstance
    have : IsArtinian k[Equiv.Perm (Fin n)]
        (_root_.Representation.asModule (spechtModule (R := k) μ).ρ) :=
      isArtinian_of_tower k inferInstance
    TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (spechtModule (R := k) μ).ρ)
      (_root_.Representation.asModule (spechtHead k lam)) = 0 :=
  by_contra fun h ↦ hnot (dominates_of_jordanHolderMultiplicity_spechtModule_ne_zero hlam h)

/-- If `lam` is `p`-regular and `D_k^lam ≃ₗ[k[S_n]] D_k^μ`, then `lam.Dominates μ`. -/
theorem dominates_of_spechtHead_linearEquiv {k : Type u} {p n : ℕ} [Field k] [CharP k p]
    [Fact p.Prime] {lam : n.Partition} (μ : n.Partition) (hlam : IsPRegular p lam)
    (e : _root_.Representation.asModule (spechtHead k lam) ≃ₗ[k[Equiv.Perm (Fin n)]]
      _root_.Representation.asModule (spechtHead k μ)) : lam.Dominates μ := by
  let f := e.symm.toLinearMap.comp ((spechtHeadAsModuleEquivQuotient k μ).symm.toLinearMap.comp
    (spechtModuleRadical k μ).asSubmodule.mkQ)
  refine dominates_of_nonzero_hom_spechtModule_spechtHead (k := k) hlam (f := f) fun h0 ↦ ?_
  have := isSimpleModule_spechtHead_of_isPRegular k hlam
  have := IsSimpleModule.nontrivial k[Equiv.Perm (Fin n)]
    (_root_.Representation.asModule (spechtHead k lam))
  obtain ⟨s, hs⟩ := exists_ne (0 : _root_.Representation.asModule (spechtHead k lam))
  obtain ⟨x, hx⟩ := (spechtModuleRadical k μ).asSubmodule.mkQ_surjective
    (spechtHeadAsModuleEquivQuotient k μ (e s))
  have hfx := LinearMap.congr_fun h0 x; dsimp only [f] at hfx
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    LinearMap.zero_apply] at hfx
  exact hs hfx

/-- **Pairwise distinctness of `D_k^μ`**: if `lam` and `μ` are `p`-regular and `D_k^lam ≃ D_k^μ`,
then `lam = μ`. -/
theorem eq_of_spechtHead_linearEquiv {k : Type u} {p n : ℕ} [Field k] [CharP k p]
    [Fact p.Prime] {lam μ : n.Partition} (hlam : IsPRegular p lam) (hμ : IsPRegular p μ)
    (e : _root_.Representation.asModule (spechtHead k lam) ≃ₗ[k[Equiv.Perm (Fin n)]]
      _root_.Representation.asModule (spechtHead k μ)) : lam = μ :=
  (dominates_of_spechtHead_linearEquiv μ hlam e).antisymm
    (dominates_of_spechtHead_linearEquiv lam hμ e.symm)

private noncomputable def spechtHeadFDRepAsModuleEquiv (k : Type u) [Field k] {n : ℕ}
    (μ : n.Partition) :
    _root_.Representation.asModule (spechtHeadFDRep k μ).ρ ≃ₗ[k[Equiv.Perm (Fin n)]]
      _root_.Representation.asModule (spechtHead k μ) :=
  TauCeti.Representation.asModuleLinearEquivOfEquiv
    (_root_.Representation.Equiv.mk (LinearEquiv.refl k _) fun σ ↦ LinearMap.ext fun v ↦
      congrArg (fun ρ ↦ ρ σ v) (FDRep.of_ρ' (spechtHead k μ)))

/-- For `p`-regular `lam, μ`, `spechtHeadFDRep k lam ≅ spechtHeadFDRep k μ` iff `lam = μ`. -/
theorem spechtHeadFDRep_iso_iff_of_isPRegular {k : Type u} {p n : ℕ} [Field k] [CharP k p]
    [Fact p.Prime] {lam μ : n.Partition} (hlam : IsPRegular p lam) (hμ : IsPRegular p μ) :
    Nonempty (spechtHeadFDRep k lam ≅ spechtHeadFDRep k μ) ↔ lam = μ :=
  ⟨fun ⟨i⟩ ↦ eq_of_spechtHead_linearEquiv hlam hμ ((spechtHeadFDRepAsModuleEquiv k lam).symm.trans
    ((TauCeti.Representation.asModuleLinearEquivOfEquiv (FDRep.isoToEquiv i)).trans
      (spechtHeadFDRepAsModuleEquiv k μ))),
    by rintro rfl; exact ⟨Iso.refl _⟩⟩

/-- For `p`-regular `lam`, `D_k^lam` does not occur in the radical `spechtModuleRadical k lam`:
`[rad(S_k^lam) : D_k^lam] = 0`. -/
theorem jordanHolderMultiplicity_spechtHead_spechtModuleRadical_eq_zero {k : Type u} {p n : ℕ}
    [Field k] [CharP k p] [Fact p.Prime] {lam : n.Partition} (hlam : IsPRegular p lam) :
    have : IsNoetherian k[Equiv.Perm (Fin n)] (spechtModuleRadical k lam).asSubmodule :=
      have : IsNoetherian k[Equiv.Perm (Fin n)]
          (_root_.Representation.asModule (spechtModule (R := k) lam).ρ) :=
        isNoetherian_of_tower k inferInstance
      isNoetherian_submodule' (spechtModuleRadical k lam).asSubmodule
    have : IsArtinian k[Equiv.Perm (Fin n)] (spechtModuleRadical k lam).asSubmodule :=
      have : IsArtinian k[Equiv.Perm (Fin n)]
          (_root_.Representation.asModule (spechtModule (R := k) lam).ρ) :=
        isArtinian_of_tower k inferInstance
      isArtinian_of_le (le_top : (spechtModuleRadical k lam).asSubmodule ≤ ⊤)
    TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
      (spechtModuleRadical k lam).asSubmodule
      (_root_.Representation.asModule (spechtHead k lam)) = 0 := by
  have hsna := rep_na (spechtModule (R := k) lam).ρ; have := hsna.1; have := hsna.2
  have : IsNoetherian k[Equiv.Perm (Fin n)] (spechtModuleRadical k lam).asSubmodule :=
    isNoetherian_submodule' _
  have : IsArtinian k[Equiv.Perm (Fin n)] (spechtModuleRadical k lam).asSubmodule :=
    isArtinian_of_le (le_top : (spechtModuleRadical k lam).asSubmodule ≤ ⊤)
  suffices h0 : TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
      (spechtModuleRadical k lam).asSubmodule
      (_root_.Representation.asModule (spechtHead k lam)) = 0 from h0
  obtain ⟨s, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian
    k[Equiv.Perm (Fin n)] (spechtModuleRadical k lam).asSubmodule
  rw [← TauCeti.compositionMultiplicity_eq_jordanHolderMultiplicity s hbot htop]
  by_contra hne; obtain ⟨i, hi⟩ := (TauCeti.compositionMultiplicity_ne_zero_iff s _).mp hne
  obtain ⟨t⟩ := YoungTableau.nonempty (YoungDiagram.ofPartition lam)
  obtain ⟨u, hu⟩ := exists_transportedColAntisym_smul_ne_zero_spechtHead k hlam t
  exact hu (smul_eq_zero_of_isCompositionFactorAt
    (transportedColAntisym_smul_spechtModuleRadical_eq_zero k lam t) hi u)

/-- **Multiplicity one for `D_k^lam` in `S_k^lam`**: for every `p`-regular partition `lam`,
`D_k^lam` occurs with Jordan–Hölder multiplicity `1` in `S_k^lam`. -/
theorem jordanHolderMultiplicity_spechtHead_spechtModule_eq_one {k : Type u} {p n : ℕ} [Field k]
    [CharP k p] [Fact p.Prime] {lam : n.Partition} (hlam : IsPRegular p lam) :
    have : IsNoetherian k[Equiv.Perm (Fin n)]
        (_root_.Representation.asModule (spechtModule (R := k) lam).ρ) :=
      isNoetherian_of_tower k inferInstance
    have : IsArtinian k[Equiv.Perm (Fin n)]
        (_root_.Representation.asModule (spechtModule (R := k) lam).ρ) :=
      isArtinian_of_tower k inferInstance
    TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (spechtModule (R := k) lam).ρ)
      (_root_.Representation.asModule (spechtHead k lam)) = 1 := by
  have hsna := rep_na (spechtModule (R := k) lam).ρ; have := hsna.1; have := hsna.2
  suffices h1 : TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (spechtModule (R := k) lam).ρ)
      (_root_.Representation.asModule (spechtHead k lam)) = 1 from h1
  let eQ := (spechtHeadAsModuleEquivQuotient k lam).symm
  have := isSimpleModule_spechtHead_of_isPRegular k hlam
  have := eQ.symm.isSimpleModule_iff.mp inferInstance
  rw [TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient
      (spechtModuleRadical k lam).asSubmodule,
    jordanHolderMultiplicity_spechtHead_spechtModuleRadical_eq_zero hlam,
    TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ eQ, zero_add]

/-- Along any composition series of `S_k^lam` from `⊥` to `⊤`, `D_k^lam` occurs exactly once. -/
theorem compositionMultiplicity_spechtHead_spechtModule_eq_one {k : Type u} {p n : ℕ} [Field k]
    [CharP k p] [Fact p.Prime] {lam : n.Partition} (hlam : IsPRegular p lam)
    (s : CompositionSeries (Submodule k[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (spechtModule (R := k) lam).ρ)))
    (hbot : s.head = ⊥) (htop : s.last = ⊤) :
    TauCeti.compositionMultiplicity s (_root_.Representation.asModule (spechtHead k lam)) = 1 :=
  have hsna := rep_na (spechtModule (R := k) lam).ρ; have := hsna.1; have := hsna.2
  (TauCeti.compositionMultiplicity_eq_jordanHolderMultiplicity s hbot htop _).trans
    (jordanHolderMultiplicity_spechtHead_spechtModule_eq_one hlam)

/-- Grothendieck-group form of multiplicity one: `[S_k^lam]` has `D_k^lam`-coordinate `1` in
`G_0(k[S_n])`. -/
theorem jordanHolderCoordinate_spechtHead_spechtModule_eq_one {k : Type u} {p n : ℕ} [Field k]
    [CharP k p] [Fact p.Prime] {lam : n.Partition} (hlam : IsPRegular p lam) :
    have : IsArtinianRing k[Equiv.Perm (Fin n)] :=
      have : Module.Finite k k[Equiv.Perm (Fin n)] :=
        Module.Finite.of_basis (MonoidAlgebra.basis _ k)
      IsArtinianRing.of_finite k _
    have : Module.Finite k[Equiv.Perm (Fin n)]
        (_root_.Representation.asModule (spechtModule (R := k) lam).ρ) :=
      Module.Finite.of_restrictScalars_finite k k[Equiv.Perm (Fin n)] _
    TauCeti.jordanHolderCoordinate k[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (spechtHead k lam))
      (TauCeti.ExactK0.of (FGModuleCat.of k[Equiv.Perm (Fin n)]
        (_root_.Representation.asModule (spechtModule (R := k) lam).ρ))) = 1 :=
  have := grpAlg_artRing k n
  have : Module.Finite k[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (spechtModule (R := k) lam).ρ) :=
    Module.Finite.of_restrictScalars_finite k k[Equiv.Perm (Fin n)] _
  (TauCeti.jordanHolderCoordinate_of _ _ _).trans <| by
    exact_mod_cast jordanHolderMultiplicity_spechtHead_spechtModule_eq_one hlam

section BrauerNesbittK0
-- `TauCeti.decompositionMapK0` requires `R`, `K`, `k`, and `G = Equiv.Perm (Fin n)` in `Type 0`.
variable {R K k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Field k] [Algebra R k]

/-- **Brauer decomposition of the ordinary Specht module**: in `G_0(k[S_n])`,
`d([S_K^μ]) = [S_k^μ]`. -/
theorem decompositionMapK0_spechtModule (hπ_surj : Function.Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) {n : ℕ} (μ : n.Partition) :
    TauCeti.decompositionMapK0 hπ_surj hπ_ker
        (TauCeti.ExactK0.of (TauCeti.asModuleFG (spechtModule (R := K) μ).ρ)) =
      TauCeti.ExactK0.of (TauCeti.asModuleFG (spechtModule (R := k) μ).ρ) := by
  have := moduleFinite_spechtModule R μ; have := moduleFree_spechtModule R μ
  have : Module.Finite k[Equiv.Perm (Fin n)] (_root_.Representation.baseChange k
      (spechtModule (R := R) μ).ρ).asModule := Module.Finite.of_restrictScalars_finite k _ _
  have : Module.Finite k[Equiv.Perm (Fin n)] (_root_.Representation.asModule
      (spechtModule (R := k) μ).ρ) := Module.Finite.of_restrictScalars_finite k _ _
  rw [TauCeti.decompositionMapK0_of_lattice hπ_surj hπ_ker (spechtModule (R := K) μ).ρ
    (spechtModule (R := R) μ).ρ (spechtModuleBaseChangeRepEquiv R K μ)]
  exact TauCeti.ExactK0.of_congr (LinearEquiv.toFGModuleCatIso (spechtModuleBaseChangeEquiv R k μ))
end BrauerNesbittK0

section BrauerNesbitt
variable {R K k : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Field k] [Algebra R k]

private theorem jordanHolderMultiplicity_baseChange_spechtModule_eq {n : ℕ}
    (hπ_surj : Function.Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) (lam μ : n.Partition)
    {L : Type w} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.IsTorsionFree R L]
    (ρL : _root_.Representation R (Equiv.Perm (Fin n)) L)
    (e : (_root_.Representation.baseChange K ρL).Equiv (spechtModule (R := K) μ).ρ)
    [IsNoetherian k[Equiv.Perm (Fin n)] (_root_.Representation.baseChange k ρL).asModule]
    [IsArtinian k[Equiv.Perm (Fin n)] (_root_.Representation.baseChange k ρL).asModule]
    [IsNoetherian k[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (spechtModule (R := k) μ).ρ)]
    [IsArtinian k[Equiv.Perm (Fin n)]
      (_root_.Representation.asModule (spechtModule (R := k) μ).ρ)] :
    TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
        (_root_.Representation.baseChange k ρL).asModule
        (_root_.Representation.asModule (spechtHead k lam)) =
      TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
        (_root_.Representation.asModule (spechtModule (R := k) μ).ρ)
        (_root_.Representation.asModule (spechtHead k lam)) := by
  let G := Equiv.Perm (Fin n); let L₁ := _root_.Representation.asModule ρL
  let L₂ := _root_.Representation.asModule (spechtModule (R := R) μ).ρ
  have : Module.Finite R L₁ := inferInstanceAs (Module.Finite R L)
  have : Module.IsTorsionFree R L₁ := inferInstanceAs (Module.IsTorsionFree R L)
  have : Module.Finite R L₂ :=
    have := moduleFinite_spechtModule R μ
    Module.Finite.equiv (_root_.Representation.asModuleEquiv (spechtModule (R := R) μ).ρ).symm
  have : Module.Free R L₂ :=
    have := moduleFree_spechtModule R μ
    Module.Free.of_equiv (_root_.Representation.asModuleEquiv (spechtModule (R := R) μ).ρ).symm
  have : Module.IsTorsionFree R L₂ := inferInstance
  let _ := RepresentationTheory.Modular.isNoetherian_baseChange R k G L₁
  let _ := RepresentationTheory.Modular.isArtinian_baseChange R k G L₁
  let _ := RepresentationTheory.Modular.isNoetherian_baseChange R k G L₂
  let _ := RepresentationTheory.Modular.isArtinian_baseChange R k G L₂
  let e₁ := TauCeti.Representation.equivOfAsModuleLinearEquiv
    (TauCeti.Representation.ofModule'AsModuleEquiv (k := R) (G := G) L₁)
  let e₂ := TauCeti.Representation.equivOfAsModuleLinearEquiv
    (TauCeti.Representation.ofModule'AsModuleEquiv (k := R) (G := G) L₂)
  let eK₁ := (TauCeti.Representation.asModuleLinearEquivOfEquiv (e₁.baseChange K)).trans
    (TauCeti.Representation.asModuleLinearEquivOfEquiv e)
  let eK₂ := (TauCeti.Representation.asModuleLinearEquivOfEquiv (e₂.baseChange K)).trans
    (spechtModuleBaseChangeEquiv R K μ)
  let ek₁ := TauCeti.Representation.asModuleLinearEquivOfEquiv (e₁.baseChange k)
  let ek₂ := (TauCeti.Representation.asModuleLinearEquivOfEquiv (e₂.baseChange k)).trans
    (spechtModuleBaseChangeEquiv R k μ)
  exact ((TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv ek₁.symm _).trans
    (RepresentationTheory.Modular.jordanHolderMultiplicity_baseChange_eq_of_generic_equiv
      hπ_surj hπ_ker (eK₁.trans eK₂.symm) _)).trans
    (TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv ek₂ _)

/-- **Brauer–Nesbitt multiplicity-one transfer**: if `L` is any finitely generated torsion-free
`R`-lattice with `K ⊗_R L ≃ S_K^lam`, and `lam` is `p`-regular, then `[k ⊗_R L : D_k^lam] = 1`. -/
theorem jordanHolderMultiplicity_baseChange_spechtModule_eq_one {p n : ℕ} [CharP k p]
    [Fact p.Prime] (hπ_surj : Function.Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {lam : n.Partition} (hlam : IsPRegular p lam)
    {L : Type w} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.IsTorsionFree R L]
    (ρL : _root_.Representation R (Equiv.Perm (Fin n)) L)
    (e : (_root_.Representation.baseChange K ρL).Equiv (spechtModule (R := K) lam).ρ) :
    have : IsNoetherian k[Equiv.Perm (Fin n)] (_root_.Representation.baseChange k ρL).asModule :=
      isNoetherian_of_tower k inferInstance
    have : IsArtinian k[Equiv.Perm (Fin n)] (_root_.Representation.baseChange k ρL).asModule :=
      isArtinian_of_tower k inferInstance
    TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
      (_root_.Representation.baseChange k ρL).asModule
      (_root_.Representation.asModule (spechtHead k lam)) = 1 :=
  have hbna := rep_na (_root_.Representation.baseChange k ρL); have := hbna.1; have := hbna.2
  have hsna := rep_na (spechtModule (R := k) lam).ρ; have := hsna.1; have := hsna.2
  (jordanHolderMultiplicity_baseChange_spechtModule_eq hπ_surj hπ_ker lam lam ρL e).trans
    (jordanHolderMultiplicity_spechtHead_spechtModule_eq_one (k := k) hlam)

/-- **Brauer–Nesbitt triangularity transfer**: if `L` is any finitely generated torsion-free
`R`-lattice with `K ⊗_R L ≃ S_K^μ`, `lam` is `p`-regular, and `¬ lam.Dominates μ`, then
`[k ⊗_R L : D_k^lam] = 0`. -/
theorem jordanHolderMultiplicity_baseChange_spechtModule_eq_zero_of_not_dominates {p n : ℕ}
    [CharP k p] [Fact p.Prime] (hπ_surj : Function.Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {lam μ : n.Partition} (hlam : IsPRegular p lam) (hnot : ¬ lam.Dominates μ)
    {L : Type w} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.IsTorsionFree R L]
    (ρL : _root_.Representation R (Equiv.Perm (Fin n)) L)
    (e : (_root_.Representation.baseChange K ρL).Equiv (spechtModule (R := K) μ).ρ) :
    have : IsNoetherian k[Equiv.Perm (Fin n)] (_root_.Representation.baseChange k ρL).asModule :=
      isNoetherian_of_tower k inferInstance
    have : IsArtinian k[Equiv.Perm (Fin n)] (_root_.Representation.baseChange k ρL).asModule :=
      isArtinian_of_tower k inferInstance
    TauCeti.jordanHolderMultiplicity k[Equiv.Perm (Fin n)]
      (_root_.Representation.baseChange k ρL).asModule
      (_root_.Representation.asModule (spechtHead k lam)) = 0 :=
  have hbna := rep_na (_root_.Representation.baseChange k ρL); have := hbna.1; have := hbna.2
  have hsna := rep_na (spechtModule (R := k) μ).ρ; have := hsna.1; have := hsna.2
  (jordanHolderMultiplicity_baseChange_spechtModule_eq hπ_surj hπ_ker lam μ ρL e).trans
    (jordanHolderMultiplicity_spechtModule_eq_zero_of_not_dominates (k := k) hlam hnot)
end BrauerNesbitt
end TriangularityAndMultiplicityOne

/-! ### Part 4: Exhaustion of Simple Modular Representations and Concrete Witnesses -/

section Exhaustion

/-- **Modular classification of simple `S_n`-representations**: over an algebraically closed field
`k` of prime characteristic `p`, `μ ↦ [D_k^μ]` is an explicit bijection between `p`-regular
partitions of `n` and isomorphism classes of simple objects of `FDRep k (Equiv.Perm (Fin n))`. -/
noncomputable def simpleSpechtEquivSimpleClasses (k : Type u) (p n : ℕ) [Field k]
    [IsAlgClosed k] [CharP k p] [Fact p.Prime] :
    {μ : n.Partition // IsPRegular p μ} ≃ TauCeti.SimpleClasses (FDRep k (Equiv.Perm (Fin n))) :=
  let f : {μ : n.Partition // IsPRegular p μ} →
      TauCeti.SimpleClasses (FDRep k (Equiv.Perm (Fin n))) := fun μ ↦
    @TauCeti.SimpleClasses.classOf (FDRep k (Equiv.Perm (Fin n))) _ _
      (spechtHeadFDRep k μ.val) (simple_spechtHeadFDRep_of_isPRegular k μ.property)
  have hinj : Function.Injective f := fun μ ν h ↦
    have := simple_spechtHeadFDRep_of_isPRegular k μ.property
    have := simple_spechtHeadFDRep_of_isPRegular k ν.property
    Subtype.ext <| (spechtHeadFDRep_iso_iff_of_isPRegular μ.property ν.property).mp <|
      (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp h
  have := RepresentationTheory.Modular.finite_simpleClasses (k := k) (G := Equiv.Perm (Fin n))
  Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj,
    (card_pRegularPartition_eq_card_pRegularConjClasses p n).trans
      (RepresentationTheory.Modular.card_simpleClasses_eq_card_pRegularConjClasses p).symm⟩)

/-- Evaluation formula for `simpleSpechtEquivSimpleClasses`. -/
@[simp]
theorem simpleSpechtEquivSimpleClasses_apply {k : Type u} {p n : ℕ} [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] (μ : {μ : n.Partition // IsPRegular p μ}) :
    simpleSpechtEquivSimpleClasses k p n μ =
      @TauCeti.SimpleClasses.classOf (FDRep k (Equiv.Perm (Fin n))) _ _
        (spechtHeadFDRep k μ.val) (simple_spechtHeadFDRep_of_isPRegular k μ.property) :=
  by rw [simpleSpechtEquivSimpleClasses]; rfl

/-- Explicit bijection between `p`-regular partitions of `n` and
`TauCeti.SimpleFDRepClasses k (Equiv.Perm (Fin n))`. -/
noncomputable def simpleSpechtEquivSimpleFDRepClasses (k : Type u) (p n : ℕ) [Field k]
    [IsAlgClosed k] [CharP k p] [Fact p.Prime] :
    {μ : n.Partition // IsPRegular p μ} ≃ TauCeti.SimpleFDRepClasses k (Equiv.Perm (Fin n)) :=
  (simpleSpechtEquivSimpleClasses k p n).trans
    (TauCeti.simpleFDRepClassesEquivSimpleClasses k (Equiv.Perm (Fin n))).symm

/-- Evaluation formula for `simpleSpechtEquivSimpleFDRepClasses`. -/
@[simp]
theorem simpleSpechtEquivSimpleFDRepClasses_apply {k : Type u} {p n : ℕ} [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] (μ : {μ : n.Partition // IsPRegular p μ}) :
    simpleSpechtEquivSimpleFDRepClasses k p n μ =
      @TauCeti.SimpleFDRepClasses.mk k (Equiv.Perm (Fin n)) _ _
        (spechtHeadFDRep k μ.val) (simple_spechtHeadFDRep_of_isPRegular k μ.property) := by
  have := simple_spechtHeadFDRep_of_isPRegular k μ.property
  rw [simpleSpechtEquivSimpleFDRepClasses, Equiv.trans_apply,
    simpleSpechtEquivSimpleClasses_apply, TauCeti.simpleFDRepClassesEquivSimpleClasses_symm_classOf]

/-- Every simple object `X : FDRep k (Equiv.Perm (Fin n))` over an algebraically closed field of
characteristic `p` is isomorphic to `spechtHeadFDRep k μ` for a unique `p`-regular partition `μ`. -/
theorem existsUnique_isPRegular_iso_spechtHeadFDRep {k : Type u} {p n : ℕ} [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] (X : FDRep k (Equiv.Perm (Fin n))) [Simple X] :
    ∃! μ : n.Partition, IsPRegular p μ ∧ Nonempty (X ≅ spechtHeadFDRep k μ) := by
  obtain ⟨⟨μ, hμ⟩, hc⟩ :=
    (simpleSpechtEquivSimpleClasses k p n).surjective (TauCeti.SimpleClasses.classOf X)
  have := simple_spechtHeadFDRep_of_isPRegular k hμ
  rw [simpleSpechtEquivSimpleClasses_apply, TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso] at hc
  exact ⟨μ, ⟨hμ, ⟨hc.some.symm⟩⟩, fun ν ⟨hν, ⟨i⟩⟩ ↦
    (spechtHeadFDRep_iso_iff_of_isPRegular hν hμ).mp ⟨i.symm.trans hc.some.symm⟩⟩

private theorem existsUnique_isPRegular_linearEquiv_of_moduleFinite {k : Type u} {p n : ℕ}
    [Field k] [IsAlgClosed k] [CharP k p] [Fact p.Prime] (M : Type w) [AddCommGroup M]
    [Module k M] [Module k[Equiv.Perm (Fin n)] M] [IsScalarTower k k[Equiv.Perm (Fin n)] M]
    [Module.Finite k M] [IsSimpleModule k[Equiv.Perm (Fin n)] M] :
    ∃! μ : n.Partition, IsPRegular p μ ∧
      Nonempty (M ≃ₗ[k[Equiv.Perm (Fin n)]] _root_.Representation.asModule (spechtHead k μ)) := by
  let X := FDRep.ofShrink (_root_.Representation.ofModule' (k := k) (G := Equiv.Perm (Fin n)) M)
  have eX : _root_.Representation.asModule X.ρ ≃ₗ[k[Equiv.Perm (Fin n)]] M :=
    (TauCeti.Representation.asModuleLinearEquivOfEquiv (FDRep.ofShrinkEquiv _)).trans
      (TauCeti.Representation.ofModule'AsModuleEquiv M)
  have := IsSimpleModule.congr eX
  have := (_root_.Representation.irreducible_iff_isSimpleModule_asModule X.ρ).mpr inferInstance
  have := FDRep.simple_of_isIrreducible X
  obtain ⟨μ, ⟨hμ, ⟨i⟩⟩, huniq⟩ := existsUnique_isPRegular_iso_spechtHeadFDRep X
  exact ⟨μ, ⟨hμ, ⟨eX.symm.trans ((TauCeti.Representation.asModuleLinearEquivOfEquiv
      (FDRep.isoToEquiv i)).trans (spechtHeadFDRepAsModuleEquiv k μ))⟩⟩,
    fun ν ⟨hν, ⟨eMν⟩⟩ ↦ huniq ν ⟨hν, ⟨(eqToIso (FDRep.of_ρ_eq_self X).symm).trans
      ((TauCeti.fdRepIsoOfAsModuleLinearEquiv (eX.trans (eMν.trans
        (spechtHeadFDRepAsModuleEquiv k ν).symm))).trans
          (eqToIso (FDRep.of_ρ_eq_self (spechtHeadFDRep k ν))))⟩⟩⟩

/-- Over an algebraically closed field `k` of prime characteristic `p`, the family
`{D_k^μ | IsPRegular p μ}` is an exhaustive simple family of finitely generated `k[S_n]`-modules. -/
theorem isExhaustiveSimpleFamily_spechtHead (k : Type u) (p n : ℕ) [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] :
    have : ∀ μ : {μ : n.Partition // IsPRegular p μ},
        Module.Finite k[Equiv.Perm (Fin n)]
          (_root_.Representation.asModule (spechtHead k μ.val)) :=
      fun _ ↦ Module.Finite.of_restrictScalars_finite k k[Equiv.Perm (Fin n)] _
    TauCeti.IsExhaustiveSimpleFamily
      (fun μ : {μ : n.Partition // IsPRegular p μ} ↦
        FGModuleCat.of k[Equiv.Perm (Fin n)]
          (_root_.Representation.asModule (spechtHead k μ.val))) := by
  rw [TauCeti.isExhaustiveSimpleFamily_iff]; intro M hM
  let : Module k M := Module.restrictScalars k k[Equiv.Perm (Fin n)] M
  have := IsScalarTower.restrictScalars k k[Equiv.Perm (Fin n)] M
  have := grpAlg_fin k n; have : Module.Finite k M := Module.Finite.trans k[Equiv.Perm (Fin n)] M
  obtain ⟨μ, ⟨hμ, ⟨e⟩⟩, _⟩ :=
    existsUnique_isPRegular_linearEquiv_of_moduleFinite (k := k) (p := p) (n := n) (M := M)
  exact ⟨⟨μ, hμ⟩, ⟨e⟩⟩

/-- **Module-level universe-polymorphic classification**: every simple `k[S_n]`-module `M : Type w`
over an algebraically closed field `k` of characteristic `p` is isomorphic to `D_k^μ` for a
unique `p`-regular partition `μ`. -/
theorem existsUnique_isPRegular_linearEquiv_spechtHead {k : Type u} {p n : ℕ} [Field k]
    [IsAlgClosed k] [CharP k p] [Fact p.Prime] (M : Type w) [AddCommGroup M]
    [Module k[Equiv.Perm (Fin n)] M] [IsSimpleModule k[Equiv.Perm (Fin n)] M] :
    ∃! μ : n.Partition, IsPRegular p μ ∧
      Nonempty (M ≃ₗ[k[Equiv.Perm (Fin n)]] _root_.Representation.asModule (spechtHead k μ)) := by
  let : Module k M := Module.restrictScalars k k[Equiv.Perm (Fin n)] M
  have := IsScalarTower.restrictScalars k k[Equiv.Perm (Fin n)] M
  have := grpAlg_fin k n; have := IsSimpleModule.nontrivial k[Equiv.Perm (Fin n)] M
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have := Module.Finite.of_surjective
    ((LinearMap.toSpanSingleton k[Equiv.Perm (Fin n)] M x).restrictScalars k)
    (IsSimpleModule.toSpanSingleton_surjective (R := k[Equiv.Perm (Fin n)]) hx)
  exact existsUnique_isPRegular_linearEquiv_of_moduleFinite M

end Exhaustion

/-! ### Concrete Non-Vacuity Witnesses (`n = 3, p = 2`) and Sharpness (`(1, 1)` mod `2`) -/

section Witnesses
/-- Concrete witness: the partition `(3)` of `3` is `2`-regular. -/
theorem isPRegular_two_indiscrete_three : IsPRegular 2 (Nat.Partition.indiscrete 3) :=
  (isPRegular_two_iff_nodup _).mpr <|
    (Nat.Partition.indiscrete_parts (by decide : 3 ≠ 0)).symm ▸ Multiset.nodup_singleton 3
/-- Concrete witness: the partition `(2, 1)` of `3` is `2`-regular. -/
theorem isPRegular_two_singletonSecondRow_one :
    IsPRegular 2 (TauCeti.Nat.Partition.singletonSecondRow 1) := by
  rw [isPRegular_two_iff_nodup, TauCeti.Nat.Partition.singletonSecondRow_parts]; decide
/-- Concrete witness: the partition `(1, 1, 1)` of `3` is not `2`-regular. -/
theorem not_isPRegular_two_ones_three : ¬ IsPRegular 2 (TauCeti.Nat.Partition.ones 3) := fun h ↦ by
  have hc := h 1; rw [TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate] at hc; simp at hc
/-- Concrete witness: there are exactly `2` `2`-regular partitions of `3`. -/
theorem card_pRegular_two_three : Nat.card {μ : Nat.Partition 3 // IsPRegular 2 μ} = 2 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (card_pRegularPartition_eq_card_pRegularConjClasses 2 3).trans
    RepresentationTheory.Modular.card_pRegularConjClasses_perm_fin_three_two
/-- Concrete witness: over `AlgebraicClosure (ZMod 2)`, `D^{(3)}` and `D^{(2,1)}` are
non-isomorphic simple representations of `S_3`. -/
theorem not_nonempty_iso_spechtHead_three_two :
    IsEmpty (spechtHeadFDRep (AlgebraicClosure (ZMod 2)) (Nat.Partition.indiscrete 3) ≅
      spechtHeadFDRep (AlgebraicClosure (ZMod 2))
        (TauCeti.Nat.Partition.singletonSecondRow 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := charP_of_injective_algebraMap
    (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2
  refine ⟨fun i ↦ ?_⟩
  have hc := congrArg (fun ν : Nat.Partition 3 ↦ ν.parts.card)
    ((spechtHeadFDRep_iso_iff_of_isPRegular isPRegular_two_indiscrete_three
      isPRegular_two_singletonSecondRow_one).mp ⟨i⟩)
  rw [Nat.Partition.indiscrete_parts (by decide),
    TauCeti.Nat.Partition.singletonSecondRow_parts] at hc; simp at hc
/-- Concrete witness: in `S_{ZMod 2}^{(2,1)}`, the simple head `D_{ZMod 2}^{(2,1)}` occurs with
Jordan–Hölder multiplicity `1`. -/
theorem jordanHolderMultiplicity_spechtHead_two_one_zmodTwo :
    have : IsNoetherian (ZMod 2)[Equiv.Perm (Fin 3)]
        (_root_.Representation.asModule
          (spechtModule (R := ZMod 2) (TauCeti.Nat.Partition.singletonSecondRow 1)).ρ) :=
      isNoetherian_of_tower (ZMod 2) inferInstance
    have : IsArtinian (ZMod 2)[Equiv.Perm (Fin 3)]
        (_root_.Representation.asModule
          (spechtModule (R := ZMod 2) (TauCeti.Nat.Partition.singletonSecondRow 1)).ρ) :=
      isArtinian_of_tower (ZMod 2) inferInstance
    TauCeti.jordanHolderMultiplicity (ZMod 2)[Equiv.Perm (Fin 3)]
      (_root_.Representation.asModule
        (spechtModule (R := ZMod 2) (TauCeti.Nat.Partition.singletonSecondRow 1)).ρ)
      (_root_.Representation.asModule
        (spechtHead (ZMod 2) (TauCeti.Nat.Partition.singletonSecondRow 1))) = 1 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  jordanHolderMultiplicity_spechtHead_spechtModule_eq_one isPRegular_two_singletonSecondRow_one
/-- Sharpness witness: for the `2`-singular partition `(1, 1)` of `2`, the horizontal-mirror
pairing vanishes mod `2`. -/
theorem tabloidForm_polytabloid_horizontalMirror_ones_two_zmodTwo
    (t : YoungTableau (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2))) :
    tabloidForm (R := ZMod 2)
      (shapePartition (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)))
      (polytabloid (R := ZMod 2) t) (polytabloid (R := ZMod 2) (horizontalMirror t)) = 0 := by
  rw [tabloidForm_polytabloid_horizontalMirror (ZMod 2) t, CharP.cast_eq_zero_iff (ZMod 2) 2]
  have hc : (shapePartition (YoungDiagram.ofPartition
      (TauCeti.Nat.Partition.ones 2))).parts.count 1 = 2 := by
    rw [shapePartition_ofPartition_count, TauCeti.Nat.Partition.ones_parts,
      Multiset.count_replicate]; simp
  exact dvd_trans (by rw [hc, Nat.factorial_two, pow_one])
    (Finset.dvd_prod_of_mem _ (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))))
/-- Sharpness witness: for the `2`-singular partition `(1, 1)` of `2`, the radical of
`S_{ZMod 2}^{(1, 1)}` is the whole Specht module (`D_{ZMod 2}^{(1, 1)} = 0`). -/
theorem spechtModuleRadical_ones_two_zmodTwo_eq_top :
    spechtModuleRadical (ZMod 2) (TauCeti.Nat.Partition.ones 2) = ⊤ := by
  by_contra hne
  obtain ⟨t₁, t₂, hpair⟩ := (spechtModuleRadical_ne_top_iff_exists_tabloidForm_ne_zero
    (ZMod 2) (TauCeti.Nat.Partition.ones 2)).mp hne
  obtain ⟨σ, rfl⟩ := exists_relabel_eq t₁ t₂
  have hcol : colSubgroup t₁ = ⊤ :=
    (colSubgroup_eq_top_iff t₁).mpr (YoungDiagram.rowLen_ofPartition_ones_le_one 2 0)
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
  rw [polytabloid_relabel_of_mem_colSubgroup (hcol.symm ▸ Subgroup.mem_top σ), hsign, one_smul,
    tabloidForm_polytabloid_self] at hpair
  rw [show Nat.card (colSubgroup t₁) = 2 by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun σ ↦ hcol.symm ▸ Subgroup.mem_top σ),
      Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin, YoungDiagram.card_ofPartition]
    decide] at hpair
  exact hpair (by decide)
end Witnesses
end RepresentationTheory.SymmetricGroup
