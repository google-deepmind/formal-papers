module

public import PaperLib.Optimization.Combinatorial.GuillotineCutting
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Normal Cuts and Plate-Size Normalization for Guillotine Cutting

Canonical normal-cut discretization (Herz 1972; Christofides–Whitlock 1977) and plate-size
normalization (Alvarez-Valdes et al. 2009; Dolatabadi et al. 2012) built on
`PaperLib.Optimization.Combinatorial.GuillotineCutting`:

1. **Normal cuts (`Optimization.GuillotineProblem.normalCuts`,
   `Optimization.GuillotineTree.UsesNormalCuts`)**: demand-bounded non-negative integer linear
   combinations of fitting piece dimensions (`IsNormalSum`), monotonicity under coordinatewise
   plate inclusion, and constructive minimal-box compression
   (`Optimization.exists_normalCutTree_eq_extracted`) showing every demand-valid packing admits
   a normal-cut tree with the exact same extracted piece multiset.
2. **Plate-size normalization (`Optimization.GuillotineProblem.normalizedDim`,
   `Optimization.GuillotineProblem.normalizePlateDim`,
   `Optimization.GuillotineProblem.normalizePlate`)**: independence of the enveloping larger plate
   (`normalizedDim_eq_sSup_of_plate`), invariance of fitting piece sets
   (`fittingPieces_normalizePlateDim_eq`), and exact preservation of extracted multisets and optimal
   profit (`exists_normalCutTree_normalizePlate`, `optimalPlateProfit_normalizePlate`).
3. **Concrete non-vacuity witnesses**: two-piece instances demonstrating strict compression of a
   non-normal cut and strict plate-size normalization preserving optimal profit.

## Main declarations

- `Optimization.GuillotineProblem.IsNormalSum`, `Optimization.GuillotineProblem.normalCuts`,
  `Optimization.GuillotineTree.UsesNormalCuts`, `Optimization.exists_normalCutTree_eq_extracted`,
  `Optimization.GuillotineProblem.optimalPlateProfit_attained_normalCut`.
- `Optimization.GuillotineProblem.normalizedDimCandidate`,
  `Optimization.GuillotineProblem.normalizedDim`,
  `Optimization.GuillotineProblem.normalizePlateDim`,
  `Optimization.GuillotineProblem.normalizePlate`,
  `Optimization.exists_normalCutTree_normalizePlateDim`,
  `Optimization.exists_normalCutTree_normalizePlate`,
  `Optimization.GuillotineProblem.optimalPlateProfit_normalizePlate`.
- `Optimization.guillotine_normalization_witness`,
  `Optimization.guillotine_nonNormal_compression_witness`.

## References

* Henrique Becker, Olinto Araujo, Luciana S. Buriol, *Enhanced Formulation for Guillotine 2D
  Cutting Problems*, arXiv:2111.06348 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

namespace GuillotineProblem

/-! ### 1. Normal cuts (Herz 1972; Christofides–Whitlock 1977) -/

/-- `q` is a demand-bounded non-negative integer combination of piece dimensions along `o`
using only pieces that fit plate `j`. -/
def IsNormalSum {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate)
    (o : CutOrientation) (q : ℕ) : Prop :=
  ∃ n : ι → ℕ, (∀ i, i ∉ inst.fittingPieces j → n i = 0) ∧
    (∀ i, n i ≤ (inst.pieces i).demand) ∧
    q = ∑ i ∈ inst.fittingPieces j, n i * (inst.pieces i).dim o

lemma isNormalSum_def {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate)
    (o : CutOrientation) (q : ℕ) :
    inst.IsNormalSum j o q =
      (∃ n : ι → ℕ, (∀ i, i ∉ inst.fittingPieces j → n i = 0) ∧
        (∀ i, n i ≤ (inst.pieces i).demand) ∧
        q = ∑ i ∈ inst.fittingPieces j, n i * (inst.pieces i).dim o) := by
  unfold IsNormalSum; rfl

lemma isNormalSum_iff {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι} {j : Plate}
    {o : CutOrientation} {q : ℕ} :
    inst.IsNormalSum j o q ↔
      ∃ n : ι → ℕ, (∀ i, i ∉ inst.fittingPieces j → n i = 0) ∧
        (∀ i, n i ≤ (inst.pieces i).demand) ∧
        q = ∑ i ∈ inst.fittingPieces j, n i * (inst.pieces i).dim o := by
  rw [isNormalSum_def]

/-- `IsNormalSum` is monotone in the plate under `j ≤ k`. -/
lemma IsNormalSum.mono {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι} {j k : Plate}
    (hjk : j ≤ k) {o : CutOrientation} {q : ℕ} (hq : inst.IsNormalSum j o q) :
    inst.IsNormalSum k o q := by
  classical
  rcases isNormalSum_iff.mp hq with ⟨n, _, hdem, hsum⟩
  refine isNormalSum_iff.mpr ⟨fun i ↦ if i ∈ inst.fittingPieces j then n i else 0, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only
    split_ifs with hij
    · exact absurd (fittingPieces_mono hjk hij) hi
    · rfl
  · intro i
    dsimp only
    split_ifs
    · exact hdem i
    · exact Nat.zero_le _
  · rw [hsum, ← Finset.sum_subset (fittingPieces_mono hjk)]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
    · intro i _ hi
      simp only [hi, ↓reduceIte, zero_mul]

/-- Set `N_{jo}` of normal cut positions of orientation `o` over plate `j`. -/
noncomputable def normalCuts {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) : Finset ℕ :=
  @Finset.filter ℕ (fun q ↦ inst.IsNormalSum j o q) (Classical.decPred _)
    (Finset.Ioo 0 (j.dim o))

lemma normalCuts_def {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) :
    inst.normalCuts j o =
      @Finset.filter ℕ (fun q ↦ inst.IsNormalSum j o q) (Classical.decPred _)
        (Finset.Ioo 0 (j.dim o)) := by
  unfold normalCuts; rfl

@[simp, grind =]
lemma mem_normalCuts_iff {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι} {j : Plate}
    {o : CutOrientation} {q : ℕ} :
    q ∈ inst.normalCuts j o ↔ 0 < q ∧ q < j.dim o ∧ inst.IsNormalSum j o q := by
  simp [normalCuts_def, Finset.mem_filter, Finset.mem_Ioo, and_assoc]

/-- Normal cuts are preserved under enlarging the plate (`j ≤ k`). -/
lemma normalCuts_mono {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι} {j k : Plate}
    (hjk : j ≤ k) (o : CutOrientation) :
    inst.normalCuts j o ⊆ inst.normalCuts k o := by
  intro q hq
  rcases mem_normalCuts_iff.mp hq with ⟨hq₀, hqdim, hsum⟩
  have hdim : j.dim o ≤ k.dim o := ((Plate.le_iff_dim_and_other j k o).mp hjk).1
  exact mem_normalCuts_iff.mpr ⟨hq₀, lt_of_lt_of_le hqdim hdim, hsum.mono hjk⟩

/-- A single piece `i` fitting plate `j` gives a normal sum at `(inst.pieces i).dim o`. -/
lemma piece_dim_isNormalSum {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) {j : Plate}
    {i : ι} (hfit : inst.fitsPlate i j) (o : CutOrientation) :
    inst.IsNormalSum j o ((inst.pieces i).dim o) := by
  classical
  refine isNormalSum_iff.mpr ⟨fun a ↦ if a = i then 1 else 0, ?_, ?_, ?_⟩
  · intro a ha
    have hne : a ≠ i := by rintro rfl; exact ha (mem_fittingPieces_iff.mpr hfit)
    simp [hne]
  · intro a
    dsimp only
    split_ifs
    · exact (inst.pieces a).demand_pos
    · exact Nat.zero_le _
  · rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai; simp [hai]
    · intro hi; exact absurd (mem_fittingPieces_iff.mpr hfit) hi

lemma piece_dim_mem_normalCuts {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) {j : Plate}
    {i : ι} (hfit : inst.fitsPlate i j) {o : CutOrientation}
    (hlt : (inst.pieces i).dim o < j.dim o) :
    (inst.pieces i).dim o ∈ inst.normalCuts j o :=
  mem_normalCuts_iff.mpr ⟨(inst.pieces i).dim_pos o, hlt, inst.piece_dim_isNormalSum hfit o⟩

end GuillotineProblem

namespace GuillotineTree

/-- Predicate asserting that every internal cut of `t` lies in `normalCuts` of its subplate. -/
def UsesNormalCuts {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) :
    Plate → GuillotineTree ι → Prop
  | _, .waste => True
  | j, .extract i => inst.fitsPlate i j
  | j, .cut o q l r =>
      ∃ (hq : q ∈ inst.normalCuts j o),
        let hq₀ : 0 < q := (GuillotineProblem.mem_normalCuts_iff.mp hq).1
        let hqdim : q < j.dim o := (GuillotineProblem.mem_normalCuts_iff.mp hq).2.1
        l.UsesNormalCuts inst (j.cutChild₁ o q hq₀) ∧
        r.UsesNormalCuts inst (j.cutChild₂ o q hqdim)

@[simp]
lemma usesNormalCuts_waste {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate) :
    (GuillotineTree.waste : GuillotineTree ι).UsesNormalCuts inst j ↔ True := by
  rw [UsesNormalCuts]

@[simp]
lemma usesNormalCuts_extract {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate)
    (i : ι) : (GuillotineTree.extract i).UsesNormalCuts inst j ↔ inst.fitsPlate i j := by
  rw [UsesNormalCuts]

lemma usesNormalCuts_cut_iff {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι} {j : Plate}
    {o : CutOrientation} {q : ℕ} {l r : GuillotineTree ι} :
    (GuillotineTree.cut o q l r).UsesNormalCuts inst j ↔
      ∃ (hq : q ∈ inst.normalCuts j o),
        l.UsesNormalCuts inst (j.cutChild₁ o q (GuillotineProblem.mem_normalCuts_iff.mp hq).1) ∧
        r.UsesNormalCuts inst
          (j.cutChild₂ o q (GuillotineProblem.mem_normalCuts_iff.mp hq).2.1) := by
  rw [UsesNormalCuts]

/-- A tree satisfying `UsesNormalCuts` is automatically geometrically valid. -/
lemma UsesNormalCuts.validFor {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι} {j : Plate}
    {t : GuillotineTree ι} (ht : t.UsesNormalCuts inst j) : t.ValidFor inst j := by
  induction t generalizing j with
  | waste => exact (validFor_waste inst j).mpr trivial
  | extract i => exact (validFor_extract inst j i).mpr ((usesNormalCuts_extract inst j i).mp ht)
  | cut o q l r ihl ihr =>
    rcases usesNormalCuts_cut_iff.mp ht with ⟨hq, hl, hr⟩
    have hmem := GuillotineProblem.mem_normalCuts_iff.mp hq
    exact validFor_cut_iff.mpr ⟨hmem.1, hmem.2.1, ihl hl, ihr hr⟩

private lemma cutChild₁_mono {j k : Plate} (hjk : j ≤ k) (o : CutOrientation) (q : ℕ)
    (hq₀ : 0 < q) : j.cutChild₁ o q hq₀ ≤ k.cutChild₁ o q hq₀ := by
  simp only [Plate.cutChild₁_def]
  exact Plate.withDim_le_withDim hjk hq₀ hq₀ le_rfl

private lemma cutChild₂_mono {j k : Plate} (hjk : j ≤ k) (o : CutOrientation) (q : ℕ)
    (hqj : q < j.dim o) (hqk : q < k.dim o) :
    j.cutChild₂ o q hqj ≤ k.cutChild₂ o q hqk := by
  simp only [Plate.cutChild₂_def]
  have hdim : j.dim o ≤ k.dim o := ((Plate.le_iff_dim_and_other j k o).mp hjk).1
  exact Plate.withDim_le_withDim hjk (Nat.sub_pos_of_lt hqj) (Nat.sub_pos_of_lt hqk)
    (Nat.sub_le_sub_right hdim q)

/-- Normal-cut validity is preserved under enlarging the plate (`j ≤ k`). -/
lemma UsesNormalCuts.mono {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι}
    {t : GuillotineTree ι} {j k : Plate} (hjk : j ≤ k) (ht : t.UsesNormalCuts inst j) :
    t.UsesNormalCuts inst k := by
  induction t generalizing j k with
  | waste => exact (usesNormalCuts_waste inst k).mpr trivial
  | extract i =>
    exact (usesNormalCuts_extract inst k i).mpr
      (GuillotineProblem.fitsPlate_mono hjk ((usesNormalCuts_extract inst j i).mp ht))
  | cut o q l r ihl ihr =>
    rcases usesNormalCuts_cut_iff.mp ht with ⟨hq, hl, hr⟩
    have hqk : q ∈ inst.normalCuts k o := GuillotineProblem.normalCuts_mono hjk o hq
    have hjq := GuillotineProblem.mem_normalCuts_iff.mp hq
    have hkq := GuillotineProblem.mem_normalCuts_iff.mp hqk
    exact usesNormalCuts_cut_iff.mpr
      ⟨hqk, ihl (cutChild₁_mono hjk o q hjq.1) hl, ihr (cutChild₂_mono hjk o q hjq.2.1 hkq.2.1) hr⟩

end GuillotineTree

private lemma multiset_isNormalSum_of_le {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    {j : Plate} {t : GuillotineTree ι} (ht : t.ValidFor inst j) (hd : t.IsDemandValid inst)
    {A : Multiset ι} (hA : A ≤ t.extractedPieces) (o : CutOrientation) :
    inst.IsNormalSum j o (A.map fun i ↦ (inst.pieces i).dim o).sum := by
  classical
  have hmem : ∀ i ∈ A, i ∈ inst.fittingPieces j := fun i hi ↦
    GuillotineProblem.mem_fittingPieces_iff.mpr
      (ht.mem_extractedPieces_fitsPlate (Multiset.mem_of_le hA hi))
  refine ⟨fun i ↦ A.count i, fun i hi ↦ Multiset.count_eq_zero.mpr fun hiA ↦ hi (hmem i hiA),
    fun i ↦ le_trans (Multiset.count_le_of_le i hA)
      ((GuillotineTree.isDemandValid_iff_count.mp hd) i), ?_⟩
  clear hd ht hA
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a A ih =>
    have ha : a ∈ inst.fittingPieces j := hmem a (Multiset.mem_cons_self a A)
    have ih' := ih fun i hi ↦ hmem i (Multiset.mem_cons_of_mem hi)
    rw [Multiset.map_cons, Multiset.sum_cons, ih', ← Finset.add_sum_erase _ _ ha,
      ← Finset.add_sum_erase _ _ ha]
    dsimp only
    rw [Multiset.count_cons_self, add_mul, one_mul]
    have heq : ∑ x ∈ (inst.fittingPieces j).erase a,
        (a ::ₘ A).count x * (inst.pieces x).dim o =
        ∑ x ∈ (inst.fittingPieces j).erase a, A.count x * (inst.pieces x).dim o :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
    omega

private lemma isDemandValid_of_extractedPieces_eq {ι : Type*} {inst : GuillotineProblem ι}
    {t t' : GuillotineTree ι} (hd : t.IsDemandValid inst)
    (hext : t'.extractedPieces = t.extractedPieces) : t'.IsDemandValid inst := by
  classical
  exact GuillotineTree.isDemandValid_iff_count.mpr fun i ↦
    by simpa [hext] using GuillotineTree.isDemandValid_iff_count.mp hd i

private lemma exists_compressed_normalCutTree_aux {ι : Type*} [Fintype ι]
    (inst : GuillotineProblem ι) :
    ∀ (t : GuillotineTree ι) (j : Plate),
      t.ValidFor inst j → t.IsDemandValid inst → t.extractedPieces ≠ 0 →
      ∃ (jMin : Plate) (A B : Multiset ι) (t' : GuillotineTree ι),
        jMin ≤ j ∧ A ≤ t.extractedPieces ∧ B ≤ t.extractedPieces ∧
        A ≠ 0 ∧ B ≠ 0 ∧
        jMin.length = (A.map fun i ↦ (inst.pieces i).length).sum ∧
        jMin.width = (B.map fun i ↦ (inst.pieces i).width).sum ∧
        t'.UsesNormalCuts inst jMin ∧
        t'.extractedPieces = t.extractedPieces := by
  intro t
  induction t with
  | waste =>
    intro j _ _ hne
    rw [GuillotineTree.extractedPieces_waste] at hne
    exact absurd rfl hne
  | extract i =>
    intro j ht _ _
    have hfit := (GuillotineTree.validFor_extract inst j i).mp ht
    exact ⟨(inst.pieces i).toPlate, {i}, {i}, .extract i,
      GuillotineProblem.fitsPlate_iff_toPlate_le.mp hfit, by simp, by simp,
      by simp, by simp, by simp, by simp,
      (GuillotineTree.usesNormalCuts_extract inst _ i).mpr
        (GuillotineProblem.fitsPlate_iff_toPlate_le.mpr le_rfl), rfl⟩
  | cut o q l r ihl ihr =>
    intro j ht hd hne
    classical
    rcases GuillotineTree.validFor_cut_iff.mp ht with ⟨hq₀, hq, hl, hr⟩
    have hd' := GuillotineTree.isDemandValid_iff_count.mp hd
    have hdl : l.IsDemandValid inst := GuillotineTree.isDemandValid_iff_count.mpr fun i ↦ by
      have hi := hd' i
      rw [GuillotineTree.extractedPieces_cut] at hi
      exact le_trans (Multiset.count_le_of_le i (Multiset.le_add_right _ _)) hi
    have hdr : r.IsDemandValid inst := GuillotineTree.isDemandValid_iff_count.mpr fun i ↦ by
      have hi := hd' i
      rw [GuillotineTree.extractedPieces_cut] at hi
      exact le_trans (Multiset.count_le_of_le i (Multiset.le_add_left _ _)) hi
    by_cases hl0 : l.extractedPieces = 0
    · have hr0 : r.extractedPieces ≠ 0 := by
        intro h0
        apply hne
        rw [GuillotineTree.extractedPieces_cut, hl0, h0, zero_add]
      rcases ihr _ hr hdr hr0 with ⟨jMin, A, B, t', hjle, hA, hB, hA0, hB0, hlen, hwid, hnt, hext⟩
      have hSub : r.extractedPieces ≤ (GuillotineTree.cut o q l r).extractedPieces := by
        rw [GuillotineTree.extractedPieces_cut, hl0, zero_add]
      exact ⟨jMin, A, B, t', le_trans hjle (j.cutChild₂_le o q hq), le_trans hA hSub,
        le_trans hB hSub, hA0, hB0, hlen, hwid, hnt,
        by rw [hext, GuillotineTree.extractedPieces_cut, hl0, zero_add]⟩
    · by_cases hr0 : r.extractedPieces = 0
      · rcases ihl _ hl hdl hl0 with ⟨jMin, A, B, t', hjle, hA, hB, hA0, hB0, hlen, hwid, hnt, hext⟩
        have hSub : l.extractedPieces ≤ (GuillotineTree.cut o q l r).extractedPieces := by
          rw [GuillotineTree.extractedPieces_cut, hr0, add_zero]
        exact ⟨jMin, A, B, t', le_trans hjle (j.cutChild₁_le o q hq₀ hq), le_trans hA hSub,
          le_trans hB hSub, hA0, hB0, hlen, hwid, hnt,
          by rw [hext, GuillotineTree.extractedPieces_cut, hr0, add_zero]⟩
      · rcases ihl _ hl hdl hl0 with
          ⟨jMin₁, A₁, B₁, t₁, hjle₁, hA₁, hB₁, hA0₁, hB0₁, hlen₁, hwid₁, hnt₁, hext₁⟩
        rcases ihr _ hr hdr hr0 with
          ⟨jMin₂, A₂, B₂, t₂, hjle₂, hA₂, hB₂, hA0₂, hB0₂, hlen₂, hwid₂, hnt₂, hext₂⟩
        cases o with
        | vertical =>
          let jMin : Plate := ⟨jMin₁.length + jMin₂.length, max jMin₁.width jMin₂.width,
            Nat.add_pos_left jMin₁.length_pos _, lt_of_lt_of_le jMin₁.width_pos (le_max_left _ _)⟩
          have hj₁' := (Plate.le_def _ _).mp hjle₁
          have hj₂' := (Plate.le_def _ _).mp hjle₂
          simp only [Plate.cutChild₁_def, Plate.cutChild₂_def, Plate.dim_vertical,
            Plate.length_withDim_vertical, Plate.width_withDim_vertical] at hj₁' hj₂'
          have hq' : q < j.length := by simpa [Plate.dim_vertical] using hq
          have hjMin_le : jMin ≤ j :=
            (Plate.le_def _ _).mpr ⟨by dsimp [jMin]; omega, max_le hj₁'.2 hj₂'.2⟩
          have hj₁_le : jMin₁ ≤ jMin.cutChild₁ .vertical jMin₁.length jMin₁.length_pos := by
            rw [Plate.le_def]; simp [Plate.cutChild₁_def, jMin]
          have hjMin_lt : jMin₁.length < jMin.dim .vertical := by
            simpa [Plate.dim_vertical, jMin] using
              Nat.lt_add_of_pos_right (n := jMin₁.length) jMin₂.length_pos
          have hj₂_le : jMin₂ ≤ jMin.cutChild₂ .vertical jMin₁.length hjMin_lt := by
            rw [Plate.le_def]
            simp only [Plate.cutChild₂_def, Plate.dim_vertical, Plate.length_withDim_vertical,
              Plate.width_withDim_vertical]
            exact ⟨by dsimp [jMin]; omega, le_max_right _ _⟩
          have htree_val : (GuillotineTree.cut .vertical jMin₁.length t₁ t₂).ValidFor inst jMin :=
            GuillotineTree.validFor_cut_iff.mpr
              ⟨jMin₁.length_pos, hjMin_lt, (hnt₁.mono hj₁_le).validFor,
                (hnt₂.mono hj₂_le).validFor⟩
          have htree_ext : (GuillotineTree.cut .vertical jMin₁.length t₁ t₂).extractedPieces =
              (GuillotineTree.cut .vertical q l r).extractedPieces := by
            simp only [GuillotineTree.extractedPieces_cut, hext₁, hext₂]
          have hnorm₁ : inst.IsNormalSum jMin .vertical jMin₁.length := by
            have hdim1 : jMin₁.length = (A₁.map fun i ↦ (inst.pieces i).dim .vertical).sum := by
              simpa [PieceSpec.dim_vertical] using hlen₁
            rw [hdim1]
            have hA₁t : A₁ ≤ (GuillotineTree.cut .vertical jMin₁.length t₁ t₂).extractedPieces := by
              rw [GuillotineTree.extractedPieces_cut, hext₁]
              exact le_trans hA₁ (Multiset.le_add_right _ _)
            exact multiset_isNormalSum_of_le inst htree_val
              (isDemandValid_of_extractedPieces_eq hd htree_ext) hA₁t .vertical
          have hqcut : jMin₁.length ∈ inst.normalCuts jMin .vertical :=
            GuillotineProblem.mem_normalCuts_iff.mpr ⟨jMin₁.length_pos, hjMin_lt, hnorm₁⟩
          let B := if jMin₁.width ≥ jMin₂.width then B₁ else B₂
          have hB_le : B ≤ (GuillotineTree.cut .vertical q l r).extractedPieces := by
            rw [GuillotineTree.extractedPieces_cut]; dsimp [B]; split_ifs
            · exact le_trans hB₁ (Multiset.le_add_right _ _)
            · exact le_trans hB₂ (Multiset.le_add_left _ _)
          have hB_ne : B ≠ 0 := by dsimp [B]; split_ifs <;> assumption
          have hB_sum : jMin.width = (B.map fun i ↦ (inst.pieces i).width).sum := by
            dsimp [jMin, B]; split_ifs with hmax
            · rw [max_eq_left hmax, hwid₁]
            · rw [max_eq_right (le_of_not_ge hmax), hwid₂]
          have hA_le : A₁ + A₂ ≤ (GuillotineTree.cut .vertical q l r).extractedPieces := by
            rw [GuillotineTree.extractedPieces_cut]; exact add_le_add hA₁ hA₂
          exact ⟨jMin, A₁ + A₂, B, .cut .vertical jMin₁.length t₁ t₂, hjMin_le,
            hA_le, hB_le, by simp [hA0₁], hB_ne, by simp [jMin, hlen₁, hlen₂],
            hB_sum, GuillotineTree.usesNormalCuts_cut_iff.mpr
              ⟨hqcut, hnt₁.mono hj₁_le, hnt₂.mono hj₂_le⟩, htree_ext⟩
        | horizontal =>
          let jMin : Plate := ⟨max jMin₁.length jMin₂.length, jMin₁.width + jMin₂.width,
            lt_of_lt_of_le jMin₁.length_pos (le_max_left _ _), Nat.add_pos_left jMin₁.width_pos _⟩
          have hj₁' := (Plate.le_def _ _).mp hjle₁
          have hj₂' := (Plate.le_def _ _).mp hjle₂
          simp only [Plate.cutChild₁_def, Plate.cutChild₂_def, Plate.dim_horizontal,
            Plate.length_withDim_horizontal, Plate.width_withDim_horizontal] at hj₁' hj₂'
          have hq' : q < j.width := by simpa [Plate.dim_horizontal] using hq
          have hjMin_le : jMin ≤ j :=
            (Plate.le_def _ _).mpr ⟨max_le hj₁'.1 hj₂'.1, by dsimp [jMin]; omega⟩
          have hj₁_le : jMin₁ ≤ jMin.cutChild₁ .horizontal jMin₁.width jMin₁.width_pos := by
            rw [Plate.le_def]; simp [Plate.cutChild₁_def, jMin]
          have hjMin_lt : jMin₁.width < jMin.dim .horizontal := by
            simpa [Plate.dim_horizontal, jMin] using
              Nat.lt_add_of_pos_right (n := jMin₁.width) jMin₂.width_pos
          have hj₂_le : jMin₂ ≤ jMin.cutChild₂ .horizontal jMin₁.width hjMin_lt := by
            rw [Plate.le_def]
            simp only [Plate.cutChild₂_def, Plate.dim_horizontal, Plate.length_withDim_horizontal,
              Plate.width_withDim_horizontal]
            exact ⟨le_max_right _ _, by dsimp [jMin]; omega⟩
          have htree_val :
              (GuillotineTree.cut .horizontal jMin₁.width t₁ t₂).ValidFor inst jMin :=
            GuillotineTree.validFor_cut_iff.mpr
              ⟨jMin₁.width_pos, hjMin_lt, (hnt₁.mono hj₁_le).validFor,
                (hnt₂.mono hj₂_le).validFor⟩
          have htree_ext : (GuillotineTree.cut .horizontal jMin₁.width t₁ t₂).extractedPieces =
              (GuillotineTree.cut .horizontal q l r).extractedPieces := by
            simp only [GuillotineTree.extractedPieces_cut, hext₁, hext₂]
          have hnorm₁ : inst.IsNormalSum jMin .horizontal jMin₁.width := by
            have hdim1 :
                jMin₁.width = (B₁.map fun i ↦ (inst.pieces i).dim .horizontal).sum := by
              simpa [PieceSpec.dim_horizontal] using hwid₁
            rw [hdim1]
            have hB₁t :
                B₁ ≤ (GuillotineTree.cut .horizontal jMin₁.width t₁ t₂).extractedPieces := by
              rw [GuillotineTree.extractedPieces_cut, hext₁]
              exact le_trans hB₁ (Multiset.le_add_right _ _)
            exact multiset_isNormalSum_of_le inst htree_val
              (isDemandValid_of_extractedPieces_eq hd htree_ext) hB₁t .horizontal
          have hqcut : jMin₁.width ∈ inst.normalCuts jMin .horizontal :=
            GuillotineProblem.mem_normalCuts_iff.mpr ⟨jMin₁.width_pos, hjMin_lt, hnorm₁⟩
          let A := if jMin₁.length ≥ jMin₂.length then A₁ else A₂
          have hA_le : A ≤ (GuillotineTree.cut .horizontal q l r).extractedPieces := by
            rw [GuillotineTree.extractedPieces_cut]; dsimp [A]; split_ifs
            · exact le_trans hA₁ (Multiset.le_add_right _ _)
            · exact le_trans hA₂ (Multiset.le_add_left _ _)
          have hA_ne : A ≠ 0 := by dsimp [A]; split_ifs <;> assumption
          have hA_sum : jMin.length = (A.map fun i ↦ (inst.pieces i).length).sum := by
            dsimp [jMin, A]; split_ifs with hmax
            · rw [max_eq_left hmax, hlen₁]
            · rw [max_eq_right (le_of_not_ge hmax), hlen₂]
          have hB_le : B₁ + B₂ ≤ (GuillotineTree.cut .horizontal q l r).extractedPieces := by
            rw [GuillotineTree.extractedPieces_cut]; exact add_le_add hB₁ hB₂
          exact ⟨jMin, A, B₁ + B₂, .cut .horizontal jMin₁.width t₁ t₂, hjMin_le, hA_le,
            hB_le, hA_ne, by simp [hB0₁], hA_sum, by simp [jMin, hwid₁, hwid₂],
            GuillotineTree.usesNormalCuts_cut_iff.mpr
              ⟨hqcut, hnt₁.mono hj₁_le, hnt₂.mono hj₂_le⟩, htree_ext⟩

/-- **Normal-Cut Compression Theorem (Herz 1972; Christofides–Whitlock 1977)**:
Every demand-valid guillotine packing `t` of plate `j` can be replaced by a normal-cut tree `t'`
for `j` extracting the exact same multiset of pieces. -/
theorem exists_normalCutTree_eq_extracted {ι : Type*} [Fintype ι]
    {inst : GuillotineProblem ι} {j : Plate} {t : GuillotineTree ι}
    (ht : t.ValidFor inst j) (hd : t.IsDemandValid inst) :
    ∃ t' : GuillotineTree ι,
      t'.UsesNormalCuts inst j ∧ t'.extractedPieces = t.extractedPieces := by
  by_cases h0 : t.extractedPieces = 0
  · exact ⟨.waste, (GuillotineTree.usesNormalCuts_waste inst j).mpr trivial, by simp [h0]⟩
  · rcases exists_compressed_normalCutTree_aux inst t j ht hd h0 with
      ⟨jMin, _, _, t', hjle, _, _, _, _, _, _, hnt, hext⟩
    exact ⟨t', hnt.mono hjle, hext⟩

/-- Every plate's optimal guillotine profit is attained by a normal-cut tree. -/
theorem GuillotineProblem.optimalPlateProfit_attained_normalCut {ι : Type*} [Fintype ι]
    (inst : GuillotineProblem ι) (j : Plate) :
    ∃ t : GuillotineTree ι,
      t.UsesNormalCuts inst j ∧ t.IsDemandValid inst ∧
        t.totalProfit inst = inst.optimalPlateProfit j := by
  rcases inst.exists_optimal_packing j with ⟨t, hpack, hprof⟩
  rcases GuillotineTree.isPackingOf_iff.mp hpack with ⟨hval, hdem⟩
  rcases exists_normalCutTree_eq_extracted hval hdem with ⟨t', hnt, hext⟩
  exact ⟨t', hnt, isDemandValid_of_extractedPieces_eq hdem hext,
    by simpa [GuillotineTree.totalProfit_def, hext] using hprof⟩

/-! ### 2. Plate-size normalization (Alvarez-Valdes et al. 2009; Dolatabadi et al. 2012) -/

namespace GuillotineProblem

/-- Candidate normal cut positions `≤ j.dim o` generated on `j.bumpDim o`. -/
noncomputable def normalizedDimCandidate {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) : Finset ℕ :=
  (inst.normalCuts (j.bumpDim o) o).filter (· ≤ j.dim o)

lemma normalizedDimCandidate_def {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) :
    inst.normalizedDimCandidate j o = (inst.normalCuts (j.bumpDim o) o).filter (· ≤ j.dim o) := by
  unfold normalizedDimCandidate; rfl

private lemma isNormalSum_restrict_of_larger {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι}
    {j k : Plate} {o : CutOrientation} (hother : k.dim o.other = j.dim o.other)
    (hlt : j.dim o < k.dim o) {q : ℕ} (hqle : q ≤ j.dim o)
    (hsumk : inst.IsNormalSum k o q) : inst.IsNormalSum j o q := by
  classical
  rcases hsumk with ⟨n, hzero, hdem, hsum⟩
  have hjlek : j ≤ k :=
    (Plate.le_iff_dim_and_other j k o).mpr ⟨le_of_lt hlt, le_of_eq hother.symm⟩
  have hzero_ext : ∀ i ∈ inst.fittingPieces k, i ∉ inst.fittingPieces j →
      n i * (inst.pieces i).dim o = 0 := by
    intro i hk hj
    by_contra hnz
    have hpos : (inst.pieces i).dim o ≤ q := by
      rw [hsum]
      have h1 : 1 ≤ n i := Nat.pos_of_ne_zero (left_ne_zero_of_mul hnz)
      exact le_trans (Nat.le_mul_of_pos_left _ h1)
        (Finset.single_le_sum (f := fun x ↦ n x * (inst.pieces x).dim o)
          (fun _ _ ↦ Nat.zero_le _) hk)
    have hfitk := fitsPlate_iff.mp (mem_fittingPieces_iff.mp hk)
    have hfitj : inst.fitsPlate i j := by
      refine fitsPlate_iff.mpr ?_
      cases o
      · simp only [Plate.dim_vertical, Plate.dim_horizontal, CutOrientation.other_horizontal,
          PieceSpec.dim_horizontal] at hother hqle hpos
        exact ⟨by simpa [← hother] using hfitk.1, le_trans hpos hqle⟩
      · simp only [Plate.dim_vertical, Plate.dim_horizontal, CutOrientation.other_vertical,
          PieceSpec.dim_vertical] at hother hqle hpos
        exact ⟨le_trans hpos hqle, by simpa [← hother] using hfitk.2⟩
    exact hj (mem_fittingPieces_iff.mpr hfitj)
  refine ⟨n, ?_, hdem, ?_⟩
  · intro i hi
    by_cases hk : i ∈ inst.fittingPieces k
    · exact (mul_eq_zero.mp (hzero_ext i hk hi)).resolve_right ((inst.pieces i).dim_pos o).ne'
    · exact hzero i hk
  · rw [hsum]
    refine (Finset.sum_subset (fittingPieces_mono hjlek) ?_).symm
    intro i hk hi
    exact hzero_ext i hk hi

/-- `q` belongs to `normalizedDimCandidate inst j o` iff `0 < q ≤ j.dim o` and `q` is a normal
sum over `inst.fittingPieces j`. -/
@[simp, grind =]
lemma mem_normalizedDimCandidate_iff {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι}
    {j : Plate} {o : CutOrientation} {q : ℕ} :
    q ∈ inst.normalizedDimCandidate j o ↔
      0 < q ∧ q ≤ j.dim o ∧ inst.IsNormalSum j o q := by
  simp only [normalizedDimCandidate_def, Finset.mem_filter, mem_normalCuts_iff,
    Plate.dim_bumpDim_same]
  constructor
  · rintro ⟨⟨hq₀, _, hsum⟩, hqle⟩
    exact ⟨hq₀, hqle, isNormalSum_restrict_of_larger (j.dim_bumpDim_other o)
      (by simp) hqle hsum⟩
  · rintro ⟨hq₀, hqle, hsum⟩
    have hjle : j ≤ j.bumpDim o := by
      rw [Plate.le_iff_dim_and_other _ _ o]
      simp
    exact ⟨⟨hq₀, Nat.lt_succ_of_le hqle, hsum.mono hjle⟩, hqle⟩

/-- Equivalence of `normalizedDimCandidate` with `{q ∈ normalCuts inst k o | q ≤ j.dim o}` for
any plate `k` with `k.dim o.other = j.dim o.other` and `j.dim o < k.dim o`. -/
lemma mem_normalCuts_larger_le_iff {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι}
    {j k : Plate} {o : CutOrientation} (hother : k.dim o.other = j.dim o.other)
    (hlt : j.dim o < k.dim o) {q : ℕ} :
    (q ∈ inst.normalCuts k o ∧ q ≤ j.dim o) ↔ q ∈ inst.normalizedDimCandidate j o := by
  rw [mem_normalizedDimCandidate_iff, mem_normalCuts_iff]
  constructor
  · rintro ⟨⟨hq₀, _, hsum⟩, hqle⟩
    exact ⟨hq₀, hqle, isNormalSum_restrict_of_larger hother hlt hqle hsum⟩
  · rintro ⟨hq₀, hqle, hsum⟩
    have hjlek : j ≤ k :=
      (Plate.le_iff_dim_and_other j k o).mpr ⟨le_of_lt hlt, le_of_eq hother.symm⟩
    exact ⟨⟨hq₀, lt_of_le_of_lt hqle hlt, hsum.mono hjlek⟩, hqle⟩

/-- If at least one piece fits plate `j`, then `normalizedDimCandidate inst j o` is nonempty. -/
lemma normalizedDimCandidate_nonempty_of_fittingPieces_nonempty {ι : Type*} [Fintype ι]
    (inst : GuillotineProblem ι) (j : Plate) (o : CutOrientation)
    (hfit : (inst.fittingPieces j).Nonempty) :
    (inst.normalizedDimCandidate j o).Nonempty := by
  rcases hfit with ⟨i, hi⟩
  have hfi := mem_fittingPieces_iff.mp hi
  have hfit' := fitsPlate_iff.mp hfi
  refine ⟨(inst.pieces i).dim o, mem_normalizedDimCandidate_iff.mpr
    ⟨(inst.pieces i).dim_pos o, ?_, inst.piece_dim_isNormalSum hfi o⟩⟩
  cases o <;> simp [hfit'.1, hfit'.2]

/-- Normalized dimension `d'_o(j) = max {q ∈ N_{ko} | q ≤ d_o(j)}` for usable plate `j`. -/
noncomputable def normalizedDim {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) (hfit : (inst.fittingPieces j).Nonempty) : ℕ :=
  (inst.normalizedDimCandidate j o).max'
    (inst.normalizedDimCandidate_nonempty_of_fittingPieces_nonempty j o hfit)

lemma normalizedDim_def {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) (hfit : (inst.fittingPieces j).Nonempty) :
    inst.normalizedDim j o hfit =
      (inst.normalizedDimCandidate j o).max'
        (inst.normalizedDimCandidate_nonempty_of_fittingPieces_nonempty j o hfit) := by
  unfold normalizedDim; rfl

/-- Characterization of `normalizedDim` as the supremum over any larger plate `k` with the same
orthogonal dimension. -/
lemma normalizedDim_eq_sSup_of_plate {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    {j k : Plate} {o : CutOrientation} (hfit : (inst.fittingPieces j).Nonempty)
    (hother : k.dim o.other = j.dim o.other) (hlt : j.dim o < k.dim o) :
    inst.normalizedDim j o hfit = sSup {q : ℕ | q ∈ inst.normalCuts k o ∧ q ≤ j.dim o} := by
  have hset : {q : ℕ | q ∈ inst.normalCuts k o ∧ q ≤ j.dim o} =
      (inst.normalizedDimCandidate j o : Set ℕ) := by
    ext q; exact mem_normalCuts_larger_le_iff hother hlt
  rw [hset, normalizedDim_def]
  have hne := inst.normalizedDimCandidate_nonempty_of_fittingPieces_nonempty j o hfit
  exact le_antisymm
    (le_csSup (inst.normalizedDimCandidate j o).finite_toSet.bddAbove (Finset.max'_mem _ hne))
    (csSup_le hne fun _ hq ↦ Finset.le_max' _ _ hq)

lemma normalizedDim_mem_candidate {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) (hfit : (inst.fittingPieces j).Nonempty) :
    inst.normalizedDim j o hfit ∈ inst.normalizedDimCandidate j o := by
  rw [normalizedDim_def]; exact Finset.max'_mem _ _

lemma normalizedDim_pos {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) (hfit : (inst.fittingPieces j).Nonempty) :
    0 < inst.normalizedDim j o hfit :=
  (mem_normalizedDimCandidate_iff.mp (inst.normalizedDim_mem_candidate j o hfit)).1

lemma normalizedDim_le {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) (hfit : (inst.fittingPieces j).Nonempty) :
    inst.normalizedDim j o hfit ≤ j.dim o :=
  (mem_normalizedDimCandidate_iff.mp (inst.normalizedDim_mem_candidate j o hfit)).2.1

/-- Replace dimension `o` of plate `j` by `normalizedDim inst j o hfit`. -/
noncomputable def normalizePlateDim {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) (hfit : (inst.fittingPieces j).Nonempty) : Plate :=
  j.withDim o (inst.normalizedDim j o hfit) (inst.normalizedDim_pos j o hfit)

lemma normalizePlateDim_def {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) (hfit : (inst.fittingPieces j).Nonempty) :
    inst.normalizePlateDim j o hfit =
      j.withDim o (inst.normalizedDim j o hfit) (inst.normalizedDim_pos j o hfit) := by
  unfold normalizePlateDim; rfl

lemma normalizePlateDim_le {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) (hfit : (inst.fittingPieces j).Nonempty) :
    inst.normalizePlateDim j o hfit ≤ j := by
  rw [normalizePlateDim_def]
  exact j.withDim_le_self o (inst.normalizedDim_pos j o hfit) (inst.normalizedDim_le j o hfit)

/-- Every piece fitting `j` still fits `inst.normalizePlateDim j o hfit`. -/
@[simp]
lemma fittingPieces_normalizePlateDim_eq {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) (hfit : (inst.fittingPieces j).Nonempty) :
    inst.fittingPieces (inst.normalizePlateDim j o hfit) = inst.fittingPieces j := by
  refine Finset.Subset.antisymm (fittingPieces_mono (inst.normalizePlateDim_le j o hfit)) ?_
  intro i hi
  have hfi := mem_fittingPieces_iff.mp hi
  have hfit' := fitsPlate_iff.mp hfi
  have hidim : (inst.pieces i).dim o ∈ inst.normalizedDimCandidate j o := by
    refine mem_normalizedDimCandidate_iff.mpr ⟨(inst.pieces i).dim_pos o, ?_,
      inst.piece_dim_isNormalSum hfi o⟩
    cases o <;> simp [hfit'.1, hfit'.2]
  have hle : (inst.pieces i).dim o ≤ inst.normalizedDim j o hfit := Finset.le_max' _ _ hidim
  refine mem_fittingPieces_iff.mpr (fitsPlate_iff.mpr ?_)
  cases o
  · simp only [normalizePlateDim_def, Plate.length_withDim_horizontal,
      Plate.width_withDim_horizontal]
    exact ⟨hfit'.1, by simpa [PieceSpec.dim_horizontal] using hle⟩
  · simp only [normalizePlateDim_def, Plate.length_withDim_vertical,
      Plate.width_withDim_vertical]
    exact ⟨by simpa [PieceSpec.dim_vertical] using hle, hfit'.2⟩

/-- Normalize both length and width of plate `j`. -/
noncomputable def normalizePlate {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (hfit : (inst.fittingPieces j).Nonempty) : Plate :=
  let jv := inst.normalizePlateDim j .vertical hfit
  have hfitv : (inst.fittingPieces jv).Nonempty := by
    simpa [jv, fittingPieces_normalizePlateDim_eq] using hfit
  inst.normalizePlateDim jv .horizontal hfitv

lemma length_normalizePlate {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (hfit : (inst.fittingPieces j).Nonempty) :
    (inst.normalizePlate j hfit).length = inst.normalizedDim j .vertical hfit := by
  unfold normalizePlate
  simp [normalizePlateDim_def]

lemma width_normalizePlate {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (hfit : (inst.fittingPieces j).Nonempty) :
    (inst.normalizePlate j hfit).width = inst.normalizedDim j .horizontal hfit := by
  let jv := inst.normalizePlateDim j .vertical hfit
  have hfitv : (inst.fittingPieces jv).Nonempty := by
    simpa [jv, fittingPieces_normalizePlateDim_eq] using hfit
  have hcand : inst.normalizedDimCandidate jv .horizontal =
      inst.normalizedDimCandidate j .horizontal := by
    ext q
    simp only [mem_normalizedDimCandidate_iff]
    have hwid : jv.width = j.width := by
      simp [jv, normalizePlateDim_def]
    have hfp : inst.fittingPieces jv = inst.fittingPieces j :=
      inst.fittingPieces_normalizePlateDim_eq j .vertical hfit
    simp only [Plate.dim_horizontal, hwid, isNormalSum_iff, hfp]
  have hstep : (inst.normalizePlate j hfit).width = inst.normalizedDim jv .horizontal hfitv := by
    unfold normalizePlate
    simp [jv, normalizePlateDim_def]
  rw [hstep]
  simp only [normalizedDim_def, hcand]

lemma normalizePlate_le {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (hfit : (inst.fittingPieces j).Nonempty) :
    inst.normalizePlate j hfit ≤ j := by
  rw [Plate.le_def]
  refine ⟨?_, ?_⟩
  · simpa [length_normalizePlate] using inst.normalizedDim_le j .vertical hfit
  · simpa [width_normalizePlate] using inst.normalizedDim_le j .horizontal hfit

@[simp]
lemma fittingPieces_normalizePlate_eq {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (hfit : (inst.fittingPieces j).Nonempty) :
    inst.fittingPieces (inst.normalizePlate j hfit) = inst.fittingPieces j := by
  unfold normalizePlate
  simp only [fittingPieces_normalizePlateDim_eq]

end GuillotineProblem

/-- Any demand-valid packing of `j` can be realized inside `inst.normalizePlateDim j o hfit`
using only normal cuts, preserving the extracted piece multiset. -/
theorem exists_normalCutTree_normalizePlateDim {ι : Type*} [Fintype ι]
    {inst : GuillotineProblem ι} {j : Plate} (o : CutOrientation)
    (hfit : (inst.fittingPieces j).Nonempty) {t : GuillotineTree ι}
    (ht : t.ValidFor inst j) (hd : t.IsDemandValid inst) :
    ∃ t' : GuillotineTree ι,
      t'.UsesNormalCuts inst (inst.normalizePlateDim j o hfit) ∧
        t'.extractedPieces = t.extractedPieces := by
  by_cases h0 : t.extractedPieces = 0
  · exact ⟨.waste, (GuillotineTree.usesNormalCuts_waste _ _).mpr trivial, by simp [h0]⟩
  · rcases exists_compressed_normalCutTree_aux inst t j ht hd h0 with
      ⟨jMin, A, B, t', hjle, hA, hB, _, _, hlen, hwid, hnt, hext⟩
    have hdimle : jMin.dim o ≤ inst.normalizedDim j o hfit := by
      let S := if o = .vertical then A else B
      have hSle : S ≤ t.extractedPieces := by dsimp [S]; split_ifs <;> assumption
      have hdim_sum : jMin.dim o = (S.map fun i ↦ (inst.pieces i).dim o).sum := by
        cases o <;> simp [S, hlen, hwid]
      have hnorm : inst.IsNormalSum j o (jMin.dim o) := by
        rw [hdim_sum]; exact multiset_isNormalSum_of_le inst ht hd hSle o
      have hmem : jMin.dim o ∈ inst.normalizedDimCandidate j o :=
        GuillotineProblem.mem_normalizedDimCandidate_iff.mpr
          ⟨jMin.dim_pos o, ((Plate.le_iff_dim_and_other jMin j o).mp hjle).1, hnorm⟩
      exact Finset.le_max' _ _ hmem
    have hjMin_le : jMin ≤ inst.normalizePlateDim j o hfit := by
      rw [Plate.le_iff_dim_and_other _ _ o]
      simp only [GuillotineProblem.normalizePlateDim_def, Plate.dim_withDim_same,
        Plate.dim_withDim_other]
      exact ⟨hdimle, ((Plate.le_iff_dim_and_other jMin j o).mp hjle).2⟩
    exact ⟨t', hnt.mono hjMin_le, hext⟩

/-- Any demand-valid packing of `j` can be realized inside `inst.normalizePlate j hfit` using
only normal cuts, preserving the extracted piece multiset. -/
theorem exists_normalCutTree_normalizePlate {ι : Type*} [Fintype ι]
    {inst : GuillotineProblem ι} {j : Plate} (hfit : (inst.fittingPieces j).Nonempty)
    {t : GuillotineTree ι} (ht : t.ValidFor inst j) (hd : t.IsDemandValid inst) :
    ∃ t' : GuillotineTree ι,
      t'.UsesNormalCuts inst (inst.normalizePlate j hfit) ∧
        t'.extractedPieces = t.extractedPieces := by
  rcases exists_normalCutTree_normalizePlateDim .vertical hfit ht hd with ⟨t₁, ht₁, hext₁⟩
  have hd₁ : t₁.IsDemandValid inst := isDemandValid_of_extractedPieces_eq hd hext₁
  have hfitv : (inst.fittingPieces (inst.normalizePlateDim j .vertical hfit)).Nonempty := by
    simpa [GuillotineProblem.fittingPieces_normalizePlateDim_eq] using hfit
  rcases exists_normalCutTree_normalizePlateDim .horizontal hfitv ht₁.validFor hd₁ with
    ⟨t₂, ht₂, hext₂⟩
  exact ⟨t₂, ht₂, by rw [hext₂, hext₁]⟩

/-- Plate-size normalization preserves optimal guillotine profit on every usable plate `j`. -/
theorem GuillotineProblem.optimalPlateProfit_normalizePlate {ι : Type*} [Fintype ι]
    (inst : GuillotineProblem ι) (j : Plate) (hfit : (inst.fittingPieces j).Nonempty) :
    inst.optimalPlateProfit (inst.normalizePlate j hfit) = inst.optimalPlateProfit j := by
  apply le_antisymm (inst.optimalPlateProfit_mono (inst.normalizePlate_le j hfit))
  rcases inst.exists_optimal_packing j with ⟨t, hpack, hprof⟩
  rcases GuillotineTree.isPackingOf_iff.mp hpack with ⟨hval, hdem⟩
  rcases exists_normalCutTree_normalizePlate hfit hval hdem with ⟨t', hnt, hext⟩
  have hdem' : t'.IsDemandValid inst := isDemandValid_of_extractedPieces_eq hdem hext
  have hprof' : t'.totalProfit inst = inst.optimalPlateProfit j := by
    simpa [GuillotineTree.totalProfit_def, hext] using hprof
  rw [← hprof']
  exact inst.totalProfit_le_optimalPlateProfit
    (GuillotineTree.isPackingOf_iff.mpr ⟨hnt.validFor, hdem'⟩)

/-! ### 3. Concrete domain witnesses -/

private noncomputable def twoPieceWitnessInst : GuillotineProblem (Fin 2) :=
  ⟨⟨9, 5, by omega, by omega⟩, fun i ↦
    if i = 0 then ⟨3, 2, 7, 2, by omega, by omega, by omega, by omega⟩
    else ⟨4, 4, 11, 1, by omega, by omega, by omega, by omega⟩⟩

private def twoPieceNonNormalTree : GuillotineTree (Fin 2) :=
  .cut .vertical 5 (.cut .horizontal 2 (.extract 0) (.extract 0)) (.extract 1)

private lemma twoPieceWitness_props :
    twoPieceWitnessInst.fitsPlate 0 twoPieceWitnessInst.originalPlate ∧
    twoPieceWitnessInst.fitsPlate 1 twoPieceWitnessInst.originalPlate ∧
    twoPieceNonNormalTree.ValidFor twoPieceWitnessInst twoPieceWitnessInst.originalPlate ∧
    twoPieceNonNormalTree.IsDemandValid twoPieceWitnessInst ∧
    twoPieceNonNormalTree.totalProfit twoPieceWitnessInst = 25 ∧
    (∀ q, twoPieceWitnessInst.IsNormalSum twoPieceWitnessInst.originalPlate .vertical q →
      q ≠ 9 ∧ q ≠ 5) := by
  have hfit0 : twoPieceWitnessInst.fitsPlate 0 twoPieceWitnessInst.originalPlate := by
    simp [twoPieceWitnessInst]
  have hfit1 : twoPieceWitnessInst.fitsPlate 1 twoPieceWitnessInst.originalPlate := by
    simp [twoPieceWitnessInst]
  have hval : twoPieceNonNormalTree.ValidFor twoPieceWitnessInst
      twoPieceWitnessInst.originalPlate := by
    unfold twoPieceNonNormalTree
    refine GuillotineTree.validFor_cut_iff.mpr ⟨by omega, by simp [twoPieceWitnessInst], ?_, ?_⟩
    · refine GuillotineTree.validFor_cut_iff.mpr
        ⟨by omega, by simp [Plate.cutChild₁_def, twoPieceWitnessInst], ?_, ?_⟩
      · simp [twoPieceWitnessInst, Plate.cutChild₁_def]
      · simp [twoPieceWitnessInst, Plate.cutChild₁_def, Plate.cutChild₂_def]
    · simp [twoPieceWitnessInst, Plate.cutChild₂_def]
  have hdem : twoPieceNonNormalTree.IsDemandValid twoPieceWitnessInst := by
    rw [GuillotineTree.isDemandValid_iff_count]
    intro i
    have hext : twoPieceNonNormalTree.extractedPieces = {0, 0, 1} := by
      simp [twoPieceNonNormalTree]
    fin_cases i <;> simp [hext, twoPieceWitnessInst]
  have hprof : twoPieceNonNormalTree.totalProfit twoPieceWitnessInst = 25 := by
    simp [twoPieceNonNormalTree, GuillotineTree.totalProfit_def, twoPieceWitnessInst]
  have hnosum : ∀ q, twoPieceWitnessInst.IsNormalSum twoPieceWitnessInst.originalPlate .vertical q →
      q ≠ 9 ∧ q ≠ 5 := by
    rintro q ⟨n, _, hdemn, hsum⟩
    have huniv : twoPieceWitnessInst.fittingPieces twoPieceWitnessInst.originalPlate =
        Finset.univ := by
      ext x
      simp only [GuillotineProblem.mem_fittingPieces_iff, Finset.mem_univ, iff_true]
      fin_cases x <;> [exact hfit0; exact hfit1]
    rw [huniv, Fin.sum_univ_two] at hsum
    have h0 : (twoPieceWitnessInst.pieces 0).dim .vertical = 3 := by
      simp [twoPieceWitnessInst]
    have h1 : (twoPieceWitnessInst.pieces 1).dim .vertical = 4 := by
      simp [twoPieceWitnessInst]
    rw [h0, h1] at hsum
    have hn0 : n 0 ≤ 2 := hdemn 0
    have hn1 : n 1 ≤ 1 := hdemn 1
    omega
  exact ⟨hfit0, hfit1, hval, hdem, hprof, hnosum⟩

/-- Explicit two-piece instance witnessing strict plate-size normalization preserving optimal
profit `25`: plate `(9, 5)` with pieces `(3, 2, p=7, u=2)` and `(4, 4, p=11, u=1)`. -/
theorem guillotine_normalization_witness :
    ∃ (inst : GuillotineProblem (Fin 2)) (hfit : (inst.fittingPieces inst.originalPlate).Nonempty),
      inst.normalizePlate inst.originalPlate hfit < inst.originalPlate ∧
      inst.optimalProfit = 25 ∧
      inst.optimalPlateProfit (inst.normalizePlate inst.originalPlate hfit) = 25 := by
  obtain ⟨hfit0, _, hval, hdem, hprof, hnosum⟩ := twoPieceWitness_props
  let inst := twoPieceWitnessInst
  let orig := inst.originalPlate
  have hfit : (inst.fittingPieces orig).Nonempty :=
    ⟨0, GuillotineProblem.mem_fittingPieces_iff.mpr hfit0⟩
  have hnorm_lt : inst.normalizePlate orig hfit < orig := by
    rw [lt_iff_le_and_ne]
    refine ⟨inst.normalizePlate_le orig hfit, ?_⟩
    intro heq
    have hlen : (inst.normalizePlate orig hfit).length = 9 := by
      simpa [inst, orig, twoPieceWitnessInst] using congrArg Plate.length heq
    rw [GuillotineProblem.length_normalizePlate] at hlen
    have hmem : 9 ∈ inst.normalizedDimCandidate orig .vertical :=
      hlen ▸ inst.normalizedDim_mem_candidate orig .vertical hfit
    exact (hnosum 9 (GuillotineProblem.mem_normalizedDimCandidate_iff.mp hmem).2.2).1 rfl
  have hopt_le : inst.optimalProfit ≤ 25 := by
    rcases inst.exists_optimal_packing orig with ⟨topt, hpack, hprof'⟩
    rw [GuillotineProblem.optimalProfit_def, ← hprof']
    have hsum : ∑ i : Fin 2, (inst.pieces i).demand * (inst.pieces i).profit = 25 := by
      simp [Fin.sum_univ_two, inst, twoPieceWitnessInst]
    exact le_trans (GuillotineTree.totalProfit_le_demandSum
      (GuillotineTree.isPackingOf_iff.mp hpack).2) (le_of_eq hsum)
  have hopt : inst.optimalProfit = 25 := by
    refine le_antisymm hopt_le ?_
    rw [GuillotineProblem.optimalProfit_def, ← hprof]
    exact inst.totalProfit_le_optimalPlateProfit (GuillotineTree.isPackingOf_iff.mpr ⟨hval, hdem⟩)
  exact ⟨inst, hfit, hnorm_lt, hopt,
    by rw [inst.optimalPlateProfit_normalizePlate orig hfit, ← GuillotineProblem.optimalProfit_def,
      hopt]⟩

/-- Non-normal cut compression witness on `(9, 5)` with pieces `(3, 2)` and `(4, 4)`:
the non-normal vertical cut at `5 ∉ normalCuts inst orig .vertical` compresses to a
normal-cut tree extracting the exact same multiset `{0, 0, 1}`. -/
theorem guillotine_nonNormal_compression_witness :
    ∃ (inst : GuillotineProblem (Fin 2)) (t : GuillotineTree (Fin 2)),
      t.ValidFor inst inst.originalPlate ∧ t.IsDemandValid inst ∧
      ¬ t.UsesNormalCuts inst inst.originalPlate ∧
      ∃ t' : GuillotineTree (Fin 2),
        t'.UsesNormalCuts inst inst.originalPlate ∧ t'.extractedPieces = t.extractedPieces := by
  obtain ⟨_, _, hval, hdem, _, hnosum⟩ := twoPieceWitness_props
  have hnot : ¬ twoPieceNonNormalTree.UsesNormalCuts twoPieceWitnessInst
      twoPieceWitnessInst.originalPlate := by
    intro hnt
    unfold twoPieceNonNormalTree at hnt
    rcases GuillotineTree.usesNormalCuts_cut_iff.mp hnt with ⟨h5, _⟩
    exact (hnosum 5 (GuillotineProblem.mem_normalCuts_iff.mp h5).2.2).2 rfl
  exact ⟨twoPieceWitnessInst, twoPieceNonNormalTree, hval, hdem, hnot,
    exists_normalCutTree_eq_extracted hval hdem⟩

end Optimization
