module

public import Mathlib.Topology.Instances.CantorSet

/-!
# Central Cantor Sets, Nested Compact Images, and Branch-Gap Structure

This module formalizes:
1. Continuous images of countable nested intersections of compact products
   (`PaperLib.MeasureTheory.iInter_continuous_image_pi`,
   `PaperLib.MeasureTheory.iInter_continuous_image_univ_pi`).
2. Central (middle-$\alpha$) pre-Cantor sets `PaperLib.MeasureTheory.centralPreCantorSet` and
   Cantor sets `PaperLib.MeasureTheory.centralCantorSet` on $[0, 1]$, together with compactness,
   self-similarity, endpoints, and recovery of Mathlib's ternary `cantorSet` at $\alpha = 1 / 3$.
3. Binary branch intervals `PaperLib.MeasureTheory.centralBranchLeft`, open gaps
   `PaperLib.MeasureTheory.centralGapInterval`, complement gap decomposition, inductive left/right
   endpoint predicates (`PaperLib.MeasureTheory.IsCentralLeftEndpoint`,
   `PaperLib.MeasureTheory.IsCentralRightEndpoint`), gap extraction on arbitrary branch intervals,
   and sibling gap separation.

## Main declarations

- `PaperLib.MeasureTheory.iInter_continuous_image_pi`,
  `PaperLib.MeasureTheory.iInter_continuous_image_univ_pi`
- `PaperLib.MeasureTheory.centralPreCantorSet`, `PaperLib.MeasureTheory.centralCantorSet`,
  `PaperLib.MeasureTheory.centralPreCantorSet_antitone`,
  `PaperLib.MeasureTheory.isCompact_centralCantorSet`,
  `PaperLib.MeasureTheory.centralCantorSet_eq_union`,
  `PaperLib.MeasureTheory.centralCantorSet_one_third_eq`
- `PaperLib.MeasureTheory.centralBranchLeft`, `PaperLib.MeasureTheory.centralGapMidpoint`,
  `PaperLib.MeasureTheory.centralGapRadius`, `PaperLib.MeasureTheory.centralGapInterval`,
  `PaperLib.MeasureTheory.centralPreCantorSet_eq_iUnion_Icc`,
  `PaperLib.MeasureTheory.Icc_sub_centralCantorSet_eq_iUnion_centralGapInterval`
- `PaperLib.MeasureTheory.IsCentralLeftEndpoint`,
  `PaperLib.MeasureTheory.IsCentralRightEndpoint`,
  `PaperLib.MeasureTheory.exists_gap_of_notMem_centralCantorSet_branch`,
  `PaperLib.MeasureTheory.centralCantorSet_inter_branch_gap_sep`

## References

* Aritro Pathak, *Open intervals in sums and products of Cantor sets*, arXiv:2307.08135 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MeasureTheory

open Set Filter

section NestedCompactImage

/-- Continuous maps commute with countable nested intersections of compact products:
$F\bigl(\prod_i \bigcap_n K_{i,n}\bigr) = \bigcap_n F\bigl(\prod_i K_{i,n}\bigr)$. -/
theorem iInter_continuous_image_pi {ι X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {K : ι → ℕ → Set X} (hanti : ∀ i, Antitone (K i)) (hcomp : ∀ i n, IsCompact (K i n))
    {F : (ι → X) → Y} (hF : Continuous F) :
    F '' (Set.univ.pi fun i ↦ ⋂ n, K i n) = ⋂ n, F '' (Set.univ.pi fun i ↦ K i n) := by
  refine Subset.antisymm ?_ ?_
  · refine subset_iInter fun n ↦ image_mono fun x hx i _ ↦ ?_
    exact mem_iInter.mp (hx i (mem_univ i)) n
  · intro y hy
    have hy_all : ∀ n : ℕ, ∃ x ∈ Set.univ.pi (fun i ↦ K i n), F x = y := fun n ↦
      mem_iInter.mp hy n
    let A : ℕ → Set (ι → X) := fun n ↦ (Set.univ.pi fun i ↦ K i n) ∩ F ⁻¹' {y}
    have hA_ne : ∀ n, (A n).Nonempty := fun n ↦ by
      obtain ⟨x, hx, hxy⟩ := hy_all n
      exact ⟨x, hx, by simp [hxy]⟩
    have hA_anti : Antitone A := fun m n hmn x hx ↦
      ⟨fun i hi ↦ hanti i hmn (hx.1 i hi), hx.2⟩
    have hpi_comp : ∀ n, IsCompact (Set.univ.pi fun i ↦ K i n) := fun n ↦
      isCompact_univ_pi fun i ↦ hcomp i n
    have hA_closed : ∀ n, IsClosed (A n) := fun n ↦
      (hpi_comp n).isClosed.inter (isClosed_singleton.preimage hF)
    have hA_comp : ∀ n, IsCompact (A n) := fun n ↦
      (hpi_comp n).inter_right (isClosed_singleton.preimage hF)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      A (fun n ↦ hA_anti (Nat.le_succ n)) hA_ne (hA_comp 0) hA_closed
    refine ⟨x, fun i _ ↦ mem_iInter.mpr fun n ↦ ?_, ?_⟩
    · exact (mem_iInter.mp hx n).1 i (mem_univ i)
    · simpa using (mem_iInter.mp hx 0).2

/-- Homogeneous `Fin m` specialization of `PaperLib.MeasureTheory.iInter_continuous_image_pi`. -/
theorem iInter_continuous_image_univ_pi {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {m : ℕ} {K : ℕ → Set X}
    (hanti : Antitone K) (hcomp : ∀ n, IsCompact (K n))
    {F : (Fin m → X) → Y} (hF : Continuous F) :
    F '' (Set.univ.pi fun _ : Fin m ↦ ⋂ n, K n) =
      ⋂ n, F '' (Set.univ.pi fun _ : Fin m ↦ K n) :=
  iInter_continuous_image_pi (K := fun _ ↦ K) (fun _ ↦ hanti) (fun _ ↦ hcomp) hF

end NestedCompactImage

section CentralCantorSet

/-- The $n$-th central (middle-$\alpha$) pre-Cantor set on $[0, 1]$, obtained by iterating the
two similarities $x \mapsto \frac{1-\alpha}{2} x$ and
$x \mapsto \frac{1+\alpha}{2} + \frac{1-\alpha}{2} x$. -/
noncomputable def centralPreCantorSet (α : ℝ) : ℕ → Set ℝ
  | 0 => Set.Icc 0 1
  | n + 1 =>
    (fun x ↦ ((1 - α) / 2) * x) '' centralPreCantorSet α n ∪
      (fun x ↦ (1 + α) / 2 + ((1 - α) / 2) * x) '' centralPreCantorSet α n

/-- Base case $n = 0$ for `PaperLib.MeasureTheory.centralPreCantorSet`. -/
@[simp, grind =]
lemma centralPreCantorSet_zero (α : ℝ) : centralPreCantorSet α 0 = Set.Icc 0 1 := by rfl

/-- Recursive step $n + 1$ for `PaperLib.MeasureTheory.centralPreCantorSet`. -/
@[simp, grind =]
lemma centralPreCantorSet_succ (α : ℝ) (n : ℕ) :
    centralPreCantorSet α (n + 1) =
      (fun x ↦ ((1 - α) / 2) * x) '' centralPreCantorSet α n ∪
        (fun x ↦ (1 + α) / 2 + ((1 - α) / 2) * x) '' centralPreCantorSet α n := by rfl

/-- The central (middle-$\alpha$) Cantor set $C_\alpha = \bigcap_{n \ge 0} C_n(\alpha)$. -/
noncomputable def centralCantorSet (α : ℝ) : Set ℝ := ⋂ n, centralPreCantorSet α n

/-- Explicit unfolding equation for `PaperLib.MeasureTheory.centralCantorSet`. -/
lemma centralCantorSet_def (α : ℝ) :
    centralCantorSet α = ⋂ n, centralPreCantorSet α n := by rfl

/-- Membership characterization for `PaperLib.MeasureTheory.centralCantorSet`. -/
@[grind =]
lemma mem_centralCantorSet_iff {α x : ℝ} :
    x ∈ centralCantorSet α ↔ ∀ n : ℕ, x ∈ centralPreCantorSet α n :=
  mem_iInter

/-- Every central pre-Cantor set is contained in $[0, 1]$ for $0 \le \alpha \le 1$. -/
lemma centralPreCantorSet_subset_unitInterval {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (n : ℕ) :
    centralPreCantorSet α n ⊆ Set.Icc 0 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [centralPreCantorSet_succ]
    rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> obtain ⟨hx0, hx1⟩ := ih hx <;>
      exact ⟨by nlinarith, by nlinarith⟩

/-- The central Cantor set is contained in $[0, 1]$ for $0 \le \alpha \le 1$. -/
lemma centralCantorSet_subset_unitInterval {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    centralCantorSet α ⊆ Set.Icc 0 1 :=
  (iInter_subset _ 0).trans (centralPreCantorSet_subset_unitInterval h0 h1 0)

/-- The sequence `PaperLib.MeasureTheory.centralPreCantorSet α` is antitone for
$0 \le \alpha \le 1$. -/
theorem centralPreCantorSet_antitone {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    Antitone (centralPreCantorSet α) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero => exact centralPreCantorSet_subset_unitInterval h0 h1 1
  | succ n ih =>
    rw [centralPreCantorSet_succ, centralPreCantorSet_succ]
    exact union_subset_union (image_mono ih) (image_mono ih)

/-- Each central pre-Cantor set is closed for $\alpha < 1$. -/
lemma isClosed_centralPreCantorSet {α : ℝ} (h1 : α < 1) (n : ℕ) :
    IsClosed (centralPreCantorSet α n) := by
  have hr : ((1 - α) / 2 : ℝ) ≠ 0 := by linarith
  let f : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ ((1 - α) / 2) hr
  let g : ℝ ≃ₜ ℝ := f.trans (Homeomorph.addLeft ((1 + α) / 2))
  induction n with
  | zero => exact isClosed_Icc
  | succ n ih =>
    refine IsClosed.union ?_ ?_
    · exact f.isClosedEmbedding.isClosed_iff_image_isClosed.mp ih
    · have hg_eq : (fun x ↦ (1 + α) / 2 + ((1 - α) / 2) * x) '' centralPreCantorSet α n =
          g '' centralPreCantorSet α n := by
        ext y
        simp [f, g]
      rw [hg_eq]
      exact g.isClosedEmbedding.isClosed_iff_image_isClosed.mp ih

/-- Every central pre-Cantor set is compact for $0 \le \alpha < 1$. -/
lemma isCompact_centralPreCantorSet {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (n : ℕ) :
    IsCompact (centralPreCantorSet α n) :=
  isCompact_Icc.of_isClosed_subset (isClosed_centralPreCantorSet h1 n)
    (centralPreCantorSet_subset_unitInterval h0 h1.le n)

/-- The central Cantor set is closed for $\alpha < 1$. -/
lemma isClosed_centralCantorSet {α : ℝ} (h1 : α < 1) : IsClosed (centralCantorSet α) :=
  isClosed_iInter (isClosed_centralPreCantorSet h1)

/-- The central Cantor set is compact for $0 \le \alpha < 1$. -/
lemma isCompact_centralCantorSet {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    IsCompact (centralCantorSet α) :=
  isCompact_Icc.of_isClosed_subset (isClosed_centralCantorSet h1)
    (centralCantorSet_subset_unitInterval h0 h1.le)

/-- $0$ belongs to every central Cantor set. -/
lemma zero_mem_centralCantorSet (α : ℝ) : (0 : ℝ) ∈ centralCantorSet α := by
  refine mem_centralCantorSet_iff.mpr fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih => exact Or.inl ⟨0, ih, by ring⟩

/-- $1$ belongs to every central Cantor set. -/
lemma one_mem_centralCantorSet (α : ℝ) : (1 : ℝ) ∈ centralCantorSet α := by
  refine mem_centralCantorSet_iff.mpr fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih => exact Or.inr ⟨1, ih, by ring⟩

/-- Every central Cantor set is nonempty. -/
lemma centralCantorSet_nonempty (α : ℝ) : (centralCantorSet α).Nonempty :=
  ⟨0, zero_mem_centralCantorSet α⟩

/-- Self-similarity identity for `PaperLib.MeasureTheory.centralCantorSet` when
$0 \le \alpha < 1$. -/
theorem centralCantorSet_eq_union {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    centralCantorSet α =
      (fun x ↦ ((1 - α) / 2) * x) '' centralCantorSet α ∪
        (fun x ↦ (1 + α) / 2 + ((1 - α) / 2) * x) '' centralCantorSet α := by
  have hr : ((1 - α) / 2 : ℝ) ≠ 0 := by linarith
  have hf_bij : Function.Bijective (fun x : ℝ ↦ ((1 - α) / 2) * x) :=
    mulLeft_bijective₀ _ hr
  have hg_bij : Function.Bijective (fun x : ℝ ↦ (1 + α) / 2 + ((1 - α) / 2) * x) :=
    (AddGroup.addLeft_bijective ((1 + α) / 2)).comp hf_bij
  simp only [centralCantorSet_def]
  rw [image_iInter hf_bij, image_iInter hg_bij]
  simp_rw [← Function.comp_def,
    ← iInter_union_of_antitone
      (monotone_image.comp_antitone (centralPreCantorSet_antitone h0 h1.le))
      (monotone_image.comp_antitone (centralPreCantorSet_antitone h0 h1.le)),
    Function.comp_def, ← centralPreCantorSet_succ]
  exact ((centralPreCantorSet_antitone h0 h1.le).iInter_nat_add 1).symm

/-- At $\alpha = 1 / 3$, `PaperLib.MeasureTheory.centralCantorSet` agrees with Mathlib's
`cantorSet`. -/
theorem centralCantorSet_one_third_eq : centralCantorSet (1 / 3) = cantorSet := by
  have hpre : ∀ n, centralPreCantorSet (1 / 3) n = preCantorSet n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [centralPreCantorSet_succ, preCantorSet_succ, ih]
      congr 1 <;> apply image_congr <;> intro x _ <;> ring
  simp only [centralCantorSet_def, cantorSet, hpre]

/-- At $\alpha = 0$, `PaperLib.MeasureTheory.centralCantorSet 0` equals the full unit interval
$[0, 1]$. -/
theorem centralCantorSet_zero_eq : centralCantorSet 0 = Set.Icc 0 1 := by
  have hpre : ∀ n, centralPreCantorSet 0 n = Set.Icc 0 1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [centralPreCantorSet_succ, ih]
      ext y
      simp only [mem_union, mem_image, mem_Icc]
      constructor
      · rintro (⟨x, ⟨hx0, hx1⟩, rfl⟩ | ⟨x, ⟨hx0, hx1⟩, rfl⟩) <;>
          constructor <;> linarith
      · rintro ⟨hy0, hy1⟩
        rcases le_total y (1 / 2) with hy | hy
        · exact Or.inl ⟨2 * y, ⟨by linarith, by linarith⟩, by ring⟩
        · exact Or.inr ⟨2 * y - 1, ⟨by linarith, by linarith⟩, by ring⟩
  simp only [centralCantorSet_def, hpre, iInter_const]

end CentralCantorSet

section BranchIntervalsAndGaps

/-- Left endpoint of the closed subinterval of `centralPreCantorSet α n` indexed by
$w : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
noncomputable def centralBranchLeft (α : ℝ) : ∀ n : ℕ, (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n + 1, w =>
    let a := centralBranchLeft α n (Fin.tail w)
    if w 0 then (1 + α) / 2 + ((1 - α) / 2) * a else ((1 - α) / 2) * a

/-- Base case $n = 0$ for `PaperLib.MeasureTheory.centralBranchLeft`. -/
@[simp, grind =]
lemma centralBranchLeft_zero (α : ℝ) (w : Fin 0 → Bool) :
    centralBranchLeft α 0 w = 0 := by rfl

/-- Recursive step $n + 1$ for `PaperLib.MeasureTheory.centralBranchLeft`. -/
@[simp, grind =]
lemma centralBranchLeft_succ (α : ℝ) (n : ℕ) (w : Fin (n + 1) → Bool) :
    centralBranchLeft α (n + 1) w =
      if w 0 then (1 + α) / 2 + ((1 - α) / 2) * centralBranchLeft α n (Fin.tail w)
      else ((1 - α) / 2) * centralBranchLeft α n (Fin.tail w) := by rfl

/-- Midpoint of the open middle gap removed from the $w$-th branch of
`centralPreCantorSet α n`. -/
noncomputable def centralGapMidpoint (α : ℝ) (n : ℕ) (w : Fin n → Bool) : ℝ :=
  centralBranchLeft α n w + ((1 - α) / 2) ^ n / 2

/-- Explicit unfolding equation for `PaperLib.MeasureTheory.centralGapMidpoint`. -/
lemma centralGapMidpoint_def (α : ℝ) (n : ℕ) (w : Fin n → Bool) :
    centralGapMidpoint α n w = centralBranchLeft α n w + ((1 - α) / 2) ^ n / 2 := by rfl

/-- Half-width of each open gap removed from `centralPreCantorSet α n` at stage $n + 1$. -/
noncomputable def centralGapRadius (α : ℝ) (n : ℕ) : ℝ :=
  (α / 2) * ((1 - α) / 2) ^ n

/-- Explicit unfolding equation for `PaperLib.MeasureTheory.centralGapRadius`. -/
lemma centralGapRadius_def (α : ℝ) (n : ℕ) :
    centralGapRadius α n = (α / 2) * ((1 - α) / 2) ^ n := by rfl

/-- Open middle gap removed from the $w$-th branch interval of `centralPreCantorSet α n`. -/
noncomputable def centralGapInterval (α : ℝ) (n : ℕ) (w : Fin n → Bool) : Set ℝ :=
  Set.Ioo (centralGapMidpoint α n w - centralGapRadius α n)
    (centralGapMidpoint α n w + centralGapRadius α n)

/-- Explicit unfolding equation for `PaperLib.MeasureTheory.centralGapInterval`. -/
lemma centralGapInterval_def (α : ℝ) (n : ℕ) (w : Fin n → Bool) :
    centralGapInterval α n w =
      Set.Ioo (centralGapMidpoint α n w - centralGapRadius α n)
        (centralGapMidpoint α n w + centralGapRadius α n) := by rfl

/-- Membership characterization for `PaperLib.MeasureTheory.centralGapInterval`. -/
@[simp, grind =]
lemma mem_centralGapInterval_iff {α : ℝ} {n : ℕ} {w : Fin n → Bool} {x : ℝ} :
    x ∈ centralGapInterval α n w ↔
      centralGapMidpoint α n w - centralGapRadius α n < x ∧
        x < centralGapMidpoint α n w + centralGapRadius α n := Iff.rfl

/-- Gap half-width is strictly positive for $0 < \alpha < 1$. -/
lemma centralGapRadius_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    0 < centralGapRadius α n := by
  rw [centralGapRadius_def]
  have hr : 0 < (1 - α) / 2 := by linarith
  positivity

/-- Branch left endpoints are nonnegative for $0 \le \alpha \le 1$. -/
lemma centralBranchLeft_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {n : ℕ} (w : Fin n → Bool) :
    0 ≤ centralBranchLeft α n w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [centralBranchLeft_succ]
    have hr : 0 ≤ (1 - α) / 2 := by linarith
    have hu : 0 ≤ (1 + α) / 2 := by linarith
    have htail := ih (Fin.tail w)
    split_ifs <;> nlinarith

/-- Every level-$n$ branch interval lies in $[0, 1]$ for $0 \le \alpha \le 1$. -/
lemma centralBranchLeft_add_le_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {n : ℕ}
    (w : Fin n → Bool) :
    centralBranchLeft α n w + ((1 - α) / 2) ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [centralBranchLeft_succ, pow_succ']
    have hr : 0 ≤ (1 - α) / 2 := by linarith
    have htail := ih (Fin.tail w)
    split_ifs
    · have : (1 + α) / 2 + (1 - α) / 2 = 1 := by ring
      nlinarith
    · nlinarith

private lemma centralBranchLeft_snoc (α : ℝ) {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    centralBranchLeft α (n + 1) (Fin.snoc w b) =
      centralBranchLeft α n w +
        if b then ((1 + α) / 2) * ((1 - α) / 2) ^ n else 0 := by
  induction n with
  | zero =>
    rw [centralBranchLeft_succ,
      show (Fin.snoc (α := fun _ ↦ Bool) w b) 0 = b by
        simpa using Fin.snoc_last (α := fun _ ↦ Bool) b w,
      centralBranchLeft_zero, centralBranchLeft_zero]
    cases b <;> simp
  | succ n ih =>
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ Bool) w b) =
        Fin.snoc (α := fun _ ↦ Bool) (Fin.tail w) b := by
      ext i
      refine Fin.lastCases (by simp [Fin.tail, Fin.snoc_last]) (fun j ↦ ?_) i
      simp only [Fin.tail, Fin.snoc_castSucc]
      rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
    conv_lhs =>
      rw [centralBranchLeft_succ,
        show (Fin.snoc (α := fun _ ↦ Bool) w b) 0 = w 0 by simp, htail, ih (Fin.tail w)]
    rw [centralBranchLeft_succ]
    cases w 0 <;> cases b <;> simp [pow_succ'] <;> ring

private lemma centralGapInterval_endpoints (α : ℝ) (n : ℕ) (w : Fin n → Bool) :
    centralGapMidpoint α n w - centralGapRadius α n =
        centralBranchLeft α n w + ((1 - α) / 2) ^ (n + 1) ∧
      centralGapMidpoint α n w + centralGapRadius α n =
        centralBranchLeft α n w + ((1 + α) / 2) * ((1 - α) / 2) ^ n := by
  rw [centralGapMidpoint_def, centralGapRadius_def, pow_succ']
  constructor <;> ring

/-- Exact interval decomposition of `centralPreCantorSet α n` into $2^n$ closed intervals of
length $\bigl(\frac{1-\alpha}{2}\bigr)^n$. -/
theorem centralPreCantorSet_eq_iUnion_Icc {α : ℝ} (h1 : α < 1) (n : ℕ) :
    centralPreCantorSet α n = ⋃ w : Fin n → Bool,
      Set.Icc (centralBranchLeft α n w)
        (centralBranchLeft α n w + ((1 - α) / 2) ^ n) := by
  have hr : 0 < (1 - α) / 2 := by linarith
  have him : ∀ c a len : ℝ, (fun x ↦ c + ((1 - α) / 2) * x) '' Set.Icc a (a + len) =
      Set.Icc (c + ((1 - α) / 2) * a) (c + ((1 - α) / 2) * a + ((1 - α) / 2) * len) := by
    intro c a len
    ext x
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hx1, hx2⟩
      refine ⟨(x - c) / ((1 - α) / 2), ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hr]; linarith
      · rw [div_le_iff₀ hr]; linarith
      · field_simp [hr.ne']; ring
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [centralPreCantorSet_succ, ih, image_iUnion, image_iUnion]
    have h0_im : ∀ a len : ℝ, (fun x ↦ ((1 - α) / 2) * x) '' Set.Icc a (a + len) =
        Set.Icc (((1 - α) / 2) * a) (((1 - α) / 2) * a + ((1 - α) / 2) * len) := by
      intro a len
      simpa [zero_add] using him 0 a len
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨w, hx⟩ | ⟨w, hx⟩)
      · refine ⟨Fin.cons false w, ?_⟩
        rw [centralBranchLeft_succ, Fin.cons_zero, Fin.tail_cons, pow_succ']
        simp only [Bool.false_eq_true, ↓reduceIte]
        rwa [h0_im] at hx
      · refine ⟨Fin.cons true w, ?_⟩
        rw [centralBranchLeft_succ, Fin.cons_zero, Fin.tail_cons, pow_succ']
        simp only [↓reduceIte]
        rwa [him ((1 + α) / 2)] at hx
    · rintro ⟨w, hx⟩
      rw [centralBranchLeft_succ, pow_succ'] at hx
      cases hw : w 0
      · refine Or.inl ⟨Fin.tail w, ?_⟩
        rw [hw] at hx
        simp only [Bool.false_eq_true, ↓reduceIte] at hx
        rwa [h0_im]
      · refine Or.inr ⟨Fin.tail w, ?_⟩
        rw [hw] at hx
        simp only [↓reduceIte] at hx
        rwa [him ((1 + α) / 2)]

/-- Distinct words of length $n$ determine disjoint closed branch intervals in
`centralPreCantorSet α n`. -/
lemma centralBranch_Icc_disjoint {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {n : ℕ}
    {w₁ w₂ : Fin n → Bool} (hw : w₁ ≠ w₂) :
    Disjoint (Set.Icc (centralBranchLeft α n w₁) (centralBranchLeft α n w₁ + ((1 - α) / 2) ^ n))
      (Set.Icc (centralBranchLeft α n w₂) (centralBranchLeft α n w₂ + ((1 - α) / 2) ^ n)) := by
  induction n with
  | zero => exact (hw (Subsingleton.elim w₁ w₂)).elim
  | succ n ih =>
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [centralBranchLeft_succ, pow_succ'] at hx₁ hx₂
    have hr : 0 < (1 - α) / 2 := by linarith
    by_cases hhead : w₁ 0 = w₂ 0
    · have hdisj := ih (w₁ := Fin.tail w₁) (w₂ := Fin.tail w₂)
        fun ht ↦ hw (funext fun i ↦ Fin.cases hhead (fun j ↦ congrFun ht j) i)
      cases hb : w₁ 0 <;> rw [hb] at hx₁ <;> rw [hhead.symm.trans hb] at hx₂ <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hx₁ hx₂
      · refine hdisj.notMem_of_mem_left (a := x / ((1 - α) / 2)) ⟨?_, ?_⟩ ⟨?_, ?_⟩
        · exact (le_div_iff₀ hr).mpr (by nlinarith [hx₁.1])
        · exact (div_le_iff₀ hr).mpr (by nlinarith [hx₁.2])
        · exact (le_div_iff₀ hr).mpr (by nlinarith [hx₂.1])
        · exact (div_le_iff₀ hr).mpr (by nlinarith [hx₂.2])
      · refine hdisj.notMem_of_mem_left (a := (x - (1 + α) / 2) / ((1 - α) / 2))
          ⟨?_, ?_⟩ ⟨?_, ?_⟩
        · exact (le_div_iff₀ hr).mpr (by nlinarith [hx₁.1])
        · exact (div_le_iff₀ hr).mpr (by nlinarith [hx₁.2])
        · exact (le_div_iff₀ hr).mpr (by nlinarith [hx₂.1])
        · exact (div_le_iff₀ hr).mpr (by nlinarith [hx₂.2])
    · cases hb : w₁ 0 <;> rw [hb] at hx₁
      · rw [Bool.eq_true_of_not_eq_false fun c ↦ hhead (hb.trans c.symm)] at hx₂
        simp only [Bool.false_eq_true, ↓reduceIte] at hx₁ hx₂
        have hb1 := centralBranchLeft_add_le_one h0.le h1.le (Fin.tail w₁)
        have hb2 := centralBranchLeft_nonneg h0.le h1.le (Fin.tail w₂)
        nlinarith [hx₁.2, hx₂.1]
      · rw [Bool.eq_false_iff.mpr fun c ↦ hhead (hb.trans c.symm)] at hx₂
        simp only [Bool.false_eq_true, ↓reduceIte] at hx₁ hx₂
        have hb1 := centralBranchLeft_nonneg h0.le h1.le (Fin.tail w₁)
        have hb2 := centralBranchLeft_add_le_one h0.le h1.le (Fin.tail w₂)
        nlinarith [hx₁.1, hx₂.2]

private lemma centralGap_Icc_subset_branch_Icc {α : ℝ} (h1 : α ≤ 1)
    (n : ℕ) (w : Fin n → Bool) :
    Set.Icc (centralGapMidpoint α n w - centralGapRadius α n)
        (centralGapMidpoint α n w + centralGapRadius α n) ⊆
      Set.Icc (centralBranchLeft α n w) (centralBranchLeft α n w + ((1 - α) / 2) ^ n) := by
  obtain ⟨hl, hr⟩ := centralGapInterval_endpoints α n w
  intro x hx
  rw [hl, hr] at hx
  have hr_nn : 0 ≤ (1 - α) / 2 := by linarith
  have hpow_nn : 0 ≤ ((1 - α) / 2) ^ n := pow_nonneg hr_nn n
  have hpow_succ : ((1 - α) / 2) ^ (n + 1) = ((1 - α) / 2) * ((1 - α) / 2) ^ n := pow_succ' _ n
  refine ⟨?_, ?_⟩
  · nlinarith [hx.1]
  · nlinarith [hx.2]

private lemma closure_centralGapInterval_subset_Ioo {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (n : ℕ) (w : Fin n → Bool) :
    Set.Icc (centralGapMidpoint α n w - centralGapRadius α n)
        (centralGapMidpoint α n w + centralGapRadius α n) ⊆ Set.Ioo 0 1 := by
  obtain ⟨hl, hr⟩ := centralGapInterval_endpoints α n w
  intro x hx
  rw [hl, hr] at hx
  have hr_pos : 0 < (1 - α) / 2 := by linarith
  have hpow_pos : 0 < ((1 - α) / 2) ^ n := pow_pos hr_pos n
  have hpow_succ : 0 < ((1 - α) / 2) ^ (n + 1) := pow_pos hr_pos (n + 1)
  have h1le := centralBranchLeft_add_le_one h0.le h1.le w
  have h0le := centralBranchLeft_nonneg h0.le h1.le w
  refine ⟨by linarith [hx.1], ?_⟩
  nlinarith [hx.2]

private lemma centralCantorSet_left_map_mem {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {x : ℝ}
    (hx : x ∈ centralCantorSet α) :
    ((1 - α) / 2) * x ∈ centralCantorSet α := by
  refine mem_centralCantorSet_iff.mpr fun m ↦ ?_
  exact centralPreCantorSet_antitone h0 h1 (Nat.le_succ m)
    (Or.inl ⟨x, mem_centralCantorSet_iff.mp hx m, rfl⟩)

private lemma centralCantorSet_right_map_mem {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {x : ℝ}
    (hx : x ∈ centralCantorSet α) :
    (1 + α) / 2 + ((1 - α) / 2) * x ∈ centralCantorSet α := by
  refine mem_centralCantorSet_iff.mpr fun m ↦ ?_
  exact centralPreCantorSet_antitone h0 h1 (Nat.le_succ m)
    (Or.inr ⟨x, mem_centralCantorSet_iff.mp hx m, rfl⟩)

/-- Both endpoints of every branch interval of `centralPreCantorSet α n` belong to
`centralCantorSet α` for $0 \le \alpha \le 1$. -/
theorem centralBranchLeft_mem_centralCantorSet {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (n : ℕ) (w : Fin n → Bool) :
    centralBranchLeft α n w ∈ centralCantorSet α ∧
      centralBranchLeft α n w + ((1 - α) / 2) ^ n ∈ centralCantorSet α := by
  induction n with
  | zero =>
    rw [centralBranchLeft_zero, pow_zero, zero_add]
    exact ⟨zero_mem_centralCantorSet α, one_mem_centralCantorSet α⟩
  | succ n ih =>
    obtain ⟨hl, hr⟩ := ih (Fin.tail w)
    rw [centralBranchLeft_succ, pow_succ']
    cases hw : w 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨centralCantorSet_left_map_mem h0 h1 hl, ?_⟩
      simpa [mul_add] using centralCantorSet_left_map_mem h0 h1 hr
    · simp only [↓reduceIte]
      refine ⟨centralCantorSet_right_map_mem h0 h1 hl, ?_⟩
      simpa [add_assoc, mul_add] using centralCantorSet_right_map_mem h0 h1 hr

private lemma centralPreCantorSet_diff_succ {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    centralPreCantorSet α n \ centralPreCantorSet α (n + 1) =
      ⋃ w : Fin n → Bool, centralGapInterval α n w := by
  rw [centralPreCantorSet_eq_iUnion_Icc h1 n, centralPreCantorSet_eq_iUnion_Icc h1 (n + 1)]
  have hr_pos : 0 < (1 - α) / 2 := by linarith
  have hpow_succ : ((1 - α) / 2) ^ (n + 1) = ((1 - α) / 2) * ((1 - α) / 2) ^ n := pow_succ' _ n
  have hsum : ((1 - α) / 2) ^ n =
      ((1 - α) / 2) ^ (n + 1) + α * ((1 - α) / 2) ^ n + ((1 - α) / 2) ^ (n + 1) := by
    rw [hpow_succ]; ring
  ext x
  simp only [Set.mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨⟨w, hxw⟩, hnot⟩
    refine ⟨w, ?_⟩
    rw [centralGapInterval_def]
    obtain ⟨hl, hr⟩ := centralGapInterval_endpoints α n w
    rw [hl, hr]
    refine ⟨by_contra fun hle ↦ ?_, by_contra fun hge ↦ ?_⟩
    · have hs := centralBranchLeft_snoc α w false
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hs
      exact hnot ⟨Fin.snoc w false, by rw [hs]; exact ⟨hxw.1, not_lt.mp hle⟩⟩
    · have hs := centralBranchLeft_snoc α w true
      simp only [↓reduceIte] at hs
      refine hnot ⟨Fin.snoc w true, ?_⟩
      rw [hs]
      refine ⟨not_lt.mp hge, ?_⟩
      have heq : centralBranchLeft α n w + ((1 + α) / 2) * ((1 - α) / 2) ^ n +
          ((1 - α) / 2) ^ (n + 1) = centralBranchLeft α n w + ((1 - α) / 2) ^ n := by
        rw [hpow_succ]; ring
      linarith [hxw.2]
  · rintro ⟨w, hxw⟩
    have hmem_n := centralGap_Icc_subset_branch_Icc h1.le n w (Ioo_subset_Icc_self hxw)
    rw [centralGapInterval_def] at hxw
    obtain ⟨hl, hr⟩ := centralGapInterval_endpoints α n w
    rw [hl, hr] at hxw
    refine ⟨⟨w, hmem_n⟩, fun ⟨u, hxu⟩ ↦ ?_⟩
    have hinit : centralBranchLeft α (n + 1) u = centralBranchLeft α n (Fin.init u) +
        if u (Fin.last n) then ((1 + α) / 2) * ((1 - α) / 2) ^ n else 0 := by
      conv_lhs => rw [← Fin.snoc_init_self u]
      exact centralBranchLeft_snoc α (Fin.init u) (u (Fin.last n))
    have hxu_p : x ∈ Set.Icc (centralBranchLeft α n (Fin.init u))
        (centralBranchLeft α n (Fin.init u) + ((1 - α) / 2) ^ n) := by
      rw [hinit] at hxu
      cases hlast : u (Fin.last n) <;> rw [hlast] at hxu
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hxu
        have hle_pow : ((1 - α) / 2) ^ (n + 1) ≤ ((1 - α) / 2) ^ n := by
          rw [hpow_succ]
          exact mul_le_of_le_one_left (pow_nonneg hr_pos.le n) (by linarith)
        exact ⟨hxu.1, by linarith [hxu.2]⟩
      · simp only [↓reduceIte] at hxu
        have hpow_nn : 0 ≤ ((1 + α) / 2) * ((1 - α) / 2) ^ n :=
          mul_nonneg (by linarith) (pow_nonneg hr_pos.le n)
        have heq : centralBranchLeft α n (Fin.init u) +
            ((1 + α) / 2) * ((1 - α) / 2) ^ n + ((1 - α) / 2) ^ (n + 1) =
            centralBranchLeft α n (Fin.init u) + ((1 - α) / 2) ^ n := by
          rw [hpow_succ]; ring
        exact ⟨by linarith [hxu.1], by linarith [hxu.2]⟩
    have huw : Fin.init u = w := by_contra fun hne ↦
      (centralBranch_Icc_disjoint h0 h1 hne).notMem_of_mem_left hxu_p hmem_n
    rw [hinit, huw] at hxu
    cases hlast : u (Fin.last n) <;> rw [hlast] at hxu
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hxu
      linarith [hxw.1, hxu.2]
    · simp only [↓reduceIte] at hxu
      linarith [hxw.2, hxu.1]

/-- Every central gap interval is disjoint from `centralCantorSet α`. -/
lemma centralGapInterval_subset_compl_centralCantorSet {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (n : ℕ) (w : Fin n → Bool) :
    centralGapInterval α n w ⊆ (centralCantorSet α)ᶜ := fun x hx hmem ↦
  (centralPreCantorSet_diff_succ h0 h1 n ▸ mem_iUnion.mpr ⟨w, hx⟩ :
    x ∈ centralPreCantorSet α n \ centralPreCantorSet α (n + 1)).2
    (mem_centralCantorSet_iff.mp hmem (n + 1))

/-- Pairwise disjointness of all central gap intervals across levels and branches. -/
lemma pairwise_disjoint_centralGapInterval {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Pairwise fun p q : Σ n : ℕ, Fin n → Bool ↦
      Disjoint (centralGapInterval α p.1 p.2) (centralGapInterval α q.1 q.2) := by
  have hlt_disj : ∀ {n₁ n₂ : ℕ} {w₁ : Fin n₁ → Bool} {w₂ : Fin n₂ → Bool},
      n₁ < n₂ → Disjoint (centralGapInterval α n₁ w₁) (centralGapInterval α n₂ w₂) := by
    intro n₁ n₂ w₁ w₂ hlt
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact (centralPreCantorSet_diff_succ h0 h1 n₁ ▸ mem_iUnion.mpr ⟨w₁, hx₁⟩).2
      (centralPreCantorSet_antitone h0.le h1.le (Nat.succ_le_of_lt hlt)
        (centralPreCantorSet_diff_succ h0 h1 n₂ ▸ mem_iUnion.mpr ⟨w₂, hx₂⟩).1)
  rintro ⟨n₁, w₁⟩ ⟨n₂, w₂⟩ hne
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact hlt_disj hlt
  · exact (centralBranch_Icc_disjoint h0 h1 (fun h ↦ hne (Sigma.ext rfl (heq_of_eq h)))).mono
      (fun _ hx ↦ centralGap_Icc_subset_branch_Icc h1.le n₁ w₁ (Ioo_subset_Icc_self hx))
      (fun _ hx ↦ centralGap_Icc_subset_branch_Icc h1.le n₁ w₂ (Ioo_subset_Icc_self hx))
  · exact (hlt_disj hgt).symm

/-- Exact complement decomposition of $[0, 1] \setminus C_\alpha$ into open gap intervals. -/
theorem Icc_sub_centralCantorSet_eq_iUnion_centralGapInterval {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) :
    Set.Icc 0 1 \ centralCantorSet α =
      ⋃ (n : ℕ) (w : Fin n → Bool), centralGapInterval α n w := by
  classical
  ext x
  simp only [Set.mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨hx0, hxnot⟩
    rw [centralCantorSet_def, mem_iInter, not_forall] at hxnot
    have hm_spec : x ∉ centralPreCantorSet α (Nat.find hxnot) := Nat.find_spec hxnot
    have hm_pos : 0 < Nat.find hxnot := by_contra fun hm0 ↦
      hm_spec (Nat.eq_zero_of_not_pos hm0 ▸ by simpa [centralPreCantorSet_zero] using hx0)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hxn : x ∈ centralPreCantorSet α n :=
      by_contra fun hnot ↦ Nat.find_min hxnot (by omega) hnot
    rw [hn] at hm_spec
    have hx_diff : x ∈ centralPreCantorSet α n \ centralPreCantorSet α (n + 1) := ⟨hxn, hm_spec⟩
    rw [centralPreCantorSet_diff_succ h0 h1 n] at hx_diff
    exact ⟨n, mem_iUnion.mp hx_diff⟩
  · rintro ⟨n, w, hx⟩
    exact ⟨Ioo_subset_Icc_self (closure_centralGapInterval_subset_Ioo h0 h1 n w
      (Ioo_subset_Icc_self hx)), centralGapInterval_subset_compl_centralCantorSet h0 h1 n w hx⟩

/-- Predicate stating that $x$ is the left endpoint of a level-$n$ branch interval of
`centralPreCantorSet α n`. -/
def IsCentralLeftEndpoint (α : ℝ) (n : ℕ) (x : ℝ) : Prop :=
  ∃ w : Fin n → Bool, x = centralBranchLeft α n w

/-- Explicit unfolding equation for `PaperLib.MeasureTheory.IsCentralLeftEndpoint`. -/
lemma isCentralLeftEndpoint_def (α : ℝ) (n : ℕ) (x : ℝ) :
    IsCentralLeftEndpoint α n x = (∃ w : Fin n → Bool, x = centralBranchLeft α n w) := by rfl

/-- Characterization of `PaperLib.MeasureTheory.IsCentralLeftEndpoint`. -/
@[grind =]
lemma isCentralLeftEndpoint_iff {α : ℝ} {n : ℕ} {x : ℝ} :
    IsCentralLeftEndpoint α n x ↔ ∃ w : Fin n → Bool, x = centralBranchLeft α n w := Iff.rfl

/-- Predicate stating that $x$ is the right endpoint of a level-$n$ branch interval of
`centralPreCantorSet α n`. -/
def IsCentralRightEndpoint (α : ℝ) (n : ℕ) (x : ℝ) : Prop :=
  ∃ w : Fin n → Bool, x = centralBranchLeft α n w + ((1 - α) / 2) ^ n

/-- Explicit unfolding equation for `PaperLib.MeasureTheory.IsCentralRightEndpoint`. -/
lemma isCentralRightEndpoint_def (α : ℝ) (n : ℕ) (x : ℝ) :
    IsCentralRightEndpoint α n x =
      (∃ w : Fin n → Bool, x = centralBranchLeft α n w + ((1 - α) / 2) ^ n) := by rfl

/-- Characterization of `PaperLib.MeasureTheory.IsCentralRightEndpoint`. -/
@[grind =]
lemma isCentralRightEndpoint_iff {α : ℝ} {n : ℕ} {x : ℝ} :
    IsCentralRightEndpoint α n x ↔
      ∃ w : Fin n → Bool, x = centralBranchLeft α n w + ((1 - α) / 2) ^ n := Iff.rfl

/-- Every level-$n$ left endpoint belongs to `centralCantorSet α` for $0 \le \alpha \le 1$. -/
lemma isCentralLeftEndpoint_mem_centralCantorSet {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {n : ℕ} {x : ℝ} (hx : IsCentralLeftEndpoint α n x) :
    x ∈ centralCantorSet α := by
  obtain ⟨w, rfl⟩ := hx
  exact (centralBranchLeft_mem_centralCantorSet h0 h1 n w).1

/-- Every level-$n$ right endpoint belongs to `centralCantorSet α` for $0 \le \alpha \le 1$. -/
lemma isCentralRightEndpoint_mem_centralCantorSet {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {n : ℕ} {x : ℝ} (hx : IsCentralRightEndpoint α n x) :
    x ∈ centralCantorSet α := by
  obtain ⟨w, rfl⟩ := hx
  exact (centralBranchLeft_mem_centralCantorSet h0 h1 n w).2

/-- $0$ is a level-$0$ left branch endpoint. -/
lemma isCentralLeftEndpoint_zero (α : ℝ) : IsCentralLeftEndpoint α 0 0 :=
  ⟨fun _ ↦ false, by simp⟩

/-- $1$ is a level-$0$ right branch endpoint. -/
lemma isCentralRightEndpoint_zero (α : ℝ) : IsCentralRightEndpoint α 0 1 :=
  ⟨fun _ ↦ false, by simp⟩

/-- $\frac{1 + \alpha}{2}$ is a level-$1$ left branch endpoint. -/
lemma isCentralLeftEndpoint_one_add_div_two (α : ℝ) :
    IsCentralLeftEndpoint α 1 ((1 + α) / 2) :=
  ⟨fun _ ↦ true, by simp⟩

/-- Staying at the same left endpoint increases the branch level from $n$ to $n + 1$. -/
lemma IsCentralLeftEndpoint.succ {α : ℝ} {n : ℕ} {x : ℝ} (hx : IsCentralLeftEndpoint α n x) :
    IsCentralLeftEndpoint α (n + 1) x := by
  obtain ⟨w, rfl⟩ := hx
  refine ⟨Fin.snoc w false, ?_⟩
  rw [centralBranchLeft_snoc]
  simp

/-- Shifting a level-$n$ left endpoint right by $\frac{1+\alpha}{2}\bigl(\frac{1-\alpha}{2}\bigr)^n$
produces a level-$(n + 1)$ left endpoint. -/
lemma IsCentralLeftEndpoint.add_shift {α : ℝ} {n : ℕ} {x : ℝ}
    (hx : IsCentralLeftEndpoint α n x) :
    IsCentralLeftEndpoint α (n + 1) (x + ((1 + α) / 2) * ((1 - α) / 2) ^ n) := by
  obtain ⟨w, rfl⟩ := hx
  refine ⟨Fin.snoc w true, ?_⟩
  rw [centralBranchLeft_snoc]
  simp

/-- Staying at the same right endpoint increases the branch level from $n$ to $n + 1$. -/
lemma IsCentralRightEndpoint.succ {α : ℝ} {n : ℕ} {x : ℝ} (hx : IsCentralRightEndpoint α n x) :
    IsCentralRightEndpoint α (n + 1) x := by
  obtain ⟨w, rfl⟩ := hx
  refine ⟨Fin.snoc w true, ?_⟩
  rw [centralBranchLeft_snoc, pow_succ']
  simp only [↓reduceIte]
  ring

/-- Shifting a level-$n$ right endpoint left by $\frac{1+\alpha}{2}\bigl(\frac{1-\alpha}{2}\bigr)^n$
produces a level-$(n + 1)$ right endpoint. -/
lemma IsCentralRightEndpoint.sub_shift {α : ℝ} {n : ℕ} {x : ℝ}
    (hx : IsCentralRightEndpoint α n x) :
    IsCentralRightEndpoint α (n + 1) (x - ((1 + α) / 2) * ((1 - α) / 2) ^ n) := by
  obtain ⟨w, rfl⟩ := hx
  refine ⟨Fin.snoc w false, ?_⟩
  rw [centralBranchLeft_snoc, pow_succ']
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  ring

/-- Monotonicity of `PaperLib.MeasureTheory.IsCentralLeftEndpoint` in the level. -/
lemma IsCentralLeftEndpoint.mono {α : ℝ} {m n : ℕ} (hmn : m ≤ n) {x : ℝ}
    (hx : IsCentralLeftEndpoint α m x) : IsCentralLeftEndpoint α n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simpa using hx
  | succ k ih => exact (ih (Nat.le_add_right m k)).succ

/-- Monotonicity of `PaperLib.MeasureTheory.IsCentralRightEndpoint` in the level. -/
lemma IsCentralRightEndpoint.mono {α : ℝ} {m n : ℕ} (hmn : m ≤ n) {x : ℝ}
    (hx : IsCentralRightEndpoint α m x) : IsCentralRightEndpoint α n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simpa using hx
  | succ k ih => exact (ih (Nat.le_add_right m k)).succ

/-- $1 - \bigl(\frac{1-\alpha}{2}\bigr)^k$ is a level-$k$ left endpoint and lies in $C_\alpha$. -/
lemma isCentralLeftEndpoint_one_sub_pow (α : ℝ) (k : ℕ) :
    IsCentralLeftEndpoint α k (1 - ((1 - α) / 2) ^ k) := by
  refine ⟨fun _ ↦ true, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have htail : Fin.tail (fun _ : Fin (k + 1) ↦ true) = fun _ : Fin k ↦ true := rfl
    rw [centralBranchLeft_succ, htail, ← ih, pow_succ']
    simp only [↓reduceIte]
    ring

/-- For $0 \le \alpha \le 1$, $1 - \bigl(\frac{1-\alpha}{2}\bigr)^k \in C_\alpha$. -/
lemma one_sub_pow_mem_centralCantorSet {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (k : ℕ) :
    1 - ((1 - α) / 2) ^ k ∈ centralCantorSet α :=
  isCentralLeftEndpoint_mem_centralCantorSet h0 h1 (isCentralLeftEndpoint_one_sub_pow α k)

/-- For $0 \le \alpha \le 1$, $\frac{1+\alpha}{2} \in C_\alpha$. -/
lemma one_add_div_two_mem_centralCantorSet {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (1 + α) / 2 ∈ centralCantorSet α :=
  isCentralLeftEndpoint_mem_centralCantorSet h0 h1 (isCentralLeftEndpoint_one_add_div_two α)

/-- Gap extraction on any level-$k$ branch interval: if
$x \in I_{k, w_0}(\alpha) \setminus C_\alpha$, there exist $l \ge k$,
$w : \mathrm{Fin}\,l \to \mathrm{Bool}$, and endpoints $u, v \in I_{k, w_0}(\alpha)$
with $u < x < v$, $v - u = \alpha \bigl(\frac{1-\alpha}{2}\bigr)^l$, $(u, v) = G_{l, w}(\alpha)$,
$u$ a level-$(l + 1)$ right endpoint, and $v$ a level-$(l + 1)$ left endpoint. -/
theorem exists_gap_of_notMem_centralCantorSet_branch {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {k : ℕ} (w₀ : Fin k → Bool) {x : ℝ}
    (hx_Icc : x ∈ Set.Icc (centralBranchLeft α k w₀)
      (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k))
    (hx_not : x ∉ centralCantorSet α) :
    ∃ l ≥ k, ∃ w : Fin l → Bool, ∃ u v : ℝ,
      centralBranchLeft α k w₀ ≤ u ∧ u < x ∧ x < v ∧
      v ≤ centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k ∧
      u = centralGapMidpoint α l w - centralGapRadius α l ∧
      v = centralGapMidpoint α l w + centralGapRadius α l ∧
      v - u = α * ((1 - α) / 2) ^ l ∧
      IsCentralRightEndpoint α (l + 1) u ∧
      IsCentralLeftEndpoint α (l + 1) v := by
  have hx_unit : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(centralBranchLeft_nonneg h0.le h1.le w₀).trans hx_Icc.1,
      hx_Icc.2.trans (centralBranchLeft_add_le_one h0.le h1.le w₀)⟩
  have hx_gap : x ∈ ⋃ (n : ℕ) (w : Fin n → Bool), centralGapInterval α n w := by
    rw [← Icc_sub_centralCantorSet_eq_iUnion_centralGapInterval h0 h1]
    exact ⟨hx_unit, hx_not⟩
  obtain ⟨l, w, hxw⟩ := mem_iUnion₂.mp hx_gap
  have hlk : k ≤ l := by
    by_contra hlt
    have hkl : l + 1 ≤ k := Nat.lt_of_not_ge hlt
    have hmem_k : x ∈ centralPreCantorSet α k :=
      centralPreCantorSet_eq_iUnion_Icc h1 k ▸ mem_iUnion.mpr ⟨w₀, hx_Icc⟩
    have hmem_l1 : x ∈ centralPreCantorSet α (l + 1) :=
      centralPreCantorSet_antitone h0.le h1.le hkl hmem_k
    have hdiff : x ∈ centralPreCantorSet α l \ centralPreCantorSet α (l + 1) := by
      rw [centralPreCantorSet_diff_succ h0 h1 l]
      exact mem_iUnion.mpr ⟨w, hxw⟩
    exact hdiff.2 hmem_l1
  let I₀ := Set.Icc (centralBranchLeft α k w₀) (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k)
  let Il := Set.Icc (centralBranchLeft α l w) (centralBranchLeft α l w + ((1 - α) / 2) ^ l)
  have hx_Il : x ∈ Il :=
    centralGap_Icc_subset_branch_Icc h1.le l w (Ioo_subset_Icc_self hxw)
  have hIl_sub : Il ⊆ I₀ := by
    have hsub_pre : Il ⊆ centralPreCantorSet α k :=
      (centralPreCantorSet_eq_iUnion_Icc h1 l ▸ subset_iUnion (fun w' ↦
        Set.Icc (centralBranchLeft α l w') (centralBranchLeft α l w' + ((1 - α) / 2) ^ l)) w).trans
        (centralPreCantorSet_antitone h0.le h1.le hlk)
    rw [centralPreCantorSet_eq_iUnion_Icc h1 k] at hsub_pre
    let rest : Set ℝ := ⋃ w' ∈ (Finset.univ.erase w₀ : Finset (Fin k → Bool)),
      Set.Icc (centralBranchLeft α k w') (centralBranchLeft α k w' + ((1 - α) / 2) ^ k)
    have hcov : Il ⊆ I₀ ∪ rest := fun y hy ↦ by
      obtain ⟨w', hyw'⟩ := mem_iUnion.mp (hsub_pre hy)
      by_cases heq : w' = w₀
      · subst heq; exact Or.inl hyw'
      · exact Or.inr (mem_biUnion (Finset.mem_erase.mpr ⟨heq, Finset.mem_univ _⟩) hyw')
    have hdisj : Disjoint I₀ rest := by
      rw [Set.disjoint_left]
      intro y hy0 hyr
      obtain ⟨w', hw', hyw'⟩ := mem_iUnion₂.mp hyr
      exact (centralBranch_Icc_disjoint h0 h1 (Finset.mem_erase.mp hw').1.symm).notMem_of_mem_left
        hy0 hyw'
    intro y hy
    by_contra hy0
    have hyr : y ∈ rest := (hcov hy).resolve_left hy0
    obtain ⟨z, _, hz0, hzr⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc I₀ rest
      isClosed_Icc (isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc) hcov
      ⟨x, hx_Il, hx_Icc⟩ ⟨y, hy, hyr⟩
    exact hdisj.notMem_of_mem_left hz0 hzr
  obtain ⟨hl, hr⟩ := centralGapInterval_endpoints α l w
  let u := centralGapMidpoint α l w - centralGapRadius α l
  let v := centralGapMidpoint α l w + centralGapRadius α l
  have hr_pos : 0 < (1 - α) / 2 := by linarith
  have hu_mem : u ∈ Il := by
    dsimp only [u, Il]
    rw [hl]
    have hpow : ((1 - α) / 2) ^ (l + 1) ≤ ((1 - α) / 2) ^ l := by
      rw [pow_succ']
      exact mul_le_of_le_one_left (pow_nonneg hr_pos.le l) (by linarith)
    exact ⟨by linarith [pow_pos hr_pos (l + 1)], by linarith⟩
  have hv_mem : v ∈ Il := by
    dsimp only [v, Il]
    rw [hr]
    have hpow_succ : ((1 - α) / 2) ^ (l + 1) = ((1 - α) / 2) * ((1 - α) / 2) ^ l := pow_succ' _ l
    have hpow_nn : 0 ≤ ((1 + α) / 2) * ((1 - α) / 2) ^ l :=
      mul_nonneg (by linarith) (pow_nonneg hr_pos.le l)
    have hsum : ((1 + α) / 2) * ((1 - α) / 2) ^ l ≤ ((1 - α) / 2) ^ l :=
      mul_le_of_le_one_left (pow_nonneg hr_pos.le l) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hu_ep : IsCentralRightEndpoint α (l + 1) u := by
    refine ⟨Fin.snoc w false, ?_⟩
    rw [centralBranchLeft_snoc]
    simpa [Bool.false_eq_true, ↓reduceIte, add_zero] using hl
  have hv_ep : IsCentralLeftEndpoint α (l + 1) v := by
    refine ⟨Fin.snoc w true, ?_⟩
    rw [centralBranchLeft_snoc]
    simpa [↓reduceIte] using hr
  have hdiff : v - u = α * ((1 - α) / 2) ^ l := by
    dsimp only [u, v]
    rw [centralGapRadius_def]
    ring
  exact ⟨l, hlk, w, u, v, (hIl_sub hu_mem).1, hxw.1, hxw.2, (hIl_sub hv_mem).2,
    rfl, rfl, hdiff, hu_ep, hv_ep⟩

private lemma centralBranch_Icc_subset_or_disjoint {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (w₁ : Fin n₁ → Bool) (w₂ : Fin n₂ → Bool) :
    Set.Icc (centralBranchLeft α n₂ w₂) (centralBranchLeft α n₂ w₂ + ((1 - α) / 2) ^ n₂) ⊆
        Set.Icc (centralBranchLeft α n₁ w₁) (centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁) ∨
      Disjoint
        (Set.Icc (centralBranchLeft α n₂ w₂) (centralBranchLeft α n₂ w₂ + ((1 - α) / 2) ^ n₂))
        (Set.Icc (centralBranchLeft α n₁ w₁) (centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁)) := by
  let I₁ := Set.Icc (centralBranchLeft α n₁ w₁) (centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁)
  let I₂ := Set.Icc (centralBranchLeft α n₂ w₂) (centralBranchLeft α n₂ w₂ + ((1 - α) / 2) ^ n₂)
  have hsub_pre : I₂ ⊆ centralPreCantorSet α n₁ :=
    (centralPreCantorSet_eq_iUnion_Icc h1 n₂ ▸ subset_iUnion (fun w' ↦
      Set.Icc (centralBranchLeft α n₂ w')
        (centralBranchLeft α n₂ w' + ((1 - α) / 2) ^ n₂)) w₂).trans
      (centralPreCantorSet_antitone h0.le h1.le hn)
  rw [centralPreCantorSet_eq_iUnion_Icc h1 n₁] at hsub_pre
  let rest : Set ℝ := ⋃ w' ∈ (Finset.univ.erase w₁ : Finset (Fin n₁ → Bool)),
    Set.Icc (centralBranchLeft α n₁ w') (centralBranchLeft α n₁ w' + ((1 - α) / 2) ^ n₁)
  have hcov : I₂ ⊆ I₁ ∪ rest := fun y hy ↦ by
    obtain ⟨w', hyw'⟩ := mem_iUnion.mp (hsub_pre hy)
    by_cases heq : w' = w₁
    · subst heq; exact Or.inl hyw'
    · exact Or.inr (mem_biUnion (Finset.mem_erase.mpr ⟨heq, Finset.mem_univ _⟩) hyw')
  have hdisj : Disjoint I₁ rest := by
    rw [Set.disjoint_left]
    intro y hy1 hyr
    obtain ⟨w', hw', hyw'⟩ := mem_iUnion₂.mp hyr
    exact (centralBranch_Icc_disjoint h0 h1 (Finset.mem_erase.mp hw').1.symm).notMem_of_mem_left
      hy1 hyw'
  by_cases hne : (I₂ ∩ I₁).Nonempty
  · refine Or.inl fun y hy ↦ ?_
    by_contra hy1
    have hyr : y ∈ rest := (hcov hy).resolve_left hy1
    obtain ⟨z, _, hz1, hzr⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc I₁ rest
      isClosed_Icc (isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc) hcov hne ⟨y, hy, hyr⟩
    exact hdisj.notMem_of_mem_left hz1 hzr
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne))

private lemma centralGapInterval_ordered_sep_of_le {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (w₁ : Fin n₁ → Bool) (w₂ : Fin n₂ → Bool)
    (hru : centralGapMidpoint α n₁ w₁ + centralGapRadius α n₁ ≤
      centralGapMidpoint α n₂ w₂ - centralGapRadius α n₂) :
    ((1 - α) / (2 * α)) * min (2 * centralGapRadius α n₁) (2 * centralGapRadius α n₂) ≤
      (centralGapMidpoint α n₂ w₂ - centralGapRadius α n₂) -
        (centralGapMidpoint α n₁ w₁ + centralGapRadius α n₁) := by
  let l₁ := centralGapMidpoint α n₁ w₁ - centralGapRadius α n₁
  let r₁ := centralGapMidpoint α n₁ w₁ + centralGapRadius α n₁
  let u := centralGapMidpoint α n₂ w₂ - centralGapRadius α n₂
  obtain ⟨_, hr1⟩ := centralGapInterval_endpoints α n₁ w₁
  obtain ⟨hu2, _⟩ := centralGapInterval_endpoints α n₂ w₂
  have hscale1 : ((1 - α) / (2 * α)) * (2 * centralGapRadius α n₁) =
      ((1 - α) / 2) ^ (n₁ + 1) := by
    rw [centralGapRadius_def, pow_succ']; field_simp [h0.ne']
  have hscale2 : ((1 - α) / (2 * α)) * (2 * centralGapRadius α n₂) =
      ((1 - α) / 2) ^ (n₂ + 1) := by
    rw [centralGapRadius_def, pow_succ']; field_simp [h0.ne']
  have hfac_nn : 0 ≤ (1 - α) / (2 * α) := by positivity
  let I₁ := Set.Icc (centralBranchLeft α n₁ w₁) (centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁)
  let I₂ := Set.Icc (centralBranchLeft α n₂ w₂) (centralBranchLeft α n₂ w₂ + ((1 - α) / 2) ^ n₂)
  have hr1_mem : r₁ ∈ I₁ := centralGap_Icc_subset_branch_Icc h1.le n₁ w₁
    (right_mem_Icc.mpr (by linarith [centralGapRadius_pos h0 h1 n₁]))
  have hu_mem : u ∈ I₂ := centralGap_Icc_subset_branch_Icc h1.le n₂ w₂
    (left_mem_Icc.mpr (by linarith [centralGapRadius_pos h0 h1 n₂]))
  rcases centralBranch_Icc_subset_or_disjoint h0 h1 hle w₁ w₂ with hsub | hdisj
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · have hne : w₁ ≠ w₂ := fun heq ↦ by
        have : r₁ = u + 2 * centralGapRadius α n₁ := by dsimp [r₁, u]; rw [heq]; ring
        linarith [centralGapRadius_pos h0 h1 n₁]
      exact False.elim
        ((centralBranch_Icc_disjoint h0 h1 hne).notMem_of_mem_left (hsub hu_mem) hu_mem)
    · have hI2_pre : I₂ ⊆ centralPreCantorSet α (n₁ + 1) :=
        (centralPreCantorSet_eq_iUnion_Icc h1 n₂ ▸ subset_iUnion (fun w' ↦
          Set.Icc (centralBranchLeft α n₂ w')
            (centralBranchLeft α n₂ w' + ((1 - α) / 2) ^ n₂)) w₂).trans
          (centralPreCantorSet_antitone h0.le h1.le hlt)
      have ha2_mem : centralBranchLeft α n₂ w₂ ∈ I₂ :=
        left_mem_Icc.mpr (by linarith [pow_nonneg (by linarith : 0 ≤ (1 - α) / 2) n₂])
      have ha2_ge_r1 : r₁ ≤ centralBranchLeft α n₂ w₂ := by
        by_contra hlt_a2
        have ha2_lt_r1 : centralBranchLeft α n₂ w₂ < r₁ := not_le.mp hlt_a2
        have hl1_lt_a2 : l₁ < centralBranchLeft α n₂ w₂ := by
          by_contra hle_l1
          have hmid_mem : centralGapMidpoint α n₁ w₁ ∈ I₂ := by
            have hmid_lt_u : centralGapMidpoint α n₁ w₁ < u := by
              linarith [centralGapRadius_pos h0 h1 n₁, hru]
            exact ⟨(not_lt.mp hle_l1).trans (by linarith [centralGapRadius_pos h0 h1 n₁]),
              hmid_lt_u.le.trans hu_mem.2⟩
          have hmid_diff :
              centralGapMidpoint α n₁ w₁ ∈
                centralPreCantorSet α n₁ \ centralPreCantorSet α (n₁ + 1) := by
            rw [centralPreCantorSet_diff_succ h0 h1 n₁]
            exact mem_iUnion.mpr ⟨w₁, sub_lt_self _ (centralGapRadius_pos h0 h1 n₁),
              lt_add_of_pos_right _ (centralGapRadius_pos h0 h1 n₁)⟩
          exact hmid_diff.2 (hI2_pre hmid_mem)
        have ha2_diff :
            centralBranchLeft α n₂ w₂ ∈
              centralPreCantorSet α n₁ \ centralPreCantorSet α (n₁ + 1) := by
          rw [centralPreCantorSet_diff_succ h0 h1 n₁]
          exact mem_iUnion.mpr ⟨w₁, hl1_lt_a2, ha2_lt_r1⟩
        exact ha2_diff.2 (hI2_pre ha2_mem)
      calc ((1 - α) / (2 * α)) * min (2 * centralGapRadius α n₁) (2 * centralGapRadius α n₂)
          ≤ ((1 - α) / (2 * α)) * (2 * centralGapRadius α n₂) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hfac_nn
        _ = ((1 - α) / 2) ^ (n₂ + 1) := hscale2
        _ = u - centralBranchLeft α n₂ w₂ := by dsimp [u]; rw [hu2]; ring
        _ ≤ u - r₁ := by linarith
  · have hb1_le_a2 :
        centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁ ≤ centralBranchLeft α n₂ w₂ := by
      by_contra hgt
      have hlt_b1 : centralBranchLeft α n₂ w₂ < centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁ :=
        not_le.mp hgt
      rcases le_total (centralBranchLeft α n₁ w₁) (centralBranchLeft α n₂ w₂) with h12 | h21
      · exact hdisj.notMem_of_mem_left
          (left_mem_Icc.mpr (by linarith [pow_nonneg (by linarith : 0 ≤ (1 - α) / 2) n₂]))
          ⟨h12, hlt_b1.le⟩
      · exact hdisj.notMem_of_mem_left
          ⟨h21, hr1_mem.1.trans (hru.trans hu_mem.2)⟩
          (left_mem_Icc.mpr (by linarith [pow_nonneg (by linarith : 0 ≤ (1 - α) / 2) n₁]))
    have h1_diff : centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁ - r₁ =
        ((1 - α) / 2) ^ (n₁ + 1) := by
      dsimp [r₁]; rw [hr1, pow_succ']; ring
    calc ((1 - α) / (2 * α)) * min (2 * centralGapRadius α n₁) (2 * centralGapRadius α n₂)
        ≤ ((1 - α) / (2 * α)) * (2 * centralGapRadius α n₁) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hfac_nn
      _ = ((1 - α) / 2) ^ (n₁ + 1) := hscale1
      _ = centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁ - r₁ := h1_diff.symm
      _ ≤ u - r₁ := by linarith [hu_mem.1]

/-- Gap characterization and pairwise gap-separation on any branch restriction
$K = C_\alpha \cap I_{k, w_0}(\alpha)$ ($0 < \alpha < 1$):
$\inf K$ and $\sup K$ equal the branch endpoints, and any bounded gaps $(u, v)$ and $(l, r)$ of $K$
with $r \le u$ satisfy $\frac{1 - \alpha}{2\alpha} \min(r - l, v - u) \le u - r$. -/
theorem centralCantorSet_inter_branch_gap_sep {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {k : ℕ} (w₀ : Fin k → Bool) :
    let K := centralCantorSet α ∩
      Set.Icc (centralBranchLeft α k w₀) (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k)
    sInf K = centralBranchLeft α k w₀ ∧
      sSup K = centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k ∧
      (∀ u v : ℝ, u < v → u ∈ K → v ∈ K → Disjoint (Set.Ioo u v) K →
        ((1 - α) / (2 * α)) * (v - u) ≤ u - sInf K ∧
        ((1 - α) / (2 * α)) * (v - u) ≤ sSup K - v) ∧
      (∀ l r u v : ℝ, l < r → l ∈ K → r ∈ K → Disjoint (Set.Ioo l r) K →
        u < v → u ∈ K → v ∈ K → Disjoint (Set.Ioo u v) K → r ≤ u →
        ((1 - α) / (2 * α)) * min (r - l) (v - u) ≤ u - r) := by
  intro K
  have hr_nn : 0 ≤ (1 - α) / 2 := by linarith
  have hle_k : centralBranchLeft α k w₀ ≤ centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k :=
    by linarith [pow_nonneg hr_nn k]
  have ha_mem : centralBranchLeft α k w₀ ∈ K :=
    ⟨(centralBranchLeft_mem_centralCantorSet h0.le h1.le k w₀).1, left_mem_Icc.mpr hle_k⟩
  have hb_mem : centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k ∈ K :=
    ⟨(centralBranchLeft_mem_centralCantorSet h0.le h1.le k w₀).2, right_mem_Icc.mpr hle_k⟩
  have hsInf : sInf K = centralBranchLeft α k w₀ :=
    le_antisymm (csInf_le ⟨_, fun _ hx ↦ hx.2.1⟩ ha_mem) (le_csInf ⟨_, ha_mem⟩ fun _ hx ↦ hx.2.1)
  have hsSup : sSup K = centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k :=
    le_antisymm (csSup_le ⟨_, ha_mem⟩ fun _ hx ↦ hx.2.2) (le_csSup ⟨_, fun _ hx ↦ hx.2.2⟩ hb_mem)
  have hgap_eq : ∀ u v : ℝ, u < v → u ∈ K → v ∈ K → Disjoint (Set.Ioo u v) K →
      ∃ l ≥ k, ∃ w : Fin l → Bool,
        u = centralGapMidpoint α l w - centralGapRadius α l ∧
        v = centralGapMidpoint α l w + centralGapRadius α l := by
    intro u v huv hu hv hdisj
    let m := (u + v) / 2
    have hm_Ioo : m ∈ Set.Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_Icc : m ∈ Set.Icc (centralBranchLeft α k w₀)
        (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k) :=
      ⟨hu.2.1.trans hm_Ioo.1.le, hm_Ioo.2.le.trans hv.2.2⟩
    have hm_not : m ∉ centralCantorSet α := fun hm_c ↦
      hdisj.notMem_of_mem_left hm_Ioo ⟨hm_c, hm_Icc⟩
    obtain ⟨l, hlk, w, u', v', hu'_ge, hu'_lt, hlt_v', hv'_le, rfl, rfl, _, hu'_ep, hv'_ep⟩ :=
      exists_gap_of_notMem_centralCantorSet_branch h0 h1 w₀ hm_Icc hm_not
    have hu'_K : centralGapMidpoint α l w - centralGapRadius α l ∈ K :=
      ⟨isCentralRightEndpoint_mem_centralCantorSet h0.le h1.le hu'_ep, hu'_ge,
        (hu'_lt.trans hlt_v').le.trans hv'_le⟩
    have hv'_K : centralGapMidpoint α l w + centralGapRadius α l ∈ K :=
      ⟨isCentralLeftEndpoint_mem_centralCantorSet h0.le h1.le hv'_ep,
        hu'_ge.trans (hu'_lt.trans hlt_v').le, hv'_le⟩
    have hu_eq : u = centralGapMidpoint α l w - centralGapRadius α l := by
      refine le_antisymm ?_ ?_
      · by_contra hgt
        exact (centralGapInterval_subset_compl_centralCantorSet h0 h1 l w
          ⟨not_le.mp hgt, hm_Ioo.1.trans hlt_v'⟩) hu.1
      · by_contra hlt
        exact hdisj.notMem_of_mem_left ⟨not_le.mp hlt, hu'_lt.trans hm_Ioo.2⟩ hu'_K
    have hv_eq : v = centralGapMidpoint α l w + centralGapRadius α l := by
      refine le_antisymm ?_ ?_
      · by_contra hgt
        exact hdisj.notMem_of_mem_left ⟨hm_Ioo.1.trans hlt_v', not_le.mp hgt⟩ hv'_K
      · by_contra hlt
        exact (centralGapInterval_subset_compl_centralCantorSet h0 h1 l w
          ⟨hu'_lt.trans hm_Ioo.2, not_le.mp hlt⟩) hv.1
    exact ⟨l, hlk, w, hu_eq, hv_eq⟩
  refine ⟨hsInf, hsSup, ?_, ?_⟩
  · intro u v huv hu hv hdisj
    obtain ⟨l, hlk, w, rfl, rfl⟩ := hgap_eq u v huv hu hv hdisj
    rw [hsInf, hsSup]
    obtain ⟨hl_ep, hr_ep⟩ := centralGapInterval_endpoints α l w
    have hIl_sub : Set.Icc (centralBranchLeft α l w) (centralBranchLeft α l w + ((1 - α) / 2) ^ l) ⊆
        Set.Icc (centralBranchLeft α k w₀) (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k) := by
      refine (centralBranch_Icc_subset_or_disjoint h0 h1 hlk w₀ w).elim id fun hdj ↦
        False.elim (hdj.notMem_of_mem_left ?_ hu.2)
      exact centralGap_Icc_subset_branch_Icc h1.le l w
        (left_mem_Icc.mpr (by linarith [centralGapRadius_pos h0 h1 l]))
    have ha_le : centralBranchLeft α k w₀ ≤ centralBranchLeft α l w :=
      (hIl_sub (left_mem_Icc.mpr (by linarith [pow_nonneg hr_nn l]))).1
    have hb_le : centralBranchLeft α l w + ((1 - α) / 2) ^ l ≤
        centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k :=
      (hIl_sub (right_mem_Icc.mpr (by linarith [pow_nonneg hr_nn l]))).2
    have hlen : ((1 - α) / (2 * α)) *
        ((centralGapMidpoint α l w + centralGapRadius α l) -
          (centralGapMidpoint α l w - centralGapRadius α l)) = ((1 - α) / 2) ^ (l + 1) := by
      have h2r : (centralGapMidpoint α l w + centralGapRadius α l) -
          (centralGapMidpoint α l w - centralGapRadius α l) = α * ((1 - α) / 2) ^ l := by
        rw [centralGapRadius_def]; ring
      rw [h2r, pow_succ']
      field_simp [h0.ne']
    rw [hlen]
    refine ⟨by linarith [hl_ep], ?_⟩
    have heq : centralBranchLeft α l w + ((1 - α) / 2) ^ l -
        (centralBranchLeft α l w + ((1 + α) / 2) * ((1 - α) / 2) ^ l) =
        ((1 - α) / 2) ^ (l + 1) := by
      rw [pow_succ']; ring
    linarith [hr_ep]
  · intro l r u v hlr hl hr hdj1 huv hu hv hdj2 hru
    obtain ⟨n₁, _, w₁, rfl, rfl⟩ := hgap_eq l r hlr hl hr hdj1
    obtain ⟨n₂, _, w₂, rfl, rfl⟩ := hgap_eq u v huv hu hv hdj2
    have hdiff1 : (centralGapMidpoint α n₁ w₁ + centralGapRadius α n₁) -
        (centralGapMidpoint α n₁ w₁ - centralGapRadius α n₁) = 2 * centralGapRadius α n₁ := by ring
    have hdiff2 : (centralGapMidpoint α n₂ w₂ + centralGapRadius α n₂) -
        (centralGapMidpoint α n₂ w₂ - centralGapRadius α n₂) = 2 * centralGapRadius α n₂ := by ring
    rw [hdiff1, hdiff2]
    rcases le_total n₁ n₂ with hle | hle
    · exact centralGapInterval_ordered_sep_of_le h0 h1 hle w₁ w₂ hru
    · let l₁ := centralGapMidpoint α n₁ w₁ - centralGapRadius α n₁
      let r₁ := centralGapMidpoint α n₁ w₁ + centralGapRadius α n₁
      let u' := centralGapMidpoint α n₂ w₂ - centralGapRadius α n₂
      let v' := centralGapMidpoint α n₂ w₂ + centralGapRadius α n₂
      obtain ⟨_, hr1⟩ := centralGapInterval_endpoints α n₁ w₁
      obtain ⟨hu2, hv2⟩ := centralGapInterval_endpoints α n₂ w₂
      have hscale1 : ((1 - α) / (2 * α)) * (2 * centralGapRadius α n₁) =
          ((1 - α) / 2) ^ (n₁ + 1) := by
        rw [centralGapRadius_def, pow_succ']; field_simp [h0.ne']
      have hscale2 : ((1 - α) / (2 * α)) * (2 * centralGapRadius α n₂) =
          ((1 - α) / 2) ^ (n₂ + 1) := by
        rw [centralGapRadius_def, pow_succ']; field_simp [h0.ne']
      have hfac_nn : 0 ≤ (1 - α) / (2 * α) := by positivity
      let I₁ := Set.Icc (centralBranchLeft α n₁ w₁) (centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁)
      let I₂ := Set.Icc (centralBranchLeft α n₂ w₂) (centralBranchLeft α n₂ w₂ + ((1 - α) / 2) ^ n₂)
      have hr1_mem : r₁ ∈ I₁ := centralGap_Icc_subset_branch_Icc h1.le n₁ w₁
        (right_mem_Icc.mpr (by linarith [centralGapRadius_pos h0 h1 n₁]))
      have hu_mem : u' ∈ I₂ := centralGap_Icc_subset_branch_Icc h1.le n₂ w₂
        (left_mem_Icc.mpr (by linarith [centralGapRadius_pos h0 h1 n₂]))
      rcases centralBranch_Icc_subset_or_disjoint h0 h1 hle w₂ w₁ with hsub | hdisj
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · have hne : w₁ ≠ w₂ := fun heq ↦ by
            have : r₁ = u' + 2 * centralGapRadius α n₂ := by dsimp [r₁, u']; rw [heq]; ring
            linarith [centralGapRadius_pos h0 h1 n₂]
          exact False.elim ((centralBranch_Icc_disjoint h0 h1 hne).notMem_of_mem_left
            hr1_mem (hsub hr1_mem))
        · have hI1_pre : I₁ ⊆ centralPreCantorSet α (n₂ + 1) :=
            (centralPreCantorSet_eq_iUnion_Icc h1 n₁ ▸ subset_iUnion (fun w' ↦
              Set.Icc (centralBranchLeft α n₁ w')
                (centralBranchLeft α n₁ w' + ((1 - α) / 2) ^ n₁)) w₁).trans
              (centralPreCantorSet_antitone h0.le h1.le hlt)
          have hb1_mem : centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁ ∈ I₁ :=
            right_mem_Icc.mpr (by linarith [pow_nonneg (by linarith : 0 ≤ (1 - α) / 2) n₁])
          have hb1_le_u : centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁ ≤ u' := by
            by_contra hlt_b1
            have hu_lt_b1 : u' < centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁ := not_le.mp hlt_b1
            have hb1_lt_v : centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁ < v' := by
              by_contra hle_v
              have hmid_mem : centralGapMidpoint α n₂ w₂ ∈ I₁ := by
                have hr1_lt_mid : r₁ < centralGapMidpoint α n₂ w₂ := by
                  linarith [centralGapRadius_pos h0 h1 n₂, hru]
                exact ⟨hr1_mem.1.trans hr1_lt_mid.le,
                  (by linarith [centralGapRadius_pos h0 h1 n₂] :
                    centralGapMidpoint α n₂ w₂ ≤ v').trans (not_lt.mp hle_v)⟩
              have hmid_diff :
                  centralGapMidpoint α n₂ w₂ ∈
                    centralPreCantorSet α n₂ \ centralPreCantorSet α (n₂ + 1) := by
                rw [centralPreCantorSet_diff_succ h0 h1 n₂]
                exact mem_iUnion.mpr ⟨w₂, sub_lt_self _ (centralGapRadius_pos h0 h1 n₂),
                  lt_add_of_pos_right _ (centralGapRadius_pos h0 h1 n₂)⟩
              exact hmid_diff.2 (hI1_pre hmid_mem)
            have hb1_diff :
                centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁ ∈
                  centralPreCantorSet α n₂ \ centralPreCantorSet α (n₂ + 1) := by
              rw [centralPreCantorSet_diff_succ h0 h1 n₂]
              exact mem_iUnion.mpr ⟨w₂, hu_lt_b1, hb1_lt_v⟩
            exact hb1_diff.2 (hI1_pre hb1_mem)
          have h1_diff : centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁ - r₁ =
              ((1 - α) / 2) ^ (n₁ + 1) := by
            dsimp [r₁]; rw [hr1, pow_succ']; ring
          calc ((1 - α) / (2 * α)) * min (2 * centralGapRadius α n₁) (2 * centralGapRadius α n₂)
              ≤ ((1 - α) / (2 * α)) * (2 * centralGapRadius α n₁) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) hfac_nn
            _ = ((1 - α) / 2) ^ (n₁ + 1) := hscale1
            _ = centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁ - r₁ := h1_diff.symm
            _ ≤ u' - r₁ := by linarith
      · have hb1_le_a2 :
            centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁ ≤ centralBranchLeft α n₂ w₂ := by
          by_contra hgt
          have hlt_b1 :
              centralBranchLeft α n₂ w₂ < centralBranchLeft α n₁ w₁ + ((1 - α) / 2) ^ n₁ :=
            not_le.mp hgt
          rcases le_total (centralBranchLeft α n₁ w₁) (centralBranchLeft α n₂ w₂) with h12 | h21
          · exact hdisj.notMem_of_mem_right
              (left_mem_Icc.mpr (by linarith [pow_nonneg (by linarith : 0 ≤ (1 - α) / 2) n₂]))
              ⟨h12, hlt_b1.le⟩
          · exact hdisj.notMem_of_mem_right
              ⟨h21, hr1_mem.1.trans (hru.trans hu_mem.2)⟩
              (left_mem_Icc.mpr (by linarith [pow_nonneg (by linarith : 0 ≤ (1 - α) / 2) n₁]))
        calc ((1 - α) / (2 * α)) * min (2 * centralGapRadius α n₁) (2 * centralGapRadius α n₂)
            ≤ ((1 - α) / (2 * α)) * (2 * centralGapRadius α n₂) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hfac_nn
          _ = ((1 - α) / 2) ^ (n₂ + 1) := hscale2
          _ = u' - centralBranchLeft α n₂ w₂ := by dsimp [u']; rw [hu2]; ring
          _ ≤ u' - r₁ := by linarith [hr1_mem.2]

end BranchIntervalsAndGaps

end PaperLib.MeasureTheory
