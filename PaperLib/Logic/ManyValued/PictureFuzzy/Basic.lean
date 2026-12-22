module

public import PaperLib.Logic.ManyValued.IntuitionisticFuzzy.Basic

/-!
# Picture Fuzzy Sets, Lattice Operations, Level Cuts, and Embeddings

This module develops the foundational theory of Cuong–Kreinovich picture fuzzy sets (PFSs) over
an arbitrary universe `U`:

1. **Carriers and basic bounds** (`PictureFuzzy.PFS`): triple-valued membership functions assigning
   positive `pos : U → ℝ`, neutral `neu : U → ℝ`, and negative `neg : U → ℝ` grades satisfying
   `0 ≤ pos u`, `0 ≤ neu u`, `0 ≤ neg u`, and `pos u + neu u + neg u ≤ 1`, together with the
   refusal grade `PFS.refusal` and the pointwise inclusion partial order `PFS.instPartialOrder`.
2. **Set-theoretic operations** (`PFS.union`, `PFS.inter`, `PFS.iInter`): Cuong–Kreinovich binary
   union and intersection as well as arbitrary nonempty intersections, preserving the unit-simplex
   sum bound `pos + neu + neg ≤ 1`.
3. **`(r, s, t)`-cut sets** (`PFS.cutSet`): Dogra–Pal superlevel/sublevel cut sets
   `{u : U | r ≤ Q.pos u ∧ s ≤ Q.neu u ∧ Q.neg u ≤ t}`, parameter monotonicity, slice
   inclusion bounds, order monotonicity, intersection preservation, and universal-cut identity.
4. **Canonical embeddings and witnesses** (`PFS.ofAIFS`, `PFS.ofFuzzy`, `PFS.instNontrivial`):
   order-preserving embeddings of Atanassov intuitionistic fuzzy sets and Zadeh fuzzy sets into
   `PFS U`.

## Main declarations

- `PictureFuzzy.PFS`, `PictureFuzzy.PFS.pos_le_one`, `PictureFuzzy.PFS.neu_le_one`,
  `PictureFuzzy.PFS.neg_le_one`, `PictureFuzzy.PFS.pos_mem_Icc`, `PictureFuzzy.PFS.neu_mem_Icc`,
  `PictureFuzzy.PFS.neg_mem_Icc`.
- `PictureFuzzy.PFS.refusal`, `PictureFuzzy.PFS.refusal_nonneg`, `PictureFuzzy.PFS.refusal_le_one`,
  `PictureFuzzy.PFS.pos_add_neu_add_neg_add_refusal`.
- `PictureFuzzy.PFS.instPartialOrder`, `PictureFuzzy.PFS.le_iff`, `PictureFuzzy.PFS.union`,
  `PictureFuzzy.PFS.inter`, `PictureFuzzy.PFS.iInter`.
- `PictureFuzzy.PFS.cutSet`, `PictureFuzzy.PFS.cutSet_mono_params`,
  `PictureFuzzy.PFS.cutSet_slice_bounds`, `PictureFuzzy.PFS.cutSet_mono`,
  `PictureFuzzy.PFS.cutSet_inter`, `PictureFuzzy.PFS.cutSet_union_of_neu_nonpos`,
  `PictureFuzzy.PFS.cutSet_iInter`, `PictureFuzzy.PFS.cutSet_zero_zero_one`.
- `PictureFuzzy.PFS.ofAIFS`, `PictureFuzzy.PFS.ofFuzzy`, `PictureFuzzy.PFS.instInhabited`,
  `PictureFuzzy.PFS.instNontrivial`, `PictureFuzzy.PFS.exists_strict_pos_neu_neg`.

## References

* Taiwo O. Sangodapo, *Picture Fuzzy Multigroups*, arXiv:2607.06580 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace PictureFuzzy

/-- A Cuong–Kreinovich picture fuzzy set (PFS) over a universe `U`, assigning positive `pos`,
neutral `neu`, and negative `neg` membership grades in `[0, 1]` with `pos u + neu u + neg u ≤ 1`
at every point `u : U`. -/
@[ext]
structure PFS (U : Type*) where
  /-- The positive membership grade function `σ : U → ℝ`. -/
  pos : U → ℝ
  /-- The neutral membership grade function `τ : U → ℝ`. -/
  neu : U → ℝ
  /-- The negative membership grade function `γ : U → ℝ`. -/
  neg : U → ℝ
  /-- Every positive membership grade is nonnegative. -/
  pos_nonneg : ∀ u, 0 ≤ pos u
  /-- Every neutral membership grade is nonnegative. -/
  neu_nonneg : ∀ u, 0 ≤ neu u
  /-- Every negative membership grade is nonnegative. -/
  neg_nonneg : ∀ u, 0 ≤ neg u
  /-- The sum of positive, neutral, and negative membership grades is at most `1` everywhere. -/
  pos_add_neu_add_neg_le_one : ∀ u, pos u + neu u + neg u ≤ 1

namespace PFS

variable {U : Type*}

/-- Every positive membership grade of a PFS is at most `1`. -/
theorem pos_le_one (Q : PFS U) (u : U) : Q.pos u ≤ 1 := by
  linarith [Q.neu_nonneg u, Q.neg_nonneg u, Q.pos_add_neu_add_neg_le_one u]

/-- Every neutral membership grade of a PFS is at most `1`. -/
theorem neu_le_one (Q : PFS U) (u : U) : Q.neu u ≤ 1 := by
  linarith [Q.pos_nonneg u, Q.neg_nonneg u, Q.pos_add_neu_add_neg_le_one u]

/-- Every negative membership grade of a PFS is at most `1`. -/
theorem neg_le_one (Q : PFS U) (u : U) : Q.neg u ≤ 1 := by
  linarith [Q.pos_nonneg u, Q.neu_nonneg u, Q.pos_add_neu_add_neg_le_one u]

/-- Every positive membership grade of a PFS lies in `[0, 1]`. -/
theorem pos_mem_Icc (Q : PFS U) (u : U) : Q.pos u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Q.pos_nonneg u, Q.pos_le_one u⟩

/-- Every neutral membership grade of a PFS lies in `[0, 1]`. -/
theorem neu_mem_Icc (Q : PFS U) (u : U) : Q.neu u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Q.neu_nonneg u, Q.neu_le_one u⟩

/-- Every negative membership grade of a PFS lies in `[0, 1]`. -/
theorem neg_mem_Icc (Q : PFS U) (u : U) : Q.neg u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Q.neg_nonneg u, Q.neg_le_one u⟩

/-- The refusal membership degree `1 - (Q.pos u + Q.neu u + Q.neg u)` of a PFS `Q` at `u : U`. -/
def refusal (Q : PFS U) (u : U) : ℝ :=
  1 - (Q.pos u + Q.neu u + Q.neg u)

/-- Definitional unfolding of `PFS.refusal`. -/
lemma refusal_def (Q : PFS U) (u : U) :
    Q.refusal u = 1 - (Q.pos u + Q.neu u + Q.neg u) := rfl

/-- Pointwise evaluation of `PFS.refusal`. -/
@[simp, grind =] lemma refusal_apply (Q : PFS U) (u : U) :
    Q.refusal u = 1 - (Q.pos u + Q.neu u + Q.neg u) := rfl

/-- The refusal degree of a PFS is nonnegative at every point. -/
theorem refusal_nonneg (Q : PFS U) (u : U) : 0 ≤ Q.refusal u := by
  rw [refusal_apply]
  linarith [Q.pos_add_neu_add_neg_le_one u]

/-- The refusal degree of a PFS is at most `1` at every point. -/
theorem refusal_le_one (Q : PFS U) (u : U) : Q.refusal u ≤ 1 := by
  rw [refusal_apply]
  linarith [Q.pos_nonneg u, Q.neu_nonneg u, Q.neg_nonneg u]

/-- Positive, neutral, negative, and refusal membership grades sum to `1` at every point. -/
theorem pos_add_neu_add_neg_add_refusal (Q : PFS U) (u : U) :
    Q.pos u + Q.neu u + Q.neg u + Q.refusal u = 1 := by
  rw [refusal_apply]
  ring

/-- The Cuong–Kreinovich pointwise inclusion partial order on `PFS U`: `Q ≤ R` iff
`Q.pos u ≤ R.pos u`, `Q.neu u ≤ R.neu u`, and `R.neg u ≤ Q.neg u` for all `u : U`. -/
instance instPartialOrder : PartialOrder (PFS U) where
  le Q R := ∀ u, Q.pos u ≤ R.pos u ∧ Q.neu u ≤ R.neu u ∧ R.neg u ≤ Q.neg u
  le_refl _ _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ hQR hRS u :=
    ⟨(hQR u).1.trans (hRS u).1, (hQR u).2.1.trans (hRS u).2.1, (hRS u).2.2.trans (hQR u).2.2⟩
  le_antisymm _ _ hQR hRQ := by
    ext u
    · exact le_antisymm (hQR u).1 (hRQ u).1
    · exact le_antisymm (hQR u).2.1 (hRQ u).2.1
    · exact le_antisymm (hRQ u).2.2 (hQR u).2.2

/-- Pointwise characterization of inclusion `Q ≤ R` on `PFS U`. -/
@[simp, grind =] lemma le_iff {Q R : PFS U} :
    Q ≤ R ↔ ∀ u, Q.pos u ≤ R.pos u ∧ Q.neu u ≤ R.neu u ∧ R.neg u ≤ Q.neg u := Iff.rfl

/-- Cuong–Kreinovich binary union `Q ∪ R` with grades `(max σ_Q σ_R, min τ_Q τ_R, min γ_Q γ_R)`. -/
def union (Q R : PFS U) : PFS U where
  pos u := Q.pos u ⊔ R.pos u
  neu u := Q.neu u ⊓ R.neu u
  neg u := Q.neg u ⊓ R.neg u
  pos_nonneg u := le_sup_of_le_left (Q.pos_nonneg u)
  neu_nonneg u := le_inf (Q.neu_nonneg u) (R.neu_nonneg u)
  neg_nonneg u := le_inf (Q.neg_nonneg u) (R.neg_nonneg u)
  pos_add_neu_add_neg_le_one u := by
    rcases le_total (Q.pos u) (R.pos u) with h | h
    · rw [sup_eq_right.mpr h]
      linarith [inf_le_right (a := Q.neu u) (b := R.neu u),
        inf_le_right (a := Q.neg u) (b := R.neg u), R.pos_add_neu_add_neg_le_one u]
    · rw [sup_eq_left.mpr h]
      linarith [inf_le_left (a := Q.neu u) (b := R.neu u),
        inf_le_left (a := Q.neg u) (b := R.neg u), Q.pos_add_neu_add_neg_le_one u]

/-- Positive membership grade of `Q.union R`. -/
@[simp, grind =] lemma pos_union (Q R : PFS U) (u : U) :
    (Q.union R).pos u = Q.pos u ⊔ R.pos u := rfl

/-- Neutral membership grade of `Q.union R`. -/
@[simp, grind =] lemma neu_union (Q R : PFS U) (u : U) :
    (Q.union R).neu u = Q.neu u ⊓ R.neu u := rfl

/-- Negative membership grade of `Q.union R`. -/
@[simp, grind =] lemma neg_union (Q R : PFS U) (u : U) :
    (Q.union R).neg u = Q.neg u ⊓ R.neg u := rfl

/-- Commutativity of `PFS.union`. -/
theorem union_comm (Q R : PFS U) : Q.union R = R.union Q := by
  ext u <;> simp [sup_comm, inf_comm]

/-- Associativity of `PFS.union`. -/
theorem union_assoc (P Q R : PFS U) : (P.union Q).union R = P.union (Q.union R) := by
  ext u <;> simp [sup_assoc, inf_assoc]

/-- Idempotence of `PFS.union`. -/
@[simp] theorem union_self (Q : PFS U) : Q.union Q = Q := by
  ext u <;> simp

/-- Cuong–Kreinovich binary intersection `Q ∩ R` with grades
`(min σ_Q σ_R, min τ_Q τ_R, max γ_Q γ_R)`. -/
def inter (Q R : PFS U) : PFS U where
  pos u := Q.pos u ⊓ R.pos u
  neu u := Q.neu u ⊓ R.neu u
  neg u := Q.neg u ⊔ R.neg u
  pos_nonneg u := le_inf (Q.pos_nonneg u) (R.pos_nonneg u)
  neu_nonneg u := le_inf (Q.neu_nonneg u) (R.neu_nonneg u)
  neg_nonneg u := le_sup_of_le_left (Q.neg_nonneg u)
  pos_add_neu_add_neg_le_one u := by
    rcases le_total (Q.neg u) (R.neg u) with h | h
    · rw [sup_eq_right.mpr h]
      linarith [inf_le_right (a := Q.pos u) (b := R.pos u),
        inf_le_right (a := Q.neu u) (b := R.neu u), R.pos_add_neu_add_neg_le_one u]
    · rw [sup_eq_left.mpr h]
      linarith [inf_le_left (a := Q.pos u) (b := R.pos u),
        inf_le_left (a := Q.neu u) (b := R.neu u), Q.pos_add_neu_add_neg_le_one u]

/-- Positive membership grade of `Q.inter R`. -/
@[simp, grind =] lemma pos_inter (Q R : PFS U) (u : U) :
    (Q.inter R).pos u = Q.pos u ⊓ R.pos u := rfl

/-- Neutral membership grade of `Q.inter R`. -/
@[simp, grind =] lemma neu_inter (Q R : PFS U) (u : U) :
    (Q.inter R).neu u = Q.neu u ⊓ R.neu u := rfl

/-- Negative membership grade of `Q.inter R`. -/
@[simp, grind =] lemma neg_inter (Q R : PFS U) (u : U) :
    (Q.inter R).neg u = Q.neg u ⊔ R.neg u := rfl

/-- Commutativity of `PFS.inter`. -/
theorem inter_comm (Q R : PFS U) : Q.inter R = R.inter Q := by
  ext u <;> simp [inf_comm, sup_comm]

/-- Associativity of `PFS.inter`. -/
theorem inter_assoc (P Q R : PFS U) : (P.inter Q).inter R = P.inter (Q.inter R) := by
  ext u <;> simp [inf_assoc, sup_assoc]

/-- Idempotence of `PFS.inter`. -/
@[simp] theorem inter_self (Q : PFS U) : Q.inter Q = Q := by
  ext u <;> simp

/-- `Q.inter R ≤ Q` in the inclusion order. -/
theorem inter_le_left (Q R : PFS U) : Q.inter R ≤ Q := by
  intro _
  exact ⟨inf_le_left, inf_le_left, le_sup_left⟩

/-- `Q.inter R ≤ R` in the inclusion order. -/
theorem inter_le_right (Q R : PFS U) : Q.inter R ≤ R := by
  intro _
  exact ⟨inf_le_right, inf_le_right, le_sup_right⟩

/-- Universal property of `PFS.inter` as greatest lower bound. -/
theorem le_inter {P Q R : PFS U} (hPQ : P ≤ Q) (hPR : P ≤ R) : P ≤ Q.inter R := fun u ↦
  ⟨le_inf (hPQ u).1 (hPR u).1, le_inf (hPQ u).2.1 (hPR u).2.1, sup_le (hPQ u).2.2 (hPR u).2.2⟩

private lemma bddBelow_pos_image {ι : Sort*} (Q : ι → PFS U) (u : U) :
    BddBelow (Set.range fun i ↦ (Q i).pos u) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; exact (Q i).pos_nonneg u⟩

private lemma bddBelow_neu_image {ι : Sort*} (Q : ι → PFS U) (u : U) :
    BddBelow (Set.range fun i ↦ (Q i).neu u) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; exact (Q i).neu_nonneg u⟩

private lemma bddAbove_neg_image {ι : Sort*} (Q : ι → PFS U) (u : U) :
    BddAbove (Set.range fun i ↦ (Q i).neg u) :=
  ⟨1, by rintro _ ⟨i, rfl⟩; exact (Q i).neg_le_one u⟩

/-- Indexed intersection `⋂ i, Q i` of a nonempty family of picture fuzzy sets over `U`. -/
noncomputable def iInter {ι : Sort*} [Nonempty ι] (Q : ι → PFS U) : PFS U where
  pos u := ⨅ i, (Q i).pos u
  neu u := ⨅ i, (Q i).neu u
  neg u := ⨆ i, (Q i).neg u
  pos_nonneg u := le_ciInf fun i ↦ (Q i).pos_nonneg u
  neu_nonneg u := le_ciInf fun i ↦ (Q i).neu_nonneg u
  neg_nonneg u := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ((Q i₀).neg_nonneg u).trans (le_ciSup (bddAbove_neg_image Q u) i₀)
  pos_add_neu_add_neg_le_one u := by
    have hle : ∀ i, (⨅ j, (Q j).pos u) + (⨅ j, (Q j).neu u) + (Q i).neg u ≤ 1 := fun i ↦ by
      have hp : (⨅ j, (Q j).pos u) ≤ (Q i).pos u := ciInf_le (bddBelow_pos_image Q u) i
      have hn : (⨅ j, (Q j).neu u) ≤ (Q i).neu u := ciInf_le (bddBelow_neu_image Q u) i
      linarith [(Q i).pos_add_neu_add_neg_le_one u]
    have hsup : (⨆ i, (Q i).neg u) ≤ 1 - ((⨅ j, (Q j).pos u) + (⨅ j, (Q j).neu u)) :=
      ciSup_le fun i ↦ by linarith [hle i]
    linarith

/-- Positive membership grade of `PFS.iInter`. -/
@[simp, grind =] lemma pos_iInter {ι : Sort*} [Nonempty ι] (Q : ι → PFS U) (u : U) :
    (iInter Q).pos u = ⨅ i, (Q i).pos u := rfl

/-- Neutral membership grade of `PFS.iInter`. -/
@[simp, grind =] lemma neu_iInter {ι : Sort*} [Nonempty ι] (Q : ι → PFS U) (u : U) :
    (iInter Q).neu u = ⨅ i, (Q i).neu u := rfl

/-- Negative membership grade of `PFS.iInter`. -/
@[simp, grind =] lemma neg_iInter {ι : Sort*} [Nonempty ι] (Q : ι → PFS U) (u : U) :
    (iInter Q).neg u = ⨆ i, (Q i).neg u := rfl

/-- The Dogra–Pal `(r, s, t)`-cut set `{u : U | r ≤ Q.pos u ∧ s ≤ Q.neu u ∧ Q.neg u ≤ t}` of a
picture fuzzy set `Q`. -/
def cutSet (Q : PFS U) (r s t : ℝ) : Set U :=
  {u : U | r ≤ Q.pos u ∧ s ≤ Q.neu u ∧ Q.neg u ≤ t}

/-- Definitional unfolding of `PFS.cutSet`. -/
lemma cutSet_def (Q : PFS U) (r s t : ℝ) :
    Q.cutSet r s t = {u : U | r ≤ Q.pos u ∧ s ≤ Q.neu u ∧ Q.neg u ≤ t} := rfl

/-- Membership characterization for `PFS.cutSet`. -/
@[simp, grind =] lemma mem_cutSet {Q : PFS U} {r s t : ℝ} {u : U} :
    u ∈ Q.cutSet r s t ↔ r ≤ Q.pos u ∧ s ≤ Q.neu u ∧ Q.neg u ≤ t := Iff.rfl

/-- Parameter antitonicity/monotonicity of `(r, s, t)`-cut sets: tightening thresholds shrinks the
cut set. -/
theorem cutSet_mono_params (Q : PFS U) {r s t r' s' t' : ℝ}
    (hr : r' ≤ r) (hs : s' ≤ s) (ht : t ≤ t') :
    Q.cutSet r s t ⊆ Q.cutSet r' s' t' := by
  intro u hu
  exact ⟨hr.trans hu.1, hs.trans hu.2.1, hu.2.2.trans ht⟩

/-- Slice comparison bounds for `(r, s, t)`-cut sets whenever `r + s + t ≤ 1`. -/
theorem cutSet_slice_bounds (Q : PFS U) {r s t : ℝ} (hrst : r + s + t ≤ 1) :
    Q.cutSet (1 - s - t) s t ⊆ Q.cutSet r s t ∧ Q.cutSet r (1 - r - t) t ⊆ Q.cutSet r s t := by
  refine ⟨Q.cutSet_mono_params (by linarith) le_rfl le_rfl,
    Q.cutSet_mono_params le_rfl (by linarith) le_rfl⟩

/-- Order monotonicity of `(r, s, t)`-cut sets with respect to PFS inclusion. -/
theorem cutSet_mono {Q R : PFS U} (hQR : Q ≤ R) (r s t : ℝ) :
    Q.cutSet r s t ⊆ R.cutSet r s t := by
  intro u hu
  exact ⟨hu.1.trans (hQR u).1, hu.2.1.trans (hQR u).2.1, (hQR u).2.2.trans hu.2.2⟩

/-- `(r, s, t)`-cut sets commute with binary Cuong–Kreinovich intersection. -/
theorem cutSet_inter (Q R : PFS U) (r s t : ℝ) :
    (Q.inter R).cutSet r s t = Q.cutSet r s t ∩ R.cutSet r s t := by
  ext u
  simp only [mem_cutSet, pos_inter, neu_inter, neg_inter, le_inf_iff, sup_le_iff,
    Set.mem_inter_iff]
  tauto

/-- When `s ≤ 0`, the union of `(r, s, t)`-cut sets is contained in the `(r, s, t)`-cut set of the
Cuong–Kreinovich union `Q.union R`. -/
theorem cutSet_union_of_neu_nonpos (Q R : PFS U) {r s t : ℝ} (hs : s ≤ 0) :
    Q.cutSet r s t ∪ R.cutSet r s t ⊆ (Q.union R).cutSet r s t := by
  rintro u (hu | hu)
  · exact ⟨le_sup_of_le_left hu.1, le_inf (hs.trans (Q.neu_nonneg u)) (hs.trans (R.neu_nonneg u)),
      inf_le_of_left_le hu.2.2⟩
  · exact ⟨le_sup_of_le_right hu.1, le_inf (hs.trans (Q.neu_nonneg u)) (hs.trans (R.neu_nonneg u)),
      inf_le_of_right_le hu.2.2⟩

/-- `(r, s, t)`-cut sets commute with arbitrary nonempty intersections. -/
theorem cutSet_iInter {ι : Sort*} [Nonempty ι] (Q : ι → PFS U) (r s t : ℝ) :
    (iInter Q).cutSet r s t = ⋂ i, (Q i).cutSet r s t := by
  ext u
  simp only [mem_cutSet, pos_iInter, neu_iInter, neg_iInter, Set.mem_iInter]
  constructor
  · intro ⟨hp, hn, hg⟩ i
    refine ⟨hp.trans (ciInf_le (bddBelow_pos_image Q u) i),
      hn.trans (ciInf_le (bddBelow_neu_image Q u) i), ?_⟩
    exact (le_ciSup (bddAbove_neg_image Q u) i).trans hg
  · intro h
    refine ⟨le_ciInf fun i ↦ (h i).1, le_ciInf fun i ↦ (h i).2.1, ciSup_le fun i ↦ (h i).2.2⟩

/-- The `(0, 0, 1)`-cut set of any PFS equals the entire universe `Set.univ`. -/
@[simp] theorem cutSet_zero_zero_one (Q : PFS U) :
    Q.cutSet 0 0 1 = Set.univ := by
  ext u
  simp [Q.pos_nonneg u, Q.neu_nonneg u, Q.neg_le_one u]

/-- Canonical embedding of an Atanassov intuitionistic fuzzy set `A : IntuitionisticFuzzy.AIFS U`
into `PFS U` with zero neutral membership grade. -/
def ofAIFS (A : IntuitionisticFuzzy.AIFS U) : PFS U where
  pos := A.mem
  neu _ := 0
  neg := A.nonMem
  pos_nonneg := A.mem_nonneg
  neu_nonneg _ := le_refl 0
  neg_nonneg := A.nonMem_nonneg
  pos_add_neu_add_neg_le_one u := by
    rw [add_zero]
    exact A.mem_add_nonMem_le_one u

/-- Positive grade of `ofAIFS A`. -/
@[simp, grind =] lemma pos_ofAIFS (A : IntuitionisticFuzzy.AIFS U) (u : U) :
    (ofAIFS A).pos u = A.mem u := rfl

/-- Neutral grade of `ofAIFS A`. -/
@[simp, grind =] lemma neu_ofAIFS (A : IntuitionisticFuzzy.AIFS U) (u : U) :
    (ofAIFS A).neu u = 0 := rfl

/-- Negative grade of `ofAIFS A`. -/
@[simp, grind =] lemma neg_ofAIFS (A : IntuitionisticFuzzy.AIFS U) (u : U) :
    (ofAIFS A).neg u = A.nonMem u := rfl

/-- Injectivity of `PFS.ofAIFS`. -/
theorem ofAIFS_injective : Function.Injective (ofAIFS (U := U)) := by
  intro A B hAB
  ext u
  · exact congr_arg (fun Q : PFS U ↦ Q.pos u) hAB
  · exact congr_arg (fun Q : PFS U ↦ Q.neg u) hAB

/-- `PFS.ofAIFS` is an order embedding. -/
theorem ofAIFS_le_iff {A B : IntuitionisticFuzzy.AIFS U} :
    ofAIFS A ≤ ofAIFS B ↔ A ≤ B := by
  simp [le_iff, IntuitionisticFuzzy.AIFS.le_iff]

/-- Canonical embedding of a unit-interval Zadeh fuzzy set `f : U → unitInterval` into `PFS U`. -/
def ofFuzzy (f : U → unitInterval) : PFS U :=
  ofAIFS (IntuitionisticFuzzy.AIFS.ofFuzzy f)

/-- Positive grade of `ofFuzzy f`. -/
@[simp, grind =] lemma pos_ofFuzzy (f : U → unitInterval) (u : U) :
    (ofFuzzy f).pos u = (f u : ℝ) := rfl

/-- Neutral grade of `ofFuzzy f`. -/
@[simp, grind =] lemma neu_ofFuzzy (f : U → unitInterval) (u : U) :
    (ofFuzzy f).neu u = 0 := rfl

/-- Negative grade of `ofFuzzy f`. -/
@[simp, grind =] lemma neg_ofFuzzy (f : U → unitInterval) (u : U) :
    (ofFuzzy f).neg u = 1 - (f u : ℝ) := rfl

/-- Injectivity of `PFS.ofFuzzy`. -/
theorem ofFuzzy_injective : Function.Injective (ofFuzzy (U := U)) :=
  ofAIFS_injective.comp IntuitionisticFuzzy.AIFS.ofFuzzy_injective

/-- `PFS.ofFuzzy` is an order embedding. -/
theorem ofFuzzy_le_iff {f g : U → unitInterval} :
    ofFuzzy f ≤ ofFuzzy g ↔ f ≤ g := by
  rw [ofFuzzy, ofFuzzy, ofAIFS_le_iff, IntuitionisticFuzzy.AIFS.ofFuzzy_le_iff]

/-- Default inhabitant `(0, 0, 1)` of `PFS U`. -/
instance instInhabited : Inhabited (PFS U) where
  default :=
    { pos := fun _ ↦ 0
      neu := fun _ ↦ 0
      neg := fun _ ↦ 1
      pos_nonneg := fun _ ↦ le_refl 0
      neu_nonneg := fun _ ↦ le_refl 0
      neg_nonneg := fun _ ↦ zero_le_one
      pos_add_neu_add_neg_le_one := fun _ ↦ by norm_num }

/-- Every nonempty universe admits distinct picture fuzzy sets. -/
instance instNontrivial [Nonempty U] : Nontrivial (PFS U) where
  exists_pair_ne := by
    obtain ⟨u₀⟩ := ‹Nonempty U›
    refine ⟨default,
      { pos := fun _ ↦ 1
        neu := fun _ ↦ 0
        neg := fun _ ↦ 0
        pos_nonneg := fun _ ↦ zero_le_one
        neu_nonneg := fun _ ↦ le_refl 0
        neg_nonneg := fun _ ↦ le_refl 0
        pos_add_neu_add_neg_le_one := fun _ ↦ by norm_num }, ?_⟩
    intro h
    have h0 := congr_arg (fun Q : PFS U ↦ Q.pos u₀) h
    norm_num [default] at h0

/-- Every universe admits a picture fuzzy set with strictly positive positive, neutral,
negative, and refusal membership grades `(1/4, 1/4, 1/4, 1/4)`. -/
theorem exists_strict_pos_neu_neg :
    ∃ Q : PFS U, ∀ u, 0 < Q.pos u ∧ 0 < Q.neu u ∧ 0 < Q.neg u ∧ 0 < Q.refusal u := by
  refine ⟨
    { pos := fun _ ↦ 1 / 4
      neu := fun _ ↦ 1 / 4
      neg := fun _ ↦ 1 / 4
      pos_nonneg := fun _ ↦ by norm_num
      neu_nonneg := fun _ ↦ by norm_num
      neg_nonneg := fun _ ↦ by norm_num
      pos_add_neu_add_neg_le_one := fun _ ↦ by norm_num },
    fun _ ↦ by simp only [refusal_apply]; norm_num⟩

end PFS

end PictureFuzzy
