module

public import PaperLib.GroupTheory.Monoid.Kiselman.NormalForm
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Powerset

/-!
# Kiselman Monoids: Subset Idempotents, Zero Element, and Automorphism Rigidity

Complete algebraic structure theory of idempotents, the two-sided zero element, multiplicative
irreducibles, and automorphism/antiautomorphism rigidity for the Kiselman monoid
`PaperLib.KiselmanMonoid α` over a linearly ordered alphabet `α` (Kudryavtseva–Mazorchuk,
Propositions 11 and 20).

## Main declarations

* `PaperLib.KiselmanMonoid.idemWord`, `PaperLib.KiselmanMonoid.idem`: strictly decreasing subset
  word `e_X` in `FreeMonoid α` and its image in `PaperLib.KiselmanMonoid α` for `X : Finset α`.
* `PaperLib.KiselmanMonoid.leftStep_of_mul_idemWord`,
  `PaperLib.KiselmanMonoid.rightStep_idemWord_mul_of`,
  `PaperLib.KiselmanMonoid.stepsTo_mul_idemWord`, `PaperLib.KiselmanMonoid.stepsTo_idemWord_mul`,
  `PaperLib.KiselmanMonoid.mk_mul_idem_of_subset`, `PaperLib.KiselmanMonoid.idem_mul_of_subset`,
  `PaperLib.KiselmanMonoid.isCanonicalWord_idemWord_mul_iff`: two-sided deletion absorption by
  `idemWord Y` and `idem Y`.
* `PaperLib.KiselmanMonoid.zeroWord`, `PaperLib.KiselmanMonoid.zeroElem`,
  `PaperLib.KiselmanMonoid.zeroElem_mul`, `PaperLib.KiselmanMonoid.mul_zeroElem`,
  `PaperLib.KiselmanMonoid.finAntiEquiv_zeroElem`,
  `PaperLib.KiselmanMonoid.idemWord_univ_erase_zero_mul_of`,
  `PaperLib.KiselmanMonoid.idem_univ_erase_zero_mul_of`: canonical zero word and two-sided
  absorbing element `f` when `[Fintype α]`, together with its invariance under `finAntiEquiv n`.
* `PaperLib.KiselmanMonoid.eq_idem_content_of_isIdempotentElem`,
  `PaperLib.KiselmanMonoid.isIdempotentElem_iff`, `PaperLib.KiselmanMonoid.idemEquiv`,
  `PaperLib.KiselmanMonoid.natCard_idempotents`: Kudryavtseva–Mazorchuk classification of
  idempotents `Finset α ≃ {x : KiselmanMonoid α // IsIdempotentElem x}` and cardinality
  `2 ^ Fintype.card α` over finite alphabets.
* `PaperLib.KiselmanMonoid.of_injective`, `PaperLib.KiselmanMonoid.mul_ne_one_of_left`,
  `PaperLib.KiselmanMonoid.mul_ne_one_of_right`, `PaperLib.KiselmanMonoid.nonunitsSubsemigroup`,
  `PaperLib.KiselmanMonoid.eq_one_or_eq_of_of_content_subset_singleton`,
  `PaperLib.KiselmanMonoid.isMulIrreducible_iff_mem_range_of`,
  `PaperLib.KiselmanMonoid.of_mul_of_mul_of_eq_of_mul_of_iff`: non-unit subsemigroup `K_α \ {1}`
  and intrinsic recovery of generators and the alphabet order purely from monoid multiplication.
* `PaperLib.KiselmanMonoid.exists_orderIso_eq_mapOrderIso`,
  `PaperLib.KiselmanMonoid.eq_refl_of_mulEquiv`, `PaperLib.KiselmanMonoid.instUniqueMulEquiv`,
  `PaperLib.KiselmanMonoid.eq_finAntiEquiv`, `PaperLib.KiselmanMonoid.instUniqueFinAntiEquiv`:
  complete rigidity of automorphisms over finite linear orders and uniqueness of the reversal
  antiautomorphism on `PaperLib.KiselmanMonoid (Fin n)`.

## References

* C. O. Kiselman, *A semigroup of operators in convexity theory*, Trans. Amer. Math. Soc. 354
  (2002), 2035–2053, doi:10.1090/s0002-9947-02-02915-x.
* G. Kudryavtseva and V. Mazorchuk, *On Kiselman's semigroup*, Yokohama Math. J. 55 (2009),
  21–46.
* J. M. Howie, *Fundamentals of Semigroup Theory*, LMS Monographs New Series 12, Oxford University
  Press, 1995, doi:10.1093/oso/9780198511946.001.0001.
* Luka Andrenšek, *Zero Cancellation and Equation Structure in Kiselman's Semigroup*,
  arXiv:2604.22007 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.KiselmanMonoid

universe u

/-! ### Section 1: Decreasing Subset Idempotent Words and Two-Sided Absorption -/

section SubsetIdempotents
variable {α : Type u} [LinearOrder α]

private lemma stepsTo_refl (u : FreeMonoid α) : StepsTo α u u := by
  rw [stepsTo_def]; exact .refl u

private lemma stepsTo_of_step {u v : FreeMonoid α} (h : Step α u v) : StepsTo α u v := by
  rw [stepsTo_def]; rw [step_def] at h; exact .single h

private lemma stepsTo_trans {u v w : FreeMonoid α}
    (huv : StepsTo α u v) (hvw : StepsTo α v w) : StepsTo α u w := by
  rw [stepsTo_def] at huv hvw ⊢; exact huv.trans hvw

private lemma stepsTo_mul_left (p : FreeMonoid α) {u v : FreeMonoid α}
    (h : StepsTo α u v) : StepsTo α (p * u) (p * v) := by
  rw [stepsTo_def] at h ⊢; exact h.mul_left p

private lemma stepsTo_mul_right (q : FreeMonoid α) {u v : FreeMonoid α}
    (h : StepsTo α u v) : StepsTo α (u * q) (v * q) := by
  rw [stepsTo_def] at h ⊢; exact h.mul_right q

private lemma list_eq_of_pairwise_gt :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· > ·) → l₂.Pairwise (· > ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp List.mem_cons_self) (by simp)
  | a :: t₁, b :: t₂, hp₁, hp₂, hmem => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have hab : a = b := by
      by_contra hne
      have ha : a ∈ t₂ := (List.mem_cons.mp ((hmem a).mp List.mem_cons_self)).resolve_left hne
      have hb : b ∈ t₁ :=
        (List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)).resolve_left (Ne.symm hne)
      exact lt_asymm (hp₁.1 b hb) (hp₂.1 a ha)
    subst hab
    refine congr_arg (a :: ·)
      (list_eq_of_pairwise_gt hp₁.2 hp₂.2 fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩)
    · exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left
        (ne_of_lt (hp₁.1 x hx))
    · exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left
        (ne_of_lt (hp₂.1 x hx))

/-- Strictly decreasing canonical word `e_X` in `FreeMonoid α` associated to a finite subset
`X : Finset α`, formed by sorting `X` in decreasing order `(· ≥ ·)`. -/
@[expose]
def idemWord (X : Finset α) : FreeMonoid α := FreeMonoid.ofList (X.sort (· ≥ ·))

/-- Definitional unfolding of `KiselmanMonoid.idemWord`. -/
theorem idemWord_def (X : Finset α) : idemWord X = FreeMonoid.ofList (X.sort (· ≥ ·)) := rfl

/-- Subset idempotent `e_X = mk (idemWord X)` in `KiselmanMonoid α` associated to `X : Finset α`. -/
@[expose]
def idem (X : Finset α) : KiselmanMonoid α := mk (idemWord X)

/-- Definitional unfolding of `KiselmanMonoid.idem`. -/
theorem idem_def (X : Finset α) : idem X = mk (idemWord X) := rfl

/-- Quotient projection `mk` maps `idemWord X` to `idem X`. -/
@[simp, grind =] theorem mk_idemWord (X : Finset α) : mk (idemWord X) = idem X := rfl

/-- Underlying letter list of `idemWord X` is `X.sort (· ≥ ·)`. -/
theorem toList_idemWord (X : Finset α) : (idemWord X).toList = X.sort (· ≥ ·) :=
  FreeMonoid.toList_ofList _

/-- A letter occurs in `(idemWord X).toList` if and only if it belongs to `X`. -/
@[simp, grind =] theorem mem_toList_idemWord_iff {X : Finset α} {a : α} :
    a ∈ (idemWord X).toList ↔ a ∈ X := by rw [toList_idemWord, Finset.mem_sort]

/-- The letters of `(idemWord X).toList` are strictly decreasing (`List.Pairwise (· > ·)`). -/
theorem pairwise_gt_toList_idemWord (X : Finset α) :
    (idemWord X).toList.Pairwise (· > ·) := by
  rw [toList_idemWord]; exact X.sortedGT_sort.pairwise

/-- The underlying list of `idemWord X` contains no duplicate letters. -/
theorem nodup_toList_idemWord (X : Finset α) : (idemWord X).toList.Nodup := by
  rw [toList_idemWord]; exact X.sort_nodup (· ≥ ·)

/-- `idemWord` of the empty subset `∅` is the empty word `1`. -/
@[simp, grind =] theorem idemWord_empty : idemWord (∅ : Finset α) = 1 :=
  FreeMonoid.ext (by simp [toList_idemWord])

/-- `idem` of the empty subset `∅` is `1 : KiselmanMonoid α`. -/
@[simp, grind =] theorem idem_empty : idem (∅ : Finset α) = 1 := by
  rw [idem_def, idemWord_empty, map_one]

/-- `idemWord` of a singleton `{i}` is `FreeMonoid.of i`. -/
@[simp, grind =] theorem idemWord_singleton (i : α) : idemWord ({i} : Finset α) = FreeMonoid.of i :=
  FreeMonoid.ext <| list_eq_of_pairwise_gt (pairwise_gt_toList_idemWord {i}) (by simp) (by simp)

/-- `idem` of a singleton `{i}` is the generator `of i`. -/
@[simp, grind =] theorem idem_singleton (i : α) : idem ({i} : Finset α) = of i := by
  rw [idem_def, idemWord_singleton, mk_of]

/-- Inserting an element `m` strictly smaller than every element of `X` appends `FreeMonoid.of m`
on the right of `idemWord X`. -/
theorem idemWord_insert_of_forall_gt {X : Finset α} {m : α} (hm : ∀ x ∈ X, m < x) :
    idemWord (insert m X) = idemWord X * FreeMonoid.of m := by
  refine FreeMonoid.ext (list_eq_of_pairwise_gt (pairwise_gt_toList_idemWord _) ?_
    fun x ↦ by simp [or_comm])
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.pairwise_append]
  refine ⟨pairwise_gt_toList_idemWord X, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
  rw [List.mem_singleton] at hb; subst hb
  exact hm a (mem_toList_idemWord_iff.mp ha)

/-- Inserting an element `m` strictly smaller than every element of `X` multiplies `idem X` on the
right by `of m`. -/
theorem idem_insert_of_forall_gt {X : Finset α} {m : α} (hm : ∀ x ∈ X, m < x) :
    idem (insert m X) = idem X * of m := by
  rw [idem_def, idemWord_insert_of_forall_gt hm, map_mul, mk_idemWord, mk_of]

/-- Inserting an element `M` strictly greater than every element of `X` prepends `FreeMonoid.of M`
on the left of `idemWord X`. -/
theorem idemWord_insert_of_forall_lt {X : Finset α} {M : α} (hM : ∀ x ∈ X, x < M) :
    idemWord (insert M X) = FreeMonoid.of M * idemWord X := by
  refine FreeMonoid.ext (list_eq_of_pairwise_gt (pairwise_gt_toList_idemWord _) ?_ fun x ↦ by simp)
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.pairwise_cons]
  exact ⟨fun x hx ↦ hM x (mem_toList_idemWord_iff.mp hx), pairwise_gt_toList_idemWord X⟩

/-- Inserting an element `M` strictly greater than every element of `X` multiplies `idem X` on the
left by `of M`. -/
theorem idem_insert_of_forall_lt {X : Finset α} {M : α} (hM : ∀ x ∈ X, x < M) :
    idem (insert M X) = of M * idem X := by
  rw [idem_def, idemWord_insert_of_forall_lt hM, map_mul, mk_of, mk_idemWord]

/-- Every decreasing subset word `idemWord X` is canonical. -/
theorem isCanonicalWord_idemWord (X : Finset α) : IsCanonicalWord (idemWord X) :=
  isCanonicalWord_of_nodup (nodup_toList_idemWord X)

/-- `idemWord X` is fixed by canonical reduction `can`. -/
@[simp, grind =] theorem can_idemWord (X : Finset α) : can (idemWord X) = idemWord X :=
  (isCanonicalWord_idemWord X).can_eq_self

/-- The canonical word representative of `idem X` is `idemWord X`. -/
@[simp, grind =] theorem toCanonicalWord_idem (X : Finset α) :
    (idem X).toCanonicalWord = idemWord X := by rw [idem_def, toCanonicalWord_mk, can_idemWord]

/-- The content of `idem X` equals `X`. -/
@[simp, grind =] theorem content_idem (X : Finset α) : (idem X).content = X := by
  ext a; rw [idem_def, content_mk, List.mem_toFinset, mem_toList_idemWord_iff]

/-- Injectivity of `idem : Finset α → KiselmanMonoid α`. -/
theorem idem_injective : Function.Injective (idem (α := α)) := fun _ _ h ↦ by
  simpa only [content_idem] using congr_arg content h

/-- Injectivity of `idemWord : Finset α → FreeMonoid α`. -/
theorem idemWord_injective : Function.Injective (idemWord (α := α)) := fun _ _ h ↦
  idem_injective (by rw [idem_def, idem_def, h])

/-- Equality characterization for `idemWord`. -/
@[simp, grind =] theorem idemWord_inj {X Y : Finset α} : idemWord X = idemWord Y ↔ X = Y :=
  idemWord_injective.eq_iff

/-- Equality characterization for `idem`. -/
@[simp, grind =] theorem idem_inj {X Y : Finset α} : idem X = idem Y ↔ X = Y :=
  idem_injective.eq_iff

private lemma split_idemWord_of_mem {Y : Finset α} {i : α} (hi : i ∈ Y) :
    ∃ u v : FreeMonoid α, idemWord Y = u * FreeMonoid.of i * v ∧
      (∀ a ∈ u.toList, i < a) ∧ (∀ b ∈ v.toList, b < i) := by
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem (mem_toList_idemWord_iff.mpr hi)
  have hp := pairwise_gt_toList_idemWord Y
  rw [hsplit, List.pairwise_append] at hp
  rcases hp with ⟨_, hp₂, hcross⟩
  rw [List.pairwise_cons] at hp₂
  refine ⟨FreeMonoid.ofList l₁, FreeMonoid.ofList l₂, FreeMonoid.ext ?_, ?_, ?_⟩
  · simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.append_assoc] using hsplit
  · intro a ha; exact hcross a ha i List.mem_cons_self
  · intro b hb; exact hp₂.1 b hb

/-- Prepending `FreeMonoid.of i` (`i ∈ Y`) to `idemWord Y` reduces in one left deletion step to
`idemWord Y`. -/
theorem leftStep_of_mul_idemWord {Y : Finset α} {i : α} (hi : i ∈ Y) :
    LeftStep α (FreeMonoid.of i * idemWord Y) (idemWord Y) := by
  obtain ⟨u, v, hY, hu, _⟩ := split_idemWord_of_mem hi
  exact leftStep_iff.mpr ⟨i, 1, u, v, hu, by rw [hY]; simp only [one_mul, mul_assoc],
    by rw [hY]; simp only [one_mul]⟩

/-- Prepending `FreeMonoid.of i` (`i ∈ Y`) to `idemWord Y` reduces in a single deletion step to
`idemWord Y`. -/
theorem step_of_mul_idemWord {Y : Finset α} {i : α} (hi : i ∈ Y) :
    Step α (FreeMonoid.of i * idemWord Y) (idemWord Y) :=
  step_iff_rightStep_or_leftStep.mpr (.inr (leftStep_of_mul_idemWord hi))

/-- Appending `FreeMonoid.of i` (`i ∈ Y`) to `idemWord Y` reduces in one right deletion step to
`idemWord Y`. -/
theorem rightStep_idemWord_mul_of {Y : Finset α} {i : α} (hi : i ∈ Y) :
    RightStep α (idemWord Y * FreeMonoid.of i) (idemWord Y) := by
  obtain ⟨u, v, hY, _, hv⟩ := split_idemWord_of_mem hi
  exact rightStep_iff.mpr ⟨i, u, v, 1, hv, by rw [hY]; simp only [mul_one, mul_assoc],
    by rw [hY]; simp only [mul_one, mul_assoc]⟩

/-- Appending `FreeMonoid.of i` (`i ∈ Y`) to `idemWord Y` reduces in a single deletion step to
`idemWord Y`. -/
theorem step_idemWord_mul_of {Y : Finset α} {i : α} (hi : i ∈ Y) :
    Step α (idemWord Y * FreeMonoid.of i) (idemWord Y) :=
  step_iff_rightStep_or_leftStep.mpr (.inl (rightStep_idemWord_mul_of hi))

/-- Left generator absorption `of i * idem Y = idem Y` for `i ∈ Y`. -/
theorem of_mul_idem_of_mem {Y : Finset α} {i : α} (hi : i ∈ Y) : of i * idem Y = idem Y := by
  rw [← mk_of, ← mk_idemWord, ← map_mul]; exact mk_eq_of_step (step_of_mul_idemWord hi)

/-- Right generator absorption `idem Y * of i = idem Y` for `i ∈ Y`. -/
theorem idem_mul_of_of_mem {Y : Finset α} {i : α} (hi : i ∈ Y) : idem Y * of i = idem Y := by
  rw [← mk_of, ← mk_idemWord, ← map_mul]; exact mk_eq_of_step (step_idemWord_mul_of hi)

/-- Left word absorption: if every letter of `w` belongs to `Y`, then `w * idemWord Y` reduces to
`idemWord Y`. -/
theorem stepsTo_mul_idemWord {Y : Finset α} {w : FreeMonoid α}
    (hw : ∀ i ∈ w.toList, i ∈ Y) : StepsTo α (w * idemWord Y) (idemWord Y) := by
  induction w with
  | one => simpa only [one_mul] using stepsTo_refl (idemWord Y)
  | of i => exact stepsTo_of_step (step_of_mul_idemWord (hw i (by simp)))
  | mul u v hu hv =>
    simp only [FreeMonoid.toList_mul, List.mem_append] at hw; rw [mul_assoc]
    exact stepsTo_trans (stepsTo_mul_left u (hv fun i hi ↦ hw i (Or.inr hi)))
      (hu fun i hi ↦ hw i (Or.inl hi))

/-- Right word absorption: if every letter of `w` belongs to `Y`, then `idemWord Y * w` reduces to
`idemWord Y`. -/
theorem stepsTo_idemWord_mul {Y : Finset α} {w : FreeMonoid α}
    (hw : ∀ i ∈ w.toList, i ∈ Y) : StepsTo α (idemWord Y * w) (idemWord Y) := by
  induction w with
  | one => simpa only [mul_one] using stepsTo_refl (idemWord Y)
  | of i => exact stepsTo_of_step (step_idemWord_mul_of (hw i (by simp)))
  | mul u v hu hv =>
    simp only [FreeMonoid.toList_mul, List.mem_append] at hw; rw [← mul_assoc]
    exact stepsTo_trans (stepsTo_mul_right v (hu fun i hi ↦ hw i (Or.inl hi)))
      (hv fun i hi ↦ hw i (Or.inr hi))

/-- Left element absorption `x * idem Y = idem Y` whenever `x.content ⊆ Y`. -/
theorem mk_mul_idem_of_subset {x : KiselmanMonoid α} {Y : Finset α}
    (hx : x.content ⊆ Y) : x * idem Y = idem Y := by
  rw [← mk_toCanonicalWord x, ← mk_idemWord, ← map_mul]
  exact mk_eq_of_stepsTo (stepsTo_mul_idemWord fun i hi ↦ hx (mem_content_iff.mpr hi))

/-- Right element absorption `idem Y * x = idem Y` whenever `x.content ⊆ Y`. -/
theorem idem_mul_of_subset {x : KiselmanMonoid α} {Y : Finset α}
    (hx : x.content ⊆ Y) : idem Y * x = idem Y := by
  rw [← mk_toCanonicalWord x, ← mk_idemWord, ← map_mul]
  exact mk_eq_of_stepsTo (stepsTo_idemWord_mul fun i hi ↦ hx (mem_content_iff.mpr hi))

/-- For any word `w` with letters in `Y`, `idemWord Y * w` is canonical iff `w = 1`. -/
theorem isCanonicalWord_idemWord_mul_iff {Y : Finset α} {w : FreeMonoid α}
    (hw : ∀ i ∈ w.toList, i ∈ Y) : IsCanonicalWord (idemWord Y * w) ↔ w = 1 := by
  refine ⟨fun hcan ↦ ?_, by rintro rfl; simpa only [mul_one] using isCanonicalWord_idemWord Y⟩
  have hirr := (isCanonicalWord_iff_isRewriteIrreducible _).mp hcan
  have hred := stepsTo_idemWord_mul hw
  rw [stepsTo_def] at hred
  have hlist : (idemWord Y).toList ++ w.toList = (idemWord Y).toList ++ [] := by
    simpa only [FreeMonoid.toList_mul, List.append_nil] using
      congr_arg FreeMonoid.toList (hirr.eq_of_rewritesTo hred)
  exact FreeMonoid.ext (List.append_cancel_left hlist)

/-- Left subset absorption `idem X * idem Y = idem Y` for `X ⊆ Y`. -/
theorem idem_mul_idem_of_subset_left {X Y : Finset α} (h : X ⊆ Y) : idem X * idem Y = idem Y :=
  mk_mul_idem_of_subset (by simpa only [content_idem] using h)

/-- Right subset absorption `idem Y * idem X = idem Y` for `X ⊆ Y`. -/
theorem idem_mul_idem_of_subset_right {X Y : Finset α} (h : X ⊆ Y) : idem Y * idem X = idem Y :=
  idem_mul_of_subset (by simpa only [content_idem] using h)

/-- `idem X * idem Y = idem Y` holds if and only if `X ⊆ Y`. -/
theorem idem_mul_idem_eq_right_iff {X Y : Finset α} : idem X * idem Y = idem Y ↔ X ⊆ Y :=
  ⟨fun h ↦ Finset.union_eq_right.mp
      (by simpa only [content_mul, content_idem] using congr_arg content h),
    idem_mul_idem_of_subset_left⟩

/-- `idem Y * idem X = idem Y` holds if and only if `X ⊆ Y`. -/
theorem idem_mul_idem_eq_left_iff {X Y : Finset α} : idem Y * idem X = idem Y ↔ X ⊆ Y :=
  ⟨fun h ↦ Finset.union_eq_left.mp
      (by simpa only [content_mul, content_idem] using congr_arg content h),
    idem_mul_idem_of_subset_right⟩

/-- Idempotence `idem X * idem X = idem X` of every subset element `idem X`. -/
@[simp, grind =] theorem idem_mul_self (X : Finset α) : idem X * idem X = idem X :=
  idem_mul_idem_of_subset_left Finset.Subset.rfl

/-- Every `idem X` (`X : Finset α`) is an idempotent element of `KiselmanMonoid α`. -/
theorem isIdempotentElem_idem (X : Finset α) : IsIdempotentElem (idem X) := idem_mul_self X

end SubsetIdempotents

/-! ### Section 2: Zero Element over Finite Alphabets -/

section ZeroElement

/-- Strictly decreasing full-alphabet word `f = idemWord Finset.univ` in `FreeMonoid α` over a
finite linearly ordered alphabet `α`. -/
@[expose]
def zeroWord (α : Type u) [LinearOrder α] [Fintype α] : FreeMonoid α := idemWord Finset.univ

/-- Definitional unfolding of `KiselmanMonoid.zeroWord`. -/
theorem zeroWord_def (α : Type u) [LinearOrder α] [Fintype α] :
    zeroWord α = idemWord Finset.univ := rfl

/-- Two-sided absorbing zero element `f = idem Finset.univ` of `KiselmanMonoid α` over a finite
linearly ordered alphabet `α`. -/
@[expose]
def zeroElem (α : Type u) [LinearOrder α] [Fintype α] : KiselmanMonoid α := idem Finset.univ

/-- Definitional unfolding of `KiselmanMonoid.zeroElem`. -/
theorem zeroElem_def (α : Type u) [LinearOrder α] [Fintype α] :
    zeroElem α = idem Finset.univ := rfl

variable {α : Type u} [LinearOrder α] [Fintype α]

/-- Quotient projection `mk` sends `zeroWord α` to `zeroElem α`. -/
@[simp, grind =] theorem mk_zeroWord : mk (zeroWord α) = zeroElem α := rfl

/-- The full-alphabet word `zeroWord α` is canonical. -/
theorem isCanonicalWord_zeroWord : IsCanonicalWord (zeroWord α) :=
  isCanonicalWord_idemWord Finset.univ

/-- `zeroWord α` is fixed by canonical reduction `can`. -/
@[simp, grind =] theorem can_zeroWord : can (zeroWord α) = zeroWord α := can_idemWord Finset.univ

/-- The canonical word representative of `zeroElem α` is `zeroWord α`. -/
@[simp, grind =] theorem toCanonicalWord_zeroElem : (zeroElem α).toCanonicalWord = zeroWord α :=
  toCanonicalWord_idem Finset.univ

/-- The content of `zeroElem α` is `Finset.univ`. -/
@[simp, grind =] theorem content_zeroElem : (zeroElem α).content = Finset.univ :=
  content_idem Finset.univ

/-- Right word absorption: `zeroWord α * w` rewrites to `zeroWord α` for all `w : FreeMonoid α`. -/
theorem stepsTo_zeroWord_mul (w : FreeMonoid α) : StepsTo α (zeroWord α * w) (zeroWord α) :=
  stepsTo_idemWord_mul fun i _ ↦ Finset.mem_univ i

/-- Left word absorption: `w * zeroWord α` rewrites to `zeroWord α` for all `w : FreeMonoid α`. -/
theorem stepsTo_mul_zeroWord (w : FreeMonoid α) : StepsTo α (w * zeroWord α) (zeroWord α) :=
  stepsTo_mul_idemWord fun i _ ↦ Finset.mem_univ i

/-- `zeroWord α * w` is canonical if and only if `w = 1`. -/
theorem isCanonicalWord_zeroWord_mul_iff (w : FreeMonoid α) :
    IsCanonicalWord (zeroWord α * w) ↔ w = 1 :=
  isCanonicalWord_idemWord_mul_iff fun i _ ↦ Finset.mem_univ i

/-- Left multiplication by `zeroElem α` absorbs every element of `KiselmanMonoid α`. -/
@[simp, grind =] theorem zeroElem_mul (x : KiselmanMonoid α) : zeroElem α * x = zeroElem α :=
  idem_mul_of_subset (Finset.subset_univ _)

/-- Right multiplication by `zeroElem α` absorbs every element of `KiselmanMonoid α`. -/
@[simp, grind =] theorem mul_zeroElem (x : KiselmanMonoid α) : x * zeroElem α = zeroElem α :=
  mk_mul_idem_of_subset (Finset.subset_univ _)

/-- `zeroElem α` is an idempotent element of `KiselmanMonoid α`. -/
theorem isIdempotentElem_zeroElem : IsIdempotentElem (zeroElem α) := zeroElem_mul (zeroElem α)

/-- `zeroElem α` is the unique left-absorbing (and two-sided zero) element of `KiselmanMonoid α`. -/
theorem eq_zeroElem_of_forall_mul_eq {z : KiselmanMonoid α}
    (hz : ∀ x : KiselmanMonoid α, z * x = z) : z = zeroElem α :=
  (hz (zeroElem α)).symm.trans (mul_zeroElem z)

end ZeroElement

section FinZeroElement

/-- The reversal antiautomorphism `finAntiEquiv n` fixes the zero element `zeroElem (Fin n)`. -/
@[simp, grind =] theorem finAntiEquiv_zeroElem (n : ℕ) :
    finAntiEquiv n (zeroElem (Fin n)) = MulOpposite.op (zeroElem (Fin n)) := by
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_op]
  calc
    (finAntiEquiv n (zeroElem (Fin n))).unop
        = (finAntiEquiv n
            (zeroElem (Fin n) * (finAntiEquiv n (zeroElem (Fin n))).unop)).unop := by
          rw [zeroElem_mul]
    _ = (finAntiEquiv n (finAntiEquiv n (zeroElem (Fin n))).unop).unop *
          (finAntiEquiv n (zeroElem (Fin n))).unop :=
          unop_finAntiEquiv_mul n _ _
    _ = zeroElem (Fin n) * (finAntiEquiv n (zeroElem (Fin n))).unop := by
          rw [unop_finAntiEquiv_unop_finAntiEquiv]
    _ = zeroElem (Fin n) := zeroElem_mul _

/-- Unwrapping `finAntiEquiv n (zeroElem (Fin n))` yields `zeroElem (Fin n)`. -/
@[grind =] theorem unop_finAntiEquiv_zeroElem (n : ℕ) :
    (finAntiEquiv n (zeroElem (Fin n))).unop = zeroElem (Fin n) := by
  rw [finAntiEquiv_zeroElem, MulOpposite.unop_op]

/-- Decomposition `idemWord (Finset.univ.erase 0) * FreeMonoid.of 0 = zeroWord (Fin n)`. -/
theorem idemWord_univ_erase_zero_mul_of (n : ℕ) [NeZero n] :
    idemWord (Finset.univ.erase (0 : Fin n)) * FreeMonoid.of 0 = zeroWord (Fin n) := by
  have hm : ∀ x ∈ Finset.univ.erase (0 : Fin n), (0 : Fin n) < x := fun x hx ↦
    Fin.lt_def.mpr (by
      rw [Fin.val_zero]; exact Nat.pos_of_ne_zero fun h0 ↦ Finset.ne_of_mem_erase hx (Fin.ext h0))
  rw [← idemWord_insert_of_forall_gt hm, Finset.insert_erase (Finset.mem_univ (0 : Fin n)),
    zeroWord_def]

/-- Decomposition `idem (Finset.univ.erase 0) * of 0 = zeroElem (Fin n)` (`n ≥ 1`). -/
theorem idem_univ_erase_zero_mul_of (n : ℕ) [NeZero n] :
    idem (Finset.univ.erase (0 : Fin n)) * of 0 = zeroElem (Fin n) := by
  rw [← mk_idemWord, ← mk_of, ← map_mul, idemWord_univ_erase_zero_mul_of, mk_zeroWord]

end FinZeroElement

/-! ### Section 3: Complete Classification of Idempotents -/

section IdempotentClassification
variable {α : Type u} [LinearOrder α]

private lemma split_canonical_at_min {w : FreeMonoid α} (hw : IsCanonicalWord w) {m : α}
    (hm_mem : m ∈ w.toList) (hm_le : ∀ a ∈ w.toList, m ≤ a) :
    ∃ w₁ w₂ : FreeMonoid α, w = w₁ * FreeMonoid.of m * w₂ ∧
      (∀ a ∈ w₁.toList, m < a) ∧ (∀ a ∈ w₂.toList, m < a) := by
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hm_mem
  refine ⟨FreeMonoid.ofList l₁, FreeMonoid.ofList l₂, FreeMonoid.ext (by simp [hsplit]), ?_, ?_⟩
  · intro a ha; rw [FreeMonoid.toList_ofList] at ha
    refine lt_of_le_of_ne (hm_le a (hsplit ▸ List.mem_append_left _ ha)) fun ha_eq ↦ ?_
    subst ha_eq; obtain ⟨p, u, hp⟩ := List.append_of_mem ha
    have hfac : w = FreeMonoid.ofList p *
        (FreeMonoid.of m * FreeMonoid.ofList u * FreeMonoid.of m) * FreeMonoid.ofList l₂ :=
      FreeMonoid.ext (by simp [hsplit, hp])
    obtain ⟨_, k, hk, hkm⟩ := (isCanonicalWord_iff.mp hw) m _ _ _ hfac
    rw [FreeMonoid.toList_ofList] at hk
    exact not_lt_of_ge (hm_le k (by rw [hsplit, hp]; simp [hk])) hkm
  · intro a ha; rw [FreeMonoid.toList_ofList] at ha
    have ha_w : a ∈ w.toList := hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem m ha)
    refine lt_of_le_of_ne (hm_le a ha_w) fun ha_eq ↦ ?_
    subst ha_eq; obtain ⟨u, q, hq⟩ := List.append_of_mem ha
    have hfac : w = FreeMonoid.ofList l₁ *
        (FreeMonoid.of m * FreeMonoid.ofList u * FreeMonoid.of m) * FreeMonoid.ofList q :=
      FreeMonoid.ext (by simp [hsplit, hq])
    obtain ⟨_, k, hk, hkm⟩ := (isCanonicalWord_iff.mp hw) m _ _ _ hfac
    rw [FreeMonoid.toList_ofList] at hk
    exact not_lt_of_ge (hm_le k (by rw [hsplit, hq]; simp [hk])) hkm

private lemma step_prefix_of_forall_gt {u₀ v z : FreeMonoid α} {m : α}
    (hu₀ : IsCanonicalWord u₀) (hu₀_gt : ∀ a ∈ u₀.toList, m < a)
    (hv_gt : ∀ a ∈ v.toList, m < a) (hstep : Step α (u₀ * FreeMonoid.of m * v) z) :
    ∃ v' : FreeMonoid α, (∀ a ∈ v'.toList, m < a) ∧ z = u₀ * FreeMonoid.of m * v' := by
  rw [step_iff] at hstep; rcases hstep with ⟨i, p, s, q, heq, hbranch⟩
  have hL : u₀.toList ++ m :: v.toList = p.toList ++ i :: (s.toList ++ i :: q.toList) := by
    simpa using congr_arg FreeMonoid.toList heq
  have hmi : m < i := by
    have hi_mem : i ∈ u₀.toList ++ m :: v.toList :=
      hL.symm ▸ List.mem_append_right _ List.mem_cons_self
    have hne : i ≠ m := by
      rintro rfl
      have hc1 : List.count i u₀.toList = 0 :=
        List.count_eq_zero.mpr fun hm ↦ lt_irrefl i (hu₀_gt i hm)
      have hc2 : List.count i v.toList = 0 :=
        List.count_eq_zero.mpr fun hm ↦ lt_irrefl i (hv_gt i hm)
      have hcnt := congr_arg (List.count i) hL
      simp only [List.count_append, List.count_cons_self, hc1, hc2] at hcnt; omega
    exact (List.mem_append.mp hi_mem).elim (hu₀_gt i) fun himv ↦
      hv_gt i ((List.mem_cons.mp himv).resolve_left hne)
  rcases List.append_eq_append_iff.mp hL with ⟨d, hp_eq, hd_eq⟩ | ⟨d, hu_eq, hd_eq⟩
  · cases d with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hd_eq; exact absurd hd_eq.1 (ne_of_lt hmi)
    | cons x d' =>
      simp only [List.cons_append, List.cons.injEq] at hd_eq; rcases hd_eq with ⟨hx, hR⟩; subst hx
      have hp_fac : p = u₀ * FreeMonoid.of m * FreeMonoid.ofList d' :=
        FreeMonoid.ext (by simpa using hp_eq)
      rcases hbranch with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · refine ⟨FreeMonoid.ofList d' * (FreeMonoid.of i * s) * q, ?_,
          by rw [hp_fac]; simp only [mul_assoc]⟩
        intro a ha; apply hv_gt a; rw [hR]
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.mem_append,
          List.mem_singleton] at ha
        simp only [List.mem_append, List.mem_cons]; tauto
      · refine ⟨FreeMonoid.ofList d' * (s * FreeMonoid.of i) * q, ?_,
          by rw [hp_fac]; simp only [mul_assoc]⟩
        intro a ha; apply hv_gt a; rw [hR]
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.mem_append,
          List.mem_singleton] at ha
        simp only [List.mem_append, List.mem_cons]; tauto
  · cases d with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hd_eq; exact absurd hd_eq.1 (ne_of_gt hmi)
    | cons x d' =>
      simp only [List.cons_append, List.cons.injEq] at hd_eq; rcases hd_eq with ⟨hx, hd'⟩; subst hx
      rcases List.append_eq_append_iff.mp hd' with ⟨e, hd'_eq, he_eq⟩ | ⟨e, hs_eq, he_eq⟩
      · cases e with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he_eq; exact absurd he_eq.1 (ne_of_gt hmi)
        | cons y e' =>
          simp only [List.cons_append, List.cons.injEq] at he_eq; rcases he_eq with ⟨hy, _⟩
          subst hy; exfalso
          have hu₀_fac : u₀ = p * (FreeMonoid.of i * s * FreeMonoid.of i) * FreeMonoid.ofList e' :=
            FreeMonoid.ext (by simp [hu_eq, hd'_eq])
          rcases hbranch with ⟨hs, _⟩ | ⟨hs, _⟩
          · obtain ⟨⟨j, hj, hij⟩, _⟩ := (isCanonicalWord_iff.mp hu₀) i _ _ _ hu₀_fac
            exact lt_asymm hij (hs j hj)
          · obtain ⟨_, ⟨k, hk, hki⟩⟩ := (isCanonicalWord_iff.mp hu₀) i _ _ _ hu₀_fac
            exact lt_asymm hki (hs k hk)
      · cases e with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he_eq; exact absurd he_eq.1 (ne_of_lt hmi)
        | cons y e' =>
          simp only [List.cons_append, List.cons.injEq] at he_eq; rcases he_eq with ⟨hy, hR⟩
          subst hy
          have hm_in_s : m ∈ s.toList := hs_eq ▸ List.mem_append_right _ List.mem_cons_self
          rcases hbranch with ⟨_, rfl⟩ | ⟨hs, _⟩
          · refine ⟨FreeMonoid.ofList (e' ++ q.toList), ?_, FreeMonoid.ext (by simp [hs_eq, hu_eq])⟩
            intro a ha; rw [FreeMonoid.toList_ofList, List.mem_append] at ha
            apply hv_gt a; rw [hR]
            exact ha.elim (List.mem_append_left _) fun h ↦
              List.mem_append_right _ (List.mem_cons_of_mem i h)
          · exact absurd (hs m hm_in_s) (not_lt_of_gt hmi)

private lemma can_prefix_of_forall_gt {u₀ v₀ : FreeMonoid α} {m : α}
    (hu₀ : IsCanonicalWord u₀) (hu₀_gt : ∀ a ∈ u₀.toList, m < a)
    (hv₀_gt : ∀ a ∈ v₀.toList, m < a) :
    ∃ v₀' : FreeMonoid α, (∀ a ∈ v₀'.toList, m < a) ∧
      can (u₀ * FreeMonoid.of m * v₀) = u₀ * FreeMonoid.of m * v₀' := by
  have hred := stepsTo_can (u₀ * FreeMonoid.of m * v₀)
  rw [stepsTo_def] at hred
  generalize can (u₀ * FreeMonoid.of m * v₀) = t at hred
  induction hred with
  | refl => exact ⟨v₀, hv₀_gt, rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨v₁, hv₁_gt, rfl⟩
    rw [← step_def] at hstep
    exact step_prefix_of_forall_gt hu₀ hu₀_gt hv₁_gt hstep

private lemma eq_of_mul_of_mul_eq_of_forall_gt {u₁ v₁ u₂ v₂ : FreeMonoid α} {m : α}
    (hu₁ : ∀ a ∈ u₁.toList, m < a) (hu₂ : ∀ a ∈ u₂.toList, m < a)
    (heq : u₁ * FreeMonoid.of m * v₁ = u₂ * FreeMonoid.of m * v₂) : u₁ = u₂ := by
  have hL : u₁.toList ++ m :: v₁.toList = u₂.toList ++ m :: v₂.toList := by
    simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.append_assoc] using congr_arg FreeMonoid.toList heq
  rcases List.append_eq_append_iff.mp hL with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
  · cases c with
    | nil => exact FreeMonoid.ext (by simpa using h1.symm)
    | cons x c' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rcases h2 with ⟨hx, _⟩; subst hx
      exact absurd (hu₂ m (h1 ▸ List.mem_append_right _ List.mem_cons_self)) (lt_irrefl m)
  · cases c with
    | nil => exact FreeMonoid.ext (by simpa using h1)
    | cons x c' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rcases h2 with ⟨hx, _⟩; subst hx
      exact absurd (hu₁ m (h1 ▸ List.mem_append_right _ List.mem_cons_self)) (lt_irrefl m)

/-- **Kudryavtseva–Mazorchuk Classification of Idempotents**: every idempotent element
`x : KiselmanMonoid α` equals `idem x.content`. -/
theorem eq_idem_content_of_isIdempotentElem {x : KiselmanMonoid α}
    (hx : IsIdempotentElem x) : x = idem x.content := by
  suffices ∀ (n : ℕ) (x : KiselmanMonoid α),
      IsIdempotentElem x → x.content.card = n → x = idem x.content from
    this x.content.card x hx rfl
  intro n
  induction n with
  | zero =>
    intro x _ hn
    have h0 : x.content = ∅ := Finset.card_eq_zero.mp hn
    rw [h0, idem_empty]; exact content_eq_empty_iff.mp h0
  | succ n ih =>
    intro x hx hn
    have hX : x.content.Nonempty := Finset.card_pos.mp (by omega)
    let m := x.content.min' hX
    have hm_in_X : m ∈ x.content := x.content.min'_mem hX
    have hw_can : IsCanonicalWord x.toCanonicalWord := isCanonicalWord_toCanonicalWord x
    have hm_mem : m ∈ x.toCanonicalWord.toList := mem_content_iff.mp hm_in_X
    have hm_le : ∀ a ∈ x.toCanonicalWord.toList, m ≤ a :=
      fun a ha ↦ x.content.min'_le a (mem_content_iff.mpr ha)
    obtain ⟨w₁, w₂, hw_eq, hw₁_gt, hw₂_gt⟩ := split_canonical_at_min hw_can hm_mem hm_le
    have hw₁_can : IsCanonicalWord w₁ := (hw_eq ▸ hw_can).of_mul_left.of_mul_left
    have hw₂w₁_gt : ∀ j ∈ (w₂ * w₁).toList, m < j := fun j hj ↦ by
      rw [FreeMonoid.toList_mul, List.mem_append] at hj
      exact hj.elim (hw₂_gt j) (hw₁_gt j)
    have hshort : mk x.toCanonicalWord = mk (w₁ * w₂ * w₁ * FreeMonoid.of m * w₂) := by
      calc
        mk x.toCanonicalWord = x := mk_toCanonicalWord x
        _ = x * x := hx.eq.symm
        _ = mk x.toCanonicalWord * mk x.toCanonicalWord := by rw [mk_toCanonicalWord]
        _ = mk w₁ * (of m * mk (w₂ * w₁) * of m) * mk w₂ := by
              rw [hw_eq]; simp only [map_mul, mk_of, mul_assoc]
        _ = mk w₁ * (mk (w₂ * w₁) * of m) * mk w₂ := by
              rw [of_mul_mk_mul_of_of_forall_gt hw₂w₁_gt]
        _ = mk (w₁ * w₂ * w₁ * FreeMonoid.of m * w₂) := by simp only [map_mul, mk_of, mul_assoc]
    let u₀ := can (w₁ * w₂ * w₁)
    have hu₀_gt : ∀ a ∈ u₀.toList, m < a := fun a ha ↦ by
      rw [mem_can_toList_iff, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
        List.mem_append, List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      exacts [hw₁_gt a ha, hw₂_gt a ha, hw₁_gt a ha]
    have hcan_eq : x.toCanonicalWord = can (u₀ * FreeMonoid.of m * w₂) := by
      calc
        x.toCanonicalWord = can x.toCanonicalWord := hw_can.can_eq_self.symm
        _ = can ((w₁ * w₂ * w₁) * (FreeMonoid.of m * w₂)) := by
              simpa only [mul_assoc] using mk_eq_mk_iff_can_eq.mp hshort
        _ = can (u₀ * (FreeMonoid.of m * w₂)) := (can_mul_can_left _ _).symm
        _ = can (u₀ * FreeMonoid.of m * w₂) := by rw [mul_assoc]
    obtain ⟨_, _, hv₀'⟩ := can_prefix_of_forall_gt (isCanonicalWord_can _) hu₀_gt hw₂_gt
    have hu₀_eq_w₁ : u₀ = w₁ :=
      (eq_of_mul_of_mul_eq_of_forall_gt hw₁_gt hu₀_gt (hw_eq.symm.trans (hcan_eq.trans hv₀'))).symm
    have hmk_w₁ : mk w₁ * mk w₂ * mk w₁ = mk w₁ := by
      rw [← map_mul, ← map_mul]
      exact mk_eq_mk_iff_can_eq.mpr (hu₀_eq_w₁.trans hw₁_can.can_eq_self.symm)
    have hy_idem : IsIdempotentElem (mk (w₁ * w₂)) := by
      change mk (w₁ * w₂) * mk (w₁ * w₂) = mk (w₁ * w₂)
      calc
        mk (w₁ * w₂) * mk (w₁ * w₂)
            = (mk w₁ * mk w₂ * mk w₁) * mk w₂ := by simp only [map_mul, mul_assoc]
        _ = mk w₁ * mk w₂ := by rw [hmk_w₁]
        _ = mk (w₁ * w₂) := (map_mul mk w₁ w₂).symm
    have hy_content : (mk (w₁ * w₂)).content = x.content.erase m := by
      ext a
      rw [content_mk, List.mem_toFinset, FreeMonoid.toList_mul, List.mem_append,
        Finset.mem_erase, mem_content_iff, hw_eq]
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.mem_append,
        List.mem_singleton, or_assoc]
      exact ⟨by rintro (ha | ha)
                exacts [⟨ne_of_gt (hw₁_gt a ha), Or.inl ha⟩,
                  ⟨ne_of_gt (hw₂_gt a ha), Or.inr (Or.inr ha)⟩],
        by rintro ⟨hne, ha | rfl | ha⟩
           exacts [Or.inl ha, absurd rfl hne, Or.inr ha]⟩
    have hy_card : (mk (w₁ * w₂)).content.card = n := by
      rw [hy_content, Finset.card_erase_of_mem hm_in_X, hn, Nat.add_sub_cancel]
    have hy_eq : mk (w₁ * w₂) = idem (x.content.erase m) := by
      simpa only [hy_content] using ih (mk (w₁ * w₂)) hy_idem hy_card
    have hw₁_sub : (mk w₁).content ⊆ x.content.erase m := by
      rw [← hy_content, content_mk, content_mk]
      intro a ha; rw [List.mem_toFinset] at ha ⊢; rw [FreeMonoid.toList_mul]
      exact List.mem_append_left _ ha
    have hmk_w₁_idem : mk w₁ = idem (x.content.erase m) := by
      calc
        mk w₁ = (mk w₁ * mk w₂) * mk w₁ := hmk_w₁.symm
        _ = mk (w₁ * w₂) * mk w₁ := by rw [map_mul]
        _ = idem (x.content.erase m) * mk w₁ := by rw [hy_eq]
        _ = idem (x.content.erase m) := idem_mul_of_subset hw₁_sub
    have hw₁_eq : w₁ = idemWord (x.content.erase m) := by
      calc
        w₁ = can w₁ := hw₁_can.can_eq_self.symm
        _ = (mk w₁).toCanonicalWord := rfl
        _ = (idem (x.content.erase m)).toCanonicalWord := by rw [hmk_w₁_idem]
        _ = idemWord (x.content.erase m) := toCanonicalWord_idem _
    have hm_gt_erase : ∀ a ∈ x.content.erase m, m < a := fun a ha ↦
      lt_of_le_of_ne (x.content.min'_le a (Finset.mem_of_mem_erase ha))
        (Finset.ne_of_mem_erase ha).symm
    have hw_idem_mul : x.toCanonicalWord = idemWord x.content * w₂ := by
      rw [hw_eq, hw₁_eq, ← idemWord_insert_of_forall_gt hm_gt_erase,
        Finset.insert_erase hm_in_X]
    have hw₂_mem : ∀ a ∈ w₂.toList, a ∈ x.content := fun a ha ↦ by
      rw [mem_content_iff, hw_eq, FreeMonoid.toList_mul]
      exact List.mem_append_right _ ha
    have hw₂_one : w₂ = 1 :=
      (isCanonicalWord_idemWord_mul_iff hw₂_mem).mp (hw_idem_mul ▸ hw_can)
    calc
      x = mk x.toCanonicalWord := (mk_toCanonicalWord x).symm
      _ = mk (idemWord x.content) := by rw [hw_idem_mul, hw₂_one, mul_one]
      _ = idem x.content := rfl

/-- An element `x : KiselmanMonoid α` is idempotent if and only if `x = idem x.content`. -/
theorem isIdempotentElem_iff_eq_idem_content {x : KiselmanMonoid α} :
    IsIdempotentElem x ↔ x = idem x.content :=
  ⟨eq_idem_content_of_isIdempotentElem, fun h ↦ h ▸ isIdempotentElem_idem x.content⟩

/-- An element `x : KiselmanMonoid α` is idempotent if and only if `x = idem X` for some
`X : Finset α`. -/
theorem isIdempotentElem_iff {x : KiselmanMonoid α} :
    IsIdempotentElem x ↔ ∃ X : Finset α, x = idem X :=
  ⟨fun hx ↦ ⟨x.content, eq_idem_content_of_isIdempotentElem hx⟩,
    fun ⟨X, hX⟩ ↦ hX ▸ isIdempotentElem_idem X⟩

/-- Canonical bijection between `Finset α` and the subtype of idempotents of `KiselmanMonoid α`,
sending `X ↦ idem X` with inverse `x ↦ x.1.content`. -/
@[expose]
noncomputable def idemEquiv : Finset α ≃ {x : KiselmanMonoid α // IsIdempotentElem x} where
  toFun X := ⟨idem X, isIdempotentElem_idem X⟩
  invFun x := x.val.content
  left_inv X := content_idem X
  right_inv x := Subtype.ext (eq_idem_content_of_isIdempotentElem x.property).symm

/-- Definitional unfolding of `KiselmanMonoid.idemEquiv`. -/
theorem idemEquiv_def (X : Finset α) : idemEquiv X = ⟨idem X, isIdempotentElem_idem X⟩ := rfl

/-- Underlying element of `idemEquiv X` is `idem X`. -/
@[simp, grind =] theorem coe_idemEquiv_apply (X : Finset α) :
    (idemEquiv X : KiselmanMonoid α) = idem X := rfl

/-- Inverse of `idemEquiv` sends an idempotent `x` to `x.1.content`. -/
@[simp, grind =] theorem idemEquiv_symm_apply (x : {x : KiselmanMonoid α // IsIdempotentElem x}) :
    idemEquiv.symm x = x.val.content := rfl

/-- Over a finite linearly ordered alphabet `α`, `KiselmanMonoid α` has `2 ^ Fintype.card α`
idempotents. -/
theorem natCard_idempotents [Fintype α] :
    Nat.card {x : KiselmanMonoid α // IsIdempotentElem x} = 2 ^ Fintype.card α := by
  rw [Nat.card_congr idemEquiv.symm, Nat.card_eq_fintype_card, Fintype.card_finset]

end IdempotentClassification

/-! ### Section 4: Multiplicative Irreducibles and Order Recovery -/

section IrreducibilityAndOrder
variable {α : Type u} [LinearOrder α]

/-- The canonical generator map `of : α → KiselmanMonoid α` is injective. -/
theorem of_injective : Function.Injective (of (α := α)) := fun _ _ h ↦
  Finset.singleton_injective (by simpa only [content_of] using congr_arg content h)

/-- Equality characterization for generators `of i = of j ↔ i = j`. -/
@[simp, grind =] theorem of_inj {i j : α} : of i = of j ↔ i = j := of_injective.eq_iff

/-- Every generator `of i` is distinct from `1 : KiselmanMonoid α`. -/
@[simp] theorem of_ne_one (i : α) : of i ≠ 1 := fun h ↦ by
  have hc := congr_arg content h; simp at hc

/-- A product `x * y` in `KiselmanMonoid α` equals `1` if and only if `x = 1` and `y = 1`. -/
theorem mul_eq_one_iff {x y : KiselmanMonoid α} : x * y = 1 ↔ x = 1 ∧ y = 1 := by
  rw [← content_eq_empty_iff, content_mul, Finset.union_eq_empty, content_eq_empty_iff,
    content_eq_empty_iff]

/-- Left factor non-unit preservation: `x ≠ 1` implies `x * y ≠ 1` in `KiselmanMonoid α`. -/
theorem mul_ne_one_of_left {x y : KiselmanMonoid α} (hx : x ≠ 1) : x * y ≠ 1 :=
  fun h ↦ hx (mul_eq_one_iff.mp h).1

/-- Right factor non-unit preservation: `y ≠ 1` implies `x * y ≠ 1` in `KiselmanMonoid α`. -/
theorem mul_ne_one_of_right {x y : KiselmanMonoid α} (hy : y ≠ 1) : x * y ≠ 1 :=
  fun h ↦ hy (mul_eq_one_iff.mp h).2

end IrreducibilityAndOrder

section NonunitsSubsemigroup

/-- Subsemigroup `K_α \ {1}` of non-identity elements of `KiselmanMonoid α`. -/
@[expose]
def nonunitsSubsemigroup (α : Type u) [LinearOrder α] : Subsemigroup (KiselmanMonoid α) where
  carrier := {x | x ≠ 1}
  mul_mem' hx _ := mul_ne_one_of_left hx

/-- Definitional unfolding of the carrier of `KiselmanMonoid.nonunitsSubsemigroup`. -/
theorem nonunitsSubsemigroup_def (α : Type u) [LinearOrder α] :
    (nonunitsSubsemigroup α).carrier = {x | x ≠ 1} := rfl

/-- Underlying set of `KiselmanMonoid.nonunitsSubsemigroup` is `{x | x ≠ 1}`. -/
@[simp] theorem coe_nonunitsSubsemigroup (α : Type u) [LinearOrder α] :
    (nonunitsSubsemigroup α : Set (KiselmanMonoid α)) = {x | x ≠ 1} := rfl

/-- Membership characterization for `KiselmanMonoid.nonunitsSubsemigroup`. -/
@[simp, grind =] theorem mem_nonunitsSubsemigroup_iff {α : Type u} [LinearOrder α]
    {x : KiselmanMonoid α} : x ∈ nonunitsSubsemigroup α ↔ x ≠ 1 := Iff.rfl

end NonunitsSubsemigroup

section SingletonAndIrreducibles
variable {α : Type u} [LinearOrder α]

/-- Every element `x : KiselmanMonoid α` with `x.content ⊆ {i}` equals either `1` or `of i`. -/
theorem eq_one_or_eq_of_of_content_subset_singleton {x : KiselmanMonoid α} {i : α}
    (hx : x.content ⊆ {i}) : x = 1 ∨ x = of i := by
  have hw_mem : ∀ a ∈ x.toCanonicalWord.toList, a = i := fun a ha ↦
    Finset.mem_singleton.mp (hx (mem_content_iff.mpr ha))
  cases hL : x.toCanonicalWord.toList with
  | nil =>
    left
    have hw_one : x.toCanonicalWord = 1 := FreeMonoid.ext hL
    rw [← mk_toCanonicalWord x, hw_one, map_one]
  | cons a tl =>
    have ha : a = i := hw_mem a (hL ▸ List.mem_cons_self)
    cases tl with
    | nil =>
      right
      have hw_of : x.toCanonicalWord = FreeMonoid.of i := FreeMonoid.ext (by rw [hL, ha]; rfl)
      rw [← mk_toCanonicalWord x, hw_of, mk_of]
    | cons b tl' =>
      exfalso
      have hb : b = i := hw_mem b (hL ▸ List.mem_cons_of_mem a List.mem_cons_self)
      have hfac : x.toCanonicalWord =
          1 * (FreeMonoid.of i * 1 * FreeMonoid.of i) * FreeMonoid.ofList tl' :=
        FreeMonoid.ext (by rw [hL, ha, hb]; rfl)
      obtain ⟨⟨j, hj, _⟩, _⟩ :=
        (isCanonicalWord_iff.mp (isCanonicalWord_toCanonicalWord x)) i _ _ _ hfac
      simp at hj

/-- Characterization of elements whose content lies in `{i}`. -/
theorem content_subset_singleton_iff {x : KiselmanMonoid α} {i : α} :
    x.content ⊆ {i} ↔ x = 1 ∨ x = of i :=
  ⟨eq_one_or_eq_of_of_content_subset_singleton, by rintro (rfl | rfl) <;> simp⟩

/-- **Intrinsic characterization of canonical generators**: `z : KiselmanMonoid α` belongs to
`Set.range of` if and only if `z ≠ 1` and `z` is multiplicatively irreducible (`x * y = z` implies
`x = z ∨ y = z`). -/
theorem isMulIrreducible_iff_mem_range_of {z : KiselmanMonoid α} :
    (z ≠ 1 ∧ ∀ x y : KiselmanMonoid α, x * y = z → x = z ∨ y = z) ↔
      z ∈ Set.range (of (α := α)) := by
  constructor
  · rintro ⟨hz1, hirr⟩
    cases hL : z.toCanonicalWord.toList with
    | nil =>
      have hw_one : z.toCanonicalWord = 1 := FreeMonoid.ext hL
      exact absurd ((mk_toCanonicalWord z).symm.trans (by rw [hw_one, map_one])) hz1
    | cons i tl =>
      cases tl with
      | nil =>
        have hw_of : z.toCanonicalWord = FreeMonoid.of i := FreeMonoid.ext hL
        exact ⟨i, by rw [← mk_toCanonicalWord z, hw_of, mk_of]⟩
      | cons b tl' =>
        let u := FreeMonoid.ofList (b :: tl')
        have hw_fac : z.toCanonicalWord = FreeMonoid.of i * u :=
          FreeMonoid.ext (by
            simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] using
              hL)
        have hu_can : IsCanonicalWord u :=
          (hw_fac ▸ isCanonicalWord_toCanonicalWord z).of_mul_right
        have hprod : of i * mk u = z := by
          rw [← mk_of, ← map_mul, ← hw_fac, mk_toCanonicalWord]
        rcases hirr (of i) (mk u) hprod with hiz | huz
        · exact ⟨i, hiz⟩
        · exfalso
          have hu_eq : u = z.toCanonicalWord := by
            calc
              u = can u := hu_can.can_eq_self.symm
              _ = (mk u).toCanonicalWord := rfl
              _ = z.toCanonicalWord := by rw [huz]
          have hlen := congr_arg (fun v : FreeMonoid α ↦ v.toList.length) hu_eq
          have hu_len : u.toList.length = tl'.length + 1 := List.length_cons
          rw [hu_len, hL, List.length_cons, List.length_cons] at hlen; omega
  · rintro ⟨i, rfl⟩
    refine ⟨of_ne_one i, fun x y hxy ↦ ?_⟩
    have hc : x.content ∪ y.content = {i} := by
      simpa only [content_mul, content_of] using congr_arg content hxy
    rcases eq_one_or_eq_of_of_content_subset_singleton (Finset.subset_union_left.trans hc.le) with
      rfl | rfl <;>
      rcases eq_one_or_eq_of_of_content_subset_singleton (Finset.subset_union_right.trans hc.le)
        with rfl | rfl
    · simp only [mul_one] at hxy; exact absurd hxy.symm (of_ne_one i)
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl

/-- Three-way equivalence characterizing canonical generators among non-identity elements of
`KiselmanMonoid α`. -/
theorem mem_range_of_tfae {z : KiselmanMonoid α} (hz : z ≠ 1) :
    List.TFAE [z ∈ Set.range (of (α := α)),
      ∀ x y : KiselmanMonoid α, x * y = z → x = z ∨ y = z,
      ∀ x y : KiselmanMonoid α, x ≠ 1 → y ≠ 1 → x * y = z → x = z ∨ y = z] := by
  tfae_have 1 ↔ 2 := ⟨fun h ↦ (isMulIrreducible_iff_mem_range_of.mpr h).2,
    fun h ↦ isMulIrreducible_iff_mem_range_of.mp ⟨hz, h⟩⟩
  tfae_have 2 → 3 := fun h x y _ _ hxy ↦ h x y hxy
  tfae_have 3 → 2 := fun h x y hxy ↦ by
    by_cases hx : x = 1
    · subst hx; exact Or.inr (by simpa only [one_mul] using hxy)
    · by_cases hy : y = 1
      · subst hy; exact Or.inl (by simpa only [mul_one] using hxy)
      · exact h x y hx hy hxy
  tfae_finish

private lemma isCanonicalWord_of_mul_of_of_ne {i j : α} (hij : i ≠ j) :
    IsCanonicalWord (FreeMonoid.of i * FreeMonoid.of j) :=
  isCanonicalWord_of_nodup (by simp [hij])

private lemma of_mul_of_ne_of_lt {i j : α} (hij : i < j) : of j * of i ≠ of i * of j := fun heq ↦ by
  rw [← mk_of, ← mk_of, ← map_mul, ← map_mul, mk_eq_mk_iff_can_eq,
    (isCanonicalWord_of_mul_of_of_ne (ne_of_gt hij)).can_eq_self,
    (isCanonicalWord_of_mul_of_of_ne (ne_of_lt hij)).can_eq_self] at heq
  have hL := congr_arg FreeMonoid.toList heq
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at hL
  exact absurd hL.1 (ne_of_gt hij)

/-- **Intrinsic order recovery (right-deletion form)**: `of i * of j * of i = of i * of j` holds in
`KiselmanMonoid α` if and only if `j ≤ i`. -/
theorem of_mul_of_mul_of_eq_of_mul_of_iff {i j : α} :
    of i * of j * of i = of i * of j ↔ j ≤ i :=
  ⟨fun h ↦ le_of_not_gt fun hij ↦
      of_mul_of_ne_of_lt hij ((of_mul_of_mul_of_of_lt hij).symm.trans h),
    fun h ↦ (eq_or_lt_of_le h).elim (fun heq ↦ by subst heq; simp) of_mul_of_mul_of_of_gt⟩

/-- **Intrinsic order recovery (left-deletion form)**: `of j * of i * of j = of i * of j` holds in
`KiselmanMonoid α` if and only if `j ≤ i`. -/
theorem of_mul_of_mul_of_eq_of_mul_of_iff' {i j : α} :
    of j * of i * of j = of i * of j ↔ j ≤ i :=
  ⟨fun h ↦ le_of_not_gt fun hij ↦
      of_mul_of_ne_of_lt hij ((of_mul_of_mul_of_of_gt hij).symm.trans h),
    fun h ↦ (eq_or_lt_of_le h).elim (fun heq ↦ by subst heq; simp) of_mul_of_mul_of_of_lt⟩

end SingletonAndIrreducibles

/-! ### Section 5: Automorphism and Antiautomorphism Rigidity -/

section AutomorphismRigidity
variable {α : Type u} [LinearOrder α]

private lemma mulEquiv_of_mem_range (σ : KiselmanMonoid α ≃* KiselmanMonoid α) (i : α) :
    σ (of i) ∈ Set.range (of (α := α)) := by
  rw [← isMulIrreducible_iff_mem_range_of]
  refine ⟨fun h1 ↦ of_ne_one i (σ.injective (h1.trans (map_one σ).symm)), fun x y hxy ↦ ?_⟩
  have hsymm : σ.symm x * σ.symm y = of i := by rw [← map_mul, hxy, σ.symm_apply_apply]
  rcases (isMulIrreducible_iff_mem_range_of.mpr ⟨i, rfl⟩).2 (σ.symm x) (σ.symm y) hsymm with h | h
  · exact Or.inl (by rw [← σ.apply_symm_apply x, h])
  · exact Or.inr (by rw [← σ.apply_symm_apply y, h])

/-- Every semigroup/monoid automorphism `σ : KiselmanMonoid α ≃* KiselmanMonoid α` is induced via
`mapOrderIso` by an order automorphism `π : α ≃o α`. -/
theorem exists_orderIso_eq_mapOrderIso (σ : KiselmanMonoid α ≃* KiselmanMonoid α) :
    ∃ π : α ≃o α, σ = mapOrderIso π := by
  classical
  let toF : KiselmanMonoid α ≃* KiselmanMonoid α → α → α :=
    fun τ i ↦ Classical.choose (mulEquiv_of_mem_range τ i)
  have htoF : ∀ (τ : KiselmanMonoid α ≃* KiselmanMonoid α) (i : α), of (toF τ i) = τ (of i) :=
    fun τ i ↦ Classical.choose_spec (mulEquiv_of_mem_range τ i)
  let e : α ≃ α :=
    { toFun := toF σ
      invFun := toF σ.symm
      left_inv := fun i ↦ of_injective (by rw [htoF, htoF, σ.symm_apply_apply])
      right_inv := fun i ↦ of_injective (by rw [htoF, htoF, σ.apply_symm_apply]) }
  have hmrel : ∀ {j i : α}, e j ≤ e i ↔ j ≤ i := fun {j i} ↦ by
    change toF σ j ≤ toF σ i ↔ j ≤ i
    rw [← of_mul_of_mul_of_eq_of_mul_of_iff, ← of_mul_of_mul_of_eq_of_mul_of_iff,
      htoF, htoF, ← map_mul, ← map_mul, σ.apply_eq_iff_eq]
  exact ⟨{ toEquiv := e, map_rel_iff' := hmrel },
    MulEquiv.toMonoidHom_injective (hom_ext fun i ↦ (htoF σ i).symm)⟩

private lemma orderIso_eq_refl [Finite α] (π : α ≃o α) : π = OrderIso.refl α := by
  cases nonempty_fintype α
  have hlt_card : ∀ {x y : α}, x < y →
      (Finset.univ.filter (· < x)).card < (Finset.univ.filter (· < y)).card := fun {x y} hxy ↦
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans hxy⟩,
        fun heq ↦ by
          have hx : x ∈ Finset.univ.filter (· < y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
          rw [← heq, Finset.mem_filter] at hx; exact lt_irrefl x hx.2⟩)
  ext a
  have hmap : (Finset.univ.filter (· < a)).map π.toEquiv.toEmbedding =
      Finset.univ.filter (· < π a) := by
    ext x
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
    exact π.symm_apply_lt
  have hcard : (Finset.univ.filter (· < a)).card = (Finset.univ.filter (· < π a)).card := by
    rw [← hmap, Finset.card_map]
  exact (lt_trichotomy (π a) a).elim (fun h ↦ absurd hcard (ne_of_gt (hlt_card h)))
    fun h ↦ h.elim id fun h ↦ absurd hcard (ne_of_lt (hlt_card h))

/-- **Kudryavtseva–Mazorchuk Automorphism Rigidity**: over a finite linearly ordered alphabet `α`,
`MulEquiv.refl` is the sole semigroup/monoid automorphism of `KiselmanMonoid α`. -/
theorem eq_refl_of_mulEquiv [Finite α] (σ : KiselmanMonoid α ≃* KiselmanMonoid α) :
    σ = MulEquiv.refl (KiselmanMonoid α) := by
  obtain ⟨π, rfl⟩ := exists_orderIso_eq_mapOrderIso σ
  rw [orderIso_eq_refl π, mapOrderIso_refl]

/-- Over a finite linearly ordered alphabet `α`, the automorphism group
`KiselmanMonoid α ≃* KiselmanMonoid α` is trivial (`Unique`). -/
instance instUniqueMulEquiv [Finite α] : Unique (KiselmanMonoid α ≃* KiselmanMonoid α) where
  default := MulEquiv.refl (KiselmanMonoid α)
  uniq := eq_refl_of_mulEquiv

end AutomorphismRigidity

section FinAntiAutomorphismRigidity

/-- **Kudryavtseva–Mazorchuk Antiautomorphism Rigidity**: `finAntiEquiv n` is the unique
semigroup/monoid antiautomorphism of `KiselmanMonoid (Fin n)`. -/
theorem eq_finAntiEquiv {n : ℕ}
    (τ : KiselmanMonoid (Fin n) ≃* (KiselmanMonoid (Fin n))ᵐᵒᵖ) :
    τ = finAntiEquiv n := by
  have h := eq_refl_of_mulEquiv ((finAntiEquiv n).trans τ.symm)
  ext x
  have hx : τ.symm (finAntiEquiv n x) = x := DFunLike.congr_fun h x
  exact ((τ.apply_symm_apply (finAntiEquiv n x)).symm.trans (congr_arg τ hx)).symm

/-- `KiselmanMonoid (Fin n)` admits a unique antiautomorphism, namely `finAntiEquiv n`. -/
instance instUniqueFinAntiEquiv (n : ℕ) :
    Unique (KiselmanMonoid (Fin n) ≃* (KiselmanMonoid (Fin n))ᵐᵒᵖ) where
  default := finAntiEquiv n
  uniq := eq_finAntiEquiv

end FinAntiAutomorphismRigidity

end PaperLib.KiselmanMonoid
