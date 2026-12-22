module

public import PaperLib.Algebra.OreExtension.SkewPBW.Basic

import Mathlib.Order.PiLex
import Mathlib.Order.Prod.Lex.Basic

/-!
# Skew PBW Extensions: Graded Lexicographic Order, Total Degree, and Leading Terms

Graded lexicographic order `grLexLT` on multi-indices `Fin n → ℕ`, well-foundedness, total
degree `degree`, and leading-term extraction `exp`, `lm`, `lc`, `lt`, `grLexExp`, `grLexLm`,
`grLexLc`, `grLexLt` for skew Poincaré–Birkhoff–Witt extensions `SkewPBWExtension R A n`,
formalized under standard Lean axioms.

## Main declarations

- `SkewPBWExtension.totalDeg`, `SkewPBWExtension.grLexLT`,
  `SkewPBWExtension.wellFounded_grLexLT`, `SkewPBWExtension.grLexLinearOrder`: total degree,
  strict graded lexicographic order on `Fin n → ℕ`, its trichotomy/well-foundedness/translation
  compatibility, and the induced linear order.
- `SkewPBWExtension.degree`: total degree of elements of `A`, with support characterizations and
  additivity/scalar-multiplication bounds.
- `SkewPBWExtension.exp`, `SkewPBWExtension.lm`, `SkewPBWExtension.lc`, `SkewPBWExtension.lt`,
  `SkewPBWExtension.grLexExp`, `SkewPBWExtension.grLexLm`, `SkewPBWExtension.grLexLc`,
  `SkewPBWExtension.grLexLt`: leading exponent, leading monomial, leading coefficient, and leading
  term with respect to an arbitrary linear order and specifically `grLexLinearOrder n`.

## References

* Karol Herrera, Sebastián Higuera, Andrés Rubiano, *On the annihilator condition for skew PBW
  extensions*, arXiv:2509.09220 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace SkewPBWExtension

section GradedLex

/-- Total degree `|α| = ∑ i : Fin n, α i` of a multi-index `α : Fin n → ℕ`. -/
def totalDeg {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, α i

/-- Definitional unfolding of `SkewPBWExtension.totalDeg`. -/
theorem totalDeg_def {n : ℕ} (α : Fin n → ℕ) : totalDeg α = ∑ i : Fin n, α i := by
  rw [totalDeg]

/-- Total degree of `0 : Fin n → ℕ` is `0`. -/
@[simp, grind =]
theorem totalDeg_zero {n : ℕ} : totalDeg (0 : Fin n → ℕ) = 0 := by
  simp [totalDeg]

/-- Total degree is additive on multi-indices. -/
@[simp, grind =]
theorem totalDeg_add {n : ℕ} (α β : Fin n → ℕ) :
    totalDeg (α + β) = totalDeg α + totalDeg β := by
  simp [totalDeg, Finset.sum_add_distrib]

/-- Total degree of `Pi.single i k` is `k`. -/
@[simp, grind =]
theorem totalDeg_single {n : ℕ} (i : Fin n) (k : ℕ) :
    totalDeg (Pi.single i k) = k := by
  simp [totalDeg]

/-- A multi-index has total degree `0` iff it is `0`. -/
@[simp, grind =]
theorem totalDeg_eq_zero_iff {n : ℕ} {α : Fin n → ℕ} :
    totalDeg α = 0 ↔ α = 0 := by
  rw [totalDeg, Finset.sum_eq_zero_iff]
  simp [funext_iff]

/-- Strict graded lexicographic order on `Fin n → ℕ`. -/
def grLexLT {n : ℕ} (α β : Fin n → ℕ) : Prop :=
  totalDeg α < totalDeg β ∨
    (totalDeg α = totalDeg β ∧ ∃ k : Fin n, (∀ j : Fin n, j < k → α j = β j) ∧ α k < β k)

/-- Characterization of `SkewPBWExtension.grLexLT`. -/
theorem grLexLT_iff {n : ℕ} (α β : Fin n → ℕ) :
    grLexLT α β ↔
      totalDeg α < totalDeg β ∨
        (totalDeg α = totalDeg β ∧
          ∃ k : Fin n, (∀ j : Fin n, j < k → α j = β j) ∧ α k < β k) :=
  Iff.rfl

/-- Graded lexicographic strict order is irreflexive. -/
theorem grLexLT_irrefl {n : ℕ} (α : Fin n → ℕ) : ¬ grLexLT α α := by
  rintro (h | ⟨_, k, _, hk⟩) <;> omega

/-- Graded lexicographic strict order is transitive. -/
theorem grLexLT_trans {n : ℕ} {α β γ : Fin n → ℕ} :
    grLexLT α β → grLexLT β γ → grLexLT α γ := by
  rintro (h1 | ⟨e1, k1, h1, hk1⟩) (h2 | ⟨e2, k2, h2, hk2⟩)
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · refine Or.inr ⟨e1.trans e2, ?_⟩
    rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
    · exact ⟨k1, fun j hj ↦ (h1 j hj).trans (h2 j (lt_trans hj hlt)),
        by rw [← h2 k1 hlt]; exact hk1⟩
    · exact ⟨k1, fun j hj ↦ (h1 j hj).trans (h2 j hj), lt_trans hk1 hk2⟩
    · exact ⟨k2, fun j hj ↦ (h1 j (lt_trans hj hgt)).trans (h2 j hj),
        by rw [h1 k2 hgt]; exact hk2⟩

/-- Graded lexicographic strict order satisfies trichotomy. -/
theorem grLexLT_trichotomous {n : ℕ} (α β : Fin n → ℕ) :
    grLexLT α β ∨ α = β ∨ grLexLT β α := by
  rcases lt_trichotomy (totalDeg α) (totalDeg β) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · by_cases hab : α = β
    · exact Or.inr (Or.inl hab)
    have hne : (Finset.univ.filter fun i : Fin n ↦ α i ≠ β i).Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let k := (Finset.univ.filter fun i : Fin n ↦ α i ≠ β i).min' hne
    have hk_ne : α k ≠ β k := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hk_min : ∀ j : Fin n, j < k → α j = β j := fun j hj ↦ by
      by_contra hne_j
      exact (not_le_of_gt hj)
        (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩))
    rcases lt_trichotomy (α k) (β k) with h1 | h2 | h3
    · exact Or.inl (Or.inr ⟨heq, k, hk_min, h1⟩)
    · exact absurd h2 hk_ne
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, k, fun j hj ↦ (hk_min j hj).symm, h3⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private theorem wellFounded_piLex :
    ∀ n : ℕ, WellFounded (Pi.Lex (ι := Fin n) (β := fun _ ↦ ℕ) (· < ·) (· < ·))
  | 0 => ⟨fun x ↦ ⟨x, fun _ ⟨i, _⟩ ↦ Fin.elim0 i⟩⟩
  | n + 1 => by
    let rN := Pi.Lex (ι := Fin n) (β := fun _ ↦ ℕ) (· < ·) (· < ·)
    let g : (Fin (n + 1) → ℕ) → ℕ × (Fin n → ℕ) := fun x ↦ (x 0, fun i ↦ x i.succ)
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) rN) g) ?_
      (InvImage.wf g (WellFounded.prod_lex wellFounded_lt (wellFounded_piLex n)))
    rintro x y ⟨k, hk, hlt⟩
    cases k using Fin.cases with
    | zero => exact Prod.Lex.left _ _ hlt
    | succ j =>
      change Prod.Lex (· < ·) rN (x 0, fun i ↦ x i.succ) (y 0, fun i ↦ y i.succ)
      rw [hk 0 (Fin.succ_pos j)]
      exact Prod.Lex.right (y 0) ⟨j, fun i hi ↦ hk i.succ (Fin.succ_lt_succ_iff.mpr hi), hlt⟩

/-- Graded lexicographic strict order on `Fin n → ℕ` is well-founded. -/
theorem wellFounded_grLexLT (n : ℕ) : WellFounded (grLexLT (n := n)) := by
  let rN := Pi.Lex (ι := Fin n) (β := fun _ ↦ ℕ) (· < ·) (· < ·)
  let f : (Fin n → ℕ) → ℕ × (Fin n → ℕ) := fun α ↦ (totalDeg α, α)
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) rN) f) ?_
    (InvImage.wf f (WellFounded.prod_lex wellFounded_lt (wellFounded_piLex n)))
  rintro α β (hlt | ⟨heq, k, hk, hlt⟩)
  · exact Prod.Lex.left _ _ hlt
  change Prod.Lex (· < ·) rN (totalDeg α, α) (totalDeg β, β)
  rw [heq]
  exact Prod.Lex.right (totalDeg β) ⟨k, hk, hlt⟩

/-- Graded lexicographic strict order is strictly compatible with right addition. -/
theorem grLexLT_add_right {n : ℕ} {α β : Fin n → ℕ} (h : grLexLT α β) (γ : Fin n → ℕ) :
    grLexLT (α + γ) (β + γ) := by
  rcases h with hlt | ⟨heq, k, hk, hlt⟩
  · exact Or.inl (by simpa [totalDeg_add] using Nat.add_lt_add_right hlt (totalDeg γ))
  · exact Or.inr ⟨by simp [totalDeg_add, heq], k, fun j hj ↦
      by simp [hk j hj], by simpa using Nat.add_lt_add_right hlt (γ k)⟩

/-- Graded lexicographic strict order is strictly compatible with left addition. -/
theorem grLexLT_add_left {n : ℕ} (γ : Fin n → ℕ) {α β : Fin n → ℕ} (h : grLexLT α β) :
    grLexLT (γ + α) (γ + β) := by
  simpa [add_comm] using grLexLT_add_right h γ

/-- If `α' + β' = α + β` and `grLexLT α' α`, then `grLexLT β β'`. -/
theorem grLexLT_of_add_eq_of_grLexLT {n : ℕ} {α α' β β' : Fin n → ℕ}
    (hsum : α' + β' = α + β) (hlt : grLexLT α' α) : grLexLT β β' := by
  have hdeg_sum : totalDeg α' + totalDeg β' = totalDeg α + totalDeg β := by
    rw [← totalDeg_add, ← totalDeg_add, hsum]
  rcases hlt with hdeg | ⟨heq, k, hk, hlt⟩
  · exact Or.inl (by omega)
  · refine Or.inr ⟨by omega, k, fun j hj ↦ ?_, ?_⟩
    · have hj' : α' j + β' j = α j + β j := congr_fun hsum j
      have hja : α' j = α j := hk j hj
      omega
    · have hk' : α' k + β' k = α k + β k := congr_fun hsum k
      omega

/-- Graded lexicographic order refines the total degree preorder. -/
theorem totalDeg_le_of_grLexLT {n : ℕ} {α β : Fin n → ℕ} (h : grLexLT α β) :
    totalDeg α ≤ totalDeg β := by
  rcases h with hlt | ⟨heq, _⟩ <;> omega

/-- The canonical graded lexicographic `LinearOrder` on `Fin n → ℕ`. -/
@[expose, reducible]
noncomputable def grLexLinearOrder (n : ℕ) : LinearOrder (Fin n → ℕ) :=
  let decEq : DecidableEq (Fin n → ℕ) := Classical.decEq _
  let decLT : DecidableRel (grLexLT (n := n)) := Classical.decRel _
  let leRel : (Fin n → ℕ) → (Fin n → ℕ) → Prop := fun α β ↦ α = β ∨ grLexLT α β
  let decLE : DecidableRel leRel := fun a b ↦ @instDecidableOr _ _ (decEq a b) (decLT a b)
  { le := leRel, lt := grLexLT, le_refl := fun _ ↦ Or.inl rfl
    le_trans := fun _ _ _ h1 h2 ↦ by
      rcases h1 with rfl | h1; · exact h2
      rcases h2 with rfl | h2 <;> [exact Or.inr h1; exact Or.inr (grLexLT_trans h1 h2)]
    le_antisymm := fun α _ h1 h2 ↦ by
      rcases h1 with rfl | h1; · rfl
      rcases h2 with rfl | h2 <;> [rfl; exact absurd (grLexLT_trans h1 h2) (grLexLT_irrefl α)]
    le_total := fun α β ↦ by
      rcases grLexLT_trichotomous α β with h | rfl | h <;>
        [exact Or.inl (Or.inr h); exact Or.inl (Or.inl rfl); exact Or.inr (Or.inr h)]
    lt_iff_le_not_ge := fun α _ ↦ by
      refine ⟨fun h ↦ ⟨Or.inr h, fun hge ↦ ?_⟩, fun ⟨hle, hnge⟩ ↦ ?_⟩
      · rcases hge with rfl | hgt <;> [exact grLexLT_irrefl _ h; exact grLexLT_irrefl _
          (grLexLT_trans h hgt)]
      · rcases hle with rfl | hlt <;> [exact absurd (Or.inl rfl) hnge; exact hlt]
    min := fun a b ↦ @ite _ (leRel a b) (decLE a b) a b
    max := fun a b ↦ @ite _ (leRel a b) (decLE a b) b a
    min_def := fun _ _ ↦ rfl, max_def := fun _ _ ↦ rfl
    compare := fun a b ↦ @ite _ (a = b) (decEq a b) Ordering.eq
      (@ite _ (grLexLT a b) (decLT a b) Ordering.lt Ordering.gt)
    compare_eq_compareOfLessAndEq := fun a b ↦ by
      dsimp only [compareOfLessAndEq]; by_cases hab : a = b
      · subst hab; simp [grLexLT_irrefl]
      · by_cases hlt : grLexLT a b <;> simp [hab, hlt]
    toDecidableLE := decLE, toDecidableEq := decEq, toDecidableLT := decLT }

end GradedLex

section DegreeAndLeading

variable {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}

/-- Total degree of `f : A` over the support of `E.coeff f`. -/
noncomputable def degree (E : SkewPBWExtension R A n) (f : A) : ℕ :=
  (E.coeff f).support.sup totalDeg

/-- Total degree of `0 : A` is `0`. -/
@[simp, grind =]
theorem degree_zero (E : SkewPBWExtension R A n) : E.degree 0 = 0 := by
  simp [degree]

/-- Characterization of `f = 0 ∨ E.degree f < m` via `(E.coeff f).support`. -/
theorem degree_lt_iff_forall_mem_support (E : SkewPBWExtension R A n) (f : A) {m : ℕ} :
    (f = 0 ∨ E.degree f < m) ↔ ∀ α ∈ (E.coeff f).support, totalDeg α < m := by
  refine ⟨fun h α hα ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | hdeg <;> [simp at hα; exact lt_of_le_of_lt (Finset.le_sup hα) hdeg]
  · by_cases hf : f = 0; · exact Or.inl hf
    obtain ⟨α₀, hα₀⟩ : (E.coeff f).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h0 ↦ hf ((E.coeff_eq_zero_iff f).mp h0)
    exact Or.inr ((Finset.sup_lt_iff (lt_of_le_of_lt (Nat.zero_le _) (h α₀ hα₀))).mpr h)

/-- Characterization of `E.degree f ≤ m` via `(E.coeff f).support`. -/
theorem degree_le_iff_forall_mem_support (E : SkewPBWExtension R A n) (f : A) {m : ℕ} :
    E.degree f ≤ m ↔ ∀ α ∈ (E.coeff f).support, totalDeg α ≤ m := by
  simp only [degree, Finset.sup_le_iff]

/-- Every exponent in `(E.coeff f).support` has total degree at most `E.degree f`. -/
theorem le_degree_of_mem_support (E : SkewPBWExtension R A n) {f : A} {α : Fin n → ℕ}
    (hα : α ∈ (E.coeff f).support) : totalDeg α ≤ E.degree f :=
  Finset.le_sup hα

/-- Coefficients at exponents of total degree strictly above `E.degree f` vanish. -/
theorem coeff_eq_zero_of_degree_lt (E : SkewPBWExtension R A n) {f : A} {α : Fin n → ℕ}
    (hα : E.degree f < totalDeg α) : E.coeff f α = 0 := by
  by_contra hne
  exact (not_le_of_gt hα) (E.le_degree_of_mem_support (Finsupp.mem_support_iff.mpr hne))

/-- Total degree of a sum is at most the maximum of the total degrees. -/
theorem degree_add_le (E : SkewPBWExtension R A n) (f g : A) :
    E.degree (f + g) ≤ max (E.degree f) (E.degree g) := by
  rw [degree_le_iff_forall_mem_support]
  intro α hα
  rw [coeff_add] at hα
  rcases Finset.mem_union.mp (Finsupp.support_add hα) with hf | hg <;>
    [exact le_trans (E.le_degree_of_mem_support hf) (le_max_left _ _);
      exact le_trans (E.le_degree_of_mem_support hg) (le_max_right _ _)]

/-- Negation preserves total degree. -/
@[simp]
theorem degree_neg (E : SkewPBWExtension R A n) (f : A) : E.degree (-f) = E.degree f := by
  simp [degree]

/-- Left scalar multiplication does not increase total degree. -/
theorem degree_toRingHom_mul_le (E : SkewPBWExtension R A n) (r : R) (f : A) :
    E.degree (E.toRingHom r * f) ≤ E.degree f := by
  rw [degree_le_iff_forall_mem_support]
  intro α hα
  rw [coeff_mul_toRingHom_left] at hα
  exact E.le_degree_of_mem_support (Finsupp.support_smul hα)

/-- Every scalar image `E.toRingHom r` has total degree `0`. -/
@[simp]
theorem degree_toRingHom (E : SkewPBWExtension R A n) (r : R) :
    E.degree (E.toRingHom r) = 0 := by
  refine Nat.eq_zero_of_le_zero ((E.degree_le_iff_forall_mem_support _).mpr fun α hα ↦ ?_)
  rw [coeff_toRingHom] at hα
  rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hα) with rfl
  simp

/-- Total degree of `E.monomial α` is at most `totalDeg α`. -/
theorem degree_monomial_le (E : SkewPBWExtension R A n) (α : Fin n → ℕ) :
    E.degree (E.monomial α) ≤ totalDeg α := by
  rw [degree_le_iff_forall_mem_support]
  intro β hβ
  rw [coeff_monomial] at hβ
  rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hβ) with rfl
  exact le_rfl

/-- Total degree of a finite sum is bounded by a common upper bound on summands. -/
theorem degree_finset_sum_le {ι : Type*} (E : SkewPBWExtension R A n) (s : Finset ι)
    (g : ι → A) {m : ℕ} (hg : ∀ i ∈ s, E.degree (g i) ≤ m) :
    E.degree (∑ i ∈ s, g i) ≤ m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (E.degree_add_le _ _).trans (max_le (hg i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)))

/-- If every summand in a finite sum is `0` or has degree `< m`, so does the sum. -/
theorem degree_finset_sum_lt {ι : Type*} (E : SkewPBWExtension R A n) (s : Finset ι)
    (g : ι → A) {m : ℕ} (hg : ∀ i ∈ s, g i = 0 ∨ E.degree (g i) < m) :
    (∑ i ∈ s, g i) = 0 ∨ E.degree (∑ i ∈ s, g i) < m := by
  rw [degree_lt_iff_forall_mem_support]
  intro α hα
  rw [coeff_finset_sum, Finsupp.mem_support_iff, sum_apply] at hα
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  exact (E.degree_lt_iff_forall_mem_support (g i)).mp (hg i hi) α (Finsupp.mem_support_iff.mpr hne)

/-- Leading exponent of `f : A` with respect to a linear order `ord` on `Fin n → ℕ`. -/
noncomputable def exp (E : SkewPBWExtension R A n) (ord : LinearOrder (Fin n → ℕ)) (f : A) :
    Fin n → ℕ :=
  if h : (E.coeff f).support.Nonempty then @Finset.max' (Fin n → ℕ) ord _ h else 0

/-- Leading monomial `E.monomial (E.exp ord f)`. -/
noncomputable def lm (E : SkewPBWExtension R A n) (ord : LinearOrder (Fin n → ℕ)) (f : A) : A :=
  E.monomial (E.exp ord f)

/-- Leading coefficient `E.coeff f (E.exp ord f)`. -/
noncomputable def lc (E : SkewPBWExtension R A n) (ord : LinearOrder (Fin n → ℕ)) (f : A) : R :=
  E.coeff f (E.exp ord f)

/-- Leading term `E.toRingHom (E.lc ord f) * E.lm ord f`. -/
noncomputable def lt (E : SkewPBWExtension R A n) (ord : LinearOrder (Fin n → ℕ)) (f : A) : A :=
  E.toRingHom (E.lc ord f) * E.lm ord f

/-- Leading exponent of `0 : A` is `0`. -/
@[simp]
theorem exp_zero (E : SkewPBWExtension R A n) (ord : LinearOrder (Fin n → ℕ)) :
    E.exp ord 0 = 0 := by
  simp [exp]

/-- For nonzero `f : A`, `E.exp ord f` belongs to `(E.coeff f).support`. -/
theorem exp_mem_support (E : SkewPBWExtension R A n) (ord : LinearOrder (Fin n → ℕ)) {f : A}
    (hf : f ≠ 0) : E.exp ord f ∈ (E.coeff f).support := by
  have hne : (E.coeff f).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 ↦ hf ((E.coeff_eq_zero_iff f).mp h0)
  rw [exp]
  split_ifs
  exact @Finset.max'_mem (Fin n → ℕ) ord _ hne

/-- Every exponent in `(E.coeff f).support` is at most `E.exp ord f` under `ord`. -/
theorem le_exp_of_mem_support (E : SkewPBWExtension R A n) (ord : LinearOrder (Fin n → ℕ))
    {f : A} {α : Fin n → ℕ} (hα : α ∈ (E.coeff f).support) : ord.le α (E.exp ord f) := by
  have hne : (E.coeff f).support.Nonempty := ⟨α, hα⟩
  rw [exp]
  split_ifs
  exact @Finset.le_max' (Fin n → ℕ) ord _ α hα

/-- Subtracting the leading term of a nonzero element either gives `0` or drops `exp ord`. -/
theorem exp_sub_lt_lt (E : SkewPBWExtension R A n) (ord : LinearOrder (Fin n → ℕ)) {f : A}
    (_hf : f ≠ 0) :
    f - E.lt ord f = 0 ∨ ord.lt (E.exp ord (f - E.lt ord f)) (E.exp ord f) := by
  by_cases hsub : f - E.lt ord f = 0; · exact Or.inl hsub
  refine Or.inr ?_
  have hmem := E.exp_mem_support ord hsub
  have hne_exp : E.exp ord (f - E.lt ord f) ≠ E.exp ord f := fun heq ↦ by
    have h0 : E.coeff (f - E.lt ord f) (E.exp ord f) = 0 := by
      rw [coeff_sub, lt, lm, sub_apply, coeff_toRingHom_mul_monomial,
        Finsupp.single_eq_same, ← lc, sub_self]
    rw [heq] at hmem
    exact (Finsupp.mem_support_iff.mp hmem) h0
  have hle : ord.le (E.exp ord (f - E.lt ord f)) (E.exp ord f) := by
    rw [coeff_sub] at hmem
    rcases Finset.mem_union.mp (Finsupp.support_sub hmem) with hf' | hlt'
    · exact E.le_exp_of_mem_support ord hf'
    · have hlt_eq : E.coeff (E.lt ord f) = Finsupp.single (E.exp ord f) (E.lc ord f) := by
        rw [lt, lm, coeff_toRingHom_mul_monomial]
      rw [hlt_eq] at hlt'
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hlt')]
      exact ord.le_refl _
  exact @lt_of_le_of_ne (Fin n → ℕ) ord.toPartialOrder _ _ hle hne_exp

/-- Graded-lexicographic leading exponent of `f : A`. -/
noncomputable def grLexExp (E : SkewPBWExtension R A n) (f : A) : Fin n → ℕ :=
  E.exp (grLexLinearOrder n) f

/-- Graded-lexicographic leading monomial of `f : A`. -/
noncomputable def grLexLm (E : SkewPBWExtension R A n) (f : A) : A :=
  E.monomial (E.grLexExp f)

/-- Graded-lexicographic leading coefficient of `f : A`. -/
noncomputable def grLexLc (E : SkewPBWExtension R A n) (f : A) : R :=
  E.coeff f (E.grLexExp f)

/-- Graded-lexicographic leading term of `f : A`. -/
noncomputable def grLexLt (E : SkewPBWExtension R A n) (f : A) : A :=
  E.toRingHom (E.grLexLc f) * E.grLexLm f

/-- Graded-lexicographic leading exponent of `0 : A` is `0`. -/
@[simp]
theorem grLexExp_zero (E : SkewPBWExtension R A n) : E.grLexExp 0 = 0 := by
  rw [grLexExp]
  exact E.exp_zero (grLexLinearOrder n)

/-- Total degree of `E.grLexExp f` equals `E.degree f`. -/
theorem totalDeg_grLexExp_eq_degree (E : SkewPBWExtension R A n) (f : A) :
    totalDeg (E.grLexExp f) = E.degree f := by
  by_cases hf : f = 0; · subst hf; simp
  rw [grLexExp]
  refine Nat.le_antisymm (E.le_degree_of_mem_support (E.exp_mem_support (grLexLinearOrder n) hf))
    ((E.degree_le_iff_forall_mem_support f).mpr fun α hα ↦ ?_)
  rcases (E.le_exp_of_mem_support (grLexLinearOrder n) hα :
      α = E.exp (grLexLinearOrder n) f ∨ grLexLT α (E.exp (grLexLinearOrder n) f)) with
    rfl | hlt <;> [exact le_rfl; exact totalDeg_le_of_grLexLT hlt]

/-- Subtracting `E.grLexLt f` from nonzero `f` yields `0` or strictly decreases `grLexExp`. -/
theorem grLexExp_sub_lt_lt (E : SkewPBWExtension R A n) {f : A} (hf : f ≠ 0) :
    f - E.grLexLt f = 0 ∨ grLexLT (E.grLexExp (f - E.grLexLt f)) (E.grLexExp f) := by
  rw [grLexExp, grLexLt, grLexLm, grLexLc, grLexExp]
  exact E.exp_sub_lt_lt (grLexLinearOrder n) hf

end DegreeAndLeading

end SkewPBWExtension
