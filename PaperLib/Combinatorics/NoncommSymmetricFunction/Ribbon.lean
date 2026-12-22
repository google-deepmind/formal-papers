module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Basic

/-!
# Ribbon Schur Basis, Sequence Coarsening, and Allowable Flat Coarsenings in `NSym`

Near-concatenation $\alpha \odot \beta$, sequence/composition coarsening $\Theta(\alpha, S)$,
refinement partial order, ribbon Schur basis $\{R_\alpha\}$ of `NSym R` over any commutative ring
$R$ (Möbius inversion with $\{H_\alpha\}$, product $R_\alpha R_\beta = R_{\alpha\cdot\beta} +
R_{\alpha\odot\beta}$, basis `NSym.basisR`), integer ribbons `NSym.RList`/`NSym.RSeq`, and
allowable flat coarsening subsets.

## Main declarations

- **Coarsening & refinement**: `nearConcat`, `nearConcatInt`, `coarsenList`, `coarsenComp`,
  `coarsenComp_injective`, `coarsenSeq`, `coarsenSeq_swap_adj`, `Coarsens`, `coarsenings`,
  `coarsens_refl`, `coarsens_antisymm`, `coarsens_trans`.
- **Ribbon basis**: `RBasis`, `RBasis_eq_sum_coarsenings`, `HBasis_eq_sum_RBasis`,
  `HBasis_eq_sum_coarsenings_RBasis`, `RBasis_mul`, `linearIndependent_RBasis`, `span_RBasis`,
  `basisR`, `RBasis_injective`, `RList`, `RSeq`.
- **Allowable flat coarsenings & witnesses**: `IsAllowableFlatCoarsening`,
  `allowableFlatCoarsenings`, `coarsenToComp`, `existsUnique_allowableFlatCoarsening`,
  `HSeq_eq_sum_allowableFlatCoarsening_RList`, `RBasis_one_two_eq_HBasis_sub`,
  `RBasis_one_two_ne_HBasis_one_two`, `RBasis_one_mul_two`, `allowableFlatCoarsening_witness_5_0_3`.
-/

@[expose] public section

namespace NSym
open Finset

/-! ### Near-Concatenation and Sequence Coarsening -/
section Coarsening

/-- Generic near-concatenation $l_1 \odot l_2$ for an additive type. -/
def nearConcatGen {α : Type*} [Add α] : List α → List α → List α
  | [], l₂ => l₂ | [a], [] => [a] | [a], b :: l₂ => (a + b) :: l₂
  | a :: b :: l₁, l₂ => a :: nearConcatGen (b :: l₁) l₂

/-- Near-concatenation $\alpha \odot \beta$ of two strong compositions. -/
def nearConcat (α β : List ℕ+) : List ℕ+ := nearConcatGen α β

/-- Definitional expansion of `NSym.nearConcat`. -/
theorem nearConcat_def (α β : List ℕ+) : nearConcat α β = nearConcatGen α β := rfl

@[simp] theorem nearConcat_nil_left (β : List ℕ+) : nearConcat [] β = β := rfl

@[simp] theorem nearConcat_nil_right : ∀ α : List ℕ+, nearConcat α [] = α
  | [] => rfl | [_] => rfl | a :: b :: t => congrArg (a :: ·) (nearConcat_nil_right (b :: t))

@[simp] theorem nearConcat_singleton_cons (a b : ℕ+) (β : List ℕ+) :
    nearConcat [a] (b :: β) = (a + b) :: β := rfl

/-- Near-concatenation preserves composition weight: $|\alpha \odot \beta| = |\alpha| + |\beta|$. -/
@[simp] theorem compWeight_nearConcat : ∀ α β : List ℕ+,
    compWeight (nearConcat α β) = compWeight α + compWeight β
  | [], _ => by simp | [a], β => by cases β <;> simp [add_assoc]
  | a :: b :: t, β => by
      have ih := compWeight_nearConcat (b :: t) β
      change compWeight (a :: nearConcat (b :: t) β) = _; simp only [compWeight_cons, ih]; omega

/-- Length of $\alpha \odot \beta$ for nonempty compositions: $\ell(\alpha) + \ell(\beta) - 1$. -/
theorem length_nearConcat {α β : List ℕ+} (hα : α ≠ []) (hβ : β ≠ []) :
    (nearConcat α β).length = α.length + β.length - 1 := by
  match α with
  | [] => exact absurd rfl hα
  | [_] => cases β with | nil => exact absurd rfl hβ | cons _ _ => simp
  | a :: b :: t =>
      have ih := length_nearConcat (α := b :: t) (β := β) (List.cons_ne_nil _ _) hβ
      change (a :: nearConcat (b :: t) β).length = _; simp only [List.length_cons] at ih ⊢; omega

/-- Near-concatenation $l_1 \odot l_2$ of two integer lists. -/
def nearConcatInt (l₁ l₂ : List ℤ) : List ℤ := nearConcatGen l₁ l₂

/-- Definitional expansion of `NSym.nearConcatInt`. -/
theorem nearConcatInt_def (l₁ l₂ : List ℤ) : nearConcatInt l₁ l₂ = nearConcatGen l₁ l₂ := rfl

/-- Shift a finite set of natural indices down by $1$, discarding $0$. -/
def shiftSet (S : Finset ℕ) : Finset ℕ := (S.filter (0 < ·)).image (· - 1)

private lemma mem_shiftSet {S : Finset ℕ} {k : ℕ} : k ∈ shiftSet S ↔ k + 1 ∈ S := by
  simp only [shiftSet, mem_image, mem_filter]
  exact ⟨fun ⟨m, ⟨hm, _⟩, hk⟩ ↦ by rwa [show k + 1 = m by omega],
    fun h ↦ ⟨k + 1, ⟨h, by omega⟩, by omega⟩⟩

private lemma shiftSet_iter (d : ℕ) (S : Finset ℕ) : ∀ k, k ∈ shiftSet^[d] S ↔ d + k ∈ S := by
  induction d generalizing S with
  | zero => intro k; simp
  | succ d ih => intro k; rw [Function.iterate_succ_apply, ih, mem_shiftSet,
                              show d + k + 1 = d + 1 + k by omega]

private lemma filter_lt_succ (n : ℕ) (S : Finset ℕ) : S.filter (· < n + 1) =
    (if 0 ∈ S then {0} else ∅) ∪ ((shiftSet S).filter (· < n)).image (· + 1) := by
  ext j; simp only [mem_filter, mem_union, mem_image, mem_shiftSet]
  cases j <;> by_cases h0 : 0 ∈ S <;> simp [h0]

private lemma card_filter_lt_succ (n : ℕ) (S : Finset ℕ) : (S.filter (· < n + 1)).card =
    (if 0 ∈ S then 1 else 0) + ((shiftSet S).filter (· < n)).card := by
  rw [filter_lt_succ, card_union_of_disjoint (by split_ifs <;> simp),
    card_image_of_injective _ Nat.succ_injective]; split_ifs <;> simp

/-- Structurally recursive step for list coarsening starting from leading entry `a`. -/
def coarsenStep {α : Type*} [Add α] : α → List α → Finset ℕ → List α
  | a, [], _ => [a]
  | a, b :: rest, S => if 0 ∈ S then coarsenStep (a + b) rest (shiftSet S)
      else a :: coarsenStep b rest (shiftSet S)

/-- Generic list coarsening $\Theta(l, S)$ over any additive type. -/
def coarsenGen {α : Type*} [Add α] : List α → Finset ℕ → List α
  | [], _ => [] | a :: rest, S => coarsenStep a rest S

private lemma coarsenStep_ne_nil {α : Type*} [Add α] (a : α) (rest : List α) (S : Finset ℕ) :
    coarsenStep a rest S ≠ [] := by
  induction rest generalizing a S with
  | nil => exact List.cons_ne_nil _ _
  | cons b t ih => rw [coarsenStep]; split_ifs <;> [exact ih _ _; exact List.cons_ne_nil _ _]

private lemma coarsenStep_empty {α : Type*} [Add α] (a : α) (rest : List α) :
    coarsenStep a rest ∅ = a :: rest := by
  induction rest generalizing a with
  | nil => rfl
  | cons b t ih => simp [coarsenStep, show shiftSet ∅ = ∅ by ext k; simp [mem_shiftSet], ih]

private lemma coarsenStep_map {α β : Type*} [Add α] [Add β] (f : α → β)
    (hf : ∀ x y, f (x + y) = f x + f y) (a : α) (rest : List α) (S : Finset ℕ) :
    (coarsenStep a rest S).map f = coarsenStep (f a) (rest.map f) S := by
  induction rest generalizing a S with
  | nil => rfl
  | cons b t ih => rw [coarsenStep, List.map_cons, coarsenStep]; split_ifs <;>
                   [rw [ih, hf]; rw [List.map_cons, ih]]

private lemma coarsenStep_congr {α : Type*} [Add α] (a : α) (rest : List α) {S T : Finset ℕ}
    (h : ∀ j < rest.length, j ∈ S ↔ j ∈ T) : coarsenStep a rest S = coarsenStep a rest T := by
  induction rest generalizing a S T with
  | nil => rfl
  | cons b t ih =>
      have hr : ∀ j < t.length, j ∈ shiftSet S ↔ j ∈ shiftSet T :=
        fun j hj ↦ by rw [mem_shiftSet, mem_shiftSet]; exact h (j + 1) (Nat.succ_lt_succ hj)
      rw [coarsenStep, coarsenStep]; by_cases hS : 0 ∈ S
      · rw [ite_eq_left hS, ite_eq_left ((h 0 (Nat.zero_lt_succ _)).mp hS), ih (a + b) hr]
      · rw [ite_eq_right hS, ite_eq_right (mt (h 0 (Nat.zero_lt_succ _)).mpr hS), ih b hr]

private lemma sum_coarsenStep (a : ℤ) (rest : List ℤ) (S : Finset ℕ) :
    (coarsenStep a rest S).sum = a + rest.sum := by
  induction rest generalizing a S with
  | nil => simp [coarsenStep]
  | cons b t ih => rw [coarsenStep]; split_ifs <;> [simp [ih, add_assoc]; simp [ih]]

private lemma length_coarsenStep {α : Type*} [Add α] (a : α) (rest : List α) (S : Finset ℕ) :
    (coarsenStep a rest S).length + (S.filter (· < rest.length)).card = rest.length + 1 := by
  induction rest generalizing a S with
  | nil => simp [coarsenStep]
  | cons b t ih =>
      rw [coarsenStep, List.length_cons, card_filter_lt_succ]; split_ifs
      · have := ih (a + b) (shiftSet S); omega
      · have := ih b (shiftSet S); simp; omega

private lemma coarsenStep_add_head {α : Type*} [AddSemigroup α] (c a : α) (rest : List α)
    (S : Finset ℕ) : coarsenStep (c + a) rest S = nearConcatGen [c] (coarsenStep a rest S) := by
  induction rest generalizing a S with
  | nil => rfl
  | cons b t ih => rw [coarsenStep, coarsenStep]; split_ifs <;> [rw [add_assoc, ih]; rfl]

private lemma coarsenStep_append {α : Type*} [AddSemigroup α] (a : α) (t : List α) (b : α)
    (u : List α) (S : Finset ℕ) :
    coarsenStep a (t ++ b :: u) S = if t.length ∈ S then
      nearConcatGen (coarsenStep a t S) (coarsenStep b u (shiftSet^[t.length + 1] S))
      else coarsenStep a t S ++ coarsenStep b u (shiftSet^[t.length + 1] S) := by
  induction t generalizing a S with
  | nil => simp only [List.nil_append, List.length_nil, coarsenStep]; split_ifs <;>
           [exact coarsenStep_add_head a b u (shiftSet S); rfl]
  | cons c t ih =>
      have hs : shiftSet^[t.length + 2] S = shiftSet^[t.length + 1] (shiftSet S) :=
        Function.iterate_succ_apply _ _ _
      rw [List.cons_append, coarsenStep, coarsenStep]; by_cases h0 : 0 ∈ S
      · rw [ite_eq_left h0, ite_eq_left h0, ih (a + c) (shiftSet S), List.length_cons]
        simp only [mem_shiftSet, hs]
      · rw [ite_eq_right h0, ite_eq_right h0, ih c (shiftSet S), List.length_cons]
        simp only [mem_shiftSet, hs]; split_ifs
        · cases hc : coarsenStep c t (shiftSet S) with
          | nil => exact absurd hc (coarsenStep_ne_nil _ _ _) | cons _ _ => rfl
        · rfl

private lemma coarsenStep_pnat_inj (a : ℕ+) (rest : List ℕ+) {S T : Finset ℕ}
    (hEq : coarsenStep a rest S = coarsenStep a rest T) : ∀ j < rest.length, j ∈ S ↔ j ∈ T := by
  have hhd : ∀ (a : ℕ+) (rest : List ℕ+) (U : Finset ℕ) x t,
      coarsenStep a rest U = x :: t → (a : ℕ) ≤ (x : ℕ) := by
    intro a rest; induction rest generalizing a with
    | nil => intro _ x _ h; exact (congrArg PNat.val (List.cons.inj h).1).le
    | cons b tail ih =>
        intro U x t h; rw [coarsenStep] at h; split_ifs at h
        · have := ih (a + b) (shiftSet U) x t h; simp at this; omega
        · exact (congrArg PNat.val (List.cons.inj h).1).le
  induction rest generalizing a S T with
  | nil => intro _ hj; exact absurd hj (Nat.not_lt_zero _)
  | cons b t ih =>
      rw [coarsenStep, coarsenStep] at hEq; intro j hj
      by_cases h0S : 0 ∈ S <;> by_cases h0T : 0 ∈ T <;> simp only [h0S, h0T, ↓reduceIte] at hEq
      · cases j with
        | zero => simp [h0S, h0T]
        | succ m => rw [← mem_shiftSet, ← mem_shiftSet]
                    exact ih (a + b) hEq m (Nat.lt_of_succ_lt_succ hj)
      · have := hhd (a + b) t (shiftSet S) a _ hEq; simp at this
      · have := hhd (a + b) t (shiftSet T) a _ hEq.symm; simp at this
      · cases j with
        | zero => simp [h0S, h0T]
        | succ m => rw [← mem_shiftSet, ← mem_shiftSet]
                    exact ih b (List.cons.inj hEq).2 m (Nat.lt_of_succ_lt_succ hj)

private def liftCuts : ℕ → Finset ℕ → Finset ℕ → Finset ℕ
  | 0, _, _ => ∅
  | n + 1, S, T => if 0 ∈ S then insert 0 ((liftCuts n (shiftSet S) T).image (· + 1))
      else if 0 ∈ T then insert 0 ((liftCuts n (shiftSet S) (shiftSet T)).image (· + 1))
      else (liftCuts n (shiftSet S) (shiftSet T)).image (· + 1)

private def restrictCuts : ℕ → Finset ℕ → Finset ℕ → Finset ℕ
  | 0, _, _ => ∅
  | n + 1, S, U => if 0 ∈ S then restrictCuts n (shiftSet S) (shiftSet U)
      else if 0 ∈ U then insert 0 ((restrictCuts n (shiftSet S) (shiftSet U)).image (· + 1))
      else (restrictCuts n (shiftSet S) (shiftSet U)).image (· + 1)

private lemma liftCuts_props (n : ℕ) (S T : Finset ℕ) :
    (∀ j ∈ liftCuts n S T, j < n) ∧ (∀ j < n, j ∈ S → j ∈ liftCuts n S T) := by
  induction n generalizing S T with
  | zero => exact ⟨fun _ h ↦ absurd h (notMem_empty _), fun _ h ↦ by omega⟩
  | succ n ih =>
      obtain ⟨h1l, h1m⟩ := ih (shiftSet S) T; obtain ⟨h2l, h2m⟩ := ih (shiftSet S) (shiftSet T)
      refine ⟨fun j hj ↦ ?_, fun j hj hS ↦ ?_⟩
      · rw [liftCuts] at hj; split_ifs at hj <;> simp only [mem_insert, mem_image] at hj
        · exact hj.elim (fun h ↦ by omega) fun ⟨k, hk, h⟩ ↦ by have := h1l k hk; omega
        · exact hj.elim (fun h ↦ by omega) fun ⟨k, hk, h⟩ ↦ by have := h2l k hk; omega
        · rcases hj with ⟨k, hk, rfl⟩; have := h2l k hk; omega
      · rw [liftCuts]; cases j with
        | zero => rw [ite_eq_left hS]; exact mem_insert_self _ _
        | succ k => split_ifs <;> simp [h1m k (by omega) (mem_shiftSet.mpr hS),
            h2m k (by omega) (mem_shiftSet.mpr hS)]

private lemma mem_restrictCuts_lt :
    ∀ (n : ℕ) (S U : Finset ℕ) {j : ℕ}, j ∈ restrictCuts n S U → j + (S.filter (· < n)).card < n
  | 0, _, _, _, hj => absurd hj (notMem_empty _)
  | n + 1, S, U, j, hj => by
      rw [restrictCuts] at hj; rw [card_filter_lt_succ]
      have hle : ((shiftSet S).filter (· < n)).card ≤ n :=
        (card_le_card fun k hk ↦ mem_range.mpr (mem_filter.mp hk).2).trans (card_range n).le
      split_ifs at hj with h0S h0U <;> simp only [h0S, ↓reduceIte]
      · have := mem_restrictCuts_lt n _ _ hj; omega
      · simp only [mem_insert, mem_image] at hj
        rcases hj with rfl | ⟨k, hk, rfl⟩; · omega
        · have := mem_restrictCuts_lt n _ _ hk; omega
      · rcases mem_image.mp hj with ⟨k, hk, rfl⟩; have := mem_restrictCuts_lt n _ _ hk; omega

private lemma coarsenGen_coarsenStep {α : Type*} [AddSemigroup α] (a : α) (rest : List α)
    (S T : Finset ℕ) :
    coarsenGen (coarsenStep a rest S) T = coarsenStep a rest (liftCuts rest.length S T) := by
  have hsh (n : ℕ) (A B : Finset ℕ) : shiftSet (liftCuts (n + 1) A B) =
      if 0 ∈ A then liftCuts n (shiftSet A) B else liftCuts n (shiftSet A) (shiftSet B) := by
    ext k; rw [mem_shiftSet, liftCuts]; split_ifs <;> simp [mem_insert, mem_image]
  induction rest generalizing a S T with
  | nil => rfl
  | cons b t ih =>
      rw [List.length_cons]; by_cases h0S : 0 ∈ S
      · rw [coarsenStep, ite_eq_left h0S, coarsenStep, ite_eq_left (by simp [liftCuts, h0S]), hsh,
          ite_eq_left h0S, ih]
      · rw [coarsenStep, ite_eq_right h0S]
        cases ht : coarsenStep b t (shiftSet S) with
        | nil => exact absurd ht (coarsenStep_ne_nil _ _ _)
        | cons c u =>
            rw [coarsenGen, coarsenStep, coarsenStep]; by_cases h0T : 0 ∈ T
            · rw [ite_eq_left h0T, ite_eq_left (by simp [liftCuts, h0S, h0T]), hsh,
                ite_eq_right h0S, coarsenStep_add_head a c u, coarsenStep_add_head a b t]
              congr 1; exact (show coarsenGen (c :: u) _ = _ from rfl).symm.trans (ht ▸ ih _ _ _)
            · rw [ite_eq_right h0T, ite_eq_right (by simp [liftCuts, h0S, h0T]), hsh,
                ite_eq_right h0S]
              congr 1; exact (show coarsenGen (c :: u) _ = _ from rfl).symm.trans (ht ▸ ih _ _ _)

private lemma liftCuts_restrictCuts :
    ∀ (n : ℕ) (S U : Finset ℕ), (∀ j < n, j ∈ S → j ∈ U) →
      liftCuts n S (restrictCuts n S U) = U.filter (· < n)
  | 0, _, _, _ => by ext j; simp [liftCuts]
  | n + 1, S, U, hsub => by
      have ih := liftCuts_restrictCuts n (shiftSet S) (shiftSet U)
        (fun j hj h ↦ mem_shiftSet.mpr (hsub (j + 1) (by omega) (mem_shiftSet.mp h)))
      have hs (A : Finset ℕ) : shiftSet (A.image (· + 1)) = A := by ext k; simp [mem_shiftSet]
      have hs0 (A : Finset ℕ) : shiftSet (insert 0 (A.image (· + 1))) = A := by
        ext k; simp [mem_shiftSet]
      rw [filter_lt_succ, liftCuts, restrictCuts]; by_cases h0S : 0 ∈ S
      · simp only [h0S, hsub 0 (by omega) h0S, ↓reduceIte, singleton_union, ih]
      · simp only [h0S, ↓reduceIte]; by_cases h0U : 0 ∈ U
        · simp only [h0U, mem_insert_self, ↓reduceIte, hs0, singleton_union, ih]
        · have hnm : 0 ∉ (restrictCuts n (shiftSet S) (shiftSet U)).image (· + 1) := by simp
          simp only [h0U, hnm, ↓reduceIte, hs, empty_union, ih]

private lemma finValImage_mem {n : ℕ} {S : Finset (Fin n)} {j : ℕ} :
    j ∈ S.image Fin.val ↔ ∃ h : j < n, (⟨j, h⟩ : Fin n) ∈ S := by
  simp only [mem_image]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨h ▸ i.isLt, h ▸ hi⟩, fun ⟨hj, hm⟩ ↦ ⟨⟨j, hj⟩, hm, rfl⟩⟩

private lemma mem_image_finVal {n : ℕ} {S : Finset (Fin n)} {i : Fin n} :
    i.val ∈ S.image Fin.val ↔ i ∈ S :=
  ⟨fun h ↦ by rcases mem_image.mp h with ⟨j, hj, h⟩; exact Fin.ext h ▸ hj, mem_image_of_mem _⟩

private def natToFinSet (n : ℕ) (U : Finset ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val ∈ U

private lemma finValImage_natToFinSet {n : ℕ} {U : Finset ℕ} (hU : ∀ j ∈ U, j < n) :
    (natToFinSet n U).image Fin.val = U := by
  ext j; rw [finValImage_mem]; simp only [natToFinSet, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hU j h, h⟩⟩

private lemma card_finSub_le {n : ℕ} (S : Finset (Fin (n - 1))) : S.card ≤ n :=
  (card_le_univ S).trans ((Fintype.card_fin _).le.trans (Nat.sub_le _ _))

/-- Coarsening $\Theta(l, S)$ of an integer list $l$ with respect to merge indices $S$. -/
def coarsenList (l : List ℤ) (S : Finset ℕ) : List ℤ := coarsenGen l S

@[simp] theorem coarsenList_empty : ∀ l : List ℤ, coarsenList l ∅ = l
  | [] => rfl | a :: t => coarsenStep_empty a t

@[simp] theorem sum_coarsenList : ∀ (l : List ℤ) (S : Finset ℕ), (coarsenList l S).sum = l.sum
  | [], _ => rfl | a :: t, S => sum_coarsenStep a t S

/-- Coarsening $\Theta(\alpha, S)$ of a strong composition $\alpha \in \mathrm{List}\,\mathbb{N}_+$
along a subset $S \subseteq \mathrm{Fin}(\ell(\alpha) - 1)$ of zero-based merge positions. -/
def coarsenComp (α : List ℕ+) (S : Finset (Fin (α.length - 1))) : List ℕ+ :=
  coarsenGen α (S.image Fin.val)

@[simp] theorem coarsenComp_empty : ∀ α : List ℕ+, coarsenComp α ∅ = α
  | [] => rfl | a :: t => by rw [coarsenComp, image_empty, coarsenGen, coarsenStep_empty]

/-- Length formula for composition coarsening: $\ell(\Theta(\alpha, S)) = \ell(\alpha) - |S|$. -/
theorem length_coarsenComp (α : List ℕ+) (S : Finset (Fin (α.length - 1))) :
    (coarsenComp α S).length = α.length - S.card := by
  cases α with
  | nil => simp [coarsenComp, coarsenGen]
  | cons a t =>
      have h := length_coarsenStep a t (S.image Fin.val)
      rw [filter_true_of_mem fun _ hj ↦ by have := (finValImage_mem.mp hj).1; simp at this; omega,
        card_image_of_injective S Fin.val_injective] at h
      change (coarsenStep a t (S.image Fin.val)).length = t.length + 1 - S.card; omega

/-- Coarsening preserves total weight: $|\Theta(\alpha, S)| = |\alpha|$. -/
@[simp] theorem compWeight_coarsenComp (α : List ℕ+) (S : Finset (Fin (α.length - 1))) :
    compWeight (coarsenComp α S) = compWeight α := by
  cases α with
  | nil => rfl
  | cons a t =>
      have hsum := congrArg List.sum (coarsenStep_map (fun x : ℕ+ ↦ (x.val : ℤ))
        (fun _ _ ↦ by simp) a t (S.image Fin.val))
      have hc : ∀ β : List ℕ+, (β.map fun x : ℕ+ ↦ (x.val : ℤ)).sum = (compWeight β : ℤ) := by
        intro β; induction β with | nil => simp | cons x u ih => simp [compWeight_cons, ih]
      rw [sum_coarsenStep, hc, hc] at hsum; rw [coarsenComp, coarsenGen]
      exact Int.ofNat.inj (by simpa [compWeight_cons] using hsum)

/-- On any strong composition $\alpha$, distinct merge subsets yield distinct coarsenings. -/
theorem coarsenComp_injective (α : List ℕ+) : Function.Injective (coarsenComp α) := by
  intro S T hEq; cases α with
  | nil => ext i; exact Fin.elim0 i
  | cons a rest => ext i; rw [← mem_image_finVal, ← mem_image_finVal]
                   exact coarsenStep_pnat_inj a rest hEq i.val i.isLt

/-- Coarsening $\Theta(v, S)$ of a finite integer sequence `v : Fin k → ℤ`. -/
def coarsenSeq {k : ℕ} (v : Fin k → ℤ) (S : Finset (Fin (k - 1))) : List ℤ :=
  coarsenList (List.ofFn v) (S.image Fin.val)

@[simp] theorem coarsenSeq_empty {k : ℕ} (v : Fin k → ℤ) : coarsenSeq v ∅ = List.ofFn v := by
  rw [coarsenSeq, image_empty, coarsenList_empty]

/-- Length formula for sequence coarsening: $\ell(\Theta(v, S)) = k - |S|$. -/
theorem length_coarsenSeq {k : ℕ} (v : Fin k → ℤ) (S : Finset (Fin (k - 1))) :
    (coarsenSeq v S).length = k - S.card := by
  rw [coarsenSeq, coarsenList]; cases hl : List.ofFn v with
  | nil =>
      have hk : k = 0 := by simpa using congrArg List.length hl
      subst hk; simp [coarsenGen]
  | cons a t =>
      have hk : k = t.length + 1 := by simpa [List.length_ofFn] using congrArg List.length hl
      have h := length_coarsenStep a t (S.image Fin.val)
      rw [filter_true_of_mem fun _ hj ↦ by have := (finValImage_mem.mp hj).1; omega,
        card_image_of_injective S Fin.val_injective] at h; rw [coarsenGen]; omega

/-- Coarsening a finite integer sequence preserves the sum of its entries. -/
@[simp] theorem sum_coarsenSeq {k : ℕ} (v : Fin k → ℤ) (S : Finset (Fin (k - 1))) :
    (coarsenSeq v S).sum = ∑ i, v i := by rw [coarsenSeq, sum_coarsenList, List.sum_ofFn]

/-- **Adjacent merge invariance**: if $i \in S$ and two sequences $v, v'$ agree off $\{i, i + 1\}$
with $v'_i + v'_{i+1} = v_i + v_{i+1}$, then $\Theta(v', S) = \Theta(v, S)$. -/
theorem coarsenSeq_swap_adj {k : ℕ} {v v' : Fin k → ℤ} {S : Finset (Fin (k - 1))}
    (i : Fin (k - 1)) (hi : i ∈ S)
    (hsum : v' ⟨i.val, by omega⟩ + v' ⟨i.val + 1, by omega⟩ =
      v ⟨i.val, by omega⟩ + v ⟨i.val + 1, by omega⟩)
    (hrest : ∀ j : Fin k, j.val ≠ i.val → j.val ≠ i.val + 1 → v' j = v j) :
    coarsenSeq v' S = coarsenSeq v S := by
  have hsp (w : Fin k → ℤ) : List.ofFn w = (List.ofFn w).take i.val ++
      w ⟨i.val, by omega⟩ :: w ⟨i.val + 1, by omega⟩ :: (List.ofFn w).drop (i.val + 2) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.ofFn w)]
    rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
    simp [List.getElem_ofFn]
  have htake : (List.ofFn v').take i.val = (List.ofFn v).take i.val :=
    List.ext_getElem (by simp) fun n hn _ ↦ by
      simp only [List.length_take, List.length_ofFn, lt_inf_iff] at hn
      simpa [List.getElem_take, List.getElem_ofFn] using
        hrest ⟨n, hn.2⟩ (by dsimp; omega) (by dsimp; omega)
  have hdrop : (List.ofFn v').drop (i.val + 2) = (List.ofFn v).drop (i.val + 2) :=
    List.ext_getElem (by simp) fun n hn _ ↦ by
      simp only [List.length_drop, List.length_ofFn] at hn
      simpa [List.getElem_drop, List.getElem_ofFn] using
        hrest ⟨i.val + 2 + n, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have h0S : ((List.ofFn v).take i.val).length ∈ S.image Fin.val := by
    rw [List.length_take_of_le (by simp; omega)]; exact mem_image_finVal.mpr hi
  change coarsenGen (List.ofFn v') (S.image Fin.val) = coarsenGen (List.ofFn v) (S.image Fin.val)
  rw [hsp v', hsp v, htake, hdrop]; cases hp : (List.ofFn v).take i.val with
  | nil => rw [hp] at h0S; have h0 : 0 ∈ S.image Fin.val := h0S
           simp only [List.nil_append, coarsenGen, coarsenStep, h0, ↓reduceIte, hsum]
  | cons c pre =>
      rw [hp] at h0S; rw [List.cons_append, List.cons_append, coarsenGen, coarsenGen,
        coarsenStep_append, coarsenStep_append]
      have h0' : 0 ∈ shiftSet^[pre.length + 1] (S.image Fin.val) := by
        rw [shiftSet_iter]; simpa [Nat.add_comm] using h0S
      simp only [coarsenStep, h0', ↓reduceIte, hsum]
end Coarsening

/-! ### Refinement Partial Order on Strong Compositions -/
section RefinementOrder

/-- Refinement / coarsening relation: `Coarsens α β` iff $\beta = \Theta(\alpha, S)$ for some
$S \subseteq \mathrm{Fin}(\ell(\alpha) - 1)$. -/
def Coarsens (α β : List ℕ+) : Prop := ∃ S : Finset (Fin (α.length - 1)), coarsenComp α S = β

/-- The finite set of all coarsenings of a strong composition $\alpha$. -/
def coarsenings (α : List ℕ+) : Finset (List ℕ+) := Finset.univ.image (coarsenComp α)

@[simp] theorem mem_coarsenings_iff {α β : List ℕ+} : β ∈ coarsenings α ↔ Coarsens α β := by
  simp [coarsenings, Coarsens]

/-- Reflexivity of the coarsening relation on strong compositions. -/
theorem coarsens_refl (α : List ℕ+) : Coarsens α α := ⟨∅, coarsenComp_empty α⟩

/-- Antisymmetry of the coarsening relation on strong compositions. -/
theorem coarsens_antisymm {α β : List ℕ+} (h₁ : Coarsens α β) (h₂ : Coarsens β α) : α = β := by
  rcases h₁ with ⟨S, rfl⟩; rcases h₂ with ⟨T, hT⟩
  have h1 := length_coarsenComp α S; have h2 := length_coarsenComp (coarsenComp α S) T
  rw [hT] at h2; have hS := card_finSub_le S
  rw [card_eq_zero.mp (by omega : S.card = 0), coarsenComp_empty]

private def liftFinSet {α : List ℕ+} (S : Finset (Fin (α.length - 1)))
    (T : Finset (Fin ((coarsenComp α S).length - 1))) : Finset (Fin (α.length - 1)) :=
  natToFinSet (α.length - 1) (liftCuts (α.length - 1) (S.image Fin.val) (T.image Fin.val))

private lemma coarsenComp_liftFinSet {α : List ℕ+} (S : Finset (Fin (α.length - 1)))
    (T : Finset (Fin ((coarsenComp α S).length - 1))) :
    coarsenComp α (liftFinSet S T) = coarsenComp (coarsenComp α S) T := by
  cases α with
  | nil => rfl
  | cons a t =>
      change coarsenStep a t ((liftFinSet S T).image Fin.val) =
        coarsenGen (coarsenStep a t (S.image Fin.val)) (T.image Fin.val)
      rw [liftFinSet, finValImage_natToFinSet (liftCuts_props _ _ _).1, coarsenGen_coarsenStep]; rfl

private lemma exists_liftFinSet_eq {α : List ℕ+} {S U : Finset (Fin (α.length - 1))} (h : S ⊆ U) :
    ∃ T : Finset (Fin ((coarsenComp α S).length - 1)), liftFinSet S T = U := by
  cases α with
  | nil => exact ⟨∅, by ext i; exact Fin.elim0 i⟩
  | cons a t =>
      let V := restrictCuts t.length (S.image Fin.val) (U.image Fin.val)
      let T := natToFinSet ((coarsenComp (a :: t) S).length - 1) V
      refine ⟨T, coarsenComp_injective (a :: t) ?_⟩; rw [coarsenComp_liftFinSet]
      have hT : T.image Fin.val = V := finValImage_natToFinSet fun j hj ↦ by
        have hlen := length_coarsenStep a t (S.image Fin.val)
        have hlt := mem_restrictCuts_lt t.length (S.image Fin.val) (U.image Fin.val) hj
        change j < (coarsenStep a t (S.image Fin.val)).length - 1; omega
      change coarsenGen (coarsenStep a t (S.image Fin.val)) (T.image Fin.val) =
        coarsenStep a t (U.image Fin.val)
      rw [hT, coarsenGen_coarsenStep, liftCuts_restrictCuts]
      · rw [filter_true_of_mem fun _ hj ↦ by have := (finValImage_mem.mp hj).1; simp at this; omega]
      · intro j _ hj; rcases finValImage_mem.mp hj with ⟨hjl, hm⟩
        exact finValImage_mem.mpr ⟨hjl, h hm⟩

/-- Transitivity of the coarsening relation on strong compositions. -/
theorem coarsens_trans {α β γ : List ℕ+} (h₁ : Coarsens α β) (h₂ : Coarsens β γ) :
    Coarsens α γ := by
  rcases h₁ with ⟨S, rfl⟩; rcases h₂ with ⟨T, rfl⟩
  exact ⟨liftFinSet S T, coarsenComp_liftFinSet S T⟩
end RefinementOrder

/-! ### Ribbon Schur Basis $R_\alpha$, Inversion, Product Formula, and Integer-Indexed Ribbons -/
section RibbonBasis

variable {R : Type*} [CommRing R]

/-- The ribbon Schur basis element $R_\alpha = \sum_{S} (-1)^{|S|} H_{\Theta(\alpha, S)}$ in
`NSym R`, indexed by a strong composition $\alpha \in \mathrm{List}\,\mathbb{N}_+$. -/
noncomputable def RBasis (α : List ℕ+) : NSym R :=
  ∑ S : Finset (Fin (α.length - 1)), ((-1 : R) ^ S.card) • HBasis (coarsenComp α S)

/-- Definitional expansion of `NSym.RBasis`. -/
theorem RBasis_def (α : List ℕ+) :
    (RBasis α : NSym R) =
      ∑ S : Finset (Fin (α.length - 1)), ((-1 : R) ^ S.card) • HBasis (coarsenComp α S) := rfl

@[simp] theorem RBasis_nil : (RBasis ([] : List ℕ+) : NSym R) = 1 := by
  rw [RBasis_def, Fintype.sum_eq_single (∅ : Finset (Fin (([] : List ℕ+).length - 1)))]
  · rw [card_empty, pow_zero, one_smul, coarsenComp_empty, HBasis_nil]
  · exact fun S hS ↦ absurd (by ext i; exact Fin.elim0 i) hS

@[simp] theorem RBasis_singleton (a : ℕ+) : (RBasis [a] : NSym R) = HBasis [a] := by
  rw [RBasis_def, Fintype.sum_eq_single (∅ : Finset (Fin ([a].length - 1)))]
  · rw [card_empty, pow_zero, one_smul, coarsenComp_empty]
  · exact fun S hS ↦ absurd (by ext i; exact Fin.elim0 i) hS

/-- Coarsening-poset form: $R_\alpha = \sum_{\beta \in \mathrm{coarsenings}(\alpha)}
(-1)^{\ell(\alpha) - \ell(\beta)} H_\beta$. -/
theorem RBasis_eq_sum_coarsenings (α : List ℕ+) :
    (RBasis α : NSym R) = ∑ β ∈ coarsenings α, ((-1 : R) ^ (α.length - β.length)) • HBasis β := by
  rw [RBasis_def, coarsenings, sum_image (fun S _ T _ h ↦ coarsenComp_injective α h)]
  refine sum_congr rfl fun S _ ↦ ?_
  have hl := length_coarsenComp α S; have hS := card_finSub_le S
  rw [show α.length - (coarsenComp α S).length = S.card by omega]

private lemma sum_powerset_neg_one {ι : Type*} {U : Finset ι} (hU : U ≠ ∅) :
    (∑ S ∈ U.powerset, ((-1 : R) ^ S.card)) = 0 := by
  classical
  rcases ne_empty_iff_nonempty.mp hU with ⟨a, ha⟩
  have hna {t : Finset ι} (ht : t ∈ (U.erase a).powerset) : a ∉ t :=
    fun h ↦ notMem_erase a U (mem_powerset.mp ht h)
  rw [← insert_erase ha, powerset_insert, sum_union, sum_image, ← sum_add_distrib]
  · refine sum_eq_zero fun t ht ↦ ?_; rw [card_insert_of_notMem (hna ht), pow_succ]; ring
  · intro t₁ ht₁ t₂ ht₂ h
    have := congrArg (·.erase a) h; rwa [erase_insert (hna ht₁), erase_insert (hna ht₂)] at this
  · rw [disjoint_left]; intro t ht him; rcases mem_image.mp him with ⟨u, _, rfl⟩
    exact hna ht (mem_insert_self a u)

private lemma sum_coarsen_double {M : Type*} [AddCommMonoid M] (α : List ℕ+)
    (f : Finset (Fin (α.length - 1)) → Finset (Fin (α.length - 1)) → M) :
    (∑ S : Finset (Fin (α.length - 1)), ∑ T : Finset (Fin ((coarsenComp α S).length - 1)),
      f S (liftFinSet S T)) = ∑ U : Finset (Fin (α.length - 1)), ∑ S ∈ U.powerset, f S U := by
  have h1 : (∑ S : Finset (Fin (α.length - 1)), ∑ T : Finset (Fin ((coarsenComp α S).length - 1)),
      f S (liftFinSet S T)) = ∑ S : Finset (Fin (α.length - 1)),
      ∑ U ∈ (Finset.univ : Finset (Finset (Fin (α.length - 1)))).filter (S ⊆ ·), f S U :=
    sum_congr rfl fun S _ ↦ sum_bij (fun T _ ↦ liftFinSet S T)
      (fun T _ ↦ mem_filter.mpr ⟨mem_univ _, fun i hi ↦ by
        simp only [liftFinSet, natToFinSet, mem_filter, mem_univ, true_and]
        exact (liftCuts_props _ _ _).2 _ i.isLt (mem_image_finVal.mpr hi)⟩)
      (fun _ _ _ _ h ↦ coarsenComp_injective _ (by
        rw [← coarsenComp_liftFinSet, ← coarsenComp_liftFinSet, h]))
      (fun U hU ↦ let ⟨T, hT⟩ := exists_liftFinSet_eq (mem_filter.mp hU).2; ⟨T, mem_univ _, hT⟩)
      (fun _ _ ↦ rfl)
  rw [h1]; simp_rw [sum_filter]; rw [sum_comm]
  exact sum_congr rfl fun U _ ↦ by
    rw [← sum_filter]; exact sum_congr (by ext S; simp [mem_powerset]) fun _ _ ↦ rfl

/-- **Möbius inversion on the coarsening lattice**: $H_\alpha = \sum_S R_{\Theta(\alpha, S)}$. -/
theorem HBasis_eq_sum_RBasis (α : List ℕ+) :
    (HBasis α : NSym R) = ∑ S : Finset (Fin (α.length - 1)), RBasis (coarsenComp α S) := by
  have h1 : (∑ S : Finset (Fin (α.length - 1)), (RBasis (coarsenComp α S) : NSym R)) =
      ∑ S : Finset (Fin (α.length - 1)), ∑ T : Finset (Fin ((coarsenComp α S).length - 1)),
        ((-1 : R) ^ ((liftFinSet S T).card - S.card)) • HBasis (coarsenComp α (liftFinSet S T)) :=
    sum_congr rfl fun S _ ↦ by
      rw [RBasis_def]; refine sum_congr rfl fun T _ ↦ ?_
      have h1 := length_coarsenComp α (liftFinSet S T); rw [coarsenComp_liftFinSet] at h1
      have h2 := length_coarsenComp (coarsenComp α S) T; have h3 := length_coarsenComp α S
      have hS := card_finSub_le S; have hT := card_finSub_le T
      have hU := card_finSub_le (liftFinSet S T)
      rw [coarsenComp_liftFinSet, show (liftFinSet S T).card - S.card = T.card by omega]
  rw [h1, sum_coarsen_double α (fun S U ↦
    ((-1 : R) ^ (U.card - S.card)) • (HBasis (coarsenComp α U) : NSym R)),
    sum_eq_single (∅ : Finset (Fin (α.length - 1)))]
  · simp
  · intro U _ hne; rw [← sum_smul]
    have hcoeff : (∑ S ∈ U.powerset, (-1 : R) ^ (U.card - S.card)) =
        (-1 : R) ^ U.card * ∑ S ∈ U.powerset, (-1 : R) ^ S.card := by
      rw [mul_sum]; refine sum_congr rfl fun S hS ↦ ?_; symm
      conv_lhs => rw [← Nat.sub_add_cancel (card_le_card (mem_powerset.mp hS))]
      rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hcoeff, sum_powerset_neg_one hne, mul_zero, zero_smul]
  · exact fun h ↦ absurd (mem_univ _) h

/-- Coarsening-poset form: $H_\alpha = \sum_{\beta \in \mathrm{coarsenings}(\alpha)} R_\beta$. -/
theorem HBasis_eq_sum_coarsenings_RBasis (α : List ℕ+) :
    (HBasis α : NSym R) = ∑ β ∈ coarsenings α, RBasis β := by
  rw [HBasis_eq_sum_RBasis, coarsenings, sum_image (fun S _ T _ h ↦ coarsenComp_injective α h)]

/-- **Ribbon multiplication formula**: for nonempty strong compositions $\alpha, \beta$,
$$R_\alpha R_\beta = R_{\alpha \cdot \beta} + R_{\alpha \odot \beta}.$$ -/
theorem RBasis_mul {α β : List ℕ+} (hα : α ≠ []) (hβ : β ≠ []) :
    (RBasis α : NSym R) * RBasis β = RBasis (α ++ β) + RBasis (nearConcat α β) := by
  classical
  generalize hn : α.length + β.length = n
  induction n using Nat.strong_induction_on generalizing α β with
  | ind n ih =>
      rcases List.exists_cons_of_ne_nil hα with ⟨a, ta, rfl⟩
      rcases List.exists_cons_of_ne_nil hβ with ⟨b, tb, rfl⟩
      let e : Fin ta.length ⊕ Fin 1 ⊕ Fin tb.length ≃ Fin ((a :: ta ++ b :: tb).length - 1) :=
        (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
          (finSumFinEquiv.trans (finCongr (by simp; omega)))
      let f : Bool × Finset (Fin ((a :: ta).length - 1)) × Finset (Fin ((b :: tb).length - 1)) →
          Finset (Fin ((a :: ta ++ b :: tb).length - 1)) := fun p ↦ univ.filter fun x ↦
        match e.symm x with
        | .inl i => i ∈ p.2.1 | .inr (.inl _) => p.1 = true | .inr (.inr j) => j ∈ p.2.2
      let hΦ : Equiv _ _ :=
        ⟨f, fun U ↦ (decide (e (.inr (.inl 0)) ∈ U), univ.filter (fun i ↦ e (.inl i) ∈ U),
          univ.filter (fun j ↦ e (.inr (.inr j)) ∈ U)),
        fun ⟨c, S, T⟩ ↦ Prod.ext (by simp [f]) (Prod.ext (by ext i; simp [f]) (by ext j; simp [f])),
        fun U ↦ by
          ext x; simp only [f, mem_filter, mem_univ, true_and]; cases hx : e.symm x with
          | inl i => rw [← e.apply_symm_apply x, hx]
          | inr r => cases r with | inl z => rw [← e.apply_symm_apply x, hx, Fin.eq_zero z]; simp
                                  | inr j => rw [← e.apply_symm_apply x, hx]⟩
      have hcoarsen c S T : coarsenComp (a :: ta ++ b :: tb) (f (c, S, T)) =
          if c then nearConcat (coarsenComp (a :: ta) S) (coarsenComp (b :: tb) T)
          else coarsenComp (a :: ta) S ++ coarsenComp (b :: tb) T := by
        change coarsenStep a (ta ++ b :: tb) _ = _; rw [coarsenStep_append]
        have hL : coarsenStep a ta ((f (c, S, T)).image Fin.val) = coarsenComp (a :: ta) S :=
          coarsenStep_congr a ta fun j hj ↦ by
            let i : Fin ta.length := ⟨j, hj⟩
            rw [show j = (e (.inl i)).val by simp [e, i], mem_image_finVal,
              show (e (.inl i)).val = i.val by simp [e], mem_image_finVal]; simp [f]
        have hR : coarsenStep b tb (shiftSet^[ta.length + 1] ((f (c, S, T)).image Fin.val)) =
            coarsenComp (b :: tb) T := coarsenStep_congr b tb fun j hj ↦ by
          let t : Fin tb.length := ⟨j, hj⟩
          rw [shiftSet_iter, show ta.length + 1 + j = (e (.inr (.inr t))).val by
            simp [e, t]; omega, mem_image_finVal, show j = t.val from rfl, mem_image_finVal]
          simp [f]
        have hmid : ta.length ∈ (f (c, S, T)).image Fin.val ↔ c = true := by
          rw [show (ta.length ∈ (f (c, S, T)).image Fin.val) =
              ((e (.inr (.inl 0))).val ∈ (f (c, S, T)).image Fin.val) from
            congrArg (· ∈ _) (by simp [e]), mem_image_finVal]; simp [f]
        rw [hL, hR]; cases c <;> [rw [ite_eq_right (by simpa using hmid)];
          rw [ite_eq_left (hmid.mpr rfl)]] <;> rfl
      have hH := HBasis_mul (R := R) (a :: ta) (b :: tb)
      rw [HBasis_eq_sum_RBasis (a :: ta), HBasis_eq_sum_RBasis (b :: tb),
        HBasis_eq_sum_RBasis (a :: ta ++ b :: tb), Finset.sum_mul] at hH
      simp_rw [Finset.mul_sum] at hH
      rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv hΦ
        (fun p ↦ (RBasis (coarsenComp (a :: ta ++ b :: tb) (f p)) : NSym R))
        (fun U ↦ (RBasis (coarsenComp (a :: ta ++ b :: tb) U) : NSym R)) (fun _ ↦ rfl)] at hH
      simp_rw [hcoarsen] at hH
      rw [Fintype.sum_prod_type (f := fun p : Bool × _ ↦ (RBasis _ : NSym R)),
        Fintype.sum_bool, add_comm] at hH
      simp only [Bool.false_eq_true, ↓reduceIte, ← sum_add_distrib] at hH
      let p₀ : Finset (Fin ((a :: ta).length - 1)) × Finset (Fin ((b :: tb).length - 1)) := (∅, ∅)
      rw [← add_sum_erase _ _ (mem_univ p₀), ← add_sum_erase _ _ (mem_univ p₀)] at hH
      have htail : (∑ p ∈ univ.erase p₀,
            (RBasis (coarsenComp (a :: ta) p.1) : NSym R) * RBasis (coarsenComp (b :: tb) p.2)) =
          ∑ p ∈ univ.erase p₀, (RBasis (coarsenComp (a :: ta) p.1 ++ coarsenComp (b :: tb) p.2) +
            RBasis (nearConcat (coarsenComp (a :: ta) p.1) (coarsenComp (b :: tb) p.2))) :=
        sum_congr rfl fun p hp ↦ by
          have hpos : 0 < p.1.card + p.2.card := by
            by_contra hc; exact (mem_erase.mp hp).1
              (Prod.ext (card_eq_zero.mp (by omega)) (card_eq_zero.mp (by omega)))
          have hl1 := length_coarsenComp (a :: ta) p.1; have hl2 := length_coarsenComp (b :: tb) p.2
          have hc1 := card_finSub_le p.1; have hc2 := card_finSub_le p.2
          exact ih _ (by omega) (coarsenStep_ne_nil a ta _) (coarsenStep_ne_nil b tb _) rfl
      rw [htail] at hH; simpa only [p₀, coarsenComp_empty] using add_right_cancel hH

variable (R) in
/-- The ribbon Schur $R$-module basis $\{R_\alpha\}$ of `NSym R`. -/
noncomputable def basisR : Module.Basis (List ℕ+) R (NSym R) := by
  let L₁ : NSym R →ₗ[R] NSym R := (basisH R).constr R (RBasis (R := R))
  let L₂ : NSym R →ₗ[R] NSym R :=
    (basisH R).constr R fun α ↦ ∑ S : Finset (Fin (α.length - 1)), HBasis (coarsenComp α S)
  have hL₁ (α : List ℕ+) : L₁ (HBasis α) = RBasis α := by
    rw [← basisH_apply, Module.Basis.constr_basis]
  have hL₂ (α : List ℕ+) : L₂ (HBasis α) = ∑ S, HBasis (coarsenComp α S) := by
    rw [← basisH_apply, Module.Basis.constr_basis]
  have h12 : L₁.comp L₂ = LinearMap.id := (basisH R).ext fun α ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, basisH_apply, hL₂, map_sum, hL₁]
    exact (HBasis_eq_sum_RBasis (R := R) α).symm
  have h21 : L₂.comp L₁ = LinearMap.id := (basisH R).ext fun α ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, basisH_apply, hL₁, RBasis_def, map_sum,
      map_smul, hL₂, smul_sum]
    rw [sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ by rw [← coarsenComp_liftFinSet S T],
      sum_coarsen_double α (fun S U ↦ ((-1 : R) ^ S.card) • (HBasis (coarsenComp α U) : NSym R)),
      sum_eq_single (∅ : Finset (Fin (α.length - 1)))]
    · simp
    · intro U _ hne; rw [← sum_smul, sum_powerset_neg_one hne, zero_smul]
    · exact fun h ↦ absurd (mem_univ _) h
  exact (basisH R).map (LinearEquiv.ofLinearMap L₁ L₂ h12 h21)

@[simp] theorem basisR_apply (α : List ℕ+) : basisR R α = RBasis α := by
  simp [basisR, ← basisH_apply]

/-- The ribbon Schur functions $\{R_\alpha\}$ are $R$-linearly independent in `NSym R`. -/
theorem linearIndependent_RBasis : LinearIndependent R (RBasis (R := R)) := by
  rw [show (RBasis (R := R)) = ⇑(basisR R) from funext fun α ↦ (basisR_apply α).symm]
  exact (basisR R).linearIndependent

/-- The ribbon Schur functions $\{R_\alpha\}$ span `NSym R` as an $R$-module. -/
theorem span_RBasis : Submodule.span R (Set.range (RBasis (R := R))) = ⊤ := by
  rw [show (RBasis (R := R)) = ⇑(basisR R) from funext fun α ↦ (basisR_apply α).symm]
  exact (basisR R).span_eq

/-- Over any nontrivial commutative ring $R$, $\alpha \mapsto R_\alpha$ is injective. -/
theorem RBasis_injective [Nontrivial R] : Function.Injective (RBasis (R := R)) :=
  (linearIndependent_RBasis (R := R)).injective

/-- Ribbon Schur function indexed by an integer list (`0` if any entry is $\le 0$). -/
noncomputable def RList (l : List ℤ) : NSym R :=
  if ∀ x ∈ l, 0 < x then RBasis (flattenIntList l) else 0

@[simp] theorem RList_of_pos {l : List ℤ} (hl : ∀ x ∈ l, 0 < x) :
    (RList l : NSym R) = RBasis (flattenIntList l) := by rw [RList, ite_eq_left hl]

/-- If an integer list contains a nonpositive entry, `RList l = 0`. -/
theorem RList_eq_zero_of_exists_nonpos {l : List ℤ} (h : ∃ x ∈ l, x ≤ 0) :
    (RList l : NSym R) = 0 := by
  rw [RList, ite_eq_right]; intro hall; rcases h with ⟨x, hx, hle⟩
  exact absurd (hall x hx) (not_lt.mpr hle)

/-- Ribbon Schur function indexed by a finite integer tuple `v : Fin k → ℤ`. -/
noncomputable def RSeq {k : ℕ} (v : Fin k → ℤ) : NSym R := RList (List.ofFn v)

@[simp] theorem RSeq_of_pos {k : ℕ} {v : Fin k → ℤ} (hv : ∀ i, 0 < v i) :
    (RSeq v : NSym R) = RBasis (flattenIntSeq v) :=
  RList_of_pos fun _ hx ↦ by rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact hv i

/-- If a finite integer tuple `v` contains a nonpositive entry, `RSeq v = 0`. -/
theorem RSeq_eq_zero_of_exists_nonpos {k : ℕ} {v : Fin k → ℤ} (h : ∃ i, v i ≤ 0) :
    (RSeq v : NSym R) = 0 := by
  rcases h with ⟨i, hi⟩; exact RList_eq_zero_of_exists_nonpos ⟨v i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩

end RibbonBasis

/-! ### Allowable Flat Coarsening Subsets -/

section AllowableFlatCoarsening

/-- A subset $S \subseteq \mathrm{Fin}(k - 1)$ is an *allowable flat coarsening subset* for
`v : Fin k → ℤ` if every index $i$ with $v_{i+1} = 0$ belongs to $S$. -/
def IsAllowableFlatCoarsening {k : ℕ} (v : Fin k → ℤ) (S : Finset (Fin (k - 1))) : Prop :=
  ∀ i : Fin (k - 1), v ⟨i.val + 1, by omega⟩ = 0 → i ∈ S

/-- Decidability of `NSym.IsAllowableFlatCoarsening`. -/
instance instDecidableIsAllowableFlatCoarsening {k : ℕ} (v : Fin k → ℤ)
    (S : Finset (Fin (k - 1))) : Decidable (IsAllowableFlatCoarsening v S) :=
  Fintype.decidableForallFintype

/-- The finite set of all allowable flat coarsening subsets of `v : Fin k → ℤ`. -/
def allowableFlatCoarsenings {k : ℕ} (v : Fin k → ℤ) : Finset (Finset (Fin (k - 1))) :=
  Finset.univ.filter (IsAllowableFlatCoarsening v)

@[simp] theorem mem_allowableFlatCoarsenings_iff {k : ℕ} {v : Fin k → ℤ}
    {S : Finset (Fin (k - 1))} :
    S ∈ allowableFlatCoarsenings v ↔ IsAllowableFlatCoarsening v S := by
  simp [allowableFlatCoarsenings]

/-- The strong composition obtained by flattening $\Theta(v, S)$. -/
def coarsenToComp {k : ℕ} (v : Fin k → ℤ) (S : Finset (Fin (k - 1))) : List ℕ+ :=
  flattenIntList (coarsenSeq v S)

private def zeroPreSet (l : List ℤ) : Finset ℕ :=
  (Finset.range (l.length - 1)).filter fun k ↦ ∃ hk : k + 1 < l.length, l[k + 1] = 0

private lemma coarsenStep_zeroPreSet (a : ℤ) (tail : List ℤ) (ha : 0 < a)
    (hnn : ∀ x ∈ tail, 0 ≤ x) :
    coarsenStep a tail (zeroPreSet (a :: tail)) =
      (flattenIntList (a :: tail)).map fun x : ℕ+ ↦ (x.val : ℤ) := by
  induction tail generalizing a with
  | nil => rw [coarsenStep, flattenIntList_cons_pos ha, flattenIntList_nil, List.map_singleton]
           simp [Nat.toPNat, Int.toNat_of_nonneg ha.le]
  | cons b t ih =>
      have hsh (x : ℤ) : shiftSet (zeroPreSet (a :: b :: t)) = zeroPreSet (x :: t) := by
        ext k; simp only [mem_shiftSet, zeroPreSet, mem_filter, mem_range, List.length_cons]
        exact ⟨fun ⟨_, _, hz⟩ ↦ ⟨by omega, by omega, hz⟩, fun ⟨_, _, hz⟩ ↦ ⟨by omega, by omega, hz⟩⟩
      rw [coarsenStep]; rcases lt_or_eq_of_le (hnn b List.mem_cons_self) with hbp | rfl
      · have h0n : 0 ∉ zeroPreSet (a :: b :: t) := by
          simp only [zeroPreSet, mem_filter, mem_range, not_and]
          intro _ ⟨_, hz⟩; dsimp at hz; omega
        rw [ite_eq_right h0n, hsh b, flattenIntList_cons_pos ha, List.map_cons]; congr 1
        · simp [Nat.toPNat, Int.toNat_of_nonneg ha.le]
        · exact ih b hbp fun x hx ↦ hnn x (List.mem_cons_of_mem b hx)
      · have h0m : 0 ∈ zeroPreSet (a :: 0 :: t) :=
          mem_filter.mpr ⟨mem_range.mpr (by simp), ⟨by simp, rfl⟩⟩
        rw [ite_eq_left h0m, add_zero, hsh a, flattenIntList_cons_pos ha, flattenIntList_cons_zero,
          ← flattenIntList_cons_pos ha]
        exact ih a ha fun x hx ↦ hnn x (List.mem_cons_of_mem 0 hx)

private def liftAllow {k : ℕ} (v : Fin k → ℤ)
    (T : Finset (Fin ((flattenIntSeq v).length - 1))) : Finset (Fin (k - 1)) :=
  natToFinSet (k - 1) (liftCuts (k - 1) (zeroPreSet (List.ofFn v)) (T.image Fin.val))

private lemma liftAllow_bijection {k : ℕ} {v : Fin k → ℤ} (hk : 0 < k) (hv0 : 0 < v ⟨0, hk⟩)
    (hv : ∀ i, 0 ≤ v i) :
    (∀ T, IsAllowableFlatCoarsening v (liftAllow v T) ∧ coarsenSeq v (liftAllow v T) =
      (coarsenComp (flattenIntSeq v) T).map fun a : ℕ+ ↦ (a.val : ℤ)) ∧
    ∀ S, IsAllowableFlatCoarsening v S → ∃ T, liftAllow v T = S := by
  rcases List.exists_cons_of_ne_nil (show List.ofFn v ≠ [] from
    fun h ↦ hk.ne' (by simpa using congrArg List.length h)) with ⟨a, t, hl⟩
  have ht : t.length = k - 1 := by have := congrArg List.length hl; simp at this; omega
  have h0 : (List.ofFn v)[0]'(by simp [hk]) = v ⟨0, hk⟩ := by simp
  simp only [hl, List.getElem_cons_zero] at h0
  have hZ : coarsenStep a t (zeroPreSet (List.ofFn v)) =
      (flattenIntSeq v).map fun x : ℕ+ ↦ (x.val : ℤ) := by
    rw [flattenIntSeq_def, hl]
    exact coarsenStep_zeroPreSet a t (h0 ▸ hv0) fun x hx ↦ by
      rcases List.mem_ofFn.mp (hl ▸ List.mem_cons_of_mem a hx) with ⟨i, rfl⟩; exact hv i
  refine ⟨fun T ↦ ⟨fun i hi ↦ ?_, ?_⟩, fun S hS ↦ ?_⟩
  · simp only [liftAllow, natToFinSet, mem_filter, mem_univ, true_and]
    exact (liftCuts_props _ _ _).2 _ i.isLt
      (mem_filter.mpr ⟨mem_range.mpr (by simp), ⟨by simp; omega, by simpa using hi⟩⟩)
  · have hmap : ∀ (β : List ℕ+) (U : Finset ℕ),
        (coarsenGen β U).map (fun x : ℕ+ ↦ (x.val : ℤ)) =
          coarsenGen (β.map fun x : ℕ+ ↦ (x.val : ℤ)) U := fun β U ↦ by
      cases β with | nil => rfl | cons c u => exact coarsenStep_map _ (fun _ _ ↦ by simp) c u U
    rw [coarsenSeq, coarsenList, coarsenComp, hmap, ← hZ, hl, coarsenGen, coarsenGen_coarsenStep,
      liftAllow, finValImage_natToFinSet (liftCuts_props _ _ _).1, hl, ht]
  · have hlen := length_coarsenStep a t (zeroPreSet (List.ofFn v))
    have hFl : (coarsenStep a t (zeroPreSet (List.ofFn v))).length = (flattenIntSeq v).length := by
      simpa using congrArg List.length hZ
    have hFpos : 0 < (flattenIntSeq v).length := List.length_pos_of_ne_nil (by
      have : ((flattenIntSeq v).map fun x : ℕ+ ↦ (x.val : ℤ)) ≠ [] := hZ ▸ coarsenStep_ne_nil a t _
      simpa using this)
    let T := natToFinSet ((flattenIntSeq v).length - 1)
      (restrictCuts (k - 1) (zeroPreSet (List.ofFn v)) (S.image Fin.val))
    have hTimg : T.image Fin.val =
        restrictCuts (k - 1) (zeroPreSet (List.ofFn v)) (S.image Fin.val) :=
      finValImage_natToFinSet fun j hj ↦ by
        have := mem_restrictCuts_lt (k - 1) (zeroPreSet (List.ofFn v)) (S.image Fin.val) hj
        rw [ht] at hlen; omega
    have hlift : (liftAllow v T).image Fin.val = S.image Fin.val := by
      rw [liftAllow, finValImage_natToFinSet (liftCuts_props _ _ _).1, hTimg,
        liftCuts_restrictCuts _ _ _ fun j hjk hj ↦ by
          rcases (mem_filter.mp hj).2 with ⟨_, hz⟩
          exact finValImage_mem.mpr ⟨hjk, hS ⟨j, hjk⟩ (by simpa using hz)⟩]
      exact filter_true_of_mem fun _ hj ↦ (finValImage_mem.mp hj).1
    exact ⟨T, by ext i; rw [← mem_image_finVal, ← mem_image_finVal, hlift]⟩

/-- **Uniqueness and existence of allowable flat coarsening subsets**: given a nonnegative tuple
`v : Fin k → ℤ` with $k > 0$ and $v_0 > 0$, every coarsening $\beta$ of $\mathrm{fl}(v)$ arises
as `coarsenToComp v S` for a unique allowable flat coarsening subset $S$. -/
theorem existsUnique_allowableFlatCoarsening {k : ℕ} {v : Fin k → ℤ} (hk : 0 < k)
    (hv0 : 0 < v ⟨0, hk⟩) (hv : ∀ i, 0 ≤ v i) {β : List ℕ+}
    (hβ : Coarsens (flattenIntSeq v) β) :
    ∃! S : Finset (Fin (k - 1)), IsAllowableFlatCoarsening v S ∧ coarsenToComp v S = β := by
  obtain ⟨hP, hSurj⟩ := liftAllow_bijection hk hv0 hv; rcases hβ with ⟨T, rfl⟩
  refine ⟨liftAllow v T, ⟨(hP T).1, by rw [coarsenToComp, (hP T).2, flattenIntList_map_pnat]⟩, ?_⟩
  rintro S ⟨hS_allow, hS_eq⟩; rcases hSurj S hS_allow with ⟨T', rfl⟩
  have hT : T' = T := coarsenComp_injective (flattenIntSeq v) (by
    rw [← flattenIntList_map_pnat (coarsenComp (flattenIntSeq v) T'), ← (hP T').2]; exact hS_eq)
  rw [hT]

/-- **Allowable-flat-coarsening ribbon expansion of $H_v$**: for any nonnegative tuple
`v : Fin k → ℤ` with $k > 0$ and $v_0 > 0$,
$H_v = \sum_{S \in \mathrm{allowableFlatCoarsenings}(v)} R_{\Theta(v, S)}$. -/
theorem HSeq_eq_sum_allowableFlatCoarsening_RList {R : Type*} [CommRing R] {k : ℕ}
    {v : Fin k → ℤ} (hk : 0 < k) (hv0 : 0 < v ⟨0, hk⟩) (hv : ∀ i, 0 ≤ v i) :
    (HSeq v : NSym R) = ∑ S ∈ allowableFlatCoarsenings v, RList (coarsenSeq v S) := by
  obtain ⟨hP, hSurj⟩ := liftAllow_bijection hk hv0 hv
  rw [HSeq_eq_HBasis_flattenIntSeq hv, HBasis_eq_sum_RBasis]
  refine sum_bij (fun T _ ↦ liftAllow v T)
    (fun T _ ↦ mem_allowableFlatCoarsenings_iff.mpr (hP T).1)
    (fun T₁ _ T₂ _ hEq ↦ coarsenComp_injective (flattenIntSeq v) (by
      rw [← flattenIntList_map_pnat (coarsenComp _ T₁),
        ← flattenIntList_map_pnat (coarsenComp _ T₂), ← (hP T₁).2, ← (hP T₂).2, hEq]))
    (fun S hS ↦ by rcases hSurj S (mem_allowableFlatCoarsenings_iff.mp hS) with ⟨T, hT⟩
                   exact ⟨T, mem_univ _, hT⟩)
    (fun T _ ↦ by
      rw [(hP T).2, RList_of_pos, flattenIntList_map_pnat]
      intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact Int.natCast_pos.mpr a.pos)

end AllowableFlatCoarsening

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

variable {R : Type*} [CommRing R]

/-- Concrete length-$2$ ribbon expansion: $R_{[1, 2]} = H_{[1, 2]} - H_{[3]}$. -/
theorem RBasis_one_two_eq_HBasis_sub :
    (RBasis [(1 : ℕ+), 2] : NSym R) = HBasis [(1 : ℕ+), 2] - HBasis [(3 : ℕ+)] := by
  have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
    ext S; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 1) ∈ S <;>
      [exact Or.inr (by ext x; rw [Fin.eq_zero x]; simp [h0]);
       exact Or.inl (by ext x; rw [Fin.eq_zero x]; simp [h0])]
  rw [RBasis_def]
  change ∑ S : Finset (Fin 1), ((-1 : R) ^ S.card) • HBasis (coarsenComp [(1 : ℕ+), 2] S) = _
  rw [hu, sum_pair (by decide), coarsenComp_empty,
    show coarsenComp [(1 : ℕ+), 2] ({0} : Finset (Fin 1)) = [(3 : ℕ+)] from by
      rw [coarsenComp, coarsenGen, coarsenStep, ite_eq_left (by decide)]; rfl]
  simp [sub_eq_add_neg]

/-- Over any nontrivial commutative ring $R$, $R_{[1, 2]} \neq H_{[1, 2]}$. -/
theorem RBasis_one_two_ne_HBasis_one_two [Nontrivial R] :
    (RBasis [(1 : ℕ+), 2] : NSym R) ≠ HBasis [(1 : ℕ+), 2] := fun h ↦ by
  rw [RBasis_one_two_eq_HBasis_sub, sub_eq_self] at h
  have := congrArg (coeffH [(3 : ℕ+)]) h; simp at this

/-- Concrete ribbon product witness: $R_{[1]} R_{[2]} = R_{[1, 2]} + R_{[3]}$. -/
theorem RBasis_one_mul_two :
    (RBasis [(1 : ℕ+)] : NSym R) * RBasis [(2 : ℕ+)] =
      RBasis [(1 : ℕ+), 2] + RBasis [(3 : ℕ+)] := by
  simpa [show nearConcat [(1 : ℕ+)] [(2 : ℕ+)] = [(3 : ℕ+)] from rfl] using
    RBasis_mul (R := R) (α := [(1 : ℕ+)]) (β := [(2 : ℕ+)]) (by decide) (by decide)

/-- Concrete allowable-flat-coarsening witness on $(5, 0, 3)$: $S = \{0\}$ is allowable and yields
$[5, 3]$, $S = \emptyset$ is not allowable, and $S = \{0, 1\}$ yields $[8]$. -/
theorem allowableFlatCoarsening_witness_5_0_3 :
    let v : Fin 3 → ℤ := ![5, 0, 3]
    IsAllowableFlatCoarsening v ({0} : Finset (Fin 2)) ∧
      ¬ IsAllowableFlatCoarsening v (∅ : Finset (Fin 2)) ∧
      coarsenSeq v ({0} : Finset (Fin 2)) = [5, 3] ∧
      coarsenSeq v ({0, 1} : Finset (Fin 2)) = [8] := by
  intro v; refine ⟨fun i hi ↦ ?_, fun h ↦ notMem_empty _ (h 0 (by simp [v])), ?_, ?_⟩
  · fin_cases i; · simp
    · exfalso; simp [v] at hi
  · change coarsenStep 5 [0, 3] (({0} : Finset (Fin 2)).image Fin.val) = [5, 3]
    rw [coarsenStep, ite_eq_left (by decide), coarsenStep, ite_eq_right (by decide)]; norm_num; rfl
  · change coarsenStep 5 [0, 3] (({0, 1} : Finset (Fin 2)).image Fin.val) = [8]
    rw [coarsenStep, ite_eq_left (by decide), coarsenStep, ite_eq_left (by decide)]; norm_num; rfl

end Witnesses

end NSym
