module

public import Mathlib.Order.Grade
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Card
import Mathlib.Order.SuccPred.Nat

/-!
# Special Matchings, Thin Posets, and Max-Flipclasses

This module develops foundational order-theoretic infrastructure for special matchings of
partially ordered sets, partial and maximal partial special matchings on upper sets, thin
graded posets, and flip equivalence of maximal chains.

## Main declarations

- `Order.reflTransGen_covBy_of_le_of_locallyFinite`,
  `Order.reflTransGen_covBy_of_le_of_gradeOrder`: every order relation `x ≤ y` in a locally finite
  or `ℕ`-graded poset is connected by a finite covering chain.
- `Order.IsSaturatedChain`, `Order.IsMaximalChain`: saturated covering chains between two endpoints
  and maximal chains from `⊥` to `⊤`.
- `Order.IsSpecialMatching`: involutive covering matchings satisfying `x ⋖ y → M x ≠ y → M x ≤ M y`,
  with transport along `OrderIso`, `OrderDual` duality, and graded cover-preservation lemmas.
- `Order.IsSpecialMatching.map_le_of_reflTransGen_covBy`,
  `Order.IsSpecialMatching.le_map_of_reflTransGen_covBy`,
  `Order.IsSpecialMatching.restrict_Ici`, `Order.IsSpecialMatching.restrict_Iic`,
  `Order.IsSpecialMatching.restrict_Icc`, `Order.IsSpecialMatching.isUpperSet_inter_preimage`:
  lifting and restriction lemmas for special matchings.
- `Order.IsPartialSpecialMatching`, `Order.IsMaximalPartialSpecialMatching`: partial special
  matchings defined on upper sets and their maximality.
- `Order.IsThinPoset`: graded posets in which every rank-two interval has cardinality `4`.
- `Order.ChainFlipStep`, `Order.ChainFlipEquiv`, `Order.HasUniqueMaxFlipClass`,
  `Order.HasUniqueIntervalMaxFlipClass`: flip steps on saturated chains and unique max-flipclasses.
- Concrete nontrivial witnesses on `Bool`, `Bool × Bool`, and `Fin 3`.
-/

@[expose] public section

namespace Order

open Set OrderDual

/-! ### Covering Chains and Saturated Chains -/

section CoveringChains

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

private lemma covBy_iff_lt_and_grade_add_one [GradeOrder ℕ P] {x y : P} :
    x ⋖ y ↔ x < y ∧ grade ℕ y = grade ℕ x + 1 := by
  rw [covBy_iff_lt_covBy_grade (𝕆 := ℕ), Nat.covBy_iff_add_one_eq, eq_comm]

/-- In a locally finite poset, every strict inequality `x < y` admits an element covering `x`
below `y`. -/
theorem exists_covBy_le_of_lt_of_locallyFinite [LocallyFiniteOrder P] {x y : P} (hxy : x < y) :
    ∃ z, x ⋖ z ∧ z ≤ y := by
  obtain ⟨z, hz, hmin⟩ :=
    (Finset.Ioc x y).exists_minimal ⟨y, Finset.mem_Ioc.mpr ⟨hxy, le_rfl⟩⟩
  obtain ⟨hxz, hzy⟩ := Finset.mem_Ioc.mp hz
  exact ⟨z, ⟨hxz, fun w hxw hwz ↦
    hwz.not_ge (hmin (Finset.mem_Ioc.mpr ⟨hxw, hwz.le.trans hzy⟩) hwz.le)⟩, hzy⟩

/-- In a locally finite poset, every order relation `x ≤ y` is joined by a finite covering chain. -/
theorem reflTransGen_covBy_of_le_of_locallyFinite [LocallyFiniteOrder P] {x y : P} (hxy : x ≤ y) :
    Relation.ReflTransGen (· ⋖ ·) x y := by
  suffices ∀ n (a b : P), a ≤ b → (Finset.Icc a b).card = n →
      Relation.ReflTransGen (· ⋖ ·) a b from this _ x y hxy rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab hcard
    rcases hab.eq_or_lt with rfl | hlt
    · exact .refl
    · obtain ⟨z, haz, hzb⟩ := exists_covBy_le_of_lt_of_locallyFinite hlt
      have hsub : Finset.Icc z b ⊂ Finset.Icc a b := by
        rw [Finset.ssubset_iff_of_subset fun w hw ↦
          Finset.mem_Icc.mpr ⟨haz.le.trans (Finset.mem_Icc.mp hw).1, (Finset.mem_Icc.mp hw).2⟩]
        exact ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩,
          fun ha ↦ haz.lt.not_ge (Finset.mem_Icc.mp ha).1⟩
      exact .head haz (ih _ (hcard ▸ Finset.card_lt_card hsub) z b hzb rfl)

/-- In an `ℕ`-graded poset, every strict inequality `x < y` admits an element covering `x`
below `y`. -/
theorem exists_covBy_le_of_lt_of_gradeOrder [GradeOrder ℕ P] {x y : P} (hxy : x < y) :
    ∃ z, x ⋖ z ∧ z ≤ y := by
  have hne : {z : P | x < z ∧ z ≤ y}.Nonempty := ⟨y, hxy, le_rfl⟩
  let z := WellFounded.min (wellFounded_lt (α := P)) _ hne
  have hz : x < z ∧ z ≤ y := WellFounded.min_mem (wellFounded_lt (α := P)) _ hne
  exact ⟨z, ⟨hz.1, fun w hxw hwz ↦ WellFounded.not_lt_min (wellFounded_lt (α := P))
    {z : P | x < z ∧ z ≤ y} (show w ∈ {z : P | x < z ∧ z ≤ y} from ⟨hxw, hwz.le.trans hz.2⟩)
    hwz⟩, hz.2⟩

/-- In an `ℕ`-graded poset, every strict inequality `x < y` admits an element covered by `y`
above `x`. -/
theorem exists_le_covBy_of_lt_of_gradeOrder [GradeOrder ℕ P] {x y : P} (hxy : x < y) :
    ∃ z, x ≤ z ∧ z ⋖ y := by
  classical
  have hex : ∃ d : ℕ, ∃ z : P, x ≤ z ∧ z < y ∧ grade ℕ y - grade ℕ z = d :=
    ⟨grade ℕ y - grade ℕ x, x, le_rfl, hxy, rfl⟩
  obtain ⟨z, hxz, hzy, hgd⟩ := Nat.find_spec hex
  refine ⟨z, hxz, ⟨hzy, fun w hzw hwy ↦ ?_⟩⟩
  have h1 : grade ℕ z < grade ℕ w := grade_strictMono hzw
  have h2 : grade ℕ w < grade ℕ y := grade_strictMono hwy
  exact Nat.find_min hex (by omega) ⟨w, hxz.trans hzw.le, hwy, rfl⟩

/-- In an `ℕ`-graded poset, every order relation `x ≤ y` is joined by a finite covering chain. -/
theorem reflTransGen_covBy_of_le_of_gradeOrder [GradeOrder ℕ P] {x y : P} (hxy : x ≤ y) :
    Relation.ReflTransGen (· ⋖ ·) x y := by
  suffices ∀ n (a b : P), a ≤ b → grade ℕ b - grade ℕ a = n →
      Relation.ReflTransGen (· ⋖ ·) a b from this _ x y hxy rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab hdiff
    rcases hab.eq_or_lt with rfl | hlt
    · exact .refl
    · obtain ⟨z, haz, hzb⟩ := exists_covBy_le_of_lt_of_gradeOrder hlt
      have hga : grade ℕ a < grade ℕ z := grade_strictMono haz.lt
      have hgb : grade ℕ z ≤ grade ℕ b := grade_mono hzb
      exact .head haz (ih _ (by omega) z b hzb rfl)

/-- A saturated covering chain from `a` to `b` in `P` is a list of elements starting at `a`,
ending at `b`, in which each consecutive pair is a covering relation. -/
def IsSaturatedChain (a b : P) (l : List P) : Prop :=
  l.IsChain (· ⋖ ·) ∧ l.head? = some a ∧ l.getLast? = some b

theorem isSaturatedChain_def {a b : P} {l : List P} :
    IsSaturatedChain a b l ↔ l.IsChain (· ⋖ ·) ∧ l.head? = some a ∧ l.getLast? = some b :=
  Iff.rfl

@[simp]
theorem isSaturatedChain_singleton {a b : P} : IsSaturatedChain a b [a] ↔ a = b := by
  simp [IsSaturatedChain]

theorem isSaturatedChain_cons_cons {a b c : P} {l : List P} :
    IsSaturatedChain a b (a :: c :: l) ↔ a ⋖ c ∧ IsSaturatedChain c b (c :: l) := by
  simp only [IsSaturatedChain, List.isChain_cons_cons, List.head?_cons, true_and,
    List.getLast?_cons_cons, and_assoc]

theorem IsSaturatedChain.ne_nil {a b : P} {l : List P} (hl : IsSaturatedChain a b l) :
    l ≠ [] := by
  rintro rfl; simp [IsSaturatedChain] at hl

theorem IsSaturatedChain.le {a b : P} {l : List P} (hl : IsSaturatedChain a b l) : a ≤ b := by
  induction l generalizing a with
  | nil => exact (hl.ne_nil rfl).elim
  | cons x xs ih =>
    rcases hl with ⟨hch, hhead, hlast⟩
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; exact hlast.le
    | cons y ys =>
      rw [List.isChain_cons_cons] at hch; rw [List.getLast?_cons_cons] at hlast
      exact hch.1.le.trans (ih ⟨hch.2, rfl, hlast⟩)

theorem IsSaturatedChain.mem_Icc {a b : P} {l : List P} (hl : IsSaturatedChain a b l) :
    ∀ x ∈ l, x ∈ Set.Icc a b := by
  induction l generalizing a with
  | nil => exact (hl.ne_nil rfl).elim
  | cons y ys ih =>
    intro x hx
    rcases hl with ⟨hch, hhead, hlast⟩
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases ys with
    | nil =>
      simp only [List.mem_singleton] at hx
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hx; exact ⟨le_rfl, hlast.le⟩
    | cons z zs =>
      rw [List.isChain_cons_cons] at hch; rw [List.getLast?_cons_cons] at hlast
      have hsub : IsSaturatedChain z b (z :: zs) := ⟨hch.2, rfl, hlast⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨le_rfl, hch.1.le.trans hsub.le⟩
      · obtain ⟨hzx, hxb⟩ := ih hsub x hx'; exact ⟨hch.1.le.trans hzx, hxb⟩

/-- Mapping a saturated chain along an order embedding with order-connected range yields a
saturated chain in the codomain. -/
theorem IsSaturatedChain.map_of_ordConnected {a b : P} {l : List P}
    (hl : IsSaturatedChain a b l) (f : P ↪o Q) (hf : (Set.range f).OrdConnected) :
    IsSaturatedChain (f a) (f b) (l.map f) := by
  rcases hl with ⟨hch, hhead, hlast⟩
  exact ⟨List.isChain_map_of_isChain f (fun _ _ hxy ↦ hxy.image f hf) hch,
    by rw [List.head?_map, hhead, Option.map_some],
    by rw [List.getLast?_map, hlast, Option.map_some]⟩

/-- Every pair joined by `Relation.ReflTransGen (· ⋖ ·)` admits a saturated covering chain. -/
theorem exists_isSaturatedChain_of_reflTransGen {a b : P}
    (h : Relation.ReflTransGen (· ⋖ ·) a b) : ∃ l : List P, IsSaturatedChain a b l := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], isSaturatedChain_singleton.mpr rfl⟩
  | @head x z hxz _ ih =>
    obtain ⟨l, hl⟩ := ih
    cases l with
    | nil => exact (hl.ne_nil rfl).elim
    | cons w ws =>
      rcases hl with ⟨hch, hhead, hlast⟩
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨x :: w :: ws, isSaturatedChain_cons_cons.mpr ⟨hxz, hch, rfl, hlast⟩⟩

/-- In a locally finite poset, every `a ≤ b` admits a saturated covering chain from `a` to `b`. -/
theorem exists_isSaturatedChain_of_le_of_locallyFinite [LocallyFiniteOrder P] {a b : P}
    (hab : a ≤ b) : ∃ l : List P, IsSaturatedChain a b l :=
  exists_isSaturatedChain_of_reflTransGen (reflTransGen_covBy_of_le_of_locallyFinite hab)

/-- In an `ℕ`-graded poset, every `a ≤ b` admits a saturated covering chain from `a` to `b`. -/
theorem exists_isSaturatedChain_of_le_of_gradeOrder [GradeOrder ℕ P] {a b : P}
    (hab : a ≤ b) : ∃ l : List P, IsSaturatedChain a b l :=
  exists_isSaturatedChain_of_reflTransGen (reflTransGen_covBy_of_le_of_gradeOrder hab)

/-- A maximal chain in a bounded poset `P` is a saturated covering chain from `⊥` to `⊤`. -/
def IsMaximalChain [BoundedOrder P] (l : List P) : Prop :=
  IsSaturatedChain (⊥ : P) (⊤ : P) l

theorem isMaximalChain_def [BoundedOrder P] {l : List P} :
    IsMaximalChain l ↔ IsSaturatedChain (⊥ : P) (⊤ : P) l :=
  Iff.rfl

/-- Every bounded locally finite poset admits a maximal chain. -/
theorem exists_isMaximalChain_of_locallyFinite [BoundedOrder P] [LocallyFiniteOrder P] :
    ∃ l : List P, IsMaximalChain l :=
  exists_isSaturatedChain_of_le_of_locallyFinite bot_le

/-- Every bounded `ℕ`-graded poset admits a maximal chain. -/
theorem exists_isMaximalChain_of_gradeOrder [BoundedOrder P] [GradeOrder ℕ P] :
    ∃ l : List P, IsMaximalChain l :=
  exists_isSaturatedChain_of_le_of_gradeOrder bot_le

end CoveringChains

/-! ### Special Matchings -/

section SpecialMatching

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- A map `M : P → P` is a special matching of a poset `P` if it is an involution such that every
element is comparable to its image by a covering relation, and whenever `x ⋖ y` with `M x ≠ y`,
we have `M x ≤ M y`. -/
def IsSpecialMatching (M : P → P) : Prop :=
  Function.Involutive M ∧ (∀ x, M x ⋖ x ∨ x ⋖ M x) ∧ (∀ x y, x ⋖ y → M x ≠ y → M x ≤ M y)

theorem isSpecialMatching_def {M : P → P} :
    IsSpecialMatching M ↔
      Function.Involutive M ∧ (∀ x, M x ⋖ x ∨ x ⋖ M x) ∧
        (∀ x y, x ⋖ y → M x ≠ y → M x ≤ M y) :=
  Iff.rfl

theorem isSpecialMatching_iff {M : P → P} :
    IsSpecialMatching M ↔
      (∀ x, M (M x) = x) ∧ (∀ x, M x ⋖ x ∨ x ⋖ M x) ∧
        (∀ x y, x ⋖ y → M x ≠ y → M x < M y) :=
  ⟨fun ⟨hinv, hcov, hspec⟩ ↦ ⟨hinv, hcov, fun x y hxy hne ↦
      (hspec x y hxy hne).lt_of_ne fun heq ↦ hxy.ne (hinv.injective heq)⟩,
   fun ⟨hinv, hcov, hspec⟩ ↦ ⟨hinv, hcov, fun x y hxy hne ↦ (hspec x y hxy hne).le⟩⟩

namespace IsSpecialMatching

variable {M : P → P}

theorem involutive (hM : IsSpecialMatching M) : Function.Involutive M := hM.1

theorem bijective (hM : IsSpecialMatching M) : Function.Bijective M := hM.1.bijective

theorem injective (hM : IsSpecialMatching M) : Function.Injective M := hM.1.injective

theorem surjective (hM : IsSpecialMatching M) : Function.Surjective M := hM.1.surjective

theorem covBy_or (hM : IsSpecialMatching M) (x : P) : M x ⋖ x ∨ x ⋖ M x := hM.2.1 x

theorem map_le_map_of_covBy (hM : IsSpecialMatching M) {x y : P} (hxy : x ⋖ y) (hne : M x ≠ y) :
    M x ≤ M y := hM.2.2 x y hxy hne

theorem map_lt_map_of_covBy (hM : IsSpecialMatching M) {x y : P} (hxy : x ⋖ y) (hne : M x ≠ y) :
    M x < M y := (hM.map_le_map_of_covBy hxy hne).lt_of_ne fun heq ↦ hxy.ne (hM.injective heq)

theorem ne_self (hM : IsSpecialMatching M) (x : P) : M x ≠ x :=
  (hM.covBy_or x).elim CovBy.ne CovBy.ne'

theorem map_covBy_iff_not_covBy_map (hM : IsSpecialMatching M) (x : P) :
    M x ⋖ x ↔ ¬ (x ⋖ M x) :=
  ⟨fun h h' ↦ asymm h.lt h'.lt, fun h ↦ (hM.covBy_or x).resolve_right h⟩

theorem covBy_map_iff_not_map_covBy (hM : IsSpecialMatching M) (x : P) :
    x ⋖ M x ↔ ¬ (M x ⋖ x) :=
  ⟨fun h h' ↦ asymm h'.lt h.lt, fun h ↦ (hM.covBy_or x).resolve_left h⟩

theorem map_covBy_map_iff (hM : IsSpecialMatching M) (x : P) :
    M (M x) ⋖ M x ↔ x ⋖ M x := by rw [hM.involutive x]

theorem map_eq_of_covBy_of_covBy_map_of_map_covBy [GradeOrder ℕ P] (hM : IsSpecialMatching M)
    {x y : P} (hxy : x ⋖ y) (hx : x ⋖ M x) (hy : M y ⋖ y) : M x = y := by
  by_contra hne
  have hle : grade ℕ (M x) ≤ grade ℕ (M y) := grade_mono (hM.map_le_map_of_covBy hxy hne)
  have h1 := (covBy_iff_lt_and_grade_add_one.mp hxy).2
  have h2 := (covBy_iff_lt_and_grade_add_one.mp hx).2
  have h3 := (covBy_iff_lt_and_grade_add_one.mp hy).2
  omega

theorem map_covBy_of_covBy [GradeOrder ℕ P] (hM : IsSpecialMatching M)
    {x y : P} (hxy : x ⋖ y) (hsame : M x ⋖ x ↔ M y ⋖ y) : M x ⋖ M y := by
  have h1 := (covBy_iff_lt_and_grade_add_one.mp hxy).2
  rcases hM.covBy_or x with hx | hx
  · have hy : M y ⋖ y := hsame.mp hx
    have hne : M x ≠ y := by rintro rfl; exact asymm hx.lt hxy.lt
    have h2 := (covBy_iff_lt_and_grade_add_one.mp hx).2
    have h3 := (covBy_iff_lt_and_grade_add_one.mp hy).2
    exact covBy_iff_lt_and_grade_add_one.mpr ⟨hM.map_lt_map_of_covBy hxy hne, by omega⟩
  · have hy : y ⋖ M y := (hM.covBy_or y).resolve_left fun hy ↦ asymm (hsame.mpr hy).lt hx.lt
    have hne : M x ≠ y := by
      rintro rfl; rw [hM.involutive] at hy; exact asymm hxy.lt hy.lt
    have h2 := (covBy_iff_lt_and_grade_add_one.mp hx).2
    have h3 := (covBy_iff_lt_and_grade_add_one.mp hy).2
    exact covBy_iff_lt_and_grade_add_one.mpr ⟨hM.map_lt_map_of_covBy hxy hne, by omega⟩

/-- Transporting a special matching along an order isomorphism `e : P ≃o Q`. -/
theorem conj (hM : IsSpecialMatching M) (e : P ≃o Q) :
    IsSpecialMatching (fun q ↦ e (M (e.symm q))) := by
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun x y hxy hne ↦ ?_⟩
  · dsimp only; rw [e.symm_apply_apply, hM.involutive, e.apply_symm_apply]
  · dsimp only
    rw [← apply_covBy_apply_iff e.symm, ← apply_covBy_apply_iff e.symm, e.symm_apply_apply]
    exact hM.covBy_or (e.symm q)
  · dsimp only at hne ⊢
    exact e.monotone (hM.map_le_map_of_covBy ((apply_covBy_apply_iff e.symm).mpr hxy)
      fun h ↦ hne (by rw [h, e.apply_symm_apply]))

/-- Special matchings are invariant under order duality. -/
theorem dual (hM : IsSpecialMatching M) :
    IsSpecialMatching (fun x : Pᵒᵈ ↦ toDual (M (ofDual x))) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y hxy hne ↦ ?_⟩
  · dsimp only; rw [ofDual_toDual, hM.involutive, toDual_ofDual]
  · dsimp only
    rw [← ofDual_covBy_ofDual_iff, ← ofDual_covBy_ofDual_iff, ofDual_toDual, or_comm]
    exact hM.covBy_or (ofDual x)
  · dsimp only at hne ⊢
    have hne' : M (ofDual y) ≠ ofDual x := fun h ↦ by
      apply hne; have h' : M (ofDual x) = ofDual y := by rw [← h, hM.involutive]
      simpa using congrArg toDual h'
    exact hM.map_le_map_of_covBy (ofDual_covBy_ofDual_iff.mpr hxy) hne'

end IsSpecialMatching

theorem isSpecialMatching_conj_iff {M : P → P} (e : P ≃o Q) :
    IsSpecialMatching (fun q ↦ e (M (e.symm q))) ↔ IsSpecialMatching M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj e⟩
  convert h.conj e.symm using 1; ext x; simp

theorem isSpecialMatching_dual_iff {M : P → P} :
    IsSpecialMatching (fun x : Pᵒᵈ ↦ toDual (M (ofDual x))) ↔ IsSpecialMatching M := by
  refine ⟨fun h ↦ ⟨fun x ↦ congrArg ofDual (h.involutive (toDual x)), fun x ↦ ?_,
    fun x y hxy hne ↦ ?_⟩, fun h ↦ h.dual⟩
  · simpa [or_comm] using h.covBy_or (toDual x)
  · have hne' : toDual (M y) ≠ toDual x := fun heq ↦ by
      apply hne; have hmy : M y = x := congrArg ofDual heq; rw [← hmy]
      exact congrArg ofDual (h.involutive (toDual y))
    exact h.map_le_map_of_covBy (toDual_covBy_toDual_iff.mpr hxy) hne'

/-! ### Lifting and Restriction Lemmas -/

private lemma le_of_reflTransGen_covBy {x y : P}
    (h : Relation.ReflTransGen (· ⋖ ·) x y) : x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans hbc.le

namespace IsSpecialMatching

variable {M : P → P}

/-- Downward lifting lemma along a covering chain: `x ≤* y` and `M y ⋖ y` imply `M x ≤ y`. -/
theorem map_le_of_reflTransGen_covBy (hM : IsSpecialMatching M) {x y : P}
    (hxy : Relation.ReflTransGen (· ⋖ ·) x y) (hy : M y ⋖ y) : M x ≤ y := by
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact hy.le
  | @head a c hac hcy ih =>
    by_cases h : M a = c
    · rw [h]; exact le_of_reflTransGen_covBy hcy
    · exact (hM.map_le_map_of_covBy hac h).trans ih

/-- Upward lifting lemma along a covering chain: `x ≤* y` and `x ⋖ M x` imply `x ≤ M y`. -/
theorem le_map_of_reflTransGen_covBy (hM : IsSpecialMatching M) {x y : P}
    (hxy : Relation.ReflTransGen (· ⋖ ·) x y) (hx : x ⋖ M x) : x ≤ M y := by
  induction hxy with
  | refl => exact hx.le
  | @tail c b hxc hcb ih =>
    by_cases h : M c = b
    · rw [show M b = c by rw [← h, hM.involutive]]; exact le_of_reflTransGen_covBy hxc
    · exact ih.trans (hM.map_le_map_of_covBy hcb h)

/-- Monotonicity of a special matching along a covering chain when `M x ⋖ x`. -/
theorem map_le_map_of_reflTransGen_of_map_covBy (hM : IsSpecialMatching M) {x y : P}
    (hxy : Relation.ReflTransGen (· ⋖ ·) x y) (hx : M x ⋖ x) : M x ≤ M y :=
  hM.le_map_of_reflTransGen_covBy (.head hx hxy) (by rwa [hM.involutive])

/-- Monotonicity of a special matching along a covering chain when `y ⋖ M y`. -/
theorem map_le_map_of_reflTransGen_of_covBy_map (hM : IsSpecialMatching M) {x y : P}
    (hxy : Relation.ReflTransGen (· ⋖ ·) x y) (hy : y ⋖ M y) : M x ≤ M y :=
  hM.map_le_of_reflTransGen_covBy (.tail hxy hy) (by rwa [hM.involutive])

/-- Lifting lemma in a locally finite poset: `x ≤ y` and `M y ⋖ y` imply `M x ≤ y`. -/
theorem map_le_of_le [LocallyFiniteOrder P] (hM : IsSpecialMatching M) {x y : P}
    (hxy : x ≤ y) (hy : M y ⋖ y) : M x ≤ y :=
  hM.map_le_of_reflTransGen_covBy (reflTransGen_covBy_of_le_of_locallyFinite hxy) hy

/-- Dual lifting lemma in a locally finite poset: `x ≤ y` and `x ⋖ M x` imply `x ≤ M y`. -/
theorem le_map_of_le [LocallyFiniteOrder P] (hM : IsSpecialMatching M) {x y : P}
    (hxy : x ≤ y) (hx : x ⋖ M x) : x ≤ M y :=
  hM.le_map_of_reflTransGen_covBy (reflTransGen_covBy_of_le_of_locallyFinite hxy) hx

/-- Monotonicity of `M` in a locally finite poset when `M x ⋖ x`. -/
theorem map_le_map_of_le_of_map_covBy [LocallyFiniteOrder P] (hM : IsSpecialMatching M) {x y : P}
    (hxy : x ≤ y) (hx : M x ⋖ x) : M x ≤ M y :=
  hM.map_le_map_of_reflTransGen_of_map_covBy (reflTransGen_covBy_of_le_of_locallyFinite hxy) hx

/-- Monotonicity of `M` in a locally finite poset when `y ⋖ M y`. -/
theorem map_le_map_of_le_of_covBy_map [LocallyFiniteOrder P] (hM : IsSpecialMatching M) {x y : P}
    (hxy : x ≤ y) (hy : y ⋖ M y) : M x ≤ M y :=
  hM.map_le_map_of_reflTransGen_of_covBy_map (reflTransGen_covBy_of_le_of_locallyFinite hxy) hy

/-- Lifting lemma in an `ℕ`-graded poset: `x ≤ y` and `M y ⋖ y` imply `M x ≤ y`. -/
theorem map_le_of_le_of_gradeOrder [GradeOrder ℕ P] (hM : IsSpecialMatching M) {x y : P}
    (hxy : x ≤ y) (hy : M y ⋖ y) : M x ≤ y :=
  hM.map_le_of_reflTransGen_covBy (reflTransGen_covBy_of_le_of_gradeOrder hxy) hy

/-- Dual lifting lemma in an `ℕ`-graded poset: `x ≤ y` and `x ⋖ M x` imply `x ≤ M y`. -/
theorem le_map_of_le_of_gradeOrder [GradeOrder ℕ P] (hM : IsSpecialMatching M) {x y : P}
    (hxy : x ≤ y) (hx : x ⋖ M x) : x ≤ M y :=
  hM.le_map_of_reflTransGen_covBy (reflTransGen_covBy_of_le_of_gradeOrder hxy) hx

/-- Monotonicity of `M` in an `ℕ`-graded poset when `M x ⋖ x`. -/
theorem map_le_map_of_le_of_map_covBy_of_gradeOrder [GradeOrder ℕ P] (hM : IsSpecialMatching M)
    {x y : P} (hxy : x ≤ y) (hx : M x ⋖ x) : M x ≤ M y :=
  hM.map_le_map_of_reflTransGen_of_map_covBy (reflTransGen_covBy_of_le_of_gradeOrder hxy) hx

/-- Monotonicity of `M` in an `ℕ`-graded poset when `y ⋖ M y`. -/
theorem map_le_map_of_le_of_covBy_map_of_gradeOrder [GradeOrder ℕ P] (hM : IsSpecialMatching M)
    {x y : P} (hxy : x ≤ y) (hy : y ⋖ M y) : M x ≤ M y :=
  hM.map_le_map_of_reflTransGen_of_covBy_map (reflTransGen_covBy_of_le_of_gradeOrder hxy) hy

/-- Any order-connected `M`-invariant subset inherits a special matching by restriction. -/
theorem restrict_of_ordConnected (hM : IsSpecialMatching M) {S : Set P}
    (hord : S.OrdConnected) (hinv : ∀ x ∈ S, M x ∈ S) :
    IsSpecialMatching (fun x : S ↦ (⟨M x.val, hinv x.val x.property⟩ : S)) := by
  have hcov : ∀ a b : S, a ⋖ b ↔ (a : P) ⋖ (b : P) := fun a b ↦
    ((by simpa [Subtype.range_coe] using hord :
      (Set.range (OrderEmbedding.subtype (· ∈ S))).OrdConnected).apply_covBy_apply_iff
      (OrderEmbedding.subtype (· ∈ S))).symm
  refine ⟨fun x ↦ Subtype.ext (hM.involutive x.val), fun x ↦ ?_, fun x y hxy hne ↦ ?_⟩
  · rw [hcov, hcov]; exact hM.covBy_or x.val
  · exact hM.map_le_map_of_covBy ((hcov x y).mp hxy) (fun h ↦ hne (Subtype.ext h))

/-- Restriction of a special matching to `Set.Ici u` in a locally finite poset when `u ⋖ M u`. -/
theorem restrict_Ici [LocallyFiniteOrder P] (hM : IsSpecialMatching M) {u : P} (hu : u ⋖ M u) :
    IsSpecialMatching (fun x : Set.Ici u ↦ (⟨M x.val,
      hM.le_map_of_le x.property hu⟩ : Set.Ici u)) :=
  hM.restrict_of_ordConnected Set.ordConnected_Ici fun _ hx ↦ hM.le_map_of_le hx hu

/-- Restriction of a special matching to `Set.Iic v` in a locally finite poset when `M v ⋖ v`. -/
theorem restrict_Iic [LocallyFiniteOrder P] (hM : IsSpecialMatching M) {v : P} (hv : M v ⋖ v) :
    IsSpecialMatching (fun x : Set.Iic v ↦ (⟨M x.val,
      hM.map_le_of_le x.property hv⟩ : Set.Iic v)) :=
  hM.restrict_of_ordConnected Set.ordConnected_Iic fun _ hx ↦ hM.map_le_of_le hx hv

/-- Restriction of a special matching to `Set.Icc u v` in a locally finite poset when `u ⋖ M u`
and `M v ⋖ v`. -/
theorem restrict_Icc [LocallyFiniteOrder P] (hM : IsSpecialMatching M) {u v : P}
    (hu : u ⋖ M u) (hv : M v ⋖ v) :
    IsSpecialMatching (fun x : Set.Icc u v ↦
      (⟨M x.val, ⟨hM.le_map_of_le x.property.1 hu,
        hM.map_le_of_le x.property.2 hv⟩⟩ : Set.Icc u v)) :=
  hM.restrict_of_ordConnected Set.ordConnected_Icc fun _ hx ↦
    ⟨hM.le_map_of_le hx.1 hu, hM.map_le_of_le hx.2 hv⟩

/-- Restriction of a special matching to `Set.Ici u` in an `ℕ`-graded poset when `u ⋖ M u`. -/
theorem restrict_Ici_of_gradeOrder [GradeOrder ℕ P] (hM : IsSpecialMatching M) {u : P}
    (hu : u ⋖ M u) :
    IsSpecialMatching (fun x : Set.Ici u ↦
      (⟨M x.val, hM.le_map_of_le_of_gradeOrder x.property hu⟩ : Set.Ici u)) :=
  hM.restrict_of_ordConnected Set.ordConnected_Ici fun _ hx ↦
    hM.le_map_of_le_of_gradeOrder hx hu

/-- Restriction of a special matching to `Set.Iic v` in an `ℕ`-graded poset when `M v ⋖ v`. -/
theorem restrict_Iic_of_gradeOrder [GradeOrder ℕ P] (hM : IsSpecialMatching M) {v : P}
    (hv : M v ⋖ v) :
    IsSpecialMatching (fun x : Set.Iic v ↦
      (⟨M x.val, hM.map_le_of_le_of_gradeOrder x.property hv⟩ : Set.Iic v)) :=
  hM.restrict_of_ordConnected Set.ordConnected_Iic fun _ hx ↦
    hM.map_le_of_le_of_gradeOrder hx hv

/-- Restriction of a special matching to `Set.Icc u v` in an `ℕ`-graded poset when `u ⋖ M u` and
`M v ⋖ v`. -/
theorem restrict_Icc_of_gradeOrder [GradeOrder ℕ P] (hM : IsSpecialMatching M) {u v : P}
    (hu : u ⋖ M u) (hv : M v ⋖ v) :
    IsSpecialMatching (fun x : Set.Icc u v ↦
      (⟨M x.val, ⟨hM.le_map_of_le_of_gradeOrder x.property.1 hu,
        hM.map_le_of_le_of_gradeOrder x.property.2 hv⟩⟩ : Set.Icc u v)) :=
  hM.restrict_of_ordConnected Set.ordConnected_Icc fun _ hx ↦
    ⟨hM.le_map_of_le_of_gradeOrder hx.1 hu, hM.map_le_of_le_of_gradeOrder hx.2 hv⟩

/-- For any upper set `U` in an `ℕ`-graded poset, `{x ∈ U | M x ∈ U}` is an upper set. -/
theorem isUpperSet_inter_preimage_of_gradeOrder [GradeOrder ℕ P] (hM : IsSpecialMatching M)
    {U : Set P} (hU : IsUpperSet U) : IsUpperSet {x : P | x ∈ U ∧ M x ∈ U} := by
  intro x y hxy ⟨hx, hMx⟩
  refine ⟨hU hxy hx, ?_⟩
  rcases hM.covBy_or y with _ | hy
  · rcases hM.covBy_or x with hx' | hx'
    · exact hU (hM.map_le_map_of_le_of_map_covBy_of_gradeOrder hxy hx') hMx
    · exact hU (hM.le_map_of_le_of_gradeOrder hxy hx') hx
  · exact hU (hxy.trans hy.le) hx

/-- For any upper set `U` in a locally finite poset, `{x ∈ U | M x ∈ U}` is an upper set. -/
theorem isUpperSet_inter_preimage [LocallyFiniteOrder P] (hM : IsSpecialMatching M)
    {U : Set P} (hU : IsUpperSet U) : IsUpperSet {x : P | x ∈ U ∧ M x ∈ U} := by
  intro x y hxy ⟨hx, hMx⟩
  refine ⟨hU hxy hx, ?_⟩
  rcases hM.covBy_or y with _ | hy
  · rcases hM.covBy_or x with hx' | hx'
    · exact hU (hM.map_le_map_of_le_of_map_covBy hxy hx') hMx
    · exact hU (hM.le_map_of_le hxy hx') hx
  · exact hU (hxy.trans hy.le) hx

end IsSpecialMatching

/-! ### Partial and Maximal Partial Special Matchings -/

/-- A partial special matching of a poset `P` is a special matching defined on an upper set
(order filter) `F` of `P`. -/
def IsPartialSpecialMatching (F : UpperSet P) (M : F → F) : Prop :=
  IsSpecialMatching M

theorem isPartialSpecialMatching_def {F : UpperSet P} {M : F → F} :
    IsPartialSpecialMatching F M ↔ IsSpecialMatching M := Iff.rfl

/-- A partial special matching `(F, M)` of `P` is maximal if it cannot be extended to a special
matching on an upper set `F'` strictly containing `F` as a subset. -/
def IsMaximalPartialSpecialMatching (F : UpperSet P) (M : F → F) : Prop :=
  IsPartialSpecialMatching F M ∧
    ∀ (F' : UpperSet P) (hF : (F : Set P) ⊂ (F' : Set P)) (M' : F' → F'),
      IsSpecialMatching M' → ¬ (∀ x : F, (M' ⟨x.val, hF.1 x.property⟩ : P) = (M x : P))

theorem isMaximalPartialSpecialMatching_def {F : UpperSet P} {M : F → F} :
    IsMaximalPartialSpecialMatching F M ↔
      IsPartialSpecialMatching F M ∧
        ∀ (F' : UpperSet P) (hF : (F : Set P) ⊂ (F' : Set P)) (M' : F' → F'),
          IsSpecialMatching M' → ¬ (∀ x : F, (M' ⟨x.val, hF.1 x.property⟩ : P) = (M x : P)) :=
            Iff.rfl

theorem IsMaximalPartialSpecialMatching.isPartialSpecialMatching {F : UpperSet P} {M : F → F}
    (h : IsMaximalPartialSpecialMatching F M) : IsPartialSpecialMatching F M := h.1

theorem IsMaximalPartialSpecialMatching.isSpecialMatching {F : UpperSet P} {M : F → F}
    (h : IsMaximalPartialSpecialMatching F M) : IsSpecialMatching M := h.1

/-- Any special matching defined on the full upper set `(⊥ : UpperSet P)` (carrier `Set.univ`)
is automatically a maximal partial special matching. -/
theorem isMaximalPartialSpecialMatching_univ {M : (⊥ : UpperSet P) → (⊥ : UpperSet P)}
    (hM : IsSpecialMatching M) : IsMaximalPartialSpecialMatching (⊥ : UpperSet P) M :=
  ⟨hM, fun _ hF _ _ _ ↦ hF.2 fun x _ ↦ Set.mem_univ x⟩

end SpecialMatching

/-! ### Thin Posets and Max-Flipclasses -/

/-- An `ℕ`-graded poset `P` is thin if every rank-two interval `Set.Icc x y` (with `x ≤ y` and
`grade ℕ y = grade ℕ x + 2`) has cardinality `4`. -/
def IsThinPoset (P : Type*) [PartialOrder P] [GradeOrder ℕ P] : Prop :=
  ∀ x y : P, x ≤ y → grade ℕ y = grade ℕ x + 2 → Nat.card (Set.Icc x y) = 4

/-- A single flip step replaces one interior element `a` of a covering chain `[..., x, a, y, ...]`
with a distinct element `b ≠ a` satisfying `x ⋖ b ⋖ y`. -/
def ChainFlipStep {P : Type*} [PartialOrder P] (l₁ l₂ : List P) : Prop :=
  ∃ (pre suf : List P) (x a b y : P),
    a ≠ b ∧ x ⋖ a ∧ a ⋖ y ∧ x ⋖ b ∧ b ⋖ y ∧
    l₁ = pre ++ [x, a, y] ++ suf ∧ l₂ = pre ++ [x, b, y] ++ suf

/-- Flip equivalence on covering chains is the reflexive-transitive closure of `ChainFlipStep`. -/
def ChainFlipEquiv {P : Type*} [PartialOrder P] (l₁ l₂ : List P) : Prop :=
  Relation.ReflTransGen ChainFlipStep l₁ l₂

/-- A bounded poset `P` has a unique max-flipclass if it admits at least one maximal chain and
any two maximal chains are flip-equivalent. -/
def HasUniqueMaxFlipClass (P : Type*) [PartialOrder P] [BoundedOrder P] : Prop :=
  (∃ l : List P, IsMaximalChain l) ∧
    ∀ l₁ l₂ : List P, IsMaximalChain l₁ → IsMaximalChain l₂ → ChainFlipEquiv l₁ l₂

/-- A poset `P` has unique interval max-flipclasses if every closed interval `[a, b]` (`a ≤ b`)
admits a saturated chain and any two saturated chains from `a` to `b` are flip-equivalent. -/
def HasUniqueIntervalMaxFlipClass (P : Type*) [PartialOrder P] : Prop :=
  ∀ a b : P, a ≤ b →
    (∃ l : List P, IsSaturatedChain a b l) ∧
      ∀ l₁ l₂ : List P, IsSaturatedChain a b l₁ → IsSaturatedChain a b l₂ →
        ChainFlipEquiv l₁ l₂

section ThinAndFlip

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

theorem isThinPoset_def [GradeOrder ℕ P] :
    IsThinPoset P ↔
      ∀ x y : P, x ≤ y → grade ℕ y = grade ℕ x + 2 → Nat.card (Set.Icc x y) = 4 := Iff.rfl

/-- In an `ℕ`-graded poset, `Set.Icc x y` has cardinality `4` (for `x ≤ y` with
`grade ℕ y = grade ℕ x + 2`) iff `Set.Ioo x y` is a two-element set `{a, b}` with `a ≠ b`. -/
theorem natCard_Icc_eq_four_iff_exists_Ioo_eq_pair [GradeOrder ℕ P] {x y : P}
    (hxy : x ≤ y) (hgr : grade ℕ y = grade ℕ x + 2) :
    Nat.card (Set.Icc x y) = 4 ↔ ∃ a b : P, a ≠ b ∧ Set.Ioo x y = {a, b} := by
  have hlt : x < y := hxy.lt_of_ne fun h ↦ by subst h; omega
  have hdisj : Disjoint (Set.Ioo x y) {x, y} := Set.disjoint_iff.mpr fun z ⟨⟨h1, h2⟩, hz⟩ ↦
    hz.elim (fun heq ↦ h1.ne heq.symm) (fun heq ↦ h2.ne heq)
  have hunion : Set.Icc x y = Set.Ioo x y ∪ {x, y} := by
    ext z
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxz, hzy⟩
      rcases hxz.eq_or_lt with rfl | hxz'
      · exact Or.inr (Or.inl rfl)
      · rcases hzy.eq_or_lt with rfl | hzy'
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨hxz', hzy'⟩
    · rintro (⟨hxz, hzy⟩ | rfl | rfl)
      · exact ⟨hxz.le, hzy.le⟩
      · exact ⟨le_rfl, hxy⟩
      · exact ⟨hxy, le_rfl⟩
  rw [Nat.card_coe_set_eq]
  constructor
  · intro hcard
    have hfin_oo : (Set.Ioo x y).Finite :=
      (Set.finite_of_ncard_ne_zero (by omega)).subset Set.Ioo_subset_Icc_self
    have hsum : (Set.Icc x y).ncard = (Set.Ioo x y).ncard + ({x, y} : Set P).ncard := by
      rw [hunion]; exact Set.ncard_union_eq hdisj hfin_oo (Set.toFinite _)
    have hpair : ({x, y} : Set P).ncard = 2 := Set.ncard_pair hlt.ne
    exact Set.ncard_eq_two.mp (by omega)
  · rintro ⟨a, b, hab, hoo⟩
    have hfin_oo : (Set.Ioo x y).Finite := by rw [hoo]; exact Set.toFinite _
    rw [hunion, Set.ncard_union_eq hdisj hfin_oo (Set.toFinite _), hoo,
      Set.ncard_pair hab, Set.ncard_pair hlt.ne]

/-- In an `ℕ`-graded poset with `grade ℕ y = grade ℕ x + 2`, `z ∈ Set.Ioo x y ↔ x ⋖ z ∧ z ⋖ y`. -/
theorem mem_Ioo_iff_covBy_and_covBy [GradeOrder ℕ P] {x y z : P}
    (hgr : grade ℕ y = grade ℕ x + 2) : z ∈ Set.Ioo x y ↔ x ⋖ z ∧ z ⋖ y := by
  refine ⟨fun ⟨hxz, hzy⟩ ↦ ?_, fun ⟨hxz, hzy⟩ ↦ ⟨hxz.lt, hzy.lt⟩⟩
  have h1 : grade ℕ x < grade ℕ z := grade_strictMono hxz
  have h2 : grade ℕ z < grade ℕ y := grade_strictMono hzy
  rw [covBy_iff_lt_and_grade_add_one, covBy_iff_lt_and_grade_add_one]
  exact ⟨⟨hxz, by omega⟩, ⟨hzy, by omega⟩⟩

/-- Characterization of thin posets via open rank-two intervals having exactly two elements. -/
theorem isThinPoset_iff_exists_Ioo_eq_pair [GradeOrder ℕ P] :
    IsThinPoset P ↔
      ∀ x y : P, x ≤ y → grade ℕ y = grade ℕ x + 2 → ∃ a b : P, a ≠ b ∧ Set.Ioo x y = {a, b} :=
  ⟨fun h x y hxy hgr ↦ (natCard_Icc_eq_four_iff_exists_Ioo_eq_pair hxy hgr).mp (h x y hxy hgr),
   fun h x y hxy hgr ↦ (natCard_Icc_eq_four_iff_exists_Ioo_eq_pair hxy hgr).mpr (h x y hxy hgr)⟩

/-- In a thin poset, every covering chain `x ⋖ a ⋖ y` has a unique flip partner `b ≠ a` with
`x ⋖ b ⋖ y`. -/
theorem IsThinPoset.existsUnique_covBy_ne [GradeOrder ℕ P] (hThin : IsThinPoset P)
    {x a y : P} (hxa : x ⋖ a) (hay : a ⋖ y) : ∃! b : P, b ≠ a ∧ x ⋖ b ∧ b ⋖ y := by
  have hgr : grade ℕ y = grade ℕ x + 2 := by
    have h1 := (covBy_iff_lt_and_grade_add_one.mp hxa).2
    have h2 := (covBy_iff_lt_and_grade_add_one.mp hay).2
    omega
  obtain ⟨u, v, huv, hoo⟩ :=
    (isThinPoset_iff_exists_Ioo_eq_pair.mp hThin) x y (hxa.le.trans hay.le) hgr
  rcases (hoo ▸ ⟨hxa.lt, hay.lt⟩ : a ∈ ({u, v} : Set P)) with rfl | rfl
  · refine ⟨v, ⟨huv.symm, (mem_Ioo_iff_covBy_and_covBy hgr).mp (hoo ▸ Set.mem_insert_of_mem _ rfl)⟩,
      fun b ⟨hbne, hxb, hby⟩ ↦ ?_⟩
    rcases (hoo ▸ ⟨hxb.lt, hby.lt⟩ : b ∈ ({a, v} : Set P)) with rfl | rfl
    · exact (hbne rfl).elim
    · rfl
  · refine ⟨u, ⟨huv, (mem_Ioo_iff_covBy_and_covBy hgr).mp (hoo ▸ Set.mem_insert _ _)⟩,
      fun b ⟨hbne, hxb, hby⟩ ↦ ?_⟩
    rcases (hoo ▸ ⟨hxb.lt, hby.lt⟩ : b ∈ ({u, a} : Set P)) with rfl | rfl
    · rfl
    · exact (hbne rfl).elim

theorem chainFlipStep_def {l₁ l₂ : List P} :
    ChainFlipStep l₁ l₂ ↔
      ∃ (pre suf : List P) (x a b y : P),
        a ≠ b ∧ x ⋖ a ∧ a ⋖ y ∧ x ⋖ b ∧ b ⋖ y ∧
        l₁ = pre ++ [x, a, y] ++ suf ∧ l₂ = pre ++ [x, b, y] ++ suf := Iff.rfl

theorem ChainFlipStep.symm {l₁ l₂ : List P} (h : ChainFlipStep l₁ l₂) : ChainFlipStep l₂ l₁ := by
  obtain ⟨pre, suf, x, a, b, y, hne, hxa, hay, hxb, hby, rfl, rfl⟩ := h
  exact ⟨pre, suf, x, b, a, y, hne.symm, hxb, hby, hxa, hay, rfl, rfl⟩

theorem ChainFlipStep.append_left {l₁ l₂ : List P} (h : ChainFlipStep l₁ l₂) (pre' : List P) :
    ChainFlipStep (pre' ++ l₁) (pre' ++ l₂) := by
  obtain ⟨pre, suf, x, a, b, y, hne, hxa, hay, hxb, hby, rfl, rfl⟩ := h
  exact ⟨pre' ++ pre, suf, x, a, b, y, hne, hxa, hay, hxb, hby,
    by simp [List.append_assoc], by simp [List.append_assoc]⟩

theorem ChainFlipStep.append_right {l₁ l₂ : List P} (h : ChainFlipStep l₁ l₂) (suf' : List P) :
    ChainFlipStep (l₁ ++ suf') (l₂ ++ suf') := by
  obtain ⟨pre, suf, x, a, b, y, hne, hxa, hay, hxb, hby, rfl, rfl⟩ := h
  exact ⟨pre, suf ++ suf', x, a, b, y, hne, hxa, hay, hxb, hby,
    by simp [List.append_assoc], by simp [List.append_assoc]⟩

theorem ChainFlipStep.cons {l₁ l₂ : List P} (h : ChainFlipStep l₁ l₂) (c : P) :
    ChainFlipStep (c :: l₁) (c :: l₂) := h.append_left [c]

theorem ChainFlipStep.map_of_ordConnected {l₁ l₂ : List P} (h : ChainFlipStep l₁ l₂)
    (f : P ↪o Q) (hf : (Set.range f).OrdConnected) : ChainFlipStep (l₁.map f) (l₂.map f) := by
  obtain ⟨pre, suf, x, a, b, y, hne, hxa, hay, hxb, hby, rfl, rfl⟩ := h
  exact ⟨pre.map f, suf.map f, f x, f a, f b, f y, f.injective.ne hne,
    hxa.image f hf, hay.image f hf, hxb.image f hf, hby.image f hf,
    by simp [List.map_append], by simp [List.map_append]⟩

omit [PartialOrder P] in
private lemma isChain_append_middle {R : P → P → Prop} {pre suf : List P} {x a b y : P}
    (h1 : (pre ++ [x, a, y] ++ suf).IsChain R) (hxb : R x b) (hby : R b y) :
    (pre ++ [x, b, y] ++ suf).IsChain R := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.isChain_cons_cons] at h1 ⊢
    exact ⟨hxb, hby, h1.2.2⟩
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at h1 ⊢
      exact ⟨h1.1, hxb, hby, h1.2.2.2⟩
    | cons p' ps' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

theorem ChainFlipStep.isSaturatedChain {a b : P} {l₁ l₂ : List P}
    (hstep : ChainFlipStep l₁ l₂) (hl : IsSaturatedChain a b l₁) : IsSaturatedChain a b l₂ := by
  obtain ⟨pre, suf, x, u, v, y, _, _, _, hxv, hvy, rfl, rfl⟩ := hstep
  rcases hl with ⟨hch, hhead, hlast⟩
  refine ⟨isChain_append_middle hch hxv hvy, ?_, ?_⟩
  · cases pre <;> simpa using hhead
  · cases suf with
    | nil => simpa using hlast
    | cons s ss =>
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil s ss)] at hlast ⊢; exact hlast

theorem ChainFlipStep.isSaturatedChain_iff {a b : P} {l₁ l₂ : List P}
    (hstep : ChainFlipStep l₁ l₂) : IsSaturatedChain a b l₁ ↔ IsSaturatedChain a b l₂ :=
  ⟨hstep.isSaturatedChain, hstep.symm.isSaturatedChain⟩

theorem chainFlipEquiv_def {l₁ l₂ : List P} :
    ChainFlipEquiv l₁ l₂ ↔ Relation.ReflTransGen ChainFlipStep l₁ l₂ := Iff.rfl

theorem ChainFlipEquiv.refl (l : List P) : ChainFlipEquiv l l := Relation.ReflTransGen.refl

theorem ChainFlipEquiv.single {l₁ l₂ : List P} (h : ChainFlipStep l₁ l₂) :
    ChainFlipEquiv l₁ l₂ := Relation.ReflTransGen.single h

theorem ChainFlipEquiv.trans {l₁ l₂ l₃ : List P}
    (h₁ : ChainFlipEquiv l₁ l₂) (h₂ : ChainFlipEquiv l₂ l₃) : ChainFlipEquiv l₁ l₃ :=
  Relation.ReflTransGen.trans h₁ h₂

theorem ChainFlipEquiv.symm {l₁ l₂ : List P} (h : ChainFlipEquiv l₁ l₂) :
    ChainFlipEquiv l₂ l₁ := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact (ChainFlipEquiv.single hstep.symm).trans ih

theorem ChainFlipEquiv.append_left {l₁ l₂ : List P} (h : ChainFlipEquiv l₁ l₂) (pre : List P) :
    ChainFlipEquiv (pre ++ l₁) (pre ++ l₂) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans (.single (hstep.append_left pre))

theorem ChainFlipEquiv.append_right {l₁ l₂ : List P} (h : ChainFlipEquiv l₁ l₂) (suf : List P) :
    ChainFlipEquiv (l₁ ++ suf) (l₂ ++ suf) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans (.single (hstep.append_right suf))

theorem ChainFlipEquiv.cons {l₁ l₂ : List P} (h : ChainFlipEquiv l₁ l₂) (c : P) :
    ChainFlipEquiv (c :: l₁) (c :: l₂) := h.append_left [c]

theorem ChainFlipEquiv.map_of_ordConnected {l₁ l₂ : List P} (h : ChainFlipEquiv l₁ l₂)
    (f : P ↪o Q) (hf : (Set.range f).OrdConnected) : ChainFlipEquiv (l₁.map f) (l₂.map f) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans (.single (hstep.map_of_ordConnected f hf))

theorem ChainFlipEquiv.isSaturatedChain_iff {a b : P} {l₁ l₂ : List P}
    (h : ChainFlipEquiv l₁ l₂) : IsSaturatedChain a b l₁ ↔ IsSaturatedChain a b l₂ := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans hstep.isSaturatedChain_iff

theorem hasUniqueMaxFlipClass_def [BoundedOrder P] :
    HasUniqueMaxFlipClass P ↔
      (∃ l : List P, IsMaximalChain l) ∧
        ∀ l₁ l₂ : List P, IsMaximalChain l₁ → IsMaximalChain l₂ → ChainFlipEquiv l₁ l₂ := Iff.rfl

theorem hasUniqueMaxFlipClass_iff_of_gradeOrder [BoundedOrder P] [GradeOrder ℕ P] :
    HasUniqueMaxFlipClass P ↔
      ∀ l₁ l₂ : List P, IsMaximalChain l₁ → IsMaximalChain l₂ → ChainFlipEquiv l₁ l₂ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨exists_isMaximalChain_of_gradeOrder, h⟩⟩

theorem hasUniqueIntervalMaxFlipClass_def :
    HasUniqueIntervalMaxFlipClass P ↔
      ∀ a b : P, a ≤ b →
        (∃ l : List P, IsSaturatedChain a b l) ∧
          ∀ l₁ l₂ : List P, IsSaturatedChain a b l₁ → IsSaturatedChain a b l₂ →
            ChainFlipEquiv l₁ l₂ := Iff.rfl

private lemma map_pmap_subtype {s : Set P} (l : List P) (hl : ∀ x ∈ l, x ∈ s) :
    (l.pmap (fun x hx ↦ (⟨x, hx⟩ : s)) hl).map (OrderEmbedding.subtype (· ∈ s)) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simpa using ih (fun z hz ↦ hl z (List.mem_cons_of_mem _ hz))

/-- Bridge between `HasUniqueMaxFlipClass (Set.Icc a b)` and saturated chains from `a` to `b` in
the ambient poset `P`. -/
theorem hasUniqueMaxFlipClass_Icc_iff {a b : P} [Fact (a ≤ b)] :
    HasUniqueMaxFlipClass (Set.Icc a b) ↔
      (∃ l : List P, IsSaturatedChain a b l) ∧
        ∀ l₁ l₂ : List P, IsSaturatedChain a b l₁ → IsSaturatedChain a b l₂ →
          ChainFlipEquiv l₁ l₂ := by
  let emb : Set.Icc a b ↪o P := OrderEmbedding.subtype (· ∈ Set.Icc a b)
  have hord : (Set.range emb).OrdConnected := by
    rw [show Set.range emb = Set.Icc a b from Subtype.range_coe]; exact Set.ordConnected_Icc
  have hcov : ∀ x y : Set.Icc a b, x ⋖ y ↔ (x : P) ⋖ (y : P) := fun x y ↦
    (hord.apply_covBy_apply_iff emb).symm
  have liftChain : ∀ l : List P, IsSaturatedChain a b l →
      ∃ l' : List (Set.Icc a b), IsMaximalChain l' ∧ l'.map emb = l := by
    intro l hl
    have hmem := hl.mem_Icc
    refine ⟨l.pmap (fun x hx ↦ ⟨x, hx⟩) hmem, ?_, map_pmap_subtype l hmem⟩
    rcases hl with ⟨hch, hhead, hlast⟩
    refine ⟨(List.isChain_pmap _ _).mpr (hch.imp_of_mem_imp fun x y hx hy hxy ↦
      ⟨hmem x hx, hmem y hy, (hcov _ _).mpr hxy⟩), ?_, ?_⟩
    · cases l with
      | nil => simp at hhead
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead; rfl
    · cases l using List.reverseRecOn with
      | nil => simp at hlast
      | append_singleton xs x =>
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        simp only [List.pmap_append, List.pmap, List.getLast?_append_of_ne_nil _
          (List.cons_ne_nil _ _), List.getLast?_singleton]; rfl
  have unmapStep : ∀ {l₁ l₂ : List (Set.Icc a b)},
      ChainFlipStep (l₁.map emb) (l₂.map emb) → ChainFlipStep l₁ l₂ := by
    intro l₁ l₂ ⟨pre, suf, x, u, v, y, hne, hxu, huy, hxv, hvy, heq1, heq2⟩
    have hmem : ∀ z ∈ pre ++ [x, u, y] ++ suf, z ∈ Set.Icc a b := fun z hz ↦ by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp (heq1.symm ▸ hz); exact w.property
    have hxmem : x ∈ Set.Icc a b := hmem x (by simp)
    have hymem : y ∈ Set.Icc a b := hmem y (by simp)
    have humem : u ∈ Set.Icc a b := ⟨hxmem.1.trans hxu.le, huy.le.trans hymem.2⟩
    have hvmem : v ∈ Set.Icc a b := ⟨hxmem.1.trans hxv.le, hvy.le.trans hymem.2⟩
    let pre' : List (Set.Icc a b) :=
      pre.pmap (fun z hz ↦ ⟨z, hz⟩) (fun z hz ↦ hmem z (by simp [hz]))
    let suf' : List (Set.Icc a b) :=
      suf.pmap (fun z hz ↦ ⟨z, hz⟩) (fun z hz ↦ hmem z (by simp [hz]))
    refine ⟨pre', suf', ⟨x, hxmem⟩, ⟨u, humem⟩, ⟨v, hvmem⟩, ⟨y, hymem⟩,
      fun h ↦ hne (congrArg Subtype.val h), (hcov _ _).mpr hxu, (hcov _ _).mpr huy,
      (hcov _ _).mpr hxv, (hcov _ _).mpr hvy, ?_, ?_⟩
    · apply List.map_injective_iff.mpr emb.injective
      rw [heq1, List.map_append, List.map_append, map_pmap_subtype, map_pmap_subtype]; rfl
    · apply List.map_injective_iff.mpr emb.injective
      rw [heq2, List.map_append, List.map_append, map_pmap_subtype, map_pmap_subtype]; rfl
  constructor
  · rintro ⟨⟨l, hl⟩, huniq⟩
    refine ⟨⟨l.map emb, hl.map_of_ordConnected emb hord⟩, fun l₁ l₂ h₁ h₂ ↦ ?_⟩
    obtain ⟨l₁', hl₁', rfl⟩ := liftChain l₁ h₁
    obtain ⟨l₂', hl₂', rfl⟩ := liftChain l₂ h₂
    exact (huniq l₁' l₂' hl₁' hl₂').map_of_ordConnected emb hord
  · rintro ⟨⟨l, hl⟩, huniq⟩
    obtain ⟨l', hl', _⟩ := liftChain l hl
    refine ⟨⟨l', hl'⟩, fun l₁ l₂ h₁ h₂ ↦ ?_⟩
    have hfl := huniq (l₁.map emb) (l₂.map emb)
      (h₁.map_of_ordConnected emb hord) (h₂.map_of_ordConnected emb hord)
    have haux : ∀ m₁ m₂ : List P, ChainFlipEquiv m₁ m₂ →
        ∀ l₁' l₂' : List (Set.Icc a b), m₁ = l₁'.map emb → m₂ = l₂'.map emb →
          IsSaturatedChain a b m₁ → ChainFlipEquiv l₁' l₂' := by
      intro m₁ m₂ hfl'
      induction hfl' with
      | refl =>
        intro l₁' l₂' h1 h2 _
        rw [List.map_injective_iff.mpr emb.injective (h1.symm.trans h2)]; exact .refl _
      | @tail m₂ m₃ h12 h23 ih =>
        intro l₁' l₃' h1 h3 hsat1
        obtain ⟨l₂', _, hl₂'⟩ := liftChain m₂ ((ChainFlipEquiv.isSaturatedChain_iff h12).mp hsat1)
        exact (ih l₁' l₂' h1 hl₂'.symm hsat1).trans (.single (unmapStep (by rwa [hl₂', ← h3])))
    exact haux _ _ hfl l₁ l₂ rfl rfl (h₁.map_of_ordConnected emb hord)

end ThinAndFlip

/-! ### Concrete Nontrivial Witnesses -/

section Witnesses

/-- Boolean negation is a special matching on `Bool`. -/
theorem isSpecialMatching_not_bool : IsSpecialMatching (fun b : Bool ↦ !b) := by
  refine ⟨Bool.not_not, fun b ↦ ?_, fun x y hxy hne ↦ ?_⟩
  · cases b
    · exact Or.inr ⟨by decide, fun z h1 h2 ↦ by cases z <;> simp_all⟩
    · exact Or.inl ⟨by decide, fun z h1 h2 ↦ by cases z <;> simp_all⟩
  · cases x <;> cases y
    · exact (hxy.ne rfl).elim
    · exact (hne rfl).elim
    · exact absurd hxy.lt (by decide)
    · exact (hxy.ne rfl).elim

/-- The 3-element chain `Fin 3` admits no special matching (odd cardinality). -/
theorem not_exists_isSpecialMatching_fin3 : ¬ ∃ M : Fin 3 → Fin 3, IsSpecialMatching M := by
  rintro ⟨M, hM⟩
  have h0' : (0 : Fin 3) ⋖ M 0 :=
    (hM.covBy_or 0).resolve_left fun h ↦ absurd h.lt (Fin.not_lt_zero _)
  have hM0 : M 0 = 1 := by
    have hv := (M 0).isLt
    have hne0 : (M 0).val ≠ 0 := fun h ↦ h0'.ne (Fin.ext h).symm
    have hne2 : (M 0).val ≠ 2 := fun h ↦
      h0'.2 (show (0 : Fin 3) < 1 by decide) (show (1 : Fin 3) < M 0 by rw [Fin.lt_def]; omega)
    exact Fin.ext (by omega)
  rcases hM.covBy_or 2 with h | h
  · have hM2 : M 2 = 1 := by
      have hv := (M 2).isLt
      have hne2 : (M 2).val ≠ 2 := fun heq ↦ h.ne (Fin.ext heq)
      have hne0 : (M 2).val ≠ 0 := fun heq ↦
        h.2 (show M 2 < (1 : Fin 3) by rw [Fin.lt_def]; omega) (show (1 : Fin 3) < 2 by decide)
      exact Fin.ext (by omega)
    exact absurd (hM.injective (hM0.trans hM2.symm)) (by decide)
  · have := h.lt; rw [Fin.lt_def] at this; omega

private lemma prod_bool_lt_iff {a₁ b₁ a₂ b₂ : Bool} :
    (a₁, b₁) < (a₂, b₂) ↔ (a₁ ≤ a₂ ∧ b₁ ≤ b₂) ∧ ¬ (a₂ ≤ a₁ ∧ b₂ ≤ b₁) := lt_iff_le_not_ge

/-- Swapping the first coordinate is a special matching on `Bool × Bool`. -/
theorem isSpecialMatching_swapFst_bool :
    IsSpecialMatching (fun p : Bool × Bool ↦ (!p.1, p.2)) := by
  refine ⟨fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl,
    fun ⟨a, b⟩ ↦ ?_, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hxy hne ↦ ?_⟩
  · cases a <;> cases b
    · exact Or.inr ⟨prod_bool_lt_iff.mpr (by decide), fun ⟨c, d⟩ h1 h2 ↦ by
        rw [prod_bool_lt_iff] at h1 h2; cases c <;> cases d <;> revert h1 h2 <;> decide⟩
    · exact Or.inr ⟨prod_bool_lt_iff.mpr (by decide), fun ⟨c, d⟩ h1 h2 ↦ by
        rw [prod_bool_lt_iff] at h1 h2; cases c <;> cases d <;> revert h1 h2 <;> decide⟩
    · exact Or.inl ⟨prod_bool_lt_iff.mpr (by decide), fun ⟨c, d⟩ h1 h2 ↦ by
        rw [prod_bool_lt_iff] at h1 h2; cases c <;> cases d <;> revert h1 h2 <;> decide⟩
    · exact Or.inl ⟨prod_bool_lt_iff.mpr (by decide), fun ⟨c, d⟩ h1 h2 ↦ by
        rw [prod_bool_lt_iff] at h1 h2; cases c <;> cases d <;> revert h1 h2 <;> decide⟩
  · cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂
    all_goals
      first
      | (exfalso; have := prod_bool_lt_iff.mp hxy.lt; revert this; decide)
      | (exfalso; apply hne; decide)
      | decide
      | (exfalso; exact hxy.2 (prod_bool_lt_iff.mpr (by decide :
          (false ≤ true ∧ false ≤ false) ∧ ¬ (true ≤ false ∧ false ≤ false)))
          (prod_bool_lt_iff.mpr (by decide :
          (true ≤ true ∧ false ≤ true) ∧ ¬ (true ≤ true ∧ true ≤ false))))

/-- The 3-element chain `Fin 3` is not a thin poset (its rank-2 interval has 3 elements). -/
theorem not_isThinPoset_fin3 : ¬ @IsThinPoset (Fin 3) _ (GradeOrder.finToNat 3) := by
  intro h
  have h4 := h (0 : Fin 3) (2 : Fin 3) (by decide) (by decide)
  have hIcc : Set.Icc (0 : Fin 3) (2 : Fin 3) = Set.univ := by ext x; simp [Fin.le_def]; omega
  rw [hIcc, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin] at h4
  omega

/-- Coordinate-sum grading on `Bool × Bool`. -/
@[instance_reducible]
def gradeOrderBoolProd : GradeOrder ℕ (Bool × Bool) where
  grade p := p.1.toNat + p.2.toNat
  grade_strictMono := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have h' := prod_bool_lt_iff.mp h
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
      first | (exfalso; revert h'; decide) | decide
  covBy_grade := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have h' := prod_bool_lt_iff.mp h.lt
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂
    all_goals
      first
      | (exfalso; revert h'; decide)
      | (exfalso; exact h.2 (prod_bool_lt_iff.mpr (by decide :
          (false ≤ true ∧ false ≤ false) ∧ ¬ (true ≤ false ∧ false ≤ false)))
          (prod_bool_lt_iff.mpr (by decide :
          (true ≤ true ∧ false ≤ true) ∧ ¬ (true ≤ true ∧ true ≤ false))))
      | (rw [Nat.covBy_iff_add_one_eq]; decide)

/-- The 2-cube `Bool × Bool` is a thin poset under the coordinate-sum grading. -/
theorem isThinPoset_bool_prod : @IsThinPoset (Bool × Bool) _ gradeOrderBoolProd := by
  let _ : GradeOrder ℕ (Bool × Bool) := gradeOrderBoolProd
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hle hgr
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂
  all_goals
    first
    | (exfalso; revert hle; decide)
    | (exfalso; change _ = _ at hgr; revert hgr; decide)
    | (have hIcc : Set.Icc (false, false) (true, true) = Set.univ := by
        ext ⟨x, y⟩; cases x <;> cases y <;> simp
       rw [hIcc, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_prod, Nat.card_eq_fintype_card,
        Fintype.card_bool])

end Witnesses

end Order
