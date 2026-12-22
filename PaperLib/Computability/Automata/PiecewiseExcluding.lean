module

public import Mathlib.Computability.Language
public import Mathlib.Order.WellQuasiOrder

import Mathlib.Basic.Finite.Prod

/-!
# Well-Quasi-Orderings and Piecewise-Excluding Geodesic Word Languages

This module develops finite minimal coinitial bases in well-quasi-ordered partial orders, word
letter-count vectors, piecewise-excluding formal languages, the Hermiller–Holt–Rees theorem for
abelian geodesic word languages, and filtered segment letter-count vectors for stratified geodesic
languages over monoids with pairwise commuting `p = false` generators:

1. Finite minimal coinitial bases in well-quasi-ordered partial orders
   (`WellQuasiOrderedLE.exists_finite_subset_le`) and word letter-count vectors (`List.countVec`,
   `List.exists_perm_sublist_of_countVec_le`).
2. Piecewise cylinders (`Language.piecewiseCylinder`), piecewise-excluding languages
   (`Language.excludingPiecewise`, `Language.IsPiecewiseExcluding`), and the subword-closed
   permutation-invariant criterion
   (`Language.IsPiecewiseExcluding.of_sublist_closed_of_perm_invariant`).
3. Geodesic words and languages (`Language.IsGeodesicWord`, `Language.geoLanguage`), the
   Hermiller–Holt–Rees theorem for commutative groups
   (`Language.isPiecewiseExcluding_geoLanguage_of_commGroup`), and filtered subword languages and
   segment letter-count vectors (`Language.filterLengthGe`, `Language.filterLengthEq`,
   `List.splitFirst`, `List.segVec`, `List.exists_sublist_of_filter_eq_of_segVec_le`,
   `Language.exists_finite_forbidden_of_filter_eq`,
   `Language.exists_finite_excludingPiecewise_geoLanguage_inf_filterLengthEq`).

## Main declarations

* `WellQuasiOrderedLE.exists_finite_subset_le`, `List.finite_setOf_length_eq`: finite minimal
  coinitial bases in well-quasi-ordered posets and finiteness of fixed-length words over finite
  alphabets.
* `List.countVec`, `List.exists_perm_sublist_of_countVec_le`: letter-count vectors on `List α` and
  permuted scattered-subword extraction from pointwise letter-count domination.
* `Language.piecewiseCylinder`, `Language.excludingPiecewise`, `Language.IsPiecewiseExcluding`,
  `Language.IsPiecewiseExcluding.of_sublist_closed_of_perm_invariant`: piecewise-excluding formal
  languages and their subword-closed permutation-invariant sufficiency criterion.
* `Language.IsGeodesicWord`, `Language.geoLanguage`,
  `Language.isPiecewiseExcluding_geoLanguage_of_commGroup`: geodesic word languages on `(w.map
  Subtype.val).prod` and the Hermiller–Holt–Rees theorem for commutative groups.
* `Language.filterLengthGe`, `Language.filterLengthEq`, `List.splitFirst`, `List.segVec`,
  `List.exists_sublist_of_filter_eq_nil_of_countVec_le`,
  `List.exists_sublist_of_filter_eq_of_segVec_le`, `Language.exists_finite_forbidden_of_filter_eq`,
  `Language.exists_finite_excludingPiecewise_geoLanguage_inf_filterLengthEq`: filtered subword
  languages, segment letter-count vectors, and layerwise finite forbidden subword characterizations
  of geodesic languages.

## References

* Lili Wang, Qingrui Yin, Aifa Wang, *The strong nonfinite basis property of $S_7$*,
  arXiv:2610.13980 (2026) (source licensed under CC BY 4.0).
-/

public section

section WellQuasiOrderAndLetterCounts

open scoped List

variable {P α : Type*}

/-- In a well-quasi-ordered partial order `P`, every subset `S ⊆ P` contains a finite subset
`F ⊆ S` that is coinitial in `S`. -/
theorem WellQuasiOrderedLE.exists_finite_subset_le [PartialOrder P] [WellQuasiOrderedLE P]
    (S : Set P) : ∃ F : Set P, F ⊆ S ∧ F.Finite ∧ ∀ x ∈ S, ∃ m ∈ F, m ≤ x := by
  refine ⟨{x : P | x ∈ S ∧ ∀ y ∈ S, ¬ y < x}, fun _ hx ↦ hx.1,
    WellQuasiOrderedLE.finite_of_isAntichain fun x ⟨hxS, _⟩ _ ⟨_, hy⟩ hne hle ↦
      hy x hxS (lt_of_le_of_ne hle hne), fun x hx ↦ ?_⟩
  obtain ⟨b, ⟨hbS, hbx⟩, hbmin⟩ :=
    wellFounded_lt.has_min {y : P | y ∈ S ∧ y ≤ x} ⟨x, hx, le_rfl⟩
  exact ⟨b, ⟨hbS, fun z hzS hzb ↦ hbmin z ⟨hzS, hzb.le.trans hbx⟩ hzb⟩, hbx⟩

/-- Over a finite alphabet `α`, the set of words of fixed length `k` is finite. -/
theorem List.finite_setOf_length_eq [Finite α] (k : ℕ) :
    {w : List α | w.length = k}.Finite := by
  refine (Set.finite_range (List.ofFn : (Fin k → α) → List α)).subset fun w hw ↦ ?_
  rw [Set.mem_ofPred_eq] at hw; subst hw; exact ⟨fun i ↦ w[i], List.ofFn_get w⟩

/-- Letter-count vector `w.countVec : α → ℕ` of a word `w : List α`. -/
@[expose] def List.countVec [DecidableEq α] (w : List α) (a : α) : ℕ := w.count a

/-- Definitional unfolding of `List.countVec`. -/
theorem List.countVec_def [DecidableEq α] (w : List α) : w.countVec = fun a ↦ w.count a := rfl

/-- Evaluating `w.countVec` at `a` returns `w.count a`. -/
@[simp, grind =]
theorem List.countVec_apply [DecidableEq α] (w : List α) (a : α) : w.countVec a = w.count a := rfl

/-- The letter-count vector of the empty word `[]` is identically zero. -/
@[simp, grind =]
theorem List.countVec_nil [DecidableEq α] : List.countVec ([] : List α) = 0 := by ext a; simp

/-- If `u` is a scattered subword of `w` (`u <+ w`), then `u.countVec ≤ w.countVec` pointwise. -/
theorem List.Sublist.countVec_le [DecidableEq α] {u w : List α} (h : u <+ w) :
    u.countVec ≤ w.countVec := fun a ↦ h.count_le a

/-- Permuted words have equal letter-count vectors. -/
theorem List.Perm.countVec_eq [DecidableEq α] {u w : List α} (h : u.Perm w) :
    u.countVec = w.countVec := funext fun a ↦ h.count_eq a

/-- Two words over `α` are permutations of one another if and only if their letter-count vectors
coincide. -/
theorem List.perm_iff_countVec_eq [DecidableEq α] {u w : List α} :
    u.Perm w ↔ u.countVec = w.countVec := by rw [List.perm_iff_count, funext_iff]; rfl

/-- If `u.countVec ≤ w.countVec` pointwise, then `w` contains a scattered subword `v <+ w` that is
a permutation of `u`. -/
theorem List.exists_perm_sublist_of_countVec_le [DecidableEq α] {u w : List α}
    (hle : u.countVec ≤ w.countVec) : ∃ v : List α, v.Perm u ∧ v <+ w := by
  induction w generalizing u with
  | nil =>
    refine ⟨[], ?_, List.Sublist.slnil⟩
    have h0 : ∀ a : α, u.count a = 0 := fun a ↦
      Nat.eq_zero_of_le_zero (by simpa only [List.countVec_apply, List.count_nil] using hle a)
    cases u with
    | nil => exact List.Perm.nil
    | cons b u' => exfalso; have hb := h0 b; simp at hb
  | cons a w ih =>
    by_cases hau : a ∈ u
    · obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hau
      have hperm : (a :: (u₁ ++ u₂)).Perm (u₁ ++ a :: u₂) := List.perm_middle.symm
      have hle' : (u₁ ++ u₂).countVec ≤ w.countVec := fun x ↦ by
        have hx := hle x
        have hpx : (a :: (u₁ ++ u₂)).count x = (u₁ ++ a :: u₂).count x :=
          congrFun hperm.countVec_eq x
        simp only [List.countVec_apply] at hx ⊢; rw [← hpx] at hx
        by_cases hxa : x = a
        · subst hxa; simp only [List.count_cons_self] at hx; omega
        · simpa only [List.count_cons_of_ne (Ne.symm hxa)] using hx
      rcases ih hle' with ⟨v, hvu, hvw⟩
      exact ⟨a :: v, (hvu.cons a).trans hperm, hvw.cons_cons a⟩
    · have hle' : u.countVec ≤ w.countVec := fun x ↦ by
        have hx := hle x; simp only [List.countVec_apply] at hx ⊢
        by_cases hxa : x = a
        · subst hxa; have h0 : u.count x = 0 := List.count_eq_zero.mpr hau; omega
        · simpa only [List.count_cons_of_ne (Ne.symm hxa)] using hx
      rcases ih hle' with ⟨v, hvu, hvw⟩
      exact ⟨v, hvu, List.Sublist.cons a hvw⟩

end WellQuasiOrderAndLetterCounts

section GeodesicWordLanguages

open scoped List

variable {α M : Type*}

/-- The piecewise cylinder generated by a word `u : List α`, consisting of all words `w` containing
`u` as a scattered subword (`u <+ w`). -/
def Language.piecewiseCylinder (u : List α) : Language α := {w : List α | u <+ w}

/-- Definitional unfolding of `Language.piecewiseCylinder`. -/
theorem Language.piecewiseCylinder_def (u : List α) :
    Language.piecewiseCylinder u = {w : List α | u <+ w} := by rfl

/-- A word `w` belongs to `Language.piecewiseCylinder u` iff `u` is a scattered subword of `w`. -/
@[simp, grind =]
theorem Language.mem_piecewiseCylinder_iff (u w : List α) :
    w ∈ Language.piecewiseCylinder u ↔ u <+ w := by exact Iff.rfl

/-- The piecewise-excluding language avoiding all scattered subwords in `F : Set (List α)`. -/
def Language.excludingPiecewise (F : Set (List α)) : Language α :=
  {w : List α | ∀ u ∈ F, ¬ u <+ w}

/-- Definitional unfolding of `Language.excludingPiecewise`. -/
theorem Language.excludingPiecewise_def (F : Set (List α)) :
    Language.excludingPiecewise F = {w : List α | ∀ u ∈ F, ¬ u <+ w} := by rfl

/-- A word `w` belongs to `Language.excludingPiecewise F` iff no word in `F` is a scattered subword
of `w`. -/
@[simp, grind =]
theorem Language.mem_excludingPiecewise_iff (F : Set (List α)) (w : List α) :
    w ∈ Language.excludingPiecewise F ↔ ∀ u ∈ F, ¬ u <+ w := by exact Iff.rfl

/-- A formal language `L : Language α` is piecewise-excluding if `L = Language.excludingPiecewise F`
for some finite forbidden set `F : Set (List α)`. -/
def Language.IsPiecewiseExcluding (L : Language α) : Prop :=
  ∃ F : Set (List α), F.Finite ∧ L = Language.excludingPiecewise F

/-- Definitional unfolding of `Language.IsPiecewiseExcluding`. -/
theorem Language.isPiecewiseExcluding_def (L : Language α) :
    L.IsPiecewiseExcluding =
      (∃ F : Set (List α), F.Finite ∧ L = Language.excludingPiecewise F) := by
  rfl

/-- A language `L` is piecewise-excluding iff it equals `Language.excludingPiecewise F` for some
finite set `F` of forbidden words. -/
@[simp, grind =]
theorem Language.isPiecewiseExcluding_iff (L : Language α) :
    L.IsPiecewiseExcluding ↔ ∃ F : Set (List α), F.Finite ∧ L = Language.excludingPiecewise F := by
  exact Iff.rfl

/-- The full language `⊤` is piecewise-excluding (with empty forbidden set `F = ∅`). -/
theorem Language.isPiecewiseExcluding_top : (⊤ : Language α).IsPiecewiseExcluding :=
  ⟨∅, Set.finite_empty, by ext w; exact ⟨fun _ _ h ↦ h.elim, fun _ ↦ trivial⟩⟩

/-- Excluding a single word `u : List α` yields a piecewise-excluding language. -/
theorem Language.isPiecewiseExcluding_excludingPiecewise_singleton (u : List α) :
    (Language.excludingPiecewise {u}).IsPiecewiseExcluding :=
  ⟨{u}, Set.finite_singleton u, rfl⟩

/-- When `u ≠ []`, the piecewise-excluding language avoiding `{u}` is nonempty (`≠ ⊥`), since it
contains `[]`. -/
theorem Language.excludingPiecewise_singleton_ne_bot {u : List α} (hu : u ≠ []) :
    Language.excludingPiecewise {u} ≠ ⊥ := by
  intro hbot
  have hmem : ([] : List α) ∈ Language.excludingPiecewise {u} := by
    rw [Language.mem_excludingPiecewise_iff]; rintro v rfl hsub
    exact hu (List.sublist_nil.mp hsub)
  rw [hbot] at hmem; exact hmem

/-- For every word `u : List α`, `Language.excludingPiecewise {u}` is proper (`≠ ⊤`), since it
excludes `u`. -/
theorem Language.excludingPiecewise_singleton_ne_top (u : List α) :
    Language.excludingPiecewise {u} ≠ ⊤ := by
  intro htop
  have hmem : u ∈ (⊤ : Language α) := trivial
  rw [← htop, Language.mem_excludingPiecewise_iff] at hmem
  exact hmem u rfl (List.Sublist.refl u)

/-- Over any nonempty alphabet `α`, there exists a proper nonempty piecewise-excluding language
`L : Language α` (`L ≠ ⊥` and `L ≠ ⊤`). -/
theorem Language.exists_ne_bot_ne_top_isPiecewiseExcluding [Nonempty α] :
    ∃ L : Language α, L ≠ ⊥ ∧ L ≠ ⊤ ∧ L.IsPiecewiseExcluding := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨Language.excludingPiecewise {[a]},
    Language.excludingPiecewise_singleton_ne_bot (List.cons_ne_nil a []),
    Language.excludingPiecewise_singleton_ne_top [a],
    Language.isPiecewiseExcluding_excludingPiecewise_singleton [a]⟩

/-- A singleton language `{[a]}` of a 1-letter word is not piecewise-excluding. -/
theorem Language.not_isPiecewiseExcluding_singleton (a : α) :
    ¬ ({[a]} : Language α).IsPiecewiseExcluding := by
  rintro ⟨F, _, hEq⟩
  have ha : [a] ∈ Language.excludingPiecewise F := hEq ▸ rfl
  have hnil : ([] : List α) ∈ ({[a]} : Language α) :=
    hEq.symm ▸ fun u hu hsub ↦ ha u hu (hsub.trans (List.nil_sublist [a]))
  exact List.cons_ne_nil a [] hnil.symm

/-- Over any nonempty alphabet `α`, there exists a language `L : Language α` that is not
piecewise-excluding. -/
theorem Language.exists_not_isPiecewiseExcluding [Nonempty α] :
    ∃ L : Language α, ¬ L.IsPiecewiseExcluding :=
  let ⟨a⟩ := ‹Nonempty α›; ⟨{[a]}, Language.not_isPiecewiseExcluding_singleton a⟩

/-- Over a finite alphabet `α`, any formal language `L` closed under scattered subwords and
invariant under letter permutations is piecewise-excluding. -/
theorem Language.IsPiecewiseExcluding.of_sublist_closed_of_perm_invariant [Finite α]
    {L : Language α} (hSub : ∀ ⦃u w : List α⦄, u <+ w → w ∈ L → u ∈ L)
    (hPerm : ∀ ⦃u w : List α⦄, u.Perm w → (u ∈ L ↔ w ∈ L)) :
    L.IsPiecewiseExcluding := by
  classical
  obtain ⟨B, hBSub, hBFin, hBMin⟩ :=
    WellQuasiOrderedLE.exists_finite_subset_le (List.countVec '' (Lᶜ : Set (List α)))
  have hChoice : ∀ v : B, ∃ u : List α, u ∈ Lᶜ ∧ u.countVec = v.val := fun v ↦ by
    rcases hBSub v.property with ⟨u, hu, hEq⟩; exact ⟨u, hu, hEq⟩
  choose f hf_mem hf_eq using hChoice
  have : Finite B := hBFin.to_subtype
  let F₀ : Set (List α) := Set.range f
  have hF₀Fin : F₀.Finite := Set.finite_range f
  let F : Set (List α) := ⋃ u ∈ F₀, {u' : List α | u'.length = u.length ∧ u' ∉ L}
  have hFFin : F.Finite :=
    hF₀Fin.biUnion fun u _ ↦ (List.finite_setOf_length_eq u.length).subset fun _ h ↦ h.1
  refine ⟨F, hFFin, ?_⟩
  ext w; rw [Language.mem_excludingPiecewise_iff]
  refine ⟨fun hw u' hu' hsub ↦ ?_, fun hno ↦ ?_⟩
  · simp only [F, Set.mem_iUnion, Set.mem_ofPred_eq] at hu'
    rcases hu' with ⟨_, _, _, hu'not⟩; exact hu'not (hSub hsub hw)
  · by_contra hnot
    obtain ⟨b, hbB, hble⟩ := hBMin w.countVec ⟨w, hnot, rfl⟩
    let u := f ⟨b, hbB⟩
    have hu_not : u ∉ L := hf_mem ⟨b, hbB⟩
    have hu_le : u.countVec ≤ w.countVec := by rw [hf_eq ⟨b, hbB⟩]; exact hble
    obtain ⟨u', hperm, hsub⟩ := List.exists_perm_sublist_of_countVec_le hu_le
    refine hno u' ?_ hsub
    simp only [F, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨u, ⟨⟨b, hbB⟩, rfl⟩, hperm.length_eq, fun hu'L ↦ hu_not ((hPerm hperm).mp hu'L)⟩

/-- A word `w : List A` over `A : Set M` is `A`-geodesic if no shorter word `v : List A` has the
same monoid product `(v.map Subtype.val).prod = (w.map Subtype.val).prod`. -/
def Language.IsGeodesicWord [Monoid M] (A : Set M) (w : List A) : Prop :=
  ∀ v : List A, (v.map Subtype.val).prod = (w.map Subtype.val).prod → w.length ≤ v.length

/-- Definitional unfolding of `Language.IsGeodesicWord`. -/
theorem Language.isGeodesicWord_def [Monoid M] (A : Set M) (w : List A) :
    Language.IsGeodesicWord A w =
      (∀ v : List A,
        (v.map Subtype.val).prod = (w.map Subtype.val).prod → w.length ≤ v.length) := by
  rfl

/-- A word `w` is `A`-geodesic iff every word `v` over `A` with the same monoid product has length
at least `w.length`. -/
@[simp, grind =]
theorem Language.isGeodesicWord_iff [Monoid M] (A : Set M) (w : List A) :
    Language.IsGeodesicWord A w ↔
      ∀ v : List A, (v.map Subtype.val).prod = (w.map Subtype.val).prod → w.length ≤ v.length := by
  exact Iff.rfl

/-- The empty word `[]` is always `A`-geodesic. -/
theorem Language.isGeodesicWord_nil [Monoid M] (A : Set M) : Language.IsGeodesicWord A [] :=
  fun _ _ ↦ Nat.zero_le _

/-- Any 1-letter word `[a]` over `A : Set M` with `(a : M) ≠ 1` is `A`-geodesic. -/
theorem Language.isGeodesicWord_singleton_of_ne_one [Monoid M] {A : Set M} {a : A}
    (ha : (a : M) ≠ 1) : Language.IsGeodesicWord A [a] := fun v hv ↦ by
  cases v with
  | nil => simp [ha.symm] at hv
  | cons _ _ => simp

/-- Over any nontrivial monoid `M`, there exists a nonempty geodesic word. -/
theorem Language.exists_ne_nil_isGeodesicWord [Monoid M] [Nontrivial M] :
    ∃ (A : Set M) (w : List A), w ≠ [] ∧ Language.IsGeodesicWord A w := by
  obtain ⟨x, hx⟩ := exists_ne (1 : M)
  exact ⟨Set.univ, [⟨x, Set.mem_univ x⟩], List.cons_ne_nil _ _,
    Language.isGeodesicWord_singleton_of_ne_one hx⟩

/-- A singleton word `[⟨1, h1⟩]` representing `1 ∈ A` is not `A`-geodesic. -/
theorem Language.not_isGeodesicWord_singleton_one [Monoid M] {A : Set M} (h1 : (1 : M) ∈ A) :
    ¬ Language.IsGeodesicWord A [⟨1, h1⟩] := fun h ↦ by
  have hle := h [] (by simp); simp at hle

/-- Over any monoid `M`, there exist `A : Set M` and `w : List A` that is not `A`-geodesic. -/
theorem Language.exists_not_isGeodesicWord [Monoid M] :
    ∃ (A : Set M) (w : List A), ¬ Language.IsGeodesicWord A w :=
  ⟨Set.univ, [⟨1, Set.mem_univ 1⟩], Language.not_isGeodesicWord_singleton_one (Set.mem_univ 1)⟩

/-- Over any nontrivial monoid `M`, there exist a subset `A : Set M` and a word `w : List A` of
non-identity letters that is not `A`-geodesic. -/
theorem Language.exists_not_isGeodesicWord_ne_one [Monoid M] [Nontrivial M] :
    ∃ (A : Set M) (w : List A), (∀ a ∈ w, (a : M) ≠ 1) ∧ ¬ Language.IsGeodesicWord A w := by
  obtain ⟨x, hx⟩ := exists_ne (1 : M)
  refine ⟨Set.univ, [⟨x, Set.mem_univ x⟩, ⟨x, Set.mem_univ x⟩], ?_, fun h ↦ ?_⟩
  · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hx
  · have hle := h [⟨x * x, Set.mem_univ (x * x)⟩] (by simp); simp at hle

/-- The geodesic language over `A : Set M`, consisting of all `A`-geodesic words in `List A`. -/
def Language.geoLanguage [Monoid M] (A : Set M) : Language A :=
  {w : List A | Language.IsGeodesicWord A w}

/-- Definitional unfolding of `Language.geoLanguage`. -/
theorem Language.geoLanguage_def [Monoid M] (A : Set M) :
    Language.geoLanguage A = {w : List A | Language.IsGeodesicWord A w} := by rfl

/-- A word `w` belongs to `Language.geoLanguage A` iff `w` is `A`-geodesic. -/
@[simp, grind =]
theorem Language.mem_geoLanguage [Monoid M] (A : Set M) (w : List A) :
    w ∈ Language.geoLanguage A ↔ Language.IsGeodesicWord A w := by exact Iff.rfl

private lemma prod_map_subtype_eq_of_perm_of_commute [Monoid M] {A : Set M} {u v : List A}
    (h : u.Perm v) (hcomm : ∀ a ∈ u, ∀ b ∈ u, Commute (a : M) (b : M)) :
    (u.map Subtype.val).prod = (v.map Subtype.val).prod := by
  refine (h.map Subtype.val).prod_eq' (List.pairwise_of_forall_mem_list fun x hx y hy ↦ ?_)
  rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
  exact hcomm a ha b hb

private lemma prod_map_subtype_eq_of_perm {N : Type*} [CommMonoid N] {A : Set N} {u v : List A}
    (h : u.Perm v) : (u.map Subtype.val).prod = (v.map Subtype.val).prod :=
  prod_map_subtype_eq_of_perm_of_commute h fun a _ b _ ↦ Commute.all (a : N) (b : N)

/-- In a commutative monoid `N`, geodesicity (`Language.IsGeodesicWord`) over `A : Set N` is
invariant under letter permutations. -/
theorem Language.isGeodesicWord_iff_of_perm {N : Type*} [CommMonoid N] {A : Set N} {u w : List A}
    (h : u.Perm w) : Language.IsGeodesicWord A u ↔ Language.IsGeodesicWord A w := by
  refine ⟨fun hu v hv ↦ ?_, fun hw v hv ↦ ?_⟩
  · have hlen := hu v (hv.trans (prod_map_subtype_eq_of_perm h.symm)); rwa [← h.length_eq]
  · have hlen := hw v (hv.trans (prod_map_subtype_eq_of_perm h)); rwa [h.length_eq]

/-- In a commutative monoid `N`, membership in `Language.geoLanguage A` is invariant under letter
permutations. -/
theorem Language.mem_geoLanguage_iff_of_perm {N : Type*} [CommMonoid N] {A : Set N} {u w : List A}
    (h : u.Perm w) : u ∈ Language.geoLanguage A ↔ w ∈ Language.geoLanguage A :=
  Language.isGeodesicWord_iff_of_perm h

/-- In a commutative group `C`, every scattered subword `u <+ w` of a geodesic word `w` is
geodesic. -/
theorem Language.IsGeodesicWord.of_sublist_commGroup {C : Type*} [CommGroup C] {A : Set C}
    {u w : List A} (hw : Language.IsGeodesicWord A w) (hu : u <+ w) :
    Language.IsGeodesicWord A u := by
  rcases hu.exists_perm_append with ⟨d, hperm⟩
  intro v hv
  have heval : ((v ++ d).map Subtype.val).prod = (w.map Subtype.val).prod := by
    rw [List.map_append, List.prod_append, hv, ← List.prod_append, ← List.map_append,
      prod_map_subtype_eq_of_perm hperm.symm]
  have hlen := hw (v ++ d) heval
  have hlen_w : w.length = u.length + d.length := by rw [hperm.length_eq, List.length_append]
  rw [hlen_w, List.length_append] at hlen; omega

/-- Hermiller–Holt–Rees theorem for abelian groups: for any commutative group `C` and finite subset
`A : Set C`, the geodesic language `Language.geoLanguage A` is piecewise-excluding. -/
theorem Language.isPiecewiseExcluding_geoLanguage_of_commGroup {C : Type*} [CommGroup C]
    {A : Set C} (hA : A.Finite) : (Language.geoLanguage A).IsPiecewiseExcluding := by
  have : Finite A := hA.to_subtype
  exact Language.IsPiecewiseExcluding.of_sublist_closed_of_perm_invariant
    (fun _ _ hsub hw ↦ hw.of_sublist_commGroup hsub)
    (fun _ _ hperm ↦ Language.isGeodesicWord_iff_of_perm hperm)

/-- The language of words `w : List α` with at least `k` letters satisfying `p`. -/
def Language.filterLengthGe (p : α → Bool) (k : ℕ) : Language α :=
  {w : List α | k ≤ (w.filter p).length}

/-- Definitional unfolding of `Language.filterLengthGe`. -/
theorem Language.filterLengthGe_def (p : α → Bool) (k : ℕ) :
    Language.filterLengthGe p k = {w : List α | k ≤ (w.filter p).length} := by rfl

/-- A word `w` lies in `Language.filterLengthGe p k` iff `k ≤ (w.filter p).length`. -/
@[simp, grind =]
theorem Language.mem_filterLengthGe {p : α → Bool} {k : ℕ} {w : List α} :
    w ∈ Language.filterLengthGe p k ↔ k ≤ (w.filter p).length := by exact Iff.rfl

/-- The language of words `w : List α` with exactly `k` letters satisfying `p`. -/
def Language.filterLengthEq (p : α → Bool) (k : ℕ) : Language α :=
  {w : List α | (w.filter p).length = k}

/-- Definitional unfolding of `Language.filterLengthEq`. -/
theorem Language.filterLengthEq_def (p : α → Bool) (k : ℕ) :
    Language.filterLengthEq p k = {w : List α | (w.filter p).length = k} := by rfl

/-- A word `w` lies in `Language.filterLengthEq p k` iff `(w.filter p).length = k`. -/
@[simp, grind =]
theorem Language.mem_filterLengthEq {p : α → Bool} {k : ℕ} {w : List α} :
    w ∈ Language.filterLengthEq p k ↔ (w.filter p).length = k := by exact Iff.rfl

/-- A word `w` contains at least `k` letters satisfying `p` if and only if it has a scattered
subword `u <+ w` of length `k` whose letters all satisfy `p`. -/
theorem Language.mem_filterLengthGe_iff_exists_sublist {p : α → Bool} {k : ℕ} {w : List α} :
    w ∈ Language.filterLengthGe p k ↔
      ∃ u : List α, (u.length = k ∧ ∀ a ∈ u, p a = true) ∧ u <+ w := by
  rw [Language.mem_filterLengthGe]
  refine ⟨fun hk ↦ ⟨(w.filter p).take k, ⟨List.length_take_of_le hk, fun a ha ↦
    (List.mem_filter.mp (List.mem_of_mem_take ha)).2⟩,
    (List.take_sublist k (w.filter p)).trans List.filter_sublist⟩, fun ⟨u, ⟨hlen, hu⟩, hsub⟩ ↦ ?_⟩
  have hsub_filt : u.filter p <+ w.filter p := hsub.filter p
  rw [List.filter_eq_self.mpr hu] at hsub_filt
  simpa [hlen] using hsub_filt.length_le

/-- Splits a word `w : List α` at the first letter satisfying `p`. -/
def List.splitFirst (p : α → Bool) : List α → List α × Option (α × List α)
  | [] => ([], none)
  | a :: w => if p a then ([], some (a, w)) else let r := List.splitFirst p w; (a :: r.1, r.2)

/-- Splitting the empty word `[]` at the first `p`-letter yields `([], none)`. -/
@[simp, grind =]
theorem List.splitFirst_nil (p : α → Bool) : List.splitFirst p [] = ([], none) := by rfl

/-- Recursive unfolding of `List.splitFirst` on a cons cell `a :: w`. -/
@[simp]
theorem List.splitFirst_cons (p : α → Bool) (a : α) (w : List α) :
    List.splitFirst p (a :: w) =
      if p a then ([], some (a, w))
      else (a :: (List.splitFirst p w).1, (List.splitFirst p w).2) := by
  rfl

/-- If `w.filter p = []`, then `List.splitFirst p w = (w, none)`. -/
theorem List.splitFirst_of_filter_eq_nil {p : α → Bool} {w : List α} (h : w.filter p = []) :
    List.splitFirst p w = (w, none) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : p a = false := by
      by_contra hpa; rw [Bool.not_eq_false] at hpa; simp [List.filter_cons_of_pos hpa] at h
    rw [List.filter_cons_of_neg (by simp [ha])] at h
    simp [ha, ih h]

/-- If `w.filter p = t :: ts`, then `List.splitFirst p w` decomposes `w` as `u₀ ++ t :: w'` with
`u₀.filter p = []`, `p t = true`, and `w'.filter p = ts`. -/
theorem List.exists_splitFirst_of_filter_eq_cons {p : α → Bool} {w : List α} {t : α}
    {ts : List α} (h : w.filter p = t :: ts) :
    ∃ u₀ w' : List α, List.splitFirst p w = (u₀, some (t, w')) ∧
      w = u₀ ++ t :: w' ∧ u₀.filter p = [] ∧ p t = true ∧ w'.filter p = ts := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    by_cases ha : p a = true
    · rw [List.filter_cons_of_pos ha, List.cons.injEq] at h
      rcases h with ⟨rfl, hts⟩
      exact ⟨[], w, by simp [ha], rfl, rfl, ha, hts⟩
    · have haf : p a = false := Bool.eq_false_iff.mpr ha
      rw [List.filter_cons_of_neg ha] at h
      obtain ⟨u₀, w', hsplit, hw, hu₀, hpt, hw'⟩ := ih h
      exact ⟨a :: u₀, w', by simp [haf, hsplit], by rw [List.cons_append, hw],
        by rw [List.filter_cons_of_neg ha, hu₀], hpt, hw'⟩

/-- Segment letter-count vector of type `Fin (k + 1) → α → ℕ` recording the letter-count vectors of
the first `k + 1` maximal segments of `p = false` letters separated by `p = true` letters. -/
def List.segVec [DecidableEq α] (p : α → Bool) : (k : ℕ) → List α → (Fin (k + 1) → α → ℕ)
  | 0, w => fun _ ↦ (List.splitFirst p w).1.countVec
  | k + 1, w =>
    Fin.cons (List.splitFirst p w).1.countVec
      (match (List.splitFirst p w).2 with | none => 0 | some (_, w') => List.segVec p k w')

/-- At index `0`, `List.segVec p 0 w` records the letter-count vector of the initial `p = false`
prefix `(List.splitFirst p w).1`. -/
@[simp, grind =]
theorem List.segVec_zero [DecidableEq α] (p : α → Bool) (w : List α) :
    List.segVec p 0 w = fun _ ↦ (List.splitFirst p w).1.countVec := by rfl

/-- Recursive unfolding of `List.segVec p (k + 1) w` via `Fin.cons` and `List.splitFirst`. -/
@[simp]
theorem List.segVec_succ [DecidableEq α] (p : α → Bool) (k : ℕ) (w : List α) :
    List.segVec p (k + 1) w =
      Fin.cons (List.splitFirst p w).1.countVec
        (match (List.splitFirst p w).2 with | none => 0 | some (_, w') => List.segVec p k w') := by
  rfl

/-- Subword extraction when `u.filter p = []` and `u.countVec ≤ w.countVec`. -/
theorem List.exists_sublist_of_filter_eq_nil_of_countVec_le [Monoid M] {A : Set M}
    [DecidableEq A] {p : A → Bool}
    (hComm : ∀ a b : A, p a = false → p b = false → Commute (a : M) (b : M))
    {u w : List A} (hu_nil : u.filter p = []) (hle : u.countVec ≤ w.countVec) :
    ∃ u' : List A, u' <+ w ∧ u'.filter p = [] ∧ u'.length = u.length ∧
      (u'.map Subtype.val).prod = (u.map Subtype.val).prod := by
  obtain ⟨u', hperm, hsub⟩ := List.exists_perm_sublist_of_countVec_le hle
  have hu_false : ∀ a ∈ u, p a = false :=
    fun a ha ↦ by simpa using List.filter_eq_nil_iff.mp hu_nil a ha
  refine ⟨u', hsub, List.filter_eq_nil_iff.mpr fun a ha ↦ by
    simp [hu_false a (hperm.mem_iff.mp ha)], hperm.length_eq, ?_⟩
  exact prod_map_subtype_eq_of_perm_of_commute hperm fun a ha b hb ↦
    hComm a b (hu_false a (hperm.mem_iff.mp ha)) (hu_false b (hperm.mem_iff.mp hb))

/-- Segment-wise scattered subword extraction for words sharing the same `p`-projection of length
`k`. -/
theorem List.exists_sublist_of_filter_eq_of_segVec_le [Monoid M] {A : Set M}
    [DecidableEq A] {p : A → Bool}
    (hComm : ∀ a b : A, p a = false → p b = false → Commute (a : M) (b : M))
    {k : ℕ} {u w : List A} (hk : (w.filter p).length = k)
    (hfil : u.filter p = w.filter p) (hvec : u.segVec p k ≤ w.segVec p k) :
    ∃ u' : List A, u' <+ w ∧ u'.filter p = u.filter p ∧ u'.length = u.length ∧
      (u'.map Subtype.val).prod = (u.map Subtype.val).prod := by
  induction k generalizing u w with
  | zero =>
    have hw_nil : w.filter p = [] := List.eq_nil_of_length_eq_zero hk
    have hu_nil : u.filter p = [] := hfil.trans hw_nil
    obtain ⟨u', hsub, hu'_nil, hlen, heval⟩ :=
      List.exists_sublist_of_filter_eq_nil_of_countVec_le hComm hu_nil
        (by simpa [List.splitFirst_of_filter_eq_nil hu_nil,
          List.splitFirst_of_filter_eq_nil hw_nil] using hvec 0)
    exact ⟨u', hsub, hu'_nil.trans hu_nil.symm, hlen, heval⟩
  | succ k ih =>
    rcases hw_eq : w.filter p with _ | ⟨t, ts⟩
    · simp [hw_eq] at hk
    have hu_eq : u.filter p = t :: ts := hfil.trans hw_eq
    obtain ⟨u₀, u₁, hsplit_u, hu_decomp, hu₀_nil, hpt, hu₁_filt⟩ :=
      List.exists_splitFirst_of_filter_eq_cons hu_eq
    obtain ⟨w₀, w₁, hsplit_w, hw_decomp, _, _, hw₁_filt⟩ :=
      List.exists_splitFirst_of_filter_eq_cons hw_eq
    obtain ⟨u₀', hsub₀, hu₀'_nil, hlen₀, heval₀⟩ :=
      List.exists_sublist_of_filter_eq_nil_of_countVec_le hComm hu₀_nil
        (by simpa [hsplit_u, hsplit_w] using hvec 0)
    obtain ⟨u₁', hsub₁, hfilt₁, hlen₁, heval₁⟩ :=
      ih (by simpa [hw_eq, hw₁_filt] using hk) (hu₁_filt.trans hw₁_filt.symm)
        (fun i b ↦ by simpa [hsplit_u, hsplit_w] using hvec i.succ b)
    refine ⟨u₀' ++ t :: u₁', hw_decomp ▸ hsub₀.append (List.Sublist.cons_cons t hsub₁), ?_,
      by simp [hu_decomp, hlen₀, hlen₁], ?_⟩
    · rw [List.filter_append, hu₀'_nil, List.nil_append, List.filter_cons_of_pos hpt, hfilt₁,
        hu₁_filt, hu_eq]
    · rw [hu_decomp, List.map_append, List.prod_append, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, heval₀, heval₁]

/-- Finite forbidden subword basis for non-geodesic words with fixed `p`-projection `ts`. -/
theorem Language.exists_finite_forbidden_of_filter_eq [Monoid M] {A : Set M} (hA : A.Finite)
    {p : A → Bool} (hComm : ∀ a b : A, p a = false → p b = false → Commute (a : M) (b : M))
    (ts : List A) :
    ∃ F : Set (List A), F.Finite ∧ (∀ u ∈ F, u.filter p = ts ∧ ¬ Language.IsGeodesicWord A u) ∧
      ∀ w : List A, w.filter p = ts → ¬ Language.IsGeodesicWord A w → ∃ u ∈ F, u <+ w := by
  classical
  have : Finite A := hA.to_subtype
  let k := ts.length
  let Bad : Set (List A) := {u : List A | u.filter p = ts ∧ ¬ Language.IsGeodesicWord A u}
  obtain ⟨B, hBSub, hBFin, hBMin⟩ :=
    WellQuasiOrderedLE.exists_finite_subset_le (List.segVec p k '' Bad)
  have hChoice : ∀ v : B, ∃ u : List A, u ∈ Bad ∧ u.segVec p k = v.val := fun v ↦ by
    rcases hBSub v.property with ⟨u, hu, hEq⟩; exact ⟨u, hu, hEq⟩
  choose f hf_mem hf_eq using hChoice
  have : Finite B := hBFin.to_subtype
  let F₀ : Set (List A) := Set.range f
  have hF₀Fin : F₀.Finite := Set.finite_range f
  let F : Set (List A) :=
    ⋃ u ∈ F₀,
      {u' : List A | u'.length = u.length ∧ u'.filter p = ts ∧ ¬ Language.IsGeodesicWord A u'}
  have hFFin : F.Finite :=
    hF₀Fin.biUnion fun u _ ↦ (List.finite_setOf_length_eq u.length).subset fun _ h ↦ h.1
  refine ⟨F, hFFin, fun u' hu' ↦ ?_, fun w hw_filt hw_not ↦ ?_⟩
  · simp only [F, Set.mem_iUnion, Set.mem_ofPred_eq] at hu'
    rcases hu' with ⟨_, _, _, hfilt, hnot⟩; exact ⟨hfilt, hnot⟩
  · obtain ⟨b, hbB, hble⟩ := hBMin (w.segVec p k) ⟨w, ⟨hw_filt, hw_not⟩, rfl⟩
    let u := f ⟨b, hbB⟩
    have hu_bad : u ∈ Bad := hf_mem ⟨b, hbB⟩
    have hw_len : (w.filter p).length = k := congrArg List.length hw_filt
    obtain ⟨u', hsub, hfilt', hlen', heval'⟩ :=
      List.exists_sublist_of_filter_eq_of_segVec_le (k := k) hComm hw_len
        (hu_bad.1.trans hw_filt.symm) (by rw [hf_eq ⟨b, hbB⟩]; exact hble)
    have hu'_not : ¬ Language.IsGeodesicWord A u' := fun hgeo ↦ hu_bad.2 fun v hv ↦ by
      have hlen := hgeo v (hv.trans heval'.symm); omega
    refine ⟨u', ?_, hsub⟩
    simp only [F, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨u, ⟨⟨b, hbB⟩, rfl⟩, hlen', hfilt'.trans hu_bad.1, hu'_not⟩

/-- On each layer `Language.filterLengthEq p k` of fixed `p`-filter length `k`, the geodesic
language coincides with a finite piecewise-excluding language intersected with that layer. -/
theorem Language.exists_finite_excludingPiecewise_geoLanguage_inf_filterLengthEq [Monoid M]
    {A : Set M} (hA : A.Finite) {p : A → Bool}
    (hComm : ∀ a b : A, p a = false → p b = false → Commute (a : M) (b : M))
    (hSub : ∀ ⦃u w : List A⦄, u <+ w → (u.filter p).length = (w.filter p).length →
      Language.IsGeodesicWord A w → Language.IsGeodesicWord A u)
    (k : ℕ) :
    ∃ F : Set (List A), F.Finite ∧
      Language.geoLanguage A ⊓ Language.filterLengthEq p k =
        Language.excludingPiecewise F ⊓ Language.filterLengthEq p k := by
  have : Finite A := hA.to_subtype
  choose F hFFin hF_prop hF_ex using
    fun ts : List A ↦ Language.exists_finite_forbidden_of_filter_eq hA hComm ts
  let T_k : Set (List A) := {ts : List A | ts.length = k}
  have hTkFin : T_k.Finite := List.finite_setOf_length_eq k
  let F_k : Set (List A) := ⋃ ts ∈ T_k, F ts
  refine ⟨F_k, hTkFin.biUnion fun ts _ ↦ hFFin ts, ?_⟩
  ext w
  simp only [Language.mem_inf, Language.mem_geoLanguage, Language.mem_filterLengthEq,
    Language.mem_excludingPiecewise_iff, F_k, Set.mem_iUnion]
  refine and_congr_left fun hw_len ↦ ⟨fun hw u ⟨ts, hts, huF⟩ hsub ↦ ?_, fun hno ↦ ?_⟩
  · obtain ⟨hu_filt, hu_not⟩ := hF_prop ts u huF
    exact hu_not (hSub hsub (by rw [hu_filt, hts, hw_len]) hw)
  · by_contra hnot
    obtain ⟨u, huF, hsub⟩ := hF_ex (w.filter p) w rfl hnot
    exact hno u ⟨w.filter p, hw_len, huF⟩ hsub

end GeodesicWordLanguages
