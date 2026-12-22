module

public import PaperLib.Combinatorics.Words.Standardization
public import PaperLib.Combinatorics.NoncommSymmetricFunction.QuasisymmetricSeries

/-!
# Word Support and Alphabet Packing

This module develops letter supports, packed words, and alphabet packing on words over positive
integers `ℕ+`, together with compatibility with Schensted's standard permutation `List.stdPerm`
and Parikh compositions `NSym.parikhComp` under standard Lean axioms:

1. **Word support and abelian vectors**: defines `WordQuasisymmetric.wordSupport`, connects it to
   `List.abelianVector` and `NSym.parikhComp`, and characterizes initial-segment packed words
   `WordQuasisymmetric.IsPackedWord` (`WordQuasisymmetric.PackedWord`).
2. **Alphabet packing (`WordQuasisymmetric.packWord`)**: proves idempotence, invariance under
   strictly monotone relabelings, prefix–suffix cut compatibility (`packWord_take`,
   `packWord_drop`), order-relation characterization (`packWord_eq_iff_lt_iff`), and invariance of
   `List.stdPerm` and `NSym.parikhComp w.abelianVector`.

## References

- Jean-Christophe Novelli and Jean-Yves Thibon, *Polynomial realizations of some trialgebras*,
  Proc. FPSAC 2006, 243–254.
- Gérard Duchamp, Florent Hivert, and Jean-Yves Thibon, *Noncommutative symmetric functions VI:
  free quasi-symmetric functions and related algebras*, Internat. J. Algebra Comput. 12 (2002),
  671–717.
* Darij Grinberg, *Dual immaculate creation operators and a dendriform algebra structure on the
  quasisymmetric functions*, arXiv:1410.0079 (2014) (source licensed under CC0 1.0).

## Main declarations

- `WordQuasisymmetric.wordSupport`, `WordQuasisymmetric.IsPackedWord`,
  `WordQuasisymmetric.PackedWord`, `WordQuasisymmetric.packWord`.
- `WordQuasisymmetric.abelianVector_support`, `WordQuasisymmetric.parikhComp_abelianVector`,
  `WordQuasisymmetric.isPackedWord_packWord`,
  `WordQuasisymmetric.packWord_eq_self_of_isPackedWord`, `WordQuasisymmetric.packWord_packWord`,
  `WordQuasisymmetric.packWord_eq_self_iff`, `WordQuasisymmetric.packWord_map_of_strictMonoOn`,
  `WordQuasisymmetric.packWord_take`, `WordQuasisymmetric.packWord_drop`,
  `WordQuasisymmetric.packWord_eq_iff_lt_iff`, `WordQuasisymmetric.stdPerm_packWord`,
  `WordQuasisymmetric.parikhComp_packWord_abelianVector`.
-/

public section

namespace WordQuasisymmetric

open Finset

/-! ### 1. Word Support, Abelian Vectors, and Packing -/

section Packing

/-- Finite set of distinct positive-integer letters occurring in `w : List ℕ+`. -/
def wordSupport (w : List ℕ+) : Finset ℕ+ := w.toFinset

/-- Definitional unfolding of `wordSupport`. -/
theorem wordSupport_def (w : List ℕ+) : wordSupport w = w.toFinset := by rfl

@[simp, grind =] theorem mem_wordSupport_iff {w : List ℕ+} {a : ℕ+} :
    a ∈ wordSupport w ↔ a ∈ w := List.mem_toFinset

@[simp, grind =] theorem wordSupport_nil : wordSupport [] = ∅ := by rfl

@[simp, grind =] theorem wordSupport_cons (a : ℕ+) (w : List ℕ+) :
    wordSupport (a :: w) = insert a (wordSupport w) := List.toFinset_cons

@[simp, grind =] theorem wordSupport_append (u v : List ℕ+) :
    wordSupport (u ++ v) = wordSupport u ∪ wordSupport v := List.toFinset_append

/-- The support of `w.abelianVector` coincides with `wordSupport w`. -/
theorem abelianVector_support (w : List ℕ+) : w.abelianVector.support = wordSupport w :=
  List.support_abelianVector w

/-- The entries of `NSym.parikhComp w.abelianVector` are the multiplicities `w.count` along
the sorted letter support `wordSupport w`. -/
theorem parikhComp_abelianVector (w : List ℕ+) :
    (NSym.parikhComp w.abelianVector).map PNat.val =
      ((wordSupport w).sort (· ≤ ·)).map w.count := by
  rw [NSym.parikhComp_def, wordSupport_def, List.support_abelianVector]
  exact List.map_congr_left fun x _ ↦ List.abelianVector_apply w x

/-- The length of `NSym.parikhComp w.abelianVector` equals `(wordSupport w).card`. -/
theorem length_parikhComp_abelianVector (w : List ℕ+) :
    (NSym.parikhComp w.abelianVector).length = (wordSupport w).card := by
  rw [NSym.length_parikhComp, abelianVector_support]

/-- The composition weight of `NSym.parikhComp w.abelianVector` equals `w.length`. -/
theorem compWeight_parikhComp_abelianVector (w : List ℕ+) :
    NSym.compWeight (NSym.parikhComp w.abelianVector) = w.length := by
  rw [NSym.compWeight_parikhComp, Finsupp.degree_apply]
  exact List.sum_abelianVector_eq_length w

/-- Predicate that a word `w : List ℕ+` is packed: its occurring letters form an initial
segment `{1, …, l}` of `ℕ+`. -/
def IsPackedWord (w : List ℕ+) : Prop := ∃ l : ℕ, ∀ i : ℕ+, i ∈ wordSupport w ↔ i.val ≤ l

/-- Definitional unfolding of `IsPackedWord`. -/
theorem isPackedWord_def (w : List ℕ+) :
    IsPackedWord w ↔ ∃ l : ℕ, ∀ i : ℕ+, i ∈ wordSupport w ↔ i.val ≤ l := Iff.rfl

/-- Characterization of `IsPackedWord` directly in terms of list membership. -/
theorem isPackedWord_iff (w : List ℕ+) :
    IsPackedWord w ↔ ∃ l : ℕ, ∀ i : ℕ+, i ∈ w ↔ i.val ≤ l := by
  simp only [isPackedWord_def, mem_wordSupport_iff]

private lemma card_pnat_le_eq (l : ℕ) : ((Finset.range l).image Nat.succPNat).card = l := by
  rw [Finset.card_image_of_injective _ Nat.succPNat_injective, Finset.card_range]

private lemma wordSupport_eq_image_range {w : List ℕ+} {l : ℕ}
    (h : ∀ i : ℕ+, i ∈ wordSupport w ↔ i.val ≤ l) :
    wordSupport w = (Finset.range l).image Nat.succPNat := by
  ext i; rw [h, Finset.mem_image]
  refine ⟨fun hi ↦ ⟨i.val - 1, Finset.mem_range.mpr (by have := i.pos; omega),
    PNat.coe_inj.mp (by rw [Nat.succPNat_coe]; exact Nat.sub_add_cancel i.pos)⟩,
    fun ⟨k, hk, hki⟩ ↦ ?_⟩
  rw [Finset.mem_range] at hk; rw [← hki, Nat.succPNat_coe]; omega

/-- For a packed word `w`, the bound `l` equals `(wordSupport w).card`. -/
theorem isPackedWord_card_iff (w : List ℕ+) :
    IsPackedWord w ↔ ∀ i : ℕ+, i ∈ wordSupport w ↔ i.val ≤ (wordSupport w).card := by
  refine ⟨fun ⟨l, hl⟩ ↦ ?_, fun h ↦ ⟨(wordSupport w).card, h⟩⟩
  have hcard : (wordSupport w).card = l := by rw [wordSupport_eq_image_range hl, card_pnat_le_eq]
  rwa [hcard]

/-- Decidable finite characterization of `IsPackedWord`. -/
theorem isPackedWord_iff_bounded_and_mem (w : List ℕ+) :
    IsPackedWord w ↔
      (∀ i ∈ wordSupport w, i.val ≤ (wordSupport w).card) ∧
        ∀ k : Fin (wordSupport w).card, Nat.succPNat k.val ∈ wordSupport w := by
  rw [isPackedWord_card_iff]
  refine ⟨fun h ↦ ⟨fun i hi ↦ (h i).mp hi, fun k ↦ (h _).mpr (by
    rw [Nat.succPNat_coe]; exact k.isLt)⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, fun hi ↦ ?_⟩⟩
  have hmem := h2 ⟨i.val - 1, by have := i.pos; omega⟩
  rwa [show Nat.succPNat (i.val - 1) = i from
    PNat.coe_inj.mp (by rw [Nat.succPNat_coe]; exact Nat.sub_add_cancel i.pos)] at hmem

/-- Computable decidability instance for `IsPackedWord`. -/
instance instDecidablePredIsPackedWord : DecidablePred IsPackedWord := fun w ↦
  decidable_of_iff _ (isPackedWord_iff_bounded_and_mem w).symm

@[simp] theorem isPackedWord_nil : IsPackedWord [] := ⟨0, fun i ↦ by simp [PNat.ne_zero]⟩

@[simp] theorem isPackedWord_singleton_one : IsPackedWord [1] :=
  ⟨1, fun i ↦ by
    simp only [wordSupport_cons, wordSupport_nil, Finset.mem_insert, Finset.notMem_empty,
      or_false]
    refine ⟨fun h ↦ h ▸ le_rfl, fun hi ↦ PNat.eq ?_⟩
    have := i.pos; change i.val = (1 : ℕ+).val; rw [PNat.one_coe]; omega⟩

/-- The word `[1, 2]` is packed. -/
theorem isPackedWord_one_two : IsPackedWord [1, 2] :=
  ⟨2, fun i ↦ by
    simp only [wordSupport_cons, wordSupport_nil, Finset.mem_insert, Finset.notMem_empty,
      or_false]
    refine ⟨?_, fun hi ↦ ?_⟩
    · rintro (rfl | rfl) <;> decide
    · have := i.pos
      rcases (by omega : i.val = 1 ∨ i.val = 2) with h | h
      · exact Or.inl (PNat.eq h)
      · exact Or.inr (PNat.eq h)⟩

/-- The word `[1, 1]` is packed. -/
theorem isPackedWord_one_one : IsPackedWord [1, 1] :=
  ⟨1, fun i ↦ by
    simp only [wordSupport_cons, wordSupport_nil, Finset.insert_idem, Finset.mem_insert,
      Finset.notMem_empty, or_false]
    refine ⟨fun h ↦ h ▸ le_rfl, fun hi ↦ PNat.eq ?_⟩
    have := i.pos; change i.val = (1 : ℕ+).val; rw [PNat.one_coe]; omega⟩

/-- Every letter in a packed word `w` is at most `(wordSupport w).card`. -/
theorem le_card_wordSupport_of_isPackedWord {w : List ℕ+} (hw : IsPackedWord w)
    {a : ℕ+} (ha : a ∈ w) : a.val ≤ (wordSupport w).card :=
  ((isPackedWord_card_iff w).mp hw a).mp (mem_wordSupport_iff.mpr ha)

/-- Subtype of packed words `u : List ℕ+`. -/
abbrev PackedWord := {w : List ℕ+ // IsPackedWord w}

private def packRank (w : List ℕ+) (a : ℕ+) : ℕ+ := Nat.succPNat (w.toFinset.filter (· < a)).card

/-- Packing (standardizing the alphabet of) a word `w : List ℕ+` by replacing its $i$-th smallest
distinct letter by $i \in \mathbb{N}_+$. -/
def packWord (w : List ℕ+) : List ℕ+ :=
  w.map fun a ↦ Nat.succPNat (w.toFinset.filter (· < a)).card

/-- Definitional unfolding of `packWord`. -/
theorem packWord_def (w : List ℕ+) :
    packWord w = w.map fun a ↦ Nat.succPNat (w.toFinset.filter (· < a)).card := by rfl

private lemma packWord_eq_map_packRank (w : List ℕ+) : packWord w = w.map (packRank w) := rfl

@[simp, grind =] theorem length_packWord (w : List ℕ+) : (packWord w).length = w.length := by
  rw [packWord_def, List.length_map]

private lemma getElem_packWord (w : List ℕ+) (k : ℕ) (hk : k < (packWord w).length) :
    (packWord w)[k] = packRank w (w[k]'(length_packWord w ▸ hk)) := by
  simp [packWord_eq_map_packRank]

@[simp, grind =] theorem packWord_nil : packWord [] = [] := by rfl

@[simp, grind =] theorem packWord_singleton (a : ℕ+) : packWord [a] = [1] := by
  have hflt : ([a].toFinset.filter (· < a)) = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx ↦ by
    simp only [List.mem_toFinset, List.mem_singleton] at hx; subst hx; exact lt_irrefl _
  rw [packWord_eq_map_packRank, List.map_singleton, packRank, hflt, Finset.card_empty]; rfl

private lemma packRank_lt_of_lt {w : List ℕ+} {a b : ℕ+} (ha : a ∈ w) (hab : a < b) :
    packRank w a < packRank w b := by
  rw [packRank, packRank, Nat.succPNat_lt_succPNat]
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hab⟩
  · exact (lt_irrefl a) (Finset.mem_filter.mp
      (hsub (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, hab⟩))).2

private lemma packRank_lt_iff {w : List ℕ+} {a b : ℕ+} (ha : a ∈ w) (hb : b ∈ w) :
    packRank w a < packRank w b ↔ a < b :=
  ⟨fun hlt ↦ (lt_trichotomy a b).elim id (fun h ↦ h.elim
    (fun h ↦ absurd (h ▸ hlt) (lt_irrefl _))
    (fun h ↦ absurd (packRank_lt_of_lt hb h) (asymm hlt))),
    fun hab ↦ packRank_lt_of_lt ha hab⟩

private lemma packRank_injOn (w : List ℕ+) : Set.InjOn (packRank w) (wordSupport w) := by
  intro a ha b hb heq; rw [Finset.mem_coe, mem_wordSupport_iff] at ha hb
  rcases lt_trichotomy a b with h | rfl | h
  · exact absurd heq (packRank_lt_of_lt ha h).ne
  · rfl
  · exact absurd heq.symm (packRank_lt_of_lt hb h).ne

private lemma card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α)
    {l : ℕ} (hs : s.card = l) (k : Fin l) :
    (s.filter (· < s.orderEmbOfFin hs k)).card = k.val := by
  let g := s.orderEmbOfFin hs
  have hflt : s.filter (· < g k) = (Finset.univ.filter fun j : Fin l ↦ j < k).image g := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hx, hlt⟩ ↦ ?_, fun ⟨j, hj, hjx⟩ ↦ hjx ▸
      ⟨s.orderEmbOfFin_mem hs j, g.strictMono hj⟩⟩
    obtain ⟨j, rfl⟩ : x ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact ⟨j, g.lt_iff_lt.mp hlt, rfl⟩
  have hcard : (Finset.univ.filter fun j : Fin l ↦ j < k).image Fin.val = Finset.range k.val := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨j, hj, hjm⟩ ↦ hjm ▸ hj, fun hm ↦ ⟨⟨m, hm.trans k.isLt⟩, hm, rfl⟩⟩
  rw [hflt, Finset.card_image_of_injective _ g.injective,
    ← Finset.card_image_of_injective _ Fin.val_injective, hcard, Finset.card_range]

private lemma packRank_orderEmbOfFin (w : List ℕ+) (k : Fin (wordSupport w).card) :
    packRank w (w.toFinset.orderEmbOfFin rfl k) = Nat.succPNat k.val := by
  rw [packRank, card_filter_lt_orderEmbOfFin w.toFinset rfl k]

/-- The distinct letters of `packWord w` form `{1, …, (wordSupport w).card}`. -/
theorem wordSupport_packWord (w : List ℕ+) :
    wordSupport (packWord w) = (Finset.range (wordSupport w).card).image Nat.succPNat := by
  ext i; simp only [mem_wordSupport_iff, packWord_eq_map_packRank, List.mem_map, Finset.mem_image,
    Finset.mem_range]
  refine ⟨?_, fun ⟨k, hk, hki⟩ ↦ ⟨w.toFinset.orderEmbOfFin rfl ⟨k, hk⟩,
    List.mem_toFinset.mp (w.toFinset.orderEmbOfFin_mem rfl ⟨k, hk⟩),
    hki ▸ packRank_orderEmbOfFin w ⟨k, hk⟩⟩⟩
  rintro ⟨a, ha, rfl⟩
  obtain ⟨k, rfl⟩ : a ∈ Set.range (w.toFinset.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact List.mem_toFinset.mpr ha
  exact ⟨k.val, k.isLt, (packRank_orderEmbOfFin w k).symm⟩

/-- Every packed image `packWord w` is a packed word. -/
@[simp] theorem isPackedWord_packWord (w : List ℕ+) : IsPackedWord (packWord w) := by
  refine ⟨(wordSupport w).card, fun i ↦ ?_⟩
  rw [wordSupport_packWord, Finset.mem_image]
  refine ⟨fun ⟨k, hk, hki⟩ ↦ ?_, fun hi ↦ ⟨i.val - 1, Finset.mem_range.mpr (by
    have := i.pos; omega),
    PNat.coe_inj.mp (by rw [Nat.succPNat_coe]; exact Nat.sub_add_cancel i.pos)⟩⟩
  rw [Finset.mem_range] at hk; rw [← hki, Nat.succPNat_coe]; omega

/-- A packed word is fixed by `packWord`. -/
theorem packWord_eq_self_of_isPackedWord {w : List ℕ+} (hw : IsPackedWord w) : packWord w = w := by
  rw [packWord_eq_map_packRank]
  refine (List.map_congr_left fun a ha ↦ ?_).trans (List.map_id w)
  have hle := le_card_wordSupport_of_isPackedWord hw ha
  have hflt : w.toFinset.filter (· < a) = (Finset.range (a.val - 1)).image Nat.succPNat := by
    ext x; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨_, hxa⟩ ↦ ⟨x.val - 1, ?_, PNat.coe_inj.mp (by
      rw [Nat.succPNat_coe]; exact Nat.sub_add_cancel x.pos)⟩, fun ⟨k, hk, hkx⟩ ↦ ⟨?_, ?_⟩⟩
    · have := x.pos; have hxlt : x.val < a.val := hxa; omega
    · rw [← hkx]; refine mem_wordSupport_iff.mp (((isPackedWord_card_iff w).mp hw _).mpr ?_)
      rw [Nat.succPNat_coe]; omega
    · rw [← hkx, ← PNat.coe_lt_coe, Nat.succPNat_coe]; omega
  rw [packRank, hflt, card_pnat_le_eq]
  exact PNat.coe_inj.mp (by rw [Nat.succPNat_coe]; exact Nat.sub_add_cancel a.pos)

/-- Packing is idempotent: `packWord (packWord w) = packWord w`. -/
@[simp, grind =] theorem packWord_packWord (w : List ℕ+) : packWord (packWord w) = packWord w :=
  packWord_eq_self_of_isPackedWord (isPackedWord_packWord w)

/-- A word is fixed by `packWord` if and only if it is packed. -/
theorem packWord_eq_self_iff {w : List ℕ+} : packWord w = w ↔ IsPackedWord w :=
  ⟨fun h ↦ h ▸ isPackedWord_packWord w, packWord_eq_self_of_isPackedWord⟩

/-- Any map strictly monotone on the letters of `w` leaves `packWord` invariant. -/
theorem packWord_map_of_strictMonoOn {w : List ℕ+} {f : ℕ+ → ℕ+}
    (hf : ∀ a ∈ w, ∀ b ∈ w, a < b → f a < f b) :
    packWord (w.map f) = packWord w := by
  rw [packWord_eq_map_packRank, packWord_eq_map_packRank, List.map_map]
  refine List.map_congr_left fun a ha ↦ ?_
  have hinj : Set.InjOn f (w.toFinset.filter (· < a)) := fun x hx y hy hxy ↦ by
    have hxw := List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
    have hyw := List.mem_toFinset.mp (Finset.mem_filter.mp hy).1
    rcases lt_trichotomy x y with h | rfl | h
    · exact absurd hxy (hf x hxw y hyw h).ne
    · rfl
    · exact absurd hxy.symm (hf y hyw x hxw h).ne
  have hflt : (w.map f).toFinset.filter (· < f a) = (w.toFinset.filter (· < a)).image f := by
    ext y; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, Finset.mem_image]
    refine ⟨fun ⟨⟨x, hxw, hfx⟩, hlt⟩ ↦ ⟨x, ⟨hxw, ?_⟩, hfx⟩, fun ⟨x, ⟨hxw, hxa⟩, hfx⟩ ↦
      ⟨⟨x, hxw, hfx⟩, hfx ▸ hf x hxw a ha hxa⟩⟩
    rw [← hfx] at hlt
    rcases lt_trichotomy x a with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd hlt (asymm (hf a ha x hxw h))
  dsimp only [Function.comp_apply, packRank]; rw [hflt, Finset.card_image_of_injOn hinj]

/-- Every strictly monotone map `f : ℕ+ → ℕ+` preserves `packWord`. -/
theorem packWord_map_of_strictMono {f : ℕ+ → ℕ+} (hf : StrictMono f) (w : List ℕ+) :
    packWord (w.map f) = packWord w := packWord_map_of_strictMonoOn fun _ _ _ _ h ↦ hf h

/-- Packing commutes with prefixes: `packWord ((packWord x).take ℓ) = packWord (x.take ℓ)`. -/
@[simp, grind =] theorem packWord_take (x : List ℕ+) (ℓ : ℕ) :
    packWord ((packWord x).take ℓ) = packWord (x.take ℓ) := by
  have h : (packWord x).take ℓ = (x.take ℓ).map (packRank x) := by
    rw [packWord_eq_map_packRank, List.map_take]
  rw [h]
  exact packWord_map_of_strictMonoOn fun a ha b hb hab ↦
    packRank_lt_of_lt (List.mem_of_mem_take ha) hab

/-- Packing commutes with suffixes: `packWord ((packWord x).drop ℓ) = packWord (x.drop ℓ)`. -/
@[simp, grind =] theorem packWord_drop (x : List ℕ+) (ℓ : ℕ) :
    packWord ((packWord x).drop ℓ) = packWord (x.drop ℓ) := by
  have h : (packWord x).drop ℓ = (x.drop ℓ).map (packRank x) := by
    rw [packWord_eq_map_packRank, List.map_drop]
  rw [h]
  exact packWord_map_of_strictMonoOn fun a ha b hb hab ↦
    packRank_lt_of_lt (List.mem_of_mem_drop ha) hab

/-- Two words have the same packing iff they have the same length and identical pairwise letter
strict-order relations. -/
theorem packWord_eq_iff_lt_iff {u v : List ℕ+} :
    packWord u = packWord v ↔
      ∃ h : u.length = v.length,
        ∀ i j : Fin u.length, u.get i < u.get j ↔ v.get (i.cast h) < v.get (j.cast h) := by
  classical
  constructor
  · intro heq
    have hlen : u.length = v.length := by simpa [length_packWord] using congrArg List.length heq
    refine ⟨hlen, fun i j ↦ ?_⟩
    have hget (k : Fin u.length) : packRank u (u.get k) = packRank v (v.get (k.cast hlen)) := by
      have hq := congrArg (fun l : List ℕ+ ↦ l[k.val]?) heq
      have hku : k.val < (packWord u).length := by rw [length_packWord]; exact k.isLt
      have hkv : k.val < (packWord v).length := by rw [length_packWord, ← hlen]; exact k.isLt
      rw [List.getElem?_eq_getElem hku, List.getElem?_eq_getElem hkv, Option.some.injEq,
        getElem_packWord u k.val hku, getElem_packWord v k.val hkv] at hq
      exact hq
    rw [← packRank_lt_iff (u.get_mem i) (u.get_mem j), hget i, hget j,
      packRank_lt_iff (v.get_mem _) (v.get_mem _)]
  · rintro ⟨hlen, hlt⟩
    have heq_iff (i j : Fin u.length) :
        u.get i = u.get j ↔ v.get (i.cast hlen) = v.get (j.cast hlen) :=
      ⟨fun e ↦ le_antisymm (not_lt.mp fun h ↦ lt_irrefl _ (e ▸ (hlt j i).mpr h))
        (not_lt.mp fun h ↦ lt_irrefl _ (e.symm ▸ (hlt i j).mpr h)),
       fun e ↦ le_antisymm (not_lt.mp fun h ↦ lt_irrefl _ (e ▸ (hlt j i).mp h))
        (not_lt.mp fun h ↦ lt_irrefl _ (e.symm ▸ (hlt i j).mp h))⟩
    let mapUV (a : ℕ+) : ℕ+ :=
      if ha : ∃ i : Fin u.length, u.get i = a then v.get ((Classical.choose ha).cast hlen) else 1
    let mapVU (b : ℕ+) : ℕ+ :=
      if hb : ∃ i : Fin u.length, v.get (i.cast hlen) = b then u.get (Classical.choose hb) else 1
    have hUV (i : Fin u.length) : mapUV (u.get i) = v.get (i.cast hlen) := by
      dsimp only [mapUV]; split_ifs with ha
      · exact (heq_iff _ _).mp (Classical.choose_spec ha)
      · exact absurd ⟨i, rfl⟩ ha
    have hVU (i : Fin u.length) : mapVU (v.get (i.cast hlen)) = u.get i := by
      dsimp only [mapVU]; split_ifs with hb
      · exact (heq_iff _ _).mpr (Classical.choose_spec hb)
      · exact absurd ⟨i, rfl⟩ hb
    refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ PNat.coe_inj.mp ?_
    have hk : k < u.length := by simpa [length_packWord] using hk₁
    rw [getElem_packWord u k hk₁, getElem_packWord v k hk₂]
    have hflt : (u.toFinset.filter (· < u.get ⟨k, hk⟩)).card =
        (v.toFinset.filter (· < v.get (Fin.cast hlen ⟨k, hk⟩))).card := by
      refine Finset.card_nbij' mapUV mapVU ?_ ?_ ?_ ?_
      · intro a ha; rcases Finset.mem_filter.mp ha with ⟨haU, halt⟩
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp haU); rw [hUV i]
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (v.get_mem _), (hlt i ⟨k, hk⟩).mp halt⟩
      · intro b hb; rcases Finset.mem_filter.mp hb with ⟨hbV, hblt⟩
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hbV)
        have hbv : v.get ((j.cast hlen.symm).cast hlen) = b := by simpa using hj
        rw [← hbv, hVU (j.cast hlen.symm)]
        exact Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (u.get_mem _), (hlt (j.cast hlen.symm) ⟨k, hk⟩).mpr (hbv ▸ hblt)⟩
      · intro a ha
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
        rw [hUV i, hVU i]
      · intro b hb
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1)
        have hbv : v.get ((j.cast hlen.symm).cast hlen) = b := by simpa using hj
        rw [← hbv, hVU (j.cast hlen.symm), hUV (j.cast hlen.symm)]
    simp only [packRank, Nat.succPNat_coe]; exact congrArg (· + 1) hflt

/-- Packing preserves Schensted's standard permutation `List.stdPerm`. -/
theorem stdPerm_packWord (w : List ℕ+) :
    (packWord w).stdPerm = (finCongr (length_packWord w).symm).permCongr w.stdPerm := by
  symm; rw [List.eq_stdPerm_iff]; intro i j; simp only [Equiv.permCongr_apply, finCongr_apply]
  have hi : (packWord w).get i = packRank w (w.get (i.cast (length_packWord w))) := by
    rw [List.get_eq_getElem, getElem_packWord]; rfl
  have hj : (packWord w).get j = packRank w (w.get (j.cast (length_packWord w))) := by
    rw [List.get_eq_getElem, getElem_packWord]; rfl
  rw [hi, hj, packRank_lt_iff (w.get_mem _) (w.get_mem _),
    (packRank_injOn w).eq_iff (mem_wordSupport_iff.mpr (w.get_mem _))
      (mem_wordSupport_iff.mpr (w.get_mem _))]
  have hlt : i.cast (length_packWord w) < j.cast (length_packWord w) ↔ i < j := Iff.rfl
  rw [← hlt, ← List.stdPerm_lt_iff]; rfl

/-- Coordinatewise form of `stdPerm_packWord`. -/
theorem stdPerm_packWord_apply (w : List ℕ+) (i : Fin (packWord w).length) :
    ((packWord w).stdPerm i).val = (w.stdPerm (i.cast (length_packWord w))).val := by
  rw [stdPerm_packWord]; rfl

/-- Packing preserves the Parikh composition of the abelian vector:
`NSym.parikhComp (packWord w).abelianVector = NSym.parikhComp w.abelianVector`. -/
theorem parikhComp_packWord_abelianVector (w : List ℕ+) :
    NSym.parikhComp (packWord w).abelianVector = NSym.parikhComp w.abelianVector := by
  let S₁ : Finset ℕ+ := w.abelianVector.support
  let S₂ : Finset ℕ+ := (packWord w).abelianVector.support
  have hS₁ : S₁ = wordSupport w := List.support_abelianVector w
  have hS₂ : S₂ = wordSupport (packWord w) := List.support_abelianVector (packWord w)
  have hmem (x : ℕ+) (hx : x ∈ S₁) : packRank w x ∈ S₂ := by
    rw [hS₂, mem_wordSupport_iff, packWord_eq_map_packRank, List.mem_map]
    exact ⟨x, mem_wordSupport_iff.mp (hS₁ ▸ hx), rfl⟩
  let e : ↥S₁ ≃o ↥S₂ := StrictMono.orderIsoOfSurjective
    (fun x ↦ ⟨packRank w x.val, hmem x.val x.property⟩)
    (fun a b hab ↦ packRank_lt_of_lt (mem_wordSupport_iff.mp (hS₁ ▸ a.property)) hab)
    (fun y ↦ by
      have hy : y.val ∈ wordSupport (packWord w) := hS₂ ▸ y.property
      rw [mem_wordSupport_iff, packWord_eq_map_packRank, List.mem_map] at hy
      rcases hy with ⟨a, ha, haeq⟩
      exact ⟨⟨a, hS₁ ▸ mem_wordSupport_iff.mpr ha⟩, Subtype.ext haeq⟩)
  refine (NSym.parikhComp_eq_of_orderIso e fun x ↦ ?_).symm
  change (packWord w).abelianVector (packRank w x.val) = w.abelianVector x.val
  rw [List.abelianVector_apply, List.abelianVector_apply, packWord_eq_map_packRank]
  simpa [Multiset.coe_count] using Multiset.count_map_eq_count (packRank w) (w : Multiset ℕ+)
    (by simpa [wordSupport_def] using packRank_injOn w) x.val
    (by simpa using mem_wordSupport_iff.mp (hS₁ ▸ x.property))

end Packing

end WordQuasisymmetric
