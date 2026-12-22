module

public import PaperLib.Combinatorics.PermutationPattern.Baxter

/-!
# Partially Ordered Patterns, Linear Extensions, and Direct-Sum Avoidance

Theory of partially ordered patterns (POPs) in permutations (Kitaev, 2005; Kitaev, 2011; Gao and
Kitaev, 2019), unifying families of classical permutation patterns by requiring a strict partial
order of relative value comparisons across the positions of an occurrence, developed under
standard Lean axioms:

- **Partially ordered patterns and position posets**: `PatternPerm.PartiallyOrderedPattern`,
  strict partial order properties (`lt_irrefl`, `lt_trans`, `lt_asymm`, `ne_of_lt`), the position
  poset wrapper `PatternPerm.PartiallyOrderedPattern.Poset`, and the mutually inverse constructors
  `ofPartialOrder` and `toPartialOrderFin` identifying partially ordered patterns of size `k > 0`
  with partial orders on `Fin k`.
- **Containment, avoidance, finite bases, and Wilf-equivalence**: `Equiv.Perm.ContainsPOP`,
  `Equiv.Perm.AvoidsPOP`, `PatternPerm.ContainsPOP`, `PatternPerm.AvoidsPOP`, finite-basis
  avoidance `Equiv.Perm.AvoidsFinset` and `PatternPerm.AvoidsFinset`, fixed-size avoidance classes
  `PatternPerm.avoidsOfSize`, `PatternPerm.avoidsFinsetOfSize`, and `PatternPerm.avoidsPOPOfSize`
  with `Equiv.Perm (Fin n)` subtype equivalences, and Wilf-equivalence predicates
  `PatternPerm.IsWilfEquivalentPOP`, `PatternPerm.IsWilfEquivalentFinset`, and
  `PatternPerm.IsWilfEquivalentPOPFinset` with bijective transfer criteria.
- **Linear extensions, classical pattern embedding, and downward closure**:
  `PatternPerm.PartiallyOrderedPattern.linearExtensions` (`linearExtensions_nonempty`,
  `containsPOP_iff_exists_linearExtensions`, `avoidsPOP_iff_avoidsFinset_linearExtensions`,
  `avoidsPOPOfSize_eq_avoidsFinsetOfSize_linearExtensions`, `card_avoidsPOPOfSize_of_eq`),
  classical pattern embedding `PatternPerm.toPOP`
  (`linearExtensions_toPOP`, `containsPOP_toPOP_iff`, `avoidsPOP_toPOP_iff`), downward closure
  (`AvoidsPOP.anti_left`, `AvoidsFinset.anti_left`), and small-size factorial enumeration.
- **Direct-sum avoidance closure and concrete witnesses**:
  `PatternPerm.avoidsPOP_directSum_iff_of_cut_inversion`,
  `PatternPerm.avoidsPOP_directSum_iff_of_last_lt_first`, `PatternPerm.avoidsFinset_directSum_iff`,
  and concrete witnesses `PatternPerm.popFourFirstGtThird` and `PatternPerm.popThreeLastLtFirst`.

## Main declarations

- `PatternPerm.PartiallyOrderedPattern`, `PatternPerm.PartiallyOrderedPattern.Poset`,
  `PatternPerm.PartiallyOrderedPattern.ofPartialOrder`,
  `PatternPerm.PartiallyOrderedPattern.toPartialOrderFin`: partially ordered pattern carrier and
  round-trip equivalence with `PartialOrder (Fin k)`.
- `Equiv.Perm.ContainsPOP`, `Equiv.Perm.AvoidsPOP`, `PatternPerm.ContainsPOP`,
  `PatternPerm.AvoidsPOP`, `Equiv.Perm.AvoidsFinset`, `PatternPerm.AvoidsFinset`: POP and
  finite-basis containment and avoidance with computable `Decidable` instances.
- `PatternPerm.avoidsOfSize`, `PatternPerm.avoidsFinsetOfSize`, `PatternPerm.avoidsPOPOfSize`,
  `PatternPerm.avoidsOfSizeEquivPerm`, `PatternPerm.avoidsFinsetOfSizeEquivPerm`,
  `PatternPerm.avoidsPOPOfSizeEquivPerm`: fixed-size avoidance finsets and `Equiv.Perm (Fin n)`
  equivalences.
- `PatternPerm.IsWilfEquivalentPOP`, `PatternPerm.IsWilfEquivalentFinset`,
  `PatternPerm.IsWilfEquivalentPOPFinset`, `PatternPerm.isWilfEquivalentPOP_of_equiv`,
  `PatternPerm.isWilfEquivalentFinset_of_equiv`, `PatternPerm.isWilfEquivalentPOPFinset_of_equiv`:
  Wilf-equivalence relations and bijective criteria.
- `PatternPerm.PartiallyOrderedPattern.linearExtensions`,
  `PatternPerm.PartiallyOrderedPattern.linearExtensions_nonempty`,
  `PatternPerm.containsPOP_iff_exists_linearExtensions`,
  `PatternPerm.avoidsPOP_iff_avoidsFinset_linearExtensions`,
  `PatternPerm.avoidsPOPOfSize_eq_avoidsFinsetOfSize_linearExtensions`,
  `PatternPerm.card_avoidsPOPOfSize_of_eq`, `PatternPerm.toPOP`,
  `PatternPerm.linearExtensions_toPOP`, `PatternPerm.containsPOP_toPOP_iff`,
  `PatternPerm.avoidsPOP_toPOP_iff`: linear-extension reduction and classical pattern bridge.
- `PatternPerm.AvoidsPOP.anti_left`, `PatternPerm.avoidsPOP_of_size_lt`,
  `PatternPerm.card_avoidsPOPOfSize_of_lt`, `PatternPerm.card_avoidsFinsetOfSize_of_lt`,
  `PatternPerm.avoidsPOP_directSum_iff_of_cut_inversion`,
  `PatternPerm.avoidsPOP_directSum_iff_of_last_lt_first`,
  `PatternPerm.avoidsFinset_directSum_iff`: downward closure, small-size counts, and direct-sum
  avoidance closure.
- `PatternPerm.popFourFirstGtThird`, `PatternPerm.popThreeLastLtFirst`: concrete non-vacuity
  witnesses.

## References

* Kai Ting Keshia Yap, David Wehlau, Imed Zaguia, *Permutations Avoiding Certain
  Partially-ordered Patterns*, arXiv:2101.12061 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PatternPerm

/-! ### Partially ordered patterns and position posets -/

/-- A partially ordered pattern (POP) of positive length `size`, equipped with a decidable
irreflexive transitive strict order relation `lt` on pattern positions `Fin size`. -/
structure PartiallyOrderedPattern where
  /-- Number of pattern positions. -/
  size : ℕ
  /-- Positivity of the pattern size. -/
  size_pos : 0 < size
  /-- Strict order relation on positions (`lt i j` requires the value at position `i` to be
  strictly less than the value at position `j`). -/
  lt : Fin size → Fin size → Prop
  /-- Decidability of the strict relation on positions. -/
  decidableLT : DecidableRel lt := by infer_instance
  /-- Irreflexivity of `lt`. -/
  irrefl : Std.Irrefl lt
  /-- Transitivity of `lt`. -/
  trans : IsTrans (Fin size) lt

namespace PartiallyOrderedPattern

/-- Computable decidability of the strict position relation of a partially ordered pattern. -/
instance instDecidableRelLt (P : PartiallyOrderedPattern) : DecidableRel P.lt := P.decidableLT

/-- Irreflexivity instance for the strict relation of a partially ordered pattern. -/
instance instIrreflLt (P : PartiallyOrderedPattern) : Std.Irrefl P.lt := P.irrefl

/-- Transitivity instance for the strict relation of a partially ordered pattern. -/
instance instIsTransLt (P : PartiallyOrderedPattern) : IsTrans (Fin P.size) P.lt := P.trans

/-- Two partially ordered patterns of equal size with identical strict order relations are equal. -/
@[ext (iff := false)]
theorem ext {P₁ P₂ : PartiallyOrderedPattern} (hsz : P₁.size = P₂.size)
    (hlt : ∀ i j : Fin P₁.size, P₁.lt i j ↔ P₂.lt (i.cast hsz) (j.cast hsz)) :
    P₁ = P₂ := by
  cases P₁ with
  | mk s₁ hs₁ lt₁ dec₁ irr₁ tr₁ =>
    cases P₂ with
    | mk s₂ hs₂ lt₂ dec₂ irr₂ tr₂ =>
      dsimp at hsz
      subst hsz
      have hlt_eq : lt₁ = lt₂ := funext fun i ↦ funext fun j ↦ propext (hlt i j)
      subst hlt_eq
      have hdec : dec₁ = dec₂ := Subsingleton.elim _ _
      subst hdec
      rfl

theorem ext_iff {P₁ P₂ : PartiallyOrderedPattern} :
    P₁ = P₂ ↔ ∃ hsz : P₁.size = P₂.size,
      ∀ i j : Fin P₁.size, P₁.lt i j ↔ P₂.lt (i.cast hsz) (j.cast hsz) :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ _ ↦ Iff.rfl⟩, fun ⟨hsz, hlt⟩ ↦ ext hsz hlt⟩

/-- Computable decidable equality on `PartiallyOrderedPattern`. -/
instance instDecidableEq : DecidableEq PartiallyOrderedPattern := fun P₁ P₂ ↦
  if hsz : P₁.size = P₂.size then
    decidable_of_iff
      (∀ i j : Fin P₁.size, P₁.lt i j ↔ P₂.lt (i.cast hsz) (j.cast hsz))
      ⟨ext hsz, fun h _ _ ↦ by subst h; rfl⟩
  else
    isFalse fun h ↦ hsz (congrArg size h)

/-- Irreflexivity of the strict position relation `P.lt`. -/
@[simp]
theorem lt_irrefl (P : PartiallyOrderedPattern) (i : Fin P.size) : ¬ P.lt i i :=
  P.irrefl.irrefl i

/-- Transitivity of the strict position relation `P.lt`. -/
theorem lt_trans {P : PartiallyOrderedPattern} {i j k : Fin P.size}
    (hij : P.lt i j) (hjk : P.lt j k) : P.lt i k :=
  P.trans.trans i j k hij hjk

/-- Asymmetry of the strict position relation `P.lt`. -/
theorem lt_asymm {P : PartiallyOrderedPattern} {i j : Fin P.size} (h : P.lt i j) : ¬ P.lt j i :=
  fun hji ↦ P.lt_irrefl i (P.lt_trans h hji)

/-- Comparable positions in `P.lt` are distinct. -/
theorem ne_of_lt {P : PartiallyOrderedPattern} {i j : Fin P.size} (h : P.lt i j) : i ≠ j :=
  fun heq ↦ P.lt_irrefl i (heq ▸ h)

/-- Finite position poset of a partially ordered pattern `P`, wrapping `Fin P.size` with `<` given
by `P.lt` and `≤` given by its reflexive closure. -/
@[ext]
structure Poset (P : PartiallyOrderedPattern) where
  /-- Underlying pattern position in `Fin P.size`. -/
  val : Fin P.size

/-- Canonical equivalence between `P.Poset` and `Fin P.size`. -/
def Poset.equivFin (P : PartiallyOrderedPattern) : P.Poset ≃ Fin P.size where
  toFun := Poset.val
  invFun := Poset.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv _ := rfl

@[simp, grind =]
theorem Poset.equivFin_apply (P : PartiallyOrderedPattern) (a : P.Poset) :
    Poset.equivFin P a = a.val := by rfl

@[simp, grind =]
theorem Poset.equivFin_symm_apply (P : PartiallyOrderedPattern) (i : Fin P.size) :
    ((Poset.equivFin P).symm i).val = i := by rfl

/-- Computable decidable equality on `P.Poset`. -/
instance instDecidableEqPoset (P : PartiallyOrderedPattern) : DecidableEq P.Poset := fun a b ↦
  decidable_of_iff (a.val = b.val) Poset.ext_iff.symm

/-- Finite-type structure on `P.Poset`. -/
instance instFintypePoset (P : PartiallyOrderedPattern) : Fintype P.Poset :=
  Fintype.ofEquiv (Fin P.size) (Poset.equivFin P).symm

@[simp, grind =]
theorem card_poset (P : PartiallyOrderedPattern) : Fintype.card P.Poset = P.size := by
  simpa using Fintype.card_congr (Poset.equivFin P)

/-- Partial-order structure on `P.Poset` induced by `P.lt`. -/
instance instPartialOrderPoset (P : PartiallyOrderedPattern) : PartialOrder P.Poset where
  le a b := a = b ∨ P.lt a.val b.val
  lt a b := P.lt a.val b.val
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (P.lt_trans hab hbc)
  lt_iff_le_not_ge a b := by
    refine ⟨fun h ↦ ⟨Or.inr h, ?_⟩, fun ⟨hab, hnba⟩ ↦ ?_⟩
    · rintro (heq | hba)
      · subst heq
        exact P.lt_irrefl _ h
      · exact P.lt_asymm h hba
    · rcases hab with heq | hab
      · subst heq
        exact absurd (Or.inl rfl) hnba
      · exact hab
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact False.elim (P.lt_asymm hab hba)

@[simp, grind =]
theorem poset_lt_iff {P : PartiallyOrderedPattern} {a b : P.Poset} :
    a < b ↔ P.lt a.val b.val := by rfl

@[simp, grind =]
theorem poset_le_iff {P : PartiallyOrderedPattern} {a b : P.Poset} :
    a ≤ b ↔ a = b ∨ P.lt a.val b.val := by rfl

/-- Computable decidability of `<` on `P.Poset`. -/
instance instDecidableLTPoset (P : PartiallyOrderedPattern) : DecidableLT P.Poset :=
  fun a b ↦ P.decidableLT a.val b.val

/-- Computable decidability of `≤` on `P.Poset`. -/
instance instDecidableLEPoset (P : PartiallyOrderedPattern) : DecidableLE P.Poset :=
  fun a b ↦ inferInstanceAs (Decidable (a = b ∨ P.lt a.val b.val))

/-- The `PartialOrder (Fin P.size)` induced directly on `Fin P.size` by `P.lt`. -/
@[expose, instance_reducible]
def toPartialOrderFin (P : PartiallyOrderedPattern) : PartialOrder (Fin P.size) where
  le i j := i = j ∨ P.lt i j
  lt := P.lt
  le_refl _ := Or.inl rfl
  le_trans i j k hij hjk := by
    rcases hij with rfl | hij
    · exact hjk
    · rcases hjk with rfl | hjk
      · exact Or.inr hij
      · exact Or.inr (P.lt_trans hij hjk)
  lt_iff_le_not_ge i j := by
    refine ⟨fun h ↦ ⟨Or.inr h, ?_⟩, fun ⟨hij, hnji⟩ ↦ ?_⟩
    · rintro (heq | hji)
      · subst heq
        exact P.lt_irrefl _ h
      · exact P.lt_asymm h hji
    · rcases hij with heq | hij
      · subst heq
        exact absurd (Or.inl rfl) hnji
      · exact hij
  le_antisymm i j hij hji := by
    rcases hij with rfl | hij
    · rfl
    · rcases hji with rfl | hji
      · rfl
      · exact False.elim (P.lt_asymm hij hji)

@[simp, grind =]
theorem toPartialOrderFin_lt_iff (P : PartiallyOrderedPattern) (i j : Fin P.size) :
    P.toPartialOrderFin.lt i j ↔ P.lt i j := by rfl

@[simp, grind =]
theorem toPartialOrderFin_le_iff (P : PartiallyOrderedPattern) (i j : Fin P.size) :
    P.toPartialOrderFin.le i j ↔ i = j ∨ P.lt i j := by rfl

/-- Construct a `PartiallyOrderedPattern` of size `k > 0` from a `PartialOrder (Fin k)` with
decidable strict order. -/
@[expose]
def ofPartialOrder (k : ℕ) (hk : 0 < k) (po : PartialOrder (Fin k))
    [inst : @DecidableLT (Fin k) po.toLT] : PartiallyOrderedPattern where
  size := k
  size_pos := hk
  lt := po.lt
  decidableLT a b := @inst a b
  irrefl := ⟨fun i h ↦ @_root_.lt_irrefl (Fin k) po.toPreorder i h⟩
  trans := ⟨fun i j l h1 h2 ↦ @_root_.lt_trans (Fin k) po.toPreorder i j l h1 h2⟩

@[simp, grind =]
theorem size_ofPartialOrder (k : ℕ) (hk : 0 < k) (po : PartialOrder (Fin k))
    [@DecidableLT (Fin k) po.toLT] :
    (ofPartialOrder k hk po).size = k := by rfl

@[simp, grind =]
theorem lt_ofPartialOrder_iff (k : ℕ) (hk : 0 < k) (po : PartialOrder (Fin k))
    [@DecidableLT (Fin k) po.toLT] (i j : Fin k) :
    (ofPartialOrder k hk po).lt i j ↔ po.lt i j := by rfl

/-- Round-trip identity: recovering `P` from its induced `PartialOrder (Fin P.size)`. -/
@[simp, grind =]
theorem ofPartialOrder_toPartialOrderFin (P : PartiallyOrderedPattern) :
    @ofPartialOrder P.size P.size_pos P.toPartialOrderFin (fun a b ↦ P.decidableLT a b) = P := by
  ext <;> rfl

/-- Round-trip identity: the induced `PartialOrder (Fin k)` of `ofPartialOrder k hk po` equals
`po`. -/
@[simp, grind =]
theorem toPartialOrderFin_ofPartialOrder (k : ℕ) (hk : 0 < k) (po : PartialOrder (Fin k))
    [@DecidableLT (Fin k) po.toLT] :
    (ofPartialOrder k hk po).toPartialOrderFin = po :=
  PartialOrder.ext_lt fun _ _ ↦ Iff.rfl

end PartiallyOrderedPattern

end PatternPerm

/-! ### POP and finite-basis containment and avoidance on `Equiv.Perm (Fin n)` -/

namespace Equiv.Perm

/-- A permutation `ω : Equiv.Perm (Fin n)` contains a partially ordered pattern `P` if there
exists a strictly increasing position map `f : Fin P.size ↪o Fin n` preserving all strict order
relations of `P` on the values of `ω`. -/
def ContainsPOP {n : ℕ} (ω : Equiv.Perm (Fin n)) (P : PatternPerm.PartiallyOrderedPattern) :
    Prop :=
  ∃ f : Fin P.size ↪o Fin n, ∀ i j : Fin P.size, P.lt i j → ω (f i) < ω (f j)

/-- A permutation `ω : Equiv.Perm (Fin n)` avoids a partially ordered pattern `P` when it does not
contain `P`. -/
def AvoidsPOP {n : ℕ} (ω : Equiv.Perm (Fin n)) (P : PatternPerm.PartiallyOrderedPattern) : Prop :=
  ¬ ω.ContainsPOP P

theorem containsPOP_def {n : ℕ} (ω : Equiv.Perm (Fin n))
    (P : PatternPerm.PartiallyOrderedPattern) :
    ω.ContainsPOP P ↔
      ∃ f : Fin P.size ↪o Fin n, ∀ i j : Fin P.size, P.lt i j → ω (f i) < ω (f j) := by
  rfl

@[grind =]
theorem containsPOP_iff {n : ℕ} (ω : Equiv.Perm (Fin n))
    (P : PatternPerm.PartiallyOrderedPattern) :
    ω.ContainsPOP P ↔
      ∃ f : Fin P.size ↪o Fin n, ∀ i j : Fin P.size, P.lt i j → ω (f i) < ω (f j) := by
  rfl

theorem avoidsPOP_def {n : ℕ} (ω : Equiv.Perm (Fin n))
    (P : PatternPerm.PartiallyOrderedPattern) :
    ω.AvoidsPOP P ↔ ¬ ω.ContainsPOP P := by
  rfl

@[simp, grind =]
theorem avoidsPOP_iff {n : ℕ} (ω : Equiv.Perm (Fin n))
    (P : PatternPerm.PartiallyOrderedPattern) :
    ω.AvoidsPOP P ↔ ¬ ω.ContainsPOP P := by
  rfl

private lemma orderEmbedding_eq_enumFinset_apply {k n : ℕ} (f : Fin k ↪o Fin n) (i : Fin k) :
    PatternPerm.enumFinset (Finset.univ.map f.toEmbedding)
        (i.cast (by simp : (Finset.univ.map f.toEmbedding).card = k).symm) =
      f i := by
  let S : Finset (Fin n) := Finset.univ.map f.toEmbedding
  have hS : S.card = k := by simp [S]
  let g₁ : Fin k → Fin k := fun x ↦
    (S.orderIsoOfFin hS).symm ⟨f x, Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  have hg₁ : StrictMono g₁ := fun _ _ hxy ↦
    (S.orderIsoOfFin hS).symm.strictMono (show (⟨f _, _⟩ : S) < ⟨f _, _⟩ from f.strictMono hxy)
  let g₂ : Fin k → Fin k := fun x ↦
    (S.orderIsoOfFin hS).symm ⟨PatternPerm.enumFinset S (x.cast hS.symm),
      PatternPerm.enumFinset_mem S _⟩
  have hg₂ : StrictMono g₂ := fun _ _ hxy ↦
    (S.orderIsoOfFin hS).symm.strictMono
      (show (⟨PatternPerm.enumFinset S _, _⟩ : S) < ⟨PatternPerm.enumFinset S _, _⟩ from
        (PatternPerm.enumFinset S).strictMono hxy)
  have heq : g₂ i = g₁ i :=
    (congrFun hg₂.eq_id i).trans (congrFun hg₁.eq_id i).symm
  exact congrArg Subtype.val ((S.orderIsoOfFin hS).symm.injective heq)

/-- Computable decidability of `Equiv.Perm.ContainsPOP` via `P.size`-element position subsets. -/
instance instDecidableContainsPOP {n : ℕ} (ω : Equiv.Perm (Fin n))
    (P : PatternPerm.PartiallyOrderedPattern) : Decidable (ω.ContainsPOP P) :=
  decidable_of_iff
    (∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard P.size,
      if hS : S.card = P.size then
        ∀ i j : Fin P.size, P.lt i j →
          ω (PatternPerm.enumFinset S (i.cast hS.symm)) <
            ω (PatternPerm.enumFinset S (j.cast hS.symm))
      else False)
    (by
      refine ⟨fun ⟨S, _, h⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
      · split_ifs at h with hS
        exact ⟨(Fin.castOrderIso hS.symm).toOrderEmbedding.trans (PatternPerm.enumFinset S),
          fun i j hij ↦ h i j hij⟩
      · let S : Finset (Fin n) := Finset.univ.map f.toEmbedding
        have hS : S.card = P.size := by simp [S]
        refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, ?_⟩
        split_ifs
        intro i j hij
        rw [orderEmbedding_eq_enumFinset_apply f i, orderEmbedding_eq_enumFinset_apply f j]
        exact hf i j hij)

/-- Computable decidability of `Equiv.Perm.AvoidsPOP`. -/
instance instDecidableAvoidsPOP {n : ℕ} (ω : Equiv.Perm (Fin n))
    (P : PatternPerm.PartiallyOrderedPattern) : Decidable (ω.AvoidsPOP P) :=
  inferInstanceAs (Decidable (¬ ω.ContainsPOP P))

/-- Containing a POP `P` in `Equiv.Perm (Fin n)` forces `P.size ≤ n`. -/
theorem size_le_of_containsPOP {n : ℕ} {ω : Equiv.Perm (Fin n)}
    {P : PatternPerm.PartiallyOrderedPattern} (h : ω.ContainsPOP P) : P.size ≤ n := by
  rcases h with ⟨f, _⟩
  simpa using Fintype.card_le_of_injective f f.injective

/-- Any permutation on `Fin n` with `n < P.size` does not contain `P`. -/
theorem not_containsPOP_of_lt {n : ℕ} (ω : Equiv.Perm (Fin n))
    {P : PatternPerm.PartiallyOrderedPattern} (h : n < P.size) : ¬ ω.ContainsPOP P :=
  fun hc ↦ not_le_of_gt h (size_le_of_containsPOP hc)

/-- Any permutation on `Fin n` with `n < P.size` avoids `P`. -/
theorem avoidsPOP_of_lt {n : ℕ} (ω : Equiv.Perm (Fin n))
    {P : PatternPerm.PartiallyOrderedPattern} (h : n < P.size) : ω.AvoidsPOP P :=
  not_containsPOP_of_lt ω h

@[simp]
theorem not_containsPOP_zero (ω : Equiv.Perm (Fin 0))
    (P : PatternPerm.PartiallyOrderedPattern) : ¬ ω.ContainsPOP P :=
  not_containsPOP_of_lt ω P.size_pos

theorem avoidsPOP_zero (ω : Equiv.Perm (Fin 0))
    (P : PatternPerm.PartiallyOrderedPattern) : ω.AvoidsPOP P :=
  avoidsPOP_of_lt ω P.size_pos

/-- A permutation `ω : Equiv.Perm (Fin n)` avoids a finite basis `B` of classical patterns when it
avoids every pattern `σ ∈ B`. -/
def AvoidsFinset {n : ℕ} (ω : Equiv.Perm (Fin n)) (B : Finset PatternPerm) : Prop :=
  ∀ σ ∈ B, ω.AvoidsPattern σ

theorem avoidsFinset_iff_forall {n : ℕ} (ω : Equiv.Perm (Fin n)) (B : Finset PatternPerm) :
    ω.AvoidsFinset B ↔ ∀ σ ∈ B, ω.AvoidsPattern σ := by rfl

@[simp, grind =]
theorem avoidsFinset_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) (B : Finset PatternPerm) :
    ω.AvoidsFinset B ↔ ∀ σ ∈ B, ω.AvoidsPattern σ := by rfl

/-- Computable decidability of `Equiv.Perm.AvoidsFinset`. -/
instance instDecidableAvoidsFinset {n : ℕ} (ω : Equiv.Perm (Fin n)) (B : Finset PatternPerm) :
    Decidable (ω.AvoidsFinset B) :=
  inferInstanceAs (Decidable (∀ σ ∈ B, ω.AvoidsPattern σ))

/-- Finite-basis avoidance on `Equiv.Perm (Fin n)` is antitone in the forbidden basis `B`. -/
theorem AvoidsFinset.anti_right {n : ℕ} {ω : Equiv.Perm (Fin n)} {B₁ B₂ : Finset PatternPerm}
    (hsub : B₁ ⊆ B₂) (h : ω.AvoidsFinset B₂) : ω.AvoidsFinset B₁ :=
  fun σ hσ ↦ h σ (hsub hσ)

theorem avoidsFinset_fin_zero (ω : Equiv.Perm (Fin 0)) (B : Finset PatternPerm) :
    ω.AvoidsFinset B :=
  fun σ _ ↦ ω.avoidsPattern_zero σ

end Equiv.Perm

/-! ### POP and finite-basis avoidance, fixed-size classes, and Wilf-equivalence on `PatternPerm` -/

namespace PatternPerm

/-- A nonempty permutation `π : PatternPerm` contains a partially ordered pattern `P` when its
underlying bijection `π.perm` contains `P`. -/
def ContainsPOP (π : PatternPerm) (P : PartiallyOrderedPattern) : Prop :=
  π.perm.ContainsPOP P

/-- A nonempty permutation `π : PatternPerm` avoids a partially ordered pattern `P` when it does
not contain `P`. -/
def AvoidsPOP (π : PatternPerm) (P : PartiallyOrderedPattern) : Prop :=
  ¬ π.ContainsPOP P

theorem containsPOP_def (π : PatternPerm) (P : PartiallyOrderedPattern) :
    π.ContainsPOP P ↔ π.perm.ContainsPOP P := by rfl

@[grind =]
theorem containsPOP_iff (π : PatternPerm) (P : PartiallyOrderedPattern) :
    π.ContainsPOP P ↔
      ∃ f : Fin P.size ↪o Fin π.size, ∀ i j : Fin P.size, P.lt i j → π.perm (f i) < π.perm (f j) :=
  by rfl

theorem avoidsPOP_def (π : PatternPerm) (P : PartiallyOrderedPattern) :
    π.AvoidsPOP P ↔ ¬ π.ContainsPOP P := by rfl

@[simp, grind =]
theorem avoidsPOP_iff (π : PatternPerm) (P : PartiallyOrderedPattern) :
    π.AvoidsPOP P ↔ ¬ π.ContainsPOP P := by rfl

theorem containsPOP_iff_perm (π : PatternPerm) (P : PartiallyOrderedPattern) :
    π.ContainsPOP P ↔ π.perm.ContainsPOP P := by rfl

theorem avoidsPOP_iff_perm (π : PatternPerm) (P : PartiallyOrderedPattern) :
    π.AvoidsPOP P ↔ π.perm.AvoidsPOP P := by rfl

@[simp, grind =]
theorem containsPOP_ofPerm {n : ℕ} (hn : 0 < n) (ω : Equiv.Perm (Fin n))
    (P : PartiallyOrderedPattern) :
    (ofPerm hn ω).ContainsPOP P ↔ ω.ContainsPOP P := by rfl

/-- Computable decidability of `PatternPerm.ContainsPOP`. -/
instance instDecidableContainsPOP (π : PatternPerm) (P : PartiallyOrderedPattern) :
    Decidable (π.ContainsPOP P) :=
  inferInstanceAs (Decidable (π.perm.ContainsPOP P))

/-- Computable decidability of `PatternPerm.AvoidsPOP`. -/
instance instDecidableAvoidsPOP (π : PatternPerm) (P : PartiallyOrderedPattern) :
    Decidable (π.AvoidsPOP P) :=
  inferInstanceAs (Decidable (¬ π.ContainsPOP P))

end PatternPerm

namespace Equiv.Perm

/-- For positive `n`, POP containment on `Equiv.Perm (Fin n)` agrees with `PatternPerm.ContainsPOP`
on `PatternPerm.ofPerm hn ω`. -/
theorem containsPOP_iff_ofPerm {n : ℕ} (hn : 0 < n) (ω : Equiv.Perm (Fin n))
    (P : PatternPerm.PartiallyOrderedPattern) :
    ω.ContainsPOP P ↔ (PatternPerm.ofPerm hn ω).ContainsPOP P := by rfl

/-- For positive `n`, POP avoidance on `Equiv.Perm (Fin n)` agrees with `PatternPerm.AvoidsPOP` on
`PatternPerm.ofPerm hn ω`. -/
theorem avoidsPOP_iff_ofPerm {n : ℕ} (hn : 0 < n) (ω : Equiv.Perm (Fin n))
    (P : PatternPerm.PartiallyOrderedPattern) :
    ω.AvoidsPOP P ↔ (PatternPerm.ofPerm hn ω).AvoidsPOP P := by rfl

end Equiv.Perm

namespace PatternPerm

/-- A nonempty permutation `π : PatternPerm` avoids a finite basis `B` of classical patterns when
it avoids every pattern `σ ∈ B`. -/
def AvoidsFinset (π : PatternPerm) (B : Finset PatternPerm) : Prop :=
  ∀ σ ∈ B, π.Avoids σ

theorem avoidsFinset_def (π : PatternPerm) (B : Finset PatternPerm) :
    π.AvoidsFinset B ↔ ∀ σ ∈ B, π.Avoids σ := by rfl

@[simp, grind =]
theorem avoidsFinset_iff (π : PatternPerm) (B : Finset PatternPerm) :
    π.AvoidsFinset B ↔ ∀ σ ∈ B, π.Avoids σ := by rfl

/-- Computable decidability of `PatternPerm.AvoidsFinset`. -/
instance instDecidableAvoidsFinset (π : PatternPerm) (B : Finset PatternPerm) :
    Decidable (π.AvoidsFinset B) :=
  inferInstanceAs (Decidable (∀ σ ∈ B, π.Avoids σ))

theorem avoidsFinset_iff_perm (π : PatternPerm) (B : Finset PatternPerm) :
    π.AvoidsFinset B ↔ π.perm.AvoidsFinset B := by
  simp only [avoidsFinset_iff, Equiv.Perm.avoidsFinset_iff]
  refine forall₂_congr fun σ _ ↦ ?_
  exact (Equiv.Perm.avoidsPattern_iff_avoids_ofPerm π.size_pos π.perm σ).symm

/-- Finite-basis avoidance is antitone in the forbidden basis `B`. -/
theorem AvoidsFinset.anti_right {π : PatternPerm} {B₁ B₂ : Finset PatternPerm}
    (hsub : B₁ ⊆ B₂) (h : π.AvoidsFinset B₂) : π.AvoidsFinset B₁ :=
  fun σ hσ ↦ h σ (hsub hσ)

/-- Finite-basis avoidance is closed downward in the host permutation `π`. -/
theorem AvoidsFinset.anti_left {τ π : PatternPerm} {B : Finset PatternPerm}
    (hle : τ ≤ π) (h : π.AvoidsFinset B) : τ.AvoidsFinset B :=
  fun σ hσ ↦ (h σ hσ).anti_left hle

/-- The finset of permutations of size `n` avoiding a classical pattern `σ` (empty at `n = 0`). -/
def avoidsOfSize (n : ℕ) (σ : PatternPerm) : Finset PatternPerm :=
  (permsOfSize n).filter fun π ↦ π.Avoids σ

/-- The finset of permutations of size `n` avoiding every pattern in `B` (empty at `n = 0`). -/
def avoidsFinsetOfSize (n : ℕ) (B : Finset PatternPerm) : Finset PatternPerm :=
  (permsOfSize n).filter fun π ↦ π.AvoidsFinset B

/-- The finset of permutations of size `n` avoiding a partially ordered pattern `P` (empty at
`n = 0`). -/
def avoidsPOPOfSize (n : ℕ) (P : PartiallyOrderedPattern) : Finset PatternPerm :=
  (permsOfSize n).filter fun π ↦ π.AvoidsPOP P

theorem avoidsOfSize_def (n : ℕ) (σ : PatternPerm) :
    avoidsOfSize n σ = (permsOfSize n).filter fun π ↦ π.Avoids σ := by rfl

theorem avoidsFinsetOfSize_def (n : ℕ) (B : Finset PatternPerm) :
    avoidsFinsetOfSize n B = (permsOfSize n).filter fun π ↦ π.AvoidsFinset B := by rfl

theorem avoidsPOPOfSize_def (n : ℕ) (P : PartiallyOrderedPattern) :
    avoidsPOPOfSize n P = (permsOfSize n).filter fun π ↦ π.AvoidsPOP P := by rfl

@[simp, grind =]
theorem mem_avoidsOfSize {n : ℕ} {σ π : PatternPerm} :
    π ∈ avoidsOfSize n σ ↔ π.size = n ∧ π.Avoids σ := by
  simp only [avoidsOfSize, Finset.mem_filter, mem_permsOfSize, avoids_iff]

@[simp, grind =]
theorem mem_avoidsFinsetOfSize {n : ℕ} {B : Finset PatternPerm} {π : PatternPerm} :
    π ∈ avoidsFinsetOfSize n B ↔ π.size = n ∧ π.AvoidsFinset B := by
  simp only [avoidsFinsetOfSize, Finset.mem_filter, mem_permsOfSize, avoidsFinset_iff, avoids_iff]

@[simp, grind =]
theorem mem_avoidsPOPOfSize {n : ℕ} {P : PartiallyOrderedPattern} {π : PatternPerm} :
    π ∈ avoidsPOPOfSize n P ↔ π.size = n ∧ π.AvoidsPOP P := by
  simp only [avoidsPOPOfSize, Finset.mem_filter, mem_permsOfSize, avoidsPOP_iff]

@[simp, grind =]
theorem avoidsOfSize_zero (σ : PatternPerm) : avoidsOfSize 0 σ = ∅ := by
  simp [avoidsOfSize]

@[simp, grind =]
theorem avoidsFinsetOfSize_zero (B : Finset PatternPerm) : avoidsFinsetOfSize 0 B = ∅ := by
  simp [avoidsFinsetOfSize]

@[simp, grind =]
theorem avoidsPOPOfSize_zero (P : PartiallyOrderedPattern) : avoidsPOPOfSize 0 P = ∅ := by
  simp [avoidsPOPOfSize]

theorem avoidsOfSize_subset_permsOfSize (n : ℕ) (σ : PatternPerm) :
    avoidsOfSize n σ ⊆ permsOfSize n :=
  Finset.filter_subset _ _

theorem avoidsFinsetOfSize_subset_permsOfSize (n : ℕ) (B : Finset PatternPerm) :
    avoidsFinsetOfSize n B ⊆ permsOfSize n :=
  Finset.filter_subset _ _

theorem avoidsPOPOfSize_subset_permsOfSize (n : ℕ) (P : PartiallyOrderedPattern) :
    avoidsPOPOfSize n P ⊆ permsOfSize n :=
  Finset.filter_subset _ _

/-- Fixed-size finite-basis avoidance sets are antitone in the basis `B`. -/
theorem avoidsFinsetOfSize_anti (n : ℕ) {B₁ B₂ : Finset PatternPerm} (hsub : B₁ ⊆ B₂) :
    avoidsFinsetOfSize n B₂ ⊆ avoidsFinsetOfSize n B₁ :=
  fun _ hπ ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hπ).1, (Finset.mem_filter.mp hπ).2.anti_right hsub⟩

@[simp, grind =]
theorem avoidsFinsetOfSize_singleton (n : ℕ) (σ : PatternPerm) :
    avoidsFinsetOfSize n {σ} = avoidsOfSize n σ := by
  ext π
  simp

/-- Canonical equivalence between `avoidsOfSize n σ` and `{ω : Equiv.Perm (Fin n) //
ω.AvoidsPattern σ}` for `0 < n`, induced by `sizeEquiv n hn`. -/
def avoidsOfSizeEquivPerm {n : ℕ} (hn : 0 < n) (σ : PatternPerm) :
    avoidsOfSize n σ ≃ {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern σ} where
  toFun π :=
    ⟨sizeEquiv n hn ⟨π.val, (mem_avoidsOfSize.mp π.property).1⟩, by
      rcases π with ⟨⟨m, hm, p⟩, hπ⟩
      have hsz : m = n := (mem_avoidsOfSize.mp hπ).1
      subst hsz
      exact (Equiv.Perm.avoidsPattern_iff_avoids_ofPerm hn p σ).mpr (mem_avoidsOfSize.mp hπ).2⟩
  invFun ω :=
    ⟨ofPerm hn ω.val, mem_avoidsOfSize.mpr
      ⟨rfl, (Equiv.Perm.avoidsPattern_iff_avoids_ofPerm hn ω.val σ).mp ω.property⟩⟩
  left_inv π := by
    rcases π with ⟨⟨m, hm, p⟩, hπ⟩
    have hsz : m = n := (mem_avoidsOfSize.mp hπ).1
    subst hsz
    rfl
  right_inv ω := by
    ext
    rfl

@[simp, grind =]
theorem avoidsOfSizeEquivPerm_apply {n : ℕ} (hn : 0 < n) (σ : PatternPerm)
    (π : avoidsOfSize n σ) :
    (avoidsOfSizeEquivPerm hn σ π).val =
        sizeEquiv n hn ⟨π.val, (mem_avoidsOfSize.mp π.property).1⟩ := by
  rfl

@[simp, grind =]
theorem avoidsOfSizeEquivPerm_symm_apply {n : ℕ} (hn : 0 < n) (σ : PatternPerm)
    (ω : {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern σ}) :
    ((avoidsOfSizeEquivPerm hn σ).symm ω).val = ofPerm hn ω.val := by rfl

/-- Canonical equivalence between `avoidsFinsetOfSize n B` and `{ω : Equiv.Perm (Fin n) //
ω.AvoidsFinset B}` for `0 < n`, induced by `sizeEquiv n hn`. -/
def avoidsFinsetOfSizeEquivPerm {n : ℕ} (hn : 0 < n) (B : Finset PatternPerm) :
    avoidsFinsetOfSize n B ≃ {ω : Equiv.Perm (Fin n) // ω.AvoidsFinset B} where
  toFun π :=
    ⟨sizeEquiv n hn ⟨π.val, (mem_avoidsFinsetOfSize.mp π.property).1⟩, by
      rcases π with ⟨⟨m, hm, p⟩, hπ⟩
      have hsz : m = n := (mem_avoidsFinsetOfSize.mp hπ).1
      subst hsz
      exact (avoidsFinset_iff_perm (ofPerm hn p) B).mp (mem_avoidsFinsetOfSize.mp hπ).2⟩
  invFun ω :=
    ⟨ofPerm hn ω.val, mem_avoidsFinsetOfSize.mpr
      ⟨rfl, (avoidsFinset_iff_perm (ofPerm hn ω.val) B).mpr ω.property⟩⟩
  left_inv π := by
    rcases π with ⟨⟨m, hm, p⟩, hπ⟩
    have hsz : m = n := (mem_avoidsFinsetOfSize.mp hπ).1
    subst hsz
    rfl
  right_inv _ := by
    ext
    rfl

@[simp, grind =]
theorem avoidsFinsetOfSizeEquivPerm_apply {n : ℕ} (hn : 0 < n) (B : Finset PatternPerm)
    (π : avoidsFinsetOfSize n B) :
    (avoidsFinsetOfSizeEquivPerm hn B π).val =
      sizeEquiv n hn ⟨π.val, (mem_avoidsFinsetOfSize.mp π.property).1⟩ := by rfl

@[simp, grind =]
theorem avoidsFinsetOfSizeEquivPerm_symm_apply {n : ℕ} (hn : 0 < n) (B : Finset PatternPerm)
    (ω : {ω : Equiv.Perm (Fin n) // ω.AvoidsFinset B}) :
    ((avoidsFinsetOfSizeEquivPerm hn B).symm ω).val = ofPerm hn ω.val := by rfl

/-- Canonical equivalence between `avoidsPOPOfSize n P` and `{ω : Equiv.Perm (Fin n) //
ω.AvoidsPOP P}` for `0 < n`, induced by `sizeEquiv n hn`. -/
def avoidsPOPOfSizeEquivPerm {n : ℕ} (hn : 0 < n) (P : PartiallyOrderedPattern) :
    avoidsPOPOfSize n P ≃ {ω : Equiv.Perm (Fin n) // ω.AvoidsPOP P} where
  toFun π :=
    ⟨sizeEquiv n hn ⟨π.val, (mem_avoidsPOPOfSize.mp π.property).1⟩, by
      rcases π with ⟨⟨m, hm, p⟩, hπ⟩
      have hsz : m = n := (mem_avoidsPOPOfSize.mp hπ).1
      subst hsz
      exact (mem_avoidsPOPOfSize.mp hπ).2⟩
  invFun ω :=
    ⟨ofPerm hn ω.val, mem_avoidsPOPOfSize.mpr ⟨rfl, ω.property⟩⟩
  left_inv π := by
    rcases π with ⟨⟨m, hm, p⟩, hπ⟩
    have hsz : m = n := (mem_avoidsPOPOfSize.mp hπ).1
    subst hsz
    rfl
  right_inv _ := by
    ext
    rfl

@[simp, grind =]
theorem avoidsPOPOfSizeEquivPerm_apply {n : ℕ} (hn : 0 < n) (P : PartiallyOrderedPattern)
    (π : avoidsPOPOfSize n P) :
    (avoidsPOPOfSizeEquivPerm hn P π).val =
      sizeEquiv n hn ⟨π.val, (mem_avoidsPOPOfSize.mp π.property).1⟩ := by rfl

@[simp, grind =]
theorem avoidsPOPOfSizeEquivPerm_symm_apply {n : ℕ} (hn : 0 < n) (P : PartiallyOrderedPattern)
    (ω : {ω : Equiv.Perm (Fin n) // ω.AvoidsPOP P}) :
    ((avoidsPOPOfSizeEquivPerm hn P).symm ω).val = ofPerm hn ω.val := by rfl

/-- For `0 < n`, `(avoidsOfSize n σ).card` equals the count of `σ`-avoiding permutations in
`Equiv.Perm (Fin n)`. -/
theorem card_avoidsOfSize_eq_card_filter {n : ℕ} (hn : 0 < n) (σ : PatternPerm) :
    (avoidsOfSize n σ).card =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern σ).card := by
  rw [← Fintype.card_coe, Fintype.card_congr (avoidsOfSizeEquivPerm hn σ), Fintype.card_subtype]

/-- For `0 < n`, `(avoidsFinsetOfSize n B).card` equals the count of `B`-avoiding permutations in
`Equiv.Perm (Fin n)`. -/
theorem card_avoidsFinsetOfSize_eq_card_filter {n : ℕ} (hn : 0 < n) (B : Finset PatternPerm) :
    (avoidsFinsetOfSize n B).card =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsFinset B).card := by
  rw [← Fintype.card_coe, Fintype.card_congr (avoidsFinsetOfSizeEquivPerm hn B),
    Fintype.card_subtype]

/-- For `0 < n`, `(avoidsPOPOfSize n P).card` equals the count of `P`-avoiding permutations in
`Equiv.Perm (Fin n)`. -/
theorem card_avoidsPOPOfSize_eq_card_filter {n : ℕ} (hn : 0 < n) (P : PartiallyOrderedPattern) :
    (avoidsPOPOfSize n P).card =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPOP P).card := by
  rw [← Fintype.card_coe, Fintype.card_congr (avoidsPOPOfSizeEquivPerm hn P),
    Fintype.card_subtype]

/-- Two partially ordered patterns `P₁` and `P₂` are Wilf-equivalent when their fixed-size
avoidance sets have equal cardinality for every `n ≥ 1`. -/
def IsWilfEquivalentPOP (P₁ P₂ : PartiallyOrderedPattern) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (avoidsPOPOfSize n P₁).card = (avoidsPOPOfSize n P₂).card

/-- Two finite bases `B₁` and `B₂` of classical patterns are Wilf-equivalent when their fixed-size
avoidance sets have equal cardinality for every `n ≥ 1`. -/
def IsWilfEquivalentFinset (B₁ B₂ : Finset PatternPerm) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (avoidsFinsetOfSize n B₁).card = (avoidsFinsetOfSize n B₂).card

/-- A partially ordered pattern `P` and a finite classical basis `B` are Wilf-equivalent when
`avoidsPOPOfSize n P` and `avoidsFinsetOfSize n B` have equal cardinality for every `n ≥ 1`. -/
def IsWilfEquivalentPOPFinset (P : PartiallyOrderedPattern) (B : Finset PatternPerm) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (avoidsPOPOfSize n P).card = (avoidsFinsetOfSize n B).card

theorem isWilfEquivalentPOP_def (P₁ P₂ : PartiallyOrderedPattern) :
    IsWilfEquivalentPOP P₁ P₂ ↔
      ∀ n : ℕ, 1 ≤ n → (avoidsPOPOfSize n P₁).card = (avoidsPOPOfSize n P₂).card := by rfl

theorem isWilfEquivalentFinset_def (B₁ B₂ : Finset PatternPerm) :
    IsWilfEquivalentFinset B₁ B₂ ↔
      ∀ n : ℕ, 1 ≤ n → (avoidsFinsetOfSize n B₁).card = (avoidsFinsetOfSize n B₂).card := by rfl

theorem isWilfEquivalentPOPFinset_def (P : PartiallyOrderedPattern) (B : Finset PatternPerm) :
    IsWilfEquivalentPOPFinset P B ↔
      ∀ n : ℕ, 1 ≤ n → (avoidsPOPOfSize n P).card = (avoidsFinsetOfSize n B).card := by rfl

/-- Since `avoidsPOPOfSize 0 P = ∅`, Wilf-equivalence of POPs over `n ≥ 1` is equivalent to
equality over all `n : ℕ`. -/
theorem isWilfEquivalentPOP_iff_forall (P₁ P₂ : PartiallyOrderedPattern) :
    IsWilfEquivalentPOP P₁ P₂ ↔
      ∀ n : ℕ, (avoidsPOPOfSize n P₁).card = (avoidsPOPOfSize n P₂).card := by
  refine ⟨fun h n ↦ ?_, fun h n _ ↦ h n⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact h n hn

/-- Since `avoidsFinsetOfSize 0 B = ∅`, Wilf-equivalence of finite bases over `n ≥ 1` is equivalent
to equality over all `n : ℕ`. -/
theorem isWilfEquivalentFinset_iff_forall (B₁ B₂ : Finset PatternPerm) :
    IsWilfEquivalentFinset B₁ B₂ ↔
      ∀ n : ℕ, (avoidsFinsetOfSize n B₁).card = (avoidsFinsetOfSize n B₂).card := by
  refine ⟨fun h n ↦ ?_, fun h n _ ↦ h n⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact h n hn

/-- Since `avoidsPOPOfSize 0 P = ∅ = avoidsFinsetOfSize 0 B`, POP-to-basis Wilf-equivalence over
`n ≥ 1` is equivalent to equality over all `n : ℕ`. -/
theorem isWilfEquivalentPOPFinset_iff_forall (P : PartiallyOrderedPattern)
    (B : Finset PatternPerm) :
    IsWilfEquivalentPOPFinset P B ↔
      ∀ n : ℕ, (avoidsPOPOfSize n P).card = (avoidsFinsetOfSize n B).card := by
  refine ⟨fun h n ↦ ?_, fun h n _ ↦ h n⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact h n hn

/-- Equivalence between `IsWilfEquivalentFinset {σ} {τ}` and single-pattern
`IsWilfEquivalent σ τ`. -/
theorem isWilfEquivalentFinset_singleton_iff (σ τ : PatternPerm) :
    IsWilfEquivalentFinset {σ} {τ} ↔ IsWilfEquivalent σ τ := by
  rw [IsWilfEquivalentFinset, isWilfEquivalent_def]
  refine ⟨fun h n ↦ ?_, fun h n hn ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : (Finset.univ.filter fun ω : Equiv.Perm (Fin 0) ↦ ω.AvoidsPattern σ) =
          Finset.univ := Finset.filter_true_of_mem fun ω _ ↦ ω.avoidsPattern_zero σ
      have h2 : (Finset.univ.filter fun ω : Equiv.Perm (Fin 0) ↦ ω.AvoidsPattern τ) =
          Finset.univ := Finset.filter_true_of_mem fun ω _ ↦ ω.avoidsPattern_zero τ
      rw [h1, h2]
    · have hc := h n hn
      rwa [avoidsFinsetOfSize_singleton, avoidsFinsetOfSize_singleton,
        card_avoidsOfSize_eq_card_filter hn, card_avoidsOfSize_eq_card_filter hn] at hc
  · rw [avoidsFinsetOfSize_singleton, avoidsFinsetOfSize_singleton,
      card_avoidsOfSize_eq_card_filter hn, card_avoidsOfSize_eq_card_filter hn]
    exact h n

@[refl]
theorem IsWilfEquivalentPOP.refl (P : PartiallyOrderedPattern) : IsWilfEquivalentPOP P P :=
  fun _ _ ↦ rfl

@[symm]
theorem IsWilfEquivalentPOP.symm {P₁ P₂ : PartiallyOrderedPattern}
    (h : IsWilfEquivalentPOP P₁ P₂) : IsWilfEquivalentPOP P₂ P₁ :=
  fun n hn ↦ (h n hn).symm

@[trans]
theorem IsWilfEquivalentPOP.trans {P₁ P₂ P₃ : PartiallyOrderedPattern}
    (h1 : IsWilfEquivalentPOP P₁ P₂) (h2 : IsWilfEquivalentPOP P₂ P₃) :
    IsWilfEquivalentPOP P₁ P₃ :=
  fun n hn ↦ (h1 n hn).trans (h2 n hn)

@[refl]
theorem IsWilfEquivalentFinset.refl (B : Finset PatternPerm) : IsWilfEquivalentFinset B B :=
  fun _ _ ↦ rfl

@[symm]
theorem IsWilfEquivalentFinset.symm {B₁ B₂ : Finset PatternPerm}
    (h : IsWilfEquivalentFinset B₁ B₂) : IsWilfEquivalentFinset B₂ B₁ :=
  fun n hn ↦ (h n hn).symm

@[trans]
theorem IsWilfEquivalentFinset.trans {B₁ B₂ B₃ : Finset PatternPerm}
    (h1 : IsWilfEquivalentFinset B₁ B₂) (h2 : IsWilfEquivalentFinset B₂ B₃) :
    IsWilfEquivalentFinset B₁ B₃ :=
  fun n hn ↦ (h1 n hn).trans (h2 n hn)

theorem IsWilfEquivalentPOPFinset.trans_finset {P : PartiallyOrderedPattern}
    {B₁ B₂ : Finset PatternPerm} (h1 : IsWilfEquivalentPOPFinset P B₁)
    (h2 : IsWilfEquivalentFinset B₁ B₂) : IsWilfEquivalentPOPFinset P B₂ :=
  fun n hn ↦ (h1 n hn).trans (h2 n hn)

theorem IsWilfEquivalentPOP.trans_finset {P₁ P₂ : PartiallyOrderedPattern}
    {B : Finset PatternPerm} (h1 : IsWilfEquivalentPOP P₁ P₂)
    (h2 : IsWilfEquivalentPOPFinset P₂ B) : IsWilfEquivalentPOPFinset P₁ B :=
  fun n hn ↦ (h1 n hn).trans (h2 n hn)

/-- A family of bijections between `avoidsPOPOfSize n P₁` and `avoidsPOPOfSize n P₂` for all
`n ≥ 1` establishes `IsWilfEquivalentPOP P₁ P₂`. -/
theorem isWilfEquivalentPOP_of_equiv {P₁ P₂ : PartiallyOrderedPattern}
    (e : ∀ n : ℕ, 1 ≤ n → avoidsPOPOfSize n P₁ ≃ avoidsPOPOfSize n P₂) :
    IsWilfEquivalentPOP P₁ P₂ :=
  fun n hn ↦ by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (e n hn)

/-- A family of bijections between `avoidsFinsetOfSize n B₁` and `avoidsFinsetOfSize n B₂` for all
`n ≥ 1` establishes `IsWilfEquivalentFinset B₁ B₂`. -/
theorem isWilfEquivalentFinset_of_equiv {B₁ B₂ : Finset PatternPerm}
    (e : ∀ n : ℕ, 1 ≤ n → avoidsFinsetOfSize n B₁ ≃ avoidsFinsetOfSize n B₂) :
    IsWilfEquivalentFinset B₁ B₂ :=
  fun n hn ↦ by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (e n hn)

/-- A family of bijections between `avoidsPOPOfSize n P` and `avoidsFinsetOfSize n B` for all
`n ≥ 1` establishes `IsWilfEquivalentPOPFinset P B`. -/
theorem isWilfEquivalentPOPFinset_of_equiv {P : PartiallyOrderedPattern}
    {B : Finset PatternPerm}
    (e : ∀ n : ℕ, 1 ≤ n → avoidsPOPOfSize n P ≃ avoidsFinsetOfSize n B) :
    IsWilfEquivalentPOPFinset P B :=
  fun n hn ↦ by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (e n hn)

/-! ### Linear extensions, classical pattern embedding, and downward closure -/

namespace PartiallyOrderedPattern

/-- The finset of linear extensions of a partially ordered pattern `P`: classical patterns `σ` of
size `P.size` such that `P.lt i j` implies `σ.perm i < σ.perm j`. -/
@[expose]
def linearExtensions (P : PartiallyOrderedPattern) : Finset PatternPerm :=
  (permsOfSize P.size).filter fun σ ↦
    if hsz : σ.size = P.size then
      ∀ i j : Fin P.size, P.lt i j → σ.perm (i.cast hsz.symm) < σ.perm (j.cast hsz.symm)
    else False

theorem linearExtensions_def (P : PartiallyOrderedPattern) :
    P.linearExtensions =
      (permsOfSize P.size).filter fun σ ↦
        if hsz : σ.size = P.size then
          ∀ i j : Fin P.size, P.lt i j → σ.perm (i.cast hsz.symm) < σ.perm (j.cast hsz.symm)
        else False := by rfl

@[simp, grind =]
theorem mem_linearExtensions {P : PartiallyOrderedPattern} {σ : PatternPerm} :
    σ ∈ P.linearExtensions ↔
      ∃ hsz : σ.size = P.size,
        ∀ i j : Fin P.size, P.lt i j → σ.perm (i.cast hsz.symm) < σ.perm (j.cast hsz.symm) := by
  simp only [linearExtensions, Finset.mem_filter, mem_permsOfSize]
  refine ⟨fun ⟨hsz, h⟩ ↦ ⟨hsz, ?_⟩, fun ⟨hsz, h⟩ ↦ ⟨hsz, ?_⟩⟩
  · split_ifs at h
    exact h
  · split_ifs
    exact h

theorem ofPerm_mem_linearExtensions {P : PartiallyOrderedPattern}
    {ω : Equiv.Perm (Fin P.size)} :
    ofPerm P.size_pos ω ∈ P.linearExtensions ↔
      ∀ i j : Fin P.size, P.lt i j → ω i < ω j :=
  ⟨fun h i j hij ↦ (mem_linearExtensions.mp h).2 i j hij, fun h ↦ mem_linearExtensions.mpr ⟨rfl, h⟩⟩

theorem linearExtensions_subset_permsOfSize (P : PartiallyOrderedPattern) :
    P.linearExtensions ⊆ permsOfSize P.size :=
  Finset.filter_subset _ _

theorem size_eq_of_mem_linearExtensions {P : PartiallyOrderedPattern} {σ : PatternPerm}
    (h : σ ∈ P.linearExtensions) : σ.size = P.size :=
  (mem_linearExtensions.mp h).1

private lemma exists_perm_linear_extension :
    ∀ (m : ℕ) (r : Fin (m + 1) → Fin (m + 1) → Prop) [Std.Irrefl r] [IsTrans (Fin (m + 1)) r],
      ∃ ω : Equiv.Perm (Fin (m + 1)), ∀ i j : Fin (m + 1), r i j → ω i < ω j
  | 0, r, hirr, _ =>
    ⟨1, fun i j hij ↦ by
      have hji : j = i := Fin.ext (by omega)
      exact False.elim (hirr.irrefl i (hji ▸ hij))⟩
  | m + 1, r, hirr, htr => by
    have hwf : WellFounded r := @Finite.wellFounded_of_trans_of_irrefl _ _ r htr hirr
    have hne : (Set.univ : Set (Fin (m + 2))).Nonempty := ⟨0, Set.mem_univ 0⟩
    let m₀ : Fin (m + 2) := hwf.min Set.univ hne
    have hm₀ : ∀ x : Fin (m + 2), ¬ r x m₀ := fun x ↦ hwf.not_lt_min Set.univ (Set.mem_univ x)
    let r' : Fin (m + 1) → Fin (m + 1) → Prop := fun a b ↦ r (m₀.succAbove a) (m₀.succAbove b)
    have hirr' : Std.Irrefl r' := ⟨fun a ha ↦ hirr.irrefl (m₀.succAbove a) ha⟩
    have htr' : IsTrans (Fin (m + 1)) r' := ⟨fun _ _ _ h1 h2 ↦ htr.trans _ _ _ h1 h2⟩
    obtain ⟨ω₀, hω₀⟩ := @exists_perm_linear_extension m r' hirr' htr'
    let g : Fin (m + 2) → Fin (m + 2) :=
      Fin.cases m₀ (fun y : Fin (m + 1) ↦ m₀.succAbove (ω₀.symm y))
    have hg_inj : Function.Injective g := by
      intro x y hxy
      rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y', rfl⟩
      · rfl
      · simp only [g, Fin.cases_zero, Fin.cases_succ] at hxy
        exact False.elim ((Fin.succAbove_ne m₀ (ω₀.symm y')).symm hxy)
      · simp only [g, Fin.cases_zero, Fin.cases_succ] at hxy
        exact False.elim (Fin.succAbove_ne m₀ (ω₀.symm x') hxy)
      · simp only [g, Fin.cases_succ] at hxy
        exact congrArg Fin.succ (ω₀.symm.injective (Fin.succAbove_right_injective hxy))
    let e : Equiv.Perm (Fin (m + 2)) :=
      (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)).symm
    have he_apply : ∀ x : Fin (m + 2), e (g x) = x := fun x ↦
      (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)).symm_apply_apply x
    have he_m₀ : e m₀ = 0 := he_apply 0
    have he_succAbove : ∀ a : Fin (m + 1), e (m₀.succAbove a) = (ω₀ a).succ := fun a ↦ by
      have hga : g (ω₀ a).succ = m₀.succAbove a := by simp [g]
      rw [← hga, he_apply]
    refine ⟨e, fun i j hij ↦ ?_⟩
    have hj_ne : j ≠ m₀ := fun hjeq ↦ hm₀ i (hjeq ▸ hij)
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hj_ne
    rw [he_succAbove b]
    by_cases hi : i = m₀
    · rw [hi, he_m₀]
      exact Fin.succ_pos (ω₀ b)
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [he_succAbove a, Fin.succ_lt_succ_iff]
      exact hω₀ a b hij

/-- Every partially ordered pattern admits at least one linear extension. -/
theorem linearExtensions_nonempty (P : PartiallyOrderedPattern) :
    P.linearExtensions.Nonempty := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero P.size_pos.ne'
  cases P with
  | mk sz hsz lt dec irr tr =>
    dsimp at hm
    subst hm
    obtain ⟨ω, hω⟩ := @exists_perm_linear_extension m lt irr tr
    refine ⟨ofPerm hsz ω, ?_⟩
    exact (ofPerm_mem_linearExtensions (P := ⟨m + 1, hsz, lt, dec, irr, tr⟩)).mpr hω

/-- Every partially ordered pattern has a positive number of linear extensions. -/
theorem card_linearExtensions_pos (P : PartiallyOrderedPattern) :
    0 < P.linearExtensions.card :=
  Finset.card_pos.mpr P.linearExtensions_nonempty

end PartiallyOrderedPattern

/-- A permutation `π` contains a partially ordered pattern `P` if and only if `π` contains at least
one linear extension `σ ∈ P.linearExtensions`. -/
theorem containsPOP_iff_exists_linearExtensions (π : PatternPerm)
    (P : PartiallyOrderedPattern) :
    π.ContainsPOP P ↔ ∃ σ ∈ P.linearExtensions, σ ≤ π := by
  constructor
  · rintro ⟨f, hf⟩
    let σ : PatternPerm :=
      ofTuple P.size_pos (fun i : Fin P.size ↦ π.perm (f i)) (π.perm.injective.comp f.injective)
    have hiso :=
      isOrderIsomorphic_ofTuple P.size_pos (fun i : Fin P.size ↦ π.perm (f i))
        (π.perm.injective.comp f.injective)
    have hmem : σ ∈ P.linearExtensions :=
      PartiallyOrderedPattern.mem_linearExtensions.mpr
        ⟨rfl, fun i j hij ↦ (hiso i j).mpr (hf i j hij)⟩
    have hle : σ ≤ π := ⟨⟨f, hiso.symm⟩⟩
    exact ⟨σ, hmem, hle⟩
  · rintro ⟨σ, hσ, ⟨g⟩⟩
    obtain ⟨hsz, hlt⟩ := PartiallyOrderedPattern.mem_linearExtensions.mp hσ
    refine ⟨(Fin.castOrderIso hsz.symm).toOrderEmbedding.trans g.toOrderEmbedding, fun i j hij ↦ ?_⟩
    exact (g.perm_apply_lt_iff (i.cast hsz.symm) (j.cast hsz.symm)).mpr (hlt i j hij)

/-- A permutation `π` avoids a partially ordered pattern `P` if and only if `π` avoids the finite
basis `P.linearExtensions`. -/
theorem avoidsPOP_iff_avoidsFinset_linearExtensions (π : PatternPerm)
    (P : PartiallyOrderedPattern) :
    π.AvoidsPOP P ↔ π.AvoidsFinset P.linearExtensions := by
  simp [avoidsPOP_iff, containsPOP_iff_exists_linearExtensions, avoidsFinset_iff]

/-- Fixed-size POP avoidance coincides with fixed-size avoidance of `P.linearExtensions`. -/
theorem avoidsPOPOfSize_eq_avoidsFinsetOfSize_linearExtensions (n : ℕ)
    (P : PartiallyOrderedPattern) :
    avoidsPOPOfSize n P = avoidsFinsetOfSize n P.linearExtensions :=
  Finset.filter_congr fun π _ ↦ avoidsPOP_iff_avoidsFinset_linearExtensions π P

/-- Every partially ordered pattern `P` is Wilf-equivalent to its basis `P.linearExtensions`. -/
theorem isWilfEquivalentPOPFinset_linearExtensions (P : PartiallyOrderedPattern) :
    IsWilfEquivalentPOPFinset P P.linearExtensions :=
  fun n _ ↦ by rw [avoidsPOPOfSize_eq_avoidsFinsetOfSize_linearExtensions]

/-- At `n = P.size`, the `P`-avoiding permutations are precisely the complement of
`P.linearExtensions` inside `permsOfSize P.size`. -/
theorem avoidsPOPOfSize_self_eq_sdiff (P : PartiallyOrderedPattern) :
    avoidsPOPOfSize P.size P = permsOfSize P.size \ P.linearExtensions := by
  ext π
  simp only [mem_avoidsPOPOfSize, avoidsPOP_iff, containsPOP_iff_exists_linearExtensions,
    Finset.mem_sdiff, mem_permsOfSize]
  refine ⟨fun ⟨hsz, hnot⟩ ↦ ⟨hsz, fun hmem ↦ hnot ⟨π, hmem, le_rfl⟩⟩, fun ⟨hsz, hnot⟩ ↦ ⟨hsz, ?_⟩⟩
  rintro ⟨σ, hσ, hle⟩
  have heq : σ = π :=
    eq_of_le_of_size_le hle (by rw [hsz, P.size_eq_of_mem_linearExtensions hσ])
  exact hnot (heq ▸ hσ)

/-- At `n = P.size`, the number of `P`-avoiding permutations equals
`P.size.factorial - P.linearExtensions.card`. -/
theorem card_avoidsPOPOfSize_of_eq (P : PartiallyOrderedPattern) :
    (avoidsPOPOfSize P.size P).card = P.size.factorial - P.linearExtensions.card := by
  rw [avoidsPOPOfSize_self_eq_sdiff,
    Finset.card_sdiff_of_subset P.linearExtensions_subset_permsOfSize,
    card_permsOfSize]
  simp [P.size_pos]

/-- Embed a classical permutation pattern `σ` as the total-order partially ordered pattern whose
strict relation is `σ.perm i < σ.perm j`. -/
@[expose]
def toPOP (σ : PatternPerm) : PartiallyOrderedPattern where
  size := σ.size
  size_pos := σ.size_pos
  lt i j := σ.perm i < σ.perm j
  irrefl := ⟨fun i ↦ lt_irrefl (σ.perm i)⟩
  trans := ⟨fun _ _ _ ↦ lt_trans⟩

@[simp, grind =]
theorem size_toPOP (σ : PatternPerm) : σ.toPOP.size = σ.size := by rfl

@[simp, grind =]
theorem lt_toPOP_iff (σ : PatternPerm) (i j : Fin σ.size) :
    σ.toPOP.lt i j ↔ σ.perm i < σ.perm j := by rfl

/-- The linear extensions of `σ.toPOP` consist solely of `σ`. -/
@[simp, grind =]
theorem linearExtensions_toPOP (σ : PatternPerm) : σ.toPOP.linearExtensions = {σ} := by
  ext τ
  simp only [PartiallyOrderedPattern.mem_linearExtensions, size_toPOP, Finset.mem_singleton]
  refine ⟨fun ⟨hsz, hlt⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨rfl, fun _ _ h ↦ h⟩⟩
  cases σ with
  | mk m hm p =>
    cases τ with
    | mk m' hm' q =>
      dsimp at hsz hlt
      subst hsz
      have hiso : IsOrderIsomorphic q p := fun i j ↦ by
        refine ⟨fun hqij ↦ ?_, fun hpij ↦ hlt i j hpij⟩
        rcases lt_trichotomy (p i) (p j) with hp | hp | hp
        · exact hp
        · exact absurd (p.injective hp) fun hij ↦ lt_irrefl (q i) (hij ▸ hqij)
        · exact absurd (hlt j i hp) (not_lt_of_gt hqij)
      exact congrArg (ofPerm hm) (IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm hiso)

/-- Containing `σ.toPOP` as a POP is equivalent to classical pattern containment `σ ≤ π`. -/
@[simp, grind =]
theorem containsPOP_toPOP_iff (π σ : PatternPerm) : π.ContainsPOP σ.toPOP ↔ σ ≤ π := by
  rw [containsPOP_iff_exists_linearExtensions, linearExtensions_toPOP]
  simp

/-- Avoiding `σ.toPOP` as a POP is equivalent to classical pattern avoidance `π.Avoids σ`. -/
theorem avoidsPOP_toPOP_iff (π σ : PatternPerm) : π.AvoidsPOP σ.toPOP ↔ π.Avoids σ := by
  rw [avoidsPOP_iff, containsPOP_toPOP_iff, avoids_iff]

@[simp, grind =]
theorem avoidsPOPOfSize_toPOP (n : ℕ) (σ : PatternPerm) :
    avoidsPOPOfSize n σ.toPOP = avoidsOfSize n σ := by
  rw [avoidsPOPOfSize_eq_avoidsFinsetOfSize_linearExtensions, linearExtensions_toPOP,
    avoidsFinsetOfSize_singleton]

/-- Equivalence between `IsWilfEquivalentPOP σ.toPOP τ.toPOP` and `IsWilfEquivalent σ τ`. -/
theorem isWilfEquivalentPOP_toPOP_iff (σ τ : PatternPerm) :
    IsWilfEquivalentPOP σ.toPOP τ.toPOP ↔ IsWilfEquivalent σ τ := by
  rw [← isWilfEquivalentFinset_singleton_iff]
  simp only [IsWilfEquivalentPOP, IsWilfEquivalentFinset, avoidsPOPOfSize_toPOP,
    avoidsFinsetOfSize_singleton]

/-- POP containment is upward closed in the host permutation `π`. -/
theorem ContainsPOP.mono_left {τ π : PatternPerm} {P : PartiallyOrderedPattern}
    (hle : τ ≤ π) (h : τ.ContainsPOP P) : π.ContainsPOP P := by
  rw [containsPOP_iff_exists_linearExtensions] at h ⊢
  rcases h with ⟨σ, hσ, hστ⟩
  exact ⟨σ, hσ, hστ.trans hle⟩

/-- POP avoidance is downward closed in the host permutation `π`. -/
theorem AvoidsPOP.anti_left {τ π : PatternPerm} {P : PartiallyOrderedPattern}
    (hle : τ ≤ π) (h : π.AvoidsPOP P) : τ.AvoidsPOP P :=
  fun hc ↦ h (hc.mono_left hle)

/-- Containing a POP `P` forces `P.size ≤ π.size`. -/
theorem size_le_of_containsPOP {π : PatternPerm} {P : PartiallyOrderedPattern}
    (h : π.ContainsPOP P) : P.size ≤ π.size :=
  Equiv.Perm.size_le_of_containsPOP h

/-- Every permutation `π` of size strictly less than `P.size` does not contain `P`. -/
theorem not_containsPOP_of_size_lt {π : PatternPerm} {P : PartiallyOrderedPattern}
    (h : π.size < P.size) : ¬ π.ContainsPOP P :=
  Equiv.Perm.not_containsPOP_of_lt π.perm h

/-- Every permutation `π` of size strictly less than `P.size` avoids `P`. -/
theorem avoidsPOP_of_size_lt {π : PatternPerm} {P : PartiallyOrderedPattern}
    (h : π.size < P.size) : π.AvoidsPOP P :=
  not_containsPOP_of_size_lt h

/-- For `n < P.size`, every permutation of size `n` avoids `P`. -/
theorem avoidsPOPOfSize_eq_permsOfSize_of_lt {n : ℕ} {P : PartiallyOrderedPattern}
    (h : n < P.size) : avoidsPOPOfSize n P = permsOfSize n :=
  Finset.filter_true_of_mem fun _ hπ ↦
    avoidsPOP_of_size_lt ((mem_permsOfSize.mp hπ).trans_lt h)

/-- For `1 ≤ n < P.size`, `(avoidsPOPOfSize n P).card = n.factorial`. -/
theorem card_avoidsPOPOfSize_of_lt {n : ℕ} {P : PartiallyOrderedPattern}
    (hn : 1 ≤ n) (h : n < P.size) : (avoidsPOPOfSize n P).card = n.factorial := by
  have hn0 : 0 < n := hn
  rw [avoidsPOPOfSize_eq_permsOfSize_of_lt h, card_permsOfSize]
  simp [hn0]

/-- If `π.size < σ.size` for every `σ ∈ B`, then `π` avoids `B`. -/
theorem avoidsFinset_of_size_lt {π : PatternPerm} {B : Finset PatternPerm}
    (h : ∀ σ ∈ B, π.size < σ.size) : π.AvoidsFinset B :=
  fun σ hσ hc ↦ not_le_of_gt (h σ hσ) (size_le_of_le hc)

/-- If `n < σ.size` for every `σ ∈ B`, then `avoidsFinsetOfSize n B = permsOfSize n`. -/
theorem avoidsFinsetOfSize_eq_permsOfSize_of_lt {n : ℕ} {B : Finset PatternPerm}
    (h : ∀ σ ∈ B, n < σ.size) : avoidsFinsetOfSize n B = permsOfSize n :=
  Finset.filter_true_of_mem fun _ hπ ↦
    avoidsFinset_of_size_lt fun σ hσ ↦ (mem_permsOfSize.mp hπ).trans_lt (h σ hσ)

/-- If `1 ≤ n` and `n < σ.size` for every `σ ∈ B`, then `(avoidsFinsetOfSize n B).card =
n.factorial`. -/
theorem card_avoidsFinsetOfSize_of_lt {n : ℕ} {B : Finset PatternPerm}
    (hn : 1 ≤ n) (h : ∀ σ ∈ B, n < σ.size) : (avoidsFinsetOfSize n B).card = n.factorial := by
  have hn0 : 0 < n := hn
  rw [avoidsFinsetOfSize_eq_permsOfSize_of_lt h, card_permsOfSize]
  simp [hn0]

/-! ### Direct-sum avoidance closure -/

/-- Cut-inversion criterion for direct-sum POP avoidance: if every nontrivial position cut
`0 < r < P.size` admits `u < r ≤ v` with `P.lt v u`, then `α.directSum β` avoids `P` if and only
if both `α` and `β` avoid `P`. -/
theorem avoidsPOP_directSum_iff_of_cut_inversion {P : PartiallyOrderedPattern}
    (hcut : ∀ r : ℕ, 0 < r → r < P.size →
      ∃ u v : Fin P.size, u.val < r ∧ r ≤ v.val ∧ P.lt v u)
    (α β : PatternPerm) :
    (α.directSum β).AvoidsPOP P ↔ α.AvoidsPOP P ∧ β.AvoidsPOP P := by
  refine ⟨fun h ↦ ⟨h.anti_left (le_directSum_left α β), h.anti_left (le_directSum_right α β)⟩, ?_⟩
  rintro ⟨hα, hβ⟩ ⟨f, hf⟩
  let firstP : Fin P.size := ⟨0, P.size_pos⟩
  let lastP : Fin P.size := ⟨P.size - 1, Nat.sub_lt P.size_pos Nat.one_pos⟩
  have hfirstP_val : firstP.val = 0 := rfl
  have hlastP_val : lastP.val = P.size - 1 := rfl
  by_cases hlast : (f lastP).val < α.size
  · have hall : ∀ i : Fin P.size, (f i).val < α.size := fun i ↦
      lt_of_le_of_lt
        (f.monotone (show i ≤ lastP from Fin.le_def.mpr (by have := i.isLt; omega))) hlast
    let fα : Fin P.size ↪o Fin α.size :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val, hall i⟩)
        fun _ _ hij ↦ Fin.lt_def.mpr (Fin.lt_def.mp (f.strictMono hij))
    refine hα ⟨fα, fun i j hij ↦ ?_⟩
    have hval := Fin.lt_def.mp (hf i j hij)
    rw [val_perm_directSum, val_perm_directSum] at hval
    simp only [hall i, hall j, ↓reduceDIte] at hval
    exact Fin.lt_def.mpr hval
  · by_cases hfirst : α.size ≤ (f firstP).val
    · have hall : ∀ i : Fin P.size, α.size ≤ (f i).val := fun i ↦
        hfirst.trans
          (f.monotone (show firstP ≤ i from Fin.le_def.mpr (by rw [hfirstP_val]; omega)))
      have hsub_lt : ∀ i : Fin P.size, (f i).val - α.size < β.size := fun i ↦ by
        have hi := (f i).isLt
        simp only [size_directSum] at hi
        have := hall i
        omega
      let fβ : Fin P.size ↪o Fin β.size :=
        OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val - α.size, hsub_lt i⟩)
          fun x y hxy ↦ by
            have hlt := Fin.lt_def.mp (f.strictMono hxy)
            have hx := hall x
            exact Fin.lt_def.mpr (by dsimp; omega)
      refine hβ ⟨fβ, fun i j hij ↦ ?_⟩
      have hval := Fin.lt_def.mp (hf i j hij)
      have hni : ¬ (f i).val < α.size := not_lt.mpr (hall i)
      have hnj : ¬ (f j).val < α.size := not_lt.mpr (hall j)
      rw [val_perm_directSum, val_perm_directSum] at hval
      simp only [hni, hnj, ↓reduceDIte] at hval
      exact Fin.lt_def.mpr (Nat.lt_of_add_lt_add_left hval)
    · push Not at hlast hfirst
      let S : Finset (Fin P.size) := Finset.univ.filter fun i : Fin P.size ↦ α.size ≤ (f i).val
      have hS_ne : S.Nonempty := ⟨lastP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩⟩
      let r₀ : Fin P.size := S.min' hS_ne
      have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hS_ne
      have hr₀_ge : α.size ≤ (f r₀).val := (Finset.mem_filter.mp hr₀_mem).2
      have hr₀_pos : 0 < r₀.val := by
        by_contra h0
        have heq : r₀ = firstP := Fin.ext (by rw [hfirstP_val]; omega)
        exact not_lt_of_ge (heq ▸ hr₀_ge) hfirst
      obtain ⟨u, v, hu, hv, hpvu⟩ := hcut r₀.val hr₀_pos r₀.isLt
      have hu_lt : (f u).val < α.size := by
        by_contra hge
        have hu_mem : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
        exact not_le_of_gt hu (Fin.le_def.mp (Finset.min'_le S u hu_mem))
      have hv_ge : α.size ≤ (f v).val :=
        hr₀_ge.trans (f.monotone (Fin.le_def.mpr hv))
      have hnv : ¬ (f v).val < α.size := not_lt.mpr hv_ge
      have hval := Fin.lt_def.mp (hf v u hpvu)
      rw [val_perm_directSum, val_perm_directSum] at hval
      simp only [hnv, hu_lt, ↓reduceDIte] at hval
      have hperm_u : (α.perm ⟨(f u).val, hu_lt⟩).val < α.size := (α.perm ⟨(f u).val, hu_lt⟩).isLt
      omega

/-- Specialization of direct-sum POP avoidance closure: if the last position of `P` is strictly
less than the first position under `P.lt` (`P.lt (P.size - 1) 0`), then `α.directSum β` avoids `P`
if and only if both `α` and `β` avoid `P`. -/
theorem avoidsPOP_directSum_iff_of_last_lt_first {P : PartiallyOrderedPattern}
    (hlt : P.lt ⟨P.size - 1, Nat.sub_lt P.size_pos Nat.one_pos⟩ ⟨0, P.size_pos⟩)
    (α β : PatternPerm) :
    (α.directSum β).AvoidsPOP P ↔ α.AvoidsPOP P ∧ β.AvoidsPOP P :=
  avoidsPOP_directSum_iff_of_cut_inversion
    (fun _ hr0 hrlt ↦
      ⟨⟨0, P.size_pos⟩, ⟨P.size - 1, Nat.sub_lt P.size_pos Nat.one_pos⟩,
        hr0, Nat.le_sub_one_of_lt hrlt, hlt⟩)
    α β

/-- Classical single-pattern direct-sum avoidance closure under cut inversions. -/
theorem avoids_directSum_iff_of_cut_inversion {σ : PatternPerm}
    (hcut : ∀ r : ℕ, 0 < r → r < σ.size →
      ∃ u v : Fin σ.size, u.val < r ∧ r ≤ v.val ∧ σ.perm v < σ.perm u)
    (α β : PatternPerm) :
    (α.directSum β).Avoids σ ↔ α.Avoids σ ∧ β.Avoids σ := by
  rw [← avoidsPOP_toPOP_iff, ← avoidsPOP_toPOP_iff, ← avoidsPOP_toPOP_iff]
  exact avoidsPOP_directSum_iff_of_cut_inversion hcut α β

/-- Finite-basis direct-sum avoidance closure: if every `σ ∈ B` has a cut inversion across every
cut `0 < r < σ.size`, then `α.directSum β` avoids `B` if and only if both `α` and `β` avoid `B`. -/
theorem avoidsFinset_directSum_iff {B : Finset PatternPerm}
    (hcut : ∀ σ ∈ B, ∀ r : ℕ, 0 < r → r < σ.size →
      ∃ u v : Fin σ.size, u.val < r ∧ r ≤ v.val ∧ σ.perm v < σ.perm u)
    (α β : PatternPerm) :
    (α.directSum β).AvoidsFinset B ↔ α.AvoidsFinset B ∧ β.AvoidsFinset B := by
  simp only [avoidsFinset_iff]
  refine ⟨fun h ↦ ⟨fun σ hσ ↦ ((avoids_directSum_iff_of_cut_inversion (hcut σ hσ) α β).mp
      (h σ hσ)).1,
    fun σ hσ ↦ ((avoids_directSum_iff_of_cut_inversion (hcut σ hσ) α β).mp (h σ hσ)).2⟩,
    fun ⟨hα, hβ⟩ σ hσ ↦
      (avoids_directSum_iff_of_cut_inversion (hcut σ hσ) α β).mpr ⟨hα σ hσ, hβ σ hσ⟩⟩

/-! ### Concrete non-vacuity witnesses -/

/-- Concrete size-4 partially ordered pattern `E` with sole strict relation `2 ≺ 0` (requiring the
first entry of an occurrence to exceed the third entry). -/
@[expose]
def popFourFirstGtThird : PartiallyOrderedPattern where
  size := 4
  size_pos := by decide
  lt i j := i = 2 ∧ j = 0
  irrefl := ⟨by simp⟩
  trans := ⟨by rintro _ _ _ ⟨_, rfl⟩ ⟨h, _⟩; simp at h⟩

@[simp, grind =]
theorem size_popFourFirstGtThird : popFourFirstGtThird.size = 4 := by rfl

@[simp, grind =]
theorem lt_popFourFirstGtThird_iff (i j : Fin 4) :
    popFourFirstGtThird.lt i j ↔ i = 2 ∧ j = 0 := by rfl

/-- `popFourFirstGtThird` has exactly `12` linear extensions in `S_4`. -/
theorem card_linearExtensions_popFourFirstGtThird :
    popFourFirstGtThird.linearExtensions.card = 12 := by decide

/-- Exactly `12` permutations in `S_4` avoid `popFourFirstGtThird`. -/
theorem card_avoidsPOPOfSize_four_popFourFirstGtThird :
    (avoidsPOPOfSize 4 popFourFirstGtThird).card = 12 := by
  have h := card_avoidsPOPOfSize_of_eq popFourFirstGtThird
  rw [size_popFourFirstGtThird, card_linearExtensions_popFourFirstGtThird] at h
  exact h.trans (by decide)

/-- Concrete avoidance witness: `1324` avoids `popFourFirstGtThird`. -/
theorem avoidsPOP_popFourFirstGtThird_ofList_1324 :
    (ofList [1, 3, 2, 4] (by decide) (by decide) (by decide)).AvoidsPOP popFourFirstGtThird := by
  decide

/-- Concrete containment witness: `3472615` contains `popFourFirstGtThird`. -/
theorem containsPOP_popFourFirstGtThird_ofList_3472615 :
    (ofList [3, 4, 7, 2, 6, 1, 5] (by decide) (by decide) (by decide)).ContainsPOP
      popFourFirstGtThird := by
  decide

/-- Concrete size-3 strictly partial POP `T` with sole strict relation `2 ≺ 0`, satisfying
`T.size - 1 ≺ 0` for direct-sum closure. -/
@[expose]
def popThreeLastLtFirst : PartiallyOrderedPattern where
  size := 3
  size_pos := by decide
  lt i j := i = 2 ∧ j = 0
  irrefl := ⟨by simp⟩
  trans := ⟨by rintro _ _ _ ⟨_, rfl⟩ ⟨h, _⟩; simp at h⟩

/-- Direct-sum closure witness on the strictly partial POP `popThreeLastLtFirst`. -/
theorem popThreeLastLtFirst_witness :
    popThreeLastLtFirst.linearExtensions.card = 3 ∧
      (perm12.directSum perm12).AvoidsPOP popThreeLastLtFirst ∧
      perm321.ContainsPOP popThreeLastLtFirst := by
  refine ⟨by decide, ?_, by decide⟩
  rw [avoidsPOP_directSum_iff_of_last_lt_first (by decide)]
  exact ⟨avoidsPOP_of_size_lt (by decide), avoidsPOP_of_size_lt (by decide)⟩

end PatternPerm
