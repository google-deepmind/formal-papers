module

public import PaperLib.Order.Pseudocomplemented.PPMorphism
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Fintype.Pi

/-!
# Combinatorial Dual Poset of Finitely Generated Free Distributive $p$-Algebras

The finite combinatorial dual poset `ComplPseudocomplementedLattice.FreePAlgebraPoset m k`
representing the prime filter spectrum $\delta(\mathbf{F}_m(k))$ of the $k$-generated free algebra
in the $m$-th Lee variety $\mathsf{Pa}_m$, together with the combinatorial properties of
Kowalski–Słomczyńska (2025), Lemma 2.5:

1. **Poset Carrier (`ComplPseudocomplementedLattice.FreePAlgebraPoset m k`)**:
   Pairs `(vals, gens)` where `vals : Finset (Fin k → Bool)` is a nonempty set of Boolean valuations
   of cardinality at most `max m 1` and `gens : Finset (Fin k)` is a subset of generators forced
   true on every valuation in `vals` (all such generators when `m = 0`), ordered by reverse
   inclusion on `vals` and inclusion on `gens`.
2. **Maximal Elements and Maximal Majorants
   (`ComplPseudocomplementedLattice.FreePAlgebraPoset.ofVal`)**:
   Characterization of maximality (`ComplPseudocomplementedLattice.FreePAlgebraPoset.isMax_iff`),
   computation of `Order.maxFinset` and `Order.maxAboveFinset`
   (`ComplPseudocomplementedLattice.FreePAlgebraPoset.card_maxFinset`,
   `ComplPseudocomplementedLattice.FreePAlgebraPoset.card_maxAboveFinset`), and explicit
   order-antichain equivalence at `m = 0`
   (`ComplPseudocomplementedLattice.FreePAlgebraPoset.card_freePAlgebraPoset_zero`).
3. **Kowalski–Słomczyńska Lemma 2.5**:
   Size bounds `1 ≤ (Order.maxAboveFinset p).card ≤ max m 1` and
   `(Order.maxAboveFinset p).card ≤ 2 ^ k`
   (`ComplPseudocomplementedLattice.FreePAlgebraPoset.one_le_card_maxAboveFinset`,
   `ComplPseudocomplementedLattice.FreePAlgebraPoset.card_maxAboveFinset_le_max`,
   `ComplPseudocomplementedLattice.FreePAlgebraPoset.card_maxAboveFinset_le_pow`), collapse to `1`
   for `m ≤ 1`
   (`ComplPseudocomplementedLattice.FreePAlgebraPoset.card_maxAboveFinset_eq_one_of_le_one`),
   and realization of every nonempty subset of maximal elements of cardinality at most `m` (for
   `m ≥ 1`) as `Order.maxAboveFinset z`
   (`ComplPseudocomplementedLattice.FreePAlgebraPoset.exists_maxAboveFinset_eq`,
   `ComplPseudocomplementedLattice.FreePAlgebraPoset.exists_maxAbove_eq_pair`).

## Main declarations

- `ComplPseudocomplementedLattice.FreePAlgebraPoset`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.ext`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.instDecidableEq`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.instLE`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.le_iff`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.instDecidableLE`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.instPartialOrder`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.instFintype`
- `ComplPseudocomplementedLattice.FreePAlgebraPoset.ofVal`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.ofVal_injective`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.le_ofVal_iff`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.ofVal_le_iff`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.isMax_iff`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.maxFinset_eq_image`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.card_maxFinset`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.maxAbove_eq_image`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.maxAboveFinset_eq_image`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.card_maxAboveFinset`
- `ComplPseudocomplementedLattice.FreePAlgebraPoset.one_le_card_maxAboveFinset`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.card_maxAboveFinset_le_max`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.card_maxAboveFinset_le`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.card_maxAboveFinset_eq_one_of_le_one`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.card_maxAboveFinset_le_pow`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.ofVals`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.exists_maxAboveFinset_eq`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.exists_maxAbove_eq`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.exists_maxAboveFinset_eq_of_le_max`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.exists_maxAbove_eq_pair`

## References

* Zalán Gyenis, *Two questions of Kowalski-Słomczyńska*, arXiv:2607.19414 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace ComplPseudocomplementedLattice

/-- Combinatorial dual poset representing $\delta(\mathbf{F}_m(k))$, the prime filter spectrum of
the $k$-generated free algebra in the $m$-th Lee variety $\mathsf{Pa}_m$. Elements are pairs
`(vals, gens)` where `vals` is a nonempty set of Boolean valuations on `Fin k` of cardinality at
most `max m 1`, and `gens` is a subset of generators evaluating to `true` on all `v ∈ vals` (and
equal to that intersection when `m = 0`). -/
structure FreePAlgebraPoset (m k : ℕ) : Type where
  /-- The nonempty set of Boolean valuations corresponding to maximal elements above this point. -/
  vals : Finset (Fin k → Bool)
  /-- The set of generators belonging to the corresponding prime filter. -/
  gens : Finset (Fin k)
  /-- Every prime filter lies below at least one maximal prime filter. -/
  vals_nonempty : vals.Nonempty
  /-- At most `max m 1` maximal prime filters lie above any prime filter in $\mathbf{F}_m(k)$. -/
  vals_card_le : vals.card ≤ max m 1
  /-- Generators in the prime filter evaluate to `true` on every maximal majorant valuation. -/
  gens_subset : ∀ i ∈ gens, ∀ v ∈ vals, v i = true
  /-- In the Boolean case `m = 0`, `gens` is uniquely determined by the single valuation. -/
  gens_of_zero : m = 0 → ∀ i : Fin k, i ∈ gens ↔ ∀ v ∈ vals, v i = true

namespace FreePAlgebraPoset

/-- Extensionality for `FreePAlgebraPoset m k` by equality of `vals` and `gens`. -/
@[ext]
theorem ext {m k : ℕ} {p q : FreePAlgebraPoset m k}
    (hvals : p.vals = q.vals) (hgens : p.gens = q.gens) : p = q := by
  cases p
  cases q
  simp only at hvals hgens
  subst hvals hgens
  rfl

instance instDecidableEq (m k : ℕ) : DecidableEq (FreePAlgebraPoset m k) :=
  fun p q ↦
    decidable_of_iff (p.vals = q.vals ∧ p.gens = q.gens)
      ⟨fun h ↦ ext h.1 h.2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

instance instInhabited (m k : ℕ) : Inhabited (FreePAlgebraPoset m k) where
  default :=
    { vals := {fun _ ↦ false}
      gens := ∅
      vals_nonempty := Finset.singleton_nonempty _
      vals_card_le := by simp
      gens_subset := fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)
      gens_of_zero := fun _ i ↦ by
        simp only [Finset.notMem_empty, Finset.mem_singleton, forall_eq, Bool.false_eq_true] }

/-- Partial order relation on `FreePAlgebraPoset m k`: reverse inclusion on `vals` and inclusion
on `gens`. -/
@[expose]
def le {m k : ℕ} (p q : FreePAlgebraPoset m k) : Prop :=
  q.vals ⊆ p.vals ∧ p.gens ⊆ q.gens

instance instLE (m k : ℕ) : LE (FreePAlgebraPoset m k) where
  le := le

/-- Definitional expansion of `≤` on `FreePAlgebraPoset m k`. -/
theorem le_def {m k : ℕ} (p q : FreePAlgebraPoset m k) :
    (p ≤ q) = (q.vals ⊆ p.vals ∧ p.gens ⊆ q.gens) :=
  rfl

/-- Order comparison on `FreePAlgebraPoset m k` reduces to `q.vals ⊆ p.vals ∧ p.gens ⊆ q.gens`. -/
theorem le_iff {m k : ℕ} {p q : FreePAlgebraPoset m k} :
    p ≤ q ↔ q.vals ⊆ p.vals ∧ p.gens ⊆ q.gens :=
  Iff.rfl

instance instDecidableLE (m k : ℕ) :
    DecidableRel (· ≤ · : FreePAlgebraPoset m k → FreePAlgebraPoset m k → Prop) :=
  fun p q ↦ inferInstanceAs (Decidable (q.vals ⊆ p.vals ∧ p.gens ⊆ q.gens))

instance instPartialOrder (m k : ℕ) : PartialOrder (FreePAlgebraPoset m k) where
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  le_trans _ _ _ hpq hqr := ⟨hqr.1.trans hpq.1, hpq.2.trans hqr.2⟩
  le_antisymm _ _ hpq hqp :=
    ext (Finset.Subset.antisymm hqp.1 hpq.1) (Finset.Subset.antisymm hpq.2 hqp.2)

instance instFinite (m k : ℕ) : Finite (FreePAlgebraPoset m k) :=
  Finite.of_injective (fun p : FreePAlgebraPoset m k ↦ (p.vals, p.gens))
    fun _ _ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable instance instFintype (m k : ℕ) : Fintype (FreePAlgebraPoset m k) :=
  Fintype.ofFinite (FreePAlgebraPoset m k)

/-! ### Maximal Elements `ofVal` and Spectrum Structure -/

section MaximalElements

/-- Maximal element of `FreePAlgebraPoset m k` determined by a Boolean valuation
`v : Fin k → Bool`. -/
@[expose]
def ofVal {m k : ℕ} (v : Fin k → Bool) : FreePAlgebraPoset m k where
  vals := {v}
  gens := Finset.univ.filter fun i : Fin k ↦ v i = true
  vals_nonempty := Finset.singleton_nonempty v
  vals_card_le := by simp
  gens_subset i hi w hw := by
    rw [Finset.mem_singleton] at hw
    rw [Finset.mem_filter] at hi
    subst hw
    exact hi.2
  gens_of_zero _ i := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, forall_eq]

/-- Definitional expansion of `(ofVal v).vals`. -/
@[simp, grind =]
theorem ofVal_vals {m k : ℕ} (v : Fin k → Bool) :
    (ofVal (m := m) (k := k) v).vals = {v} :=
  rfl

/-- Definitional expansion of `(ofVal v).gens`. -/
theorem ofVal_gens {m k : ℕ} (v : Fin k → Bool) :
    (ofVal (m := m) (k := k) v).gens = Finset.univ.filter fun i : Fin k ↦ v i = true :=
  rfl

/-- Membership in `(ofVal v).gens` means `v i = true`. -/
@[simp, grind =]
theorem mem_ofVal_gens {m k : ℕ} (v : Fin k → Bool) (i : Fin k) :
    i ∈ (ofVal (m := m) (k := k) v).gens ↔ v i = true := by
  simp [ofVal_gens]

/-- `ofVal` is injective on `Fin k → Bool`. -/
theorem ofVal_injective (m k : ℕ) :
    Function.Injective (ofVal (m := m) (k := k)) := by
  intro v w hEq
  have hvals := congrArg FreePAlgebraPoset.vals hEq
  rw [ofVal_vals, ofVal_vals] at hvals
  exact Finset.singleton_injective hvals

/-- Equality of `ofVal v` and `ofVal w` reduces to `v = w`. -/
@[simp, grind =]
theorem ofVal_inj {m k : ℕ} {v w : Fin k → Bool} :
    (ofVal (m := m) (k := k) v = ofVal w) ↔ v = w :=
  (ofVal_injective m k).eq_iff

/-- `p ≤ ofVal v` holds if and only if `v ∈ p.vals`. -/
@[simp, grind =]
theorem le_ofVal_iff {m k : ℕ} {p : FreePAlgebraPoset m k} {v : Fin k → Bool} :
    p ≤ ofVal v ↔ v ∈ p.vals := by
  rw [le_iff, ofVal_vals, Finset.singleton_subset_iff]
  refine ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, fun i hi ↦ ?_⟩⟩
  rw [mem_ofVal_gens]
  exact p.gens_subset i hi v hv

/-- `ofVal v ≤ p` holds if and only if `p = ofVal v`. -/
@[simp, grind =]
theorem ofVal_le_iff {m k : ℕ} {v : Fin k → Bool} {p : FreePAlgebraPoset m k} :
    ofVal v ≤ p ↔ p = ofVal v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  rw [le_iff, ofVal_vals] at h
  have hvals : p.vals = {v} :=
    Finset.Subset.antisymm h.1 (Finset.singleton_subset_iff.mpr <| by
      obtain ⟨w, hw⟩ := p.vals_nonempty
      have hwv : w = v := Finset.mem_singleton.mp (h.1 hw)
      exact hwv ▸ hw)
  refine ext hvals (Finset.Subset.antisymm (fun i hi ↦ ?_) h.2)
  rw [mem_ofVal_gens]
  exact p.gens_subset i hi v (hvals ▸ Finset.mem_singleton_self v)

/-- `ofVal v ≤ ofVal w` holds if and only if `v = w`. -/
theorem ofVal_le_ofVal_iff {m k : ℕ} {v w : Fin k → Bool} :
    ofVal (m := m) (k := k) v ≤ ofVal w ↔ v = w := by
  rw [ofVal_le_iff, eq_comm, ofVal_inj]

/-- Every `ofVal v` is a maximal element of `FreePAlgebraPoset m k`. -/
theorem isMax_ofVal {m k : ℕ} (v : Fin k → Bool) :
    IsMax (ofVal (m := m) (k := k) v) :=
  fun _ hp ↦ (ofVal_le_iff.mp hp) ▸ le_rfl

/-- An element of `FreePAlgebraPoset m k` is maximal if and only if it equals `ofVal v` for some
valuation `v : Fin k → Bool`. -/
theorem isMax_iff {m k : ℕ} {p : FreePAlgebraPoset m k} :
    IsMax p ↔ ∃ v : Fin k → Bool, p = ofVal v := by
  refine ⟨fun hp ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ isMax_ofVal v⟩
  obtain ⟨v, hv⟩ := p.vals_nonempty
  exact ⟨v, ofVal_le_iff.mp (hp (le_ofVal_iff.mpr hv))⟩

/-- Every element of `FreePAlgebraPoset 0 k` is maximal (the dual poset of the free Boolean
algebra on `k` generators is a discrete antichain). -/
theorem isMax_of_zero {k : ℕ} (p : FreePAlgebraPoset 0 k) : IsMax p := by
  have hcard : p.vals.card = 1 :=
    le_antisymm p.vals_card_le (Finset.one_le_card.mpr p.vals_nonempty)
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hgens : p.gens = (ofVal (m := 0) (k := k) w).gens := by
    ext i
    rw [p.gens_of_zero rfl i, mem_ofVal_gens, hw]
    simp only [Finset.mem_singleton, forall_eq]
  have hp : p = ofVal (m := 0) (k := k) w := ext hw hgens
  exact hp ▸ isMax_ofVal w

/-- Order comparison on `FreePAlgebraPoset 0 k` collapses to equality. -/
theorem le_iff_eq_of_zero {k : ℕ} {p q : FreePAlgebraPoset 0 k} : p ≤ q ↔ p = q :=
  ⟨fun h ↦ ((isMax_of_zero p).eq_of_ge h).symm, fun h ↦ h ▸ le_rfl⟩

/-- Order-independent bijection `FreePAlgebraPoset 0 k ≃ (Fin k → Bool)`. -/
noncomputable def equivFunBoolOfZero (k : ℕ) : FreePAlgebraPoset 0 k ≃ (Fin k → Bool) where
  toFun p := p.vals_nonempty.choose
  invFun v := ofVal v
  left_inv p := by
    have hv : p.vals_nonempty.choose ∈ p.vals := p.vals_nonempty.choose_spec
    have hcard : p.vals.card = 1 :=
      le_antisymm p.vals_card_le (Finset.one_le_card.mpr p.vals_nonempty)
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have heq : p.vals_nonempty.choose = w := Finset.mem_singleton.mp (hw ▸ hv)
    have hvals : (ofVal (m := 0) (k := k) p.vals_nonempty.choose).vals = p.vals := by
      rw [ofVal_vals, heq, hw]
    refine ext hvals ?_
    ext i
    rw [mem_ofVal_gens, p.gens_of_zero rfl i, ← hvals, ofVal_vals]
    simp only [Finset.mem_singleton, forall_eq]
  right_inv v := by
    have hv : (ofVal (m := 0) (k := k) v).vals_nonempty.choose ∈
        (ofVal (m := 0) (k := k) v).vals :=
      (ofVal (m := 0) (k := k) v).vals_nonempty.choose_spec
    change (ofVal (m := 0) (k := k) v).vals_nonempty.choose ∈ ({v} : Finset (Fin k → Bool)) at hv
    exact Finset.mem_singleton.mp hv

/-- Cardinality of `FreePAlgebraPoset 0 k` is `2 ^ k`. -/
@[simp]
theorem card_freePAlgebraPoset_zero (k : ℕ) :
    Fintype.card (FreePAlgebraPoset 0 k) = 2 ^ k := by
  rw [Fintype.card_congr (equivFunBoolOfZero k), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

end MaximalElements

/-! ### Maximal Majorants and Order Characterization -/

section MaximalMajorants

/-- Membership in `Order.maxAbove p` characterizes elements of the form `ofVal v` with
`v ∈ p.vals`. -/
theorem mem_maxAbove_iff {m k : ℕ} {p q : FreePAlgebraPoset m k} :
    q ∈ Order.maxAbove p ↔ ∃ v ∈ p.vals, ofVal v = q := by
  rw [Order.mem_maxAbove_iff]
  refine ⟨fun ⟨hpq, hqmax⟩ ↦ ?_, fun ⟨v, hv, hEq⟩ ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := isMax_iff.mp hqmax
    exact ⟨v, le_ofVal_iff.mp hpq, rfl⟩
  · subst hEq
    exact ⟨le_ofVal_iff.mpr hv, isMax_ofVal v⟩

/-- `Order.maxAbove p` is the image of `p.vals` under `ofVal`. -/
theorem maxAbove_eq_image {m k : ℕ} (p : FreePAlgebraPoset m k) :
    Order.maxAbove p = ofVal '' (p.vals : Set (Fin k → Bool)) := by
  ext q
  simp only [mem_maxAbove_iff, Set.mem_image, Finset.mem_coe]

/-- `Order.maxAboveFinset p` is `p.vals.image ofVal`. -/
theorem maxAboveFinset_eq_image {m k : ℕ} (p : FreePAlgebraPoset m k) :
    Order.maxAboveFinset p = p.vals.image ofVal := by
  apply Finset.coe_injective
  rw [Order.coe_maxAboveFinset, maxAbove_eq_image, Finset.coe_image]

/-- `Order.maxSet (FreePAlgebraPoset m k)` is `Set.range ofVal`. -/
theorem maxSet_eq_range (m k : ℕ) :
    Order.maxSet (FreePAlgebraPoset m k) = Set.range (ofVal (m := m) (k := k)) := by
  ext p
  simp only [Order.mem_maxSet_iff, isMax_iff, Set.mem_range, eq_comm]

/-- `Order.maxFinset (FreePAlgebraPoset m k)` is `Finset.univ.image ofVal`. -/
theorem maxFinset_eq_image (m k : ℕ) :
    Order.maxFinset (FreePAlgebraPoset m k) = Finset.univ.image (ofVal (m := m) (k := k)) := by
  apply Finset.coe_injective
  rw [Order.coe_maxFinset, maxSet_eq_range, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- The number of maximal elements of `FreePAlgebraPoset m k` is `2 ^ k`. -/
@[simp]
theorem card_maxFinset (m k : ℕ) :
    (Order.maxFinset (FreePAlgebraPoset m k)).card = 2 ^ k := by
  rw [maxFinset_eq_image, Finset.card_image_of_injective _ (ofVal_injective m k),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Cardinality of `Order.maxAboveFinset p` equals `p.vals.card`. -/
@[simp]
theorem card_maxAboveFinset {m k : ℕ} (p : FreePAlgebraPoset m k) :
    (Order.maxAboveFinset p).card = p.vals.card := by
  rw [maxAboveFinset_eq_image, Finset.card_image_of_injective _ (ofVal_injective m k)]

/-- Order comparison in terms of `Order.maxAbove` and `gens`: `p ≤ q` holds if and only if
`Order.maxAbove q ⊆ Order.maxAbove p` and `p.gens ⊆ q.gens`. -/
theorem le_iff_maxAbove_and_gens {m k : ℕ} {p q : FreePAlgebraPoset m k} :
    p ≤ q ↔ Order.maxAbove q ⊆ Order.maxAbove p ∧ p.gens ⊆ q.gens := by
  rw [le_iff, maxAbove_eq_image, maxAbove_eq_image, Set.image_subset_image_iff
    (ofVal_injective m k), Finset.coe_subset]

/-- Two elements of `FreePAlgebraPoset m k` with the same `Order.maxAbove` and `gens` are equal. -/
theorem ext_maxAbove_gens {m k : ℕ} {p q : FreePAlgebraPoset m k}
    (hmax : Order.maxAbove p = Order.maxAbove q) (hgens : p.gens = q.gens) : p = q :=
  le_antisymm
    (le_iff_maxAbove_and_gens.mpr ⟨hmax.symm.subset, hgens.subset⟩)
    (le_iff_maxAbove_and_gens.mpr ⟨hmax.subset, hgens.symm.subset⟩)

end MaximalMajorants

/-! ### Kowalski–Słomczyńska Lemma 2.5 -/

section KowalskiSlomczynska

/-- **Kowalski–Słomczyńska Lemma 2.5(1) (lower bound)**: every element of `FreePAlgebraPoset m k`
has at least one maximal majorant. -/
theorem one_le_card_maxAboveFinset {m k : ℕ} (p : FreePAlgebraPoset m k) :
    1 ≤ (Order.maxAboveFinset p).card := by
  rw [card_maxAboveFinset]
  exact Finset.one_le_card.mpr p.vals_nonempty

/-- **Kowalski–Słomczyńska Lemma 2.5(1) (upper bound by `max m 1`)**: every element of
`FreePAlgebraPoset m k` has at most `max m 1` maximal majorants. -/
theorem card_maxAboveFinset_le_max {m k : ℕ} (p : FreePAlgebraPoset m k) :
    (Order.maxAboveFinset p).card ≤ max m 1 := by
  rw [card_maxAboveFinset]
  exact p.vals_card_le

/-- **Kowalski–Słomczyńska Lemma 2.5(1) (`m ≥ 1`)**: every element of `FreePAlgebraPoset m k`
has at most `m` maximal majorants when `1 ≤ m`. -/
theorem card_maxAboveFinset_le {m k : ℕ} (hm : 1 ≤ m) (p : FreePAlgebraPoset m k) :
    (Order.maxAboveFinset p).card ≤ m :=
  (card_maxAboveFinset_le_max p).trans (max_le le_rfl hm)

/-- For `m ≤ 1`, every element of `FreePAlgebraPoset m k` has a unique maximal majorant. -/
theorem card_maxAboveFinset_eq_one_of_le_one {m k : ℕ} (hm : m ≤ 1)
    (p : FreePAlgebraPoset m k) :
    (Order.maxAboveFinset p).card = 1 :=
  le_antisymm ((card_maxAboveFinset_le_max p).trans (max_le hm le_rfl))
    (one_le_card_maxAboveFinset p)

/-- **Kowalski–Słomczyńska Lemma 2.5(1) (Boolean generator bound)**: every element of
`FreePAlgebraPoset m k` has at most `2 ^ k` maximal majorants. -/
theorem card_maxAboveFinset_le_pow {m k : ℕ} (p : FreePAlgebraPoset m k) :
    (Order.maxAboveFinset p).card ≤ 2 ^ k := by
  have hsub : Order.maxAboveFinset p ⊆ Order.maxFinset (FreePAlgebraPoset m k) := by
    intro q hq
    rw [Order.mem_maxAboveFinset] at hq
    exact Order.mem_maxFinset.mpr hq.2
  exact (Finset.card_le_card hsub).trans_eq (card_maxFinset m k)

/-- Canonical element of `FreePAlgebraPoset m k` (`m ≥ 1`) realizing a given nonempty set `V` of
valuations with `V.card ≤ m` and empty generator set. -/
@[expose]
def ofVals {m k : ℕ} (hm : 1 ≤ m) (V : Finset (Fin k → Bool)) (hne : V.Nonempty)
    (hcard : V.card ≤ m) : FreePAlgebraPoset m k where
  vals := V
  gens := ∅
  vals_nonempty := hne
  vals_card_le := hcard.trans (le_max_left m 1)
  gens_subset _ hi := False.elim (Finset.notMem_empty _ hi)
  gens_of_zero hm0 := absurd hm0 (by omega)

@[simp]
theorem ofVals_vals {m k : ℕ} (hm : 1 ≤ m) (V : Finset (Fin k → Bool)) (hne : V.Nonempty)
    (hcard : V.card ≤ m) :
    (ofVals hm V hne hcard).vals = V :=
  rfl

@[simp]
theorem ofVals_gens {m k : ℕ} (hm : 1 ≤ m) (V : Finset (Fin k → Bool)) (hne : V.Nonempty)
    (hcard : V.card ≤ m) :
    (ofVals hm V hne hcard).gens = ∅ :=
  rfl

@[simp]
theorem maxAboveFinset_ofVals {m k : ℕ} (hm : 1 ≤ m) (V : Finset (Fin k → Bool))
    (hne : V.Nonempty) (hcard : V.card ≤ m) :
    Order.maxAboveFinset (ofVals hm V hne hcard) = V.image ofVal := by
  rw [maxAboveFinset_eq_image, ofVals_vals]

@[simp]
theorem maxAbove_ofVals {m k : ℕ} (hm : 1 ≤ m) (V : Finset (Fin k → Bool))
    (hne : V.Nonempty) (hcard : V.card ≤ m) :
    Order.maxAbove (ofVals hm V hne hcard) = ofVal '' (V : Set (Fin k → Bool)) := by
  rw [maxAbove_eq_image, ofVals_vals]

/-- **Kowalski–Słomczyńska Lemma 2.5(2) (Finset form)**: for `1 ≤ m`, every nonempty subset `T`
of maximal elements of `FreePAlgebraPoset m k` of cardinality at most `m` occurs as
`Order.maxAboveFinset z` for some `z : FreePAlgebraPoset m k`. -/
theorem exists_maxAboveFinset_eq {m k : ℕ} (hm : 1 ≤ m) (T : Finset (FreePAlgebraPoset m k))
    (hne : T.Nonempty) (hmax : T ⊆ Order.maxFinset (FreePAlgebraPoset m k))
    (hcard : T.card ≤ m) :
    ∃ z : FreePAlgebraPoset m k, Order.maxAboveFinset z = T := by
  let V : Finset (Fin k → Bool) := Finset.univ.filter fun v ↦ ofVal v ∈ T
  have himg : V.image (ofVal (m := m) (k := k)) = T := by
    ext q
    simp only [V, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hqT ↦ ?_⟩
    · rintro ⟨v, hvT, rfl⟩
      exact hvT
    · obtain ⟨v, rfl⟩ := isMax_iff.mp (Order.mem_maxFinset.mp (hmax hqT))
      exact ⟨v, hqT, rfl⟩
  have hVne : V.Nonempty := by
    obtain ⟨q, hqT⟩ := hne
    obtain ⟨v, rfl⟩ := isMax_iff.mp (Order.mem_maxFinset.mp (hmax hqT))
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hqT⟩⟩
  have hVcard : V.card ≤ m := by
    have heq : V.card = T.card := by
      rw [← himg, Finset.card_image_of_injective _ (ofVal_injective m k)]
    exact heq.le.trans hcard
  refine ⟨ofVals hm V hVne hVcard, ?_⟩
  rw [maxAboveFinset_ofVals, himg]

/-- **Kowalski–Słomczyńska Lemma 2.5(2) (Set form)**: for `1 ≤ m`, every nonempty subset `T` of
maximal elements of `FreePAlgebraPoset m k` of cardinality at most `m` occurs as
`Order.maxAbove z`. -/
theorem exists_maxAbove_eq {m k : ℕ} (hm : 1 ≤ m) (T : Finset (FreePAlgebraPoset m k))
    (hne : T.Nonempty) (hmax : T ⊆ Order.maxFinset (FreePAlgebraPoset m k))
    (hcard : T.card ≤ m) :
    ∃ z : FreePAlgebraPoset m k, Order.maxAbove z = (T : Set (FreePAlgebraPoset m k)) := by
  obtain ⟨z, hz⟩ := exists_maxAboveFinset_eq hm T hne hmax hcard
  exact ⟨z, by rw [← Order.coe_maxAboveFinset, hz]⟩

/-- Universal variant of **Kowalski–Słomczyńska Lemma 2.5(2)** for all `m ≥ 0`: every nonempty
subset `T` of maximal elements of `FreePAlgebraPoset m k` with `T.card ≤ max m 1` occurs as
`Order.maxAboveFinset z`. -/
theorem exists_maxAboveFinset_eq_of_le_max {m k : ℕ} (T : Finset (FreePAlgebraPoset m k))
    (hne : T.Nonempty) (hmax : T ⊆ Order.maxFinset (FreePAlgebraPoset m k))
    (hcard : T.card ≤ max m 1) :
    ∃ z : FreePAlgebraPoset m k, Order.maxAboveFinset z = T := by
  by_cases hm : m = 0
  · subst hm
    have hcard1 : T.card = 1 := le_antisymm hcard (Finset.one_le_card.mpr hne)
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hpmax : IsMax p := Order.mem_maxFinset.mp (hmax (Finset.mem_singleton_self p))
    refine ⟨p, ?_⟩
    apply Finset.coe_injective
    rw [Order.coe_maxAboveFinset, Order.maxAbove_eq_singleton hpmax, Finset.coe_singleton]
  · exact exists_maxAboveFinset_eq (Nat.pos_of_ne_zero hm) T hne hmax
      (hcard.trans (max_le le_rfl (Nat.pos_of_ne_zero hm)))

/-- Pair specialization of **Kowalski–Słomczyńska Lemma 2.5(2)**: for `2 ≤ m` and any two maximal
elements `α, β : FreePAlgebraPoset m k`, there exists `z : FreePAlgebraPoset m k` with
`Order.maxAbove z = {α, β}`. -/
theorem exists_maxAbove_eq_pair {m k : ℕ} (hm : 2 ≤ m) {α β : FreePAlgebraPoset m k}
    (hα : IsMax α) (hβ : IsMax β) :
    ∃ z : FreePAlgebraPoset m k, Order.maxAbove z = {α, β} := by
  have hm1 : 1 ≤ m := Nat.one_le_of_lt hm
  have hsub :
      ({α, β} : Finset (FreePAlgebraPoset m k)) ⊆ Order.maxFinset (FreePAlgebraPoset m k) :=
    fun x hx ↦ by
      rw [Order.mem_maxFinset]
      rcases Finset.mem_insert.mp hx with rfl | hxβ
      · exact hα
      · rw [Finset.mem_singleton.mp hxβ]
        exact hβ
  have hcard : ({α, β} : Finset (FreePAlgebraPoset m k)).card ≤ m :=
    (Finset.card_le_two).trans hm
  obtain ⟨z, hz⟩ := exists_maxAbove_eq hm1 {α, β} (Finset.insert_nonempty α {β}) hsub hcard
  exact ⟨z, by simpa using hz⟩

end KowalskiSlomczynska

end FreePAlgebraPoset

end ComplPseudocomplementedLattice
