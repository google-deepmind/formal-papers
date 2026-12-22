module

public import Mathlib.SetTheory.ZFC.VonNeumann
public import TauCeti.SetTheory.Ordinal.RankBounds

/-!
# Iterated Unions, Transitive Closure, and Intermediate Ranks for ZFC Sets

This module develops the finite iterated union hierarchy `ZFSet.iteratedSUnion` and the transitive
closure operator `ZFSet.transitiveClosure` on `ZFSet.{u}`, together with its Galois-closure laws,
recursive and membership-chain characterizations, `ZFSet.Hereditarily` bridges, constructor
identities, ordinal rank invariance, the intermediate-rank (Darboux) theorem, the rank-cardinality
inequality, and countable rank boundedness below `ω₁`.

## Main declarations

* `ZFSet.iteratedSUnion`, `ZFSet.iteratedSUnion_def`, `ZFSet.iteratedSUnion_zero`,
  `ZFSet.iteratedSUnion_succ`, `ZFSet.iteratedSUnion_add`, `ZFSet.iteratedSUnion_mono`,
  `ZFSet.iteratedSUnion_empty`: finite `n`-fold iterated unions on `ZFSet.{u}` and their addition,
  monotonicity, and empty-set laws.
* `ZFSet.transitiveClosure`, `ZFSet.transitiveClosure_def`,
  `ZFSet.transitiveClosure_eq_iUnion_iterate_sUnion`, `ZFSet.mem_transitiveClosure_iff`:
  the transitive closure `⋃ n, iteratedSUnion n x` of a ZFC set `x`.
* `ZFSet.iteratedSUnion_subset_transitiveClosure`, `ZFSet.subset_transitiveClosure`,
  `ZFSet.mem_transitiveClosure_of_mem`, `ZFSet.isTransitive_transitiveClosure`,
  `ZFSet.transitiveClosure_subset_iff`, `ZFSet.transitiveClosure_subset`,
  `ZFSet.transitiveClosure_mono`, `ZFSet.transitiveClosure_subset_of_mem`,
  `ZFSet.mem_transitiveClosure_of_mem_of_mem`, `ZFSet.IsTransitive.transitiveClosure_eq`,
  `ZFSet.transitiveClosure_eq_self`, `ZFSet.transitiveClosure_idem`: closure-operator and
  least-transitive-superset laws.
* `ZFSet.iteratedSUnion_succ_eq_iUnion`, `ZFSet.transitiveClosure_eq_self_union_iUnion`,
  `ZFSet.mem_transitiveClosure_iff_mem_or`, `ZFSet.mem_transitiveClosure_iff_transGen`,
  `ZFSet.mem_insert_transitiveClosure_iff_reflTransGen`, `ZFSet.hereditarily_iff_transitiveClosure`,
  `ZFSet.hereditarily_iff_reflTransGen`: recursive equations, `Relation.TransGen` /
  `Relation.ReflTransGen` membership chains, and `ZFSet.Hereditarily` characterizations.
* `ZFSet.transitiveClosure_empty`, `ZFSet.transitiveClosure_singleton`,
  `ZFSet.transitiveClosure_union`, `ZFSet.transitiveClosure_insert`,
  `ZFSet.transitiveClosure_sUnion_subset`, `ZFSet.transitiveClosure_iUnion`,
  `ZFSet.transitiveClosure_powerset`, `ZFSet.transitiveClosure_vonNeumann`,
  `ZFSet.transitiveClosure_toZFSet`, `ZFSet.instNontrivial`,
  `ZFSet.isTransitive_singleton_empty`,
  `ZFSet.not_isTransitive_singleton_singleton_empty`,
  `ZFSet.transitiveClosure_singleton_singleton_empty_ne`,
  `ZFSet.transitiveClosure_singleton_singleton_empty`,
  `ZFSet.exists_isTransitive_and_exists_not_isTransitive`: constructor identities and concrete
  nontriviality / non-transitivity witnesses.
* `ZFSet.rank_iteratedSUnion_le`, `ZFSet.rank_transitiveClosure`,
  `ZFSet.exists_mem_transitiveClosure_rank_eq`, `ZFSet.IsTransitive.exists_mem_rank_eq`,
  `ZFSet.card_rank_le_card_transitiveClosure`, `ZFSet.boundedRankOn_rank_iff_subset_vonNeumann`,
  `ZFSet.mk_ofNat_eq_toZFSet`, `ZFSet.omega_eq_toZFSet_omega0`, `ZFSet.rank_omega`,
  `ZFSet.isOrdinal_omega`, `ZFSet.isTransitive_omega`:
  exact rank invariance, the intermediate-rank property, `x.rank.card ≤ x.transitiveClosure.card`,
  equivalence between `TauCeti.BoundedRankOn ZFSet.rank K` and containment in a countable stage
  `V_ β` (`β < ω₁`), and von Neumann ordinal / transitivity bridges for `ZFSet.omega`.

## Source correspondence

* `def:iterated_union_and_transitive_closure` (`ZFSet.iteratedSUnion`, `ZFSet.iteratedSUnion_def`,
  `ZFSet.iteratedSUnion_zero`, `ZFSet.iteratedSUnion_succ`, `ZFSet.transitiveClosure`,
  `ZFSet.transitiveClosure_def`, `ZFSet.transitiveClosure_eq_iUnion_iterate_sUnion`)
* `prop:transitive_closure_hull` (`ZFSet.iteratedSUnion_add`, `ZFSet.iteratedSUnion_mono`,
  `ZFSet.iteratedSUnion_empty`, `ZFSet.mem_transitiveClosure_iff`,
  `ZFSet.iteratedSUnion_subset_transitiveClosure`, `ZFSet.subset_transitiveClosure`,
  `ZFSet.mem_transitiveClosure_of_mem`, `ZFSet.isTransitive_transitiveClosure`,
  `ZFSet.transitiveClosure_subset_iff`, `ZFSet.transitiveClosure_subset`,
  `ZFSet.transitiveClosure_mono`, `ZFSet.transitiveClosure_subset_of_mem`,
  `ZFSet.mem_transitiveClosure_of_mem_of_mem`, `ZFSet.IsTransitive.transitiveClosure_eq`,
  `ZFSet.transitiveClosure_eq_self`, `ZFSet.transitiveClosure_idem`,
  `ZFSet.iteratedSUnion_succ_eq_iUnion`, `ZFSet.transitiveClosure_eq_self_union_iUnion`,
  `ZFSet.mem_transitiveClosure_iff_mem_or`, `ZFSet.mem_transitiveClosure_iff_transGen`,
  `ZFSet.mem_insert_transitiveClosure_iff_reflTransGen`,
  `ZFSet.hereditarily_iff_transitiveClosure`, `ZFSet.hereditarily_iff_reflTransGen`,
  `ZFSet.transitiveClosure_empty`, `ZFSet.transitiveClosure_singleton`,
  `ZFSet.transitiveClosure_union`, `ZFSet.transitiveClosure_insert`,
  `ZFSet.transitiveClosure_sUnion_subset`, `ZFSet.transitiveClosure_iUnion`,
  `ZFSet.transitiveClosure_powerset`, `ZFSet.transitiveClosure_vonNeumann`,
  `ZFSet.transitiveClosure_toZFSet`, `ZFSet.instNontrivial`,
  `ZFSet.isTransitive_singleton_empty`,
  `ZFSet.not_isTransitive_singleton_singleton_empty`,
  `ZFSet.transitiveClosure_singleton_singleton_empty_ne`,
  `ZFSet.transitiveClosure_singleton_singleton_empty`,
  `ZFSet.exists_isTransitive_and_exists_not_isTransitive`)
* `thm:rank_transitive_closure_and_darboux` (`ZFSet.rank_iteratedSUnion_le`,
  `ZFSet.rank_transitiveClosure`, `ZFSet.exists_mem_transitiveClosure_rank_eq`,
  `ZFSet.IsTransitive.exists_mem_rank_eq`, `ZFSet.card_rank_le_card_transitiveClosure`,
  `ZFSet.boundedRankOn_rank_iff_subset_vonNeumann`, `ZFSet.mk_ofNat_eq_toZFSet`,
  `ZFSet.omega_eq_toZFSet_omega0`, `ZFSet.rank_omega`, `ZFSet.isOrdinal_omega`,
  `ZFSet.isTransitive_omega`)
-/

public section

universe u

namespace ZFSet

section IteratedSUnion

/-- The `n`-fold iterated union of a ZFC set `x`, defined recursively by
`iteratedSUnion 0 x = x` and `iteratedSUnion (n + 1) x = ⋃₀ (iteratedSUnion n x)`. -/
def iteratedSUnion : ℕ → ZFSet.{u} → ZFSet.{u}
  | 0, x => x
  | n + 1, x => ⋃₀ (iteratedSUnion n x)

/-- The `n`-fold iterated union agrees with the `n`-th iterate of `ZFSet.sUnion`. -/
theorem iteratedSUnion_def (n : ℕ) (x : ZFSet.{u}) :
    iteratedSUnion n x = sUnion^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteratedSUnion, Function.iterate_succ_apply', ih]

/-- The `0`-fold iterated union of `x` is `x`. -/
@[simp, grind =]
theorem iteratedSUnion_zero (x : ZFSet.{u}) : iteratedSUnion 0 x = x := by
  rfl

/-- The `(n + 1)`-fold iterated union of `x` is the union of `iteratedSUnion n x`. -/
@[simp, grind =]
theorem iteratedSUnion_succ (n : ℕ) (x : ZFSet.{u}) :
    iteratedSUnion (n + 1) x = ⋃₀ (iteratedSUnion n x) := by
  rfl

/-- Addition law for iterated unions: `(m + n)`-fold union equals `m`-fold union applied to the
`n`-fold union. -/
theorem iteratedSUnion_add (m n : ℕ) (x : ZFSet.{u}) :
    iteratedSUnion (m + n) x = iteratedSUnion m (iteratedSUnion n x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, iteratedSUnion_succ, iteratedSUnion_succ, ih]

/-- Iterated union is monotone with respect to subset inclusion. -/
@[gcongr]
theorem iteratedSUnion_mono {n : ℕ} {x y : ZFSet.{u}} (h : x ⊆ y) :
    iteratedSUnion n x ⊆ iteratedSUnion n y := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro z hz
    obtain ⟨w, hw, hzw⟩ := mem_sUnion.1 hz
    exact mem_sUnion_of_mem hzw (ih hw)

/-- Every finite iterated union of the empty set is empty. -/
@[simp]
theorem iteratedSUnion_empty (n : ℕ) : iteratedSUnion n (∅ : ZFSet.{u}) = ∅ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- The transitive closure of a ZFC set `x`, defined as the countable union of all finite iterated
unions `iteratedSUnion n x`. -/
noncomputable def transitiveClosure (x : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ n : ULift.{u} ℕ, iteratedSUnion n.down x

/-- Unfolding equation for `ZFSet.transitiveClosure` as an indexed union over `ULift ℕ`. -/
theorem transitiveClosure_def (x : ZFSet.{u}) :
    x.transitiveClosure = ⋃ n : ULift.{u} ℕ, iteratedSUnion n.down x := by
  rfl

end IteratedSUnion

section ClosureHull

/-- A set `z` belongs to `x.transitiveClosure` if and only if `z ∈ iteratedSUnion n x` for some
`n : ℕ`. -/
@[simp, grind =]
theorem mem_transitiveClosure_iff {x z : ZFSet.{u}} :
    z ∈ x.transitiveClosure ↔ ∃ n : ℕ, z ∈ iteratedSUnion n x := by
  rw [transitiveClosure_def, mem_iUnion]
  exact ⟨fun ⟨⟨n⟩, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨⟨n⟩, hn⟩⟩

/-- `ZFSet.transitiveClosure x` equals the `ℕ`-indexed union `⋃ n : ℕ, sUnion^[n] x`. -/
theorem transitiveClosure_eq_iUnion_iterate_sUnion (x : ZFSet.{u}) :
    x.transitiveClosure = ⋃ n : ℕ, sUnion^[n] x := by
  ext z
  simp only [mem_transitiveClosure_iff, mem_iUnion, iteratedSUnion_def]

/-- Every finite iterated union of `x` is contained in `x.transitiveClosure`. -/
theorem iteratedSUnion_subset_transitiveClosure (n : ℕ) (x : ZFSet.{u}) :
    iteratedSUnion n x ⊆ x.transitiveClosure := by
  intro z hz
  exact (mem_transitiveClosure_iff (z := z)).2 ⟨n, hz⟩

/-- Every set `x` is a subset of its transitive closure `x.transitiveClosure`. -/
theorem subset_transitiveClosure (x : ZFSet.{u}) : x ⊆ x.transitiveClosure :=
  iteratedSUnion_subset_transitiveClosure 0 x

/-- Every element of `x` belongs to `x.transitiveClosure`. -/
theorem mem_transitiveClosure_of_mem {x z : ZFSet.{u}} (h : z ∈ x) :
    z ∈ x.transitiveClosure :=
  subset_transitiveClosure x h

/-- The transitive closure `x.transitiveClosure` is a transitive set. -/
theorem isTransitive_transitiveClosure (x : ZFSet.{u}) : x.transitiveClosure.IsTransitive := by
  intro y hy z hz
  obtain ⟨n, hn⟩ := mem_transitiveClosure_iff.1 hy
  exact mem_transitiveClosure_iff.2 ⟨n + 1, mem_sUnion_of_mem hz hn⟩

/-- For any transitive set `t`, `x.transitiveClosure` is contained in `t` if and only if `x` is
contained in `t`. -/
theorem transitiveClosure_subset_iff {x t : ZFSet.{u}} (ht : t.IsTransitive) :
    x.transitiveClosure ⊆ t ↔ x ⊆ t := by
  refine ⟨(subset_transitiveClosure x).trans, fun hxt ↦ ?_⟩
  have hsub : ∀ n, iteratedSUnion n x ⊆ t := by
    intro n
    induction n with
    | zero => exact hxt
    | succ n ih =>
      intro u hu
      obtain ⟨w, hw, huw⟩ := mem_sUnion.1 hu
      exact ht.mem_trans huw (ih hw)
  intro z hz
  obtain ⟨n, hn⟩ := mem_transitiveClosure_iff.1 hz
  exact hsub n hn

/-- Minimality of transitive closure: if `t` is transitive and `x ⊆ t`, then
`x.transitiveClosure ⊆ t`. -/
theorem transitiveClosure_subset {x t : ZFSet.{u}} (ht : t.IsTransitive) (hxt : x ⊆ t) :
    x.transitiveClosure ⊆ t :=
  (transitiveClosure_subset_iff ht).2 hxt

/-- Transitive closure is monotone with respect to subset inclusion. -/
@[gcongr]
theorem transitiveClosure_mono {x y : ZFSet.{u}} (h : x ⊆ y) :
    x.transitiveClosure ⊆ y.transitiveClosure :=
  (transitiveClosure_subset_iff (isTransitive_transitiveClosure y)).2
    (h.trans (subset_transitiveClosure y))

/-- If `y ∈ x`, then `y.transitiveClosure` is contained in `x.transitiveClosure`. -/
theorem transitiveClosure_subset_of_mem {x y : ZFSet.{u}} (h : y ∈ x) :
    y.transitiveClosure ⊆ x.transitiveClosure :=
  (transitiveClosure_subset_iff (isTransitive_transitiveClosure x)).2 <|
    (isTransitive_transitiveClosure x).subset_of_mem (mem_transitiveClosure_of_mem h)

/-- If `z ∈ y.transitiveClosure` and `y ∈ x`, then `z ∈ x.transitiveClosure`. -/
theorem mem_transitiveClosure_of_mem_of_mem {x y z : ZFSet.{u}}
    (hz : z ∈ y.transitiveClosure) (hy : y ∈ x) : z ∈ x.transitiveClosure :=
  transitiveClosure_subset_of_mem hy hz

/-- The transitive closure of a transitive set is the set itself. -/
theorem IsTransitive.transitiveClosure_eq {x : ZFSet.{u}} (hx : x.IsTransitive) :
    x.transitiveClosure = x :=
  subset_antisymm ((transitiveClosure_subset_iff hx).2 le_rfl) (subset_transitiveClosure x)

/-- A set equals its transitive closure if and only if it is transitive. -/
@[simp]
theorem transitiveClosure_eq_self {x : ZFSet.{u}} :
    x.transitiveClosure = x ↔ x.IsTransitive :=
  ⟨fun h ↦ h ▸ isTransitive_transitiveClosure x, IsTransitive.transitiveClosure_eq⟩

/-- Forming the transitive closure is idempotent. -/
@[simp]
theorem transitiveClosure_idem (x : ZFSet.{u}) :
    x.transitiveClosure.transitiveClosure = x.transitiveClosure :=
  (isTransitive_transitiveClosure x).transitiveClosure_eq

/-- The `(n + 1)`-fold iterated union of `x` equals the union of the `n`-fold iterated unions of
the elements of `x`. -/
theorem iteratedSUnion_succ_eq_iUnion (n : ℕ) (x : ZFSet.{u}) :
    iteratedSUnion (n + 1) x = ⋃ y : x, iteratedSUnion n y.val := by
  induction n with
  | zero =>
    ext z
    simp [Subtype.exists]
  | succ n ih =>
    ext z
    rw [iteratedSUnion_succ, ih, mem_sUnion]
    simp only [mem_iUnion, iteratedSUnion_succ, mem_sUnion]
    exact ⟨fun ⟨w, ⟨y, hwy⟩, hzw⟩ ↦ ⟨y, w, hwy, hzw⟩,
      fun ⟨y, w, hwy, hzw⟩ ↦ ⟨w, ⟨y, hwy⟩, hzw⟩⟩

/-- Recursive unfolding of the transitive closure as `x` together with the transitive closures of
all elements of `x`. -/
theorem transitiveClosure_eq_self_union_iUnion (x : ZFSet.{u}) :
    x.transitiveClosure = x ∪ ⋃ y : x, y.val.transitiveClosure := by
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨n, hn⟩ := mem_transitiveClosure_iff.1 hz
    cases n with
    | zero => exact mem_union.2 (Or.inl hn)
    | succ n =>
      rw [iteratedSUnion_succ_eq_iUnion, mem_iUnion] at hn
      obtain ⟨y, hy⟩ := hn
      exact mem_union.2 (Or.inr (mem_iUnion.2 ⟨y, mem_transitiveClosure_iff.2 ⟨n, hy⟩⟩))
  · rcases mem_union.1 hz with hzx | hz
    · exact mem_transitiveClosure_of_mem hzx
    · obtain ⟨y, hy⟩ := mem_iUnion.1 hz
      exact mem_transitiveClosure_of_mem_of_mem hy y.property

/-- A set `z` belongs to `x.transitiveClosure` if and only if either `z ∈ x` or `z` belongs to
`w.transitiveClosure` for some `w ∈ x`. -/
theorem mem_transitiveClosure_iff_mem_or {x z : ZFSet.{u}} :
    z ∈ x.transitiveClosure ↔ z ∈ x ∨ ∃ w ∈ x, z ∈ w.transitiveClosure := by
  conv_lhs => rw [transitiveClosure_eq_self_union_iUnion]
  simp [Subtype.exists]

/-- Membership in `x.transitiveClosure` coincides with the transitive closure `Relation.TransGen`
of membership below `x`. -/
theorem mem_transitiveClosure_iff_transGen {x z : ZFSet.{u}} :
    z ∈ x.transitiveClosure ↔ Relation.TransGen (· ∈ ·) z x := by
  refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
  · rcases mem_transitiveClosure_iff.1 hz with ⟨n, hn⟩
    clear hz
    induction n generalizing x with
    | zero => exact Relation.TransGen.single hn
    | succ n ih =>
      rw [iteratedSUnion_succ_eq_iUnion, mem_iUnion] at hn
      obtain ⟨y, hy⟩ := hn
      exact Relation.TransGen.tail (ih hy) y.property
  · induction h with
    | single hzx => exact mem_transitiveClosure_of_mem hzx
    | tail hzw hwx ih => exact mem_transitiveClosure_of_mem_of_mem ih hwx

/-- Membership in `insert x x.transitiveClosure` coincides with the reflexive-transitive closure
`Relation.ReflTransGen` of membership below `x`. -/
theorem mem_insert_transitiveClosure_iff_reflTransGen {x z : ZFSet.{u}} :
    z ∈ insert x x.transitiveClosure ↔ Relation.ReflTransGen (· ∈ ·) z x := by
  refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
  · rcases mem_insert_iff.1 hz with rfl | hz
    · exact Relation.ReflTransGen.refl
    · exact (mem_transitiveClosure_iff_transGen.1 hz).to_reflTransGen
  · induction h with
    | refl => exact mem_insert z z.transitiveClosure
    | @tail w u hzw hwu ih =>
      rcases mem_insert_iff.1 ih with rfl | hzw'
      · exact mem_insert_of_mem u (mem_transitiveClosure_of_mem hwu)
      · exact mem_insert_of_mem u (mem_transitiveClosure_of_mem_of_mem hzw' hwu)

/-- A set `x` satisfies `p` hereditarily if and only if `p x` holds and `p z` holds for every
`z ∈ x.transitiveClosure`. -/
theorem hereditarily_iff_transitiveClosure {p : ZFSet.{u} → Prop} {x : ZFSet.{u}} :
    x.Hereditarily p ↔ p x ∧ ∀ z ∈ x.transitiveClosure, p z := by
  refine ZFSet.inductionOn x fun x ih ↦ ?_
  rw [hereditarily_iff]
  refine and_congr_right' ⟨fun h z hz ↦ ?_, fun h y hy ↦ (ih y hy).2 ⟨?_, fun z hz ↦ ?_⟩⟩
  · rcases mem_transitiveClosure_iff_mem_or.1 hz with hzx | ⟨w, hwx, hzw⟩
    · exact (h z hzx).self
    · exact ((ih w hwx).1 (h w hwx)).2 z hzw
  · exact h y (mem_transitiveClosure_of_mem hy)
  · exact h z (mem_transitiveClosure_of_mem_of_mem hz hy)

/-- A set `x` satisfies `p` hereditarily if and only if `p z` holds for every `z` in the
reflexive-transitive `∈`-closure of `x`. -/
theorem hereditarily_iff_reflTransGen {p : ZFSet.{u} → Prop} {x : ZFSet.{u}} :
    x.Hereditarily p ↔ ∀ z, Relation.ReflTransGen (· ∈ ·) z x → p z := by
  rw [hereditarily_iff_transitiveClosure]
  simp_rw [← mem_insert_transitiveClosure_iff_reflTransGen, mem_insert_iff, or_imp, forall_and,
    forall_eq]

/-- The transitive closure of the empty set is empty. -/
@[simp]
theorem transitiveClosure_empty : (∅ : ZFSet.{u}).transitiveClosure = ∅ :=
  isTransitive_empty.transitiveClosure_eq

/-- The transitive closure of `{x}` is `insert x x.transitiveClosure`. -/
@[simp]
theorem transitiveClosure_singleton (x : ZFSet.{u}) :
    ({x} : ZFSet.{u}).transitiveClosure = insert x x.transitiveClosure := by
  ext z
  rw [mem_transitiveClosure_iff_mem_or]
  simp

/-- Transitive closure commutes with binary union. -/
@[simp]
theorem transitiveClosure_union (x y : ZFSet.{u}) :
    (x ∪ y).transitiveClosure = x.transitiveClosure ∪ y.transitiveClosure := by
  refine subset_antisymm ?_ ?_
  · refine (transitiveClosure_subset_iff
      ((isTransitive_transitiveClosure x).union (isTransitive_transitiveClosure y))).2 ?_
    intro z hz
    rcases mem_union.1 hz with hzx | hzy
    · exact mem_union.2 (Or.inl (mem_transitiveClosure_of_mem hzx))
    · exact mem_union.2 (Or.inr (mem_transitiveClosure_of_mem hzy))
  · intro z hz
    rcases mem_union.1 hz with hzx | hzy
    · exact transitiveClosure_mono (fun w hw ↦ mem_union.2 (Or.inl hw)) hzx
    · exact transitiveClosure_mono (fun w hw ↦ mem_union.2 (Or.inr hw)) hzy

/-- The transitive closure of `insert a x` equals
`insert a (a.transitiveClosure ∪ x.transitiveClosure)`. -/
theorem transitiveClosure_insert (a x : ZFSet.{u}) :
    (insert a x).transitiveClosure = insert a (a.transitiveClosure ∪ x.transitiveClosure) := by
  rw [insert_eq, transitiveClosure_union, transitiveClosure_singleton]
  ext z
  simp [or_assoc]

/-- The transitive closure of `⋃₀ x` is contained in `x.transitiveClosure`. -/
theorem transitiveClosure_sUnion_subset (x : ZFSet.{u}) :
    (⋃₀ x).transitiveClosure ⊆ x.transitiveClosure :=
  (transitiveClosure_subset_iff (isTransitive_transitiveClosure x)).2
    (iteratedSUnion_subset_transitiveClosure 1 x)

/-- Transitive closure commutes with small indexed unions. -/
theorem transitiveClosure_iUnion {α : Type*} [Small.{u} α] (f : α → ZFSet.{u}) :
    (⋃ i, f i).transitiveClosure = ⋃ i, (f i).transitiveClosure := by
  refine subset_antisymm ?_ ?_
  · refine (transitiveClosure_subset_iff
      (IsTransitive.iUnion fun i ↦ isTransitive_transitiveClosure (f i))).2 ?_
    intro z hz
    obtain ⟨i, hzi⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨i, mem_transitiveClosure_of_mem hzi⟩
  · intro z hz
    obtain ⟨i, hzi⟩ := mem_iUnion.1 hz
    exact transitiveClosure_mono (subset_iUnion f i) hzi

/-- The transitive closure of `powerset x` equals `powerset x ∪ x.transitiveClosure`. -/
@[simp]
theorem transitiveClosure_powerset (x : ZFSet.{u}) :
    (powerset x).transitiveClosure = powerset x ∪ x.transitiveClosure := by
  refine subset_antisymm ?_ ?_
  · have htrans : (powerset x ∪ x.transitiveClosure).IsTransitive := by
      intro w hw u hu
      rcases mem_union.1 hw with hwp | hwt
      · exact mem_union.2 (Or.inr (mem_transitiveClosure_of_mem (mem_powerset.1 hwp hu)))
      · exact mem_union.2 (Or.inr ((isTransitive_transitiveClosure x).mem_trans hu hwt))
    exact (transitiveClosure_subset_iff htrans).2 fun z hz ↦ mem_union.2 (Or.inl hz)
  · intro z hz
    rcases mem_union.1 hz with hzp | hzt
    · exact mem_transitiveClosure_of_mem hzp
    · exact transitiveClosure_subset_of_mem (mem_powerset.2 le_rfl) hzt

/-- Every stage `V_ o` of the von Neumann cumulative hierarchy equals its transitive closure. -/
@[simp]
theorem transitiveClosure_vonNeumann (o : Ordinal.{u}) : (V_ o).transitiveClosure = V_ o :=
  (isTransitive_vonNeumann o).transitiveClosure_eq

/-- Every von Neumann ordinal `o.toZFSet` equals its transitive closure. -/
@[simp]
theorem transitiveClosure_toZFSet (o : Ordinal.{u}) : o.toZFSet.transitiveClosure = o.toZFSet :=
  (isOrdinal_toZFSet o).isTransitive.transitiveClosure_eq

/-- `ZFSet.{u}` is nontrivial since `∅` and `{∅}` are distinct ZFC sets. -/
instance instNontrivial : Nontrivial ZFSet.{u} :=
  ⟨⟨∅, {∅}, fun h ↦ by
    have hmem : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.2 rfl
    rw [← h] at hmem
    exact notMem_empty ∅ hmem⟩⟩

/-- The singleton `{∅}` is a transitive set. -/
@[simp]
theorem isTransitive_singleton_empty : IsTransitive ({(∅ : ZFSet.{u})} : ZFSet.{u}) := by
  intro y hy z hz
  rw [mem_singleton.1 hy] at hz
  exact (notMem_empty z hz).elim

/-- The nested singleton `{{∅}}` is not a transitive set. -/
theorem not_isTransitive_singleton_singleton_empty :
    ¬ IsTransitive ({{(∅ : ZFSet.{u})}} : ZFSet.{u}) := by
  intro h
  have h1 : ({(∅ : ZFSet.{u})} : ZFSet.{u}) ∈ ({{(∅ : ZFSet.{u})}} : ZFSet.{u}) :=
    mem_singleton.2 rfl
  have h2 : (∅ : ZFSet.{u}) ∈ ({(∅ : ZFSet.{u})} : ZFSet.{u}) :=
    mem_singleton.2 rfl
  have hmem : (∅ : ZFSet.{u}) ∈ ({{(∅ : ZFSet.{u})}} : ZFSet.{u}) :=
    h.mem_trans h2 h1
  have heq : (∅ : ZFSet.{u}) = {∅} := mem_singleton.1 hmem
  rw [← heq] at h2
  exact notMem_empty ∅ h2

/-- The transitive closure of `{{∅}}` is `{∅, {∅}}`. -/
theorem transitiveClosure_singleton_singleton_empty :
    ({{(∅ : ZFSet.{u})}} : ZFSet.{u}).transitiveClosure = {∅, {∅}} := by
  rw [transitiveClosure_singleton, transitiveClosure_singleton, transitiveClosure_empty]
  ext z
  simp [or_comm]

/-- The transitive closure of `{{∅}}` is strictly larger than `{{∅}}`. -/
theorem transitiveClosure_singleton_singleton_empty_ne :
    ({{(∅ : ZFSet.{u})}} : ZFSet.{u}).transitiveClosure ≠ {{∅}} := by
  rw [ne_eq, transitiveClosure_eq_self]
  exact not_isTransitive_singleton_singleton_empty

/-- Both transitive and non-transitive sets exist in `ZFSet.{u}`. -/
theorem exists_isTransitive_and_exists_not_isTransitive :
    (∃ x : ZFSet.{u}, x.IsTransitive) ∧ (∃ x : ZFSet.{u}, ¬ x.IsTransitive) :=
  ⟨⟨∅, isTransitive_empty⟩, ⟨{{∅}}, not_isTransitive_singleton_singleton_empty⟩⟩

end ClosureHull

section RankAndBounds

/-- Every finite iterated union of `x` has ordinal rank at most `x.rank`. -/
theorem rank_iteratedSUnion_le (n : ℕ) (x : ZFSet.{u}) : (iteratedSUnion n x).rank ≤ x.rank := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (rank_sUnion_le (iteratedSUnion n x)).trans ih

/-- Forming the transitive closure preserves ordinal rank. -/
@[simp]
theorem rank_transitiveClosure (x : ZFSet.{u}) : x.transitiveClosure.rank = x.rank :=
  le_antisymm
    (subset_vonNeumann.1 <|
      (transitiveClosure_subset_iff (isTransitive_vonNeumann x.rank)).2 (subset_vonNeumann_self x))
    (rank_mono (subset_transitiveClosure x))

/-- Intermediate-rank (Darboux) theorem for transitive closures: every ordinal strictly below
`x.rank` is realized as the rank of some element of `x.transitiveClosure`. -/
theorem exists_mem_transitiveClosure_rank_eq {x : ZFSet.{u}} {α : Ordinal.{u}}
    (hα : α < x.rank) : ∃ y ∈ x.transitiveClosure, y.rank = α := by
  revert hα
  refine ZFSet.inductionOn x fun x ih hα ↦ ?_
  obtain ⟨z, hzx, hαz⟩ := lt_rank_iff.1 hα
  rcases hαz.lt_or_eq with hlt | rfl
  · obtain ⟨y, hyz, hyr⟩ := ih z hzx hlt
    exact ⟨y, mem_transitiveClosure_of_mem_of_mem hyz hzx, hyr⟩
  · exact ⟨z, mem_transitiveClosure_of_mem hzx, rfl⟩

/-- Every ordinal strictly below the rank of a transitive set `t` is realized as the rank of some
element of `t`. -/
theorem IsTransitive.exists_mem_rank_eq {t : ZFSet.{u}} (ht : t.IsTransitive) {α : Ordinal.{u}}
    (hα : α < t.rank) : ∃ y ∈ t, y.rank = α :=
  ht.transitiveClosure_eq ▸ exists_mem_transitiveClosure_rank_eq hα

/-- The cardinality of `x.rank` is bounded above by the cardinality of `x.transitiveClosure`. -/
theorem card_rank_le_card_transitiveClosure (x : ZFSet.{u}) :
    x.rank.card ≤ x.transitiveClosure.card := by
  classical
  choose g hg_mem hg_rank using fun a : Set.Iio x.rank ↦
    exists_mem_transitiveClosure_rank_eq a.property
  have hinj : Function.Injective (fun a : Set.Iio x.rank ↦
      (⟨g a, hg_mem a⟩ : x.transitiveClosure)) := by
    intro a b hab
    apply Subtype.ext
    have hgab : g a = g b := congrArg Subtype.val hab
    rw [← hg_rank a, ← hg_rank b, hgab]
  have hle := Cardinal.mk_le_of_injective hinj
  rwa [Ordinal.cardinalMk_Iio, cardinalMk_coe_sort, Cardinal.lift_le] at hle

/-- Ordinal rank is strictly bounded below `ω₁` on a collection `K` of ZFC sets if and only if `K`
is contained in some countable von Neumann stage `V_ β` with `β < ω₁`. -/
theorem boundedRankOn_rank_iff_subset_vonNeumann {K : Set ZFSet.{u}} :
    TauCeti.BoundedRankOn ZFSet.rank K ↔ ∃ β < Ordinal.omega 1, K ⊆ (V_ β : Set ZFSet.{u}) := by
  rw [TauCeti.boundedRankOn_iff]
  refine exists_congr fun β ↦ and_congr_right' ?_
  simp [Set.subset_def, mem_vonNeumann]

end RankAndBounds

section Omega

/-- For every natural number `n`, `PSet.ofNat n` represents `(n : Ordinal).toZFSet`. -/
@[simp]
theorem mk_ofNat_eq_toZFSet (n : ℕ) :
    ZFSet.mk (PSet.ofNat n) = (n : Ordinal.{u}).toZFSet := by
  induction n with
  | zero =>
    change (∅ : ZFSet.{u}) = ((0 : ℕ) : Ordinal.{u}).toZFSet
    rw [Nat.cast_zero, Ordinal.toZFSet_zero]
  | succ n ih =>
    change insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n)) =
      ((n + 1 : ℕ) : Ordinal.{u}).toZFSet
    rw [ih, Nat.cast_add_one, Ordinal.toZFSet_add_one]

/-- `ZFSet.omega` coincides with the von Neumann ordinal `(Ordinal.omega0).toZFSet`. -/
theorem omega_eq_toZFSet_omega0 :
    ZFSet.omega.{u} = (Ordinal.omega0 : Ordinal.{u}).toZFSet := by
  ext x
  rw [Ordinal.mem_toZFSet_iff]
  refine Quotient.inductionOn x fun p ↦ ?_
  change p ∈ PSet.omega ↔ ∃ a < Ordinal.omega0, a.toZFSet = ZFSet.mk p
  rw [PSet.omega, PSet.mem_def]
  refine ⟨fun ⟨⟨n⟩, hp⟩ ↦ ⟨n, Ordinal.lt_omega0.2 ⟨n, rfl⟩,
    (mk_ofNat_eq_toZFSet n).symm.trans (ZFSet.sound hp).symm⟩, fun ⟨a, ha, hax⟩ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
  exact ⟨⟨n⟩, ZFSet.exact ((mk_ofNat_eq_toZFSet n).trans hax).symm⟩

/-- The ordinal rank of `ZFSet.omega` is `Ordinal.omega0`. -/
@[simp]
theorem rank_omega : ZFSet.omega.{u}.rank = Ordinal.omega0 := by
  rw [omega_eq_toZFSet_omega0, Ordinal.rank_toZFSet]

/-- `ZFSet.omega` is a von Neumann ordinal. -/
@[simp]
theorem isOrdinal_omega : ZFSet.omega.{u}.IsOrdinal :=
  omega_eq_toZFSet_omega0 ▸ isOrdinal_toZFSet Ordinal.omega0

/-- `ZFSet.omega` is a transitive ZFC set. -/
@[simp]
theorem isTransitive_omega : ZFSet.omega.{u}.IsTransitive :=
  isOrdinal_omega.isTransitive

end Omega

end ZFSet
