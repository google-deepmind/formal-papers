module

public import PaperLib.Algebra.Quandle.Composition
public import PaperLib.Algebra.Quandle.CycleStructure
public import PaperLib.GroupTheory.Perm.FirstReturn.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Cycle Profiles, Hayashi's Conjecture, and Latin Criteria for Finite Quandles

This module develops right and left translation permutations on racks and quandles, the
permutation-tuple characterization of quandles, list-ordered cycle profiles and injectivity
patterns of finite connected quandles, the equivalence between `Quandle.IsHayashi` and the
canonical predicate `Quandle.HayashiConjecture` from `PaperLib.Algebra.Quandle.CycleStructure`,
and the Lages--Lopes--Vojtěchovský theorem that strictly increasing profiles force a quandle to
be Latin.

## Main declarations

- `Rack.rightTrans`, `Shelf.leftTrans`, `Quandle.equivRightTrans`: right and left translations
  in a rack/quandle and the canonical equivalence between `Quandle X` and quandle-compatible
  families of permutations `X → Equiv.Perm X`.
- `Equiv.Perm.cycleLengths`, `Function.injectivityPattern`, `Quandle.pointCycleLengths`,
  `Quandle.profile`, `Quandle.injectivityPattern`, `Rack.IsConnected.pointCycleLengths_eq`,
  `Rack.IsConnected.injectivityPattern_leftTrans_eq`: cycle-length profiles and left-translation
  injectivity patterns on finite connected quandles.
- `Quandle.IsHayashi`, `Quandle.isHayashi_iff_hasRegularCycle`,
  `Quandle.hayashiConjecture_iff_forall_isHayashi`: equivalence between divisibility in the
  ordered profile list and Hayashi's regular-cycle conjecture `Quandle.HayashiConjecture`.
- `Shelf.isLatin_of_strictMono_profile`: every finite connected quandle whose profile is strictly
  increasing is Latin (Lages--Lopes--Vojtěchovský).

## Formalization notes

None.

## References

* António Lages, Pedro Lopes, *On a Conjecture by Hayashi on Finite Connected Quandles*,
  arXiv:2405.11660 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Quandles Finset

/-! ### Right and Left Translations and Permutation Families -/

namespace Rack

variable {R : Type*} [Rack R]

/-- Right translation permutation `y ↦ x ◃ y` (which equals `y * x` in right-quandle notation)
induced by `x : R` as an element of `Equiv.Perm R`. -/
def rightTrans (x : R) : Equiv.Perm R :=
  (innerAut x).toEquiv

/-- Definitional unfolding of `Rack.rightTrans`. -/
theorem rightTrans_def (x : R) : rightTrans x = (innerAut x).toEquiv :=
  rfl

/-- Evaluation of `Rack.rightTrans x` at `y : R`. -/
@[simp, grind =] theorem rightTrans_apply (x y : R) : rightTrans x y = x ◃ y :=
  rfl

/-- Evaluation of `(Rack.rightTrans x).symm` at `y : R`. -/
@[simp, grind =] theorem rightTrans_symm_apply (x y : R) : (rightTrans x).symm y = x ◃⁻¹ y :=
  rfl

/-- Evaluation of `(Rack.rightTrans x)⁻¹` at `y : R`. -/
@[simp] theorem rightTrans_inv_apply (x y : R) : (rightTrans x)⁻¹ y = x ◃⁻¹ y :=
  rfl

/-- Conjugating `Rack.rightTrans x` by a rack automorphism `α : R ≃◃ R` yields
`Rack.rightTrans (α x)`. -/
theorem conj_rightTrans (α : R ≃◃ R) (x : R) :
    α.toEquiv * rightTrans x * α.toEquiv⁻¹ = rightTrans (α x) := by
  ext y
  simp

/-- Self-distributivity expressed via conjugation of `Rack.rightTrans`. -/
theorem rightTrans_act (x y : R) :
    rightTrans (x ◃ y) = rightTrans x * rightTrans y * (rightTrans x)⁻¹ :=
  (conj_rightTrans (innerAut x) y).symm

/-- Fixed-point characterization `R_j(i) = i → R_i R_j = R_j R_i` for right translations. -/
theorem commute_rightTrans_of_fixed {x y : R} (h : rightTrans y x = x) :
    rightTrans x * rightTrans y = rightTrans y * rightTrans x := by
  have hconj := rightTrans_act y x
  rw [rightTrans_apply] at h
  rw [h] at hconj
  exact eq_mul_inv_iff_mul_eq.mp hconj

end Rack

namespace Shelf

/-- Left translation map `y ↦ y ◃ x` (which equals `x * y` in right-quandle notation)
induced by `x : S`. -/
def leftTrans {S : Type*} [Shelf S] (x : S) : S → S :=
  fun y ↦ y ◃ x

/-- Definitional unfolding of `Shelf.leftTrans`. -/
theorem leftTrans_def {S : Type*} [Shelf S] (x : S) :
    leftTrans x = fun y : S ↦ y ◃ x :=
  rfl

/-- Evaluation of `Shelf.leftTrans x` at `y : S`. -/
@[simp, grind =] theorem leftTrans_apply {S : Type*} [Shelf S] (x y : S) :
    leftTrans x y = y ◃ x :=
  rfl

/-- Conjugation covariance of `Shelf.leftTrans` under a rack automorphism `α : R ≃◃ R`. -/
theorem conj_leftTrans {R : Type*} [Rack R] (α : R ≃◃ R) (x : R) :
    leftTrans (α x) = α.toEquiv ∘ leftTrans x ∘ α.toEquiv.symm := by
  ext y
  simp

end Shelf

namespace Quandle

/-- Every element `x` of a quandle `Q` is fixed by `Rack.rightTrans x`. -/
@[grind =] theorem rightTrans_self {Q : Type*} [Quandle Q] (x : Q) :
    Rack.rightTrans x x = x :=
  Quandle.fix (x := x)

/-- Every element `x` of a quandle `Q` is fixed by `Shelf.leftTrans x`. -/
@[grind =] theorem leftTrans_self {Q : Type*} [Quandle Q] (x : Q) :
    Shelf.leftTrans x x = x :=
  Quandle.fix (x := x)

/-- Two `Quandle` structures on the same carrier `X` with the same action `◃` are equal. -/
theorem ext_act {X : Type*} {q₁ q₂ : Quandle X}
    (h : @Shelf.act X q₁.toShelf = @Shelf.act X q₂.toShelf) : q₁ = q₂ := by
  have hinv : @Rack.invAct X q₁.toRack = @Rack.invAct X q₂.toRack := by
    funext x y
    apply (@Rack.left_cancel X q₁.toRack x).mp
    rw [@Rack.act_invAct_eq X q₁.toRack x y]
    exact (@Rack.act_invAct_eq X q₂.toRack x y).symm.trans
      (congrFun (congrFun h x) (@Rack.invAct X q₂.toRack x y)).symm
  cases q₁; cases q₂
  rename_i r₁ _ r₂ _
  cases r₁; cases r₂
  rename_i s₁ _ _ _ _ s₂ _ _ _ _
  cases s₁; cases s₂
  subst h hinv
  rfl

/-- Canonical equivalence between quandle structures on `X` and assignments `R : X → Equiv.Perm X`
satisfying `R (R i j) = R i * R j * (R i)⁻¹` and `R i i = i` for all `i, j : X`. -/
def equivRightTrans (X : Type*) :
    Quandle X ≃
      { R : X → Equiv.Perm X //
        (∀ i j : X, R (R i j) = R i * R j * (R i)⁻¹) ∧ (∀ i : X, R i i = i) } where
  toFun q :=
    ⟨@Rack.rightTrans X q.toRack,
      fun i j ↦ @Rack.rightTrans_act X q.toRack i j,
      fun i ↦ @Quandle.rightTrans_self X q i⟩
  invFun R :=
    { act := fun i j ↦ R.val i j
      self_distrib := fun {i j k} ↦ by
        have h := DFunLike.congr_fun (R.property.1 i j) (R.val i k)
        simpa [Equiv.Perm.mul_apply] using h.symm
      invAct := fun i j ↦ (R.val i).symm j
      left_inv := fun i j ↦ (R.val i).symm_apply_apply j
      right_inv := fun i j ↦ (R.val i).apply_symm_apply j
      fix := fun {i} ↦ R.property.2 i }
  left_inv q := ext_act rfl
  right_inv R := Subtype.ext <| funext fun i ↦ Equiv.Perm.ext fun j ↦ rfl

end Quandle

/-! ### Permutation Cycle Lengths, Injectivity Patterns, and Connected Quandle Profiles -/

namespace Equiv.Perm

section CycleLengths

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The nondecreasing list of cycle lengths (including `1`-cycles for fixed points) of a
permutation `σ : Equiv.Perm α`. -/
def cycleLengths (σ : Perm α) : List ℕ :=
  σ.partition.parts.sort

/-- Definitional unfolding of `Equiv.Perm.cycleLengths`. -/
theorem cycleLengths_def (σ : Perm α) : σ.cycleLengths = σ.partition.parts.sort :=
  rfl

/-- Membership characterization for `Equiv.Perm.cycleLengths`. -/
@[simp, grind =] theorem mem_cycleLengths {σ : Perm α} {n : ℕ} :
    n ∈ σ.cycleLengths ↔ n ∈ σ.partition.parts :=
  Multiset.mem_sort _

/-- Every entry in `Equiv.Perm.cycleLengths σ` is positive. -/
theorem pos_of_mem_cycleLengths {σ : Perm α} {n : ℕ} (hn : n ∈ σ.cycleLengths) : 0 < n :=
  σ.partition.parts_pos (mem_cycleLengths.mp hn)

/-- The sum of `Equiv.Perm.cycleLengths σ` equals `Fintype.card α`. -/
@[simp, grind =] theorem sum_cycleLengths (σ : Perm α) :
    σ.cycleLengths.sum = Fintype.card α := by
  rw [cycleLengths_def, ← Multiset.sum_coe, Multiset.sort_eq, σ.partition.parts_sum]

/-- `Equiv.Perm.cycleLengths σ` is sorted in nondecreasing order. -/
theorem pairwise_le_cycleLengths (σ : Perm α) : σ.cycleLengths.Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

/-- `Equiv.Perm.cycleLengths σ` is `SortedLE`. -/
theorem sortedLE_cycleLengths (σ : Perm α) : σ.cycleLengths.SortedLE :=
  List.sortedLE_iff_pairwise.mpr (pairwise_le_cycleLengths σ)

/-- On a nonempty finite type, `Equiv.Perm.cycleLengths σ` is nonempty. -/
theorem cycleLengths_ne_nil [Nonempty α] (σ : Perm α) : σ.cycleLengths ≠ [] := by
  intro h
  have hsum := σ.sum_cycleLengths
  rw [h, List.sum_nil] at hsum
  exact Fintype.card_ne_zero hsum.symm

/-- Conjugate permutations have identical `Equiv.Perm.cycleLengths`. -/
@[simp] theorem cycleLengths_conj (σ τ : Perm α) :
    (τ * σ * τ⁻¹).cycleLengths = σ.cycleLengths := by
  have hconj : IsConj σ (τ * σ * τ⁻¹) := isConj_iff.mpr ⟨τ, rfl⟩
  rw [cycleLengths_def, cycleLengths_def, partition_eq_of_isConj.mp hconj]

/-- The number of `1`s in `Equiv.Perm.cycleLengths σ` equals the number of fixed points of `σ`. -/
theorem count_one_cycleLengths (σ : Perm α) :
    σ.cycleLengths.count 1 = Fintype.card (Function.fixedPoints σ) := by
  rw [cycleLengths_def, ← Multiset.coe_count, Multiset.sort_eq, parts_partition,
    Multiset.count_add, Multiset.count_replicate_self, σ.card_fixedPoints, σ.sum_cycleType]
  have h0 : σ.cycleType.count 1 = 0 :=
    Multiset.count_eq_zero.mpr fun h ↦ absurd (two_le_of_mem_cycleType h) (by decide)
  rw [h0, zero_add]

/-- The multiset of cardinalities of cycle orbits `σ.orbitsFinset` equals `σ.partition.parts`. -/
theorem orbitsFinset_card_multiset_eq_parts (σ : Perm α) :
    σ.orbitsFinset.val.map Finset.card = σ.partition.parts := by
  rw [parts_partition, cycleType_def]
  have hsplit : σ.orbitsFinset =
      (σ.orbitsFinset.filter (fun O ↦ 2 ≤ O.card)) ∪
        (σ.orbitsFinset.filter (fun O ↦ ¬ 2 ≤ O.card)) :=
    (Finset.filter_union_filter_not_eq (fun O : Finset α ↦ 2 ≤ O.card) σ.orbitsFinset).symm
  have hdisj : _root_.Disjoint (σ.orbitsFinset.filter (fun O : Finset α ↦ 2 ≤ O.card))
      (σ.orbitsFinset.filter (fun O : Finset α ↦ ¬ 2 ≤ O.card)) :=
    Finset.disjoint_filter_filter_not _ _ _
  rw [← Finset.disjUnion_eq_union _ _ hdisj] at hsplit
  rw [hsplit, Finset.disjUnion_val, Multiset.map_add]
  congr 1
  · have himg : σ.orbitsFinset.filter (fun O ↦ 2 ≤ O.card) =
        σ.cycleFactorsFinset.image supportFinset := by
      ext O
      simp only [Finset.mem_filter, mem_orbitsFinset, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, rfl⟩, hcard⟩
        have hx : x ∈ σ.supportFinset := by
          by_contra hx
          rw [permOrbit_eq_singleton_of_notMem_support hx, Finset.card_singleton] at hcard
          exact absurd hcard (by decide)
        exact ⟨σ.cycleOf x, σ.cycleOf_mem_cycleFactorsFinset_iff.mpr hx,
          (permOrbit_eq_support_cycleOf hx).symm⟩
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨hc_cyc, _⟩ := mem_cycleFactorsFinset_iff.mp hc
        obtain ⟨x, hx⟩ := hc_cyc.nonempty_supportFinset
        have hcx : c = σ.cycleOf x := σ.cycle_is_cycleOf hx hc
        have hx_supp : x ∈ σ.supportFinset :=
          σ.cycleOf_mem_cycleFactorsFinset_iff.mp (hcx ▸ hc)
        rw [hcx, ← permOrbit_eq_support_cycleOf hx_supp]
        refine ⟨⟨x, rfl⟩, ?_⟩
        rw [permOrbit_eq_support_cycleOf hx_supp, ← hcx]
        exact hc_cyc.two_le_card_supportFinset
    rw [himg, Finset.image_val, Multiset.dedup_eq_self.mpr ?_, Multiset.map_map]
    rw [Multiset.nodup_map_iff_inj_on σ.cycleFactorsFinset.nodup]
    intro c₁ hc₁ c₂ hc₂ hsup
    obtain ⟨hc₁_cyc, _⟩ := mem_cycleFactorsFinset_iff.mp hc₁
    obtain ⟨x, hx⟩ := hc₁_cyc.nonempty_supportFinset
    exact (σ.cycle_is_cycleOf hx hc₁).trans (σ.cycle_is_cycleOf (hsup ▸ hx) hc₂).symm
  · have hfix : σ.orbitsFinset.filter (fun O ↦ ¬ 2 ≤ O.card) =
        (Finset.univ \ σ.supportFinset).image singleton := by
      ext O
      simp only [Finset.mem_filter, mem_orbitsFinset, Finset.mem_image, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, rfl⟩, hcard⟩
        have hx : x ∉ σ.supportFinset := fun h ↦
          hcard ((permOrbit_eq_support_cycleOf h).symm ▸
            (isCycle_cycleOf _ (mem_supportFinset_iff.mp h)).two_le_card_supportFinset)
        exact ⟨x, hx, (permOrbit_eq_singleton_of_notMem_support hx).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, permOrbit_eq_singleton_of_notMem_support hx⟩, by simp⟩
    rw [hfix, Finset.image_val, Multiset.dedup_eq_self.mpr ?_, Multiset.map_map]
    · have hconst : ((Finset.univ \ σ.supportFinset).val.map (Finset.card ∘ singleton)) =
          (Finset.univ \ σ.supportFinset).val.map (fun _ ↦ 1) := by
        apply Multiset.map_congr rfl
        intro x _
        simp
      rw [hconst, Multiset.map_const', Finset.card_val,
        Finset.card_sdiff_of_subset (Finset.subset_univ σ.supportFinset), Finset.card_univ]
    · rw [Multiset.nodup_map_iff_inj_on (Finset.univ \ σ.supportFinset).nodup]
      intro x _ y _ hxy
      exact Finset.singleton_injective hxy

/-- Every cycle orbit cardinality `(σ.permOrbit x).card` appears in `σ.cycleLengths`. -/
theorem card_permOrbit_mem_cycleLengths (σ : Perm α) (x : α) :
    (σ.permOrbit x).card ∈ σ.cycleLengths := by
  rw [mem_cycleLengths, ← σ.orbitsFinset_card_multiset_eq_parts, Multiset.mem_map]
  exact ⟨σ.permOrbit x, σ.permOrbit_mem_orbitsFinset x, rfl⟩

/-- When `σ.cycleLengths` is strictly increasing (`SortedLT`), two cycle orbits of `σ` with the
same cardinality are equal. -/
theorem permOrbit_eq_of_card_eq_of_sortedLT {σ : Perm α} (hstrict : σ.cycleLengths.SortedLT)
    {x y : α} (hcard : (σ.permOrbit x).card = (σ.permOrbit y).card) :
    σ.permOrbit x = σ.permOrbit y := by
  have hnodup : σ.partition.parts.Nodup := by
    rw [← (σ.partition.parts).sort_eq (· ≤ ·)]
    exact Multiset.coe_nodup.mpr hstrict.nodup
  rw [← σ.orbitsFinset_card_multiset_eq_parts] at hnodup
  exact Multiset.inj_on_of_nodup_map hnodup _ (σ.permOrbit_mem_orbitsFinset x) _
    (σ.permOrbit_mem_orbitsFinset y) hcard

end CycleLengths

end Equiv.Perm

namespace Function

section InjectivityPattern

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The injectivity pattern of a self-map `f : α → α`: the multiset of fiber cardinalities
`#{x : α | f x = y}` as `y` ranges over `α`, sorted in nondecreasing order. -/
def injectivityPattern (f : α → α) : List ℕ :=
  (Finset.univ.val.map fun y : α ↦ #{x : α | f x = y}).sort

/-- Definitional unfolding of `Function.injectivityPattern`. -/
theorem injectivityPattern_def (f : α → α) :
    injectivityPattern f = (Finset.univ.val.map fun y : α ↦ #{x : α | f x = y}).sort :=
  rfl

/-- Membership characterization for `Function.injectivityPattern f`. -/
@[simp, grind =] theorem mem_injectivityPattern {f : α → α} {m : ℕ} :
    m ∈ injectivityPattern f ↔ ∃ y : α, #{x : α | f x = y} = m := by
  simp [injectivityPattern_def]

/-- `Function.injectivityPattern f` is sorted in nondecreasing order. -/
theorem pairwise_le_injectivityPattern (f : α → α) :
    (injectivityPattern f).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

/-- Every entry in `Function.injectivityPattern f` is bounded above by `k` iff every fiber of
`f` has cardinality at most `k`. -/
theorem forall_le_injectivityPattern_iff (f : α → α) (k : ℕ) :
    (∀ m ∈ injectivityPattern f, m ≤ k) ↔ ∀ y : α, #{x : α | f x = y} ≤ k := by
  simp only [mem_injectivityPattern, forall_exists_index, forall_apply_eq_imp_iff]

/-- Conjugating `f : α → α` by a permutation `σ : Equiv.Perm α` preserves its
`Function.injectivityPattern`. -/
@[simp] theorem injectivityPattern_conj (σ : Equiv.Perm α) (f : α → α) :
    injectivityPattern (σ ∘ f ∘ σ.symm) = injectivityPattern f := by
  rw [injectivityPattern_def, injectivityPattern_def]
  congr 1
  have huniv : Finset.univ.val = Finset.univ.val.map σ := by
    simp
  conv_lhs => rw [huniv, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro y _
  refine Finset.card_nbij' (fun x ↦ σ.symm x) (fun z ↦ σ z) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, σ.injective hx.2⟩
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ _, by simp [hz.2]⟩
  · intro x _
    exact σ.apply_symm_apply x
  · intro z _
    exact σ.symm_apply_apply z

end InjectivityPattern

end Function

namespace Rack

/-- In a connected quandle `Q`, all right translations `Rack.rightTrans x` are conjugate in
`Equiv.Perm Q`. -/
theorem IsConnected.rightTrans_isConj {Q : Type*} [Quandle Q]
    (hconn : IsConnected Q) (x y : Q) :
    IsConj (rightTrans x) (rightTrans y) := by
  obtain ⟨g, hg⟩ := (isConnected_iff.mp hconn).2 x y
  change g.val x = y at hg
  rw [isConj_iff]
  refine ⟨g.val.toEquiv, ?_⟩
  rw [conj_rightTrans g.val x, hg]

end Rack

namespace Quandle

section Profile

variable {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]

/-- The sorted list of cycle lengths of `Rack.rightTrans x` at `x : Q`. -/
def pointCycleLengths (x : Q) : List ℕ :=
  (Rack.rightTrans x).cycleLengths

/-- Definitional unfolding of `Quandle.pointCycleLengths`. -/
theorem pointCycleLengths_def (x : Q) : pointCycleLengths x = (Rack.rightTrans x).cycleLengths :=
  rfl

end Profile

end Quandle

namespace Rack

section ProfileConnected

variable {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]

/-- In a connected quandle `Q`, all right translations have the same cycle lengths. -/
theorem IsConnected.pointCycleLengths_eq (hconn : IsConnected Q) (x y : Q) :
    Quandle.pointCycleLengths x = Quandle.pointCycleLengths y := by
  obtain ⟨τ, hτ⟩ := isConj_iff.mp (hconn.rightTrans_isConj x y)
  rw [Quandle.pointCycleLengths_def, Quandle.pointCycleLengths_def, ← hτ,
    Equiv.Perm.cycleLengths_conj]

/-- In a connected quandle `Q`, all left translations have the same injectivity pattern. -/
theorem IsConnected.injectivityPattern_leftTrans_eq
    (hconn : IsConnected Q) (x y : Q) :
    Function.injectivityPattern (Shelf.leftTrans x) =
      Function.injectivityPattern (Shelf.leftTrans y) := by
  obtain ⟨g, hg⟩ := (isConnected_iff.mp hconn).2 x y
  change g.val x = y at hg
  have hconj := Shelf.conj_leftTrans g.val x
  rw [hg] at hconj
  rw [hconj, Function.injectivityPattern_conj]

end ProfileConnected

end Rack

namespace Quandle

section Profile

variable {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]

variable (Q) in
/-- The cycle-length profile `(ℓ₁, …, ℓ_c)` (ordered nondecreasingly, `1 = ℓ₁ ≤ … ≤ ℓ_c`)
of a finite connected quandle `Q`. -/
noncomputable def profile (hconn : Rack.IsConnected Q) : List ℕ :=
  pointCycleLengths (Classical.choice hconn.1)

/-- `Quandle.pointCycleLengths x` agrees with `Quandle.profile Q hconn` for every `x : Q`. -/
@[grind =] theorem pointCycleLengths_eq_profile (hconn : Rack.IsConnected Q) (x : Q) :
    pointCycleLengths x = profile Q hconn :=
  hconn.pointCycleLengths_eq x (Classical.choice hconn.1)

/-- Every entry of `Quandle.profile Q hconn` is positive. -/
theorem pos_of_mem_profile {hconn : Rack.IsConnected Q} {ℓ : ℕ} (hℓ : ℓ ∈ profile Q hconn) :
    0 < ℓ := by
  obtain ⟨x⟩ := hconn.1
  rw [← pointCycleLengths_eq_profile hconn x] at hℓ
  exact Equiv.Perm.pos_of_mem_cycleLengths hℓ

/-- The sum of the entries in `Quandle.profile Q hconn` equals `Fintype.card Q`. -/
@[simp, grind =] theorem sum_profile (hconn : Rack.IsConnected Q) :
    (profile Q hconn).sum = Fintype.card Q := by
  obtain ⟨x⟩ := hconn.1
  rw [← pointCycleLengths_eq_profile hconn x, pointCycleLengths_def, Equiv.Perm.sum_cycleLengths]

/-- `Quandle.profile Q hconn` is sorted in nondecreasing order (`1 = ℓ₁ ≤ … ≤ ℓ_c`). -/
theorem pairwise_le_profile (hconn : Rack.IsConnected Q) :
    (profile Q hconn).Pairwise (· ≤ ·) := by
  obtain ⟨x⟩ := hconn.1
  rw [← pointCycleLengths_eq_profile hconn x, pointCycleLengths_def]
  exact Equiv.Perm.pairwise_le_cycleLengths _

/-- `Quandle.profile Q hconn` is `SortedLE`. -/
theorem sortedLE_profile (hconn : Rack.IsConnected Q) : (profile Q hconn).SortedLE :=
  List.sortedLE_iff_pairwise.mpr (pairwise_le_profile hconn)

/-- The profile of a finite connected quandle is nonempty (`c ≥ 1`). -/
theorem profile_ne_nil (hconn : Rack.IsConnected Q) : profile Q hconn ≠ [] := by
  obtain ⟨x⟩ := hconn.1
  have : Nonempty Q := ⟨x⟩
  rw [← pointCycleLengths_eq_profile hconn x, pointCycleLengths_def]
  exact Equiv.Perm.cycleLengths_ne_nil _

/-- `1` always belongs to `Quandle.profile Q hconn` (since `x ◃ x = x`). -/
theorem one_mem_profile (hconn : Rack.IsConnected Q) : 1 ∈ profile Q hconn := by
  obtain ⟨x⟩ := hconn.1
  rw [← pointCycleLengths_eq_profile hconn x, pointCycleLengths_def, Equiv.Perm.mem_cycleLengths]
  have hcnt : 0 < (Rack.rightTrans x).cycleLengths.count 1 := by
    rw [Equiv.Perm.count_one_cycleLengths, Fintype.card_pos_iff]
    exact ⟨⟨x, rightTrans_self x⟩⟩
  exact Equiv.Perm.mem_cycleLengths.mp (List.count_pos_iff.mp hcnt)

/-- The first element of `Quandle.profile Q hconn` is `1`. -/
@[simp, grind =] theorem head_profile_eq_one (hconn : Rack.IsConnected Q) :
    (profile Q hconn).head (profile_ne_nil hconn) = 1 := by
  rw [List.head_eq_getElem]
  obtain ⟨i, hi, hi1⟩ := List.mem_iff_getElem.mp (one_mem_profile hconn)
  have hle : (profile Q hconn)[0] ≤ (profile Q hconn)[i] := by
    by_cases hi0 : i = 0
    · subst hi0; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp (pairwise_le_profile hconn)) 0 i
        (List.length_pos_of_ne_nil (profile_ne_nil hconn)) hi (Nat.pos_of_ne_zero hi0)
  have hpos : 0 < (profile Q hconn)[0] := pos_of_mem_profile (List.getElem_mem _)
  omega

/-- Every entry of `Quandle.profile Q hconn` divides the last (maximum) entry of the profile
iff it divides `(profile Q hconn).getLast (profile_ne_nil hconn)`. -/
def IsHayashi (hconn : Rack.IsConnected Q) : Prop :=
  ∀ ℓ ∈ profile Q hconn, ℓ ∣ (profile Q hconn).getLast (profile_ne_nil hconn)

/-- Definitional unfolding of `Quandle.IsHayashi`. -/
theorem isHayashi_def (hconn : Rack.IsConnected Q) :
    IsHayashi hconn =
      ∀ ℓ ∈ profile Q hconn, ℓ ∣ (profile Q hconn).getLast (profile_ne_nil hconn) :=
  rfl

/-- Index-wise characterization of `Quandle.IsHayashi`. -/
theorem isHayashi_iff (hconn : Rack.IsConnected Q) :
    IsHayashi hconn ↔
      ∀ i : Fin (profile Q hconn).length,
        (profile Q hconn)[i] ∣
          (profile Q hconn)[(profile Q hconn).length - 1]'
            (Nat.sub_lt (List.length_pos_of_ne_nil (profile_ne_nil hconn)) Nat.zero_lt_one) := by
  rw [isHayashi_def, List.getLast_eq_getElem]
  constructor
  · intro h i
    exact h _ (List.getElem_mem i.isLt)
  · intro h ℓ hℓ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hℓ
    exact h ⟨i, hi⟩

variable (Q) in
/-- The injectivity pattern of a finite connected quandle `Q`, defined as the common
`Function.injectivityPattern` of its left translations `Shelf.leftTrans x`. -/
noncomputable def injectivityPattern (hconn : Rack.IsConnected Q) : List ℕ :=
  Function.injectivityPattern (Shelf.leftTrans (Classical.choice hconn.1))

/-- `Function.injectivityPattern (Shelf.leftTrans x)` agrees with
`Quandle.injectivityPattern Q hconn` for every `x : Q`. -/
@[grind =] theorem injectivityPattern_leftTrans_eq (hconn : Rack.IsConnected Q) (x : Q) :
    Function.injectivityPattern (Shelf.leftTrans x) = injectivityPattern Q hconn :=
  hconn.injectivityPattern_leftTrans_eq x (Classical.choice hconn.1)

private lemma fullCycleType_rightTrans_eq_sort_toMultiset (x : Q) :
    (Rack.rightTrans x).cycleLengths =
      (Equiv.Perm.fullCycleType (Rack.act' x)).sort := by
  have hact : Rack.rightTrans x = Rack.act' x := Equiv.Perm.ext fun _ ↦ rfl
  rw [Equiv.Perm.cycleLengths_def, hact, Equiv.Perm.fullCycleType_def]

/-- `Quandle.IsHayashi hconn` holds iff `Rack.act' x` has a regular cycle (in the sense of
`Equiv.Perm.HasRegularCycle`) for every `x : Q` (or equivalently for some `x : Q`). -/
theorem isHayashi_iff_hasRegularCycle (hconn : Rack.IsConnected Q) :
    IsHayashi hconn ↔ ∀ x : Q, Equiv.Perm.HasRegularCycle (Rack.act' x) := by
  have h1 : ∀ x : Q, IsHayashi hconn ↔ Equiv.Perm.HasRegularCycle (Rack.act' x) := by
    intro x
    have hact : Rack.rightTrans x = Rack.act' x := Equiv.Perm.ext fun _ ↦ rfl
    have hprof : profile Q hconn = (Equiv.Perm.fullCycleType (Rack.act' x)).sort := by
      rw [← pointCycleLengths_eq_profile hconn x, pointCycleLengths_def,
        fullCycleType_rightTrans_eq_sort_toMultiset]
    have hmem_iff : ∀ ℓ : ℕ, ℓ ∈ profile Q hconn ↔ ℓ ∈ Equiv.Perm.fullCycleType (Rack.act' x) := by
      intro ℓ
      rw [hprof, Multiset.mem_sort]
    have hgetLast : (profile Q hconn).getLast (profile_ne_nil hconn) =
        (Equiv.Perm.fullCycleType (Rack.act' x)).sup := by
      apply le_antisymm
      · exact Multiset.le_sup ((hmem_iff _).mp (List.getLast_mem (profile_ne_nil hconn)))
      · refine Multiset.sup_le.mpr fun m hm ↦ ?_
        rw [← hmem_iff] at hm
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
        rw [List.getLast_eq_getElem (profile_ne_nil hconn)]
        have hlen : k ≤ (profile Q hconn).length - 1 := by omega
        rcases eq_or_lt_of_le hlen with heq | hlt
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp (pairwise_le_profile hconn)) k
            ((profile Q hconn).length - 1) hk
            (Nat.sub_lt (List.length_pos_of_ne_nil (profile_ne_nil hconn)) Nat.zero_lt_one) hlt
    rw [Equiv.Perm.hasRegularCycle_iff_max_cycle, ← hgetLast, isHayashi_def]
    constructor
    · intro h
      have hdvd1 : orderOf (Rack.act' x) ∣ (profile Q hconn).getLast (profile_ne_nil hconn) := by
        rw [← Equiv.Perm.lcm_parts_partition (Rack.act' x), ← Equiv.Perm.fullCycleType_def]
        exact Multiset.lcm_dvd.mpr fun m hm ↦ h m ((hmem_iff m).mpr hm)
      have hdvd2 : (profile Q hconn).getLast (profile_ne_nil hconn) ∣ orderOf (Rack.act' x) := by
        exact Equiv.Perm.dvd_of_mem_parts_partition
          (Equiv.Perm.fullCycleType_def (Rack.act' x) ▸
            (hmem_iff _).mp (List.getLast_mem (profile_ne_nil hconn)))
      exact Nat.dvd_antisymm hdvd2 hdvd1
    · intro hsup ℓ hℓ
      rw [hsup]
      exact Equiv.Perm.dvd_of_mem_parts_partition
        (Equiv.Perm.fullCycleType_def (Rack.act' x) ▸ (hmem_iff ℓ).mp hℓ)
  constructor
  · intro h x
    exact (h1 x).mp h
  · intro h
    obtain ⟨x⟩ := hconn.1
    exact (h1 x).mpr (h x)

end Profile

private lemma permCongr_zpow_apply {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α)
    (k : ℤ) (y : β) :
    ((Equiv.permCongr e σ) ^ k) y = e ((σ ^ k) (e.symm y)) := by
  induction k using Int.induction_on generalizing y with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, Equiv.permCongr_apply, e.symm_apply_apply,
      zpow_add_one, Equiv.Perm.mul_apply]
  | pred n ih =>
    have hinv : ∀ z : β, ((Equiv.permCongr e σ)⁻¹) z = e (σ⁻¹ (e.symm z)) := fun z ↦ by
      change (Equiv.permCongr e σ).symm z = e (σ.symm (e.symm z))
      rw [Equiv.symm_apply_eq, Equiv.permCongr_apply]
      simp
    rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih, e.symm_apply_apply, zpow_sub_one,
      Equiv.Perm.mul_apply]

private lemma sameCycle_permCongr {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (u v : β) :
    (Equiv.permCongr e σ).SameCycle u v ↔ σ.SameCycle (e.symm u) (e.symm v) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · exact (Equiv.eq_symm_apply e).mpr ((permCongr_zpow_apply e σ k u).symm.trans hk)
  · rw [permCongr_zpow_apply, hk, e.apply_symm_apply]

/-- Profile invariance under quandle equivalence `e : Q₁ ≃◃ Q₂`. -/
theorem profile_congr {Q₁ Q₂ : Type*} [Quandle Q₁] [Fintype Q₁] [DecidableEq Q₁]
    [Quandle Q₂] [Fintype Q₂] [DecidableEq Q₂]
    (e : Q₁ ≃◃ Q₂) (hconn₁ : Rack.IsConnected Q₁) (hconn₂ : Rack.IsConnected Q₂) :
    profile Q₁ hconn₁ = profile Q₂ hconn₂ := by
  obtain ⟨x⟩ := hconn₁.1
  rw [← pointCycleLengths_eq_profile hconn₁ x, ← pointCycleLengths_eq_profile hconn₂ (e x),
    pointCycleLengths_def, pointCycleLengths_def]
  have hconj : (Equiv.permCongr e.toEquiv) (Rack.rightTrans x) = Rack.rightTrans (e x) := by
    ext y
    simp
  rw [← hconj]
  have heq : ((Equiv.permCongr e.toEquiv) (Rack.rightTrans x)).partition.parts =
      (Rack.rightTrans x).partition.parts := by
    rw [← Equiv.Perm.orbitsFinset_card_multiset_eq_parts,
      ← Equiv.Perm.orbitsFinset_card_multiset_eq_parts]
    have horb : ((Equiv.permCongr e.toEquiv) (Rack.rightTrans x)).orbitsFinset =
        (Rack.rightTrans x).orbitsFinset.image (Finset.map e.toEquiv.toEmbedding) := by
      ext O
      simp only [Equiv.Perm.mem_orbitsFinset, Finset.mem_image]
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨(Rack.rightTrans x).permOrbit (e.symm y), ⟨e.symm y, rfl⟩, ?_⟩
        ext z
        simp only [Finset.mem_map, Equiv.Perm.mem_permOrbit, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact (sameCycle_permCongr e.toEquiv (Rack.rightTrans x) y (e w)).mpr
            (by simpa using hw)
        · intro hz
          exact ⟨e.symm z,
            (sameCycle_permCongr e.toEquiv (Rack.rightTrans x) y z).mp hz,
            e.apply_symm_apply z⟩
      · rintro ⟨O', ⟨z, rfl⟩, rfl⟩
        refine ⟨e z, ?_⟩
        ext w
        simp only [Finset.mem_map, Equiv.Perm.mem_permOrbit, Function.Embedding.coeFn_mk]
        constructor
        · intro hw
          exact ⟨e.symm w,
            by simpa using (sameCycle_permCongr e.toEquiv (Rack.rightTrans x) (e z) w).mp hw,
            e.apply_symm_apply w⟩
        · rintro ⟨u, hu, rfl⟩
          exact (sameCycle_permCongr e.toEquiv (Rack.rightTrans x) (e z) (e u)).mpr
            (by simpa using hu)
    rw [horb, Finset.image_val, Multiset.dedup_eq_self.mpr ?_, Multiset.map_map]
    · apply Multiset.map_congr rfl
      intro O _
      simp
    · rw [Multiset.nodup_map_iff_inj_on (Rack.rightTrans x).orbitsFinset.nodup]
      intro O₁ _ O₂ _ hO
      ext z
      have hz := Finset.ext_iff.mp hO (e z)
      simpa using hz
  rw [Equiv.Perm.cycleLengths_def, Equiv.Perm.cycleLengths_def, heq]

/-- `Quandle.IsHayashi` is invariant under quandle equivalence. -/
theorem isHayashi_congr {Q₁ Q₂ : Type*} [Quandle Q₁] [Fintype Q₁] [DecidableEq Q₁]
    [Quandle Q₂] [Fintype Q₂] [DecidableEq Q₂]
    (e : Q₁ ≃◃ Q₂) (hconn₁ : Rack.IsConnected Q₁) (hconn₂ : Rack.IsConnected Q₂) :
    IsHayashi hconn₁ ↔ IsHayashi hconn₂ := by
  have hp := profile_congr e hconn₁ hconn₂
  simp only [isHayashi_def, hp]

/-- Equivalence between the regular-cycle formulation `Quandle.HayashiConjecture.{u}` and
profile-list divisibility `Quandle.IsHayashi` across all finite connected quandles in `Type u`. -/
theorem hayashiConjecture_iff_forall_isHayashi.{u} :
    HayashiConjecture.{u} ↔
      ∀ (Q : Type u) [Quandle Q] [Fintype Q] [DecidableEq Q] (hconn : Rack.IsConnected Q),
        IsHayashi hconn := by
  rw [hayashiConjecture_iff.{u}]
  constructor
  · intro h Q _ _ _ hconn
    exact (isHayashi_iff_hasRegularCycle hconn).mpr (h Q hconn)
  · intro h Q _ hQ hconn x
    let _ := Fintype.ofFinite Q
    classical
    exact ((isHayashi_iff_hasRegularCycle hconn).mp (h Q hconn)) x

/-- Under `Quandle.HayashiConjecture.{0}`, `Quandle.IsHayashi` holds for finite connected
quandles in any universe `u`. -/
theorem HayashiConjecture.isHayashi (hH : HayashiConjecture.{0})
    {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q] (hconn : Rack.IsConnected Q) :
    IsHayashi hconn := by
  let e0 : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let qFin : Quandle (Fin (Fintype.card Q)) :=
    { act := fun a b ↦ e0 (e0.symm a ◃ e0.symm b)
      self_distrib := fun {a b c} ↦ by
        simp only [Equiv.symm_apply_apply]
        rw [Shelf.self_distrib]
      invAct := fun a b ↦ e0 (e0.symm a ◃⁻¹ e0.symm b)
      left_inv := fun a b ↦ by
        change e0 (e0.symm a ◃⁻¹ e0.symm (e0 (e0.symm a ◃ e0.symm b))) = b
        simp only [Equiv.symm_apply_apply]
        rw [Rack.left_inv, e0.apply_symm_apply]
      right_inv := fun a b ↦ by
        change e0 (e0.symm a ◃ e0.symm (e0 (e0.symm a ◃⁻¹ e0.symm b))) = b
        simp only [Equiv.symm_apply_apply]
        rw [Rack.right_inv, e0.apply_symm_apply]
      fix := fun {a} ↦ by
        rw [Quandle.fix, e0.apply_symm_apply] }
  let e : @ShelfEquiv Q (Fin (Fintype.card Q)) _ qFin.toShelf :=
    @ShelfEquiv.mk Q (Fin (Fintype.card Q)) _ qFin.toShelf e0 fun {a b} ↦ by
      change e0 (a ◃ b) = e0 (e0.symm (e0 a) ◃ e0.symm (e0 b))
      simp only [Equiv.symm_apply_apply]
  have hconn' : @Rack.IsConnected (Fin (Fintype.card Q)) qFin.toRack :=
    (@Rack.isConnected_congr Q (Fin (Fintype.card Q)) _ qFin.toRack e).mp hconn
  exact (@isHayashi_congr Q (Fin (Fintype.card Q)) _ _ _ qFin _ _ e hconn hconn').mpr
    ((isHayashi_iff_hasRegularCycle hconn').mpr (hH (Fin (Fintype.card Q)) hconn'))

end Quandle

/-! ### Lages--Lopes--Vojtěchovský Theorem: Strictly Increasing Profile Implies Latin -/

namespace Shelf

section StrictMonoLatin

private lemma fixedPoints_eq_singleton_of_strictMono {Q : Type*} [Quandle Q] [Fintype Q]
    [DecidableEq Q] (hconn : Rack.IsConnected Q) (hstrict : (Quandle.profile Q hconn).SortedLT)
    (x : Q) : Function.fixedPoints (Rack.rightTrans x) = {x} := by
  have hcnt : (Rack.rightTrans x).cycleLengths.count 1 = 1 := by
    have hp : (Rack.rightTrans x).cycleLengths = Quandle.profile Q hconn :=
      Quandle.pointCycleLengths_eq_profile hconn x
    rw [hp]
    cases hprof : Quandle.profile Q hconn with
    | nil => exact absurd hprof (Quandle.profile_ne_nil hconn)
    | cons a t =>
      have ha : a = 1 := by
        have hh := Quandle.head_profile_eq_one hconn
        simpa [hprof] using hh
      subst ha
      have hpair : (1 :: t).Pairwise (· < ·) :=
        List.sortedLT_iff_pairwise.mp (hprof ▸ hstrict)
      have hnot : 1 ∉ t := fun ht ↦ absurd ((List.pairwise_cons.mp hpair).1 1 ht) (lt_irrefl 1)
      simp [List.count_cons_self, List.count_eq_zero.mpr hnot]
  have hcard : Fintype.card (Function.fixedPoints (Rack.rightTrans x)) = 1 := by
    rw [← Equiv.Perm.count_one_cycleLengths, hcnt]
  ext y
  simp only [Function.mem_fixedPoints, Set.mem_singleton_iff]
  constructor
  · intro hy
    have hsub : Subsingleton (Function.fixedPoints (Rack.rightTrans x)) :=
      Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
    exact congrArg Subtype.val
      (@Subsingleton.elim _ hsub ⟨y, hy⟩ ⟨x, Quandle.rightTrans_self x⟩)
  · rintro rfl
    exact Quandle.rightTrans_self _

private lemma isFaithful_of_strictMono_profile {Q : Type*} [Quandle Q] [Fintype Q]
    [DecidableEq Q] (hconn : Rack.IsConnected Q) (hstrict : (Quandle.profile Q hconn).SortedLT) :
    Rack.IsFaithful Q := by
  rw [Rack.isFaithful_iff_injective_innerAut]
  intro x y hxy
  have hfix : y ∈ Function.fixedPoints (Rack.rightTrans x) := by
    change Rack.innerAut x y = y
    rw [hxy]
    exact Quandle.fix (x := y)
  rw [fixedPoints_eq_singleton_of_strictMono hconn hstrict x, Set.mem_singleton_iff] at hfix
  exact hfix.symm

private lemma stabilizer_commute_of_strictMono {Q : Type*} [Quandle Q] [Fintype Q]
    [DecidableEq Q] (hconn : Rack.IsConnected Q) (hstrict : (Quandle.profile Q hconn).SortedLT)
    (x : Q) (g₁ g₂ : MulAction.stabilizer (Rack.innerAutSubgroup Q) x) :
    g₁ * g₂ = g₂ * g₁ := by
  have hcomm_rt : ∀ g ∈ MulAction.stabilizer (Rack.innerAutSubgroup Q) x,
      g.val.toEquiv * Rack.rightTrans x = Rack.rightTrans x * g.val.toEquiv := by
    intro g hg
    rw [MulAction.mem_stabilizer_iff] at hg
    change g.val x = x at hg
    have hconj := Rack.conj_rightTrans g.val x
    rw [hg] at hconj
    calc g.val.toEquiv * Rack.rightTrans x
        = (g.val.toEquiv * Rack.rightTrans x * g.val.toEquiv⁻¹) * g.val.toEquiv := by group
      _ = Rack.rightTrans x * g.val.toEquiv := by rw [hconj]
  have hstrict_x : (Rack.rightTrans x).cycleLengths.SortedLT := by
    rwa [← Quandle.pointCycleLengths_def, Quandle.pointCycleLengths_eq_profile hconn x]
  let α₁ : Q ≃◃ Q := g₁.val.val
  let α₂ : Q ≃◃ Q := g₂.val.val
  have hcomm₁ : α₁.toEquiv * Rack.rightTrans x = Rack.rightTrans x * α₁.toEquiv :=
    hcomm_rt g₁.val g₁.property
  have hcomm₂ : α₂.toEquiv * Rack.rightTrans x = Rack.rightTrans x * α₂.toEquiv :=
    hcomm_rt g₂.val g₂.property
  ext y
  change (α₁.toEquiv * α₂.toEquiv) y = (α₂.toEquiv * α₁.toEquiv) y
  have horb₁ :
      (Rack.rightTrans x).permOrbit (α₁.toEquiv y) = (Rack.rightTrans x).permOrbit y := by
    apply Equiv.Perm.permOrbit_eq_of_card_eq_of_sortedLT hstrict_x
    have himg : (Rack.rightTrans x).permOrbit (α₁.toEquiv y) =
        ((Rack.rightTrans x).permOrbit y).image α₁.toEquiv := by
      ext z
      simp only [Equiv.Perm.mem_permOrbit, Finset.mem_image]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨(Rack.rightTrans x ^ k) y, ⟨k, rfl⟩, ?_⟩
        have hck := DFunLike.congr_fun (Commute.zpow_right hcomm₁ k) y
        simp only [Equiv.Perm.mul_apply] at hck
        exact hck.trans hk
      · rintro ⟨w, ⟨k, rfl⟩, rfl⟩
        have hck := DFunLike.congr_fun (Commute.zpow_right hcomm₁ k) y
        simp only [Equiv.Perm.mul_apply] at hck
        exact ⟨k, hck.symm⟩
    rw [himg, Finset.card_image_of_injective _ α₁.toEquiv.injective]
  have horb₂ :
      (Rack.rightTrans x).permOrbit (α₂.toEquiv y) = (Rack.rightTrans x).permOrbit y := by
    apply Equiv.Perm.permOrbit_eq_of_card_eq_of_sortedLT hstrict_x
    have himg : (Rack.rightTrans x).permOrbit (α₂.toEquiv y) =
        ((Rack.rightTrans x).permOrbit y).image α₂.toEquiv := by
      ext z
      simp only [Equiv.Perm.mem_permOrbit, Finset.mem_image]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨(Rack.rightTrans x ^ k) y, ⟨k, rfl⟩, ?_⟩
        have hck := DFunLike.congr_fun (Commute.zpow_right hcomm₂ k) y
        simp only [Equiv.Perm.mul_apply] at hck
        exact hck.trans hk
      · rintro ⟨w, ⟨k, rfl⟩, rfl⟩
        have hck := DFunLike.congr_fun (Commute.zpow_right hcomm₂ k) y
        simp only [Equiv.Perm.mul_apply] at hck
        exact ⟨k, hck.symm⟩
    rw [himg, Finset.card_image_of_injective _ α₂.toEquiv.injective]
  obtain ⟨a, ha⟩ := Equiv.Perm.mem_permOrbit.mp
    (horb₁ ▸ Equiv.Perm.self_mem_permOrbit (Rack.rightTrans x) (α₁.toEquiv y))
  obtain ⟨b, hb⟩ := Equiv.Perm.mem_permOrbit.mp
    (horb₂ ▸ Equiv.Perm.self_mem_permOrbit (Rack.rightTrans x) (α₂.toEquiv y))
  have hc₁ : α₁.toEquiv * (Rack.rightTrans x ^ b) = (Rack.rightTrans x ^ b) * α₁.toEquiv :=
    Commute.zpow_right hcomm₁ b
  have hc₂ : α₂.toEquiv * (Rack.rightTrans x ^ a) = (Rack.rightTrans x ^ a) * α₂.toEquiv :=
    Commute.zpow_right hcomm₂ a
  change α₁.toEquiv (α₂.toEquiv y) = α₂.toEquiv (α₁.toEquiv y)
  calc α₁.toEquiv (α₂.toEquiv y)
      = α₁.toEquiv ((Rack.rightTrans x ^ b) y) := by rw [hb]
    _ = (α₁.toEquiv * (Rack.rightTrans x ^ b)) y := rfl
    _ = ((Rack.rightTrans x ^ b) * α₁.toEquiv) y := by rw [hc₁]
    _ = (Rack.rightTrans x ^ b) (α₁.toEquiv y) := rfl
    _ = (Rack.rightTrans x ^ b) ((Rack.rightTrans x ^ a) y) := by rw [ha]
    _ = (Rack.rightTrans x ^ (b + a)) y := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
    _ = (Rack.rightTrans x ^ (a + b)) y := by rw [add_comm]
    _ = (Rack.rightTrans x ^ a) ((Rack.rightTrans x ^ b) y) := by
      rw [zpow_add, Equiv.Perm.mul_apply]
    _ = (Rack.rightTrans x ^ a) (α₂.toEquiv y) := by rw [hb]
    _ = ((Rack.rightTrans x ^ a) * α₂.toEquiv) y := rfl
    _ = (α₂.toEquiv * (Rack.rightTrans x ^ a)) y := by rw [hc₂]
    _ = α₂.toEquiv ((Rack.rightTrans x ^ a) y) := rfl
    _ = α₂.toEquiv (α₁.toEquiv y) := by rw [ha]

/-- **Lages--Lopes--Vojtěchovský Theorem**: any finite connected quandle `Q` whose profile is
strictly increasing (`1 = ℓ₁ < ℓ₂ < … < ℓ_c`) is a Latin quandle (`Shelf.IsLatin Q`). -/
theorem isLatin_of_strictMono_profile {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (hstrict : (Quandle.profile Q hconn).SortedLT) :
    IsLatin Q := by
  have hfaith : Rack.IsFaithful Q := isFaithful_of_strictMono_profile hconn hstrict
  rw [Rack.isFaithful_iff_injective_innerAut] at hfaith
  obtain ⟨x₀⟩ := hconn.1
  let G := Rack.innerAutSubgroup Q
  let H : Subgroup G := MulAction.stabilizer G x₀
  have hH_comm : ∀ a b : H, a * b = b * a :=
    stabilizer_commute_of_strictMono hconn hstrict x₀
  have hconj_inn : ∀ (α : Q ≃◃ Q) (w : Q),
      α * Rack.innerAut w * α⁻¹ = Rack.innerAut (α w) := by
    intro α w
    ext u
    change α (w ◃ α.symm u) = α w ◃ u
    rw [α.map_act, α.apply_symm_apply]
  have horb_eq : ∀ z : Q,
      (MulAction.orbit H z : Set Q) = ((Rack.rightTrans x₀).permOrbit z : Set Q) := by
    intro z
    ext w
    rw [Finset.mem_coe, Equiv.Perm.mem_permOrbit, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨h, hh⟩, rfl⟩
      let β : Q ≃◃ Q := h.val
      have hcomm_rt : β.toEquiv * Rack.rightTrans x₀ =
          Rack.rightTrans x₀ * β.toEquiv := by
        rw [MulAction.mem_stabilizer_iff] at hh
        change β x₀ = x₀ at hh
        have hc := Rack.conj_rightTrans β x₀
        rw [hh] at hc
        calc β.toEquiv * Rack.rightTrans x₀
            = (β.toEquiv * Rack.rightTrans x₀ * β.toEquiv⁻¹) * β.toEquiv := by
                simp only [mul_assoc, inv_mul_cancel, mul_one]
          _ = Rack.rightTrans x₀ * β.toEquiv := by rw [hc]
      have hstrict_x₀ : (Rack.rightTrans x₀).cycleLengths.SortedLT := by
        rwa [← Quandle.pointCycleLengths_def, Quandle.pointCycleLengths_eq_profile hconn x₀]
      have horb_z : (Rack.rightTrans x₀).permOrbit (β.toEquiv z) =
          (Rack.rightTrans x₀).permOrbit z := by
        apply Equiv.Perm.permOrbit_eq_of_card_eq_of_sortedLT hstrict_x₀
        have himg : (Rack.rightTrans x₀).permOrbit (β.toEquiv z) =
            ((Rack.rightTrans x₀).permOrbit z).image β.toEquiv := by
          ext u
          simp only [Equiv.Perm.mem_permOrbit, Finset.mem_image]
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨(Rack.rightTrans x₀ ^ k) z, ⟨k, rfl⟩, ?_⟩
            have hc_k := DFunLike.congr_fun (Commute.zpow_right hcomm_rt k) z
            simp only [Equiv.Perm.mul_apply] at hc_k
            exact hc_k.trans hk
          · rintro ⟨v, ⟨k, rfl⟩, rfl⟩
            have hc_k := DFunLike.congr_fun (Commute.zpow_right hcomm_rt k) z
            simp only [Equiv.Perm.mul_apply] at hc_k
            exact ⟨k, hc_k.symm⟩
        rw [himg, Finset.card_image_of_injective _ β.toEquiv.injective]
      exact Equiv.Perm.mem_permOrbit.mp
        (horb_z ▸ Equiv.Perm.self_mem_permOrbit (Rack.rightTrans x₀) (β.toEquiv z))
    · rintro ⟨k, rfl⟩
      let sH : H := ⟨⟨Rack.innerAut x₀, Rack.innerAut_mem_innerAutSubgroup x₀⟩,
        by change Rack.innerAut x₀ x₀ = x₀; exact Quandle.fix⟩
      have hsH_pow : ∀ (m : ℤ) (w : Q), (sH ^ m) • w = (Rack.rightTrans x₀ ^ m) w := by
        intro m
        induction m using Int.induction_on with
        | zero => intro w; rfl
        | succ n ih =>
          intro w
          rw [zpow_add_one, mul_smul, ih (sH • w), zpow_add_one, Equiv.Perm.mul_apply]
          rfl
        | pred n ih =>
          intro w
          rw [zpow_sub_one, mul_smul, ih (sH⁻¹ • w), zpow_sub_one, Equiv.Perm.mul_apply]
          rfl
      exact ⟨sH ^ k, hsH_pow k z⟩
  have hsame_orb_of_act_eq : ∀ {y₁ y₂ : Q}, y₁ ◃ x₀ = y₂ ◃ x₀ →
      (Rack.rightTrans x₀).SameCycle y₁ y₂ := by
    intro y₁ y₂ hy
    let h : G := ⟨(Rack.innerAut y₂)⁻¹ * Rack.innerAut y₁,
      G.mul_mem (G.inv_mem (Rack.innerAut_mem_innerAutSubgroup y₂))
        (Rack.innerAut_mem_innerAutSubgroup y₁)⟩
    have hh : h ∈ H := by
      change (Rack.innerAut y₂)⁻¹ (Rack.innerAut y₁ x₀) = x₀
      change y₁ ◃ x₀ = y₂ ◃ x₀ at hy
      rw [Rack.innerAut_apply, hy]
      exact Rack.left_inv y₂ x₀
    have hy_eq : Rack.innerAut y₁ = Rack.innerAut y₂ * h.val := by
      change Rack.innerAut y₁ = Rack.innerAut y₂ * ((Rack.innerAut y₂)⁻¹ * Rack.innerAut y₁)
      simp only [← mul_assoc, mul_inv_cancel, one_mul]
    have hstab_H : MulAction.stabilizer H y₁ = MulAction.stabilizer H y₂ := by
      ext k
      simp only [MulAction.mem_stabilizer_iff]
      have hfix_inn : ∀ (y : Q) (u : Q ≃◃ Q),
          u y = y ↔ Rack.innerAut y * u * (Rack.innerAut y)⁻¹ = u := by
        intro y u
        rw [← hfaith.eq_iff, ← hconj_inn u y]
        constructor
        · intro hu
          have hcomm : u * Rack.innerAut y = Rack.innerAut y * u := by
            calc u * Rack.innerAut y
                = u * Rack.innerAut y * u⁻¹ * u := by
                    simp only [mul_assoc, inv_mul_cancel, mul_one]
              _ = Rack.innerAut y * u := by rw [hu]
          calc Rack.innerAut y * u * (Rack.innerAut y)⁻¹
              = u * Rack.innerAut y * (Rack.innerAut y)⁻¹ := by rw [hcomm]
            _ = u := by simp only [mul_assoc, mul_inv_cancel, mul_one]
        · intro hu
          have hcomm : Rack.innerAut y * u = u * Rack.innerAut y := by
            calc Rack.innerAut y * u
                = Rack.innerAut y * u * (Rack.innerAut y)⁻¹ * Rack.innerAut y := by
                    simp only [mul_assoc, inv_mul_cancel, mul_one]
              _ = u * Rack.innerAut y := by rw [hu]
          calc u * Rack.innerAut y * u⁻¹
              = Rack.innerAut y * u * u⁻¹ := by rw [← hcomm]
            _ = Rack.innerAut y := by simp only [mul_assoc, mul_inv_cancel, mul_one]
      change k.val.val y₁ = y₁ ↔ k.val.val y₂ = y₂
      rw [hfix_inn y₁ k.val.val, hfix_inn y₂ k.val.val]
      have hcomm_hk : h.val * k.val.val = k.val.val * h.val :=
        congrArg (fun g : G ↦ g.val) (congrArg Subtype.val (hH_comm ⟨h, hh⟩ k))
      have hconj_eq : Rack.innerAut y₁ * k.val.val * (Rack.innerAut y₁)⁻¹ =
          Rack.innerAut y₂ * k.val.val * (Rack.innerAut y₂)⁻¹ := by
        rw [hy_eq, mul_inv_rev]
        calc (Rack.innerAut y₂ * h.val) * k.val.val * (h.val⁻¹ * (Rack.innerAut y₂)⁻¹)
            = Rack.innerAut y₂ * ((h.val * k.val.val) * h.val⁻¹) * (Rack.innerAut y₂)⁻¹ := by
                simp only [mul_assoc]
          _ = Rack.innerAut y₂ * ((k.val.val * h.val) * h.val⁻¹) * (Rack.innerAut y₂)⁻¹ := by
                rw [hcomm_hk]
          _ = Rack.innerAut y₂ * k.val.val * (Rack.innerAut y₂)⁻¹ := by
                simp only [mul_assoc, mul_inv_cancel, mul_one]
      rw [hconj_eq]
    have horb_card : Nat.card (MulAction.orbit H y₁) = Nat.card (MulAction.orbit H y₂) := by
      have e₁ := MulAction.orbitEquivQuotientStabilizer H y₁
      have e₂ := MulAction.orbitEquivQuotientStabilizer H y₂
      rw [Nat.card_congr e₁, Nat.card_congr e₂, hstab_H]
    have hcard_perm : ((Rack.rightTrans x₀).permOrbit y₁).card =
        ((Rack.rightTrans x₀).permOrbit y₂).card := by
      have c₁ : Nat.card (MulAction.orbit H y₁) = ((Rack.rightTrans x₀).permOrbit y₁).card := by
        change (MulAction.orbit H y₁ : Set Q).ncard = ((Rack.rightTrans x₀).permOrbit y₁).card
        rw [horb_eq y₁, Set.ncard_coe_finset]
      have c₂ : Nat.card (MulAction.orbit H y₂) = ((Rack.rightTrans x₀).permOrbit y₂).card := by
        change (MulAction.orbit H y₂ : Set Q).ncard = ((Rack.rightTrans x₀).permOrbit y₂).card
        rw [horb_eq y₂, Set.ncard_coe_finset]
      exact c₁.symm.trans (horb_card.trans c₂)
    have hstrict_x₀ : (Rack.rightTrans x₀).cycleLengths.SortedLT := by
      rwa [← Quandle.pointCycleLengths_def, Quandle.pointCycleLengths_eq_profile hconn x₀]
    have hperm_eq := Equiv.Perm.permOrbit_eq_of_card_eq_of_sortedLT hstrict_x₀ hcard_perm
    exact Equiv.Perm.mem_permOrbit.mp
      (hperm_eq ▸ Equiv.Perm.self_mem_permOrbit (Rack.rightTrans x₀) y₂)
  have hbij₀ : Function.Bijective (fun y : Q ↦ y ◃ x₀) := by
    let S := Equiv.Perm.SameCycle.setoid (Rack.rightTrans x₀)
    have hS_orb : ∀ u v : Q, S.r u v ↔ v ∈ MulAction.orbit H u := fun u v ↦ by
      change (Rack.rightTrans x₀).SameCycle u v ↔ v ∈ MulAction.orbit H u
      rw [← Equiv.Perm.mem_permOrbit, ← Finset.mem_coe, ← horb_eq u]
    have hk_act : ∀ (k : H) (u : Q), (k • u) ◃ x₀ = k • (u ◃ x₀) := fun k u ↦ by
      change (k.val.val u) ◃ x₀ = k.val.val (u ◃ x₀)
      have hkx : k.val.val x₀ = x₀ := k.property
      rw [k.val.val.map_act, hkx]
    let fbar : Quotient S → Quotient S := Quotient.map (fun y : Q ↦ y ◃ x₀) fun y₁ y₂ hy ↦ by
      change S.r y₁ y₂ at hy
      change S.r (y₁ ◃ x₀) (y₂ ◃ x₀)
      rw [hS_orb] at hy ⊢
      obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.mp hy
      rw [hk_act]
      exact MulAction.mem_orbit_iff.mpr ⟨k, rfl⟩
    have hfbar_inj : Function.Injective fbar := by
      intro q₁ q₂ hq
      obtain ⟨y₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨y₂, rfl⟩ := Quotient.exists_rep q₂
      have hrel : S.r (y₁ ◃ x₀) (y₂ ◃ x₀) := Quotient.exact hq
      rw [hS_orb] at hrel
      obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp hrel
      rw [← hk_act] at hk
      exact Quotient.sound (S.trans
        ((hS_orb y₁ (k • y₁)).mpr (MulAction.mem_orbit_iff.mpr ⟨k, rfl⟩))
        (hsame_orb_of_act_eq hk))
    have hfbar_surj : Function.Surjective fbar :=
      Finite.injective_iff_surjective.mp hfbar_inj
    have hsurj : Function.Surjective (fun y : Q ↦ y ◃ x₀) := by
      intro z
      obtain ⟨q, hq⟩ := hfbar_surj ⟦z⟧
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      have hrel : S.r (y ◃ x₀) z := Quotient.exact hq
      rw [hS_orb] at hrel
      obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.mp hrel
      exact ⟨k • y, hk_act k y⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  intro x
  obtain ⟨g, hg⟩ := (Rack.isConnected_iff.mp hconn).2 x₀ x
  change g.val x₀ = x at hg
  have hcomp : (fun y : Q ↦ y ◃ x) = g.val ∘ (fun y : Q ↦ y ◃ x₀) ∘ g.val.symm := by
    ext y
    change y ◃ x = g.val (g.val.symm y ◃ x₀)
    rw [← hg, g.val.map_act, g.val.apply_symm_apply]
  rw [hcomp]
  exact g.val.bijective.comp (hbij₀.comp g.val.symm.bijective)

end StrictMonoLatin

end Shelf

