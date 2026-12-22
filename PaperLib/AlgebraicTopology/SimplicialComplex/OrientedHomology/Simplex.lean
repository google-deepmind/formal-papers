module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell
public import TauCeti.GroupTheory.Perm.Inversion

/-!
# Oriented Simplices of an Abstract Simplicial Complex

Order-free vertex orderings, orientation equivalence classes, orientation reversal, and
vertex-deleted faces for simplices of `K : AbstractSimplicialComplex ι`. Nothing in this module
assumes a linear order on `ι`, and neither `OrientedSimplex` nor `OrientedSimplex.faceDelete`
requires `[DecidableEq ι]`.

## Main declarations

* `Equiv.Perm.even_card_inversions_iff_mem_alternatingGroup`,
  `Equiv.Perm.odd_card_inversions_iff_sign_eq_neg_one`,
  `Equiv.Perm.sign_eq_one_iff_even_card_inversions`: parity characterizations relating the
  inversion count of a permutation of `Fin n`, its sign, and membership in `alternatingGroup`.
* `AbstractSimplicialComplex.SimplexOrdering`, `AbstractSimplicialComplex.SimplexOrdering.permute`,
  `AbstractSimplicialComplex.SimplexOrdering.permBetween`,
  `AbstractSimplicialComplex.SimplexOrdering.Equiv`,
  `AbstractSimplicialComplex.orderingSetoid`: bijective vertex orderings `(a₀, ..., aₚ)` of a
  `(p + 1)`-element vertex set, transition permutations, and even-permutation equivalence.
* `AbstractSimplicialComplex.SimplexOrientation`,
  `AbstractSimplicialComplex.instSubsingletonSimplexOrientationZero`,
  `AbstractSimplicialComplex.natCard_simplexOrientation_zero`,
  `AbstractSimplicialComplex.simplexOrientationEquivUnitsInt`,
  `AbstractSimplicialComplex.natCard_simplexOrientation_succ`,
  `AbstractSimplicialComplex.SimplexOrientation.opposite`: orientation classes, exact cardinality
  counts (`1` for `0`-simplices, `2` for `≥ 1`-simplices), and orientation reversal for `1 ≤ p`.
* `AbstractSimplicialComplex.OrientedSimplex`,
  `AbstractSimplicialComplex.OrientedSimplex.ofOrdering`,
  `AbstractSimplicialComplex.OrientedSimplex.ofMap`,
  `AbstractSimplicialComplex.OrientedSimplex.ofTuple`,
  `AbstractSimplicialComplex.OrientedSimplex.IsOpposite`,
  `AbstractSimplicialComplex.OrientedSimplex.opposite`,
  `AbstractSimplicialComplex.OrientedSimplex.faceDelete`,
  `AbstractSimplicialComplex.OrientedSimplex.faceDelete_val_eq_erase`,
  `AbstractSimplicialComplex.OrientedSimplex.faceDelete_ofTuple`: oriented `p`-simplices of `K`,
  construction from vertex orderings, embeddings, and injective tuples, opposite-orientation
  uniqueness and involution, and order-free vertex deletion.
* `AbstractSimplicialComplex.natCard_simplexOrientation_fin_one`,
  `AbstractSimplicialComplex.natCard_simplexOrientation_fin_three`,
  `AbstractSimplicialComplex.orientedSimplex_top_fin_three_rotate_eq`,
  `AbstractSimplicialComplex.orientedSimplex_top_fin_three_swap_isOpposite`: concrete witnesses on
  `Fin 1` and `Fin 3`.

## References

* Sanjay Mishra, *Simplicial Homology Groups*, arXiv:2511.03326 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

/-- A permutation of `Fin n` has an even number of inversions if and only if it lies in the
alternating group. -/
theorem even_card_inversions_iff_mem_alternatingGroup {n : ℕ} (f : Equiv.Perm (Fin n)) :
    Even (Finset.univ.inversions f).card ↔ f ∈ alternatingGroup (Fin n) := by
  rw [Equiv.Perm.mem_alternatingGroup, TauCeti.sign_eq_neg_one_pow_card_inversion f]
  rcases Nat.even_or_odd (Finset.univ.inversions f).card with h | h
  · simp [h, h.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr h, h.neg_one_pow]

/-- A permutation of `Fin n` has an odd number of inversions if and only if its sign is `-1`. -/
theorem odd_card_inversions_iff_sign_eq_neg_one {n : ℕ} (f : Equiv.Perm (Fin n)) :
    Odd (Finset.univ.inversions f).card ↔ Equiv.Perm.sign f = -1 := by
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion f]
  rcases Nat.even_or_odd (Finset.univ.inversions f).card with h | h
  · simp [Nat.not_odd_iff_even.mpr h, h.neg_one_pow]
  · simp [h, h.neg_one_pow]

/-- A permutation of `Fin n` has sign `1` if and only if it has an even number of inversions. -/
theorem sign_eq_one_iff_even_card_inversions {n : ℕ} (f : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign f = 1 ↔ Even (Finset.univ.inversions f).card := by
  rw [← Equiv.Perm.mem_alternatingGroup, even_card_inversions_iff_mem_alternatingGroup]

end Equiv.Perm

namespace AbstractSimplicialComplex

universe u

section Ordering

/-- A bijective vertex ordering `(a₀, ..., aₚ)` of a `(p + 1)`-element vertex set `V`. -/
abbrev SimplexOrdering (V : Type u) (p : ℕ) := Fin (p + 1) ≃ V

namespace SimplexOrdering

variable {V : Type u} {p : ℕ}

/-- Permute a vertex ordering on the right by a permutation of `Fin (p + 1)`. -/
def permute (o : SimplexOrdering V p) (f : _root_.Equiv.Perm (Fin (p + 1))) :
    SimplexOrdering V p := f.trans o

/-- Definitional equation for `SimplexOrdering.permute`. -/
theorem permute_def (o : SimplexOrdering V p) (f : _root_.Equiv.Perm (Fin (p + 1))) :
    o.permute f = f.trans o := rfl

/-- Applying a permuted ordering evaluates `o` at `f i`. -/
@[simp, grind =]
theorem permute_apply (o : SimplexOrdering V p) (f : _root_.Equiv.Perm (Fin (p + 1)))
    (i : Fin (p + 1)) : o.permute f i = o (f i) := rfl

/-- Permuting by the identity permutation leaves a vertex ordering unchanged. -/
@[simp]
theorem permute_one (o : SimplexOrdering V p) : o.permute 1 = o := _root_.Equiv.refl_trans o

/-- Permuting successively by `f` and `g` agrees with permuting by `f * g`. -/
@[simp]
theorem permute_mul (o : SimplexOrdering V p) (f g : _root_.Equiv.Perm (Fin (p + 1))) :
    (o.permute f).permute g = o.permute (f * g) := by
  ext i; simp [permute_def]

/-- The unique permutation transporting `o₁` to `o₂`, satisfying
`o₁.permute (permBetween o₁ o₂) = o₂`. -/
def permBetween (o₁ o₂ : SimplexOrdering V p) : _root_.Equiv.Perm (Fin (p + 1)) := o₂.trans o₁.symm

/-- Definitional equation for `SimplexOrdering.permBetween`. -/
theorem permBetween_def (o₁ o₂ : SimplexOrdering V p) :
    permBetween o₁ o₂ = o₂.trans o₁.symm := rfl

/-- Evaluation of the transition permutation between two vertex orderings. -/
@[simp, grind =]
theorem permBetween_apply (o₁ o₂ : SimplexOrdering V p) (i : Fin (p + 1)) :
    permBetween o₁ o₂ i = o₁.symm (o₂ i) := rfl

/-- Applying `permBetween o₁ o₂` to `o₁` recovers `o₂`. -/
@[simp, grind =]
theorem permute_permBetween (o₁ o₂ : SimplexOrdering V p) :
    o₁.permute (permBetween o₁ o₂) = o₂ := by
  ext i; simp [permute_def, permBetween_def]

/-- The transition permutation from `o` to `o.permute f` is `f`. -/
@[simp, grind =]
theorem permBetween_permute (o : SimplexOrdering V p) (f : _root_.Equiv.Perm (Fin (p + 1))) :
    permBetween o (o.permute f) = f := by
  ext i; simp [permute_def, permBetween_def]

/-- The transition permutation from an ordering to itself is the identity. -/
@[simp]
theorem permBetween_self (o : SimplexOrdering V p) : permBetween o o = 1 := by
  ext i; simp [permBetween_def]

/-- Reversing the order of two orderings inverts the transition permutation. -/
theorem permBetween_symm (o₁ o₂ : SimplexOrdering V p) :
    permBetween o₂ o₁ = (permBetween o₁ o₂)⁻¹ := by
  ext i; simp [permBetween_def]

/-- Transition permutations compose multiplicatively across a triple of orderings. -/
theorem permBetween_trans (o₁ o₂ o₃ : SimplexOrdering V p) :
    permBetween o₁ o₂ * permBetween o₂ o₃ = permBetween o₁ o₃ := by
  ext i; simp [permBetween_def]

/-- Permuting both orderings by `f` conjugates the transition permutation by `f⁻¹`. -/
theorem permBetween_permute_permute (o₁ o₂ : SimplexOrdering V p)
    (f : _root_.Equiv.Perm (Fin (p + 1))) :
    permBetween (o₁.permute f) (o₂.permute f) = f⁻¹ * permBetween o₁ o₂ * f := by
  ext i; simp [permBetween_def, permute_def]

/-- Two vertex orderings are orientation-equivalent when their transition permutation lies in
the alternating group. -/
def Equiv (o₁ o₂ : SimplexOrdering V p) : Prop :=
  permBetween o₁ o₂ ∈ alternatingGroup (Fin (p + 1))

/-- Definitional characterization of `SimplexOrdering.Equiv`. -/
theorem equiv_def (o₁ o₂ : SimplexOrdering V p) :
    o₁.Equiv o₂ ↔ permBetween o₁ o₂ ∈ alternatingGroup (Fin (p + 1)) := Iff.rfl

/-- Two vertex orderings are equivalent if and only if their transition permutation has sign `1`. -/
@[simp, grind =]
theorem equiv_iff_sign_eq_one (o₁ o₂ : SimplexOrdering V p) :
    o₁.Equiv o₂ ↔ _root_.Equiv.Perm.sign (permBetween o₁ o₂) = 1 :=
  _root_.Equiv.Perm.mem_alternatingGroup

/-- Orientation equivalence of vertex orderings is reflexive. -/
@[refl]
theorem equiv_refl (o : SimplexOrdering V p) : o.Equiv o := by
  rw [equiv_def, permBetween_self]; exact Subgroup.one_mem _

/-- Orientation equivalence of vertex orderings is symmetric. -/
@[symm]
theorem equiv_symm {o₁ o₂ : SimplexOrdering V p} (h : o₁.Equiv o₂) : o₂.Equiv o₁ := by
  rw [equiv_def, permBetween_symm]; exact Subgroup.inv_mem _ h

/-- Orientation equivalence of vertex orderings is transitive. -/
theorem equiv_trans {o₁ o₂ o₃ : SimplexOrdering V p} (h₁₂ : o₁.Equiv o₂) (h₂₃ : o₂.Equiv o₃) :
    o₁.Equiv o₃ := by
  rw [equiv_def, ← permBetween_trans o₁ o₂ o₃]; exact Subgroup.mul_mem _ h₁₂ h₂₃

/-- Permuting two equivalent orderings by the same permutation preserves orientation equivalence. -/
theorem equiv_permute_congr {o₁ o₂ : SimplexOrdering V p} (h : o₁.Equiv o₂)
    (f : _root_.Equiv.Perm (Fin (p + 1))) : (o₁.permute f).Equiv (o₂.permute f) := by
  rw [equiv_iff_sign_eq_one, permBetween_permute_permute, map_mul, map_mul,
    _root_.Equiv.Perm.sign_inv, (equiv_iff_sign_eq_one o₁ o₂).mp h, mul_one, mul_comm,
    Int.units_mul_self]

/-- Build a vertex ordering of `Finset.univ.map g` from an embedding `g : Fin (p + 1) ↪ ι`. -/
noncomputable def ofEmbedding {ι : Type u} {p : ℕ} (g : Fin (p + 1) ↪ ι) :
    SimplexOrdering (Finset.univ.map g) p :=
  _root_.Equiv.ofBijective (fun i ↦ ⟨g i, Finset.mem_map_of_mem g (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ g.injective (congrArg Subtype.val h),
     fun ⟨_, hx⟩ ↦ let ⟨i, _, hi⟩ := Finset.mem_map.mp hx; ⟨i, Subtype.ext hi⟩⟩

/-- Evaluating `SimplexOrdering.ofEmbedding g` at `i` yields `g i` in the ambient vertex type. -/
@[simp, grind =]
theorem ofEmbedding_apply_val {ι : Type u} {p : ℕ} (g : Fin (p + 1) ↪ ι) (i : Fin (p + 1)) :
    (ofEmbedding g i : ι) = g i := rfl

end SimplexOrdering

/-- Setoid on `SimplexOrdering V p` given by even-permutation equivalence. -/
@[instance_reducible]
def orderingSetoid (V : Type u) (p : ℕ) : Setoid (SimplexOrdering V p) where
  r := SimplexOrdering.Equiv
  iseqv := ⟨SimplexOrdering.equiv_refl, SimplexOrdering.equiv_symm, SimplexOrdering.equiv_trans⟩

/-- Definitional equation for `orderingSetoid`. -/
theorem orderingSetoid_def (V : Type u) (p : ℕ) :
    orderingSetoid V p =
      ⟨SimplexOrdering.Equiv,
        ⟨SimplexOrdering.equiv_refl, SimplexOrdering.equiv_symm, SimplexOrdering.equiv_trans⟩⟩ :=
  rfl

/-- Equivalence in `orderingSetoid V p` agrees with `SimplexOrdering.Equiv`. -/
@[simp, grind =]
theorem orderingSetoid_r {V : Type u} {p : ℕ} (o₁ o₂ : SimplexOrdering V p) :
    (orderingSetoid V p).r o₁ o₂ ↔ o₁.Equiv o₂ := Iff.rfl

/-- An orientation of a `(p + 1)`-element vertex set `V`: a quotient of `SimplexOrdering V p`
modulo even permutations. -/
def SimplexOrientation (V : Type u) (p : ℕ) : Type u := Quotient (orderingSetoid V p)

namespace SimplexOrientation

variable {V : Type u} {p : ℕ}

/-- The orientation class determined by a vertex ordering. -/
def mk (o : SimplexOrdering V p) : SimplexOrientation V p := Quotient.mk (orderingSetoid V p) o

/-- Definitional equation for `SimplexOrientation.mk`. -/
theorem mk_def (o : SimplexOrdering V p) : mk o = Quotient.mk (orderingSetoid V p) o := rfl

/-- Induction principle for `SimplexOrientation` via representative vertex orderings. -/
protected theorem ind {motive : SimplexOrientation V p → Prop} (h : ∀ o, motive (mk o))
    (ω : SimplexOrientation V p) : motive ω := Quotient.ind h ω

/-- Every orientation class is represented by some vertex ordering. -/
theorem mk_surjective : Function.Surjective (mk (V := V) (p := p)) := Quotient.mk_surjective

/-- Descend a map on vertex orderings respecting orientation equivalence to `SimplexOrientation`. -/
protected def lift {α : Sort*} (f : SimplexOrdering V p → α)
    (hf : ∀ o₁ o₂, o₁.Equiv o₂ → f o₁ = f o₂) (ω : SimplexOrientation V p) : α :=
  Quotient.lift f hf ω

/-- Evaluating `SimplexOrientation.lift` on `SimplexOrientation.mk o` yields `f o`. -/
@[simp]
theorem lift_mk {α : Sort*} (f : SimplexOrdering V p → α)
    (hf : ∀ o₁ o₂, o₁.Equiv o₂ → f o₁ = f o₂) (o : SimplexOrdering V p) :
    SimplexOrientation.lift f hf (mk o) = f o := rfl

/-- Two vertex orderings determine the same orientation if and only if they are equivalent. -/
@[simp, grind =]
theorem mk_eq_mk_iff {o₁ o₂ : SimplexOrdering V p} : mk o₁ = mk o₂ ↔ o₁.Equiv o₂ := Quotient.eq

/-- Permuting a vertex ordering by an even permutation preserves its orientation class. -/
theorem mk_permute_of_mem_alternatingGroup (o : SimplexOrdering V p)
    {f : Equiv.Perm (Fin (p + 1))} (hf : f ∈ alternatingGroup (Fin (p + 1))) :
    mk (o.permute f) = mk o := by
  symm; rw [mk_eq_mk_iff, SimplexOrdering.equiv_def, SimplexOrdering.permBetween_permute]; exact hf

/-- Permuting a vertex ordering by `f` preserves its orientation class if and only if `f` lies in
the alternating group. -/
@[grind =]
theorem mk_permute_eq_mk_iff (o : SimplexOrdering V p) (f : Equiv.Perm (Fin (p + 1))) :
    mk (o.permute f) = mk o ↔ f ∈ alternatingGroup (Fin (p + 1)) := by
  rw [eq_comm, mk_eq_mk_iff, SimplexOrdering.equiv_def, SimplexOrdering.permBetween_permute]

end SimplexOrientation

/-- Every `0`-simplex has at most one orientation. -/
instance instSubsingletonSimplexOrientationZero (V : Type u) :
    Subsingleton (SimplexOrientation V 0) :=
  ⟨fun ω₁ ω₂ ↦ by
    obtain ⟨o₁, rfl⟩ := SimplexOrientation.mk_surjective ω₁
    obtain ⟨o₂, rfl⟩ := SimplexOrientation.mk_surjective ω₂
    refine SimplexOrientation.mk_eq_mk_iff.mpr ?_
    rw [SimplexOrdering.equiv_def,
      show SimplexOrdering.permBetween o₁ o₂ = 1 from Equiv.ext fun _ ↦ Fin.ext (by omega)]
    exact Subgroup.one_mem _⟩

/-- A `1`-vertex simplex with an admissible ordering has exactly `1` orientation. -/
theorem natCard_simplexOrientation_zero {V : Type u} (hV : Nonempty (SimplexOrdering V 0)) :
    Nat.card (SimplexOrientation V 0) = 1 := by
  have hne : Nonempty (SimplexOrientation V 0) := hV.map SimplexOrientation.mk
  exact Nat.card_unique

/-- Given a base ordering `o₀` of a `(p + 2)`-element vertex set `V` (`p + 1 ≥ 1`), orientation
classes correspond bijectively to `ℤˣ` via `[o] ↦ sign (permBetween o₀ o)`. -/
def simplexOrientationEquivUnitsInt {V : Type u} {p : ℕ} (o₀ : SimplexOrdering V (p + 1)) :
    SimplexOrientation V (p + 1) ≃ ℤˣ where
  toFun := SimplexOrientation.lift (fun o ↦ Equiv.Perm.sign (SimplexOrdering.permBetween o₀ o))
    fun o₁ o₂ h ↦ by
      rw [← SimplexOrdering.permBetween_trans o₀ o₁ o₂, map_mul,
        (SimplexOrdering.equiv_iff_sign_eq_one o₁ o₂).mp h, mul_one]
  invFun u :=
    if u = 1 then SimplexOrientation.mk o₀
    else SimplexOrientation.mk (o₀.permute (Equiv.swap 0 1))
  left_inv ω := by
    obtain ⟨o, rfl⟩ := SimplexOrientation.mk_surjective ω
    dsimp only
    rw [SimplexOrientation.lift_mk]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (SimplexOrdering.permBetween o₀ o)) with h | h
    · simp only [h, ↓reduceIte, SimplexOrientation.mk_eq_mk_iff,
        SimplexOrdering.equiv_iff_sign_eq_one]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [h, hne, ↓reduceIte, SimplexOrientation.mk_eq_mk_iff,
        SimplexOrdering.equiv_iff_sign_eq_one]
      have h01 : (0 : Fin (p + 2)) ≠ 1 := by simp
      have hperm : SimplexOrdering.permBetween (o₀.permute (Equiv.swap 0 1)) o =
          Equiv.swap 0 1 * SimplexOrdering.permBetween o₀ o := by
        ext i; simp [SimplexOrdering.permBetween_def, SimplexOrdering.permute_def]
      rw [hperm, map_mul, Equiv.Perm.sign_swap h01, h, Int.units_mul_self]
  right_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [SimplexOrientation.lift_mk]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      have h01 : (0 : Fin (p + 2)) ≠ 1 := by simp
      simp [hne, SimplexOrientation.lift_mk, Equiv.Perm.sign_swap h01]

/-- Evaluating `simplexOrientationEquivUnitsInt o₀` on `SimplexOrientation.mk o`. -/
@[simp, grind =]
theorem simplexOrientationEquivUnitsInt_apply_mk {V : Type u} {p : ℕ}
    (o₀ o : SimplexOrdering V (p + 1)) :
    simplexOrientationEquivUnitsInt o₀ (SimplexOrientation.mk o) =
      Equiv.Perm.sign (SimplexOrdering.permBetween o₀ o) := rfl

/-- `simplexOrientationEquivUnitsInt o₀` sends `1` back to `SimplexOrientation.mk o₀`. -/
@[simp]
theorem simplexOrientationEquivUnitsInt_symm_one {V : Type u} {p : ℕ}
    (o₀ : SimplexOrdering V (p + 1)) :
    (simplexOrientationEquivUnitsInt o₀).symm 1 = SimplexOrientation.mk o₀ := by
  simp [simplexOrientationEquivUnitsInt]

/-- `simplexOrientationEquivUnitsInt o₀` sends `-1` back to the swapped orientation. -/
@[simp]
theorem simplexOrientationEquivUnitsInt_symm_neg_one {V : Type u} {p : ℕ}
    (o₀ : SimplexOrdering V (p + 1)) :
    (simplexOrientationEquivUnitsInt o₀).symm (-1) =
      SimplexOrientation.mk (o₀.permute (Equiv.swap 0 1)) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp [simplexOrientationEquivUnitsInt, hne]

/-- Every `(p + 1)`-simplex (`p + 1 ≥ 1`) with an admissible vertex ordering has exactly `2`
orientations. -/
theorem natCard_simplexOrientation_succ {V : Type u} (p : ℕ)
    (hV : Nonempty (SimplexOrdering V (p + 1))) :
    Nat.card (SimplexOrientation V (p + 1)) = 2 := by
  obtain ⟨o₀⟩ := hV
  rw [Nat.card_congr (simplexOrientationEquivUnitsInt o₀), Nat.card_eq_fintype_card]
  decide

namespace SimplexOrientation

/-- Reverse an orientation on a `(p + 1)`-element vertex set (`1 ≤ p`) by swapping its first two
positions. -/
def opposite {V : Type u} {p : ℕ} (hp : 1 ≤ p) (ω : SimplexOrientation V p) :
    SimplexOrientation V p :=
  SimplexOrientation.lift
    (fun o ↦ mk (o.permute (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)))
    (fun _ _ h ↦ mk_eq_mk_iff.mpr (SimplexOrdering.equiv_permute_congr h _)) ω

/-- Definitional unfolding of `SimplexOrientation.opposite`. -/
theorem opposite_def {V : Type u} {p : ℕ} (hp : 1 ≤ p) (ω : SimplexOrientation V p) :
    ω.opposite hp =
      SimplexOrientation.lift
        (fun o ↦ mk (o.permute (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)))
        (fun _ _ h ↦ mk_eq_mk_iff.mpr (SimplexOrdering.equiv_permute_congr h _)) ω := rfl

/-- Reversing the orientation class of an ordering swaps its first two vertices. -/
@[simp, grind =]
theorem opposite_mk {V : Type u} {p : ℕ} (hp : 1 ≤ p) (o : SimplexOrdering V p) :
    (mk o).opposite hp = mk (o.permute (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)) := rfl

/-- Reversing an orientation twice recovers the original orientation. -/
@[simp, grind =]
theorem opposite_opposite {V : Type u} {p : ℕ} (hp : 1 ≤ p) (ω : SimplexOrientation V p) :
    (ω.opposite hp).opposite hp = ω := by
  obtain ⟨o, rfl⟩ := mk_surjective ω
  simp [Equiv.swap_mul_self]

/-- For `1 ≤ p`, reversing an orientation yields a strictly distinct orientation. -/
theorem opposite_ne_self {V : Type u} {p : ℕ} (hp : 1 ≤ p) (ω : SimplexOrientation V p) :
    ω.opposite hp ≠ ω := by
  obtain ⟨o, rfl⟩ := mk_surjective ω
  rw [opposite_mk, ne_eq, mk_permute_eq_mk_iff, Equiv.Perm.mem_alternatingGroup]
  have h01 : (⟨0, by omega⟩ : Fin (p + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rw [Equiv.Perm.sign_swap h01]; decide

/-- For `1 ≤ p`, any two orientations on the same vertex set are equal or opposite. -/
theorem eq_or_eq_opposite {V : Type u} {p : ℕ} (hp : 1 ≤ p)
    (ω₁ ω₂ : SimplexOrientation V p) : ω₁ = ω₂ ∨ ω₁ = ω₂.opposite hp := by
  obtain ⟨o₁, rfl⟩ := mk_surjective ω₁
  obtain ⟨o₂, rfl⟩ := mk_surjective ω₂
  rcases Int.units_eq_one_or (Equiv.Perm.sign (SimplexOrdering.permBetween o₂ o₁)) with h | h
  · left; exact (mk_eq_mk_iff.mpr ((SimplexOrdering.equiv_iff_sign_eq_one _ _).mpr h)).symm
  · right
    rw [opposite_mk, eq_comm, mk_eq_mk_iff, SimplexOrdering.equiv_iff_sign_eq_one]
    have h01 : (⟨0, by omega⟩ : Fin (p + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hperm : SimplexOrdering.permBetween
        (o₂.permute (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)) o₁ =
        Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * SimplexOrdering.permBetween o₂ o₁ := by
      ext i; simp [SimplexOrdering.permBetween_def, SimplexOrdering.permute_def]
    rw [hperm, map_mul, Equiv.Perm.sign_swap h01, h, Int.units_mul_self]

end SimplexOrientation

/-- The type of orientations of any vertex set in any dimension is finite. -/
instance instFiniteSimplexOrientation (V : Type u) (p : ℕ) : Finite (SimplexOrientation V p) := by
  by_cases hV : Nonempty (SimplexOrdering V p)
  · cases p with
    | zero => exact Finite.of_subsingleton
    | succ q =>
      obtain ⟨o₀⟩ := hV
      exact Finite.of_equiv ℤˣ (simplexOrientationEquivUnitsInt o₀).symm
  · have hEmpty : IsEmpty (SimplexOrientation V p) :=
      ⟨fun ω ↦ by obtain ⟨o, rfl⟩ := SimplexOrientation.mk_surjective ω; exact hV ⟨o⟩⟩
    exact inferInstance

end Ordering

section OrientedSimplex

variable {ι : Type u}

/-- An oriented `p`-simplex of an abstract simplicial complex `K`: a `(p + 1)`-vertex cell of `K`
equipped with an orientation of its vertex set. -/
@[ext]
structure OrientedSimplex (K : AbstractSimplicialComplex ι) (p : ℕ) where
  /-- The underlying `p`-dimensional face of `K`. -/
  face : K.RealizationCell p
  /-- The orientation of the vertex set of `face`. -/
  orient : SimplexOrientation face.val.val p

namespace OrientedSimplex

private lemma orient_eq_of_eq {K : AbstractSimplicialComplex ι} {p : ℕ} {c : K.RealizationCell p}
    {ω₁ ω₂ : SimplexOrientation c.val.val p}
    (h : (⟨c, ω₁⟩ : K.OrientedSimplex p) = ⟨c, ω₂⟩) : ω₁ = ω₂ := by
  injection h

/-- Construct an oriented `p`-simplex from a cell `c` and a vertex ordering `o` of `c`. -/
def ofOrdering (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.val.val p) : K.OrientedSimplex p where
  face := c
  orient := SimplexOrientation.mk o

/-- Definitional equation for `OrientedSimplex.ofOrdering`. -/
theorem ofOrdering_def (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.val.val p) : ofOrdering K c o = ⟨c, SimplexOrientation.mk o⟩ := rfl

/-- The underlying cell of `ofOrdering K c o` is `c`. -/
@[simp, grind =]
theorem ofOrdering_face (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.val.val p) : (ofOrdering K c o).face = c := rfl

/-- The orientation of `ofOrdering K c o` is `SimplexOrientation.mk o`. -/
@[simp, grind =]
theorem ofOrdering_orient (K : AbstractSimplicialComplex ι) {p : ℕ} (c : K.RealizationCell p)
    (o : SimplexOrdering c.val.val p) : (ofOrdering K c o).orient = SimplexOrientation.mk o := rfl

/-- Permuting the ordering of `ofOrdering` by an even permutation preserves the oriented simplex. -/
theorem ofOrdering_permute_of_mem_alternatingGroup (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.val.val p) {f : Equiv.Perm (Fin (p + 1))}
    (hf : f ∈ alternatingGroup (Fin (p + 1))) :
    ofOrdering K c (o.permute f) = ofOrdering K c o := by
  simp [ofOrdering_def, SimplexOrientation.mk_permute_of_mem_alternatingGroup o hf]

/-- Two `ofOrdering` constructions on the same cell agree if and only if the orderings are
orientation-equivalent. -/
@[simp, grind =]
theorem ofOrdering_eq_ofOrdering_iff (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o₁ o₂ : SimplexOrdering c.val.val p) :
    ofOrdering K c o₁ = ofOrdering K c o₂ ↔ o₁.Equiv o₂ :=
  ⟨fun h ↦ SimplexOrientation.mk_eq_mk_iff.mp (orient_eq_of_eq h),
   fun h ↦ by simp [ofOrdering_def, SimplexOrientation.mk_eq_mk_iff.mpr h]⟩

/-- Every oriented `p`-simplex arises from some vertex ordering of its underlying cell. -/
theorem exists_ofOrdering {K : AbstractSimplicialComplex ι} {p : ℕ} (σ : K.OrientedSimplex p) :
    ∃ o : SimplexOrdering σ.face.val.val p, ofOrdering K σ.face o = σ := by
  obtain ⟨c, ω⟩ := σ
  obtain ⟨o, rfl⟩ := SimplexOrientation.mk_surjective ω
  exact ⟨o, rfl⟩

private lemma exists_mem_alternatingGroup_of_ofOrdering_eq {K : AbstractSimplicialComplex ι}
    {p : ℕ} {c₁ c₂ : K.RealizationCell p} {o₁ : SimplexOrdering c₁.val.val p}
    {o₂ : SimplexOrdering c₂.val.val p} (h : ofOrdering K c₁ o₁ = ofOrdering K c₂ o₂) :
    ∃ f ∈ alternatingGroup (Fin (p + 1)), ∀ i, (o₁ (f i) : ι) = (o₂ i : ι) := by
  have hface : c₁ = c₂ := congrArg OrientedSimplex.face h
  subst hface
  have horient : SimplexOrientation.mk o₁ = SimplexOrientation.mk o₂ := orient_eq_of_eq h
  rw [SimplexOrientation.mk_eq_mk_iff, SimplexOrdering.equiv_def] at horient
  refine ⟨SimplexOrdering.permBetween o₁ o₂, horient, fun i ↦ ?_⟩
  exact congrArg Subtype.val
    (congrFun (congrArg DFunLike.coe (SimplexOrdering.permute_permBetween o₁ o₂)) i)

private lemma ofOrdering_eq_ofOrdering_of_comp {K : AbstractSimplicialComplex ι} {p : ℕ}
    {c₁ c₂ : K.RealizationCell p} {o₁ : SimplexOrdering c₁.val.val p}
      {o₂ : SimplexOrdering c₂.val.val p}
    (hc : c₁ = c₂) {f : Equiv.Perm (Fin (p + 1))} (hf : f ∈ alternatingGroup (Fin (p + 1)))
    (hcomp : ∀ i, (o₁ (f i) : ι) = (o₂ i : ι)) :
    ofOrdering K c₁ o₁ = ofOrdering K c₂ o₂ := by
  subst hc
  rw [ofOrdering_eq_ofOrdering_iff]
  have ho : o₂ = o₁.permute f := Equiv.ext fun i ↦ Subtype.ext (hcomp i).symm
  rw [ho, SimplexOrdering.equiv_def, SimplexOrdering.permBetween_permute]
  exact hf

/-- Construct an oriented `p`-simplex from an embedding `g : Fin (p + 1) ↪ ι` whose mapped finset
is a face of `K`, without requiring `[DecidableEq ι]`. -/
noncomputable def ofMap (K : AbstractSimplicialComplex ι) {p : ℕ} (g : Fin (p + 1) ↪ ι)
    (hK : Finset.univ.map g ∈ K) : K.OrientedSimplex p :=
  ofOrdering K ⟨⟨Finset.univ.map g, hK⟩, by simp⟩ (SimplexOrdering.ofEmbedding g)

/-- Definitional equation for `OrientedSimplex.ofMap`. -/
theorem ofMap_def (K : AbstractSimplicialComplex ι) {p : ℕ} (g : Fin (p + 1) ↪ ι)
    (hK : Finset.univ.map g ∈ K) :
    ofMap K g hK =
      ofOrdering K ⟨⟨Finset.univ.map g, hK⟩, by simp⟩ (SimplexOrdering.ofEmbedding g) := rfl

/-- The underlying finite vertex set of `OrientedSimplex.ofMap K g hK` is `Finset.univ.map g`. -/
@[simp, grind =]
theorem ofMap_face_val (K : AbstractSimplicialComplex ι) {p : ℕ} (g : Fin (p + 1) ↪ ι)
    (hK : Finset.univ.map g ∈ K) : (ofMap K g hK).face.val.val = Finset.univ.map g := rfl

private lemma map_comp_perm_eq {p : ℕ} (g : Fin (p + 1) ↪ ι) (f : Equiv.Perm (Fin (p + 1))) :
    Finset.univ.map (f.toEmbedding.trans g) = Finset.univ.map g := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨f i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨f.symm i, by simpa using hi⟩⟩

/-- Two `ofMap` simplices are equal if and only if the second embedding differs from the first by
right-composition with an even permutation. -/
theorem ofMap_eq_ofMap_iff (K : AbstractSimplicialComplex ι) {p : ℕ} {g₁ g₂ : Fin (p + 1) ↪ ι}
    (hK₁ : Finset.univ.map g₁ ∈ K) (hK₂ : Finset.univ.map g₂ ∈ K) :
    ofMap K g₁ hK₁ = ofMap K g₂ hK₂ ↔
      ∃ f ∈ alternatingGroup (Fin (p + 1)), (g₁ : Fin (p + 1) → ι) ∘ f = g₂ := by
  constructor
  · intro h
    obtain ⟨f, hf, hcomp⟩ := exists_mem_alternatingGroup_of_ofOrdering_eq h
    exact ⟨f, hf, funext fun i ↦ by simpa [SimplexOrdering.ofEmbedding_apply_val] using hcomp i⟩
  · rintro ⟨f, hf, hcomp⟩
    have hmap : Finset.univ.map g₁ = Finset.univ.map g₂ := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨f⁻¹ i, by simpa [← hi] using (congrFun hcomp (f⁻¹ i)).symm⟩,
        fun ⟨i, hi⟩ ↦ ⟨f i, hi ▸ congrFun hcomp i⟩⟩
    exact ofOrdering_eq_ofOrdering_of_comp (RealizationCell.ext hmap) hf fun i ↦
      by simpa [SimplexOrdering.ofEmbedding_apply_val] using congrFun hcomp i

/-- Composing an embedding with an even permutation yields the same oriented simplex. -/
theorem ofMap_comp_mem_alternatingGroup (K : AbstractSimplicialComplex ι) {p : ℕ}
    (g : Fin (p + 1) ↪ ι) (hK : Finset.univ.map g ∈ K) (f : Equiv.Perm (Fin (p + 1)))
    (hf : f ∈ alternatingGroup (Fin (p + 1))) :
    ofMap K (f.toEmbedding.trans g) (by rwa [map_comp_perm_eq]) = ofMap K g hK :=
  (ofMap_eq_ofMap_iff K _ hK).mpr ⟨f⁻¹, Subgroup.inv_mem _ hf, funext fun i ↦ by simp⟩

/-- Composing an embedding with an odd permutation yields a distinct oriented simplex. -/
theorem ofMap_comp_not_mem_alternatingGroup (K : AbstractSimplicialComplex ι) {p : ℕ}
    (g : Fin (p + 1) ↪ ι) (hK : Finset.univ.map g ∈ K) (f : Equiv.Perm (Fin (p + 1)))
    (hf : f ∉ alternatingGroup (Fin (p + 1))) :
    ofMap K (f.toEmbedding.trans g) (by rwa [map_comp_perm_eq]) ≠ ofMap K g hK := by
  intro h
  obtain ⟨f', hf', hcomp⟩ := (ofMap_eq_ofMap_iff K _ hK).mp h
  have hfeq : f * f' = 1 :=
    Equiv.Perm.ext fun i ↦ g.injective (congrFun hcomp i)
  exact hf ((eq_inv_of_mul_eq_one_left hfeq) ▸ Subgroup.inv_mem _ hf')

/-- Construct an oriented `p`-simplex from an injective vertex tuple `g : Fin (p + 1) → ι` whose
image spans a face of `K`. -/
noncomputable def ofTuple [DecidableEq ι] (K : AbstractSimplicialComplex ι) {p : ℕ}
    (g : Fin (p + 1) → ι) (hg : Function.Injective g) (hK : Finset.univ.image g ∈ K) :
    K.OrientedSimplex p :=
  ofMap K ⟨g, hg⟩ (by rwa [Finset.map_eq_image])

/-- Definitional equation for `OrientedSimplex.ofTuple`. -/
theorem ofTuple_def [DecidableEq ι] (K : AbstractSimplicialComplex ι) {p : ℕ}
    (g : Fin (p + 1) → ι) (hg : Function.Injective g) (hK : Finset.univ.image g ∈ K) :
    ofTuple K g hg hK = ofMap K ⟨g, hg⟩ (by rwa [Finset.map_eq_image]) := rfl

/-- The underlying vertex finset of `OrientedSimplex.ofTuple K g hg hK` is `Finset.univ.image g`. -/
@[simp, grind =]
theorem ofTuple_face [DecidableEq ι] (K : AbstractSimplicialComplex ι) {p : ℕ}
    (g : Fin (p + 1) → ι) (hg : Function.Injective g) (hK : Finset.univ.image g ∈ K) :
    (ofTuple K g hg hK).face.val.val = Finset.univ.image g :=
  Finset.map_eq_image ⟨g, hg⟩ Finset.univ

/-- Reindexing an injective tuple by an even permutation yields the same oriented simplex. -/
theorem ofTuple_comp_mem_alternatingGroup [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {p : ℕ} (g : Fin (p + 1) → ι) (hg : Function.Injective g) (hK : Finset.univ.image g ∈ K)
    (f : Equiv.Perm (Fin (p + 1))) (hf : f ∈ alternatingGroup (Fin (p + 1))) :
    ofTuple K (g ∘ f) (hg.comp f.injective)
      (by simpa [Finset.image_comp] using hK) = ofTuple K g hg hK :=
  ofMap_comp_mem_alternatingGroup K ⟨g, hg⟩ (by rwa [Finset.map_eq_image]) f hf

/-- Reindexing an injective tuple by an odd permutation yields a distinct oriented simplex. -/
theorem ofTuple_comp_not_mem_alternatingGroup [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {p : ℕ} (g : Fin (p + 1) → ι) (hg : Function.Injective g) (hK : Finset.univ.image g ∈ K)
    (f : Equiv.Perm (Fin (p + 1))) (hf : f ∉ alternatingGroup (Fin (p + 1))) :
    ofTuple K (g ∘ f) (hg.comp f.injective)
      (by simpa [Finset.image_comp] using hK) ≠ ofTuple K g hg hK :=
  ofMap_comp_not_mem_alternatingGroup K ⟨g, hg⟩ (by rwa [Finset.map_eq_image]) f hf

/-- Two `ofTuple` simplices are equal if and only if the second tuple is obtained from the first by
right-composition with an even permutation. -/
theorem ofTuple_eq_ofTuple_iff [DecidableEq ι] (K : AbstractSimplicialComplex ι) {p : ℕ}
    {g₁ g₂ : Fin (p + 1) → ι} (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (hK₁ : Finset.univ.image g₁ ∈ K) (hK₂ : Finset.univ.image g₂ ∈ K) :
    ofTuple K g₁ hg₁ hK₁ = ofTuple K g₂ hg₂ hK₂ ↔
      ∃ f ∈ alternatingGroup (Fin (p + 1)), g₁ ∘ f = g₂ :=
  ofMap_eq_ofMap_iff K (by rwa [Finset.map_eq_image]) (by rwa [Finset.map_eq_image])

/-- Two oriented `p`-simplices are oppositely oriented when they share the same underlying face
but have distinct orientations. -/
def IsOpposite {K : AbstractSimplicialComplex ι} {p : ℕ} (σ₁ σ₂ : K.OrientedSimplex p) : Prop :=
  σ₁.face = σ₂.face ∧ σ₁ ≠ σ₂

/-- Definitional equation for `OrientedSimplex.IsOpposite`. -/
theorem isOpposite_def {K : AbstractSimplicialComplex ι} {p : ℕ} (σ₁ σ₂ : K.OrientedSimplex p) :
    σ₁.IsOpposite σ₂ = (σ₁.face = σ₂.face ∧ σ₁ ≠ σ₂) := rfl

/-- Two oriented `p`-simplices are oppositely oriented if and only if they have the same face and
are unequal. -/
@[simp, grind =]
theorem isOpposite_iff {K : AbstractSimplicialComplex ι} {p : ℕ} (σ₁ σ₂ : K.OrientedSimplex p) :
    σ₁.IsOpposite σ₂ ↔ σ₁.face = σ₂.face ∧ σ₁ ≠ σ₂ := Iff.rfl

/-- Being oppositely oriented is symmetric. -/
theorem IsOpposite.symm {K : AbstractSimplicialComplex ι} {p : ℕ} {σ₁ σ₂ : K.OrientedSimplex p}
    (h : σ₁.IsOpposite σ₂) : σ₂.IsOpposite σ₁ := ⟨h.1.symm, h.2.symm⟩

/-- No oriented simplex is opposite to itself. -/
theorem IsOpposite.irrefl {K : AbstractSimplicialComplex ι} {p : ℕ} (σ : K.OrientedSimplex p) :
    ¬ σ.IsOpposite σ := fun h ↦ h.2 rfl

/-- No two oriented `0`-simplices are oppositely oriented. -/
theorem not_isOpposite_zero {K : AbstractSimplicialComplex ι} (σ₁ σ₂ : K.OrientedSimplex 0) :
    ¬ σ₁.IsOpposite σ₂ := by
  rintro ⟨hface, hne⟩
  obtain ⟨c₁, ω₁⟩ := σ₁; obtain ⟨c₂, ω₂⟩ := σ₂
  dsimp only at hface; subst hface
  exact hne (congrArg (OrientedSimplex.mk c₁) (Subsingleton.elim ω₁ ω₂))

/-- The opposite orientation of an oriented simplex is unique. -/
theorem IsOpposite.eq_of_isOpposite {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ σ₁ σ₂ : K.OrientedSimplex p} (h₁ : σ.IsOpposite σ₁) (h₂ : σ.IsOpposite σ₂) :
    σ₁ = σ₂ := by
  cases p with
  | zero => exact (not_isOpposite_zero σ σ₁ h₁).elim
  | succ q =>
    obtain ⟨c, ω⟩ := σ; obtain ⟨c₁, ω₁⟩ := σ₁; obtain ⟨c₂, ω₂⟩ := σ₂
    obtain ⟨hface₁, hne₁⟩ := h₁; obtain ⟨hface₂, hne₂⟩ := h₂
    dsimp only at hface₁ hface₂; subst hface₁ hface₂
    have hω₁ : ω₁ = ω.opposite (Nat.succ_le_succ (Nat.zero_le q)) :=
      (SimplexOrientation.eq_or_eq_opposite _ ω₁ ω).resolve_left fun h ↦ hne₁ (h ▸ rfl)
    have hω₂ : ω₂ = ω.opposite (Nat.succ_le_succ (Nat.zero_le q)) :=
      (SimplexOrientation.eq_or_eq_opposite _ ω₂ ω).resolve_left fun h ↦ hne₂ (h ▸ rfl)
    exact congrArg (OrientedSimplex.mk c) (hω₁.trans hω₂.symm)

/-- Reverse the orientation of an oriented `p`-simplex for `1 ≤ p`, keeping the face fixed. -/
def opposite {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : 1 ≤ p) (σ : K.OrientedSimplex p) :
    K.OrientedSimplex p where
  face := σ.face
  orient := σ.orient.opposite hp

/-- Definitional unfolding of `OrientedSimplex.opposite`. -/
theorem opposite_def {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : 1 ≤ p)
    (σ : K.OrientedSimplex p) : σ.opposite hp = ⟨σ.face, σ.orient.opposite hp⟩ := rfl

/-- Reversing the orientation of an oriented simplex preserves its underlying face. -/
@[simp, grind =]
theorem opposite_face {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : 1 ≤ p)
    (σ : K.OrientedSimplex p) : (σ.opposite hp).face = σ.face := rfl

/-- The orientation of `σ.opposite hp` is `σ.orient.opposite hp`. -/
@[simp, grind =]
theorem opposite_orient {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : 1 ≤ p)
    (σ : K.OrientedSimplex p) : (σ.opposite hp).orient = σ.orient.opposite hp := rfl

/-- Reversing the orientation of an oriented simplex twice recovers the original simplex. -/
@[simp, grind =]
theorem opposite_opposite {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : 1 ≤ p)
    (σ : K.OrientedSimplex p) : (σ.opposite hp).opposite hp = σ := by
  obtain ⟨c, ω⟩ := σ; simp [opposite_def]

/-- For `1 ≤ p`, reversing the orientation of an oriented simplex produces a distinct simplex. -/
theorem opposite_ne_self {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : 1 ≤ p)
    (σ : K.OrientedSimplex p) : σ.opposite hp ≠ σ := fun h ↦ by
  obtain ⟨c, ω⟩ := σ
  exact SimplexOrientation.opposite_ne_self hp ω (orient_eq_of_eq h)

/-- An oriented `p`-simplex (`1 ≤ p`) and its opposite are oppositely oriented. -/
theorem isOpposite_opposite {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : 1 ≤ p)
    (σ : K.OrientedSimplex p) : σ.IsOpposite (σ.opposite hp) :=
  ⟨rfl, (opposite_ne_self hp σ).symm⟩

/-- For `1 ≤ p`, two oriented `p`-simplices are oppositely oriented if and only if the second is
the opposite of the first. -/
theorem isOpposite_iff_eq_opposite {K : AbstractSimplicialComplex ι} {p : ℕ} (hp : 1 ≤ p)
    (σ₁ σ₂ : K.OrientedSimplex p) : σ₁.IsOpposite σ₂ ↔ σ₂ = σ₁.opposite hp :=
  ⟨fun h ↦ h.eq_of_isOpposite (isOpposite_opposite hp σ₁),
   fun h ↦ h ▸ isOpposite_opposite hp σ₁⟩

/-- Reversing an `ofOrdering` simplex swaps the first two positions of the vertex ordering. -/
theorem opposite_ofOrdering (K : AbstractSimplicialComplex ι) {p : ℕ} (hp : 1 ≤ p)
    (c : K.RealizationCell p) (o : SimplexOrdering c.val.val p) :
    (ofOrdering K c o).opposite hp =
      ofOrdering K c (o.permute (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)) := rfl

/-- Reversing an `ofMap` simplex swaps the first two vertices of its defining embedding. -/
theorem opposite_ofMap (K : AbstractSimplicialComplex ι) {p : ℕ} (hp : 1 ≤ p)
    (g : Fin (p + 1) ↪ ι) (hK : Finset.univ.map g ∈ K) :
    (ofMap K g hK).opposite hp =
      ofMap K ((Equiv.swap (⟨0, by omega⟩ : Fin (p + 1)) ⟨1, by omega⟩).toEmbedding.trans g)
        (by rwa [map_comp_perm_eq]) := by
  let τ : Equiv.Perm (Fin (p + 1)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hface : (ofMap K g hK).face =
      (ofMap K (τ.toEmbedding.trans g) (by rwa [map_comp_perm_eq])).face :=
    RealizationCell.ext (map_comp_perm_eq g τ).symm
  exact ofOrdering_eq_ofOrdering_of_comp hface (Subgroup.one_mem _) fun _ ↦ rfl

/-- Reversing an `ofTuple` simplex swaps the first two entries of its defining tuple. -/
theorem opposite_ofTuple [DecidableEq ι] (K : AbstractSimplicialComplex ι) {p : ℕ} (hp : 1 ≤ p)
    (g : Fin (p + 1) → ι) (hg : Function.Injective g) (hK : Finset.univ.image g ∈ K) :
    (ofTuple K g hg hK).opposite hp =
      ofTuple K (g ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
        (hg.comp (Equiv.swap _ _).injective) (by simpa [Finset.image_comp] using hK) :=
  opposite_ofMap K hp ⟨g, hg⟩ (by rwa [Finset.map_eq_image])

/-- For `1 ≤ p`, reindexing an injective tuple by an odd permutation yields the opposite oriented
simplex. -/
theorem ofTuple_comp_eq_opposite [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {p : ℕ} (hp : 1 ≤ p) (g : Fin (p + 1) → ι)
    (hg : Function.Injective g) (hK : Finset.univ.image g ∈ K) (f : Equiv.Perm (Fin (p + 1)))
    (hf : f ∉ alternatingGroup (Fin (p + 1))) :
    ofTuple K (g ∘ f) (hg.comp f.injective) (by simpa [Finset.image_comp] using hK) =
      (ofTuple K g hg hK).opposite hp := by
  rw [opposite_ofTuple K hp g hg hK, ofTuple_eq_ofTuple_iff]
  let τ : Equiv.Perm (Fin (p + 1)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have h01 : (⟨0, by omega⟩ : Fin (p + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hsignf : Equiv.Perm.sign f = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h | h
    · exact (hf (Equiv.Perm.mem_alternatingGroup.mpr h)).elim
    · exact h
  refine ⟨f⁻¹ * τ, ?_, funext fun i ↦ by simp [τ]⟩
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_inv,
    Equiv.Perm.sign_swap h01, hsignf, Int.units_mul_self]

/-- The vertex embedding into `ι` obtained by deleting the `i`-th vertex of an ordering `o`. -/
def faceDeleteEmbedding {p : ℕ} {s : Finset ι} (o : SimplexOrdering s (p + 1))
    (i : Fin (p + 2)) : Fin (p + 1) ↪ ι :=
  (Fin.succAboveEmb i).trans (o.toEmbedding.trans (Function.Embedding.subtype _))

/-- Definitional equation for `OrientedSimplex.faceDeleteEmbedding`. -/
theorem faceDeleteEmbedding_def {p : ℕ} {s : Finset ι} (o : SimplexOrdering s (p + 1))
    (i : Fin (p + 2)) :
    faceDeleteEmbedding o i =
      (Fin.succAboveEmb i).trans (o.toEmbedding.trans (Function.Embedding.subtype _)) := rfl

/-- Applying `faceDeleteEmbedding o i` at `j` yields the `(i.succAbove j)`-th vertex of `o`. -/
@[simp, grind =]
theorem faceDeleteEmbedding_apply {p : ℕ} {s : Finset ι} (o : SimplexOrdering s (p + 1))
    (i : Fin (p + 2)) (j : Fin (p + 1)) :
    faceDeleteEmbedding o i j = (o (i.succAbove j) : ι) := rfl

/-- Deleting the `i`-th vertex from an ordering of a `(p + 1)`-cell yields a `p`-face of `K`. -/
theorem mem_faceDelete (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) (i : Fin (p + 2)) :
    Finset.univ.map (faceDeleteEmbedding o i) ∈ K :=
  K.isRelLowerSet_faces.mem_of_le c.val.property
    (fun _ hx ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hx
      exact (o (i.succAbove j)).property)
    (Finset.univ_nonempty.map (f := faceDeleteEmbedding o i))

/-- The codimension-one oriented `p`-simplex obtained by deleting the `i`-th vertex of an ordering
`o` of a `(p + 1)`-cell `c`, defined order-free and without `[DecidableEq ι]` via `Finset.map`. -/
noncomputable def faceDelete (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) (i : Fin (p + 2)) :
    K.OrientedSimplex p :=
  ofMap K (faceDeleteEmbedding o i) (mem_faceDelete K c o i)

/-- Definitional unfolding of `OrientedSimplex.faceDelete`. -/
theorem faceDelete_def (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) (i : Fin (p + 2)) :
    faceDelete K c o i = ofMap K (faceDeleteEmbedding o i) (mem_faceDelete K c o i) := rfl

/-- The underlying vertex set of `faceDelete K c o i` is the `Finset.map` image of the remaining
vertices. -/
@[simp, grind =]
theorem faceDelete_face_val (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) (i : Fin (p + 2)) :
    (faceDelete K c o i).face.val.val = Finset.univ.map (faceDeleteEmbedding o i) := rfl

/-- A vertex belongs to the face of `faceDelete K c o i` if and only if it belongs to `c` and
differs from the deleted vertex `o i`. -/
theorem mem_faceDelete_face_iff (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) (i : Fin (p + 2))
    (x : ι) :
    x ∈ (faceDelete K c o i).face.val.val ↔ x ∈ c.val.val ∧ x ≠ (o i : ι) := by
  rw [faceDelete_face_val, Finset.mem_map]
  constructor
  · rintro ⟨j, -, rfl⟩
    exact ⟨(o (i.succAbove j)).property, fun h ↦ Fin.succAbove_ne i j (o.injective (Subtype.ext h))⟩
  · rintro ⟨hx, hne⟩
    have hki : o.symm ⟨x, hx⟩ ≠ i := fun hk ↦ by
      apply hne
      simpa using congrArg (fun k : Fin (p + 2) ↦ (o k : ι)) hk
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hki
    exact ⟨j, Finset.mem_univ j, by simp [faceDeleteEmbedding_apply, hj]⟩

/-- When `[DecidableEq ι]` is in scope, the vertex set of `faceDelete K c o i` equals `c` with
the deleted vertex `o i` erased. -/
theorem faceDelete_val_eq_erase [DecidableEq ι] (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) (i : Fin (p + 2)) :
    (faceDelete K c o i).face.val.val = c.val.val.erase (o i : ι) := by
  ext x; rw [mem_faceDelete_face_iff, Finset.mem_erase, and_comm]

/-- Deleting the `i`-th vertex from an embedding-induced cell agrees with `ofMap` on the skipped
embedding. -/
theorem faceDelete_ofMap (K : AbstractSimplicialComplex ι) {p : ℕ}
    (g : Fin (p + 2) ↪ ι) (hK : Finset.univ.map g ∈ K) (i : Fin (p + 2))
    (hKi : Finset.univ.map ((Fin.succAboveEmb i).trans g) ∈ K) :
    faceDelete K (ofMap K g hK).face (SimplexOrdering.ofEmbedding g) i =
      ofMap K ((Fin.succAboveEmb i).trans g) hKi := by
  refine ofOrdering_eq_ofOrdering_of_comp (RealizationCell.ext ?_) (Subgroup.one_mem _) fun _ ↦ rfl
  ext x; simp

/-- The image of the deleted tuple is a face of `K`. -/
theorem mem_faceDelete_image [DecidableEq ι] (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) (i : Fin (p + 2)) :
    Finset.univ.image (fun j ↦ (o (i.succAbove j) : ι)) ∈ K := by
  change Finset.univ.image (faceDeleteEmbedding o i) ∈ K
  rw [← Finset.map_eq_image (faceDeleteEmbedding o i) Finset.univ]
  exact mem_faceDelete K c o i

/-- Express `faceDelete K c o i` directly as an `ofTuple` oriented `p`-simplex. -/
theorem faceDelete_ofTuple [DecidableEq ι] (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.val.val (p + 1)) (i : Fin (p + 2)) :
    faceDelete K c o i =
      ofTuple K (fun j ↦ (o (i.succAbove j) : ι))
        (Subtype.val_injective.comp (o.injective.comp Fin.succAbove_right_injective))
        (mem_faceDelete_image K c o i) := rfl

/-- Deleting the `i`-th vertex of an ordering that realizes a tuple `g` yields `ofTuple` on
`g ∘ i.succAbove`. -/
theorem faceDelete_ofTuple_of_eq [DecidableEq ι] (K : AbstractSimplicialComplex ι) {p : ℕ}
    {c : K.RealizationCell (p + 1)} {o : SimplexOrdering c.val.val (p + 1)}
    {g : Fin (p + 2) → ι} (hg : Function.Injective g) (hgo : ∀ j, (o j : ι) = g j)
    (i : Fin (p + 2)) (hKi : Finset.univ.image (g ∘ i.succAbove) ∈ K) :
    faceDelete K c o i =
      ofTuple K (g ∘ i.succAbove) (hg.comp Fin.succAbove_right_injective) hKi := by
  rw [faceDelete_ofTuple K c o i, ofTuple_eq_ofTuple_iff]
  exact ⟨1, Subgroup.one_mem _, funext fun j ↦ by simp [hgo (i.succAbove j)]⟩

/-- When `K.RealizationCell p` is finite, `K.OrientedSimplex p` is finite. -/
instance instFinite {K : AbstractSimplicialComplex ι} {p : ℕ} [Finite (K.RealizationCell p)] :
    Finite (K.OrientedSimplex p) :=
  Finite.of_equiv (Σ c : K.RealizationCell p, SimplexOrientation c.val.val p)
    { toFun := fun ⟨c, ω⟩ ↦ ⟨c, ω⟩
      invFun := fun ⟨c, ω⟩ ↦ ⟨c, ω⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- If `K` has finitely many faces, then `K.OrientedSimplex p` is finite for every `p`. -/
theorem finite_of_finite_faces {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite) (p : ℕ) :
    Finite (K.OrientedSimplex p) :=
  let _ : Finite (TauCeti.SetLike.Face K) := hK.to_subtype
  @OrientedSimplex.instFinite _ K p Subtype.finite

end OrientedSimplex

/-- If `K` has finitely many faces, then `K.RealizationCell p` is finite for every `p`. -/
theorem finite_realizationCell_of_finite_faces {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (p : ℕ) : Finite (K.RealizationCell p) :=
  let _ : Finite (TauCeti.SetLike.Face K) := hK.to_subtype
  Subtype.finite

section SanityChecks

/-- A `0`-simplex on `Fin 1` has `1` orientation. -/
theorem natCard_simplexOrientation_fin_one : Nat.card (SimplexOrientation (Fin 1) 0) = 1 :=
  natCard_simplexOrientation_zero ⟨Equiv.refl (Fin 1)⟩

/-- A `2`-simplex on `Fin 3` has `2` orientations. -/
theorem natCard_simplexOrientation_fin_three : Nat.card (SimplexOrientation (Fin 3) 2) = 2 :=
  natCard_simplexOrientation_succ 1 ⟨Equiv.refl (Fin 3)⟩

/-- Cyclic rotation of a `2`-simplex in `⊤ : AbstractSimplicialComplex (Fin 3)` preserves its
orientation. -/
theorem orientedSimplex_top_fin_three_rotate_eq :
    OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3))
        (fun i : Fin 3 ↦ (finRotate 3) i) (finRotate 3).injective
        (Finset.univ_nonempty.image _) =
      OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3))
        id Function.injective_id (Finset.univ_nonempty.image _) :=
  OrientedSimplex.ofTuple_comp_mem_alternatingGroup
    (⊤ : AbstractSimplicialComplex (Fin 3)) id Function.injective_id
    (Finset.univ_nonempty.image _) (finRotate 3)
    (by rw [Equiv.Perm.mem_alternatingGroup]; decide)

/-- Transposing two vertices of a `2`-simplex in `⊤ : AbstractSimplicialComplex (Fin 3)` gives
the opposite orientation. -/
theorem orientedSimplex_top_fin_three_swap_isOpposite :
    (OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3))
        id Function.injective_id (Finset.univ_nonempty.image _)).IsOpposite
      (OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3))
        (fun i : Fin 3 ↦ Equiv.swap 0 1 i) (Equiv.swap (0 : Fin 3) 1).injective
        (Finset.univ_nonempty.image _)) := by
  rw [OrientedSimplex.isOpposite_iff]
  refine ⟨RealizationCell.ext ?_, ?_⟩
  · ext x; simp
  · intro h
    exact OrientedSimplex.ofTuple_comp_not_mem_alternatingGroup
      (⊤ : AbstractSimplicialComplex (Fin 3)) id Function.injective_id
      (Finset.univ_nonempty.image _) (Equiv.swap 0 1)
      (by rw [Equiv.Perm.mem_alternatingGroup]; decide) h.symm

end SanityChecks

end OrientedSimplex

end AbstractSimplicialComplex
