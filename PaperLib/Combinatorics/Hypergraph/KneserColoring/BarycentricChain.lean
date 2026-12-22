module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring

/-!
# Barycentric Subdivision Chains and Ordered Join Projections

This module constructs the finite simplicial chain operators (under standard Lean axioms) used to
push equivariant chains across two iterated barycentric subdivisions of the discrete join
$(\mathbb{Z}/p\mathbb{Z})^{* \iota}$ into oriented simplices of $(\mathbb{Z}/p\mathbb{Z})^{* m}$:

1. **Barycentric subdivision carriers and $\mathbb{Z}/p\mathbb{Z}$-shifts**:
   `ZpJoin.IsJoinFace`, `ZpJoin.BarySimplex`, `ZpJoin.IsInclusionChain`, `ZpJoin.shiftJoinVertex`,
   `ZpJoin.shiftSd1`, and `ZpJoin.shiftSd2`.
2. **Valid join tuples and ordered join simplices**:
   `ZpJoin.ChainSimplex`, `ZpJoin.ValidJoinTuple`, and `ZpJoin.OrderedJoinSimplex` together with
   their $\mathbb{Z}/p\mathbb{Z}$-shifts, augmentations, and simplicial boundary operators
   (`ZpJoin.validJoinBoundary`, `ZpJoin.orderedJoinBoundary`).
3. **Iterated subdivision pushforward**:
   `ZpJoin.sd2OrderedPushforward` composes two barycentric subdivision chain operators, a
   simplicial vertex map from the second barycentric subdivision into $\mathrm{Fin}\, m \times
   \mathbb{Z}/p\mathbb{Z}$, and alternating sorting projection onto `ZpJoin.OrderedJoinSimplex`,
   commuting with augmentation, boundary, linearity, and $\mathbb{Z}/p\mathbb{Z}$-shifts.

## Main declarations

- `ZpJoin.IsJoinFace`, `ZpJoin.BarySimplex`, `ZpJoin.IsInclusionChain`, `ZpJoin.ChainSimplex`
- `ZpJoin.shiftJoinVertex`, `ZpJoin.shiftSd1`, `ZpJoin.shiftSd2`
- `ZpJoin.ValidJoinTuple`, `ZpJoin.validJoinFace`, `ZpJoin.validJoinAug`, `ZpJoin.validJoinBoundary`
- `ZpJoin.OrderedJoinSimplex`, `ZpJoin.orderedJoinAug`, `ZpJoin.orderedJoinBoundary`
- `ZpJoin.sd2OrderedPushforward`, `ZpJoin.orderedJoinAug_sd2OrderedPushforward`,
  `ZpJoin.orderedJoinBoundary_sd2OrderedPushforward`, `ZpJoin.sd2OrderedPushforward_shift`
-/

public section

namespace ZpJoin

/-! ### 1. Barycentric Subdivision Carriers and $\mathbb{Z}/p\mathbb{Z}$-Actions -/

section Carriers

/-- A finite subset `s` of `ι × ZMod p` is a simplex of the discrete join `(ZMod p)^{* ι}` if it
contains at most one element over each coordinate `i : ι`. -/
@[expose]
def IsJoinFace {ι : Type*} {p : ℕ} (s : Finset (ι × ZMod p)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u.1 = v.1 → u.2 = v.2

/-- Definitional unfolding of `ZpJoin.IsJoinFace`. -/
theorem isJoinFace_def {ι : Type*} {p : ℕ} (s : Finset (ι × ZMod p)) :
    IsJoinFace s = (∀ u ∈ s, ∀ v ∈ s, u.1 = v.1 → u.2 = v.2) := by rfl

@[simp, grind =]
theorem isJoinFace_iff {ι : Type*} {p : ℕ} {s : Finset (ι × ZMod p)} :
    IsJoinFace s ↔ ∀ u ∈ s, ∀ v ∈ s, u.1 = v.1 → u.2 = v.2 := by rfl

/-- Decidability of `ZpJoin.IsJoinFace` over any decidable index type. -/
instance instDecidableIsJoinFace {ι : Type*} [DecidableEq ι] {p : ℕ}
    (s : Finset (ι × ZMod p)) : Decidable (IsJoinFace s) :=
  inferInstanceAs (Decidable (∀ u ∈ s, ∀ v ∈ s, u.1 = v.1 → u.2 = v.2))

/-- A nonempty `P`-valid finite subset of `V`, representing a vertex of the barycentric subdivision
of the abstract simplicial complex `(V, P)`. -/
@[ext]
structure BarySimplex {V : Type*} (P : Finset V → Prop) where
  /-- The underlying finite vertex set of the simplex. -/
  carrier : Finset V
  /-- Nonemptiness of the underlying finite set. -/
  nonempty : carrier.Nonempty
  /-- Simplicial validity of the underlying finite set. -/
  valid : P carrier
deriving DecidableEq

/-- Finite enumeration of `ZpJoin.BarySimplex P` over a finite ground type `V`. -/
instance instFintypeBarySimplex {V : Type*} [Fintype V]
    {P : Finset V → Prop} [DecidablePred P] : Fintype (BarySimplex P) :=
  Fintype.ofEquiv { s : Finset V // s.Nonempty ∧ P s }
    { toFun := fun s ↦ ⟨s.val, s.property.1, s.property.2⟩, invFun :=
      fun s ↦ ⟨s.carrier, s.nonempty, s.valid⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- A `(k + 1)`-tuple of vertices in `V` whose image satisfies the simplicial predicate `P`. -/
@[ext]
structure ChainSimplex {V : Type*} [DecidableEq V] (P : Finset V → Prop) (k : ℕ) where
  /-- Underlying `(k + 1)`-tuple of vertices. -/
  tuple : Fin (k + 1) → V
  /-- Simplicial validity of the image of `tuple`. -/
  valid : P (Finset.univ.image tuple)

/-- Decidable equality on `ZpJoin.ChainSimplex P k`. -/
instance instDecidableEqChainSimplex {V : Type*} [DecidableEq V] {P : Finset V → Prop} (k : ℕ) :
    DecidableEq (ChainSimplex P k) := fun a b ↦
  decidable_of_iff (a.tuple = b.tuple) ChainSimplex.ext_iff.symm

/-- Finite enumeration of `ZpJoin.ChainSimplex P k` over a finite ground type `V`. -/
instance instFintypeChainSimplex {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finset V → Prop} [DecidablePred P] (k : ℕ) : Fintype (ChainSimplex P k) :=
  Fintype.ofEquiv { v : Fin (k + 1) → V // P (Finset.univ.image v) }
    { toFun := fun v ↦ ⟨v.val, v.property⟩, invFun := fun v ↦ ⟨v.tuple, v.valid⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Specialization of `ZpJoin.ChainSimplex` to `Fin n × ZMod p` join simplices. -/
abbrev ValidJoinTuple (p n k : ℕ) : Type :=
  ChainSimplex (IsJoinFace (ι := Fin n) (p := p)) k

/-- A finite set of barycentric vertices forms a simplex of the barycentric subdivision if and only
if their underlying carriers are pairwise comparable under inclusion. -/
@[expose]
def IsInclusionChain {V : Type*} {P : Finset V → Prop}
    (S : Finset (BarySimplex P)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a.carrier ⊆ b.carrier ∨ b.carrier ⊆ a.carrier

/-- Definitional unfolding of `ZpJoin.IsInclusionChain`. -/
theorem isInclusionChain_def {V : Type*} {P : Finset V → Prop} (S : Finset (BarySimplex P)) :
    IsInclusionChain S = (∀ a ∈ S, ∀ b ∈ S, a.carrier ⊆ b.carrier ∨ b.carrier ⊆ a.carrier) := by
  rfl

@[simp, grind =]
theorem isInclusionChain_iff {V : Type*} {P : Finset V → Prop} {S : Finset (BarySimplex P)} :
    IsInclusionChain S ↔ ∀ a ∈ S, ∀ b ∈ S, a.carrier ⊆ b.carrier ∨ b.carrier ⊆ a.carrier := by
  rfl

/-- Decidability of `ZpJoin.IsInclusionChain` over a decidable vertex type. -/
instance instDecidableIsInclusionChain {V : Type*} [DecidableEq V] {P : Finset V → Prop}
    (S : Finset (BarySimplex P)) : Decidable (IsInclusionChain S) :=
  inferInstanceAs (Decidable (∀ a ∈ S, ∀ b ∈ S, a.carrier ⊆ b.carrier ∨ b.carrier ⊆ a.carrier))

/-- Cyclic `ZMod p`-shift on vertices `ι × ZMod p` of `(ZMod p)^{* ι}`. -/
@[expose]
def shiftJoinVertex {ι : Type*} {p : ℕ} (g : ZMod p) (u : ι × ZMod p) : ι × ZMod p :=
  (u.1, g + u.2)

/-- Definitional unfolding of `ZpJoin.shiftJoinVertex`. -/
theorem shiftJoinVertex_def {ι : Type*} {p : ℕ} (g : ZMod p) (u : ι × ZMod p) :
    shiftJoinVertex g u = (u.1, g + u.2) := by rfl

@[simp, grind =]
theorem shiftJoinVertex_fst {ι : Type*} {p : ℕ} (g : ZMod p) (u : ι × ZMod p) :
    (shiftJoinVertex g u).1 = u.1 := by rfl

@[simp, grind =]
theorem shiftJoinVertex_snd {ι : Type*} {p : ℕ} (g : ZMod p) (u : ι × ZMod p) :
    (shiftJoinVertex g u).2 = g + u.2 := by rfl

@[simp]
theorem shiftJoinVertex_zero {ι : Type*} {p : ℕ} (u : ι × ZMod p) :
    shiftJoinVertex (0 : ZMod p) u = u := by ext <;> simp [shiftJoinVertex]

@[simp]
theorem shiftJoinVertex_add {ι : Type*} {p : ℕ} (g h : ZMod p) (u : ι × ZMod p) :
    shiftJoinVertex (g + h) u = shiftJoinVertex g (shiftJoinVertex h u) := by
  ext <;> simp [shiftJoinVertex, add_assoc]

theorem shiftJoinVertex_injective {ι : Type*} {p : ℕ} (g : ZMod p) :
    Function.Injective (shiftJoinVertex g : ι × ZMod p → ι × ZMod p) := by
  intro u v h
  dsimp only [shiftJoinVertex] at h
  exact Prod.ext (Prod.ext_iff.mp h).1 (add_left_cancel (Prod.ext_iff.mp h).2)

/-- Induced `ZMod p`-shift on vertices of the first barycentric subdivision of `(ZMod p)^{* ι}`. -/
@[expose]
def shiftSd1 {ι : Type*} [DecidableEq ι] {p : ℕ} (g : ZMod p)
    (s : BarySimplex (IsJoinFace (ι := ι) (p := p))) :
    BarySimplex (IsJoinFace (ι := ι) (p := p)) where
  carrier := s.carrier.image (shiftJoinVertex g)
  nonempty := s.nonempty.image _
  valid u hu v hv huv := by
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
    simp only [shiftJoinVertex_fst, shiftJoinVertex_snd] at huv ⊢
    rw [s.valid u₀ hu₀ v₀ hv₀ huv]

@[simp, grind =]
theorem shiftSd1_carrier {ι : Type*} [DecidableEq ι] {p : ℕ} (g : ZMod p)
    (s : BarySimplex (IsJoinFace (ι := ι) (p := p))) :
    (shiftSd1 g s).carrier = s.carrier.image (shiftJoinVertex g) := by rfl

@[simp]
theorem shiftSd1_zero {ι : Type*} [DecidableEq ι] {p : ℕ}
    (s : BarySimplex (IsJoinFace (ι := ι) (p := p))) :
    shiftSd1 (0 : ZMod p) s = s := by ext u; simp

@[simp]
theorem shiftSd1_add {ι : Type*} [DecidableEq ι] {p : ℕ} (g h : ZMod p)
    (s : BarySimplex (IsJoinFace (ι := ι) (p := p))) :
    shiftSd1 (g + h) s = shiftSd1 g (shiftSd1 h s) := by
  ext u; simp [Finset.image_image, Function.comp_def]

theorem shiftSd1_subset_iff {ι : Type*} [DecidableEq ι] {p : ℕ} (g : ZMod p)
    {s t : BarySimplex (IsJoinFace (ι := ι) (p := p))} :
    (shiftSd1 g s).carrier ⊆ (shiftSd1 g t).carrier ↔ s.carrier ⊆ t.carrier :=
  Finset.image_subset_image_iff (shiftJoinVertex_injective g)

theorem shiftSd1_injective {ι : Type*} [DecidableEq ι] {p : ℕ} (g : ZMod p) :
    Function.Injective (shiftSd1 g : BarySimplex (IsJoinFace (ι := ι) (p := p)) → _) :=
  fun _ _ h ↦ BarySimplex.ext (by
    simpa only [shiftSd1_carrier, Finset.image_inj (shiftJoinVertex_injective g)] using
      congrArg BarySimplex.carrier h)

/-- Induced `ZMod p`-shift on vertices of the second barycentric subdivision of
`(ZMod p)^{* ι}`. -/
@[expose]
def shiftSd2 {ι : Type*} [DecidableEq ι] {p : ℕ} (g : ZMod p)
    (S : BarySimplex (IsInclusionChain (V := ι × ZMod p) (P := IsJoinFace))) :
    BarySimplex (IsInclusionChain (V := ι × ZMod p) (P := IsJoinFace)) where
  carrier := S.carrier.image (shiftSd1 g)
  nonempty := S.nonempty.image _
  valid a ha b hb := by
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    simpa only [shiftSd1_subset_iff] using S.valid a₀ ha₀ b₀ hb₀

@[simp, grind =]
theorem shiftSd2_carrier {ι : Type*} [DecidableEq ι] {p : ℕ} (g : ZMod p)
    (S : BarySimplex (IsInclusionChain (V := ι × ZMod p) (P := IsJoinFace))) :
    (shiftSd2 g S).carrier = S.carrier.image (shiftSd1 g) := by rfl

@[simp]
theorem shiftSd2_zero {ι : Type*} [DecidableEq ι] {p : ℕ}
    (S : BarySimplex (IsInclusionChain (V := ι × ZMod p) (P := IsJoinFace))) :
    shiftSd2 (0 : ZMod p) S = S := by ext a; simp

@[simp]
theorem shiftSd2_add {ι : Type*} [DecidableEq ι] {p : ℕ} (g h : ZMod p)
    (S : BarySimplex (IsInclusionChain (V := ι × ZMod p) (P := IsJoinFace))) :
    shiftSd2 (g + h) S = shiftSd2 g (shiftSd2 h S) := by
  ext a; simp [Finset.image_image, Function.comp_def]

theorem shiftSd2_subset_iff {ι : Type*} [DecidableEq ι] {p : ℕ} (g : ZMod p)
    {S T : BarySimplex (IsInclusionChain (V := ι × ZMod p) (P := IsJoinFace))} :
    (shiftSd2 g S).carrier ⊆ (shiftSd2 g T).carrier ↔ S.carrier ⊆ T.carrier :=
  Finset.image_subset_image_iff (shiftSd1_injective g)

end Carriers

/-! ### 2. Simplicial Tuple Chains and Abstract Boundary Algebra -/

section ChainAlgebra

private def Hered {V : Type*} (P : Finset V → Prop) : Prop :=
  ∀ ⦃s t : Finset V⦄, s ⊆ t → P t → P s

private lemma hered_isJoinFace {ι : Type*} {p : ℕ} :
    Hered (IsJoinFace (ι := ι) (p := p)) :=
  fun _ _ hst ht u hu v hv huv ↦ ht u (hst hu) v (hst hv) huv

private lemma hered_isInclusionChain {V : Type*} {P : Finset V → Prop} :
    Hered (IsInclusionChain (V := V) (P := P)) :=
  fun _ _ hst ht a ha b hb ↦ ht a (hst ha) b (hst hb)

private lemma succAbove_succAbove_le {k : ℕ} {i j : Fin (k + 2)} (hij : i ≤ j) (r : Fin (k + 1)) :
    i.castSucc.succAbove (j.succAbove r) = j.succ.succAbove (i.succAbove r) := by
  have hij_val : i.val ≤ j.val := hij
  ext
  simp only [Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, not_lt] at * <;> omega

private def bindChain {α β R : Type*} [Fintype α] [CommRing R]
    (L : α → β → R) (c : α → R) (w : β) : R :=
  ∑ v : α, c v * L v w

private lemma bindChain_zero {α β R : Type*} [Fintype α] [CommRing R] (L : α → β → R) :
    bindChain L (0 : α → R) = 0 := by
  ext w; simp [bindChain]

private lemma bindChain_add {α β R : Type*} [Fintype α] [CommRing R] (L : α → β → R)
    (c₁ c₂ : α → R) :
    bindChain L (c₁ + c₂) = bindChain L c₁ + bindChain L c₂ := by
  ext w; simp [bindChain, add_mul, Finset.sum_add_distrib]

private lemma bindChain_sub {α β R : Type*} [Fintype α] [CommRing R] (L : α → β → R)
    (c₁ c₂ : α → R) :
    bindChain L (c₁ - c₂) = bindChain L c₁ - bindChain L c₂ := by
  ext w; simp [bindChain, sub_mul, Finset.sum_sub_distrib]

private lemma bindChain_smul {α β R : Type*} [Fintype α] [CommRing R] (L : α → β → R)
    (r : R) (c : α → R) :
    bindChain L (r • c) = r • bindChain L c := by
  ext w
  simp only [bindChain, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private lemma bindChain_sum {ι α β R : Type*} [Fintype α] [CommRing R] (L : α → β → R)
    (s : Finset ι) (f : ι → α → R) :
    bindChain L (∑ i ∈ s, f i) = ∑ i ∈ s, bindChain L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact bindChain_zero L
  | insert a s ha ih => rw [Finset.sum_insert ha, bindChain_add, ih, Finset.sum_insert ha]

private lemma bindChain_single {α β R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (L : α → β → R) (v₀ : α) (r : R) :
    bindChain L (Pi.single v₀ r) = r • L v₀ := by
  ext w
  simp only [bindChain, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single v₀ (fun v _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ v₀) h)]
  simp

private lemma bindChain_bindChain {α β γ R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (M : β → γ → R) (L : α → β → R) (c : α → R) :
    bindChain M (bindChain L c) = bindChain (fun v ↦ bindChain M (L v)) c := by
  ext u
  simp only [bindChain, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private def shiftChain {G α R : Type*} [AddGroup G] (act : G → α → α) (g : G)
    (c : α → R) (w : α) : R :=
  c (act (-g) w)

private lemma shiftChain_single {G α R : Type*} [AddGroup G] [DecidableEq α] [Zero R]
    (act : G → α → α) (h0 : ∀ x, act 0 x = x)
    (hadd : ∀ g h x, act (g + h) x = act g (act h x))
    (g : G) (v : α) (r : R) :
    shiftChain act g (Pi.single v r) = Pi.single (act g v) r := by
  ext w
  simp only [shiftChain, Pi.single_apply]
  have heq : (act (-g) w = v) ↔ (w = act g v) :=
    ⟨fun h ↦ by rw [← h, ← hadd, add_neg_cancel, h0],
     fun h ↦ by rw [h, ← hadd, neg_add_cancel, h0]⟩
  by_cases hw : w = act g v
  · rw [ite_eq_left (heq.mpr hw), ite_eq_left hw]
  · rw [ite_eq_right (mt heq.mp hw), ite_eq_right hw]

private lemma bindChain_shiftChain {G α β R : Type*} [AddGroup G] [Fintype α] [CommRing R]
    (actA : G → α → α) (h0A : ∀ x, actA 0 x = x)
    (haddA : ∀ g h x, actA (g + h) x = actA g (actA h x))
    (actB : G → β → β) (L : α → β → R)
    (hL : ∀ g v, L (actA g v) = shiftChain actB g (L v))
    (g : G) (c : α → R) :
    bindChain L (shiftChain actA g c) = shiftChain actB g (bindChain L c) := by
  let e : α ≃ α :=
    { toFun := actA g
      invFun := actA (-g)
      left_inv := fun x ↦ by rw [← haddA, neg_add_cancel, h0A]
      right_inv := fun x ↦ by rw [← haddA, add_neg_cancel, h0A] }
  ext w
  simp only [bindChain, shiftChain]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have he : actA (-g) (e u) = u := e.symm_apply_apply u
  change c (actA (-g) (e u)) * L (actA g u) w = c u * L u (actB (-g) w)
  rw [he, hL g u]
  rfl

private def augChain {α R : Type*} [Fintype α] [CommRing R] (c : α → R) : R :=
  ∑ v : α, c v

private lemma augChain_add {α R : Type*} [Fintype α] [CommRing R] (c₁ c₂ : α → R) :
    augChain (c₁ + c₂) = augChain c₁ + augChain c₂ := by
  simp [augChain, Finset.sum_add_distrib]

private lemma augChain_sub {α R : Type*} [Fintype α] [CommRing R] (c₁ c₂ : α → R) :
    augChain (c₁ - c₂) = augChain c₁ - augChain c₂ := by
  simp [augChain, Finset.sum_sub_distrib]

private lemma augChain_smul {α R : Type*} [Fintype α] [CommRing R] (r : R) (c : α → R) :
    augChain (r • c) = r * augChain c := by
  simp [augChain, Finset.mul_sum]

private lemma augChain_single {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (v₀ : α) (r : R) :
    augChain (Pi.single v₀ r : α → R) = r := by
  simp [augChain]

private lemma augChain_bindChain {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (L : α → β → R) (hL : ∀ v, augChain (L v) = 1) (c : α → R) :
    augChain (bindChain L c) = augChain c := by
  simp only [augChain, bindChain]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.mul_sum]
  change c v * augChain (L v) = c v
  rw [hL v, mul_one]

private def abstractTupleBoundary {T : ℕ → Type*} [∀ k, DecidableEq (T k)]
    {R : Type*} [CommRing R] (face : ∀ {k}, Fin (k + 2) → T (k + 1) → T k)
    {k : ℕ} (v : T (k + 1)) : T k → R :=
  ∑ i : Fin (k + 2), ((-1 : R) ^ (i : ℕ)) • Pi.single (face i v) (1 : R)

private def abstractBoundary {T : ℕ → Type*} [∀ k, Fintype (T k)] [∀ k, DecidableEq (T k)]
    {R : Type*} [CommRing R] (face : ∀ {k}, Fin (k + 2) → T (k + 1) → T k)
    {k : ℕ} (c : T (k + 1) → R) : T k → R :=
  bindChain (abstractTupleBoundary face) c

private lemma augChain_abstractBoundary {T : ℕ → Type*} [∀ k, Fintype (T k)]
    [∀ k, DecidableEq (T k)] {R : Type*} [CommRing R]
    (face : ∀ {k}, Fin (k + 2) → T (k + 1) → T k) (c : T 1 → R) :
    augChain (abstractBoundary face c) = 0 := by
  simp only [abstractBoundary, augChain, bindChain]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [← Finset.mul_sum]
  have h0 : augChain (abstractTupleBoundary (R := R) face (k := 0) v) = 0 := by
    simp [abstractTupleBoundary, Fin.sum_univ_two, augChain_add, augChain_smul, augChain_single]
  change c v * augChain (abstractTupleBoundary (R := R) face (k := 0) v) = 0
  rw [h0, mul_zero]

private lemma abstractBoundary_abstractBoundary {T : ℕ → Type*} [∀ k, Fintype (T k)]
    [∀ k, DecidableEq (T k)] {R : Type*} [CommRing R]
    (face : ∀ {k}, Fin (k + 2) → T (k + 1) → T k)
    (hcomm : ∀ {k} (i j : Fin (k + 2)), i ≤ j → ∀ v : T (k + 2),
      face j (face i.castSucc v) = face i (face j.succ v))
    {k : ℕ} (c : T (k + 2) → R) :
    abstractBoundary face (abstractBoundary face c) = 0 := by
  rw [abstractBoundary, abstractBoundary, bindChain_bindChain]
  suffices h : ∀ v : T (k + 2),
      bindChain (abstractTupleBoundary (R := R) face)
        (abstractTupleBoundary (R := R) face v) = 0 by
    have hfun : (fun v ↦ bindChain (abstractTupleBoundary (R := R) face)
        (abstractTupleBoundary (R := R) face v)) = fun _ ↦ 0 := funext h
    rw [hfun]
    ext w; simp [bindChain]
  intro v
  rw [abstractTupleBoundary, bindChain_sum]
  simp only [bindChain_smul, bindChain_single, one_smul, abstractTupleBoundary]
  let f : Fin (k + 3) × Fin (k + 2) → T k → R := fun p ↦
    ((-1 : R) ^ (p.1 : ℕ) * (-1 : R) ^ (p.2 : ℕ)) •
      Pi.single (face p.2 (face p.1 v)) 1
  have hconv : (∑ i : Fin (k + 3), ((-1 : R) ^ (i : ℕ)) •
      ∑ j : Fin (k + 2), ((-1 : R) ^ (j : ℕ)) • Pi.single (face j (face i v)) (1 : R)) =
      ∑ p : Fin (k + 3) × Fin (k + 2), f p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext w
    simp [f, Finset.mul_sum, mul_assoc]
  rw [hconv]
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))))
    (p := fun p ↦ p.1 ≤ p.2.castSucc)]
  let S := (Finset.univ : Finset (Fin (k + 2) × Fin (k + 2))).filter (fun q ↦ q.1 ≤ q.2)
  have hinjL : Function.Injective (fun q : Fin (k + 2) × Fin (k + 2) ↦ (q.1.castSucc, q.2)) :=
    fun _ _ h ↦ Prod.ext (Fin.castSucc_inj.mp (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  have hinjR : Function.Injective (fun q : Fin (k + 2) × Fin (k + 2) ↦ (q.2.succ, q.1)) :=
    fun _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Fin.succ_inj.mp (Prod.ext_iff.mp h).1)
  let embL : Fin (k + 2) × Fin (k + 2) ↪ Fin (k + 3) × Fin (k + 2) := ⟨_, hinjL⟩
  let embR : Fin (k + 2) × Fin (k + 2) ↪ Fin (k + 3) × Fin (k + 2) := ⟨_, hinjR⟩
  have hL : (Finset.univ.filter fun p : Fin (k + 3) × Fin (k + 2) ↦ p.1 ≤ p.2.castSucc) =
      S.map embL := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, S, embL]
    exact ⟨fun hab ↦ ⟨(⟨a.val, lt_of_le_of_lt hab b.isLt⟩, b), hab, Prod.ext (Fin.ext rfl) rfl⟩,
      fun ⟨⟨i, j⟩, hij, heq⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact hij⟩
  have hR : (Finset.univ.filter fun p : Fin (k + 3) × Fin (k + 2) ↦ ¬ p.1 ≤ p.2.castSucc) =
      S.map embR := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_map,
      Function.Embedding.coeFn_mk, S, embR]
    constructor
    · intro hab
      cases a using Fin.cases with
      | zero => exact absurd (Fin.zero_le _) (not_le.mpr hab)
      | succ a' => exact ⟨(b, a'), Fin.castSucc_lt_succ_iff.mp hab, rfl⟩
    · rintro ⟨⟨i, j⟩, hij, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      exact Fin.castSucc_lt_succ_iff.mpr hij
  rw [hL, hR, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hqle : q.1 ≤ q.2 := (Finset.mem_filter.mp hq).2
  ext w
  simp only [Function.Embedding.coeFn_mk, embL, embR, f, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, Fin.val_castSucc, Fin.val_succ, hcomm q.1 q.2 hqle v]
  rw [pow_succ]; ring

private def faceTuple {V : Type*} [DecidableEq V] {P : Finset V → Prop} (hP : Hered P)
    {k : ℕ} (i : Fin (k + 2)) (v : ChainSimplex P (k + 1)) : ChainSimplex P k where
  tuple := v.tuple ∘ i.succAbove
  valid := hP (by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem v.tuple (Finset.mem_univ (i.succAbove j))) v.valid

private def chainBoundary {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {P : Finset V → Prop} [DecidablePred P] (hP : Hered P) {k : ℕ}
    (c : ChainSimplex P (k + 1) → R) : ChainSimplex P k → R :=
  abstractBoundary (faceTuple hP) c

end ChainAlgebra

/-! ### 3. Barycentric Subdivision Operator and Ordered Join Projection -/

section SubdivisionAndProjection

private lemma sum_perm_sign_eq_zero_of_sign_neg_one {n : ℕ} {R : Type*} [CommRing R]
    {σ : Equiv.Perm (Fin n)} (hsign : Equiv.Perm.sign σ = -1)
    (F : Equiv.Perm (Fin n) → R) (hF : ∀ π, F (π * σ) = F π) :
    ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : R) • F π = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (p := fun π ↦ Equiv.Perm.sign π = 1)]
  let E := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π ↦ Equiv.Perm.sign π = 1)
  let mulEmb : Equiv.Perm (Fin n) ↪ Equiv.Perm (Fin n) := ⟨fun π ↦ π * σ, mul_left_injective σ⟩
  have hodd_set : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ¬ Equiv.Perm.sign π = 1) =
      E.map mulEmb := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, E, mulEmb]
    constructor
    · intro hne1
      have hm1 : Equiv.Perm.sign τ = -1 :=
        (Int.units_eq_one_or (Equiv.Perm.sign τ)).resolve_left hne1
      refine ⟨τ * σ⁻¹, ?_, by simp⟩
      rw [map_mul, Equiv.Perm.sign_inv, hm1, hsign]; decide
    · rintro ⟨π, hπ1, rfl⟩
      rw [map_mul, hπ1, hsign]; decide
  change (∑ π ∈ E, ((Equiv.Perm.sign π : ℤ) : R) • F π) +
      (∑ π ∈ Finset.univ.filter (fun π ↦ ¬ Equiv.Perm.sign π = 1),
        ((Equiv.Perm.sign π : ℤ) : R) • F π) = 0
  rw [hodd_set, Finset.sum_map, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun π hπ ↦ ?_
  have hπ1 : Equiv.Perm.sign π = 1 := (Finset.mem_filter.mp hπ).2
  have hπσ : Equiv.Perm.sign (π * σ) = -1 := by rw [map_mul, hπ1, hsign]; decide
  simp [mulEmb, hπ1, hπσ, hF π]

private def flagVertex {V : Type*} [DecidableEq V] {P : Finset V → Prop} (hP : Hered P)
    {k : ℕ} (v : ChainSimplex P k) (π : Equiv.Perm (Fin (k + 1))) (t : Fin (k + 1)) :
    BarySimplex P where
  carrier := (Finset.Ici t).image (v.tuple ∘ π)
  nonempty := ⟨v.tuple (π t), Finset.mem_image.mpr ⟨t, Finset.mem_Ici.mpr le_rfl, rfl⟩⟩
  valid := hP (by
    intro x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem v.tuple (Finset.mem_univ (π r))) v.valid

private def flagTuple {V : Type*} [DecidableEq V] {P : Finset V → Prop} (hP : Hered P)
    {k : ℕ} (v : ChainSimplex P k) (π : Equiv.Perm (Fin (k + 1))) :
    ChainSimplex (IsInclusionChain (V := V) (P := P)) k where
  tuple := flagVertex hP v π
  valid := by
    intro a ha b hb
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hb
    rcases le_total t₁ t₂ with hle | hle
    · exact Or.inr (Finset.image_subset_image fun r hr ↦
        Finset.mem_Ici.mpr (hle.trans (Finset.mem_Ici.mp hr)))
    · exact Or.inl (Finset.image_subset_image fun r hr ↦
        Finset.mem_Ici.mpr (hle.trans (Finset.mem_Ici.mp hr)))

private def sdTuple {V R : Type*} [DecidableEq V] [CommRing R] {P : Finset V → Prop}
    (hP : Hered P) {k : ℕ} (v : ChainSimplex P k) :
    ChainSimplex (IsInclusionChain (V := V) (P := P)) k → R :=
  ∑ π : Equiv.Perm (Fin (k + 1)),
    ((Equiv.Perm.sign π : ℤ) : R) • Pi.single (flagTuple hP v π) (1 : R)

private def sdChain {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {P : Finset V → Prop} [DecidablePred P] (hP : Hered P) {k : ℕ}
    (c : ChainSimplex P k → R) :
    ChainSimplex (IsInclusionChain (V := V) (P := P)) k → R :=
  bindChain (sdTuple hP) c

private lemma augChain_sdChain {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {P : Finset V → Prop} [DecidablePred P] (hP : Hered P)
    (c : ChainSimplex P 0 → R) :
    augChain (sdChain hP c) = augChain c := by
  refine augChain_bindChain (sdTuple hP) (fun v ↦ ?_) c
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ 1, fun π _ ↦
      Equiv.ext fun x ↦ Fin.ext (by have h1 := (π x).isLt; have h2 := x.isLt; omega)⟩
  dsimp only [sdTuple]
  rw [huniv, Finset.sum_singleton, map_one, Units.val_one, Int.cast_one, one_smul,
    augChain_single]

private lemma flagTuple_face_zero_decomposeFin'Symm {V : Type*} [DecidableEq V]
    {P : Finset V → Prop} (hP : Hered P) {k : ℕ} (v : ChainSimplex P (k + 1))
    (i : Fin (k + 2)) (σ : Equiv.Perm (Fin (k + 1))) :
    faceTuple hered_isInclusionChain 0 (flagTuple hP v (Equiv.Perm.decomposeFin'Symm i σ)) =
      flagTuple hP (faceTuple hP i v) σ := by
  ext t x
  change x ∈ (Finset.Ici t.succ).image (v.tuple ∘ Equiv.Perm.decomposeFin'Symm i σ) ↔
    x ∈ (Finset.Ici t).image ((v.tuple ∘ i.succAbove) ∘ σ)
  simp only [Finset.mem_image, Finset.mem_Ici, Function.comp_apply]
  constructor
  · rintro ⟨r, hr, rfl⟩
    cases r using Fin.cases with
    | zero => exact absurd hr (not_le_of_gt (Fin.succ_pos t))
    | succ r' =>
      exact ⟨r', Fin.succ_le_succ_iff.mp hr, by rw [Equiv.Perm.decomposeFin'Symm_succ]⟩
  · rintro ⟨r', hr', rfl⟩
    exact ⟨r'.succ, Fin.succ_le_succ_iff.mpr hr', by rw [Equiv.Perm.decomposeFin'Symm_succ]⟩

private lemma flagTuple_face_succ_mul_swap {V : Type*} [DecidableEq V]
    {P : Finset V → Prop} (hP : Hered P) {k : ℕ} (v : ChainSimplex P (k + 1))
    (r : Fin (k + 1)) (π : Equiv.Perm (Fin (k + 2))) :
    faceTuple hered_isInclusionChain r.succ
        (flagTuple hP v (π * Equiv.swap r.castSucc r.succ)) =
      faceTuple hered_isInclusionChain r.succ (flagTuple hP v π) := by
  ext t x
  let t' := r.succ.succAbove t
  have ht' : t'.val ≠ r.val + 1 := fun hv ↦ Fin.succAbove_ne r.succ t (Fin.ext hv)
  change x ∈ (Finset.Ici t').image (v.tuple ∘ (π * Equiv.swap r.castSucc r.succ)) ↔
    x ∈ (Finset.Ici t').image (v.tuple ∘ π)
  have hlt_cs : r.castSucc ≤ r.succ := Fin.le_iff_val_le_val.mpr (Nat.le_succ r.val)
  have hmem_iff (s : Fin (k + 2)) :
      t' ≤ s ↔ t' ≤ Equiv.swap r.castSucc r.succ s := by
    by_cases hs1 : s = r.castSucc
    · subst hs1
      rw [Equiv.swap_apply_left]
      refine ⟨fun h ↦ h.trans hlt_cs, fun h ↦ Fin.le_iff_val_le_val.mpr ?_⟩
      rw [Fin.val_castSucc]
      have hv : t'.val ≤ r.val + 1 := h
      omega
    · by_cases hs2 : s = r.succ
      · subst hs2
        rw [Equiv.swap_apply_right]
        refine ⟨fun h ↦ Fin.le_iff_val_le_val.mpr ?_, fun h ↦ h.trans hlt_cs⟩
        rw [Fin.val_castSucc]
        have hv : t'.val ≤ r.val + 1 := h
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hs1 hs2]
  simp only [Finset.mem_image, Finset.mem_Ici, Function.comp_apply, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨Equiv.swap r.castSucc r.succ s, (hmem_iff s).mp hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨Equiv.swap r.castSucc r.succ s, ?_, by simp⟩
    have h := (hmem_iff (Equiv.swap r.castSucc r.succ s)).mpr
    rw [Equiv.swap_apply_self] at h
    exact h hs

private lemma chainBoundary_sdChain {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {P : Finset V → Prop} [DecidablePred P] (hP : Hered P) {k : ℕ}
    (c : ChainSimplex P (k + 1) → R) :
    chainBoundary hered_isInclusionChain (sdChain hP c) = sdChain hP (chainBoundary hP c) := by
  rw [chainBoundary, abstractBoundary, sdChain, bindChain_bindChain,
    chainBoundary, abstractBoundary, sdChain, bindChain_bindChain]
  suffices h : ∀ v : ChainSimplex P (k + 1),
      bindChain (abstractTupleBoundary (R := R) (faceTuple hered_isInclusionChain)) (sdTuple hP v) =
        bindChain (sdTuple hP) (abstractTupleBoundary (R := R) (faceTuple hP) v) by
    rw [funext h]
  intro v
  rw [sdTuple, bindChain_sum, abstractTupleBoundary, bindChain_sum]
  simp only [bindChain_smul, bindChain_single, one_smul, abstractTupleBoundary]
  have hconv : (∑ π : Equiv.Perm (Fin (k + 2)), ((Equiv.Perm.sign π : ℤ) : R) •
      ∑ j : Fin (k + 2), ((-1 : R) ^ (j : ℕ)) •
        Pi.single (faceTuple hered_isInclusionChain j (flagTuple hP v π)) (1 : R)) =
      ∑ π : Equiv.Perm (Fin (k + 2)), ∑ j : Fin (k + 2),
        ((Equiv.Perm.sign π : ℤ) : R) • ((-1 : R) ^ (j : ℕ)) •
          Pi.single (faceTuple hered_isInclusionChain j (flagTuple hP v π)) (1 : R) := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ext w; simp [Finset.mul_sum]
  rw [hconv, Finset.sum_comm, Fin.sum_univ_succ]
  have htail : ∑ r : Fin (k + 1), ∑ π : Equiv.Perm (Fin (k + 2)),
      ((Equiv.Perm.sign π : ℤ) : R) • ((-1 : R) ^ (r.succ : ℕ)) •
        Pi.single (faceTuple hered_isInclusionChain r.succ (flagTuple hP v π)) (1 : R) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hswap : Equiv.Perm.sign (Equiv.swap r.castSucc r.succ) = -1 :=
      Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne
    exact sum_perm_sign_eq_zero_of_sign_neg_one hswap
      (fun π ↦ ((-1 : R) ^ (r.succ : ℕ)) •
        Pi.single (faceTuple hered_isInclusionChain r.succ (flagTuple hP v π)) (1 : R))
      (fun π ↦ by rw [flagTuple_face_succ_mul_swap])
  rw [htail, add_zero]
  simp only [Fin.val_zero, pow_zero, one_smul]
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrhs : ((-1 : R) ^ (i : ℕ)) •
      (∑ σ : Equiv.Perm (Fin (k + 1)),
        ((Equiv.Perm.sign σ : ℤ) : R) • Pi.single (flagTuple hP (faceTuple hP i v) σ) (1 : R)) =
      ∑ σ : Equiv.Perm (Fin (k + 1)), ((-1 : R) ^ (i : ℕ)) •
        ((Equiv.Perm.sign σ : ℤ) : R) •
          Pi.single (flagTuple hP (faceTuple hP i v) σ) (1 : R) := by
    ext w; simp [Finset.mul_sum]
  rw [sdTuple, hrhs]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change ((Equiv.Perm.sign (Equiv.Perm.decomposeFin'Symm i σ) : ℤ) : R) •
      Pi.single (faceTuple hered_isInclusionChain 0
        (flagTuple hP v (Equiv.Perm.decomposeFin'Symm i σ))) (1 : R) =
    ((-1 : R) ^ (i : ℕ)) • ((Equiv.Perm.sign σ : ℤ) : R) •
      Pi.single (flagTuple hP (faceTuple hP i v) σ) (1 : R)
  rw [flagTuple_face_zero_decomposeFin'Symm, Equiv.Perm.sign_decomposeFin'Symm, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, smul_smul]

private def mapValidTuple {V W : Type*} [DecidableEq V] [DecidableEq W]
    {P : Finset V → Prop} {Q : Finset W → Prop} (f : V → W)
    (hf : ∀ s : Finset V, P s → Q (s.image f)) {k : ℕ}
    (v : ChainSimplex P k) : ChainSimplex Q k where
  tuple := f ∘ v.tuple
  valid := by
    have himg : Finset.univ.image (f ∘ v.tuple) = (Finset.univ.image v.tuple).image f := by
      rw [Finset.image_image]
    rw [himg]
    exact hf _ v.valid

private def pushValidChain {V W R : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    [CommRing R] {P : Finset V → Prop} [DecidablePred P] {Q : Finset W → Prop}
    (f : V → W) (hf : ∀ s : Finset V, P s → Q (s.image f)) {k : ℕ}
    (c : ChainSimplex P k → R) : ChainSimplex Q k → R :=
  bindChain (fun v ↦ Pi.single (mapValidTuple f hf v) 1) c

private lemma augChain_pushValidChain {V W R : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [CommRing R]
    {P : Finset V → Prop} [DecidablePred P] {Q : Finset W → Prop} [DecidablePred Q]
    (f : V → W) (hf : ∀ s : Finset V, P s → Q (s.image f))
    (c : ChainSimplex P 0 → R) :
    augChain (pushValidChain f hf c) = augChain c :=
  augChain_bindChain _ (fun _ ↦ augChain_single _ 1) c

private lemma chainBoundary_pushValidChain {V W R : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [CommRing R]
    {P : Finset V → Prop} [DecidablePred P] {Q : Finset W → Prop} [DecidablePred Q]
    (hP : Hered P) (hQ : Hered Q)
    (f : V → W) (hf : ∀ s : Finset V, P s → Q (s.image f)) {k : ℕ}
    (c : ChainSimplex P (k + 1) → R) :
    chainBoundary hQ (pushValidChain f hf c) = pushValidChain f hf (chainBoundary hP c) := by
  rw [chainBoundary, abstractBoundary, pushValidChain, bindChain_bindChain,
    chainBoundary, abstractBoundary, pushValidChain, bindChain_bindChain]
  suffices h : ∀ v : ChainSimplex P (k + 1),
      bindChain (abstractTupleBoundary (R := R) (faceTuple hQ))
        (Pi.single (mapValidTuple f hf v) 1) =
      bindChain (fun u ↦ Pi.single (mapValidTuple f hf u) 1)
        (abstractTupleBoundary (R := R) (faceTuple hP) v) by
    rw [funext h]
  intro v
  rw [bindChain_single, one_smul]
  nth_rw 2 [abstractTupleBoundary]
  rw [bindChain_sum]
  simp only [bindChain_smul, bindChain_single, one_smul, abstractTupleBoundary]
  rfl

/-! ### 4. Public Join-Tuple and Ordered-Join-Simplex Interfaces -/

/-- Cyclic `ZMod p`-shift on `ZpJoin.ValidJoinTuple p n k`. -/
@[expose]
def shiftValidJoinTuple {p n k : ℕ} (g : ZMod p) (v : ValidJoinTuple p n k) :
    ValidJoinTuple p n k where
  tuple r := shiftJoinVertex g (v.tuple r)
  valid := by
    intro u hu w hw huw
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hw
    simp only [shiftJoinVertex_fst, shiftJoinVertex_snd] at huw ⊢
    rw [v.valid (v.tuple r₁) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (v.tuple r₂) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) huw]

@[simp, grind =]
theorem shiftValidJoinTuple_tuple {p n k : ℕ} (g : ZMod p) (v : ValidJoinTuple p n k)
    (r : Fin (k + 1)) :
    (shiftValidJoinTuple g v).tuple r = shiftJoinVertex g (v.tuple r) := by rfl

@[simp]
theorem shiftValidJoinTuple_zero {p n k : ℕ} (v : ValidJoinTuple p n k) :
    shiftValidJoinTuple (0 : ZMod p) v = v := by ext r <;> simp

@[simp]
theorem shiftValidJoinTuple_add {p n k : ℕ} (g h : ZMod p) (v : ValidJoinTuple p n k) :
    shiftValidJoinTuple (g + h) v = shiftValidJoinTuple g (shiftValidJoinTuple h v) := by
  ext r <;> simp

/-- Deleting the `i`-th vertex of a `ZpJoin.ValidJoinTuple`. -/
@[expose]
def validJoinFace {p n k : ℕ} (i : Fin (k + 2)) (v : ValidJoinTuple p n (k + 1)) :
    ValidJoinTuple p n k where
  tuple := v.tuple ∘ i.succAbove
  valid u hu w hw huw := by
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hw
    exact v.valid _ (Finset.mem_image_of_mem v.tuple (Finset.mem_univ (i.succAbove r₁)))
      _ (Finset.mem_image_of_mem v.tuple (Finset.mem_univ (i.succAbove r₂))) huw

@[simp, grind =]
theorem validJoinFace_tuple {p n k : ℕ} (i : Fin (k + 2)) (v : ValidJoinTuple p n (k + 1))
    (r : Fin (k + 1)) :
    (validJoinFace i v).tuple r = v.tuple (i.succAbove r) := by rfl

/-- Augmentation of a `0`-chain on `ZpJoin.ValidJoinTuple p n 0`. -/
def validJoinAug {p n : ℕ} [NeZero p] (c : ValidJoinTuple p n 0 → ZMod p) : ZMod p :=
  augChain c

/-- Definitional unfolding of `ZpJoin.validJoinAug`. -/
theorem validJoinAug_def {p n : ℕ} [NeZero p] (c : ValidJoinTuple p n 0 → ZMod p) :
    validJoinAug c = ∑ v : ValidJoinTuple p n 0, c v := by rfl

theorem validJoinAug_sub {p n : ℕ} [NeZero p] (c₁ c₂ : ValidJoinTuple p n 0 → ZMod p) :
    validJoinAug (c₁ - c₂) = validJoinAug c₁ - validJoinAug c₂ := augChain_sub c₁ c₂

theorem validJoinAug_single {p n : ℕ} [NeZero p] (v : ValidJoinTuple p n 0) (r : ZMod p) :
    validJoinAug (Pi.single v r) = r := augChain_single v r

private lemma abstractBoundary_shift {G : Type*} [AddGroup G] (T : ℕ → Type*)
    [∀ k, Fintype (T k)] [∀ k, DecidableEq (T k)] {R : Type*} [CommRing R]
    (act : ∀ {k}, G → T k → T k) (h0 : ∀ {k} (x : T k), act 0 x = x)
    (hadd : ∀ {k} (g h : G) (x : T k), act (g + h) x = act g (act h x))
    (face : ∀ {k}, Fin (k + 2) → T (k + 1) → T k)
    (hface : ∀ {k} (h : G) (j : Fin (k + 2)) (v : T (k + 1)),
      act h (face j v) = face j (act h v))
    {k : ℕ} (g : G) (c : T (k + 1) → R) :
    abstractBoundary face (fun v ↦ c (act (-g) v)) =
      fun v ↦ abstractBoundary face c (act (-g) v) := by
  refine bindChain_shiftChain act h0 hadd act (abstractTupleBoundary face) (fun h v ↦ ?_) g c
  ext u
  simp only [abstractTupleBoundary, shiftChain, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsingle := shiftChain_single act h0 hadd h (face j v) (1 : R)
  rw [hface h j v] at hsingle
  exact congrArg (((-1 : R) ^ (j : ℕ)) * ·) (congrFun hsingle u).symm

/-- Simplicial boundary operator on `ZpJoin.ValidJoinTuple` chains. -/
def validJoinBoundary {p n k : ℕ} [NeZero p]
    (c : ValidJoinTuple p n (k + 1) → ZMod p) : ValidJoinTuple p n k → ZMod p :=
  chainBoundary hered_isJoinFace c

/-- Evaluation of `ZpJoin.validJoinBoundary` on a single basis tuple. -/
theorem validJoinBoundary_single {p n k : ℕ} [NeZero p] (v : ValidJoinTuple p n (k + 1)) :
    validJoinBoundary (Pi.single v 1) =
      ∑ i : Fin (k + 2), ((-1 : ZMod p) ^ (i : ℕ)) • Pi.single (validJoinFace i v) 1 := by
  rw [validJoinBoundary, chainBoundary, abstractBoundary, bindChain_single, one_smul]; rfl

theorem validJoinBoundary_add {p n k : ℕ} [NeZero p] (c₁ c₂ : ValidJoinTuple p n (k + 1) → ZMod p) :
    validJoinBoundary (c₁ + c₂) = validJoinBoundary c₁ + validJoinBoundary c₂ :=
  bindChain_add _ c₁ c₂

theorem validJoinBoundary_sub {p n k : ℕ} [NeZero p] (c₁ c₂ : ValidJoinTuple p n (k + 1) → ZMod p) :
    validJoinBoundary (c₁ - c₂) = validJoinBoundary c₁ - validJoinBoundary c₂ :=
  bindChain_sub _ c₁ c₂

theorem validJoinBoundary_smul {p n k : ℕ} [NeZero p] (r : ZMod p)
    (c : ValidJoinTuple p n (k + 1) → ZMod p) :
    validJoinBoundary (r • c) = r • validJoinBoundary c := bindChain_smul _ r c

theorem validJoinBoundary_sum {ι : Type*} {p n k : ℕ} [NeZero p] (s : Finset ι)
    (f : ι → ValidJoinTuple p n (k + 1) → ZMod p) :
    validJoinBoundary (∑ i ∈ s, f i) = ∑ i ∈ s, validJoinBoundary (f i) := bindChain_sum _ s f

theorem validJoinBoundary_zero {p n k : ℕ} [NeZero p] :
    validJoinBoundary (0 : ValidJoinTuple p n (k + 1) → ZMod p) = 0 := bindChain_zero _

theorem validJoinBoundary_shift {p n k : ℕ} [NeZero p] (g : ZMod p)
    (c : ValidJoinTuple p n (k + 1) → ZMod p) :
    validJoinBoundary (fun v ↦ c (shiftValidJoinTuple (-g) v)) =
      fun v ↦ validJoinBoundary c (shiftValidJoinTuple (-g) v) :=
  abstractBoundary_shift (ValidJoinTuple p n) shiftValidJoinTuple shiftValidJoinTuple_zero
    shiftValidJoinTuple_add (faceTuple hered_isJoinFace) (fun _ _ _ ↦ by ext r <;> rfl) g c

/-- An oriented `(k + 1)`-simplex of `(ZMod p)^{* (Fin m)}` with strictly increasing join-factor
coordinates. -/
@[ext]
structure OrderedJoinSimplex (p m k : ℕ) where
  /-- Underlying strictly-`Prod.fst`-increasing vertex tuple. -/
  tuple : Fin (k + 1) → Fin m × ZMod p
  /-- Strict monotonicity of the `Fin m` coordinates. -/
  strictMono : StrictMono (Prod.fst ∘ tuple)
deriving DecidableEq

/-- Finite enumeration of `ZpJoin.OrderedJoinSimplex p m k`. -/
instance instFintypeOrderedJoinSimplex (p m k : ℕ) [NeZero p] :
    Fintype (OrderedJoinSimplex p m k) :=
  Fintype.ofEquiv { s : Fin (k + 1) → Fin m × ZMod p // StrictMono (Prod.fst ∘ s) }
    { toFun := fun s ↦ ⟨s.val, s.property⟩, invFun := fun s ↦ ⟨s.tuple, s.strictMono⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Cyclic `ZMod p`-shift on `ZpJoin.OrderedJoinSimplex p m k`. -/
@[expose]
def shiftOrderedJoinSimplex {p m k : ℕ} (g : ZMod p) (s : OrderedJoinSimplex p m k) :
    OrderedJoinSimplex p m k where
  tuple r := shiftJoinVertex g (s.tuple r)
  strictMono := s.strictMono

@[simp, grind =]
theorem shiftOrderedJoinSimplex_tuple {p m k : ℕ} (g : ZMod p) (s : OrderedJoinSimplex p m k)
    (r : Fin (k + 1)) :
    (shiftOrderedJoinSimplex g s).tuple r = shiftJoinVertex g (s.tuple r) := by rfl

@[simp]
theorem shiftOrderedJoinSimplex_zero {p m k : ℕ} (s : OrderedJoinSimplex p m k) :
    shiftOrderedJoinSimplex (0 : ZMod p) s = s := by ext r <;> simp

@[simp]
theorem shiftOrderedJoinSimplex_add {p m k : ℕ} (g h : ZMod p) (s : OrderedJoinSimplex p m k) :
    shiftOrderedJoinSimplex (g + h) s =
      shiftOrderedJoinSimplex g (shiftOrderedJoinSimplex h s) := by ext r <;> simp

/-- Deleting the `j`-th vertex of a `ZpJoin.OrderedJoinSimplex`. -/
@[expose]
def orderedJoinFace {p m k : ℕ} (j : Fin (k + 2)) (s : OrderedJoinSimplex p m (k + 1)) :
    OrderedJoinSimplex p m k where
  tuple := s.tuple ∘ j.succAbove
  strictMono := s.strictMono.comp (Fin.strictMono_succAbove j)

/-- Augmentation of a `0`-chain on `ZpJoin.OrderedJoinSimplex p m 0`. -/
def orderedJoinAug {p m : ℕ} [NeZero p] (c : OrderedJoinSimplex p m 0 → ZMod p) : ZMod p :=
  augChain c

/-- Definitional unfolding of `ZpJoin.orderedJoinAug`. -/
theorem orderedJoinAug_def {p m : ℕ} [NeZero p] (c : OrderedJoinSimplex p m 0 → ZMod p) :
    orderedJoinAug c = ∑ s : OrderedJoinSimplex p m 0, c s := by rfl

theorem orderedJoinAug_sub {p m : ℕ} [NeZero p] (c₁ c₂ : OrderedJoinSimplex p m 0 → ZMod p) :
    orderedJoinAug (c₁ - c₂) = orderedJoinAug c₁ - orderedJoinAug c₂ := augChain_sub c₁ c₂

/-- Simplicial boundary operator on `ZpJoin.OrderedJoinSimplex` chains. -/
def orderedJoinBoundary {p m k : ℕ} [NeZero p]
    (c : OrderedJoinSimplex p m (k + 1) → ZMod p) : OrderedJoinSimplex p m k → ZMod p :=
  abstractBoundary orderedJoinFace c

theorem orderedJoinBoundary_sub {p m k : ℕ} [NeZero p]
    (c₁ c₂ : OrderedJoinSimplex p m (k + 1) → ZMod p) :
    orderedJoinBoundary (c₁ - c₂) = orderedJoinBoundary c₁ - orderedJoinBoundary c₂ :=
  bindChain_sub _ c₁ c₂

theorem orderedJoinBoundary_sum {ι : Type*} {p m k : ℕ} [NeZero p] (s : Finset ι)
    (f : ι → OrderedJoinSimplex p m (k + 1) → ZMod p) :
    orderedJoinBoundary (∑ i ∈ s, f i) = ∑ i ∈ s, orderedJoinBoundary (f i) := bindChain_sum _ s f

/-- The augmentation of any `1`-boundary in `ZpJoin.OrderedJoinSimplex` vanishes. -/
theorem orderedJoinAug_orderedJoinBoundary {p m : ℕ} [NeZero p]
    (c : OrderedJoinSimplex p m 1 → ZMod p) :
    orderedJoinAug (orderedJoinBoundary c) = 0 := augChain_abstractBoundary orderedJoinFace c

private lemma orderedJoinFace_comm {p m k : ℕ} (i j : Fin (k + 2)) (hij : i ≤ j)
    (s : OrderedJoinSimplex p m (k + 2)) :
    orderedJoinFace j (orderedJoinFace i.castSucc s) =
      orderedJoinFace i (orderedJoinFace j.succ s) :=
  OrderedJoinSimplex.ext (funext fun r ↦ congrArg s.tuple (succAbove_succAbove_le hij r))

/-- Double boundary vanishes on `ZpJoin.OrderedJoinSimplex` chains. -/
theorem orderedJoinBoundary_orderedJoinBoundary {p m k : ℕ} [NeZero p]
    (c : OrderedJoinSimplex p m (k + 2) → ZMod p) :
    orderedJoinBoundary (orderedJoinBoundary c) = 0 :=
  abstractBoundary_abstractBoundary orderedJoinFace orderedJoinFace_comm c

/-- Boundary commutes with `ZMod p`-shifts on `ZpJoin.OrderedJoinSimplex` chains. -/
theorem orderedJoinBoundary_shift {p m k : ℕ} [NeZero p] (g : ZMod p)
    (c : OrderedJoinSimplex p m (k + 1) → ZMod p) :
    orderedJoinBoundary (fun s ↦ c (shiftOrderedJoinSimplex (-g) s)) =
      fun s ↦ orderedJoinBoundary c (shiftOrderedJoinSimplex (-g) s) :=
  abstractBoundary_shift (OrderedJoinSimplex p m) shiftOrderedJoinSimplex
    shiftOrderedJoinSimplex_zero shiftOrderedJoinSimplex_add orderedJoinFace
    (fun _ _ _ ↦ by ext r <;> rfl) g c

/-! #### Sorting Projection onto `OrderedJoinSimplex` -/

private lemma strictMono_fin_eq_of_range_eq {n m : ℕ} {f g : Fin n → Fin m}
    (hf : StrictMono f) (hg : StrictMono g) (hrange : Set.range f = Set.range g) :
    f = g := by
  have hcard_iic (k : Fin n) : Fintype.card {x : Fin n // x ≤ k} = k.val + 1 := by
    rw [← Fintype.card_fin (k.val + 1)]
    exact Fintype.card_eq.mpr ⟨{
      toFun := fun (x : {x : Fin n // x ≤ k}) ↦
        ⟨x.val.val, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp x.property)⟩
      invFun := fun (y : Fin (k.val + 1)) ↦
        have hy : y.val ≤ k.val := Nat.le_of_lt_succ y.isLt
        ⟨⟨y.val, lt_of_le_of_lt hy k.isLt⟩, Fin.le_iff_val_le_val.mpr hy⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }⟩
  suffices hle : ∀ (f' g' : Fin n → Fin m),
      StrictMono f' → StrictMono g' → Set.range f' ⊆ Set.range g' → ∀ k : Fin n, g' k ≤ f' k by
    funext i
    exact le_antisymm (hle g f hg hf hrange.symm.subset i) (hle f g hf hg hrange.subset i)
  intro f' g' hf' hg' hsub k
  obtain ⟨r, hr⟩ := hsub ⟨k, rfl⟩
  have hkr : k ≤ r := by
    let emb : {x : Fin n // x ≤ k} ↪ {y : Fin n // y ≤ r} :=
      ⟨fun x ↦ ⟨(hsub ⟨x.val, rfl⟩).choose, hg'.le_iff_le.mp (by
          rw [(hsub ⟨x.val, rfl⟩).choose_spec, hr]; exact hf'.monotone x.property)⟩,
        fun x₁ x₂ hx ↦ Subtype.ext (hf'.injective (by
          rw [← (hsub ⟨x₁.val, rfl⟩).choose_spec, Subtype.mk.inj hx,
            (hsub ⟨x₂.val, rfl⟩).choose_spec]))⟩
    have hcard := Fintype.card_le_of_embedding emb
    rw [hcard_iic k, hcard_iic r] at hcard
    exact Fin.le_iff_val_le_val.mpr (by omega)
  exact hr ▸ hg'.monotone hkr

private def toOrderedTuple {p m k : ℕ}
    (w : ValidJoinTuple p m k) : OrderedJoinSimplex p m k → ZMod p :=
  if hinj : Function.Injective (Prod.fst ∘ w.tuple) then
    let σ := Tuple.sort (Prod.fst ∘ w.tuple)
    ((Equiv.Perm.sign σ : ℤ) : ZMod p) •
      Pi.single ⟨w.tuple ∘ σ, (Tuple.monotone_sort (Prod.fst ∘ w.tuple)).strictMono_of_injective
        (hinj.comp σ.injective)⟩ 1
  else 0

private def toOrderedChain {p m k : ℕ} [NeZero p]
    (c : ValidJoinTuple p m k → ZMod p) : OrderedJoinSimplex p m k → ZMod p :=
  bindChain toOrderedTuple c

private lemma toOrderedTuple_comp_perm {p m k : ℕ}
    (w : ValidJoinTuple p m k) (γ : Equiv.Perm (Fin (k + 1))) :
    toOrderedTuple ⟨w.tuple ∘ γ, hered_isJoinFace (by
      intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem w.tuple (Finset.mem_univ (γ r))) w.valid⟩ =
      ((Equiv.Perm.sign γ : ℤ) : ZMod p) • toOrderedTuple w := by
  let w' : ValidJoinTuple p m k :=
    ⟨w.tuple ∘ γ, hered_isJoinFace (by
      intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem w.tuple (Finset.mem_univ (γ r))) w.valid⟩
  have hinj_iff : Function.Injective (Prod.fst ∘ w'.tuple) ↔
      Function.Injective (Prod.fst ∘ w.tuple) :=
    ⟨fun h a b hab ↦ by
      have hab' : (Prod.fst ∘ w'.tuple) (γ.symm a) = (Prod.fst ∘ w'.tuple) (γ.symm b) := by
        change (w.tuple (γ (γ.symm a))).1 = (w.tuple (γ (γ.symm b))).1
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hab
      exact γ.symm.injective (h hab'),
     fun h ↦ h.comp γ.injective⟩
  by_cases hinj : Function.Injective (Prod.fst ∘ w.tuple)
  · have hinj' : Function.Injective (Prod.fst ∘ w'.tuple) := hinj_iff.mpr hinj
    change toOrderedTuple w' = ((Equiv.Perm.sign γ : ℤ) : ZMod p) • toOrderedTuple w
    dsimp only [toOrderedTuple]
    rw [dite_eq_left hinj', dite_eq_left hinj]
    let σ := Tuple.sort (Prod.fst ∘ w.tuple)
    let σ' := Tuple.sort (Prod.fst ∘ w'.tuple)
    have hsm : StrictMono ((Prod.fst ∘ w.tuple) ∘ σ) :=
      (Tuple.monotone_sort (Prod.fst ∘ w.tuple)).strictMono_of_injective (hinj.comp σ.injective)
    have hsm' : StrictMono ((Prod.fst ∘ w.tuple) ∘ (γ * σ')) :=
      (Tuple.monotone_sort (Prod.fst ∘ w'.tuple)).strictMono_of_injective
        (hinj'.comp σ'.injective)
    have hrange : Set.range ((Prod.fst ∘ w.tuple) ∘ (γ * σ')) =
        Set.range ((Prod.fst ∘ w.tuple) ∘ σ) := by
      ext x
      simp only [Set.mem_range, Function.comp_apply]
      refine ⟨fun ⟨r, hr⟩ ↦ ⟨σ.symm ((γ * σ') r), ?_⟩,
        fun ⟨r, hr⟩ ↦ ⟨(γ * σ').symm (σ r), ?_⟩⟩
      · rw [Equiv.apply_symm_apply]; exact hr
      · rw [Equiv.apply_symm_apply]; exact hr
    have hfun_eq := strictMono_fin_eq_of_range_eq hsm' hsm hrange
    have hperm_eq : γ * σ' = σ := Equiv.ext fun r ↦ hinj (congrFun hfun_eq r)
    have hσ' : σ' = γ⁻¹ * σ := eq_inv_mul_of_mul_eq hperm_eq
    have hw_eq : (⟨w'.tuple ∘ σ', (Tuple.monotone_sort _).strictMono_of_injective
        (hinj'.comp σ'.injective)⟩ : OrderedJoinSimplex p m k) = ⟨w.tuple ∘ σ, hsm⟩ :=
      OrderedJoinSimplex.ext (funext fun r ↦ by
        change w.tuple ((γ * σ') r) = w.tuple (σ r)
        rw [hperm_eq])
    change ((Equiv.Perm.sign σ' : ℤ) : ZMod p) •
        Pi.single (⟨w'.tuple ∘ σ', _⟩ : OrderedJoinSimplex p m k) 1 =
      ((Equiv.Perm.sign γ : ℤ) : ZMod p) •
        (((Equiv.Perm.sign σ : ℤ) : ZMod p) •
          Pi.single (⟨w.tuple ∘ σ, hsm⟩ : OrderedJoinSimplex p m k) 1)
    rw [hw_eq, hσ', map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul, smul_smul]
  · have hinj' : ¬ Function.Injective (Prod.fst ∘ w'.tuple) := mt hinj_iff.mp hinj
    change toOrderedTuple w' = ((Equiv.Perm.sign γ : ℤ) : ZMod p) • toOrderedTuple w
    dsimp only [toOrderedTuple]
    rw [dite_eq_right hinj', dite_eq_right hinj]
    ext s; simp

private lemma augChain_toOrderedChain {p m : ℕ} [NeZero p]
    (c : ValidJoinTuple p m 0 → ZMod p) :
    orderedJoinAug (toOrderedChain c) = augChain c := by
  refine augChain_bindChain toOrderedTuple (fun w ↦ ?_) c
  have hinj : Function.Injective (Prod.fst ∘ w.tuple) :=
    fun a b _ ↦ Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
  have hσ : Tuple.sort (Prod.fst ∘ w.tuple) = 1 :=
    Equiv.ext fun x ↦ Fin.ext (by
      have hx := (Tuple.sort (Prod.fst ∘ w.tuple) x).isLt; have hx0 := x.isLt; omega)
  dsimp only [toOrderedTuple]
  rw [dite_eq_left hinj]
  let s₀ : OrderedJoinSimplex p m 0 :=
    ⟨w.tuple ∘ Tuple.sort (Prod.fst ∘ w.tuple),
      (Tuple.monotone_sort _).strictMono_of_injective (hinj.comp (Tuple.sort _).injective)⟩
  change augChain (R := ZMod p)
    (((Equiv.Perm.sign (Tuple.sort (Prod.fst ∘ w.tuple)) : ℤ) : ZMod p) •
      Pi.single s₀ (1 : ZMod p)) = 1
  rw [hσ, map_one, Units.val_one, Int.cast_one, one_smul, augChain_single]

private lemma orderedJoinBoundary_toOrderedChain {p m k : ℕ} [NeZero p]
    (c : ValidJoinTuple p m (k + 1) → ZMod p) :
    orderedJoinBoundary (toOrderedChain c) =
      toOrderedChain (chainBoundary hered_isJoinFace c) := by
  rw [orderedJoinBoundary, abstractBoundary, toOrderedChain, bindChain_bindChain,
    chainBoundary, abstractBoundary, toOrderedChain, bindChain_bindChain]
  suffices h : ∀ w : ValidJoinTuple p m (k + 1),
      bindChain (abstractTupleBoundary orderedJoinFace) (toOrderedTuple w) =
        bindChain toOrderedTuple (abstractTupleBoundary (faceTuple hered_isJoinFace) w) by
    rw [funext h]
  intro w
  rw [abstractTupleBoundary, bindChain_sum]
  simp only [bindChain_smul, bindChain_single, one_smul]
  by_cases hinj : Function.Injective (Prod.fst ∘ w.tuple)
  · dsimp only [toOrderedTuple]
    rw [dite_eq_left hinj, bindChain_smul, bindChain_single, one_smul, abstractTupleBoundary]
    let σ₀ := Tuple.sort (Prod.fst ∘ w.tuple)
    let s₀ : OrderedJoinSimplex p m (k + 1) :=
      ⟨w.tuple ∘ σ₀, (Tuple.monotone_sort (Prod.fst ∘ w.tuple)).strictMono_of_injective
        (hinj.comp σ₀.injective)⟩
    have hsmul_sum : ((Equiv.Perm.sign σ₀ : ℤ) : ZMod p) •
        (∑ j : Fin (k + 2), ((-1 : ZMod p) ^ (j : ℕ)) • Pi.single (orderedJoinFace j s₀) 1) =
        ∑ j : Fin (k + 2), ((Equiv.Perm.sign σ₀ : ℤ) : ZMod p) •
          ((-1 : ZMod p) ^ (j : ℕ)) • Pi.single (orderedJoinFace j s₀) 1 := by
      ext u; simp [Finset.mul_sum]
    change ((Equiv.Perm.sign σ₀ : ℤ) : ZMod p) •
        (∑ j : Fin (k + 2), ((-1 : ZMod p) ^ (j : ℕ)) • Pi.single (orderedJoinFace j s₀) 1) =
      ∑ i : Fin (k + 2), ((-1 : ZMod p) ^ (i : ℕ)) •
        toOrderedTuple (faceTuple hered_isJoinFace i w)
    rw [hsmul_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (Equiv.sum_comp σ₀ (fun i ↦
        ((-1 : ZMod p) ^ (i : ℕ)) • toOrderedTuple (faceTuple hered_isJoinFace i w)))
    let i := σ₀ j
    let τ : Equiv.Perm (Fin (k + 2)) :=
      (Equiv.Perm.decomposeFin'Symm i 1).symm * σ₀ * (Equiv.Perm.decomposeFin'Symm j 1)
    have hτ0 : τ 0 = 0 := by simp [τ, i, Equiv.Perm.mul_apply]
    let π : Equiv.Perm (Fin (k + 1)) := (Equiv.Perm.decomposeFin' τ).2
    have hτ_eq : Equiv.Perm.decomposeFin'Symm 0 π = τ := by
      have hsymm := Equiv.Perm.decomposeFin'.symm_apply_apply τ
      have hfst : (Equiv.Perm.decomposeFin' τ).1 = 0 :=
        (congrArg (fun ρ : Equiv.Perm (Fin (k + 2)) ↦ ρ 0) hsymm).trans hτ0
      change Equiv.Perm.decomposeFin'Symm (Equiv.Perm.decomposeFin' τ).1 π = τ at hsymm
      rwa [hfst] at hsymm
    have hcomp : (faceTuple hered_isJoinFace i w).tuple ∘ π = (orderedJoinFace j s₀).tuple := by
      funext r
      change w.tuple (i.succAbove (π r)) = w.tuple (σ₀ (j.succAbove r))
      have h1 : Equiv.Perm.decomposeFin'Symm i 1 (Equiv.Perm.decomposeFin'Symm 0 π r.succ) =
          Equiv.Perm.decomposeFin'Symm i 1 (τ r.succ) := by rw [hτ_eq]
      simp only [Equiv.Perm.decomposeFin'Symm_succ, Fin.succAbove_zero, Equiv.Perm.one_apply,
        τ, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at h1
      rw [h1]
    have hsign_τ : (Equiv.Perm.sign π : ℤ) =
        (-1 : ℤ) ^ i.val * (Equiv.Perm.sign σ₀ : ℤ) * (-1 : ℤ) ^ j.val := by
      have hs := congrArg (fun ρ ↦ (Equiv.Perm.sign ρ : ℤ)) hτ_eq
      simp only [Equiv.Perm.sign_decomposeFin'Symm, Fin.val_zero, pow_zero, one_mul, τ, map_mul,
        Equiv.Perm.sign_symm, map_one, mul_one, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_one] at hs
      exact hs
    have hinj_j : Function.Injective (Prod.fst ∘ (orderedJoinFace j s₀).tuple) :=
      (orderedJoinFace j s₀).strictMono.injective
    have hsort_j : Tuple.sort (Prod.fst ∘ (orderedJoinFace j s₀).tuple) = 1 := by
      have hsm1 : StrictMono (Prod.fst ∘ (orderedJoinFace j s₀).tuple) :=
        (orderedJoinFace j s₀).strictMono
      have hsm2 : StrictMono ((Prod.fst ∘ (orderedJoinFace j s₀).tuple) ∘
          Tuple.sort (Prod.fst ∘ (orderedJoinFace j s₀).tuple)) :=
        (Tuple.monotone_sort _).strictMono_of_injective (hinj_j.comp (Tuple.sort _).injective)
      have hrange : Set.range ((Prod.fst ∘ (orderedJoinFace j s₀).tuple) ∘
          Tuple.sort (Prod.fst ∘ (orderedJoinFace j s₀).tuple)) =
          Set.range (Prod.fst ∘ (orderedJoinFace j s₀).tuple) := by
        ext x; simp only [Set.mem_range, Function.comp_apply]
        exact ⟨fun ⟨r, hr⟩ ↦ ⟨Tuple.sort _ r, hr⟩,
          fun ⟨r, hr⟩ ↦ ⟨(Tuple.sort _).symm r, by rw [Equiv.apply_symm_apply]; exact hr⟩⟩
      exact Equiv.ext fun r ↦ hinj_j (congrFun (strictMono_fin_eq_of_range_eq hsm2 hsm1 hrange) r)
    have hto_s0 : toOrderedTuple ⟨(orderedJoinFace j s₀).tuple, hered_isJoinFace (by
        intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image_of_mem w.tuple (Finset.mem_univ (σ₀ (j.succAbove r)))) w.valid⟩ =
        Pi.single (orderedJoinFace j s₀) 1 := by
      dsimp only [toOrderedTuple]; rw [dite_eq_left hinj_j]
      let σj := Tuple.sort (Prod.fst ∘ (orderedJoinFace j s₀).tuple)
      have hsingle : (⟨(orderedJoinFace j s₀).tuple ∘ σj,
          (Tuple.monotone_sort _).strictMono_of_injective (hinj_j.comp σj.injective)⟩ :
          OrderedJoinSimplex p m k) = orderedJoinFace j s₀ :=
        OrderedJoinSimplex.ext (funext fun r ↦ by
          change (orderedJoinFace j s₀).tuple (σj r) = (orderedJoinFace j s₀).tuple r
          rw [show σj = 1 from hsort_j]; rfl)
      change ((Equiv.Perm.sign σj : ℤ) : ZMod p) •
          Pi.single (⟨(orderedJoinFace j s₀).tuple ∘ σj, _⟩ : OrderedJoinSimplex p m k) 1 = _
      rw [hsingle, show σj = 1 from hsort_j, map_one, Units.val_one, Int.cast_one, one_smul]
    have hface_eq : toOrderedTuple (faceTuple hered_isJoinFace i w) =
        ((Equiv.Perm.sign π : ℤ) : ZMod p) • Pi.single (orderedJoinFace j s₀) 1 := by
      have hperm := toOrderedTuple_comp_perm (faceTuple hered_isJoinFace i w) π
      have hsub : (⟨(faceTuple hered_isJoinFace i w).tuple ∘ π, hered_isJoinFace (by
          intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_image_of_mem (faceTuple hered_isJoinFace i w).tuple
            (Finset.mem_univ (π r))) (faceTuple hered_isJoinFace i w).valid⟩ :
          ValidJoinTuple p m k) =
          ⟨(orderedJoinFace j s₀).tuple, hered_isJoinFace (by
            intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_image_of_mem w.tuple
              (Finset.mem_univ (σ₀ (j.succAbove r)))) w.valid⟩ := ChainSimplex.ext hcomp
      rw [hsub, hto_s0] at hperm
      have hsq : ((Equiv.Perm.sign π : ℤ) : ZMod p) * ((Equiv.Perm.sign π : ℤ) : ZMod p) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
      calc toOrderedTuple (faceTuple hered_isJoinFace i w)
          = (((Equiv.Perm.sign π : ℤ) : ZMod p) * ((Equiv.Perm.sign π : ℤ) : ZMod p)) •
              toOrderedTuple (faceTuple hered_isJoinFace i w) := by rw [hsq, one_smul]
        _ = ((Equiv.Perm.sign π : ℤ) : ZMod p) • Pi.single (orderedJoinFace j s₀) 1 := by
              rw [← smul_smul, ← hperm]
    change ((Equiv.Perm.sign σ₀ : ℤ) : ZMod p) • ((-1 : ZMod p) ^ (j : ℕ)) •
        Pi.single (orderedJoinFace j s₀) 1 =
      ((-1 : ZMod p) ^ (i : ℕ)) • toOrderedTuple (faceTuple hered_isJoinFace i w)
    rw [hface_eq, hsign_τ]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_smul]
    congr 1
    have hpow : (-1 : ZMod p) ^ (i : ℕ) * (-1 : ZMod p) ^ (i : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc ((Equiv.Perm.sign σ₀ : ℤ) : ZMod p) * (-1 : ZMod p) ^ (j : ℕ)
        = ((-1 : ZMod p) ^ (i : ℕ) * (-1 : ZMod p) ^ (i : ℕ)) *
            (((Equiv.Perm.sign σ₀ : ℤ) : ZMod p) * (-1 : ZMod p) ^ (j : ℕ)) := by
              rw [hpow, one_mul]
      _ = (-1 : ZMod p) ^ (i : ℕ) *
            ((-1 : ZMod p) ^ (i : ℕ) * ((Equiv.Perm.sign σ₀ : ℤ) : ZMod p) *
              (-1 : ZMod p) ^ (j : ℕ)) := by ring
  · rw [show toOrderedTuple w = 0 from dite_eq_right hinj, bindChain_zero]
    rw [Function.Injective] at hinj; push Not at hinj
    obtain ⟨a, b, hab_fst, hab_ne⟩ := hinj
    have hw_ab : w.tuple a = w.tuple b := Prod.ext hab_fst
      (w.valid (w.tuple a) (Finset.mem_image_of_mem w.tuple (Finset.mem_univ a))
        (w.tuple b) (Finset.mem_image_of_mem w.tuple (Finset.mem_univ b)) hab_fst)
    have hrest (i : Fin (k + 2)) (hia : i ≠ a) (hib : i ≠ b) :
        toOrderedTuple (faceTuple hered_isJoinFace i w) = 0 := by
      refine dite_eq_right fun hinj_i ↦ ?_
      obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hia.symm
      obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hib.symm
      exact (fun h ↦ hab_ne (ha' ▸ hb' ▸ congrArg i.succAbove h)) (hinj_i (by
        change (w.tuple (i.succAbove a')).1 = (w.tuple (i.succAbove b')).1
        rw [ha', hb']; exact hab_fst))
    have hsum_ab : ∑ i : Fin (k + 2),
        ((-1 : ZMod p) ^ (i : ℕ)) • toOrderedTuple (faceTuple hered_isJoinFace i w) =
        ((-1 : ZMod p) ^ (a : ℕ)) • toOrderedTuple (faceTuple hered_isJoinFace a w) +
          ((-1 : ZMod p) ^ (b : ℕ)) • toOrderedTuple (faceTuple hered_isJoinFace b w) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩)]
      have h0 : ∑ i ∈ (Finset.univ.erase a).erase b,
          ((-1 : ZMod p) ^ (i : ℕ)) • toOrderedTuple (faceTuple hered_isJoinFace i w) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hrest i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            (Finset.mem_erase.mp hi).1]
          ext s; simp
      rw [h0, add_zero]
    rw [hsum_ab]
    let τ : Equiv.Perm (Fin (k + 2)) :=
      (Equiv.Perm.decomposeFin'Symm b 1).symm * Equiv.swap a b *
        (Equiv.Perm.decomposeFin'Symm a 1)
    have hτ0 : τ 0 = 0 := by simp [τ, Equiv.Perm.mul_apply]
    let γ : Equiv.Perm (Fin (k + 1)) := (Equiv.Perm.decomposeFin' τ).2
    have hτ_eq : Equiv.Perm.decomposeFin'Symm 0 γ = τ := by
      have hsymm := Equiv.Perm.decomposeFin'.symm_apply_apply τ
      have hfst : (Equiv.Perm.decomposeFin' τ).1 = 0 :=
        (congrArg (fun ρ : Equiv.Perm (Fin (k + 2)) ↦ ρ 0) hsymm).trans hτ0
      change Equiv.Perm.decomposeFin'Symm (Equiv.Perm.decomposeFin' τ).1 γ = τ at hsymm
      rwa [hfst] at hsymm
    have hcomp_ab : (faceTuple hered_isJoinFace b w).tuple ∘ γ =
        (faceTuple hered_isJoinFace a w).tuple := by
      funext r
      change w.tuple (b.succAbove (γ r)) = w.tuple (a.succAbove r)
      have h1 : Equiv.Perm.decomposeFin'Symm b 1 (Equiv.Perm.decomposeFin'Symm 0 γ r.succ) =
          Equiv.Perm.decomposeFin'Symm b 1 (τ r.succ) := by rw [hτ_eq]
      simp only [Equiv.Perm.decomposeFin'Symm_succ, Fin.succAbove_zero, Equiv.Perm.one_apply,
        τ, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at h1
      rw [h1]
      by_cases hne1 : a.succAbove r = a
      · exact absurd hne1 (Fin.succAbove_ne a r)
      · by_cases hne2 : a.succAbove r = b
        · rw [hne2, Equiv.swap_apply_right, hw_ab]
        · rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    have hsign_γ : (Equiv.Perm.sign γ : ℤ) = -((-1 : ℤ) ^ b.val * (-1 : ℤ) ^ a.val) := by
      have hs := congrArg (fun ρ ↦ (Equiv.Perm.sign ρ : ℤ)) hτ_eq
      simp only [Equiv.Perm.sign_decomposeFin'Symm, Fin.val_zero, pow_zero, one_mul, τ, map_mul,
        Equiv.Perm.sign_symm, Equiv.Perm.sign_swap hab_ne, map_one, mul_one, Units.val_mul,
        Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hs
      rw [hs]; ring
    have hperm_ab := toOrderedTuple_comp_perm (faceTuple hered_isJoinFace b w) γ
    have hsub_ab : (⟨(faceTuple hered_isJoinFace b w).tuple ∘ γ, hered_isJoinFace (by
        intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image_of_mem (faceTuple hered_isJoinFace b w).tuple
          (Finset.mem_univ (γ r))) (faceTuple hered_isJoinFace b w).valid⟩ :
        ValidJoinTuple p m k) = faceTuple hered_isJoinFace a w := ChainSimplex.ext hcomp_ab
    rw [hsub_ab] at hperm_ab
    rw [hperm_ab, hsign_γ]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_one, smul_smul]
    have hpow : (-1 : ZMod p) ^ (a : ℕ) * (-1 : ZMod p) ^ (a : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hcoeff : (-1 : ZMod p) ^ (a : ℕ) * -((-1 : ZMod p) ^ (b : ℕ) * (-1 : ZMod p) ^ (a : ℕ)) =
        -((-1 : ZMod p) ^ (b : ℕ)) := by
      calc (-1 : ZMod p) ^ (a : ℕ) * -((-1 : ZMod p) ^ (b : ℕ) * (-1 : ZMod p) ^ (a : ℕ))
          = -((-1 : ZMod p) ^ (b : ℕ) * ((-1 : ZMod p) ^ (a : ℕ) * (-1 : ZMod p) ^ (a : ℕ))) := by
              ring
        _ = -((-1 : ZMod p) ^ (b : ℕ)) := by rw [hpow, mul_one]
    ext s; simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcoeff]; ring

/-! #### Packaged Second-Subdivision Pushforward Operator -/

private lemma sd2_simplicial_image {p n m : ℕ}
    {f : BarySimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace)) → Fin m × ZMod p}
    (hsimp : ∀ x y, x.carrier ⊆ y.carrier → (f x).1 = (f y).1 → (f x).2 = (f y).2)
    (S : Finset (BarySimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace))))
    (hS : IsInclusionChain S) : IsJoinFace (S.image f) := by
  intro u hu v hv huv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
  exact (hS x hx y hy).elim (fun hxy ↦ hsimp x y hxy huv) (fun hyx ↦ (hsimp y x hyx huv.symm).symm)

/-- Composite chain pushforward from `ValidJoinTuple p n k → ZMod p` across two barycentric
subdivisions and a simplicial vertex map `f` into `OrderedJoinSimplex p m k → ZMod p`. -/
noncomputable def sd2OrderedPushforward {p n m k : ℕ} [NeZero p]
    (f : BarySimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace)) → Fin m × ZMod p)
    (hsimp : ∀ x y, x.carrier ⊆ y.carrier → (f x).1 = (f y).1 → (f x).2 = (f y).2)
    (c : ValidJoinTuple p n k → ZMod p) : OrderedJoinSimplex p m k → ZMod p :=
  toOrderedChain (pushValidChain f (sd2_simplicial_image hsimp)
    (sdChain hered_isInclusionChain (sdChain hered_isJoinFace c)))

theorem sd2OrderedPushforward_zero {p n m k : ℕ} [NeZero p]
    (f : BarySimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace)) → Fin m × ZMod p)
    (hsimp : ∀ x y, x.carrier ⊆ y.carrier → (f x).1 = (f y).1 → (f x).2 = (f y).2) :
    sd2OrderedPushforward f hsimp (0 : ValidJoinTuple p n k → ZMod p) = 0 := by
  dsimp only [sd2OrderedPushforward, sdChain, pushValidChain, toOrderedChain]
  rw [bindChain_zero, bindChain_zero, bindChain_zero, bindChain_zero]

theorem sd2OrderedPushforward_add {p n m k : ℕ} [NeZero p]
    (f : BarySimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace)) → Fin m × ZMod p)
    (hsimp : ∀ x y, x.carrier ⊆ y.carrier → (f x).1 = (f y).1 → (f x).2 = (f y).2)
    (c₁ c₂ : ValidJoinTuple p n k → ZMod p) :
    sd2OrderedPushforward f hsimp (c₁ + c₂) =
      sd2OrderedPushforward f hsimp c₁ + sd2OrderedPushforward f hsimp c₂ := by
  dsimp only [sd2OrderedPushforward, sdChain, pushValidChain, toOrderedChain]
  rw [bindChain_add, bindChain_add, bindChain_add, bindChain_add]

theorem sd2OrderedPushforward_sub {p n m k : ℕ} [NeZero p]
    (f : BarySimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace)) → Fin m × ZMod p)
    (hsimp : ∀ x y, x.carrier ⊆ y.carrier → (f x).1 = (f y).1 → (f x).2 = (f y).2)
    (c₁ c₂ : ValidJoinTuple p n k → ZMod p) :
    sd2OrderedPushforward f hsimp (c₁ - c₂) =
      sd2OrderedPushforward f hsimp c₁ - sd2OrderedPushforward f hsimp c₂ := by
  dsimp only [sd2OrderedPushforward, sdChain, pushValidChain, toOrderedChain]
  rw [bindChain_sub, bindChain_sub, bindChain_sub, bindChain_sub]

theorem sd2OrderedPushforward_sum {ι : Type*} {p n m k : ℕ} [NeZero p]
    (f : BarySimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace)) → Fin m × ZMod p)
    (hsimp : ∀ x y, x.carrier ⊆ y.carrier → (f x).1 = (f y).1 → (f x).2 = (f y).2)
    (s : Finset ι) (F : ι → ValidJoinTuple p n k → ZMod p) :
    sd2OrderedPushforward f hsimp (∑ i ∈ s, F i) =
      ∑ i ∈ s, sd2OrderedPushforward f hsimp (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sd2OrderedPushforward_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, sd2OrderedPushforward_add, ih, Finset.sum_insert ha]

/-- `ZpJoin.sd2OrderedPushforward` preserves augmentation on `0`-chains. -/
theorem orderedJoinAug_sd2OrderedPushforward {p n m : ℕ} [NeZero p]
    (f : BarySimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace)) → Fin m × ZMod p)
    (hsimp : ∀ x y, x.carrier ⊆ y.carrier → (f x).1 = (f y).1 → (f x).2 = (f y).2)
    (c : ValidJoinTuple p n 0 → ZMod p) :
    orderedJoinAug (sd2OrderedPushforward f hsimp c) = validJoinAug c := by
  dsimp only [sd2OrderedPushforward, validJoinAug]
  rw [augChain_toOrderedChain, augChain_pushValidChain, augChain_sdChain, augChain_sdChain]

/-- `ZpJoin.sd2OrderedPushforward` commutes with simplicial boundaries. -/
theorem orderedJoinBoundary_sd2OrderedPushforward {p n m k : ℕ} [NeZero p]
    (f : BarySimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace)) → Fin m × ZMod p)
    (hsimp : ∀ x y, x.carrier ⊆ y.carrier → (f x).1 = (f y).1 → (f x).2 = (f y).2)
    (c : ValidJoinTuple p n (k + 1) → ZMod p) :
    orderedJoinBoundary (sd2OrderedPushforward f hsimp c) =
      sd2OrderedPushforward f hsimp (validJoinBoundary c) := by
  dsimp only [sd2OrderedPushforward, validJoinBoundary]
  rw [orderedJoinBoundary_toOrderedChain,
    chainBoundary_pushValidChain hered_isInclusionChain hered_isJoinFace,
    chainBoundary_sdChain, chainBoundary_sdChain]

/-- `ZpJoin.sd2OrderedPushforward` is `ZMod p`-equivariant whenever `f` is `ZMod p`-equivariant. -/
theorem sd2OrderedPushforward_shift {p n m k : ℕ} [NeZero p]
    (f : BarySimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace)) → Fin m × ZMod p)
    (hequiv : ∀ (g : ZMod p) (x), f (shiftSd2 g x) = shiftJoinVertex g (f x))
    (hsimp : ∀ x y, x.carrier ⊆ y.carrier → (f x).1 = (f y).1 → (f x).2 = (f y).2)
    (g : ZMod p) (c : ValidJoinTuple p n k → ZMod p) :
    sd2OrderedPushforward f hsimp (fun v ↦ c (shiftValidJoinTuple (-g) v)) =
      fun s ↦ sd2OrderedPushforward f hsimp c (shiftOrderedJoinSimplex (-g) s) := by
  let shiftVT1 (h : ZMod p)
      (v : ChainSimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace)) k) :
      ChainSimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace)) k :=
    ⟨fun r ↦ shiftSd1 h (v.tuple r), fun a ha b hb ↦ by
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hb
      simpa only [shiftSd1_subset_iff] using v.valid (v.tuple r₁)
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (v.tuple r₂) (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hVT1_zero (v) : shiftVT1 0 v = v := ChainSimplex.ext (funext fun r ↦ shiftSd1_zero _)
  have hVT1_add (a b v) : shiftVT1 (a + b) v = shiftVT1 a (shiftVT1 b v) :=
    ChainSimplex.ext (funext fun r ↦ shiftSd1_add a b _)
  let shiftVT2 (h : ZMod p)
      (v : ChainSimplex (IsInclusionChain (V := BarySimplex (IsJoinFace (ι := Fin n) (p := p)))
        (P := IsInclusionChain)) k) :
      ChainSimplex (IsInclusionChain (V := BarySimplex (IsJoinFace (ι := Fin n) (p := p)))
        (P := IsInclusionChain)) k :=
    ⟨fun r ↦ shiftSd2 h (v.tuple r), fun a ha b hb ↦ by
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hb
      simpa only [shiftSd2_subset_iff] using v.valid (v.tuple r₁)
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (v.tuple r₂) (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hVT2_zero (v) : shiftVT2 0 v = v := ChainSimplex.ext (funext fun r ↦ shiftSd2_zero _)
  have hVT2_add (a b v) : shiftVT2 (a + b) v = shiftVT2 a (shiftVT2 b v) :=
    ChainSimplex.ext (funext fun r ↦ shiftSd2_add a b _)
  have h1 : sdChain hered_isJoinFace (shiftChain shiftValidJoinTuple g c) =
      shiftChain shiftVT1 g (sdChain hered_isJoinFace c) := by
    refine bindChain_shiftChain shiftValidJoinTuple shiftValidJoinTuple_zero
      shiftValidJoinTuple_add shiftVT1 (sdTuple hered_isJoinFace) (fun h v ↦ ?_) g c
    ext u; simp only [sdTuple, shiftChain, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hflag : flagTuple hered_isJoinFace (shiftValidJoinTuple h v) π =
        shiftVT1 h (flagTuple hered_isJoinFace v π) := by
      ext t x; simp [flagTuple, flagVertex, shiftVT1, Finset.image_image, Function.comp_def]
    have hsingle := shiftChain_single shiftVT1 hVT1_zero hVT1_add h
      (flagTuple hered_isJoinFace v π) (1 : ZMod p)
    rw [← hflag] at hsingle
    exact congrArg ((((Equiv.Perm.sign π : ℤ) : ZMod p)) * ·) (congrFun hsingle u).symm
  have h2 (d : ChainSimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace)) k →
      ZMod p) :
      sdChain hered_isInclusionChain (shiftChain shiftVT1 g d) =
        shiftChain shiftVT2 g (sdChain hered_isInclusionChain d) := by
    refine bindChain_shiftChain shiftVT1 hVT1_zero hVT1_add shiftVT2
      (sdTuple hered_isInclusionChain) (fun h v ↦ ?_) g d
    ext u; simp only [sdTuple, shiftChain, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hflag : flagTuple hered_isInclusionChain (shiftVT1 h v) π =
        shiftVT2 h (flagTuple hered_isInclusionChain v π) := by
      ext t x; simp [flagTuple, flagVertex, shiftVT2, shiftVT1, Finset.image_image,
        Function.comp_def]
    have hsingle := shiftChain_single shiftVT2 hVT2_zero hVT2_add h
      (flagTuple hered_isInclusionChain v π) (1 : ZMod p)
    rw [← hflag] at hsingle
    exact congrArg ((((Equiv.Perm.sign π : ℤ) : ZMod p)) * ·) (congrFun hsingle u).symm
  have h3 (d : ChainSimplex (IsInclusionChain (V := BarySimplex (IsJoinFace (ι := Fin n) (p := p)))
      (P := IsInclusionChain)) k → ZMod p) :
      pushValidChain f (sd2_simplicial_image hsimp) (shiftChain shiftVT2 g d) =
        shiftChain shiftValidJoinTuple g (pushValidChain f (sd2_simplicial_image hsimp) d) := by
    refine bindChain_shiftChain shiftVT2 hVT2_zero hVT2_add shiftValidJoinTuple
      (fun v ↦ Pi.single (mapValidTuple f (sd2_simplicial_image hsimp) v) 1) (fun h v ↦ ?_) g d
    have hmap : mapValidTuple f (sd2_simplicial_image hsimp) (shiftVT2 h v) =
        shiftValidJoinTuple h (mapValidTuple f (sd2_simplicial_image hsimp) v) :=
      ChainSimplex.ext (funext fun r ↦ hequiv h (v.tuple r))
    rw [hmap, shiftChain_single shiftValidJoinTuple shiftValidJoinTuple_zero
      shiftValidJoinTuple_add]
  have h4 (d : ValidJoinTuple p m k → ZMod p) :
      toOrderedChain (shiftChain shiftValidJoinTuple g d) =
        shiftChain shiftOrderedJoinSimplex g (toOrderedChain d) := by
    refine bindChain_shiftChain shiftValidJoinTuple shiftValidJoinTuple_zero
      shiftValidJoinTuple_add shiftOrderedJoinSimplex toOrderedTuple (fun h w ↦ ?_) g d
    by_cases hinj : Function.Injective (Prod.fst ∘ w.tuple)
    · have hinj' : Function.Injective (Prod.fst ∘ (shiftValidJoinTuple h w).tuple) := hinj
      dsimp only [toOrderedTuple]
      rw [dite_eq_left hinj', dite_eq_left hinj]
      let σ := Tuple.sort (Prod.fst ∘ w.tuple)
      let s₀ : OrderedJoinSimplex p m k :=
        ⟨w.tuple ∘ σ, (Tuple.monotone_sort _).strictMono_of_injective (hinj.comp σ.injective)⟩
      let s₀' : OrderedJoinSimplex p m k :=
        ⟨(shiftValidJoinTuple h w).tuple ∘
          Tuple.sort (Prod.fst ∘ (shiftValidJoinTuple h w).tuple),
          (Tuple.monotone_sort _).strictMono_of_injective (hinj'.comp (Tuple.sort _).injective)⟩
      have hsort : Tuple.sort (Prod.fst ∘ (shiftValidJoinTuple h w).tuple) = σ := rfl
      have hojs : s₀' = shiftOrderedJoinSimplex h s₀ := rfl
      have hsingle := shiftChain_single shiftOrderedJoinSimplex shiftOrderedJoinSimplex_zero
        shiftOrderedJoinSimplex_add h s₀ (1 : ZMod p)
      ext u
      change ((Equiv.Perm.sign (Tuple.sort (Prod.fst ∘ (shiftValidJoinTuple h w).tuple)) : ℤ) :
          ZMod p) * (Pi.single s₀' 1 : OrderedJoinSimplex p m k → ZMod p) u =
        ((Equiv.Perm.sign σ : ℤ) : ZMod p) * (Pi.single s₀ 1 : OrderedJoinSimplex p m k → ZMod p)
          (shiftOrderedJoinSimplex (-h) u)
      rw [hsort, hojs]
      exact congrArg ((((Equiv.Perm.sign σ : ℤ) : ZMod p)) * ·) (congrFun hsingle u).symm
    · have hinj' : ¬ Function.Injective (Prod.fst ∘ (shiftValidJoinTuple h w).tuple) := hinj
      ext u
      dsimp only [toOrderedTuple, shiftChain]
      rw [dite_eq_right hinj', dite_eq_right hinj]; rfl
  dsimp only [sd2OrderedPushforward]
  change toOrderedChain (pushValidChain f (sd2_simplicial_image hsimp)
      (sdChain hered_isInclusionChain
        (sdChain hered_isJoinFace (shiftChain shiftValidJoinTuple g c)))) =
    shiftChain shiftOrderedJoinSimplex g _
  rw [h1, h2, h3, h4]; rfl

end SubdivisionAndProjection

end ZpJoin
