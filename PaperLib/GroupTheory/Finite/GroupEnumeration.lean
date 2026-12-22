module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Isomorphism Classes and Enumeration of Finite Groups

This module defines the finite type `Group.IsoClass n` of isomorphism classes of groups of order
`n`, the group enumeration function `Group.numGroups n` (the number of groups of order `n` up to
isomorphism, OEIS A000001), universe-polymorphic classification and counting bridges, and the open
conjecture `Group.EnumerationSurjectiveConjecture` asserting that every positive integer occurs as
`Group.numGroups n` for some `n`.

## Main declarations

- `Group.FinCarrier`, `Group.IsoSetoid`, `Group.IsoClass`: canonical `n`-element carrier type
  (free of ambient arithmetic instances), isomorphism equivalence relation on
  `Group (FinCarrier n)`, and its quotient type of isomorphism classes of groups of order `n`.
- `Group.IsoClass.instFinite`: finiteness of `Group.IsoClass n`.
- `Group.IsoClass.ofGroup`, `Group.IsoClass.ofGroupEq`, `Group.IsoClass.ofGroupEq_eq_iff`,
  `Group.IsoClass.exists_mk`, `Group.IsoClass.induction_on`: universe-polymorphic map sending any
  finite group of order `n` to its isomorphism class in `Group.IsoClass n`.
- `Group.numGroups`, `Group.numGroups_def`, `Group.numGroups_zero`, `Group.numGroups_one`,
  `Group.numGroups_pos_iff`, `Group.numGroups_eq_zero_iff`,
  `Group.numGroups_eq_one_iff_forall_mulEquiv_zmod`,
  `Group.numGroups_eq_one_iff_forall_isCyclic`, `Group.one_lt_numGroups_of_not_mulEquiv`,
  `Group.numGroups_eq_card_of_equiv`, `Group.numGroups_eq_card_of_family`: the group enumeration
  function and its core API.
- `Group.numGroups_prime`, `Group.numGroups_four`: base-case evaluations for prime order and
  order `4`.
- `Group.EnumerationSurjectiveConjecture`, `Group.enumerationSurjectiveConjecture_def`,
  `Group.enumerationSurjectiveConjecture_iff`, `Group.exists_numGroups_eq_one`,
  `Group.exists_numGroups_eq_two`: the open conjecture that every positive integer is the number of
  isomorphism classes of groups of some finite order, together with base-case witnesses.

## References

* Shihan Kanungo, *Classifying Groups of Certain Orders*, arXiv:2606.25230 (2026) (source
  licensed under CC BY 4.0).
-/

public section

universe u v w

namespace Group

/-- A bare `n`-element carrier type wrapping `Fin n` without ambient arithmetic instances. -/
@[ext]
structure FinCarrier (n : ℕ) : Type where
  /-- The underlying index in `Fin n`. -/
  val : Fin n

namespace FinCarrier

/-- Canonical equivalence between `FinCarrier n` and `Fin n`. -/
def equivFin (n : ℕ) : FinCarrier n ≃ Fin n where
  toFun := FinCarrier.val
  invFun := FinCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFinite (n : ℕ) : Finite (FinCarrier n) :=
  Finite.of_equiv (Fin n) (equivFin n).symm

/-- Cardinality of `FinCarrier n`. -/
@[simp]
theorem natCard_eq (n : ℕ) : Nat.card (FinCarrier n) = n := by
  rw [Nat.card_congr (equivFin n), Nat.card_fin]

end FinCarrier

/-- Two group structures on `FinCarrier n` are equivalent if they are multiplicatively
isomorphic. -/
def IsoSetoid (n : ℕ) : Setoid (Group (FinCarrier n)) where
  r g₁ g₂ := Nonempty (@MulEquiv (FinCarrier n) (FinCarrier n) g₁.toMul g₂.toMul)
  iseqv :=
    { refl := fun g ↦ ⟨@MulEquiv.refl (FinCarrier n) g.toMul⟩
      symm := fun {g₁ g₂} ⟨e⟩ ↦ ⟨@MulEquiv.symm _ _ g₁.toMul g₂.toMul e⟩
      trans := fun {g₁ g₂ g₃} ⟨e₁⟩ ⟨e₂⟩ ↦
        ⟨@MulEquiv.trans _ _ _ g₁.toMul g₂.toMul g₃.toMul e₁ e₂⟩ }

/-- The type of isomorphism classes of finite groups of order `n`. -/
def IsoClass (n : ℕ) : Type :=
  Quotient (IsoSetoid n)

namespace IsoClass

/-- The multiplication-table map from `Group (FinCarrier n)` to
`FinCarrier n → FinCarrier n → FinCarrier n` is injective. -/
private lemma mul_injective (n : ℕ) :
    Function.Injective (fun g : Group (FinCarrier n) ↦
      (let _ := g; (HMul.hMul : FinCarrier n → FinCarrier n → FinCarrier n))) := by
  intro g₁ g₂ h
  exact Group.ext h

/-- There are finitely many group structures on `FinCarrier n`. -/
private lemma finite_group_finCarrier (n : ℕ) : Finite (Group (FinCarrier n)) :=
  Finite.of_injective _ (mul_injective n)

/-- There are finitely many isomorphism classes of groups of any given finite order `n`. -/
instance instFinite (n : ℕ) : Finite (IsoClass n) := by
  have : Finite (Group (FinCarrier n)) := finite_group_finCarrier n
  exact Quotient.finite (IsoSetoid n)

/-- The quotient class in `IsoClass n` determined by a group structure on `FinCarrier n`. -/
def mk {n : ℕ} (g : Group (FinCarrier n)) : IsoClass n :=
  Quotient.mk (IsoSetoid n) g

/-- Two classes `mk g₁` and `mk g₂` coincide if and only if the two group structures on
`FinCarrier n` are isomorphic. -/
@[simp]
theorem mk_eq_mk_iff {n : ℕ} {g₁ g₂ : Group (FinCarrier n)} :
    mk g₁ = mk g₂ ↔ Nonempty (@MulEquiv (FinCarrier n) (FinCarrier n) g₁.toMul g₂.toMul) := by
  exact Quotient.eq (r := IsoSetoid n)

/-- Transport a group structure along an equivalence `G ≃ FinCarrier n` together with the
induced isomorphism. -/
private lemma exists_group_finCarrier_mulEquiv {G : Type u} [Group G] {n : ℕ}
    (hcard : Nat.card G = n) (hn : n ≠ 0) :
    ∃ g : Group (FinCarrier n), Nonempty (@MulEquiv G (FinCarrier n) _ g.toMul) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ hn)
  let e : G ≃ FinCarrier n := (Finite.equivFinOfCardEq hcard).trans (FinCarrier.equivFin n).symm
  let g : Group (FinCarrier n) := e.symm.group
  refine ⟨g, ⟨{
    toEquiv := e
    map_mul' := fun x y ↦ by
      change e (x * y) = e (e.symm (e x) * e.symm (e y))
      simp }⟩⟩

/-- The isomorphism class in `Group.IsoClass n` of a group `G` satisfying `Nat.card G = n` with
`n ≠ 0`. -/
noncomputable def ofGroupEq {G : Type u} [Group G] {n : ℕ} (hcard : Nat.card G = n) (hn : n ≠ 0) :
    IsoClass n :=
  mk (exists_group_finCarrier_mulEquiv hcard hn).choose

/-- Helper isomorphism between `G` and the chosen `FinCarrier n` representative in `ofGroupEq`. -/
private lemma nonempty_mulEquiv_ofGroupEq_rep {G : Type u} [Group G] {n : ℕ}
    (hcard : Nat.card G = n) (hn : n ≠ 0) :
    Nonempty (@MulEquiv G (FinCarrier n) _
      (exists_group_finCarrier_mulEquiv hcard hn).choose.toMul) :=
  (exists_group_finCarrier_mulEquiv hcard hn).choose_spec

/-- The isomorphism class in `Group.IsoClass (Nat.card G)` of a finite group `G`. -/
noncomputable def ofGroup (G : Type u) [Group G] [Finite G] : IsoClass (Nat.card G) :=
  ofGroupEq rfl Nat.card_pos.ne'

/-- Definitional characterization of `ofGroup` via `ofGroupEq`. -/
theorem ofGroup_def (G : Type u) [Group G] [Finite G] :
    ofGroup G = ofGroupEq (G := G) rfl Nat.card_pos.ne' := by
  rfl

/-- Two groups of positive order `n` (in arbitrary universes) have the same class in `IsoClass n`
if and only if they are multiplicatively isomorphic. -/
@[simp]
theorem ofGroupEq_eq_iff {G : Type u} {H : Type v} [Group G] [Group H] {n : ℕ}
    (hG : Nat.card G = n) (hH : Nat.card H = n) (hn : n ≠ 0) :
    ofGroupEq hG hn = ofGroupEq hH hn ↔ Nonempty (G ≃* H) := by
  unfold ofGroupEq
  rw [mk_eq_mk_iff]
  let gG := (exists_group_finCarrier_mulEquiv hG hn).choose
  let gH := (exists_group_finCarrier_mulEquiv hH hn).choose
  obtain ⟨eG⟩ := nonempty_mulEquiv_ofGroupEq_rep hG hn
  obtain ⟨eH⟩ := nonempty_mulEquiv_ofGroupEq_rep hH hn
  constructor
  · rintro ⟨ψ⟩
    exact ⟨@MulEquiv.trans _ _ _ _ gG.toMul _ eG
      (@MulEquiv.trans _ _ _ gG.toMul gH.toMul _ ψ (@MulEquiv.symm _ _ _ gH.toMul eH))⟩
  · rintro ⟨φ⟩
    exact ⟨@MulEquiv.trans _ _ _ gG.toMul _ gH.toMul (@MulEquiv.symm _ _ _ gG.toMul eG)
      (@MulEquiv.trans _ _ _ _ _ gH.toMul φ eH)⟩

/-- Isomorphic groups of positive order `n` map to the same class in `IsoClass n`. -/
theorem ofGroupEq_congr {G : Type u} {H : Type v} [Group G] [Group H] {n : ℕ}
    (hG : Nat.card G = n) (hH : Nat.card H = n) (hn : n ≠ 0) (e : G ≃* H) :
    ofGroupEq hG hn = ofGroupEq hH hn :=
  (ofGroupEq_eq_iff hG hH hn).mpr ⟨e⟩

/-- For any group structure on `FinCarrier n` with `n ≠ 0`, `ofGroupEq` agrees with `mk`. -/
@[simp]
theorem ofGroupEq_finCarrier {n : ℕ} (g : Group (FinCarrier n)) (hn : n ≠ 0) :
    @ofGroupEq (FinCarrier n) g n (FinCarrier.natCard_eq n) hn = mk g := by
  unfold ofGroupEq
  rw [mk_eq_mk_iff]
  let g' := (@exists_group_finCarrier_mulEquiv (FinCarrier n) g n
    (FinCarrier.natCard_eq n) hn).choose
  obtain ⟨e⟩ := @nonempty_mulEquiv_ofGroupEq_rep (FinCarrier n) g n (FinCarrier.natCard_eq n) hn
  exact ⟨@MulEquiv.symm _ _ g.toMul g'.toMul e⟩

/-- Every element of `IsoClass n` comes from a group structure on `FinCarrier n`. -/
theorem exists_mk {n : ℕ} (c : IsoClass n) : ∃ g : Group (FinCarrier n), mk g = c :=
  Quotient.exists_rep c

/-- `IsoClass 0` is empty because every group has an identity element. -/
instance instIsEmptyZero : IsEmpty (IsoClass 0) := by
  refine ⟨fun c ↦ ?_⟩
  rcases exists_mk c with ⟨g, -⟩
  exact Fin.elim0 g.one.val

/-- Any element of `IsoClass n` implies `0 < n`. -/
theorem pos_of_isoClass {n : ℕ} (c : IsoClass n) : 0 < n := by
  rcases exists_mk c with ⟨g, -⟩
  exact Fin.pos g.one.val

/-- Induction principle for `IsoClass n` using arbitrary universe `u` via `ULift`. -/
theorem induction_on {n : ℕ} {P : IsoClass n → Prop} (c : IsoClass n)
    (h : ∀ (G : Type u) [Group G] (hcard : Nat.card G = n) (hn : n ≠ 0),
      P (ofGroupEq hcard hn)) :
    P c := by
  rcases exists_mk c with ⟨g, rfl⟩
  have hn : n ≠ 0 := (Fin.pos g.one.val).ne'
  let _ : Group (FinCarrier n) := g
  have hcard : Nat.card (ULift.{u} (FinCarrier n)) = n := by
    rw [Nat.card_ulift, FinCarrier.natCard_eq]
  have heq : ofGroupEq (G := ULift.{u} (FinCarrier n)) hcard hn = mk g := by
    rw [← ofGroupEq_finCarrier g hn]
    exact ofGroupEq_congr hcard (FinCarrier.natCard_eq n) hn MulEquiv.ulift
  rw [← heq]
  exact h (ULift.{u} (FinCarrier n)) hcard hn

/-- The isomorphism class of the cyclic group `Multiplicative (ZMod n)` for `n ≠ 0`. -/
noncomputable def cyclic (n : ℕ) (hn : n ≠ 0) : IsoClass n :=
  have : NeZero n := ⟨hn⟩
  ofGroupEq (G := Multiplicative (ZMod n)) (by simp) hn

/-- A group of positive order `n` has class `cyclic n` if and only if it is cyclic. -/
theorem ofGroupEq_eq_cyclic_iff {G : Type u} [Group G] {n : ℕ}
    (hcard : Nat.card G = n) (hn : n ≠ 0) :
    ofGroupEq hcard hn = cyclic n hn ↔ IsCyclic G := by
  have : NeZero n := ⟨hn⟩
  unfold cyclic
  rw [ofGroupEq_eq_iff]
  constructor
  · rintro ⟨e⟩
    exact (MulEquiv.isCyclic e).mpr inferInstance
  · intro hcyc
    exact ⟨mulEquivOfCyclicCardEq (by simp [hcard])⟩

end IsoClass

/-- The number of isomorphism classes of groups of order `n` (OEIS A000001). -/
noncomputable def numGroups (n : ℕ) : ℕ :=
  Nat.card (IsoClass n)

/-- Definitional unfolding of `Group.numGroups`. -/
theorem numGroups_def (n : ℕ) : numGroups n = Nat.card (IsoClass n) := by
  rfl

/-- There are no groups of order `0`. -/
@[simp]
theorem numGroups_zero : numGroups 0 = 0 := by
  rw [numGroups_def, Nat.card_eq_zero]
  exact Or.inl IsoClass.instIsEmptyZero

/-- There is a unique group of order `1` up to isomorphism. -/
@[simp]
theorem numGroups_one : numGroups 1 = 1 := by
  rw [numGroups_def]
  have : Unique (IsoClass 1) :=
    { default := IsoClass.cyclic 1 one_ne_zero
      uniq := fun c ↦ by
        refine IsoClass.induction_on.{0} (P := fun x ↦ x = IsoClass.cyclic 1 one_ne_zero) c
          fun G _ hcard hn ↦ ?_
        have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ hn)
        have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact (IsoClass.ofGroupEq_eq_cyclic_iff hcard hn).mpr inferInstance }
  exact Nat.card_unique

/-- There exists a group of order `n` if and only if `0 < n`. -/
theorem numGroups_pos_iff {n : ℕ} : 0 < numGroups n ↔ 0 < n := by
  constructor
  · intro h
    by_contra h0
    have hn : n = 0 := by omega
    subst hn
    simp at h
  · intro hn
    have : Nonempty (IsoClass n) := ⟨IsoClass.cyclic n hn.ne'⟩
    rw [numGroups_def]
    exact Nat.card_pos

/-- `numGroups n = 0` if and only if `n = 0`. -/
@[simp]
theorem numGroups_eq_zero_iff {n : ℕ} : numGroups n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have hpos : 0 < numGroups n := numGroups_pos_iff.mpr (Nat.pos_of_ne_zero hn)
    omega
  · rintro rfl
    exact numGroups_zero

/-- For `0 < n`, `numGroups n = 1` if and only if every group of order `n` (in any universe `u`)
is isomorphic to `Multiplicative (ZMod n)`. -/
theorem numGroups_eq_one_iff_forall_mulEquiv_zmod {n : ℕ} (hn : 0 < n) :
    numGroups n = 1 ↔
      ∀ (G : Type u) [Group G], Nat.card G = n → Nonempty (G ≃* Multiplicative (ZMod n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [numGroups_def, Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨c₀, hc₀⟩ G _ hcard
    have h1 : IsoClass.ofGroupEq hcard hn.ne' = IsoClass.cyclic n hn.ne' :=
      (hc₀ _).trans (hc₀ _).symm
    exact (IsoClass.ofGroupEq_eq_iff hcard (by simp) hn.ne').mp h1
  · intro h
    refine ⟨IsoClass.cyclic n hn.ne', fun c ↦ ?_⟩
    refine IsoClass.induction_on.{u} (P := fun x ↦ x = IsoClass.cyclic n hn.ne') c
      fun G _ hcard hn' ↦ ?_
    exact (IsoClass.ofGroupEq_eq_iff hcard (by simp) hn').mpr (h G hcard)

/-- For `0 < n`, `numGroups n = 1` if and only if every group of order `n` (in any universe `u`)
is cyclic. -/
theorem numGroups_eq_one_iff_forall_isCyclic {n : ℕ} (hn : 0 < n) :
    numGroups n = 1 ↔ ∀ (G : Type u) [Group G], Nat.card G = n → IsCyclic G := by
  rw [numGroups_eq_one_iff_forall_mulEquiv_zmod.{u} hn]
  have : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro h G _ hcard
    rcases h G hcard with ⟨e⟩
    exact (MulEquiv.isCyclic e).mpr inferInstance
  · intro h G _ hcard
    have : IsCyclic G := h G hcard
    exact ⟨mulEquivOfCyclicCardEq (by simp [hcard])⟩

/-- If two groups of order `n` (in arbitrary universes) are non-isomorphic, then
`1 < numGroups n`. -/
theorem one_lt_numGroups_of_not_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H] {n : ℕ}
    (hG : Nat.card G = n) (hH : Nat.card H = n) (hn : n ≠ 0) (hne : ¬ Nonempty (G ≃* H)) :
    1 < numGroups n := by
  rw [numGroups_def]
  have hneClass : IsoClass.ofGroupEq hG hn ≠ IsoClass.ofGroupEq hH hn := by
    intro heq
    exact hne ((IsoClass.ofGroupEq_eq_iff hG hH hn).mp heq)
  have : Nontrivial (IsoClass n) := ⟨⟨_, _, hneClass⟩⟩
  exact Finite.one_lt_card

/-- If `IsoClass n` is in bijection with a type `ι`, then `numGroups n = Nat.card ι`. -/
theorem numGroups_eq_card_of_equiv {ι : Type u} {n : ℕ} (e : IsoClass n ≃ ι) :
    numGroups n = Nat.card ι := by
  rw [numGroups_def, Nat.card_congr e]

/-- Counting bridge: if a family `F : ι → Type v` of pairwise non-isomorphic groups of positive
order `n` exhausts all groups of order `n` up to isomorphism, then `numGroups n = Nat.card ι`. -/
theorem numGroups_eq_card_of_family {ι : Type u} {n : ℕ} (hn : n ≠ 0)
    (F : ι → Type v) [∀ i, Group (F i)]
    (hcard : ∀ i, Nat.card (F i) = n)
    (hinj : ∀ i j, Nonempty (F i ≃* F j) → i = j)
    (hsurj : ∀ (G : Type w) [Group G], Nat.card G = n → ∃ i, Nonempty (G ≃* F i)) :
    numGroups n = Nat.card ι := by
  let f : ι → IsoClass n := fun i ↦ IsoClass.ofGroupEq (hcard i) hn
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact hinj i j ((IsoClass.ofGroupEq_eq_iff (hcard i) (hcard j) hn).mp hij)
  have hf_surj : Function.Surjective f := by
    intro c
    refine IsoClass.induction_on.{w} (P := fun x ↦ ∃ i, f i = x) c fun G _ hG hn' ↦ ?_
    rcases hsurj G hG with ⟨i, ⟨e⟩⟩
    exact ⟨i, IsoClass.ofGroupEq_congr (hcard i) hG hn' e.symm⟩
  exact numGroups_eq_card_of_equiv (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm

/-- Every group of prime order `p` is cyclic, so `numGroups p = 1`. -/
theorem numGroups_prime {p : ℕ} (hp : p.Prime) : numGroups p = 1 := by
  rw [numGroups_eq_one_iff_forall_isCyclic.{0} hp.pos]
  intro G _ hcard
  have : Fact p.Prime := ⟨hp⟩
  exact isCyclic_of_prime_card hcard

/-- There are exactly two isomorphism classes of groups of order `4`: `ℤ/4ℤ` and `ℤ/2ℤ × ℤ/2ℤ`. -/
theorem numGroups_four : numGroups 4 = 2 := by
  let F : Fin 2 → Type := fun i ↦
    match i with
    | ⟨0, _⟩ => Multiplicative (ZMod 4)
    | ⟨1, _⟩ => Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let _ : ∀ i : Fin 2, Group (F i) := fun i ↦
    match i with
    | ⟨0, _⟩ => inferInstanceAs (Group (Multiplicative (ZMod 4)))
    | ⟨1, _⟩ => inferInstanceAs (Group (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
  have hcard : ∀ i : Fin 2, Nat.card (F i) = 4 := by
    intro i
    fin_cases i <;> simp [F]
  have hnot_iso : ¬ Nonempty (Multiplicative (ZMod 4) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
    rintro ⟨e⟩
    have hcyc : IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
      (MulEquiv.isCyclic e).mp inferInstance
    rcases hcyc with ⟨g, hg⟩
    have hsq : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), x ^ 2 = 1 := by
      rintro ⟨a, b⟩
      ext <;> dsimp
      · fin_cases a <;> decide
      · fin_cases b <;> decide
    have hord : orderOf g ≤ 2 := orderOf_le_of_pow_eq_one (by norm_num) (hsq g)
    have hcard_eq : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = orderOf g := by
      rw [← Nat.card_zpowers]
      have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ by
        rcases hg x with ⟨k, rfl⟩
        exact ⟨k, rfl⟩
      rw [htop, Subgroup.card_top]
    simp at hcard_eq
    omega
  have hinj : ∀ i j : Fin 2, Nonempty (F i ≃* F j) → i = j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hnot_iso
    · exact absurd ⟨hij.some.symm⟩ hnot_iso
    · rfl
  have hsurj : ∀ (G : Type) [Group G], Nat.card G = 4 → ∃ i : Fin 2, Nonempty (G ≃* F i) := by
    intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcommG : IsMulCommutative G :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by omega)
    by_cases hcyc : IsCyclic G
    · exact ⟨0, ⟨mulEquivOfCyclicCardEq (by simp [F, hG])⟩⟩
    · refine ⟨1, ?_⟩
      have hsq : ∀ x : G, x ^ 2 = 1 := by
        intro x
        have hdvd : orderOf x ∣ 4 := hG ▸ orderOf_dvd_natCard x
        have hne4 : orderOf x ≠ 4 := by
          intro h4
          exact hcyc (isCyclic_of_orderOf_eq_card x (h4.trans hG.symm))
        have hle2 : orderOf x = 1 ∨ orderOf x = 2 := by
          have hmem : orderOf x ∈ (4 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
          have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
          rw [hdiv] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hne4
        rcases hle2 with h1 | h2
        · rw [orderOf_eq_one_iff.mp h1, one_pow]
        · rw [← h2, pow_orderOf_eq_one]
      have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a, ha1⟩ := exists_ne (1 : G)
      have hcard_a : Nat.card (Subgroup.zpowers a) = 2 := by
        rw [Nat.card_zpowers]
        have hpos : 0 < orderOf a := orderOf_pos a
        have hle : orderOf a ≤ 2 := orderOf_le_of_pow_eq_one (by norm_num) (hsq a)
        have hne1 : orderOf a ≠ 1 := fun h ↦ ha1 (orderOf_eq_one_iff.mp h)
        omega
      have hne_top : Subgroup.zpowers a ≠ ⊤ := by
        intro htop
        have hcard_top : Nat.card (Subgroup.zpowers a) = 4 := by
          rw [htop, Subgroup.card_top, hG]
        omega
      obtain ⟨b, hb⟩ : ∃ b : G, b ∉ Subgroup.zpowers a := by
        by_contra hall
        push Not at hall
        exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
      let φ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* G :=
        { toFun := fun p ↦ a ^ p.1.toAdd.val * b ^ p.2.toAdd.val
          map_one' := by simp
          map_mul' := fun x y ↦ by
            have hcomm : Commute a b := hcommG.is_comm.comm a b
            have hpow : ∀ (u : G) (m n : ℕ), u ^ 2 = 1 → u ^ ((m + n) % 2) = u ^ m * u ^ n := by
              intro u m n hu
              have hmod : u ^ ((m + n) % 2) = u ^ (m + n) := by
                have hdiv := Nat.div_add_mod (m + n) 2
                conv_rhs => rw [← hdiv, pow_add, pow_mul, hu, one_pow, one_mul]
              rw [hmod, pow_add]
            have hx1 : (x.1 * y.1).toAdd.val = (x.1.toAdd.val + y.1.toAdd.val) % 2 := by
              change (x.1.toAdd + y.1.toAdd).val = _
              exact ZMod.val_add x.1.toAdd y.1.toAdd
            have hx2 : (x.2 * y.2).toAdd.val = (x.2.toAdd.val + y.2.toAdd.val) % 2 := by
              change (x.2.toAdd + y.2.toAdd).val = _
              exact ZMod.val_add x.2.toAdd y.2.toAdd
            dsimp only [Prod.fst_mul, Prod.snd_mul]
            rw [hx1, hx2, hpow a _ _ (hsq a), hpow b _ _ (hsq b)]
            have hc2 : Commute (a ^ y.1.toAdd.val) (b ^ x.2.toAdd.val) :=
              (hcomm.pow_left _).pow_right _
            calc a ^ x.1.toAdd.val * a ^ y.1.toAdd.val * (b ^ x.2.toAdd.val * b ^ y.2.toAdd.val)
                = a ^ x.1.toAdd.val * (a ^ y.1.toAdd.val * b ^ x.2.toAdd.val) *
                    b ^ y.2.toAdd.val := by group
              _ = a ^ x.1.toAdd.val * (b ^ x.2.toAdd.val * a ^ y.1.toAdd.val) *
                    b ^ y.2.toAdd.val := by rw [hc2.eq]
              _ = a ^ x.1.toAdd.val * b ^ x.2.toAdd.val *
                    (a ^ y.1.toAdd.val * b ^ y.2.toAdd.val) := by group }
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_one]
        rintro ⟨x, y⟩ hxy
        have hxy' : a ^ x.toAdd.val * b ^ y.toAdd.val = 1 := hxy
        have hx2 : x.toAdd.val < 2 := x.toAdd.val_lt
        have hy2 : y.toAdd.val < 2 := y.toAdd.val_lt
        have hy0 : y.toAdd.val = 0 := by
          by_contra hy1
          have hy_eq : y.toAdd.val = 1 := by omega
          rw [hy_eq, pow_one] at hxy'
          have hb_mem : b ∈ Subgroup.zpowers a := by
            have : b = (a ^ x.toAdd.val)⁻¹ := eq_inv_of_mul_eq_one_right hxy'
            rw [this]
            exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _)
          exact hb hb_mem
        rw [hy0, pow_zero, mul_one] at hxy'
        have hx0 : x.toAdd.val = 0 := by
          by_contra hx1
          have hx_eq : x.toAdd.val = 1 := by omega
          rw [hx_eq, pow_one] at hxy'
          exact ha1 hxy'
        ext
        · exact ZMod.val_injective 2 (by simpa using hx0)
        · exact ZMod.val_injective 2 (by simpa using hy0)
      let _ : Fintype G := Fintype.ofFinite G
      have hφ_bij : Function.Bijective φ :=
        (Fintype.bijective_iff_injective_and_card φ).mpr
          ⟨hφ_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG]; simp⟩
      exact ⟨(MulEquiv.ofBijective φ hφ_bij).symm⟩
  have h := numGroups_eq_card_of_family.{0, 0, 0} (by norm_num : (4 : ℕ) ≠ 0) F hcard hinj hsurj
  simpa using h

/-- Open conjecture (OEIS A000001 surjectivity; discussed by Erdős, Murty, and Murty, and Conrad):
the group enumeration function `n ↦ Group.numGroups n` is surjective onto the positive integers,
i.e. for every positive integer `m` there exists `n` such that there are exactly `m` isomorphism
classes of groups of order `n`. -/
def EnumerationSurjectiveConjecture : Prop :=
  ∀ m : ℕ, 0 < m → ∃ n : ℕ, numGroups n = m

/-- Definitional unfolding of `Group.EnumerationSurjectiveConjecture`. -/
theorem enumerationSurjectiveConjecture_def :
    EnumerationSurjectiveConjecture = (∀ m : ℕ, 0 < m → ∃ n : ℕ, numGroups n = m) := by
  rfl

/-- Characterization of `Group.EnumerationSurjectiveConjecture`. -/
@[simp]
theorem enumerationSurjectiveConjecture_iff :
    EnumerationSurjectiveConjecture ↔ ∀ m : ℕ, 0 < m → ∃ n : ℕ, numGroups n = m :=
  Iff.rfl

/-- Base case `m = 1` of the group enumeration surjectivity conjecture. -/
theorem exists_numGroups_eq_one : ∃ n : ℕ, numGroups n = 1 :=
  ⟨1, numGroups_one⟩

/-- Base case `m = 2` of the group enumeration surjectivity conjecture. -/
theorem exists_numGroups_eq_two : ∃ n : ℕ, numGroups n = 2 :=
  ⟨4, numGroups_four⟩

end Group

end
