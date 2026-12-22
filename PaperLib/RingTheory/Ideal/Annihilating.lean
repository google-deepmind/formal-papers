module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.SetTheory.Cardinal.Basic

import PaperLib.RingTheory.Artinian.QuasiFrobenius

/-!
# Annihilating Ideals, Annihilating-Ideal Graphs, and the Behboodi–Rakeei Property

For a commutative ring `R`, this module develops the family $\mathcal{I}^*(R)$ of nonzero proper
ideals of `R`, the subfamily $\mathcal{A}^*(R)$ of nonzero proper ideals with nonzero annihilator,
the annihilating-ideal graph on $\mathcal{A}^*(R)$, ring-isomorphism invariance of these cardinal
invariants, an idempotent criterion for product indecomposability, and the Behboodi–Rakeei
equicardinality property comparing $\lvert \mathcal{A}^*(R) \rvert$ and
$\lvert \mathcal{I}^*(R) \rvert$ for non-domains.

## Main declarations

- `CommRing.nonzeroProperIdeals`, `CommRing.annihilatingNonzeroProperIdeals`,
  `CommRing.annihilatingIdealGraph`: the families $\mathcal{I}^*(R)$ and $\mathcal{A}^*(R)$ of
  ideals and the annihilating-ideal graph on $\mathcal{A}^*(R)$.
- `RingEquiv.orderIsoIdeal`, `RingEquiv.card_nonzeroProperIdeals`,
  `RingEquiv.card_annihilatingNonzeroProperIdeals`: invariance of $\mathcal{I}^*(R)$ and
  $\mathcal{A}^*(R)$ under ring isomorphisms.
- `CommRing.not_ringEquiv_prod_of_isIdempotentElem_eq_zero_or_one`: a ring whose only idempotents
  are `0` and `1` admits no nontrivial direct product decomposition.
- `CommRing.BehboodiRakeeiProperty`, `CommRing.BehboodiRakeeiConjecture`,
  `CommRing.not_behboodiRakeeiConjecture_of_exists`: the Behboodi–Rakeei equicardinality property
  for non-domains and universe-polymorphic refutation transfer via `ULift`.

## References

* Reza Nikandish, *Ideal Structures in Idealizations and Cardinalities of Annihilating Ideals*,
  arXiv:2609.25157 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

open Cardinal

namespace CommRing

section Families

variable (R : Type*) [CommRing R]

/-- The set $\mathcal{I}^*(R)$ of nonzero proper ideals of a commutative ring `R`. -/
def nonzeroProperIdeals : Set (Ideal R) :=
  {I | I ≠ ⊥ ∧ I ≠ ⊤}

/-- Definitional unfolding of `CommRing.nonzeroProperIdeals`. -/
theorem nonzeroProperIdeals_def :
    nonzeroProperIdeals R = {I : Ideal R | I ≠ ⊥ ∧ I ≠ ⊤} :=
  rfl

variable {R} in
/-- Membership characterization of `CommRing.nonzeroProperIdeals`. -/
@[simp, grind =]
theorem mem_nonzeroProperIdeals_iff {I : Ideal R} :
    I ∈ nonzeroProperIdeals R ↔ I ≠ ⊥ ∧ I ≠ ⊤ :=
  Iff.rfl

/-- Over a subsingleton commutative ring, `nonzeroProperIdeals R` is empty. -/
theorem nonzeroProperIdeals_eq_empty_of_subsingleton [Subsingleton R] :
    nonzeroProperIdeals R = ∅ := by
  ext I
  simp [Subsingleton.elim I ⊥]

/-- The set $\mathcal{A}^*(R)$ of nonzero proper ideals of a commutative ring `R` having nonzero
annihilator. -/
def annihilatingNonzeroProperIdeals : Set (Ideal R) :=
  {I | I ≠ ⊥ ∧ I ≠ ⊤ ∧ I.annihilator ≠ ⊥}

/-- Definitional unfolding of `CommRing.annihilatingNonzeroProperIdeals`. -/
theorem annihilatingNonzeroProperIdeals_def :
    annihilatingNonzeroProperIdeals R = {I : Ideal R | I ≠ ⊥ ∧ I ≠ ⊤ ∧ I.annihilator ≠ ⊥} :=
  rfl

variable {R} in
/-- Membership characterization of `CommRing.annihilatingNonzeroProperIdeals`. -/
@[simp, grind =]
theorem mem_annihilatingNonzeroProperIdeals_iff {I : Ideal R} :
    I ∈ annihilatingNonzeroProperIdeals R ↔ I ≠ ⊥ ∧ I ≠ ⊤ ∧ I.annihilator ≠ ⊥ :=
  Iff.rfl

/-- Every ideal in `annihilatingNonzeroProperIdeals R` lies in `nonzeroProperIdeals R`. -/
theorem annihilatingNonzeroProperIdeals_subset_nonzeroProperIdeals :
    annihilatingNonzeroProperIdeals R ⊆ nonzeroProperIdeals R :=
  fun _ h ↦ ⟨h.1, h.2.1⟩

/-- The cardinality of `annihilatingNonzeroProperIdeals R` is bounded above by that of
`nonzeroProperIdeals R`. -/
theorem card_annihilatingNonzeroProperIdeals_le :
    #(annihilatingNonzeroProperIdeals R) ≤ #(nonzeroProperIdeals R) :=
  Cardinal.mk_le_mk_of_subset (annihilatingNonzeroProperIdeals_subset_nonzeroProperIdeals R)

/-- The cardinality of `nonzeroProperIdeals R` is bounded above by `#(Ideal R)`. -/
theorem card_nonzeroProperIdeals_le_card_ideal :
    #(nonzeroProperIdeals R) ≤ #(Ideal R) :=
  Cardinal.mk_set_le (nonzeroProperIdeals R)

/-- Over a subsingleton commutative ring, `annihilatingNonzeroProperIdeals R` is empty. -/
theorem annihilatingNonzeroProperIdeals_eq_empty_of_subsingleton [Subsingleton R] :
    annihilatingNonzeroProperIdeals R = ∅ := by
  ext I
  simp [Subsingleton.elim I ⊥]

/-- Over an integral domain, every nonzero ideal has trivial annihilator, so
`annihilatingNonzeroProperIdeals R` is empty. -/
theorem annihilatingNonzeroProperIdeals_eq_empty_of_isDomain [IsDomain R] :
    annihilatingNonzeroProperIdeals R = ∅ := by
  ext I
  simp only [mem_annihilatingNonzeroProperIdeals_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hI _ hann
  apply hann
  rw [eq_bot_iff]
  intro r hr
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hmul : r * x = 0 := Submodule.mem_annihilator.mp hr x hxI
  exact Ideal.mem_bot.mpr ((mul_eq_zero.mp hmul).resolve_right hx0)

/-- The annihilating-ideal graph of a commutative ring `R`, whose vertices are the nonzero proper
ideals with nonzero annihilator and in which two distinct ideals `I` and `J` are adjacent whenever
`I * J = ⊥`. -/
def annihilatingIdealGraph : SimpleGraph (annihilatingNonzeroProperIdeals R) where
  Adj I J := I ≠ J ∧ (I : Ideal R) * (J : Ideal R) = ⊥
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [mul_comm, h.2]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable {R} in
/-- Adjacency characterization in `CommRing.annihilatingIdealGraph`. -/
@[simp, grind =]
theorem annihilatingIdealGraph_adj (I J : annihilatingNonzeroProperIdeals R) :
    (annihilatingIdealGraph R).Adj I J ↔ I ≠ J ∧ (I : Ideal R) * (J : Ideal R) = ⊥ :=
  Iff.rfl

end Families

end CommRing

namespace RingEquiv

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- A ring isomorphism `e : R ≃+* S` induces an order isomorphism `Ideal R ≃o Ideal S` via
`Ideal.map e.toRingHom` and `Ideal.comap e.toRingHom`. -/
def orderIsoIdeal (e : R ≃+* S) : Ideal R ≃o Ideal S :=
  (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm

/-- Definitional unfolding of `RingEquiv.orderIsoIdeal`. -/
theorem orderIsoIdeal_def (e : R ≃+* S) :
    e.orderIsoIdeal = (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm :=
  rfl

/-- Applying `RingEquiv.orderIsoIdeal` maps `I : Ideal R` to `I.map e.toRingHom`. -/
@[simp, grind =]
theorem orderIsoIdeal_apply (e : R ≃+* S) (I : Ideal R) :
    e.orderIsoIdeal I = I.map e.toRingHom :=
  rfl

/-- Applying `(RingEquiv.orderIsoIdeal e).symm` maps `J : Ideal S` to `J.comap e.toRingHom`. -/
@[simp, grind =]
theorem orderIsoIdeal_symm_apply (e : R ≃+* S) (J : Ideal S) :
    e.orderIsoIdeal.symm J = J.comap e.toRingHom :=
  rfl

/-- A ring isomorphism `e : R ≃+* S` induces a bijection between `nonzeroProperIdeals R` and
`nonzeroProperIdeals S`. -/
def nonzeroProperIdealsEquiv (e : R ≃+* S) :
    CommRing.nonzeroProperIdeals R ≃ CommRing.nonzeroProperIdeals S where
  toFun I := ⟨e.orderIsoIdeal I.val,
    by rw [ne_eq, map_eq_bot_iff]; exact I.property.1,
    by rw [ne_eq, map_eq_top_iff]; exact I.property.2⟩
  invFun J := ⟨e.orderIsoIdeal.symm J.val,
    by rw [ne_eq, map_eq_bot_iff]; exact J.property.1,
    by rw [ne_eq, map_eq_top_iff]; exact J.property.2⟩
  left_inv I := Subtype.ext (e.orderIsoIdeal.left_inv I.val)
  right_inv J := Subtype.ext (e.orderIsoIdeal.right_inv J.val)

/-- Definitional unfolding of `RingEquiv.nonzeroProperIdealsEquiv`. -/
theorem nonzeroProperIdealsEquiv_def (e : R ≃+* S) (I : CommRing.nonzeroProperIdeals R) :
    (e.nonzeroProperIdealsEquiv I : Ideal S) = (I : Ideal R).map e.toRingHom :=
  rfl

/-- Applying `RingEquiv.nonzeroProperIdealsEquiv` maps `I` to `I.map e.toRingHom`. -/
@[simp, grind =]
theorem nonzeroProperIdealsEquiv_apply (e : R ≃+* S) (I : CommRing.nonzeroProperIdeals R) :
    (e.nonzeroProperIdealsEquiv I : Ideal S) = (I : Ideal R).map e.toRingHom :=
  rfl

/-- A ring isomorphism `e : R ≃+* S` induces a bijection between
`annihilatingNonzeroProperIdeals R` and `annihilatingNonzeroProperIdeals S`. -/
def annihilatingNonzeroProperIdealsEquiv (e : R ≃+* S) :
    CommRing.annihilatingNonzeroProperIdeals R ≃ CommRing.annihilatingNonzeroProperIdeals S where
  toFun I := ⟨e.orderIsoIdeal I.val,
    by rw [ne_eq, map_eq_bot_iff]; exact I.property.1,
    by rw [ne_eq, map_eq_top_iff]; exact I.property.2.1,
    by
      have hann : (I.val.map e.toRingHom).annihilator = I.val.annihilator.map e.toRingHom :=
        e.annihilator_map I.val
      rw [orderIsoIdeal_apply, hann, ← orderIsoIdeal_apply, ne_eq, map_eq_bot_iff]
      exact I.property.2.2⟩
  invFun J := ⟨e.orderIsoIdeal.symm J.val,
    by rw [ne_eq, map_eq_bot_iff]; exact J.property.1,
    by rw [ne_eq, map_eq_top_iff]; exact J.property.2.1,
    by
      have himg : (J.val.comap e.toRingHom).map e.toRingHom = J.val :=
        e.orderIsoIdeal.right_inv J.val
      intro hbot
      have hbot' : (J.val.comap e.toRingHom).annihilator = ⊥ := hbot
      have hmap : ((J.val.comap e.toRingHom).annihilator).map e.toRingHom = ⊥ := by
        rw [hbot', Ideal.map_bot]
      have hann : ((J.val.comap e.toRingHom).map e.toRingHom).annihilator =
          (J.val.comap e.toRingHom).annihilator.map e.toRingHom :=
        e.annihilator_map (J.val.comap e.toRingHom)
      rw [← hann, himg] at hmap
      exact J.property.2.2 hmap⟩
  left_inv I := Subtype.ext (e.orderIsoIdeal.left_inv I.val)
  right_inv J := Subtype.ext (e.orderIsoIdeal.right_inv J.val)

/-- Definitional unfolding of `RingEquiv.annihilatingNonzeroProperIdealsEquiv`. -/
theorem annihilatingNonzeroProperIdealsEquiv_def (e : R ≃+* S)
    (I : CommRing.annihilatingNonzeroProperIdeals R) :
    (e.annihilatingNonzeroProperIdealsEquiv I : Ideal S) = (I : Ideal R).map e.toRingHom :=
  rfl

/-- Applying `RingEquiv.annihilatingNonzeroProperIdealsEquiv` maps `I` to `I.map e.toRingHom`. -/
@[simp, grind =]
theorem annihilatingNonzeroProperIdealsEquiv_apply (e : R ≃+* S)
    (I : CommRing.annihilatingNonzeroProperIdeals R) :
    (e.annihilatingNonzeroProperIdealsEquiv I : Ideal S) = (I : Ideal R).map e.toRingHom :=
  rfl

/-- A ring isomorphism `e : R ≃+* S` induces a graph isomorphism between
`CommRing.annihilatingIdealGraph R` and `CommRing.annihilatingIdealGraph S`. -/
def annihilatingIdealGraphIso (e : R ≃+* S) :
    RelIso (CommRing.annihilatingIdealGraph R).Adj (CommRing.annihilatingIdealGraph S).Adj where
  toEquiv := e.annihilatingNonzeroProperIdealsEquiv
  map_rel_iff' {I J} := by
    simp only [CommRing.annihilatingIdealGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq,
      annihilatingNonzeroProperIdealsEquiv_apply, ← Ideal.map_mul]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ (Ideal.map_eq_bot_iff_of_injective e.injective).mp h,
       fun h ↦ by rw [h, Ideal.map_bot]⟩

/-- Ring isomorphisms preserve the lifted cardinality of `nonzeroProperIdeals`. -/
theorem lift_card_nonzeroProperIdeals (e : R ≃+* S) :
    Cardinal.lift.{v} #(CommRing.nonzeroProperIdeals R) =
      Cardinal.lift.{u} #(CommRing.nonzeroProperIdeals S) :=
  Cardinal.lift_mk_eq'.mpr ⟨e.nonzeroProperIdealsEquiv⟩

/-- Ring isomorphisms preserve the lifted cardinality of `annihilatingNonzeroProperIdeals`. -/
theorem lift_card_annihilatingNonzeroProperIdeals (e : R ≃+* S) :
    Cardinal.lift.{v} #(CommRing.annihilatingNonzeroProperIdeals R) =
      Cardinal.lift.{u} #(CommRing.annihilatingNonzeroProperIdeals S) :=
  Cardinal.lift_mk_eq'.mpr ⟨e.annihilatingNonzeroProperIdealsEquiv⟩

/-- Ring isomorphisms preserve `IsDomain`. -/
theorem isDomain_iff (e : R ≃+* S) : IsDomain R ↔ IsDomain S :=
  ⟨fun _ ↦ e.symm.toMulEquiv.isDomain R, fun _ ↦ e.toMulEquiv.isDomain S⟩

end RingEquiv

namespace RingEquiv

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Same-universe ring isomorphisms preserve the cardinality of `nonzeroProperIdeals`. -/
theorem card_nonzeroProperIdeals (e : R ≃+* S) :
    #(CommRing.nonzeroProperIdeals R) = #(CommRing.nonzeroProperIdeals S) :=
  Cardinal.mk_congr e.nonzeroProperIdealsEquiv

/-- Same-universe ring isomorphisms preserve the cardinality of
`annihilatingNonzeroProperIdeals`. -/
theorem card_annihilatingNonzeroProperIdeals (e : R ≃+* S) :
    #(CommRing.annihilatingNonzeroProperIdeals R) =
      #(CommRing.annihilatingNonzeroProperIdeals S) :=
  Cardinal.mk_congr e.annihilatingNonzeroProperIdealsEquiv

end RingEquiv

namespace CommRing

section Indecomposability

/-- If every idempotent of a ring `R` is `0` or `1`, then `R` admits no nontrivial direct product
decomposition `R ≃+* A × B` with `Nontrivial A` and `Nontrivial B`. -/
theorem not_ringEquiv_prod_of_isIdempotentElem_eq_zero_or_one {R : Type*} [Ring R]
    (hid : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    {A B : Type*} [Ring A] [Ring B] [Nontrivial A] [Nontrivial B] :
    IsEmpty (R ≃+* A × B) := by
  refine ⟨fun φ ↦ ?_⟩
  let u : R := φ.symm (1, 0)
  have hu : IsIdempotentElem u := by
    rw [IsIdempotentElem, ← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]
  rcases hid u hu with hu0 | hu1
  · have h10 : ((1 : A), (0 : B)) = (0, 0) := by
      calc ((1 : A), (0 : B)) = φ u := (φ.apply_symm_apply _).symm
      _ = φ 0 := by rw [hu0]
      _ = (0, 0) := map_zero φ
    exact one_ne_zero (congrArg Prod.fst h10)
  · have h10 : ((1 : A), (0 : B)) = (1, 1) := by
      calc ((1 : A), (0 : B)) = φ u := (φ.apply_symm_apply _).symm
      _ = φ 1 := by rw [hu1]
      _ = (1, 1) := map_one φ
    exact zero_ne_one (congrArg Prod.snd h10)

end Indecomposability

section BehboodiRakeei

/-- A commutative ring `R` satisfies the **Behboodi–Rakeei equicardinality property** if whenever
`R` is not an integral domain, the set $\mathcal{A}^*(R)$ of nonzero proper ideals with nonzero
annihilator has the same cardinality as the set $\mathcal{I}^*(R)$ of all nonzero proper ideals. -/
def BehboodiRakeeiProperty (R : Type*) [CommRing R] : Prop :=
  ¬ IsDomain R → #(annihilatingNonzeroProperIdeals R) = #(nonzeroProperIdeals R)

/-- Definitional unfolding of `CommRing.BehboodiRakeeiProperty`. -/
theorem behboodiRakeeiProperty_def (R : Type*) [CommRing R] :
    BehboodiRakeeiProperty R =
      (¬ IsDomain R → #(annihilatingNonzeroProperIdeals R) = #(nonzeroProperIdeals R)) :=
  rfl

/-- Unfolding equivalence for `CommRing.BehboodiRakeeiProperty`. -/
theorem behboodiRakeeiProperty_iff (R : Type*) [CommRing R] :
    BehboodiRakeeiProperty R ↔
      (¬ IsDomain R → #(annihilatingNonzeroProperIdeals R) = #(nonzeroProperIdeals R)) :=
  Iff.rfl

/-- Every subsingleton commutative ring satisfies `BehboodiRakeeiProperty` (both $\mathcal{A}^*(R)$
and $\mathcal{I}^*(R)$ are empty). -/
theorem behboodiRakeeiProperty_of_subsingleton (R : Type*) [CommRing R] [Subsingleton R] :
    BehboodiRakeeiProperty R := by
  intro _
  rw [annihilatingNonzeroProperIdeals_eq_empty_of_subsingleton,
    nonzeroProperIdeals_eq_empty_of_subsingleton]

/-- Every integral domain trivially satisfies `BehboodiRakeeiProperty`. -/
theorem behboodiRakeeiProperty_of_isDomain (R : Type*) [CommRing R] [IsDomain R] :
    BehboodiRakeeiProperty R :=
  fun h ↦ absurd ‹IsDomain R› h

/-- `BehboodiRakeeiProperty` is invariant under ring isomorphisms across universes. -/
theorem _root_.RingEquiv.behboodiRakeeiProperty_iff {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (e : R ≃+* S) :
    BehboodiRakeeiProperty R ↔ BehboodiRakeeiProperty S := by
  have hcard : #(CommRing.annihilatingNonzeroProperIdeals R) = #(CommRing.nonzeroProperIdeals R) ↔
      #(CommRing.annihilatingNonzeroProperIdeals S) = #(CommRing.nonzeroProperIdeals S) := by
    calc (#(CommRing.annihilatingNonzeroProperIdeals R) = #(CommRing.nonzeroProperIdeals R))
        ↔ (Cardinal.lift.{v} #(CommRing.annihilatingNonzeroProperIdeals R) =
            Cardinal.lift.{v} #(CommRing.nonzeroProperIdeals R)) := Cardinal.lift_inj.symm
      _ ↔ (Cardinal.lift.{u} #(CommRing.annihilatingNonzeroProperIdeals S) =
            Cardinal.lift.{u} #(CommRing.nonzeroProperIdeals S)) := by
          rw [e.lift_card_annihilatingNonzeroProperIdeals, e.lift_card_nonzeroProperIdeals]
      _ ↔ (#(CommRing.annihilatingNonzeroProperIdeals S) = #(CommRing.nonzeroProperIdeals S)) :=
          Cardinal.lift_inj
  rw [CommRing.behboodiRakeeiProperty_iff R, CommRing.behboodiRakeeiProperty_iff S,
    e.isDomain_iff, hcard]

/-- The **Behboodi–Rakeei Conjecture** (Behboodi–Rakeei, 2011, Conjecture 1.5), asserting that
every commutative ring with identity that is not a domain satisfies
$\lvert \mathcal{A}^*(R) \rvert = \lvert \mathcal{I}^*(R) \rvert$. -/
def BehboodiRakeeiConjecture : Prop :=
  ∀ (R : Type u) [CommRing R], BehboodiRakeeiProperty R

/-- Definitional unfolding of `CommRing.BehboodiRakeeiConjecture`. -/
theorem behboodiRakeeiConjecture_def :
    BehboodiRakeeiConjecture.{u} = ∀ (R : Type u) [CommRing R], BehboodiRakeeiProperty R :=
  rfl

/-- Unfolding equivalence for `CommRing.BehboodiRakeeiConjecture`. -/
theorem behboodiRakeeiConjecture_iff :
    BehboodiRakeeiConjecture.{u} ↔ ∀ (R : Type u) [CommRing R], BehboodiRakeeiProperty R :=
  Iff.rfl

/-- A refutation of `BehboodiRakeeiProperty` for a single ring `R : Type u` refutes
`CommRing.BehboodiRakeeiConjecture.{u}` directly. -/
theorem not_behboodiRakeeiConjecture_of_not_property {R : Type u} [CommRing R]
    (hR : ¬ BehboodiRakeeiProperty R) :
    ¬ BehboodiRakeeiConjecture.{u} :=
  fun hconj ↦ hR (hconj R)

/-- `CommRing.BehboodiRakeeiConjecture` holds if and only if `BehboodiRakeeiProperty R` holds
for every nontrivial commutative ring `R`. -/
theorem behboodiRakeeiConjecture_iff_forall_nontrivial :
    BehboodiRakeeiConjecture.{u} ↔
      ∀ (R : Type u) [CommRing R] [Nontrivial R], BehboodiRakeeiProperty R := by
  refine ⟨fun h R _ _ ↦ h R, fun h R _ ↦ ?_⟩
  by_cases hnt : Nontrivial R
  · exact h R
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact behboodiRakeeiProperty_of_subsingleton R

/-- A single counterexample in `Type` refutes `CommRing.BehboodiRakeeiConjecture.{u}` in every
universe `u` via `ULift`. -/
theorem not_behboodiRakeeiConjecture_of_exists
    (h : ∃ (R : Type) (_ : CommRing R), ¬ BehboodiRakeeiProperty R) :
    ¬ BehboodiRakeeiConjecture.{u} := by
  obtain ⟨R, _, hR⟩ := h
  intro hconj
  have hup : BehboodiRakeeiProperty (ULift.{u} R) := hconj (ULift.{u} R)
  exact hR ((ULift.ringEquiv (R := R)).behboodiRakeeiProperty_iff.mp hup)

end BehboodiRakeei

end CommRing
