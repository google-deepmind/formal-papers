module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Association Schemes on Triples: Definitions, Parameters, and Witnesses

Foundational relational theory of finite association schemes on triples (ASTs), introduced by
Mesner and Bhattacharya (1990) as a three-dimensional generalization of binary association schemes:
the right $S_3$-action on $\Omega^3$, common-neighbor sets $\Gamma_{ijk}^\ell(x, y, z)$, valencies
$n_i \in \mathbb{N}$, intersection numbers $p_{ijk}^\ell \in \mathbb{N}$, the relational predicate
`IsTripleAssociationScheme`, elementary parameter identities on the four degenerate relations,
pointed index reindexing and vertex-bijection invariance, and positive and negative witnesses on
`Fin 3`.

## Main declarations

* `AssociationScheme.Triple.tripleAt`, `AssociationScheme.Triple.permuteTriple`,
  `AssociationScheme.Triple.permuteTripleEquiv`: coordinate lookup and right $S_3$-action on
  $\Omega \times \Omega \times \Omega$.
* `AssociationScheme.Triple.commonSet`, `AssociationScheme.Triple.valency`,
  `AssociationScheme.Triple.intersectionNumber`: common-neighbor sets $\Gamma_{ijk}^\ell(x, y, z)$,
  valencies $n_i$, and intersection numbers $p_{ijk}^\ell$.
* `AssociationScheme.Triple.IsTripleAssociationScheme`,
  `AssociationScheme.Triple.isTripleAssociationScheme_iff`: relational AST predicate on a
  finite set $\Omega$ with $|\Omega| \ge 3$ and $m \ge 4$.
* `AssociationScheme.Triple.IsTripleAssociationScheme.mem_zero_iff`..`mem_three_iff`,
  `AssociationScheme.Triple.IsTripleAssociationScheme.four_le_iff_pairwise_ne`: characterization of
  $R_0, R_1, R_2, R_3$ and the pairwise-distinct stratum $i \ge 4$.
* `AssociationScheme.Triple.IsTripleAssociationScheme.valency_eq_natCard`,
  `AssociationScheme.Triple.IsTripleAssociationScheme.valency_eq_card_filter`,
  `AssociationScheme.Triple.IsTripleAssociationScheme.intersectionNumber_eq_natCard`,
  `AssociationScheme.Triple.IsTripleAssociationScheme.intersectionNumber_eq_card_filter`,
  `AssociationScheme.Triple.IsTripleAssociationScheme.sum_valency`, and elementary parameter
  identities (`valency_zero`..`valency_three`, `intersectionNumber_zero_zero_zero_zero`,
  `intersectionNumber_one_two_three_zero`, `intersectionNumber_zero_one_one_one`,
  `intersectionNumber_two_zero_two_two`, `intersectionNumber_three_three_zero_three`,
  `intersectionNumber_one_three_two_one`, `intersectionNumber_three_two_one_two`,
  `intersectionNumber_two_one_three_three`, `intersectionNumber_lt_four_of_four_le`,
  `intersectionNumber_three_self_one`, `intersectionNumber_self_three_two`,
  `intersectionNumber_two_one_self`).
* `AssociationScheme.Triple.IsTripleAssociationScheme.reindex`,
  `AssociationScheme.Triple.mapTriple`, `AssociationScheme.Triple.transportRel`,
  `AssociationScheme.Triple.IsTripleAssociationScheme.of_equiv`,
  `AssociationScheme.Triple.equiv_congr`: reindexing and vertex-equivalence invariance.
* `AssociationScheme.Triple.trivialSchemeRel`,
  `AssociationScheme.Triple.isTripleAssociationScheme_trivialSchemeRel`,
  `AssociationScheme.Triple.exists_isTripleAssociationScheme`,
  `AssociationScheme.Triple.exists_not_isTripleAssociationScheme`: positive and negative witnesses.

## References

* Jose Maria P. Balmaceda, Dom Vito A. Briones, Joris N. Buloron, *Association Scheme on Triples
  from the Unitary Group*, arXiv:2511.01604 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace AssociationScheme.Triple

section TriplePermutations

/-- View a triple `(x, y, z) : Ω × Ω × Ω` as a `Fin 3`-indexed tuple `![x, y, z]`. -/
def tripleAt {Ω : Type*} (t : Ω × Ω × Ω) : Fin 3 → Ω := ![t.1, t.2.1, t.2.2]

lemma tripleAt_def {Ω : Type*} (t : Ω × Ω × Ω) :
    tripleAt t = ![t.1, t.2.1, t.2.2] := by rfl

@[simp, grind =] lemma tripleAt_zero {Ω : Type*} (t : Ω × Ω × Ω) : tripleAt t 0 = t.1 := by rfl

@[simp, grind =] lemma tripleAt_one {Ω : Type*} (t : Ω × Ω × Ω) : tripleAt t 1 = t.2.1 := by rfl

@[simp, grind =] lemma tripleAt_two {Ω : Type*} (t : Ω × Ω × Ω) : tripleAt t 2 = t.2.2 := by rfl

/-- `AssociationScheme.Triple.tripleAt` is injective on `Ω × Ω × Ω`. -/
lemma tripleAt_injective {Ω : Type*} : Function.Injective (@tripleAt Ω) := by
  intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
  have h0 : x₁ = x₂ := congr_fun h 0
  have h1 : y₁ = y₂ := congr_fun h 1
  have h2 : z₁ = z₂ := congr_fun h 2
  subst h0; subst h1; subst h2; rfl

/-- Right coordinate-permutation action of `σ : Equiv.Perm (Fin 3)` on `Ω × Ω × Ω`. -/
def permuteTriple {Ω : Type*} (σ : Equiv.Perm (Fin 3)) (t : Ω × Ω × Ω) : Ω × Ω × Ω :=
  (tripleAt t (σ 0), tripleAt t (σ 1), tripleAt t (σ 2))

lemma permuteTriple_def {Ω : Type*} (σ : Equiv.Perm (Fin 3)) (t : Ω × Ω × Ω) :
    permuteTriple σ t = (tripleAt t (σ 0), tripleAt t (σ 1), tripleAt t (σ 2)) := by rfl

@[simp] lemma tripleAt_permuteTriple {Ω : Type*} (σ : Equiv.Perm (Fin 3)) (t : Ω × Ω × Ω)
    (k : Fin 3) : tripleAt (permuteTriple σ t) k = tripleAt t (σ k) := by fin_cases k <;> rfl

@[simp] lemma permuteTriple_one {Ω : Type*} (t : Ω × Ω × Ω) : permuteTriple 1 t = t := by
  rcases t with ⟨x, y, z⟩; rfl

@[simp] lemma permuteTriple_mul {Ω : Type*} (σ τ : Equiv.Perm (Fin 3)) (t : Ω × Ω × Ω) :
    permuteTriple (σ * τ) t = permuteTriple τ (permuteTriple σ t) := by
  apply tripleAt_injective; ext k; simp [Equiv.Perm.mul_apply]

@[simp] lemma permuteTriple_symm_apply {Ω : Type*} (σ : Equiv.Perm (Fin 3)) (t : Ω × Ω × Ω) :
    permuteTriple σ⁻¹ (permuteTriple σ t) = t := by
  rw [← permuteTriple_mul, mul_inv_cancel, permuteTriple_one]

@[simp] lemma permuteTriple_apply_symm {Ω : Type*} (σ : Equiv.Perm (Fin 3)) (t : Ω × Ω × Ω) :
    permuteTriple σ (permuteTriple σ⁻¹ t) = t := by
  rw [← permuteTriple_mul, inv_mul_cancel, permuteTriple_one]

/-- `permuteTriple σ` is injective for every `σ : Equiv.Perm (Fin 3)`. -/
lemma permuteTriple_injective {Ω : Type*} (σ : Equiv.Perm (Fin 3)) :
    Function.Injective (@permuteTriple Ω σ) :=
  Function.LeftInverse.injective (permuteTriple_symm_apply σ)

/-- `permuteTriple σ` is bijective for every `σ : Equiv.Perm (Fin 3)`. -/
@[simp] lemma permuteTriple_bijective {Ω : Type*} (σ : Equiv.Perm (Fin 3)) :
    Function.Bijective (@permuteTriple Ω σ) :=
  ⟨permuteTriple_injective σ, Function.RightInverse.surjective (permuteTriple_apply_symm σ)⟩

/-- Coordinate permutation of triples as an equivalence `(Ω × Ω × Ω) ≃ (Ω × Ω × Ω)`. -/
def permuteTripleEquiv {Ω : Type*} (σ : Equiv.Perm (Fin 3)) : (Ω × Ω × Ω) ≃ (Ω × Ω × Ω) where
  toFun := permuteTriple σ
  invFun := permuteTriple σ⁻¹
  left_inv := permuteTriple_symm_apply σ
  right_inv := permuteTriple_apply_symm σ

lemma permuteTripleEquiv_def {Ω : Type*} (σ : Equiv.Perm (Fin 3)) :
    permuteTripleEquiv (Ω := Ω) σ =
      ⟨permuteTriple σ, permuteTriple σ⁻¹, permuteTriple_symm_apply σ,
        permuteTriple_apply_symm σ⟩ := by rfl

@[simp] lemma permuteTripleEquiv_apply {Ω : Type*} (σ : Equiv.Perm (Fin 3)) (t : Ω × Ω × Ω) :
    permuteTripleEquiv σ t = permuteTriple σ t := by rfl

@[simp] lemma permuteTripleEquiv_symm_apply {Ω : Type*} (σ : Equiv.Perm (Fin 3)) (t : Ω × Ω × Ω) :
    (permuteTripleEquiv σ).symm t = permuteTriple σ⁻¹ t := by rfl

/-- Membership in the image `permuteTriple σ '' S` reduces to applying `σ⁻¹`. -/
lemma mem_image_permuteTriple {Ω : Type*} (σ : Equiv.Perm (Fin 3)) (S : Set (Ω × Ω × Ω))
    (t : Ω × Ω × Ω) : t ∈ permuteTriple σ '' S ↔ permuteTriple σ⁻¹ t ∈ S :=
  ⟨fun ⟨s, hs, hst⟩ ↦ by subst hst; simpa using hs,
   fun ht ↦ ⟨permuteTriple σ⁻¹ t, ht, permuteTriple_apply_symm σ t⟩⟩
end TriplePermutations

section CommonSetsAndParameters
variable {Ω ι : Type*}

/-- Common-neighbor set $\Gamma_{ijk}^\ell(x, y, z) = \{w \in \Omega \mid (w, y, z) \in R_i \land
(x, w, z) \in R_j \land (x, y, w) \in R_k\}$. -/
def commonSet (R : ι → Set (Ω × Ω × Ω)) (i j k : ι) (x y z : Ω) : Set Ω :=
  {w : Ω | (w, y, z) ∈ R i ∧ (x, w, z) ∈ R j ∧ (x, y, w) ∈ R k}

lemma commonSet_def (R : ι → Set (Ω × Ω × Ω)) (i j k : ι) (x y z : Ω) :
    commonSet R i j k x y z = {w : Ω | (w, y, z) ∈ R i ∧ (x, w, z) ∈ R j ∧ (x, y, w) ∈ R k} := by
  rfl

@[simp, grind =] lemma mem_commonSet_iff {R : ι → Set (Ω × Ω × Ω)} {i j k : ι} {x y z w : Ω} :
    w ∈ commonSet R i j k x y z ↔ (w, y, z) ∈ R i ∧ (x, w, z) ∈ R j ∧ (x, y, w) ∈ R k := by
  exact Iff.rfl

/-- Canonical valency $n_i = |\{w \in \Omega \mid (x, y, w) \in R_i\}|$ ($x \ne y$) of a ternary
relation family $R$. -/
noncomputable def valency (R : ι → Set (Ω × Ω × Ω)) (i : ι) : ℕ :=
  @dite _ (∃ p : Ω × Ω, p.1 ≠ p.2) (Classical.propDecidable _)
    (fun h ↦ Nat.card {w : Ω // (h.choose.1, h.choose.2, w) ∈ R i}) (fun _ ↦ 0)

lemma valency_def (R : ι → Set (Ω × Ω × Ω)) (i : ι) :
    valency R i = @dite _ (∃ p : Ω × Ω, p.1 ≠ p.2) (Classical.propDecidable _)
      (fun h ↦ Nat.card {w : Ω // (h.choose.1, h.choose.2, w) ∈ R i}) (fun _ ↦ 0) := by rfl

/-- Canonical intersection number $p_{ijk}^\ell = |\Gamma_{ijk}^\ell(x, y, z)|$
($(x, y, z) \in R_\ell$) of a ternary relation family $R$. -/
noncomputable def intersectionNumber (R : ι → Set (Ω × Ω × Ω)) (i j k l : ι) : ℕ :=
  @dite _ (R l).Nonempty (Classical.propDecidable _)
    (fun h ↦ Nat.card (commonSet R i j k h.choose.1 h.choose.2.1 h.choose.2.2)) (fun _ ↦ 0)

lemma intersectionNumber_def (R : ι → Set (Ω × Ω × Ω)) (i j k l : ι) :
    intersectionNumber R i j k l = @dite _ (R l).Nonempty (Classical.propDecidable _)
      (fun h ↦ Nat.card (commonSet R i j k h.choose.1 h.choose.2.1 h.choose.2.2))
      (fun _ ↦ 0) := by rfl
end CommonSetsAndParameters

/-- Relational predicate defining an association scheme on triples (AST) on a finite set $\Omega$
with $|\Omega| \ge 3$ and $m + 1 \ge 5$ relations $R_0, \dots, R_m$. -/
def IsTripleAssociationScheme {Ω : Type*} {m : ℕ}
    (R : Fin (m + 1) → Set (Ω × Ω × Ω)) : Prop :=
  4 ≤ m ∧ 3 ≤ Nat.card Ω ∧ (∀ i, (R i).Nonempty) ∧ (∀ x y z, ∃! i, (x, y, z) ∈ R i) ∧
  (∀ i, ∃ n : ℕ, ∀ x y, x ≠ y → Nat.card {w : Ω // (x, y, w) ∈ R i} = n) ∧
  (∀ i j k l, ∃ p : ℕ, ∀ x y z, (x, y, z) ∈ R l →
    Nat.card (commonSet R i j k x y z) = p) ∧
  (∀ i (σ : Equiv.Perm (Fin 3)), ∃ j, R j = permuteTriple σ '' R i) ∧
  R 0 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.2.1 = t.2.2} ∧
  R 1 = {t : Ω × Ω × Ω | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1} ∧
  R 2 = {t : Ω × Ω × Ω | t.1 = t.2.2 ∧ t.1 ≠ t.2.1} ∧
  R 3 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.1 ≠ t.2.2}

@[simp, grind =] lemma isTripleAssociationScheme_iff {Ω : Type*} {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} :
    IsTripleAssociationScheme R ↔
      4 ≤ m ∧ 3 ≤ Nat.card Ω ∧ (∀ i, (R i).Nonempty) ∧ (∀ x y z, ∃! i, (x, y, z) ∈ R i) ∧
      (∀ i, ∃ n : ℕ, ∀ x y, x ≠ y → Nat.card {w : Ω // (x, y, w) ∈ R i} = n) ∧
      (∀ i j k l, ∃ p : ℕ, ∀ x y z, (x, y, z) ∈ R l →
        Nat.card (commonSet R i j k x y z) = p) ∧
      (∀ i (σ : Equiv.Perm (Fin 3)), ∃ j, R j = permuteTriple σ '' R i) ∧
      R 0 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.2.1 = t.2.2} ∧
      R 1 = {t : Ω × Ω × Ω | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1} ∧
      R 2 = {t : Ω × Ω × Ω | t.1 = t.2.2 ∧ t.1 ≠ t.2.1} ∧
      R 3 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.1 ≠ t.2.2} := by
  exact Iff.rfl

section PrivateHelpers

private lemma fin_val_one {m : ℕ} (hm : 4 ≤ m) : (1 : Fin (m + 1)).val = 1 :=
  Nat.mod_eq_of_lt (show 1 < m + 1 by omega)

private lemma fin_val_two {m : ℕ} (hm : 4 ≤ m) : (2 : Fin (m + 1)).val = 2 :=
  Nat.mod_eq_of_lt (show 2 < m + 1 by omega)

private lemma fin_val_three {m : ℕ} (hm : 4 ≤ m) : (3 : Fin (m + 1)).val = 3 :=
  Nat.mod_eq_of_lt (show 3 < m + 1 by omega)

private lemma natCard_subtype_eq_one {Ω : Type*} {p : Ω → Prop} (w₀ : Ω)
    (h : ∀ w, p w ↔ w = w₀) : Nat.card {w : Ω // p w} = 1 := by
  have heq : {w : Ω // p w} = {w : Ω // w = w₀} := by congr 1; ext w; exact h w
  rw [heq]
  let _ : Unique {w : Ω // w = w₀} := ⟨⟨⟨w₀, rfl⟩⟩, fun ⟨w, hw⟩ ↦ Subtype.ext hw⟩
  exact Nat.card_unique

private lemma natCard_subtype_eq_zero {Ω : Type*} {p : Ω → Prop}
    (h : ∀ w, ¬ p w) : Nat.card {w : Ω // p w} = 0 := by
  have hemp : IsEmpty {w : Ω // p w} := ⟨fun ⟨w, hw⟩ ↦ h w hw⟩
  exact Nat.card_of_isEmpty

private lemma natCard_subtype_congr_equiv {Ω Ω' : Type*} (e : Ω ≃ Ω')
    {p : Ω → Prop} {q : Ω' → Prop} (hpq : ∀ w, p w ↔ q (e w)) :
    Nat.card {w : Ω // p w} = Nat.card {w' : Ω' // q w'} :=
  Nat.card_congr
    { toFun := fun w ↦ ⟨e w.val, (hpq w.val).mp w.property⟩
      invFun := fun w' ↦ ⟨e.symm w'.val, (hpq (e.symm w'.val)).mpr (by simpa using w'.property)⟩
      left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.val)
      right_inv := fun w' ↦ Subtype.ext (e.apply_symm_apply w'.val) }

private lemma natCard_ne_single {Ω : Type*} [Finite Ω] (x : Ω) :
    Nat.card {w : Ω // w ≠ x} = Nat.card Ω - 1 := by
  classical
  let e : {w : Ω // w ≠ x} ⊕ PUnit ≃ Ω :=
    { toFun := fun u ↦ match u with | Sum.inl w => w.val | Sum.inr _ => x
      invFun := fun w ↦ if h : w = x then Sum.inr () else Sum.inl ⟨w, h⟩
      left_inv := fun u ↦ by rcases u with ⟨w, hw⟩ | ⟨⟩ <;> simp [*]
      right_inv := fun w ↦ by dsimp only; by_cases h : w = x <;> simp [h] }
  have hc := Nat.card_congr e; rw [Nat.card_sum, Nat.card_unique (α := PUnit)] at hc; omega

private lemma natCard_ne_pair {Ω : Type*} [Finite Ω] {x y : Ω} (hxy : x ≠ y) :
    Nat.card {w : Ω // w ≠ x ∧ w ≠ y} = Nat.card Ω - 2 := by
  classical
  let e : {w : Ω // w ≠ x ∧ w ≠ y} ⊕ Bool ≃ Ω :=
    { toFun := fun u ↦ match u with | Sum.inl w => w.val | Sum.inr false => x | Sum.inr true => y
      invFun := fun w ↦ if hx : w = x then Sum.inr false
        else if hy : w = y then Sum.inr true else Sum.inl ⟨w, hx, hy⟩
      left_inv := fun u ↦ by rcases u with ⟨w, hwx, hwy⟩ | (_ | _) <;> simp [*, hxy.symm]
      right_inv := fun w ↦ by dsimp only; split_ifs with hx hy <;> simp_all }
  have hc := Nat.card_congr e; have hbool : Nat.card Bool = 2 := by simp
  rw [Nat.card_sum, hbool] at hc; omega

private lemma exists_triple_ne_of_three_le_natCard {Ω : Type*} (h : 3 ≤ Nat.card Ω) :
    ∃ x y z : Ω, x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  have : Finite Ω := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨⟨x⟩, _⟩ := Nat.card_pos_iff.mp (by omega : 0 < Nat.card Ω)
  obtain ⟨⟨y, hyx⟩, _⟩ := Nat.card_pos_iff.mp (by rw [natCard_ne_single x]; omega)
  obtain ⟨⟨z, hzx, hzy⟩, _⟩ := Nat.card_pos_iff.mp (by rw [natCard_ne_pair hyx.symm]; omega)
  exact ⟨x, y, z, hyx.symm, hzy.symm, hzx.symm⟩

end PrivateHelpers

namespace IsTripleAssociationScheme
open AssociationScheme.Triple

section ProjectionsAndStructure
variable {Ω : Type*} {m : ℕ} {R : Fin (m + 1) → Set (Ω × Ω × Ω)}

/-- An association scheme on triples has at least $4$ nontrivial classes ($m \ge 4$). -/
lemma four_le (hR : IsTripleAssociationScheme R) : 4 ≤ m := hR.1

/-- The vertex set of an association scheme on triples has at least $3$ elements. -/
lemma three_le_card (hR : IsTripleAssociationScheme R) : 3 ≤ Nat.card Ω := hR.2.1

/-- The vertex set of an AST is finite (since `3 ≤ Nat.card Ω`). -/
lemma finite (hR : IsTripleAssociationScheme R) : Finite Ω :=
  Nat.finite_of_card_ne_zero (by have := hR.three_le_card; omega)

/-- The vertex set of an association scheme on triples contains three pairwise distinct elements. -/
lemma exists_triple_ne (hR : IsTripleAssociationScheme R) :
    ∃ x y z : Ω, x ≠ y ∧ y ≠ z ∧ x ≠ z := exists_triple_ne_of_three_le_natCard hR.three_le_card

/-- The vertex set of an association scheme on triples contains a pair of distinct elements. -/
lemma exists_pair_ne (hR : IsTripleAssociationScheme R) : ∃ x y : Ω, x ≠ y :=
  let ⟨x, y, _, hxy, _, _⟩ := hR.exists_triple_ne; ⟨x, y, hxy⟩

/-- The vertex set of an association scheme on triples is nonempty. -/
lemma nonempty_vertex (hR : IsTripleAssociationScheme R) : Nonempty Ω :=
  let ⟨x, _, _⟩ := hR.exists_pair_ne; ⟨x⟩

/-- The vertex set of an association scheme on triples is nontrivial. -/
lemma nontrivial_vertex (hR : IsTripleAssociationScheme R) : Nontrivial Ω :=
  let ⟨x, y, hxy⟩ := hR.exists_pair_ne; ⟨⟨x, y, hxy⟩⟩

/-- Every relation $R_i$ in an AST is nonempty. -/
lemma nonempty (hR : IsTripleAssociationScheme R) (i : Fin (m + 1)) : (R i).Nonempty := hR.2.2.1 i

/-- Every triple $(x, y, z) \in \Omega^3$ belongs to $R_i$ for a unique index $i$. -/
lemma existsUnique (hR : IsTripleAssociationScheme R) (x y z : Ω) : ∃! i, (x, y, z) ∈ R i :=
  hR.2.2.2.1 x y z

/-- Two relations of an AST containing the same triple must have equal indices. -/
lemma eq_of_mem_of_mem (hR : IsTripleAssociationScheme R) {i j : Fin (m + 1)} {x y z : Ω}
    (hi : (x, y, z) ∈ R i) (hj : (x, y, z) ∈ R j) : i = j :=
  (hR.existsUnique x y z).unique hi hj

/-- Every relation $R_i$ in an AST has a well-defined valency on pairs $x \ne y$. -/
lemma exists_valency (hR : IsTripleAssociationScheme R) (i : Fin (m + 1)) :
    ∃ n : ℕ, ∀ x y, x ≠ y → Nat.card {w : Ω // (x, y, w) ∈ R i} = n := hR.2.2.2.2.1 i

/-- Every quadruple $(i, j, k, \ell)$ in an AST has a well-defined intersection number on
$R_\ell$. -/
lemma exists_intersectionNumber (hR : IsTripleAssociationScheme R) (i j k l : Fin (m + 1)) :
    ∃ p : ℕ, ∀ x y z, (x, y, z) ∈ R l → Nat.card (commonSet R i j k x y z) = p :=
  hR.2.2.2.2.2.1 i j k l

/-- Every relation $R_i$ is mapped to some $R_j$ under coordinate permutation by
$\sigma \in S_3$. -/
lemma exists_permuteTriple (hR : IsTripleAssociationScheme R) (i : Fin (m + 1))
    (σ : Equiv.Perm (Fin 3)) : ∃ j, R j = permuteTriple σ '' R i := hR.2.2.2.2.2.2.1 i σ

/-- Explicit formula for the diagonal relation $R_0$. -/
lemma zero_eq (hR : IsTripleAssociationScheme R) :
    R 0 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.2.1 = t.2.2} := hR.2.2.2.2.2.2.2.1

/-- Explicit formula for the degenerate relation $R_1$. -/
lemma one_eq (hR : IsTripleAssociationScheme R) :
    R 1 = {t : Ω × Ω × Ω | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1} := hR.2.2.2.2.2.2.2.2.1

/-- Explicit formula for the degenerate relation $R_2$. -/
lemma two_eq (hR : IsTripleAssociationScheme R) :
    R 2 = {t : Ω × Ω × Ω | t.1 = t.2.2 ∧ t.1 ≠ t.2.1} := hR.2.2.2.2.2.2.2.2.2.1

/-- Explicit formula for the degenerate relation $R_3$. -/
lemma three_eq (hR : IsTripleAssociationScheme R) :
    R 3 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.1 ≠ t.2.2} := hR.2.2.2.2.2.2.2.2.2.2

lemma mem_zero_iff (hR : IsTripleAssociationScheme R) (x y z : Ω) :
    (x, y, z) ∈ R 0 ↔ x = y ∧ y = z := by rw [hR.zero_eq]; rfl

lemma mem_one_iff (hR : IsTripleAssociationScheme R) (x y z : Ω) :
    (x, y, z) ∈ R 1 ↔ y = z ∧ x ≠ y := by rw [hR.one_eq]; rfl

lemma mem_two_iff (hR : IsTripleAssociationScheme R) (x y z : Ω) :
    (x, y, z) ∈ R 2 ↔ x = z ∧ x ≠ y := by rw [hR.two_eq]; rfl

lemma mem_three_iff (hR : IsTripleAssociationScheme R) (x y z : Ω) :
    (x, y, z) ∈ R 3 ↔ x = y ∧ x ≠ z := by rw [hR.three_eq]; rfl

/-- Triples in a nontrivial relation $R_i$ ($i \ge 4$) have pairwise distinct coordinates. -/
lemma pairwise_ne_of_four_le (hR : IsTripleAssociationScheme R) {i : Fin (m + 1)} (hi : 4 ≤ i.val)
    {x y z : Ω} (hmem : (x, y, z) ∈ R i) : x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  have hm := hR.four_le
  have hne : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 :=
    ⟨fun h ↦ by subst h; simp at hi, fun h ↦ by subst h; rw [fin_val_one hm] at hi; omega,
     fun h ↦ by subst h; rw [fin_val_two hm] at hi; omega,
     fun h ↦ by subst h; rw [fin_val_three hm] at hi; omega⟩
  refine ⟨fun hxy ↦ ?_, fun hyz ↦ ?_, fun hxz ↦ ?_⟩
  · by_cases hyz : y = z
    · exact hne.1 (hR.eq_of_mem_of_mem hmem ((hR.mem_zero_iff x y z).mpr ⟨hxy, hyz⟩))
    · exact hne.2.2.2 (hR.eq_of_mem_of_mem hmem ((hR.mem_three_iff x y z).mpr ⟨hxy, hxy ▸ hyz⟩))
  · by_cases hxy : x = y
    · exact hne.1 (hR.eq_of_mem_of_mem hmem ((hR.mem_zero_iff x y z).mpr ⟨hxy, hyz⟩))
    · exact hne.2.1 (hR.eq_of_mem_of_mem hmem ((hR.mem_one_iff x y z).mpr ⟨hyz, hxy⟩))
  · by_cases hxy : x = y
    · exact hne.1 (hR.eq_of_mem_of_mem hmem ((hR.mem_zero_iff x y z).mpr ⟨hxy, hxy ▸ hxz⟩))
    · exact hne.2.2.1 (hR.eq_of_mem_of_mem hmem ((hR.mem_two_iff x y z).mpr ⟨hxz, hxy⟩))

/-- Any triple $(x, y, z) \in R_i$ with pairwise distinct coordinates has index $i \ge 4$. -/
lemma four_le_of_pairwise_ne (hR : IsTripleAssociationScheme R) {i : Fin (m + 1)} {x y z : Ω}
    (hmem : (x, y, z) ∈ R i) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) : 4 ≤ i.val := by
  have hm := hR.four_le; by_contra! hlt
  rcases i with ⟨ival, hival⟩; dsimp only at hlt
  have hcases : ival = 0 ∨ ival = 1 ∨ ival = 2 ∨ ival = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hxy ((hR.mem_zero_iff x y z).mp hmem).1
  · have hi : (⟨1, hival⟩ : Fin (m + 1)) = 1 := Fin.ext (fin_val_one hm).symm
    rw [hi, hR.mem_one_iff] at hmem; exact hyz hmem.1
  · have hi : (⟨2, hival⟩ : Fin (m + 1)) = 2 := Fin.ext (fin_val_two hm).symm
    rw [hi, hR.mem_two_iff] at hmem; exact hxz hmem.1
  · have hi : (⟨3, hival⟩ : Fin (m + 1)) = 3 := Fin.ext (fin_val_three hm).symm
    rw [hi, hR.mem_three_iff] at hmem; exact hxy hmem.1

/-- A triple $(x, y, z) \in R_i$ has pairwise distinct coordinates iff $i \ge 4$. -/
lemma four_le_iff_pairwise_ne (hR : IsTripleAssociationScheme R) {i : Fin (m + 1)} {x y z : Ω}
    (hmem : (x, y, z) ∈ R i) : 4 ≤ i.val ↔ x ≠ y ∧ y ≠ z ∧ x ≠ z :=
  ⟨fun hi ↦ hR.pairwise_ne_of_four_le hi hmem,
   fun ⟨hxy, hyz, hxz⟩ ↦ hR.four_le_of_pairwise_ne hmem hxy hyz hxz⟩

/-- Valency $n_i$ equals `Nat.card {w : Ω // (x, y, w) ∈ R i}` for any $x \ne y$. -/
lemma valency_eq_natCard (hR : IsTripleAssociationScheme R) (i : Fin (m + 1)) {x y : Ω}
    (hxy : x ≠ y) : valency R i = Nat.card {w : Ω // (x, y, w) ∈ R i} := by
  have hex : ∃ p : Ω × Ω, p.1 ≠ p.2 := let ⟨a, b, hab⟩ := hR.exists_pair_ne; ⟨(a, b), hab⟩
  obtain ⟨n, hn⟩ := hR.exists_valency i
  rw [valency_def]
  simp only [hex, ↓reduceDIte, hn hex.choose.1 hex.choose.2 hex.choose_spec, hn x y hxy]

/-- Intersection number $p_{ijk}^\ell$ equals `Nat.card (commonSet R i j k x y z)` for any
$(x, y, z) \in R_\ell$. -/
lemma intersectionNumber_eq_natCard (hR : IsTripleAssociationScheme R) (i j k l : Fin (m + 1))
    {x y z : Ω} (hmem : (x, y, z) ∈ R l) :
    intersectionNumber R i j k l = Nat.card (commonSet R i j k x y z) := by
  have hne : (R l).Nonempty := hR.nonempty l
  obtain ⟨p, hp⟩ := hR.exists_intersectionNumber i j k l
  rw [intersectionNumber_def]
  simp only [hne, ↓reduceDIte, hp hne.choose.1 hne.choose.2.1 hne.choose.2.2 hne.choose_spec,
    hp x y z hmem]

/-- The degenerate relation $R_0$ has valency $n_0 = 0$. -/
lemma valency_zero (hR : IsTripleAssociationScheme R) : valency R 0 = 0 := by
  obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne; rw [hR.valency_eq_natCard 0 hxy]
  exact natCard_subtype_eq_zero fun w hw ↦ hxy ((hR.mem_zero_iff x y w).mp hw).1

/-- The degenerate relation $R_1$ has valency $n_1 = 1$. -/
lemma valency_one (hR : IsTripleAssociationScheme R) : valency R 1 = 1 := by
  obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne; rw [hR.valency_eq_natCard 1 hxy]
  exact natCard_subtype_eq_one y fun w ↦ by
    rw [hR.mem_one_iff]; exact ⟨fun ⟨hyw, _⟩ ↦ hyw.symm, fun hw ↦ ⟨hw.symm, hxy⟩⟩

/-- The degenerate relation $R_2$ has valency $n_2 = 1$. -/
lemma valency_two (hR : IsTripleAssociationScheme R) : valency R 2 = 1 := by
  obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne; rw [hR.valency_eq_natCard 2 hxy]
  exact natCard_subtype_eq_one x fun w ↦ by
    rw [hR.mem_two_iff]; exact ⟨fun ⟨hxw, _⟩ ↦ hxw.symm, fun hw ↦ ⟨hw.symm, hxy⟩⟩

/-- The degenerate relation $R_3$ has valency $n_3 = 0$. -/
lemma valency_three (hR : IsTripleAssociationScheme R) : valency R 3 = 0 := by
  obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne; rw [hR.valency_eq_natCard 3 hxy]
  exact natCard_subtype_eq_zero fun w hw ↦ hxy ((hR.mem_three_iff x y w).mp hw).1

/-- Every nontrivial relation $R_i$ ($i \ge 4$) has positive valency $n_i > 0$. -/
lemma valency_pos_of_four_le (hR : IsTripleAssociationScheme R) {i : Fin (m + 1)}
    (hi : 4 ≤ i.val) : 0 < valency R i := by
  obtain ⟨⟨x, y, z⟩, hmem⟩ := hR.nonempty i
  rw [hR.valency_eq_natCard i (hR.pairwise_ne_of_four_le hi hmem).1]
  have : Finite Ω := hR.finite
  have hne : Nonempty {w : Ω // (x, y, w) ∈ R i} := ⟨⟨z, hmem⟩⟩; exact Nat.card_pos

/-- The sum of all valencies of an AST equals the vertex cardinality:
$\sum_{i=0}^m n_i = |\Omega|$. -/
lemma sum_valency (hR : IsTripleAssociationScheme R) :
    ∑ i : Fin (m + 1), valency R i = Nat.card Ω := by
  have : Finite Ω := hR.finite
  obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne
  let e : (i : Fin (m + 1)) × {w : Ω // (x, y, w) ∈ R i} ≃ Ω :=
    { toFun := fun p ↦ p.2.val
      invFun := fun w ↦ ⟨(hR.existsUnique x y w).choose, ⟨w, (hR.existsUnique x y w).choose_spec.1⟩⟩
      left_inv := fun ⟨i, ⟨w, hw⟩⟩ ↦ by
        have hi : (hR.existsUnique x y w).choose = i :=
          ((hR.existsUnique x y w).choose_spec.2 i hw).symm
        subst hi; rfl
      right_inv := fun _ ↦ rfl }
  have hsig : Nat.card ((i : Fin (m + 1)) × {w : Ω // (x, y, w) ∈ R i}) =
      ∑ i : Fin (m + 1), Nat.card {w : Ω // (x, y, w) ∈ R i} := Nat.card_sigma
  rw [← Nat.card_congr e, hsig]
  exact Finset.sum_congr rfl fun i _ ↦ hR.valency_eq_natCard i hxy

/-- Elementary intersection number identity $p_{000}^0 = 1$. -/
lemma intersectionNumber_zero_zero_zero_zero (hR : IsTripleAssociationScheme R) :
    intersectionNumber R 0 0 0 0 = 1 := by
  obtain ⟨x⟩ := hR.nonempty_vertex
  rw [hR.intersectionNumber_eq_natCard 0 0 0 0 ((hR.mem_zero_iff x x x).mpr ⟨rfl, rfl⟩)]
  refine natCard_subtype_eq_one x fun w ↦ ?_
  simp only [mem_commonSet_iff, hR.mem_zero_iff]
  exact ⟨fun ⟨⟨hwx, _⟩, _, _⟩ ↦ hwx, by rintro rfl; simp⟩

/-- Elementary intersection number identity $p_{123}^0 = |\Omega| - 1$. -/
lemma intersectionNumber_one_two_three_zero (hR : IsTripleAssociationScheme R) :
    intersectionNumber R 1 2 3 0 = Nat.card Ω - 1 := by
  have : Finite Ω := hR.finite
  obtain ⟨x⟩ := hR.nonempty_vertex
  rw [hR.intersectionNumber_eq_natCard 1 2 3 0 ((hR.mem_zero_iff x x x).mpr ⟨rfl, rfl⟩),
    ← natCard_ne_single x]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
  simp only [mem_commonSet_iff, hR.mem_one_iff, hR.mem_two_iff, hR.mem_three_iff]
  exact ⟨fun ⟨⟨_, hwx⟩, _, _⟩ ↦ hwx,
    fun hwx ↦ ⟨⟨trivial, hwx⟩, ⟨trivial, hwx.symm⟩, ⟨trivial, hwx.symm⟩⟩⟩

/-- Elementary intersection number identity $p_{011}^1 = 1$. -/
lemma intersectionNumber_zero_one_one_one (hR : IsTripleAssociationScheme R) :
    intersectionNumber R 0 1 1 1 = 1 := by
  obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne
  rw [hR.intersectionNumber_eq_natCard 0 1 1 1 ((hR.mem_one_iff x y y).mpr ⟨rfl, hxy⟩)]
  refine natCard_subtype_eq_one y fun w ↦ ?_
  simp only [mem_commonSet_iff, hR.mem_zero_iff, hR.mem_one_iff]
  exact ⟨fun ⟨⟨hwy, _⟩, _, _⟩ ↦ hwy, by rintro rfl; simp [hxy]⟩

/-- Elementary intersection number identity $p_{202}^2 = 1$. -/
lemma intersectionNumber_two_zero_two_two (hR : IsTripleAssociationScheme R) :
    intersectionNumber R 2 0 2 2 = 1 := by
  obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne
  rw [hR.intersectionNumber_eq_natCard 2 0 2 2 ((hR.mem_two_iff x y x).mpr ⟨rfl, hxy⟩)]
  refine natCard_subtype_eq_one x fun w ↦ ?_
  simp only [mem_commonSet_iff, hR.mem_zero_iff, hR.mem_two_iff]
  exact ⟨fun ⟨_, ⟨hxw, _⟩, _⟩ ↦ hxw.symm, by rintro rfl; simp [hxy]⟩

/-- Elementary intersection number identity $p_{330}^3 = 1$. -/
lemma intersectionNumber_three_three_zero_three (hR : IsTripleAssociationScheme R) :
    intersectionNumber R 3 3 0 3 = 1 := by
  obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne
  rw [hR.intersectionNumber_eq_natCard 3 3 0 3 ((hR.mem_three_iff x x y).mpr ⟨rfl, hxy⟩)]
  refine natCard_subtype_eq_one x fun w ↦ ?_
  simp only [mem_commonSet_iff, hR.mem_zero_iff, hR.mem_three_iff]
  exact ⟨fun ⟨_, _, ⟨_, hxw⟩⟩ ↦ hxw.symm, by rintro rfl; simp [hxy]⟩

/-- Elementary intersection number identity $p_{132}^1 = 1$. -/
lemma intersectionNumber_one_three_two_one (hR : IsTripleAssociationScheme R) :
    intersectionNumber R 1 3 2 1 = 1 := by
  obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne
  rw [hR.intersectionNumber_eq_natCard 1 3 2 1 ((hR.mem_one_iff x y y).mpr ⟨rfl, hxy⟩)]
  refine natCard_subtype_eq_one x fun w ↦ ?_
  simp only [mem_commonSet_iff, hR.mem_one_iff, hR.mem_two_iff, hR.mem_three_iff]
  exact ⟨fun ⟨_, ⟨hxw, _⟩, _⟩ ↦ hxw.symm, by rintro rfl; simp [hxy]⟩

/-- Elementary intersection number identity $p_{321}^2 = 1$. -/
lemma intersectionNumber_three_two_one_two (hR : IsTripleAssociationScheme R) :
    intersectionNumber R 3 2 1 2 = 1 := by
  obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne
  rw [hR.intersectionNumber_eq_natCard 3 2 1 2 ((hR.mem_two_iff x y x).mpr ⟨rfl, hxy⟩)]
  refine natCard_subtype_eq_one y fun w ↦ ?_
  simp only [mem_commonSet_iff, hR.mem_one_iff, hR.mem_two_iff, hR.mem_three_iff]
  exact ⟨fun ⟨⟨hwy, _⟩, _, _⟩ ↦ hwy, by rintro rfl; simp [hxy, hxy.symm]⟩

/-- Elementary intersection number identity $p_{213}^3 = 1$. -/
lemma intersectionNumber_two_one_three_three (hR : IsTripleAssociationScheme R) :
    intersectionNumber R 2 1 3 3 = 1 := by
  obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne
  rw [hR.intersectionNumber_eq_natCard 2 1 3 3 ((hR.mem_three_iff x x y).mpr ⟨rfl, hxy⟩)]
  refine natCard_subtype_eq_one y fun w ↦ ?_
  simp only [mem_commonSet_iff, hR.mem_one_iff, hR.mem_two_iff, hR.mem_three_iff]
  exact ⟨fun ⟨⟨hwy, _⟩, _, _⟩ ↦ hwy, by rintro rfl; simp [hxy, hxy.symm]⟩

/-- Vanishing $p_{ijk}^\ell = 0$ for all $i, j, k \ge 4$ and $\ell < 4$. -/
lemma intersectionNumber_lt_four_of_four_le (hR : IsTripleAssociationScheme R)
    {i j k l : Fin (m + 1)} (hi : 4 ≤ i.val) (hj : 4 ≤ j.val) (hk : 4 ≤ k.val) (hl : l.val < 4) :
    intersectionNumber R i j k l = 0 := by
  have hm := hR.four_le; obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne
  rcases l with ⟨lval, hlval⟩; dsimp only at hl
  have hcases : lval = 0 ∨ lval = 1 ∨ lval = 2 ∨ lval = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have h0 : (⟨0, hlval⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0, hR.intersectionNumber_eq_natCard i j k 0 ((hR.mem_zero_iff x x x).mpr ⟨rfl, rfl⟩)]
    exact natCard_subtype_eq_zero fun w hw ↦ (hR.pairwise_ne_of_four_le hi hw.1).2.1 rfl
  · have h1 : (⟨1, hlval⟩ : Fin (m + 1)) = 1 := Fin.ext (fin_val_one hm).symm
    rw [h1, hR.intersectionNumber_eq_natCard i j k 1 ((hR.mem_one_iff x y y).mpr ⟨rfl, hxy⟩)]
    exact natCard_subtype_eq_zero fun w hw ↦ (hR.pairwise_ne_of_four_le hi hw.1).2.1 rfl
  · have h2 : (⟨2, hlval⟩ : Fin (m + 1)) = 2 := Fin.ext (fin_val_two hm).symm
    rw [h2, hR.intersectionNumber_eq_natCard i j k 2 ((hR.mem_two_iff x y x).mpr ⟨rfl, hxy⟩)]
    exact natCard_subtype_eq_zero fun w hw ↦ (hR.pairwise_ne_of_four_le hj hw.2.1).2.2 rfl
  · have h3 : (⟨3, hlval⟩ : Fin (m + 1)) = 3 := Fin.ext (fin_val_three hm).symm
    rw [h3, hR.intersectionNumber_eq_natCard i j k 3 ((hR.mem_three_iff x x y).mpr ⟨rfl, hxy⟩)]
    exact natCard_subtype_eq_zero fun w hw ↦ (hR.pairwise_ne_of_four_le hk hw.2.2).1 rfl

/-- Elementary intersection number identity $p_{3 \ell 1}^\ell = 1$ for $\ell \ge 4$. -/
lemma intersectionNumber_three_self_one (hR : IsTripleAssociationScheme R)
    {l : Fin (m + 1)} (hl : 4 ≤ l.val) : intersectionNumber R 3 l 1 l = 1 := by
  obtain ⟨⟨x, y, z⟩, hmem⟩ := hR.nonempty l
  obtain ⟨hxy, hyz, _⟩ := hR.pairwise_ne_of_four_le hl hmem
  rw [hR.intersectionNumber_eq_natCard 3 l 1 l hmem]; refine natCard_subtype_eq_one y fun w ↦ ?_
  simp only [mem_commonSet_iff, hR.mem_three_iff, hR.mem_one_iff]
  exact ⟨fun ⟨⟨hwy, _⟩, _, _⟩ ↦ hwy, by rintro rfl; exact ⟨⟨rfl, hyz⟩, hmem, ⟨rfl, hxy⟩⟩⟩

/-- Elementary intersection number identity $p_{\ell 3 2}^\ell = 1$ for $\ell \ge 4$. -/
lemma intersectionNumber_self_three_two (hR : IsTripleAssociationScheme R)
    {l : Fin (m + 1)} (hl : 4 ≤ l.val) : intersectionNumber R l 3 2 l = 1 := by
  obtain ⟨⟨x, y, z⟩, hmem⟩ := hR.nonempty l
  obtain ⟨hxy, _, hxz⟩ := hR.pairwise_ne_of_four_le hl hmem
  rw [hR.intersectionNumber_eq_natCard l 3 2 l hmem]; refine natCard_subtype_eq_one x fun w ↦ ?_
  simp only [mem_commonSet_iff, hR.mem_three_iff, hR.mem_two_iff]
  exact ⟨fun ⟨_, ⟨hxw, _⟩, _⟩ ↦ hxw.symm, by rintro rfl; exact ⟨hmem, ⟨rfl, hxz⟩, ⟨rfl, hxy⟩⟩⟩

/-- Elementary intersection number identity $p_{2 1 \ell}^\ell = 1$ for $\ell \ge 4$. -/
lemma intersectionNumber_two_one_self (hR : IsTripleAssociationScheme R)
    {l : Fin (m + 1)} (hl : 4 ≤ l.val) : intersectionNumber R 2 1 l l = 1 := by
  obtain ⟨⟨x, y, z⟩, hmem⟩ := hR.nonempty l
  obtain ⟨_, hyz, hxz⟩ := hR.pairwise_ne_of_four_le hl hmem
  rw [hR.intersectionNumber_eq_natCard 2 1 l l hmem]; refine natCard_subtype_eq_one z fun w ↦ ?_
  simp only [mem_commonSet_iff, hR.mem_two_iff, hR.mem_one_iff]
  exact ⟨fun ⟨⟨hwz, _⟩, _, _⟩ ↦ hwz, by rintro rfl; exact ⟨⟨rfl, hyz.symm⟩, ⟨rfl, hxz⟩, hmem⟩⟩

/-- Reindexing invariance of `IsTripleAssociationScheme` along an index permutation fixing
`0, 1, 2, 3`. -/
theorem reindex (hR : IsTripleAssociationScheme R) (e : Equiv.Perm (Fin (m + 1)))
    (h0 : e 0 = 0) (h1 : e 1 = 1) (h2 : e 2 = 2) (h3 : e 3 = 3) :
    IsTripleAssociationScheme (R ∘ e) := by
  refine ⟨hR.four_le, hR.three_le_card, fun i ↦ hR.nonempty (e i), fun x y z ↦ ?_,
    fun i ↦ hR.exists_valency (e i),
    fun i j k l ↦ hR.exists_intersectionNumber (e i) (e j) (e k) (e l),
    fun i σ ↦ ?_, by simp [Function.comp_apply, h0, hR.zero_eq],
    by simp [Function.comp_apply, h1, hR.one_eq], by simp [Function.comp_apply, h2, hR.two_eq],
    by simp [Function.comp_apply, h3, hR.three_eq]⟩
  · obtain ⟨i₀, hi₀, huniq⟩ := hR.existsUnique x y z
    exact ⟨e.symm i₀, by simpa using hi₀, fun j hj ↦ e.injective (by simpa using huniq (e j) hj)⟩
  · obtain ⟨j, hj⟩ := hR.exists_permuteTriple (e i) σ
    exact ⟨e.symm j, by simpa [Function.comp_apply] using hj⟩

end ProjectionsAndStructure

section FintypeCardFormulas
open AssociationScheme.Triple

/-- Filter-cardinality formula for the valency $n_i$ over a `Fintype` vertex set. -/
lemma valency_eq_card_filter {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    (i : Fin (m + 1)) {x y : Ω} (hxy : x ≠ y)
    [DecidablePred fun w : Ω ↦ (x, y, w) ∈ R i] :
    valency R i = (Finset.univ.filter fun w : Ω ↦ (x, y, w) ∈ R i).card := by
  rw [hR.valency_eq_natCard i hxy]; exact Nat.subtype_card _ fun w ↦ by simp

/-- Filter-cardinality formula for the intersection number $p_{ijk}^\ell$ over a `Fintype` vertex
set. -/
lemma intersectionNumber_eq_card_filter {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    (i j k l : Fin (m + 1)) {x y z : Ω} (hmem : (x, y, z) ∈ R l)
    [DecidablePred fun w : Ω ↦ (w, y, z) ∈ R i ∧ (x, w, z) ∈ R j ∧ (x, y, w) ∈ R k] :
    intersectionNumber R i j k l =
      (Finset.univ.filter fun w : Ω ↦
        (w, y, z) ∈ R i ∧ (x, w, z) ∈ R j ∧ (x, y, w) ∈ R k).card := by
  rw [hR.intersectionNumber_eq_natCard i j k l hmem]; exact Nat.subtype_card _ fun w ↦ by simp

/-- Valency sum formula $\sum_{i=0}^m n_i = |\Omega|$ expressed via `Fintype.card`. -/
lemma sum_valency_eq_fintype_card {Ω : Type*} [Fintype Ω] {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R) :
    ∑ i : Fin (m + 1), valency R i = Fintype.card Ω :=
  hR.sum_valency.trans Nat.card_eq_fintype_card

end FintypeCardFormulas

end IsTripleAssociationScheme

section ReindexAndTransport

/-- Valency under index reindexing `R ∘ e`. -/
lemma valency_reindex {Ω : Type*} {m : ℕ} (R : Fin (m + 1) → Set (Ω × Ω × Ω))
    (e : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    valency (R ∘ e) i = valency R (e i) := by rfl

/-- Intersection number under index reindexing `R ∘ e`. -/
lemma intersectionNumber_reindex {Ω : Type*} {m : ℕ}
    (R : Fin (m + 1) → Set (Ω × Ω × Ω)) (e : Equiv.Perm (Fin (m + 1))) (i j k l : Fin (m + 1)) :
    intersectionNumber (R ∘ e) i j k l = intersectionNumber R (e i) (e j) (e k) (e l) := by rfl

/-- Coordinatewise application of a vertex map `f : Ω → Ω'` to a triple in `Ω × Ω × Ω`. -/
def mapTriple {Ω Ω' : Type*} (f : Ω → Ω') (t : Ω × Ω × Ω) : Ω' × Ω' × Ω' :=
  (f t.1, f t.2.1, f t.2.2)

lemma mapTriple_def {Ω Ω' : Type*} (f : Ω → Ω') (t : Ω × Ω × Ω) :
    mapTriple f t = (f t.1, f t.2.1, f t.2.2) := by rfl

@[simp] lemma mapTriple_apply {Ω Ω' : Type*} (f : Ω → Ω') (x y z : Ω) :
    mapTriple f (x, y, z) = (f x, f y, f z) := by rfl

@[simp] lemma mapTriple_id {Ω : Type*} (t : Ω × Ω × Ω) : mapTriple id t = t := by
  rcases t with ⟨x, y, z⟩; rfl

@[simp] lemma mapTriple_symm_apply {Ω Ω' : Type*} (e : Ω ≃ Ω') (t : Ω × Ω × Ω) :
    mapTriple e.symm (mapTriple e t) = t := by rcases t with ⟨x, y, z⟩; simp

@[simp] lemma mapTriple_apply_symm {Ω Ω' : Type*} (e : Ω ≃ Ω') (t : Ω' × Ω' × Ω') :
    mapTriple e (mapTriple e.symm t) = t := by rcases t with ⟨x, y, z⟩; simp

private lemma tripleAt_mapTriple {Ω Ω' : Type*} (f : Ω → Ω') (t : Ω × Ω × Ω) (k : Fin 3) :
    tripleAt (mapTriple f t) k = f (tripleAt t k) := by fin_cases k <;> rfl

@[simp] lemma mapTriple_permuteTriple {Ω Ω' : Type*} (f : Ω → Ω') (σ : Equiv.Perm (Fin 3))
    (t : Ω × Ω × Ω) : mapTriple f (permuteTriple σ t) = permuteTriple σ (mapTriple f t) := by
  apply tripleAt_injective; ext k; simp [tripleAt_mapTriple]

/-- Transport of a ternary relation family along a vertex bijection `e : Ω ≃ Ω'`. -/
def transportRel {Ω Ω' ι : Type*} (e : Ω ≃ Ω') (R : ι → Set (Ω × Ω × Ω))
    (i : ι) : Set (Ω' × Ω' × Ω') := mapTriple e.symm ⁻¹' R i

lemma transportRel_def {Ω Ω' ι : Type*} (e : Ω ≃ Ω') (R : ι → Set (Ω × Ω × Ω)) (i : ι) :
    transportRel e R i = mapTriple e.symm ⁻¹' R i := by rfl

@[simp, grind =] lemma mem_transportRel_iff {Ω Ω' ι : Type*} (e : Ω ≃ Ω')
    (R : ι → Set (Ω × Ω × Ω)) (i : ι) (x y z : Ω') :
    (x, y, z) ∈ transportRel e R i ↔ (e.symm x, e.symm y, e.symm z) ∈ R i := by exact Iff.rfl

@[simp] lemma transportRel_symm_transportRel {Ω Ω' ι : Type*} (e : Ω ≃ Ω')
    (R : ι → Set (Ω × Ω × Ω)) : transportRel e.symm (transportRel e R) = R := by
  ext i ⟨x, y, z⟩; simp

/-- Transport of an AST along a vertex bijection `e : Ω ≃ Ω'` is an AST. -/
theorem IsTripleAssociationScheme.of_equiv {Ω Ω' : Type*}
    {m : ℕ} {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R)
    (e : Ω ≃ Ω') : IsTripleAssociationScheme (transportRel e R) := by
  refine ⟨hR.four_le, by rw [← Nat.card_congr e]; exact hR.three_le_card,
    fun i ↦ let ⟨⟨x, y, z⟩, hmem⟩ := hR.nonempty i; ⟨(e x, e y, e z), by simpa using hmem⟩,
    fun x y z ↦ ?_, fun i ↦ ?_, fun i j k l ↦ ?_, fun i σ ↦ ?_,
    Set.ext fun ⟨x, y, z⟩ ↦ by simp [hR.zero_eq, e.symm.injective.eq_iff],
    Set.ext fun ⟨x, y, z⟩ ↦ by simp [hR.one_eq, e.symm.injective.eq_iff],
    Set.ext fun ⟨x, y, z⟩ ↦ by simp [hR.two_eq, e.symm.injective.eq_iff],
    Set.ext fun ⟨x, y, z⟩ ↦ by simp [hR.three_eq, e.symm.injective.eq_iff]⟩
  · obtain ⟨i₀, hi₀, huniq⟩ := hR.existsUnique (e.symm x) (e.symm y) (e.symm z)
    exact ⟨i₀, hi₀, fun j hj ↦ huniq j hj⟩
  · refine ⟨valency R i, fun x y hxy ↦ ?_⟩
    rw [hR.valency_eq_natCard i (e.symm.injective.ne hxy)]
    exact (natCard_subtype_congr_equiv e fun w ↦ by simp).symm
  · refine ⟨intersectionNumber R i j k l, fun x y z hxyz ↦ ?_⟩
    rw [hR.intersectionNumber_eq_natCard i j k l hxyz]
    exact (natCard_subtype_congr_equiv e fun w ↦ by simp).symm
  · obtain ⟨j, hj⟩ := hR.exists_permuteTriple i σ
    refine ⟨j, Set.ext fun t ↦ ?_⟩
    simp only [transportRel, Set.mem_preimage, mem_image_permuteTriple, hj,
      ← mapTriple_permuteTriple]

/-- Vertex-type equivalence invariance of `IsTripleAssociationScheme`. -/
theorem equiv_congr {Ω Ω' : Type*} {m : ℕ}
    (e : Ω ≃ Ω') (R : Fin (m + 1) → Set (Ω × Ω × Ω)) :
    IsTripleAssociationScheme (transportRel e R) ↔ IsTripleAssociationScheme R :=
  ⟨fun hR ↦ by simpa using hR.of_equiv e.symm, fun hR ↦ hR.of_equiv e⟩

/-- Valency is invariant under vertex equivalence transport of an AST. -/
lemma valency_transportRel {Ω Ω' : Type*} {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R) (e : Ω ≃ Ω')
    (i : Fin (m + 1)) : valency (transportRel e R) i = valency R i := by
  obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne
  rw [(hR.of_equiv e).valency_eq_natCard i (e.injective.ne hxy), hR.valency_eq_natCard i hxy]
  exact (natCard_subtype_congr_equiv e fun w ↦ by simp).symm

/-- Intersection number is invariant under vertex equivalence transport of an AST. -/
lemma intersectionNumber_transportRel {Ω Ω' : Type*} {m : ℕ}
    {R : Fin (m + 1) → Set (Ω × Ω × Ω)} (hR : IsTripleAssociationScheme R) (e : Ω ≃ Ω')
    (i j k l : Fin (m + 1)) :
    intersectionNumber (transportRel e R) i j k l = intersectionNumber R i j k l := by
  obtain ⟨⟨x, y, z⟩, hxyz⟩ := hR.nonempty l
  have hxyz' : (e x, e y, e z) ∈ transportRel e R l := by simpa using hxyz
  rw [(hR.of_equiv e).intersectionNumber_eq_natCard i j k l hxyz',
    hR.intersectionNumber_eq_natCard i j k l hxyz]
  exact (natCard_subtype_congr_equiv e fun w ↦ by simp).symm

end ReindexAndTransport

section Witnesses

/-- The $5$-relation ($m = 4$) trivial AST on $\Omega$, with $R_4$ consisting of all triples of
pairwise distinct elements. -/
def trivialSchemeRel (Ω : Type*) : Fin 5 → Set (Ω × Ω × Ω)
  | 0 => {t | t.1 = t.2.1 ∧ t.2.1 = t.2.2}
  | 1 => {t | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1}
  | 2 => {t | t.1 = t.2.2 ∧ t.1 ≠ t.2.1}
  | 3 => {t | t.1 = t.2.1 ∧ t.1 ≠ t.2.2}
  | 4 => {t | t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}

lemma trivialSchemeRel_def (Ω : Type*) (i : Fin 5) :
    trivialSchemeRel Ω i = match i with
      | 0 => {t | t.1 = t.2.1 ∧ t.2.1 = t.2.2}
      | 1 => {t | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1}
      | 2 => {t | t.1 = t.2.2 ∧ t.1 ≠ t.2.1}
      | 3 => {t | t.1 = t.2.1 ∧ t.1 ≠ t.2.2}
      | 4 => {t | t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2} := by fin_cases i <;> rfl

@[simp] lemma trivialSchemeRel_zero (Ω : Type*) :
    trivialSchemeRel Ω 0 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.2.1 = t.2.2} := by rfl

@[simp] lemma trivialSchemeRel_one (Ω : Type*) :
    trivialSchemeRel Ω 1 = {t : Ω × Ω × Ω | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1} := by rfl

@[simp] lemma trivialSchemeRel_two (Ω : Type*) :
    trivialSchemeRel Ω 2 = {t : Ω × Ω × Ω | t.1 = t.2.2 ∧ t.1 ≠ t.2.1} := by rfl

@[simp] lemma trivialSchemeRel_three (Ω : Type*) :
    trivialSchemeRel Ω 3 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.1 ≠ t.2.2} := by rfl

@[simp] lemma trivialSchemeRel_four (Ω : Type*) :
    trivialSchemeRel Ω 4 = {t : Ω × Ω × Ω | t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2} := by rfl

private def trivialClass {Ω : Type*} [DecidableEq Ω] (x y z : Ω) : Fin 5 :=
  if x = y then (if y = z then 0 else 3)
  else if y = z then 1
  else if x = z then 2
  else 4

private lemma exists_equiv_triple_of_eq_patterns {Ω : Type*} {x y z x' y' z' : Ω}
    (hxy : x = y ↔ x' = y') (hyz : y = z ↔ y' = z') (hxz : x = z ↔ x' = z') :
    ∃ e : Ω ≃ Ω, e x = x' ∧ e y = y' ∧ e z = z' := by
  classical
  let e₁ : Ω ≃ Ω := Equiv.swap x x'
  have hx₁ : e₁ x = x' := Equiv.swap_apply_left x x'
  let y₁ := e₁ y; let z₁ := e₁ z
  have hxy₁ : x' = y₁ ↔ x' = y' := Iff.trans (by rw [← hx₁]; exact e₁.injective.eq_iff) hxy
  have hyz₁ : y₁ = z₁ ↔ y' = z' := Iff.trans e₁.injective.eq_iff hyz
  have hxz₁ : x' = z₁ ↔ x' = z' := Iff.trans (by rw [← hx₁]; exact e₁.injective.eq_iff) hxz
  let e₂ : Ω ≃ Ω := if y₁ = y' then Equiv.refl Ω else Equiv.swap y₁ y'
  have hx₂ : e₂ x' = x' := by
    by_cases hy : y₁ = y'
    · simp only [e₂, hy, ↓reduceIte, Equiv.refl_apply]
    · simp only [e₂, hy, ↓reduceIte]
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hy (h.symm.trans (hxy₁.mp h)))
        (fun h ↦ hy ((hxy₁.mpr h).symm.trans h))
  have hy₂ : e₂ y₁ = y' := by by_cases hy : y₁ = y' <;> simp [e₂, hy]
  let z₂ := e₂ z₁
  have hxz₂ : x' = z₂ ↔ x' = z' := by
    have hstep : x' = z₂ ↔ x' = z₁ := by
      simpa [hx₂, z₂] using (e₂.injective.eq_iff (a := x') (b := z₁))
    exact hstep.trans hxz₁
  have hyz₂ : y' = z₂ ↔ y' = z' := by
    have hstep : y' = z₂ ↔ y₁ = z₁ := by
      simpa [hy₂, z₂] using (e₂.injective.eq_iff (a := y₁) (b := z₁))
    exact hstep.trans hyz₁
  let e₃ : Ω ≃ Ω := if z₂ = z' then Equiv.refl Ω else Equiv.swap z₂ z'
  have hx₃ : e₃ x' = x' := by
    by_cases hz : z₂ = z'
    · simp only [e₃, hz, ↓reduceIte, Equiv.refl_apply]
    · simp only [e₃, hz, ↓reduceIte]
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hz (h.symm.trans (hxz₂.mp h)))
        (fun h ↦ hz ((hxz₂.mpr h).symm.trans h))
  have hy₃ : e₃ y' = y' := by
    by_cases hz : z₂ = z'
    · simp only [e₃, hz, ↓reduceIte, Equiv.refl_apply]
    · simp only [e₃, hz, ↓reduceIte]
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hz (h.symm.trans (hyz₂.mp h)))
        (fun h ↦ hz ((hyz₂.mpr h).symm.trans h))
  have hz₃ : e₃ z₂ = z' := by by_cases hz : z₂ = z' <;> simp [e₃, hz]
  exact ⟨(e₁.trans e₂).trans e₃,
    by simp [hx₁, hx₂, hx₃], by simp [y₁, hy₂, hy₃], by simp [z₂, z₁, hz₃]⟩

private def degOfPos : Fin 3 → Fin 5 := ![1, 2, 3]

private lemma mem_trivialSchemeRel_degOfPos {Ω : Type*} (r : Fin 3) (t : Ω × Ω × Ω) :
    t ∈ trivialSchemeRel Ω (degOfPos r) ↔
      (∀ u v : Fin 3, u ≠ r → v ≠ r → tripleAt t u = tripleAt t v) ∧
      (∀ u : Fin 3, u ≠ r → tripleAt t u ≠ tripleAt t r) := by
  fin_cases r <;> rcases t with ⟨x, y, z⟩ <;> constructor
  · rintro ⟨hyz, hxy⟩; dsimp only at hyz hxy; subst z
    exact ⟨fun u v hu hv ↦ by fin_cases u <;> fin_cases v <;> simp_all,
      fun u hu ↦ by fin_cases u <;> simp_all [Ne.symm hxy]⟩
  · rintro ⟨heq, hne⟩; exact ⟨heq 1 2 (by decide) (by decide), (hne 1 (by decide)).symm⟩
  · rintro ⟨hxz, hxy⟩
    exact ⟨fun u v hu hv ↦ by fin_cases u <;> fin_cases v <;> simp_all,
      fun u hu ↦ by fin_cases u <;> simp_all⟩
  · rintro ⟨heq, hne⟩; exact ⟨heq 0 2 (by decide) (by decide), hne 0 (by decide)⟩
  · rintro ⟨hxy, hxz⟩
    exact ⟨fun u v hu hv ↦ by fin_cases u <;> fin_cases v <;> simp_all,
      fun u hu ↦ by fin_cases u <;> simp_all⟩
  · rintro ⟨heq, hne⟩; exact ⟨heq 0 1 (by decide) (by decide), hne 0 (by decide)⟩

private lemma permuteTriple_image_zero {Ω : Type*} (σ : Equiv.Perm (Fin 3)) :
    permuteTriple σ '' {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.2.1 = t.2.2} =
      {t | t.1 = t.2.1 ∧ t.2.1 = t.2.2} := by
  ext t; rw [mem_image_permuteTriple]
  have hiff : ∀ s : Ω × Ω × Ω,
      (s.1 = s.2.1 ∧ s.2.1 = s.2.2) ↔ ∀ u v : Fin 3, tripleAt s u = tripleAt s v :=
    fun ⟨a, b, c⟩ ↦ ⟨fun ⟨h1, h2⟩ u v ↦ by fin_cases u <;> fin_cases v <;> simp_all,
      fun h ↦ ⟨h 0 1, h 1 2⟩⟩
  simp only [Set.mem_ofPred_eq, hiff, tripleAt_permuteTriple]
  exact ⟨fun h u v ↦ by
      obtain ⟨a, ha⟩ := σ⁻¹.bijective.2 u
      obtain ⟨b, hb⟩ := σ⁻¹.bijective.2 v
      rw [← ha, ← hb]; exact h a b,
    fun h u v ↦ h _ _⟩

private lemma permuteTriple_image_degOfPos {Ω : Type*} (σ : Equiv.Perm (Fin 3)) (r : Fin 3) :
    permuteTriple σ '' trivialSchemeRel Ω (degOfPos r) =
      trivialSchemeRel Ω (degOfPos (σ⁻¹ r)) := by
  ext t
  rw [mem_image_permuteTriple, mem_trivialSchemeRel_degOfPos, mem_trivialSchemeRel_degOfPos]
  simp only [tripleAt_permuteTriple]
  exact ⟨fun ⟨heq, hne⟩ ↦ ⟨fun u v hu hv ↦ by
      simpa using heq (σ u) (σ v) (fun h ↦ hu (by simpa using σ⁻¹.congr_arg h))
        (fun h ↦ hv (by simpa using σ⁻¹.congr_arg h)),
      fun u hu ↦ by simpa using hne (σ u) (fun h ↦ hu (by simpa using σ⁻¹.congr_arg h))⟩,
    fun ⟨heq, hne⟩ ↦ ⟨fun u v hu hv ↦
      heq (σ⁻¹ u) (σ⁻¹ v) (fun h ↦ hu (by simpa using σ.congr_arg h))
        (fun h ↦ hv (by simpa using σ.congr_arg h)),
      fun u hu ↦ hne (σ⁻¹ u) (fun h ↦ hu (by simpa using σ.congr_arg h))⟩⟩

private lemma permuteTriple_image_distinct {Ω : Type*} (σ : Equiv.Perm (Fin 3)) :
    permuteTriple σ '' {t : Ω × Ω × Ω | t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2} =
      {t | t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2} := by
  ext t; rw [mem_image_permuteTriple]
  have hiff : ∀ s : Ω × Ω × Ω,
      (s.1 ≠ s.2.1 ∧ s.2.1 ≠ s.2.2 ∧ s.1 ≠ s.2.2) ↔ Function.Injective (tripleAt s) :=
    fun ⟨a, b, c⟩ ↦ ⟨fun ⟨h1, h2, h3⟩ u v huv ↦ by fin_cases u <;> fin_cases v <;> simp_all,
      fun h ↦ ⟨fun e ↦ absurd (@h 0 1 e) (by decide),
        fun e ↦ absurd (@h 1 2 e) (by decide), fun e ↦ absurd (@h 0 2 e) (by decide)⟩⟩
  simp only [Set.mem_ofPred_eq, hiff]
  have hcomp : tripleAt (permuteTriple σ⁻¹ t) = fun k ↦ tripleAt t (σ⁻¹ k) :=
    funext fun k ↦ tripleAt_permuteTriple σ⁻¹ t k
  rw [hcomp]
  exact ⟨fun h u v huv ↦ σ.bijective.1 (@h (σ u) (σ v) (by simpa using huv)),
    fun h u v huv ↦ σ⁻¹.bijective.1 (h huv)⟩

private lemma trivialSchemeRel_nonempty {Ω : Type*} (hΩ : 3 ≤ Nat.card Ω) (i : Fin 5) :
    (trivialSchemeRel Ω i).Nonempty := by
  obtain ⟨a, b, c, hab, hbc, hac⟩ := exists_triple_ne_of_three_le_natCard hΩ
  fin_cases i
  · exact ⟨(a, a, a), rfl, rfl⟩
  · exact ⟨(a, b, b), rfl, hab⟩
  · exact ⟨(a, b, a), rfl, hab⟩
  · exact ⟨(a, a, b), rfl, hab⟩
  · exact ⟨(a, b, c), hab, hbc, hac⟩

/-- On any finite set $\Omega$ with $|\Omega| \ge 3$, `trivialSchemeRel Ω` is a $5$-relation
($m = 4$) association scheme on triples. -/
theorem isTripleAssociationScheme_trivialSchemeRel {Ω : Type*}
    (hΩ : 3 ≤ Nat.card Ω) : IsTripleAssociationScheme (trivialSchemeRel Ω) := by
  classical
  have : Finite Ω := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨le_rfl, hΩ, trivialSchemeRel_nonempty hΩ, fun x y z ↦ ?_, fun i ↦ ?_,
    fun i j k l ↦ ?_, fun i σ ↦ ?_, rfl, rfl, rfl, rfl⟩
  · have hmem : ∀ j : Fin 5, (x, y, z) ∈ trivialSchemeRel Ω j ↔ j = trivialClass x y z := by
      intro j
      fin_cases j
      · dsimp only [Fin.zero_eta, Fin.isValue, trivialClass]
        rw [trivialSchemeRel_zero, Set.mem_ofPred_eq]
        split_ifs <;> simp_all [eq_comm]
      · dsimp only [Fin.mk_one, Fin.isValue, trivialClass]
        rw [trivialSchemeRel_one, Set.mem_ofPred_eq]
        split_ifs <;> simp_all [eq_comm]
      · dsimp only [Fin.reduceFinMk, Fin.isValue, trivialClass]
        rw [trivialSchemeRel_two, Set.mem_ofPred_eq]
        split_ifs <;> simp_all [eq_comm]
      · dsimp only [Fin.reduceFinMk, Fin.isValue, trivialClass]
        rw [trivialSchemeRel_three, Set.mem_ofPred_eq]
        split_ifs <;> simp_all [eq_comm]
      · dsimp only [Fin.reduceFinMk, Fin.isValue, trivialClass]
        rw [trivialSchemeRel_four, Set.mem_ofPred_eq]
        split_ifs <;> simp_all [eq_comm]
    exact ⟨trivialClass x y z, (hmem _).mpr rfl, fun j hj ↦ (hmem j).mp hj⟩
  · fin_cases i
    · exact ⟨0, fun x y hxy ↦ natCard_subtype_eq_zero fun w hw ↦ hxy hw.1⟩
    · exact ⟨1, fun x y hxy ↦ natCard_subtype_eq_one y fun w ↦
        ⟨fun hw ↦ hw.1.symm, fun hw ↦ ⟨hw.symm, hxy⟩⟩⟩
    · exact ⟨1, fun x y hxy ↦ natCard_subtype_eq_one x fun w ↦
        ⟨fun hw ↦ hw.1.symm, fun hw ↦ ⟨hw.symm, hxy⟩⟩⟩
    · exact ⟨0, fun x y hxy ↦ natCard_subtype_eq_zero fun w hw ↦ hxy hw.1⟩
    · refine ⟨Nat.card Ω - 2, fun x y hxy ↦ ?_⟩
      rw [← natCard_ne_pair hxy]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦
        ⟨fun hw ↦ ⟨hw.2.2.symm, hw.2.1.symm⟩, fun hw ↦ ⟨hxy, hw.2.symm, hw.1.symm⟩⟩)
  · obtain ⟨⟨x₀, y₀, z₀⟩, h₀⟩ := trivialSchemeRel_nonempty hΩ l
    refine ⟨Nat.card (commonSet (trivialSchemeRel Ω) i j k x₀ y₀ z₀), fun x y z hxyz ↦ ?_⟩
    have hpats : (x = y ↔ x₀ = y₀) ∧ (y = z ↔ y₀ = z₀) ∧ (x = z ↔ x₀ = z₀) := by
      fin_cases l <;> rcases hxyz with ⟨h1, h2⟩ <;> rcases h₀ with ⟨g1, g2⟩ <;>
        simp_all [eq_comm]
    obtain ⟨e, hex, hey, hez⟩ := exists_equiv_triple_of_eq_patterns hpats.1 hpats.2.1 hpats.2.2
    have hrel : ∀ (r : Fin 5) (u v w : Ω),
        (e u, e v, e w) ∈ trivialSchemeRel Ω r ↔ (u, v, w) ∈ trivialSchemeRel Ω r := by
      intro r u v w; fin_cases r <;> simp [trivialSchemeRel, e.injective.eq_iff]
    exact natCard_subtype_congr_equiv e fun w ↦
      ⟨fun hw ↦ ⟨by simpa [hey, hez] using (hrel i w y z).mpr hw.1,
         by simpa [hex, hez] using (hrel j x w z).mpr hw.2.1,
         by simpa [hex, hey] using (hrel k x y w).mpr hw.2.2⟩,
       fun hw ↦ ⟨(hrel i _ _ _).mp (by simpa [hey, hez] using hw.1),
         (hrel j _ _ _).mp (by simpa [hex, hez] using hw.2.1),
         (hrel k _ _ _).mp (by simpa [hex, hey] using hw.2.2)⟩⟩
  · fin_cases i
    · exact ⟨0, (permuteTriple_image_zero σ).symm⟩
    · exact ⟨degOfPos (σ⁻¹ 0), (permuteTriple_image_degOfPos σ 0).symm⟩
    · exact ⟨degOfPos (σ⁻¹ 1), (permuteTriple_image_degOfPos σ 1).symm⟩
    · exact ⟨degOfPos (σ⁻¹ 2), (permuteTriple_image_degOfPos σ 2).symm⟩
    · exact ⟨4, (permuteTriple_image_distinct σ).symm⟩

/-- On `Fin 3`, `trivialSchemeRel (Fin 3)` is a $5$-relation ($m = 4$) AST. -/
theorem isTripleAssociationScheme_trivialSchemeRel_finThree :
    IsTripleAssociationScheme (trivialSchemeRel (Fin 3)) :=
  isTripleAssociationScheme_trivialSchemeRel (by simp)

/-- Valency of the nontrivial relation $R_4$ in `trivialSchemeRel Ω` equals $|\Omega| - 2$. -/
lemma trivialSchemeRel_valency_four {Ω : Type*} (hΩ : 3 ≤ Nat.card Ω) :
    valency (trivialSchemeRel Ω) 4 = Nat.card Ω - 2 := by
  have : Finite Ω := Nat.finite_of_card_ne_zero (by omega)
  have hR := isTripleAssociationScheme_trivialSchemeRel hΩ
  obtain ⟨x, y, hxy⟩ := hR.exists_pair_ne
  rw [hR.valency_eq_natCard 4 hxy, ← natCard_ne_pair hxy]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦
    ⟨fun hw ↦ ⟨hw.2.2.symm, hw.2.1.symm⟩, fun hw ↦ ⟨hxy, hw.2.symm, hw.1.symm⟩⟩)

/-- Joint positive witness: `Fin 3` (`Nontrivial`) carries a $5$-relation AST. -/
theorem exists_isTripleAssociationScheme :
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nontrivial Ω) (m : ℕ)
      (R : Fin (m + 1) → Set (Ω × Ω × Ω)), IsTripleAssociationScheme R :=
  ⟨Fin 3, inferInstance, inferInstance, 4, trivialSchemeRel (Fin 3),
    isTripleAssociationScheme_trivialSchemeRel_finThree⟩

private def cyclicRel (c : Fin 3) : Set (Fin 3 × Fin 3 × Fin 3) :=
  {t | ∀ u : Fin 3, tripleAt t u = tripleAt t 0 + c * u}

private def nonSchemeRel : Fin 6 → Set (Fin 3 × Fin 3 × Fin 3)
  | 0 => {t | t.1 = t.2.1 ∧ t.2.1 = t.2.2}
  | 1 => {t | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1}
  | 2 => {t | t.1 = t.2.2 ∧ t.1 ≠ t.2.1}
  | 3 => {t | t.1 = t.2.1 ∧ t.1 ≠ t.2.2}
  | 4 => cyclicRel 1
  | 5 => cyclicRel 2

private def nonSchemeClass (t : Fin 3 × Fin 3 × Fin 3) : Fin 6 :=
  if t.1 = t.2.1 then (if t.2.1 = t.2.2 then 0 else 3)
  else if t.2.1 = t.2.2 then 1
  else if t.1 = t.2.2 then 2
  else if t.2.1 = t.1 + 1 then 4
  else 5

private lemma mem_nonSchemeRel_iff_nonSchemeClass (t : Fin 3 × Fin 3 × Fin 3) (i : Fin 6) :
    t ∈ nonSchemeRel i ↔ nonSchemeClass t = i := by
  rcases t with ⟨x, y, z⟩
  fin_cases i <;>
    simp only [nonSchemeRel, cyclicRel, nonSchemeClass, Set.mem_ofPred_eq] <;>
    revert x y z <;> decide

private lemma perm_finThree_dichotomy (σ : Equiv.Perm (Fin 3)) :
    ∃ d : Fin 3, (d = 1 ∨ d = 2) ∧ ∀ u : Fin 3, σ u = σ 0 + d * u := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  generalize ha : σ 0 = a at *; generalize hb : σ 1 = b at *; generalize hc : σ 2 = c at *
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all only [ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      not_true_eq_false, not_false_eq_true]
  · exact ⟨1, Or.inl rfl, fun u ↦ by fin_cases u <;> simp_all⟩
  · exact ⟨2, Or.inr rfl, fun u ↦ by fin_cases u <;> simp_all⟩
  · exact ⟨2, Or.inr rfl, fun u ↦ by fin_cases u <;> simp_all⟩
  · exact ⟨1, Or.inl rfl, fun u ↦ by fin_cases u <;> simp_all⟩
  · exact ⟨1, Or.inl rfl, fun u ↦ by fin_cases u <;> simp_all⟩
  · exact ⟨2, Or.inr rfl, fun u ↦ by fin_cases u <;> simp_all⟩

private lemma permuteTriple_image_cyclicRel (σ : Equiv.Perm (Fin 3)) (c : Fin 3) :
    ∃ d : Fin 3, (d = 1 ∨ d = 2) ∧ permuteTriple σ '' cyclicRel c = cyclicRel (c * d) := by
  obtain ⟨d, hd, hσ⟩ := perm_finThree_dichotomy σ⁻¹
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> rfl
  refine ⟨d, hd, Set.ext fun t ↦ ?_⟩
  rw [mem_image_permuteTriple]
  simp only [cyclicRel, Set.mem_ofPred_eq, tripleAt_permuteTriple]
  have hsu : ∀ u, σ⁻¹ (σ u) = u := Equiv.symm_apply_apply σ
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · have hsig : ∀ v : Fin 3, σ v = d * v - d * σ⁻¹ 0 := fun v ↦ by
      have hv := hσ (σ v)
      rw [hsu v] at hv
      have hmul : d * v = d * (σ⁻¹ 0 + d * σ v) := congrArg (d * ·) hv
      rw [mul_add, ← mul_assoc, hd2, one_mul] at hmul
      exact eq_sub_of_add_eq' hmul.symm
    have hu := h (σ u); have h0 := h (σ 0)
    rw [hsu u, hsig u] at hu
    rw [hsu 0, hsig 0, mul_zero, zero_sub] at h0
    rw [hu, h0, mul_sub, mul_neg, sub_eq_add_neg, add_assoc, add_comm (c * (d * u)),
      ← add_assoc, mul_assoc c d u, add_assoc]
  · rw [hσ u]
    have h0 := h (σ⁻¹ 0)
    rw [h (σ⁻¹ 0 + d * u), mul_add, ← add_assoc, ← h0, mul_assoc c d (d * u),
      ← mul_assoc d d u, hd2, one_mul]

/-- Negative witness on `Fin 3` (`Nontrivial`): an $S_3$-invariant partition of
$(\mathrm{Fin}\,3)^3$ into $6$ nonempty relations ($R_4$ cyclic, $R_5$ anti-cyclic) with the
canonical degenerate strata $R_0, R_1, R_2, R_3$ that fails valency regularity and hence fails
`IsTripleAssociationScheme`. -/
theorem exists_not_isTripleAssociationScheme :
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nontrivial Ω) (m : ℕ)
      (R : Fin (m + 1) → Set (Ω × Ω × Ω)),
      4 ≤ m ∧ 3 ≤ Nat.card Ω ∧ (∀ i, (R i).Nonempty) ∧ (∀ x y z, ∃! i, (x, y, z) ∈ R i) ∧
      (∀ i (σ : Equiv.Perm (Fin 3)), ∃ j, R j = permuteTriple σ '' R i) ∧
      R 0 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.2.1 = t.2.2} ∧
      R 1 = {t : Ω × Ω × Ω | t.2.1 = t.2.2 ∧ t.1 ≠ t.2.1} ∧
      R 2 = {t : Ω × Ω × Ω | t.1 = t.2.2 ∧ t.1 ≠ t.2.1} ∧
      R 3 = {t : Ω × Ω × Ω | t.1 = t.2.1 ∧ t.1 ≠ t.2.2} ∧
      ¬ IsTripleAssociationScheme R := by
  refine ⟨Fin 3, inferInstance, inferInstance, 5, nonSchemeRel,
    by decide, by simp, fun i ↦ ?_, fun x y z ↦ ?_, fun i σ ↦ ?_,
    rfl, rfl, rfl, rfl, fun hR ↦ ?_⟩
  · fin_cases i
    · exact ⟨(0, 0, 0), rfl, rfl⟩
    · exact ⟨(0, 1, 1), rfl, by decide⟩
    · exact ⟨(0, 1, 0), rfl, by decide⟩
    · exact ⟨(0, 0, 1), rfl, by decide⟩
    · exact ⟨(0, 1, 2), fun u ↦ by fin_cases u <;> decide⟩
    · exact ⟨(0, 2, 1), fun u ↦ by fin_cases u <;> decide⟩
  · exact ⟨nonSchemeClass (x, y, z), (mem_nonSchemeRel_iff_nonSchemeClass _ _).mpr rfl,
      fun j hj ↦ ((mem_nonSchemeRel_iff_nonSchemeClass _ _).mp hj).symm⟩
  · have hdeg : ∀ r : Fin 3, nonSchemeRel (degOfPos r).castSucc =
        trivialSchemeRel (Fin 3) (degOfPos r) := fun r ↦ by fin_cases r <;> rfl
    fin_cases i
    · exact ⟨0, (permuteTriple_image_zero σ).symm⟩
    · have h1 : (⟨1, by omega⟩ : Fin 6) = (degOfPos 0).castSucc := rfl
      rw [h1, hdeg 0, permuteTriple_image_degOfPos]
      exact ⟨(degOfPos (σ⁻¹ 0)).castSucc, hdeg (σ⁻¹ 0)⟩
    · have h2 : (⟨2, by omega⟩ : Fin 6) = (degOfPos 1).castSucc := rfl
      rw [h2, hdeg 1, permuteTriple_image_degOfPos]
      exact ⟨(degOfPos (σ⁻¹ 1)).castSucc, hdeg (σ⁻¹ 1)⟩
    · have h3 : (⟨3, by omega⟩ : Fin 6) = (degOfPos 2).castSucc := rfl
      rw [h3, hdeg 2, permuteTriple_image_degOfPos]
      exact ⟨(degOfPos (σ⁻¹ 2)).castSucc, hdeg (σ⁻¹ 2)⟩
    · obtain ⟨d, hd, himg⟩ := permuteTriple_image_cyclicRel σ 1
      rcases hd with rfl | rfl
      · exact ⟨4, by simpa [nonSchemeRel] using himg.symm⟩
      · exact ⟨5, by simpa [nonSchemeRel] using himg.symm⟩
    · obtain ⟨d, hd, himg⟩ := permuteTriple_image_cyclicRel σ 2
      rcases hd with rfl | rfl
      · exact ⟨5, by simpa [nonSchemeRel] using himg.symm⟩
      · refine ⟨4, ?_⟩
        have h22 : (2 * 2 : Fin 3) = 1 := rfl
        simpa [nonSchemeRel, h22] using himg.symm
  · obtain ⟨n, hn⟩ := hR.exists_valency 4
    have h01 : Nat.card {w : Fin 3 // (0, 1, w) ∈ nonSchemeRel 4} = n := hn 0 1 (by decide)
    have h10 : Nat.card {w : Fin 3 // (1, 0, w) ∈ nonSchemeRel 4} = n := hn 1 0 (by decide)
    have hc1 : Nat.card {w : Fin 3 // (0, 1, w) ∈ nonSchemeRel 4} = 1 :=
      natCard_subtype_eq_one 2 fun w ↦ by
        rw [mem_nonSchemeRel_iff_nonSchemeClass]; fin_cases w <;> decide
    have hc0 : Nat.card {w : Fin 3 // (1, 0, w) ∈ nonSchemeRel 4} = 0 :=
      natCard_subtype_eq_zero fun w ↦ by
        rw [mem_nonSchemeRel_iff_nonSchemeClass]; fin_cases w <;> decide
    omega

end Witnesses

end AssociationScheme.Triple
