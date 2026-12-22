module

public import PaperLib.Combinatorics.Configuration.Tactical
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Divisible
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Tactic.FinCases

/-!
# Kantor Families, Coset Geometry, and Skew Translation Generalized Quadrangles

Group-theoretic Kantor families for elation generalized quadrangles (EGQs), skew translation
generalized quadrangles (STGQs), and translation generalized quadrangles (TGQs), together with the
coset incidence geometry $\Gamma(E, \mathcal{F}, \mathcal{F}^*)$, the abelian TGQ killing theorems,
and concrete abelian (`W(2)`) and non-abelian odd-prime Heisenberg (`W(p)`) witnesses.

## Main declarations

* `Configuration.RightCosetSetoid`, `Configuration.RightCoset`, `Configuration.RightCoset.mulRight`:
  right cosets `H \ E` of `H : Subgroup E` and right-multiplication API.
* `Configuration.IsKantorFamily`, `Configuration.IsKantorFamily.of_finite`:
  Kantor families `(A, AStar)` in `E` and Payne–Kantor's finite cardinality criterion.
* `Configuration.KantorPoint`, `Configuration.KantorLine`,
  `Configuration.KantorFamily.elationCollineation`, `Configuration.KantorFamily.partialLinear`,
  `Configuration.KantorFamily.existsUnique_projection`:
  coset incidence geometry $\Gamma(E, \mathcal{F}, \mathcal{F}^*)$, sharply transitive elation
  action, and generalized quadrangle incidence axioms.
* `Configuration.IsSTGQKantorFamily`,
  `Configuration.IsSTGQKantorFamily.exists_inv_mul_mul_eq_of_mem_S`,
  `Configuration.IsSTGQKantorFamily.exists_mem_mul_mem_mul_inv_eq_of_mem_S`,
  `Configuration.IsSTGQKantorFamily.pow_eq_one_S_of_forall_pow_eq_one`,
  `Configuration.IsSTGQKantorFamily.instRootableBySOfForallRootableBy`:
  STGQ Kantor families (`A_i^* = A_i ⊔ S`), quotient partition properties in `E ⧸ S`, and (Lean with
  standard axioms)
  exponent and divisibility obstructions on `S` for abelian `E`.
* `Configuration.isSTGQKantorFamily_w2`, `Configuration.isSTGQKantorFamily_heisenberg`,
  `Configuration.not_isKantorFamily_finTwo`, `Configuration.not_isKantorFamily_coplanarTriple`:
  concrete `W(2)`, odd-prime Heisenberg `W(p)` (`p = 3` included), and negative witnesses.

## References

* Koen Thas, *Infinite cyclic projective skew translation quadrangles do not exist*,
  arXiv:2206.06812 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Configuration

section RightCoset

variable {E : Type*} [Group E]

/-- Equivalence relation on `E` defining right cosets `H * g` of `H : Subgroup E`. -/
@[instance_reducible]
def RightCosetSetoid (H : Subgroup E) : Setoid E where
  r x y := x * y⁻¹ ∈ H
  iseqv := { refl x := by simp, symm h := by simpa using H.inv_mem h,
             trans hxy hyz := by simpa [mul_assoc] using H.mul_mem hxy hyz }

@[simp] lemma rightCosetSetoid_rel_iff {H : Subgroup E} {x y : E} :
    (RightCosetSetoid H).r x y ↔ x * y⁻¹ ∈ H := Iff.rfl

/-- Right cosets `H \ E` of `H : Subgroup E`, realized via `RightCosetSetoid H`. -/
def RightCoset (H : Subgroup E) : Type _ := Quotient (RightCosetSetoid H)

namespace RightCoset

/-- Canonical projection sending `g : E` to its right coset `H * g` in `RightCoset H`. -/
def mk (H : Subgroup E) (g : E) : RightCoset H := Quotient.mk'' g

/-- Induction principle for right cosets `RightCoset H` via coset representatives. -/
@[elab_as_elim] lemma induction_on {H : Subgroup E} {C : RightCoset H → Prop} (c : RightCoset H)
    (h : ∀ g : E, C (mk H g)) : C c := Quotient.inductionOn c h

@[simp, grind =] lemma mk_eq_mk_iff {H : Subgroup E} {x y : E} :
    mk H x = mk H y ↔ x * y⁻¹ ∈ H := Quotient.eq''

@[simp, grind =] lemma mk_mul_of_mem {H : Subgroup E} {h : E} (hh : h ∈ H) (g : E) :
    mk H (h * g) = mk H g := by rw [mk_eq_mk_iff]; simpa [mul_assoc] using hh

/-- Right multiplication of `c : RightCoset H` by `e : E`, sending `H * g` to `H * (g * e)`. -/
def mulRight {H : Subgroup E} (c : RightCoset H) (e : E) : RightCoset H :=
  Quotient.map' (· * e) (fun x y hxy ↦ by
    change (x * e) * (y * e)⁻¹ ∈ H
    have heq : (x * e) * (y * e)⁻¹ = x * y⁻¹ := by group
    rwa [heq]) c

@[simp, grind =] lemma mk_mulRight {H : Subgroup E} (g e : E) :
    (mk H g).mulRight e = mk H (g * e) := rfl

@[simp, grind =] lemma mulRight_one {H : Subgroup E} (c : RightCoset H) :
    c.mulRight 1 = c := induction_on c fun _ ↦ by simp

@[simp, grind =] lemma mulRight_mul {H : Subgroup E} (c : RightCoset H) (e₁ e₂ : E) :
    (c.mulRight e₁).mulRight e₂ = c.mulRight (e₁ * e₂) :=
  induction_on c fun _ ↦ by simp [mul_assoc]

/-- Right multiplication by `e` followed by `e⁻¹` fixes any right coset. -/
@[grind =] lemma mulRight_inv_cancel {H : Subgroup E} (c : RightCoset H) (e : E) :
    (c.mulRight e).mulRight e⁻¹ = c := by rw [mulRight_mul, mul_inv_cancel, mulRight_one]

/-- Right multiplication by `e⁻¹` followed by `e` fixes any right coset. -/
@[grind =] lemma mulRight_inv_cancel_left {H : Subgroup E} (c : RightCoset H) (e : E) :
    (c.mulRight e⁻¹).mulRight e = c := by rw [mulRight_mul, inv_mul_cancel, mulRight_one]

/-- `Finite` instance on `RightCoset H` when `E` is finite. -/
instance instFinite [Finite E] (H : Subgroup E) : Finite (RightCoset H) :=
  Quotient.finite (RightCosetSetoid H)

/-- `Inhabited` instance on `RightCoset H` represented by `mk H 1`. -/
instance instInhabited (H : Subgroup E) : Inhabited (RightCoset H) := ⟨mk H 1⟩

end RightCoset
end RightCoset

section KantorFamily

variable {E J : Type*} [Group E]

/-- Group-theoretic **Kantor family** `(A, AStar)` indexed by `J` in a group `E`. -/
structure IsKantorFamily (A AStar : J → Subgroup E) : Prop where
  /-- The index set `J` has at least three distinct indices. -/
  exists_three_ne : ∃ i j k : J, i ≠ j ∧ i ≠ k ∧ j ≠ k
  /-- Each subgroup `A i` is contained in its tangent partner `AStar i`. -/
  le_star : ∀ i : J, A i ≤ AStar i
  /-- Each subgroup `A i` is nontrivial. -/
  nontrivial_A : ∀ i : J, A i ≠ ⊥
  /-- Each inclusion `A i < AStar i` is strict. -/
  strict_le_star : ∀ i : J, A i < AStar i
  /-- For `i ≠ j`, `AStar i` intersects `A j` trivially. -/
  disjoint_star_self : ∀ {i j : J}, i ≠ j → AStar i ⊓ A j = ⊥
  /-- For `i ≠ j`, `(AStar i : Set E) * (A j : Set E) = Set.univ`. -/
  mul_star_eq_univ : ∀ {i j : J}, i ≠ j → (AStar i : Set E) * (A j : Set E) = Set.univ
  /-- For pairwise distinct `i, j, k`, `((A i) * (A j)) ∩ (A k) = {1}`. -/
  disjoint_mul_triple : ∀ {i j k : J}, i ≠ j → i ≠ k → j ≠ k →
    ((A i : Set E) * (A j : Set E)) ∩ (A k : Set E) = {1}
  /-- For each `i`, `AStar i` and `(A j) * (A i)` (`j ≠ i`) cover `E`. -/
  covering : ∀ i : J, (AStar i : Set E) ∪ ⋃ j ≠ i, (A j : Set E) * (A i : Set E) = Set.univ

@[simp, grind =] lemma isKantorFamily_iff {A AStar : J → Subgroup E} :
    IsKantorFamily A AStar ↔
      (∃ i j k : J, i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧ (∀ i : J, A i ≤ AStar i) ∧
      (∀ i : J, A i ≠ ⊥) ∧ (∀ i : J, A i < AStar i) ∧
      (∀ {i j : J}, i ≠ j → AStar i ⊓ A j = ⊥) ∧
      (∀ {i j : J}, i ≠ j → (AStar i : Set E) * (A j : Set E) = Set.univ) ∧
      (∀ {i j k : J}, i ≠ j → i ≠ k → j ≠ k →
        ((A i : Set E) * (A j : Set E)) ∩ (A k : Set E) = {1}) ∧
      (∀ i : J, (AStar i : Set E) ∪ ⋃ j ≠ i, (A j : Set E) * (A i : Set E) = Set.univ) :=
  ⟨fun h ↦ ⟨h.exists_three_ne, h.le_star, h.nontrivial_A, h.strict_le_star, h.disjoint_star_self,
      h.mul_star_eq_univ, h.disjoint_mul_triple, h.covering⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

namespace IsKantorFamily

variable {A AStar : J → Subgroup E}

/-- Distinct members `A i` and `A j` of a Kantor family intersect trivially. -/
theorem inf_eq_bot (h : IsKantorFamily A AStar) {i j : J} (hij : i ≠ j) : A i ⊓ A j = ⊥ :=
  eq_bot_iff.mpr ((inf_le_inf_right (A j) (h.le_star i)).trans (h.disjoint_star_self hij).le)

/-- Unique factorization `E = (AStar i) * (A j)` for `i ≠ j`. -/
theorem existsUnique_mul_star_self (h : IsKantorFamily A AStar) {i j : J} (hij : i ≠ j) (g : E) :
    ∃ u a : E, u ∈ AStar i ∧ a ∈ A j ∧ u * a = g ∧
      ∀ u' a' : E, u' ∈ AStar i → a' ∈ A j → u' * a' = g → u' = u ∧ a' = a := by
  have hcomp := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    (disjoint_iff.mpr (h.disjoint_star_self hij)) (h.mul_star_eq_univ hij)
  obtain ⟨⟨u, a⟩, hmul, huniq⟩ := hcomp.existsUnique g
  refine ⟨u, a, u.property, a.property, hmul, fun u' a' hu' ha' hmul' ↦ ?_⟩
  have heq := huniq (⟨u', hu'⟩, ⟨a', ha'⟩) hmul'
  exact ⟨congrArg (fun p ↦ (p.1 : E)) heq, congrArg (fun p ↦ (p.2 : E)) heq⟩

/-- Every member `A i` of a Kantor family contains a non-identity element. -/
lemma exists_ne_one_mem (h : IsKantorFamily A AStar) (i : J) : ∃ a ∈ A i, a ≠ 1 := by
  by_contra hall; push Not at hall
  exact h.nontrivial_A i (eq_bot_iff.mpr fun a ha ↦ Subgroup.mem_bot.mpr (hall a ha))

/-- Every tangent partner `AStar i` contains an element outside `A i`. -/
lemma exists_mem_star_not_mem (h : IsKantorFamily A AStar) (i : J) : ∃ u ∈ AStar i, u ∉ A i :=
  exists_mem_notMem_of_lt (h.strict_le_star i)

/-- For distinct `j ≠ i`, the intersection `(A j * A i) ∩ AStar i` equals `A i`. -/
lemma mul_inter_star_subset (h : IsKantorFamily A AStar) {i j : J} (hij : j ≠ i) :
    ((A j : Set E) * (A i : Set E)) ∩ (AStar i : Set E) = (A i : Set E) := by
  refine Set.Subset.antisymm ?_ fun a ha ↦ ⟨⟨1, (A j).one_mem, a, ha, one_mul a⟩, h.le_star i ha⟩
  rintro _ ⟨⟨b, hb, a, ha, rfl⟩, hx⟩
  have hb_star : b ∈ AStar i := by
    simpa [mul_assoc] using (AStar i).mul_mem hx ((AStar i).inv_mem (h.le_star i ha))
  have hb_bot : b ∈ AStar i ⊓ A j := ⟨hb_star, hb⟩
  rw [h.disjoint_star_self hij.symm, Subgroup.mem_bot] at hb_bot; simpa [hb_bot] using ha

/-- For pairwise distinct `i, j, k`, any equality `bj * a₁ = bk * a₂` with `bj ∈ A j`,
`bk ∈ A k`, and `a₁, a₂ ∈ A i` forces `bj = 1`, `bk = 1`, and `a₁ = a₂`. -/
lemma eq_one_of_mul_eq_mul_triple (h : IsKantorFamily A AStar) {i j k : J}
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) {bj bk a₁ a₂ : E}
    (hbj : bj ∈ A j) (hbk : bk ∈ A k) (ha₁ : a₁ ∈ A i) (ha₂ : a₂ ∈ A i)
    (heq : bj * a₁ = bk * a₂) : bj = 1 ∧ bk = 1 ∧ a₁ = a₂ := by
  have hmem : bk⁻¹ * bj ∈ ((A k : Set E) * (A j : Set E)) ∩ (A i : Set E) := by
    refine ⟨⟨bk⁻¹, (A k).inv_mem hbk, bj, hbj, rfl⟩, ?_⟩
    have : bk⁻¹ * bj = a₂ * a₁⁻¹ := by
      calc bk⁻¹ * bj = bk⁻¹ * (bj * a₁) * a₁⁻¹ := by group
        _ = bk⁻¹ * (bk * a₂) * a₁⁻¹ := by rw [heq]
        _ = a₂ * a₁⁻¹ := by group
    rw [this]; exact (A i).mul_mem ha₂ ((A i).inv_mem ha₁)
  rw [h.disjoint_mul_triple hjk.symm hki hji, Set.mem_singleton_iff, inv_mul_eq_one] at hmem
  have hbj_bot : bj ∈ A j ⊓ A k := ⟨hbj, hmem ▸ hbk⟩
  rw [h.inf_eq_bot hjk, Subgroup.mem_bot] at hbj_bot
  exact ⟨hbj_bot, hmem.trans hbj_bot, by simpa [hbj_bot, hmem.trans hbj_bot] using heq⟩

/-- **Payne–Kantor Finite Criterion**: in a finite group `E` of order `s^2 * t` (`1 < s`, `1 < t`)
with `|J| = t + 1` (`[Finite J]`), if `|A i| = s`, `|AStar i| = s * t`, `A i ≤ AStar i`,
`AStar i ⊓ A j = ⊥` for `i ≠ j`, and `((A i) * (A j)) ∩ (A k) = {1}` for pairwise distinct
`i, j, k`, then `(A, AStar)` is automatically a Kantor family. -/
theorem of_finite [Finite E] [Finite J] {A AStar : J → Subgroup E} {s t : ℕ}
    (hs : 1 < s) (ht : 1 < t) (hcardJ : Nat.card J = t + 1) (hcardE : Nat.card E = s ^ 2 * t)
    (hcardA : ∀ i : J, Nat.card (A i) = s) (hcardStar : ∀ i : J, Nat.card (AStar i) = s * t)
    (hle : ∀ i : J, A i ≤ AStar i) (hdisj_star : ∀ {i j : J}, i ≠ j → AStar i ⊓ A j = ⊥)
    (hdisj_triple : ∀ {i j k : J}, i ≠ j → i ≠ k → j ≠ k →
      ((A i : Set E) * (A j : Set E)) ∩ (A k : Set E) = {1}) :
    IsKantorFamily A AStar := by
  classical
  cases nonempty_fintype E; cases nonempty_fintype J
  have hJ_three : ∃ i j k : J, i ≠ j ∧ i ≠ k ∧ j ≠ k :=
    Fintype.two_lt_card_iff.mp (by rw [← Nat.card_eq_fintype_card, hcardJ]; omega)
  have hnontriv : ∀ i : J, A i ≠ ⊥ := fun i hbot ↦ by
    have hc := hcardA i; rw [hbot, Subgroup.card_bot] at hc; omega
  have hstrict : ∀ i : J, A i < AStar i := fun i ↦ lt_of_le_of_ne (hle i) fun heq ↦ by
    have hc1 := hcardA i; have hc2 := hcardStar i; rw [heq] at hc1
    have : s * 1 < s * t := Nat.mul_lt_mul_of_pos_left ht (by omega); omega
  have hmul_univ : ∀ {i j : J}, i ≠ j → (AStar i : Set E) * (A j : Set E) = Set.univ :=
    fun {i j} hij ↦ (Subgroup.isComplement'_of_card_mul_and_disjoint
      (by rw [hcardStar i, hcardA j, hcardE]; ring) (disjoint_iff.mpr (hdisj_star hij))).mul_eq
  refine ⟨hJ_three, hle, hnontriv, hstrict, hdisj_star, hmul_univ, hdisj_triple, fun i ↦ ?_⟩
  let f : (AStar i) ⊕ (Σ j : {j : J // j ≠ i}, {b : A j.val // b ≠ 1} × A i) → E :=
    Sum.elim Subtype.val (fun ⟨_, b, a⟩ ↦ (b.val : E) * (a : E))
  have hstar_disj : ∀ (u : AStar i) (j : {j : J // j ≠ i}) (b : {b : A j.val // b ≠ 1}) (a : A i),
      (u : E) ≠ (b.val : E) * (a : E) := fun u j b a heq ↦ by
    have hprod_mem : (b.val : E) * (a : E) ∈ AStar i := heq ▸ u.property
    have hb_star : (b.val : E) ∈ AStar i := by
      simpa [mul_assoc] using (AStar i).mul_mem hprod_mem ((AStar i).inv_mem (hle i a.property))
    have hb_bot : (b.val : E) ∈ AStar i ⊓ A j.val := ⟨hb_star, b.val.property⟩
    rw [hdisj_star j.property.symm, Subgroup.mem_bot] at hb_bot; exact b.property
        (Subtype.ext hb_bot)
  have hf_inj : Function.Injective f := by
    rintro (u₁ | ⟨j₁, b₁, a₁⟩) (u₂ | ⟨j₂, b₂, a₂⟩) heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · exact False.elim (hstar_disj u₁ j₂ b₂ a₂ heq)
    · exact False.elim (hstar_disj u₂ j₁ b₁ a₁ heq.symm)
    · dsimp only [f, Sum.elim_inr] at heq
      by_cases hj : j₁ = j₂
      · subst hj
        have hinf : A j₁.val ⊓ A i = ⊥ :=
          eq_bot_iff.mpr ((inf_le_inf_right (A i) (hle j₁.val)).trans (hdisj_star j₁.property).le)
        have hm := @Subgroup.mul_injective_of_disjoint _ _ (A j₁.val) (A i)
          (disjoint_iff.mpr hinf) (b₁.val, a₁) (b₂.val, a₂) heq
        exact congrArg Sum.inr (congrArg (Sigma.mk j₁)
          (Prod.ext (Subtype.ext (Prod.ext_iff.mp hm).1) (Prod.ext_iff.mp hm).2))
      · exfalso
        have hmem : (b₂.val : E)⁻¹ * (b₁.val : E) ∈
            ((A j₂.val : Set E) * (A j₁.val : Set E)) ∩ (A i : Set E) := by
          refine ⟨⟨(b₂.val : E)⁻¹,
              (A j₂.val).inv_mem b₂.val.property, b₁.val, b₁.val.property, rfl⟩, ?_⟩
          have : (b₂.val : E)⁻¹ * (b₁.val : E) = (a₂ : E) * (a₁ : E)⁻¹ := by
            calc (b₂.val : E)⁻¹ * (b₁.val : E) =
                (b₂.val : E)⁻¹ * ((b₁.val : E) * (a₁ : E)) * (a₁ : E)⁻¹ :=
                by group
              _ = (b₂.val : E)⁻¹ * ((b₂.val : E) * (a₂ : E)) * (a₁ : E)⁻¹ := by rw [heq]
              _ = (a₂ : E) * (a₁ : E)⁻¹ := by group
          rw [this]; exact (A i).mul_mem a₂.property ((A i).inv_mem a₁.property)
        have hjk_val : j₁.val ≠ j₂.val := Subtype.coe_ne_coe.mpr hj
        rw [hdisj_triple hjk_val.symm j₂.property j₁.property, Set.mem_singleton_iff,
            inv_mul_eq_one] at hmem
        have hb_bot : (b₁.val : E) ∈ AStar j₂.val ⊓ A j₁.val :=
            ⟨hle j₂.val (hmem ▸ b₂.val.property), b₁.val.property⟩
        rw [hdisj_star hjk_val.symm, Subgroup.mem_bot] at hb_bot; exact b₁.property
            (Subtype.ext hb_bot)
  have hf_card : Fintype.card ((AStar i) ⊕
      (Σ j : {j : J // j ≠ i}, {b : A j.val // b ≠ 1} × A i)) = Fintype.card E := by
    rw [Fintype.card_sum, Fintype.card_sigma]
    have hnb : ∀ j : {j : J // j ≠ i},
        Fintype.card ({b : A j.val // b ≠ 1} × A i) = (s - 1) * s := fun j ↦ by
      simp_rw [Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        ← Nat.card_eq_fintype_card, hcardA j.val, hcardA i]
    simp_rw [hnb, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hcardStar i, hcardJ, hcardE]
    have : t + 1 - 1 = t := by omega
    rw [this]; zify [le_of_lt hs]; ring
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hf_card⟩ |>.2
  ext x; simp only [Set.mem_univ, iff_true]
  rcases hf_surj x with ⟨u | ⟨j, b, a⟩, rfl⟩
  · exact Or.inl u.property
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j.val, j.property, b.val, b.val.property, a, a.property,
      rfl⟩)

end IsKantorFamily
end KantorFamily

section CosetGeometry

variable {E J : Type*} [Group E]

/-- Point carrier of the Kantor coset geometry $\Gamma(E, \mathcal{F}, \mathcal{F}^*)$. -/
inductive KantorPoint (A AStar : J → Subgroup E)
  /-- Distinguished elation point $\infty$. -/
  | infty : KantorPoint A AStar
  /-- Collinear tangent point represented by a right coset of `AStar i`. -/
  | cosetStar (i : J) (c : RightCoset (AStar i)) : KantorPoint A AStar
  /-- Point opposite $\infty$ represented by an element `g : E`. -/
  | elem (g : E) : KantorPoint A AStar

/-- Line carrier of the Kantor coset geometry $\Gamma(E, \mathcal{F}, \mathcal{F}^*)$. -/
inductive KantorLine (A AStar : J → Subgroup E)
  /-- Radial line $[A_i]$ through $\infty$ indexed by `i : J`. -/
  | radialLine (i : J) : KantorLine A AStar
  /-- Secant line represented by a right coset of `A i`. -/
  | secantLine (i : J) (c : RightCoset (A i)) : KantorLine A AStar

namespace KantorFamily

variable {A AStar : J → Subgroup E}

/-- Inclusion map of right cosets `RightCoset H → RightCoset K` when `H ≤ K`. -/
def mapRightCoset {H K : Subgroup E} (hle : H ≤ K) (c : RightCoset H) : RightCoset K :=
  Quotient.map' id (fun _ _ hxy ↦ hle hxy) c

@[simp, grind =] lemma mapRightCoset_mk {H K : Subgroup E} (hle : H ≤ K) (g : E) :
    mapRightCoset hle (RightCoset.mk H g) = RightCoset.mk K g := rfl

@[simp, grind =] lemma mapRightCoset_mulRight {H K : Subgroup E} (hle : H ≤ K)
    (c : RightCoset H) (e : E) :
    mapRightCoset hle (c.mulRight e) = (mapRightCoset hle c).mulRight e :=
  RightCoset.induction_on c fun _ ↦ rfl

/-- Incidence relation on `(KantorPoint A AStar, KantorLine A AStar)`. -/
def Incident : KantorPoint A AStar → KantorLine A AStar → Prop
  | .infty, .radialLine _ => True
  | .infty, .secantLine _ _ => False
  | .cosetStar j _, .radialLine i => j = i
  | .cosetStar j c', .secantLine i c =>
      ∃ hji : j = i, ∃ g : E, c = RightCoset.mk (A i) g ∧ hji ▸ c' = RightCoset.mk (AStar i) g
  | .elem _, .radialLine _ => False
  | .elem g, .secantLine i c => c = RightCoset.mk (A i) g

/-- Canonical `Membership` instance on `(KantorPoint A AStar, KantorLine A AStar)`. -/
instance instMembershipKantor : Membership (KantorPoint A AStar) (KantorLine A AStar) :=
  ⟨fun l p ↦ Incident p l⟩

@[simp] lemma infty_mem_radialLine (i : J) :
    (KantorPoint.infty : KantorPoint A AStar) ∈ KantorLine.radialLine i := trivial

@[simp] lemma not_infty_mem_secantLine (i : J) (c : RightCoset (A i)) :
    (KantorPoint.infty : KantorPoint A AStar) ∉ KantorLine.secantLine i c := id

@[simp, grind =] lemma cosetStar_mem_radialLine_iff {i j : J} {c : RightCoset (AStar j)} :
    (KantorPoint.cosetStar j c : KantorPoint A AStar) ∈ KantorLine.radialLine i ↔ j = i := Iff.rfl

@[simp] lemma not_elem_mem_radialLine (g : E) (i : J) :
    (KantorPoint.elem g : KantorPoint A AStar) ∉ KantorLine.radialLine i := id

@[simp, grind =] lemma elem_mem_secantLine_iff {g : E} {i : J} {c : RightCoset (A i)} :
    (KantorPoint.elem g : KantorPoint A AStar) ∈ KantorLine.secantLine i c ↔
      c = RightCoset.mk (A i) g := Iff.rfl

lemma cosetStar_mem_secantLine_iff {i j : J} {c' : RightCoset (AStar j)} {c : RightCoset (A i)} :
    (KantorPoint.cosetStar j c' : KantorPoint A AStar) ∈ KantorLine.secantLine i c ↔
      ∃ hji : j = i, ∃ g : E, c = RightCoset.mk (A i) g ∧ hji ▸ c' = RightCoset.mk (AStar i) g :=
  Iff.rfl

@[simp, grind =] lemma cosetStar_same_mem_secantLine_iff (hle : ∀ i : J, A i ≤ AStar i) {i : J}
    {c' : RightCoset (AStar i)} {c : RightCoset (A i)} :
    (KantorPoint.cosetStar i c' : KantorPoint A AStar) ∈ KantorLine.secantLine i c ↔
      c' = mapRightCoset (hle i) c := by
  rw [cosetStar_mem_secantLine_iff]
  refine ⟨?_, fun hc' ↦ hc' ▸ RightCoset.induction_on c fun g ↦ ⟨rfl, g, rfl, rfl⟩⟩
  rintro ⟨hii, g, rfl, hc'⟩; have : hii = rfl := Subsingleton.elim _ _; subst this; exact hc'

/-- Right-multiplication action on `KantorPoint A AStar` by `e : E`. -/
def mulRightPoint (A AStar : J → Subgroup E) (e : E) : KantorPoint A AStar → KantorPoint A AStar
  | .infty => .infty
  | .cosetStar i c => .cosetStar i (c.mulRight e)
  | .elem g => .elem (g * e)

@[simp, grind =] lemma mulRightPoint_infty (e : E) : mulRightPoint A AStar e .infty = .infty := rfl

@[simp, grind =] lemma mulRightPoint_cosetStar (e : E) (i : J) (c : RightCoset (AStar i)) :
    mulRightPoint A AStar e (.cosetStar i c) = .cosetStar i (c.mulRight e) := rfl

@[simp, grind =] lemma mulRightPoint_elem (e g : E) :
    mulRightPoint A AStar e (.elem g) = .elem (g * e) := rfl

@[simp, grind =] lemma mulRightPoint_one (p : KantorPoint A AStar) :
    mulRightPoint A AStar 1 p = p := by cases p <;> simp

@[simp, grind =] lemma mulRightPoint_mul (e₁ e₂ : E) (p : KantorPoint A AStar) :
    mulRightPoint A AStar e₂ (mulRightPoint A AStar e₁ p) =
      mulRightPoint A AStar (e₁ * e₂) p := by cases p <;> simp [mul_assoc]

/-- Right-multiplication action on `KantorLine A AStar` by `e : E`. -/
def mulRightLine (A AStar : J → Subgroup E) (e : E) : KantorLine A AStar → KantorLine A AStar
  | .radialLine i => .radialLine i
  | .secantLine i c => .secantLine i (c.mulRight e)

@[simp, grind =] lemma mulRightLine_radialLine (e : E) (i : J) :
    mulRightLine A AStar e (.radialLine i) = .radialLine i := rfl

@[simp, grind =] lemma mulRightLine_secantLine (e : E) (i : J) (c : RightCoset (A i)) :
    mulRightLine A AStar e (.secantLine i c) = .secantLine i (c.mulRight e) := rfl

@[simp, grind =] lemma mulRightLine_one (l : KantorLine A AStar) :
    mulRightLine A AStar 1 l = l := by cases l <;> simp

@[simp, grind =] lemma mulRightLine_mul (e₁ e₂ : E) (l : KantorLine A AStar) :
    mulRightLine A AStar e₂ (mulRightLine A AStar e₁ l) =
      mulRightLine A AStar (e₁ * e₂) l := by cases l <;> simp

/-- Right multiplication by `e : E` preserves incidence in
`(KantorPoint A AStar, KantorLine A AStar)`. -/
lemma mulRight_mem_imp (e : E) {p : KantorPoint A AStar} {l : KantorLine A AStar}
    (h : p ∈ l) : mulRightPoint A AStar e p ∈ mulRightLine A AStar e l := by
  cases p with
  | infty => cases l <;> [trivial; exact False.elim h]
  | cosetStar _ _ =>
    cases l with
    | radialLine _ => exact h
    | secantLine _ _ =>
      rcases h with ⟨rfl, g, rfl, hc'⟩; exact ⟨rfl, g * e, rfl, congrArg (·.mulRight e) hc'⟩
  | elem _ =>
    cases l with
    | radialLine _ => exact False.elim h
    | secantLine _ _ => rw [elem_mem_secantLine_iff] at h; subst h; rfl

/-- Right-multiplication elation collineation homomorphism
`E →* Collineation (KantorPoint A AStar) (KantorLine A AStar)` sending `g` to right multiplication
by `g⁻¹`. -/
def elationCollineation (A AStar : J → Subgroup E) :
    E →* Collineation (KantorPoint A AStar) (KantorLine A AStar) where
  toFun g := {
    pointEquiv := { toFun := mulRightPoint A AStar g⁻¹, invFun := mulRightPoint A AStar g,
                    left_inv p := by simp, right_inv p := by simp }
    lineEquiv := { toFun := mulRightLine A AStar g⁻¹, invFun := mulRightLine A AStar g,
                   left_inv l := by simp, right_inv l := by simp }
    mem_iff' {p l} := ⟨fun h ↦ by simpa using mulRight_mem_imp g h, mulRight_mem_imp g⁻¹⟩ }
  map_one' := by ext p : 2 <;> simp
  map_mul' g₁ g₂ := by ext p : 2 <;> simp [mul_inv_rev]

@[simp, grind =] lemma elationCollineation_pointEquiv_apply (g : E) (p : KantorPoint A AStar) :
    (elationCollineation A AStar g).pointEquiv p = mulRightPoint A AStar g⁻¹ p := rfl

@[simp, grind =] lemma elationCollineation_lineEquiv_apply (g : E) (l : KantorLine A AStar) :
    (elationCollineation A AStar g).lineEquiv l = mulRightLine A AStar g⁻¹ l := rfl

@[simp, grind =] lemma elationCollineation_fixes_infty (g : E) :
    (elationCollineation A AStar g).pointEquiv .infty = .infty := rfl

/-- Every elation collineation fixes every radial line through `infty`. -/
@[simp, grind =] theorem elationCollineation_fixes_radialLine (g : E) (i : J) :
    (elationCollineation A AStar g).lineEquiv (.radialLine i) = .radialLine i := rfl

/-- Assuming `Nonempty J`, `p` is non-collinear with `infty` iff `p = elem g` for some `g : E`. -/
theorem not_collinear_infty_iff [Nonempty J] {p : KantorPoint A AStar} :
    (¬ ∃ l : KantorLine A AStar, .infty ∈ l ∧ p ∈ l) ↔ ∃ g : E, p = .elem g := by
  cases p with
  | infty =>
    obtain ⟨i₀⟩ := ‹Nonempty J›
    exact ⟨fun h ↦ False.elim (h ⟨.radialLine i₀, trivial, trivial⟩), fun ⟨_, h⟩ ↦ nomatch h⟩
  | cosetStar i _ =>
    exact ⟨fun h ↦ False.elim (h ⟨.radialLine i, trivial, rfl⟩), fun ⟨_, h⟩ ↦ nomatch h⟩
  | elem g =>
    exact ⟨fun _ ↦ ⟨g, rfl⟩, fun _ ⟨l, hin, hp⟩ ↦ by cases l <;> [exact hp; exact hin]⟩

/-- Sharp transitivity of `elationCollineation` on points `elem g` opposite `infty`. -/
theorem existsUnique_elationCollineation_elem (g₁ g₂ : E) :
    ∃! e : E, (elationCollineation A AStar e).pointEquiv (.elem g₁) = .elem g₂ := by
  refine ⟨g₂⁻¹ * g₁, ?_, fun e he ↦ ?_⟩
  · simp only [elationCollineation_pointEquiv_apply, mulRightPoint_elem, KantorPoint.elem.injEq]
    group
  · simp only [elationCollineation_pointEquiv_apply, mulRightPoint_elem, KantorPoint.elem.injEq]
      at he
    have : e⁻¹ = g₁⁻¹ * g₂ := eq_inv_mul_of_mul_eq he
    calc e = e⁻¹⁻¹ := (inv_inv e).symm
      _ = (g₁⁻¹ * g₂)⁻¹ := congrArg Inv.inv this
      _ = g₂⁻¹ * g₁ := by group

/-- Faithfulness of `elationCollineation`. -/
theorem elationCollineation_injective :
    Function.Injective (elationCollineation A AStar) := fun _ _ h ↦ by
  simpa using congrArg (fun f ↦ f.pointEquiv (.elem 1)) h

private lemma cosetStar_mem_secantLine_mk_iff (hle : ∀ i : J, A i ≤ AStar i)
    {i j : J} {c' : RightCoset (AStar j)} {g₀ : E} :
    (KantorPoint.cosetStar j c' : KantorPoint A AStar) ∈
      KantorLine.secantLine i (RightCoset.mk (A i) g₀) ↔
      ∃ hji : j = i, hji ▸ c' = RightCoset.mk (AStar i) g₀ := by
  rw [cosetStar_mem_secantLine_iff]; constructor
  · rintro ⟨rfl, _, hx, hc'⟩
    exact ⟨rfl, hc'.trans (by simpa using congrArg (mapRightCoset (hle j)) hx.symm)⟩
  · rintro ⟨rfl, hc'⟩; exact ⟨rfl, g₀, rfl, hc'⟩

private lemma cosetStar_mem_secantLine_eq_iff (hle : ∀ i : J, A i ≤ AStar i)
    {i j : J} {c' : RightCoset (AStar j)} {c : RightCoset (A i)} :
    (KantorPoint.cosetStar j c' : KantorPoint A AStar) ∈ KantorLine.secantLine i c ↔
      ∃ hji : j = i, hji ▸ c' = mapRightCoset (hle i) c :=
  RightCoset.induction_on c fun _ ↦ cosetStar_mem_secantLine_mk_iff hle

private lemma eq_of_radial_and_secant (hle : ∀ i : J, A i ≤ AStar i)
    {p₁ p₂ : KantorPoint A AStar} {i₁ i₂ : J} {c₂ : RightCoset (A i₂)}
    (hr₁ : p₁ ∈ (KantorLine.radialLine i₁ : KantorLine A AStar))
    (hr₂ : p₂ ∈ (KantorLine.radialLine i₁ : KantorLine A AStar))
    (hs₁ : p₁ ∈ KantorLine.secantLine i₂ c₂) (hs₂ : p₂ ∈ KantorLine.secantLine i₂ c₂) :
    p₁ = p₂ := by
  cases p₁ with
  | infty => exact False.elim hs₁
  | elem _ => exact False.elim hr₁
  | cosetStar _ _ =>
    cases p₂ with
    | infty => exact False.elim hs₂
    | elem _ => exact False.elim hr₂
    | cosetStar _ _ =>
      cases hr₁; cases hr₂
      obtain ⟨_, hc₁⟩ := (cosetStar_mem_secantLine_eq_iff hle).mp hs₁
      obtain ⟨hji, hc₂⟩ := (cosetStar_mem_secantLine_eq_iff hle).mp hs₂; cases hji
      exact congrArg (KantorPoint.cosetStar _) (hc₁.trans hc₂.symm)

/-- Partial linearity of the Kantor coset geometry $\Gamma(E, \mathcal{F}, \mathcal{F}^*)$. -/
theorem partialLinear (h : IsKantorFamily A AStar) :
    PartialLinear (KantorPoint A AStar) (KantorLine A AStar) where
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    by_cases hp : p₁ = p₂
    · exact Or.inl hp
    refine Or.inr ?_
    cases l₁ with
    | radialLine _ =>
      cases l₂ with
      | radialLine _ =>
        cases p₁ with
        | infty =>
          cases p₂ with
          | infty => exact False.elim (hp rfl)
          | cosetStar _ _ => exact congrArg KantorLine.radialLine (h₂₁.symm.trans h₂₂)
          | elem _ => exact False.elim h₂₁
        | cosetStar _ _ => exact congrArg KantorLine.radialLine (h₁₁.symm.trans h₁₂)
        | elem _ => exact False.elim h₁₁
      | secantLine _ _ => exact False.elim (hp (eq_of_radial_and_secant h.le_star h₁₁ h₂₁ h₁₂ h₂₂))
    | secantLine i₁ c₁ =>
      cases l₂ with
      | radialLine _ => exact False.elim (hp (eq_of_radial_and_secant h.le_star h₁₂ h₂₂ h₁₁ h₂₁))
      | secantLine i₂ c₂ =>
        cases p₁ with
        | infty => exact False.elim h₁₁
        | cosetStar _ _ =>
          obtain ⟨rfl, hc₁⟩ := (cosetStar_mem_secantLine_eq_iff h.le_star).mp h₁₁
          obtain ⟨rfl, _⟩ := (cosetStar_mem_secantLine_eq_iff h.le_star).mp h₁₂
          cases p₂ with
          | infty => exact False.elim h₂₁
          | cosetStar _ _ =>
            obtain ⟨rfl, hc₃⟩ := (cosetStar_mem_secantLine_eq_iff h.le_star).mp h₂₁
            exact False.elim (hp (congrArg (KantorPoint.cosetStar _) (hc₁.trans hc₃.symm)))
          | elem _ => exact congrArg (KantorLine.secantLine _) (h₂₁.trans h₂₂.symm)
        | elem g₁ =>
          rw [elem_mem_secantLine_iff] at h₁₁ h₁₂; subst h₁₁; subst h₁₂
          cases p₂ with
          | infty => exact False.elim h₂₁
          | cosetStar _ _ =>
            obtain ⟨rfl, _⟩ := (cosetStar_mem_secantLine_mk_iff h.le_star).mp h₂₁
            obtain ⟨rfl, _⟩ := (cosetStar_mem_secantLine_mk_iff h.le_star).mp h₂₂; rfl
          | elem g₂ =>
            rw [elem_mem_secantLine_iff] at h₂₁ h₂₂
            have hi : i₁ = i₂ := by
              by_contra hne; rw [RightCoset.mk_eq_mk_iff] at h₂₁ h₂₂
              have hmem : g₁ * g₂⁻¹ ∈ A i₁ ⊓ A i₂ := ⟨h₂₁, h₂₂⟩
              rw [h.inf_eq_bot hne, Subgroup.mem_bot, mul_inv_eq_one] at hmem
              exact hp (congrArg KantorPoint.elem hmem)
            subst hi; rfl

private lemma exists_proj_secant_one (h : IsKantorFamily A AStar) {i : J}
    {p : KantorPoint A AStar} (hpl : p ∉ KantorLine.secantLine i (RightCoset.mk (A i) 1)) :
    ∃ q : KantorPoint A AStar, ∃ m : KantorLine A AStar,
      p ∈ m ∧ q ∈ m ∧ q ∈ KantorLine.secantLine i (RightCoset.mk (A i) 1) ∧
      ∀ q' m', p ∈ m' → q' ∈ m' →
        q' ∈ KantorLine.secantLine i (RightCoset.mk (A i) 1) → m' = m := by
  cases p with
  | infty =>
    refine ⟨.cosetStar i (RightCoset.mk (AStar i) 1), .radialLine i,
      trivial, rfl, ⟨rfl, 1, rfl, rfl⟩, fun q' m' hpm' hq'm' hq'l ↦ ?_⟩
    cases m' with
    | secantLine _ _ => exact False.elim hpm'
    | radialLine _ =>
      cases q' <;> [exact False.elim hq'l; skip; exact False.elim hq'm']
      cases hq'm'; obtain ⟨rfl, _⟩ := (cosetStar_mem_secantLine_mk_iff h.le_star).mp hq'l; rfl
  | cosetStar j cj =>
    revert hpl; refine RightCoset.induction_on cj fun g₁ hpl ↦ ?_
    by_cases hji : j = i
    · subst hji
      refine ⟨.cosetStar j (RightCoset.mk (AStar j) 1), .radialLine j, rfl, rfl,
        ⟨rfl, 1, rfl, rfl⟩, fun q' m' hpm' hq'm' hq'l ↦ ?_⟩
      cases m' with
      | radialLine _ => exact congrArg KantorLine.radialLine hpm'.symm
      | secantLine _ ck =>
        obtain ⟨rfl, hx⟩ := (cosetStar_mem_secantLine_eq_iff h.le_star).mp hpm'
        cases q' with
        | infty => exact False.elim hq'm'
        | cosetStar _ _ =>
          obtain ⟨rfl, hc₁⟩ := (cosetStar_mem_secantLine_eq_iff h.le_star).mp hq'm'
          obtain ⟨_, hc₂⟩ := (cosetStar_mem_secantLine_mk_iff h.le_star).mp hq'l
          exact False.elim (hpl ((cosetStar_mem_secantLine_mk_iff h.le_star).mpr
            ⟨rfl, hx.trans (hc₁.symm.trans hc₂)⟩))
        | elem g =>
          rw [elem_mem_secantLine_iff] at hq'm' hq'l
          have hsx : mapRightCoset (h.le_star j) ck = RightCoset.mk (AStar j) g := by
            rw [hq'm', mapRightCoset_mk]
          have hs₀ : RightCoset.mk (AStar j) g = RightCoset.mk (AStar j) 1 := by
            simpa using congrArg (mapRightCoset (h.le_star j)) hq'l.symm
          exact False.elim (hpl ((cosetStar_mem_secantLine_mk_iff h.le_star).mpr
            ⟨rfl, hx.trans (hsx.trans hs₀)⟩))
    · obtain ⟨u, a, hu, ha, hmul, huniq⟩ := h.existsUnique_mul_star_self hji g₁
      refine ⟨.elem a, .secantLine j (RightCoset.mk (A j) a),
        ⟨rfl, a, rfl, RightCoset.mk_eq_mk_iff.mpr (by simpa [← hmul] using hu)⟩,
        rfl, RightCoset.mk_eq_mk_iff.mpr (by simpa using (A i).inv_mem ha),
        fun q' m' hpm' hq'm' hq'l ↦ ?_⟩
      cases m' with
      | radialLine _ =>
        cases hpm'; cases q' <;> [exact False.elim hq'l; skip; exact False.elim hq'm']
        cases hq'm'; exact False.elim (hji ((cosetStar_mem_secantLine_mk_iff h.le_star).mp hq'l).1)
      | secantLine _ ck =>
        obtain ⟨rfl, hx⟩ := (cosetStar_mem_secantLine_eq_iff h.le_star).mp hpm'
        cases q' with
        | infty => exact False.elim hq'm'
        | cosetStar _ _ =>
          obtain ⟨rfl, _⟩ := (cosetStar_mem_secantLine_eq_iff h.le_star).mp hq'm'
          exact False.elim (hji ((cosetStar_mem_secantLine_mk_iff h.le_star).mp hq'l).1)
        | elem g' =>
          rw [elem_mem_secantLine_iff] at hq'm' hq'l
          have hx_star : g₁ * g'⁻¹ ∈ AStar j :=
            RightCoset.mk_eq_mk_iff.mp (by rw [hq'm', mapRightCoset_mk] at hx; exact hx)
          have ha' : g' ∈ A i := by simpa using (A i).inv_mem (RightCoset.mk_eq_mk_iff.mp hq'l)
          obtain ⟨_, rfl⟩ := huniq (g₁ * g'⁻¹) g' hx_star ha' (by group)
          exact congrArg (KantorLine.secantLine j) hq'm'
  | elem g₁ =>
    have hg_not_mem : g₁ ∉ A i := fun hmem ↦ hpl (elem_mem_secantLine_iff.mpr
      (RightCoset.mk_eq_mk_iff.mpr (by simpa using (A i).inv_mem hmem)))
    have hcov : g₁ ∈ (AStar i : Set E) ∪ ⋃ j ≠ i, (A j : Set E) * (A i : Set E) := by
      rw [h.covering i]; trivial
    rcases hcov with hstar | hunion
    · refine ⟨.cosetStar i (RightCoset.mk (AStar i) 1), .secantLine i (RightCoset.mk (A i) g₁),
        rfl, ⟨rfl, g₁, rfl, (RightCoset.mk_eq_mk_iff.mpr (by simpa using hstar)).symm⟩,
        ⟨rfl, 1, rfl, rfl⟩, fun q' m' hpm' hq'm' hq'l ↦ ?_⟩
      cases m' with
      | radialLine _ => exact False.elim hpm'
      | secantLine k _ =>
        rw [elem_mem_secantLine_iff] at hpm'; subst hpm'
        cases q' with
        | infty => exact False.elim hq'm'
        | cosetStar _ _ =>
          obtain ⟨rfl, _⟩ := (cosetStar_mem_secantLine_mk_iff h.le_star).mp hq'm'
          obtain ⟨rfl, _⟩ := (cosetStar_mem_secantLine_mk_iff h.le_star).mp hq'l; rfl
        | elem g' =>
          rw [elem_mem_secantLine_iff] at hq'm' hq'l
          by_cases hki : k = i
          · subst hki; rfl
          · rw [RightCoset.mk_eq_mk_iff] at hq'm' hq'l
            have hbot : g₁ * g'⁻¹ ∈ AStar i ⊓ A k :=
              ⟨by simpa using (AStar i).mul_mem hstar (h.le_star i hq'l), hq'm'⟩
            rw [h.disjoint_star_self (Ne.symm hki), Subgroup.mem_bot, mul_inv_eq_one] at hbot
            subst hbot; exact False.elim (hg_not_mem (by simpa using (A i).inv_mem hq'l))
    · obtain ⟨j, hji, ⟨bj, hbj, ai, hai, hprod⟩⟩ := Set.mem_iUnion₂.mp hunion
      refine ⟨.elem ai, .secantLine j (RightCoset.mk (A j) g₁), rfl,
        RightCoset.mk_eq_mk_iff.mpr (by simpa [← hprod] using hbj),
        RightCoset.mk_eq_mk_iff.mpr (by simpa using (A i).inv_mem hai),
        fun q' m' hpm' hq'm' hq'l ↦ ?_⟩
      cases m' with
      | radialLine _ => exact False.elim hpm'
      | secantLine k _ =>
        rw [elem_mem_secantLine_iff] at hpm'; subst hpm'
        cases q' with
        | infty => exact False.elim hq'm'
        | cosetStar _ _ =>
          obtain ⟨rfl, hc₁⟩ := (cosetStar_mem_secantLine_mk_iff h.le_star).mp hq'm'
          obtain ⟨rfl, hc₂⟩ := (cosetStar_mem_secantLine_mk_iff h.le_star).mp hq'l
          have hmem_inter : g₁ ∈ ((A j : Set E) * (A _ : Set E)) ∩ (AStar _ : Set E) :=
            ⟨⟨bj, hbj, ai, hai, hprod⟩,
              by simpa using RightCoset.mk_eq_mk_iff.mp (hc₁.symm.trans hc₂)⟩
          rw [h.mul_inter_star_subset hji] at hmem_inter; exact False.elim (hg_not_mem hmem_inter)
        | elem g' =>
          rw [elem_mem_secantLine_iff] at hq'm' hq'l
          by_cases hki : k = i
          · subst hki; exact False.elim (hpl (elem_mem_secantLine_iff.mpr (hq'l.trans hq'm'.symm)))
          · by_cases hkj : k = j
            · subst hkj; rfl
            · rw [RightCoset.mk_eq_mk_iff] at hq'm' hq'l
              have hai' : g' ∈ A i := by simpa using (A i).inv_mem hq'l
              obtain ⟨hbj_one, _, _⟩ := h.eq_one_of_mul_eq_mul_triple
                hki hji hkj hq'm' hbj hai' hai (by simpa using hprod.symm)
              rw [mul_inv_eq_one] at hbj_one; subst hbj_one; exact False.elim (hg_not_mem hai')

/-- **Anti-flag Unique Projection Theorem**: for every Kantor family `(A, AStar)` and every
anti-flag `p ∉ l` in `(KantorPoint A AStar, KantorLine A AStar)`, there exists a unique flag
`(q, m)` with `p ∈ m`, `q ∈ m`, and `q ∈ l`. -/
theorem existsUnique_projection (h : IsKantorFamily A AStar)
    {p : KantorPoint A AStar} {l : KantorLine A AStar} (hpl : p ∉ l) :
    ∃ q : KantorPoint A AStar, ∃ m : KantorLine A AStar,
      p ∈ m ∧ q ∈ m ∧ q ∈ l ∧
      ∀ q' : KantorPoint A AStar, ∀ m' : KantorLine A AStar,
        p ∈ m' → q' ∈ m' → q' ∈ l → q' = q ∧ m' = m := by
  let _ : PartialLinear (KantorPoint A AStar) (KantorLine A AStar) := partialLinear h
  suffices hcore : ∃ q m, p ∈ m ∧ q ∈ m ∧ q ∈ l ∧ ∀ q' m', p ∈ m' → q' ∈ m' → q' ∈ l → m' = m by
    obtain ⟨q, m, hpm, hqm, hql, hm_uniq⟩ := hcore
    refine ⟨q, m, hpm, hqm, hql, fun q' m' hpm' hq'm' hq'l ↦ ?_⟩
    have hm_eq := hm_uniq q' m' hpm' hq'm' hq'l; subst hm_eq
    exact ⟨PartialLinear.eq_of_ne_line (fun hml ↦ hpl (by rwa [← hml])) hq'm' hqm hq'l hql, rfl⟩
  cases l with
  | radialLine i =>
    cases p with
    | infty => exact False.elim (hpl trivial)
    | cosetStar j _ =>
      have hji : j ≠ i := hpl
      refine ⟨.infty, .radialLine j, rfl, trivial, trivial, fun q' m' hpm' hq'm' hq'l ↦ ?_⟩
      cases m' with
      | radialLine _ => exact congrArg KantorLine.radialLine hpm'.symm
      | secantLine _ _ =>
        obtain ⟨rfl, _⟩ := (cosetStar_mem_secantLine_eq_iff h.le_star).mp hpm'
        cases q' <;> [exact False.elim hq'm'; skip; exact False.elim hq'l]
        cases hq'l
        exact False.elim (hji ((cosetStar_mem_secantLine_eq_iff h.le_star).mp hq'm').1.symm)
    | elem g =>
      refine ⟨.cosetStar i (RightCoset.mk (AStar i) g), .secantLine i (RightCoset.mk (A i) g),
        rfl, ⟨rfl, g, rfl, rfl⟩, rfl, fun q' m' hpm' hq'm' hq'l ↦ ?_⟩
      cases m' with
      | radialLine _ => exact False.elim hpm'
      | secantLine _ _ =>
        rw [elem_mem_secantLine_iff] at hpm'; subst hpm'
        cases q' <;> [exact False.elim hq'm'; skip; exact False.elim hq'l]
        cases hq'l; obtain ⟨rfl, _⟩ := (cosetStar_mem_secantLine_mk_iff h.le_star).mp hq'm'; rfl
  | secantLine i c =>
    revert hpl; refine RightCoset.induction_on c fun g₀ hpl ↦ ?_
    have hpl1 : mulRightPoint A AStar g₀⁻¹ p ∉ KantorLine.secantLine i (RightCoset.mk (A i) 1) :=
      fun hm ↦ hpl (by simpa using mulRight_mem_imp g₀ hm)
    obtain ⟨q₁, m₁, hpm₁, hq₁m₁, hq₁l₁, hm₁_uniq⟩ := exists_proj_secant_one h hpl1
    refine ⟨mulRightPoint A AStar g₀ q₁, mulRightLine A AStar g₀ m₁,
      by simpa using mulRight_mem_imp g₀ hpm₁, mulRight_mem_imp g₀ hq₁m₁,
      by simpa using mulRight_mem_imp g₀ hq₁l₁, fun q' m' hpm' hq'm' hq'l ↦ ?_⟩
    have hm' := hm₁_uniq (mulRightPoint A AStar g₀⁻¹ q') (mulRightLine A AStar g₀⁻¹ m')
      (mulRight_mem_imp g₀⁻¹ hpm') (mulRight_mem_imp g₀⁻¹ hq'm')
      (by simpa using mulRight_mem_imp g₀⁻¹ hq'l)
    simpa using congrArg (mulRightLine A AStar g₀) hm'

/-- Every line in the coset geometry of a Kantor family contains at least three distinct points. -/
theorem exists_three_points_mem (h : IsKantorFamily A AStar) (l : KantorLine A AStar) :
    ∃ p₁ p₂ p₃ : KantorPoint A AStar,
      p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  classical
  cases l with
  | radialLine i =>
    obtain ⟨i₀, j₀, _, hi₀j₀, _, _⟩ := h.exists_three_ne
    obtain ⟨m, hmi⟩ : ∃ m : J, m ≠ i :=
      if hm : i₀ = i then ⟨j₀, fun hj ↦ hi₀j₀ (hm.trans hj.symm)⟩ else ⟨i₀, hm⟩
    obtain ⟨a, ha, ha1⟩ := h.exists_ne_one_mem m
    refine ⟨.infty, .cosetStar i (RightCoset.mk (AStar i) 1),
      .cosetStar i (RightCoset.mk (AStar i) a), trivial, rfl, rfl, by simp, by simp, fun heq ↦ ?_⟩
    have hcos := KantorPoint.cosetStar.inj heq
    rw [heq_eq_eq, RightCoset.mk_eq_mk_iff] at hcos
    have ha_bot : a ∈ AStar i ⊓ A m := ⟨by simpa using (AStar i).inv_mem hcos.2, ha⟩
    rw [h.disjoint_star_self hmi.symm, Subgroup.mem_bot] at ha_bot; exact ha1 ha_bot
  | secantLine i c =>
    refine RightCoset.induction_on c fun g ↦ ?_
    obtain ⟨a, ha, ha1⟩ := h.exists_ne_one_mem i
    refine ⟨.cosetStar i (RightCoset.mk (AStar i) g), .elem g, .elem (a * g),
      ⟨rfl, g, rfl, rfl⟩, rfl, (RightCoset.mk_mul_of_mem ha g).symm, by simp, by simp, fun heq ↦ ?_⟩
    exact ha1 (mul_right_cancel (by simpa using KantorPoint.elem.inj heq : 1 * g = a * g)).symm

/-- Every point in the coset geometry of a Kantor family lies on at least three distinct lines. -/
theorem exists_three_lines_mem (h : IsKantorFamily A AStar) (p : KantorPoint A AStar) :
    ∃ l₁ l₂ l₃ : KantorLine A AStar,
      p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := by
  cases p with
  | infty =>
    obtain ⟨i, j, k, hij, hik, hjk⟩ := h.exists_three_ne
    exact ⟨.radialLine i, .radialLine j, .radialLine k, trivial, trivial, trivial,
      fun heq ↦ hij (KantorLine.radialLine.inj heq),
      fun heq ↦ hik (KantorLine.radialLine.inj heq),
      fun heq ↦ hjk (KantorLine.radialLine.inj heq)⟩
  | cosetStar i c =>
    refine RightCoset.induction_on c fun g ↦ ?_
    obtain ⟨u, hu_star, hu_not_A⟩ := h.exists_mem_star_not_mem i
    refine ⟨.radialLine i, .secantLine i (RightCoset.mk (A i) g),
      .secantLine i (RightCoset.mk (A i) (u * g)), rfl, ⟨rfl, g, rfl, rfl⟩,
      ⟨rfl, u * g, rfl, (RightCoset.mk_mul_of_mem hu_star g).symm⟩, by simp, by simp, fun heq ↦ ?_⟩
    have hcos := KantorLine.secantLine.inj heq
    rw [heq_eq_eq, RightCoset.mk_eq_mk_iff] at hcos
    have hu_inv : u⁻¹ ∈ A i := by
      have h2 := hcos.2; have h3 : g * (u * g)⁻¹ = u⁻¹ := by group
      rwa [h3] at h2
    exact hu_not_A (inv_inv u ▸ (A i).inv_mem hu_inv)
  | elem g =>
    obtain ⟨i, j, k, hij, hik, hjk⟩ := h.exists_three_ne
    exact ⟨.secantLine i (RightCoset.mk (A i) g), .secantLine j (RightCoset.mk (A j) g),
      .secantLine k (RightCoset.mk (A k) g), rfl, rfl, rfl,
      fun heq ↦ hij (KantorLine.secantLine.inj heq).1,
      fun heq ↦ hik (KantorLine.secantLine.inj heq).1,
      fun heq ↦ hjk (KantorLine.secantLine.inj heq).1⟩

end KantorFamily
end CosetGeometry

section STGQKantorFamily

variable {E J : Type*} [Group E]

/-- A **skew translation generalized quadrangle (STGQ) Kantor family** `(A, AStar)` with normal
symmetry subgroup `S : Subgroup E` (`[S.Normal]`): `IsKantorFamily A AStar` and
`AStar i = A i ⊔ S` for all `i : J`. -/
structure IsSTGQKantorFamily (A AStar : J → Subgroup E) (S : Subgroup E) [S.Normal] : Prop where
  /-- Underlying Kantor family axioms. -/
  isKantorFamily : IsKantorFamily A AStar
  /-- Each tangent partner `AStar i` is generated by `A i` and `S`. -/
  star_eq_sup : ∀ i : J, AStar i = A i ⊔ S

@[simp, grind =] lemma isSTGQKantorFamily_iff {A AStar : J → Subgroup E} {S : Subgroup E}
    [S.Normal] :
    IsSTGQKantorFamily A AStar S ↔ IsKantorFamily A AStar ∧ ∀ i : J, AStar i = A i ⊔ S :=
  ⟨fun h ↦ ⟨h.isKantorFamily, h.star_eq_sup⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

namespace IsSTGQKantorFamily

section Structure

variable {A AStar : J → Subgroup E} {S : Subgroup E} [S.Normal]

/-- The symmetry subgroup `S` is contained in every tangent partner `AStar i`. -/
lemma le_star_S (h : IsSTGQKantorFamily A AStar S) (i : J) : S ≤ AStar i := by
  rw [h.star_eq_sup i]; exact le_sup_right

lemma mem_star_iff_exists_mul (h : IsSTGQKantorFamily A AStar S) {i : J} {x : E} :
    x ∈ AStar i ↔ ∃ a ∈ A i, ∃ s ∈ S, a * s = x := by
  change x ∈ (AStar i : Set E) ↔ _
  rw [h.star_eq_sup i, Subgroup.mul_normal (A i) S, Set.mem_mul]
  exact ⟨fun ⟨a, ha, s, hs, hmul⟩ ↦ ⟨a, ha, s, hs, hmul⟩,
    fun ⟨a, ha, s, hs, hmul⟩ ↦ ⟨a, ha, s, hs, hmul⟩⟩

/-- Every member `A i` intersects `S` trivially: `A i ⊓ S = ⊥`. -/
theorem disjoint_A_S (h : IsSTGQKantorFamily A AStar S) (i : J) : A i ⊓ S = ⊥ := by
  classical
  obtain ⟨i₀, j₀, _, hi₀j₀, _, _⟩ := h.isKantorFamily.exists_three_ne
  obtain ⟨j, hji⟩ : ∃ j : J, j ≠ i :=
    if heq : i₀ = i then ⟨j₀, fun hj ↦ hi₀j₀ (heq.trans hj.symm)⟩ else ⟨i₀, heq⟩
  exact eq_bot_iff.mpr ((inf_comm _ _).le.trans
    ((inf_le_inf_right (A i) (h.le_star_S j)).trans (h.isKantorFamily.disjoint_star_self hji).le))

/-- The symmetry subgroup `S` is nontrivial (`S ≠ ⊥`). -/
theorem nontrivial_S (h : IsSTGQKantorFamily A AStar S) : S ≠ ⊥ := by
  obtain ⟨i, _, _, _, _, _⟩ := h.isKantorFamily.exists_three_ne
  intro hbot; have hstar := h.star_eq_sup i; rw [hbot, sup_bot_eq] at hstar
  exact (h.isKantorFamily.strict_le_star i).ne hstar.symm

/-- For distinct indices `i ≠ j`, `AStar i ⊓ AStar j = S`. -/
theorem star_inf_star_eq (h : IsSTGQKantorFamily A AStar S) {i j : J} (hij : i ≠ j) :
    AStar i ⊓ AStar j = S := by
  refine le_antisymm (fun x ⟨hxi, hxj⟩ ↦ ?_) (le_inf (h.le_star_S i) (h.le_star_S j))
  obtain ⟨a, ha, s, hs, rfl⟩ := h.mem_star_iff_exists_mul.mp hxi
  have ha_star : a ∈ AStar j := by
    simpa [mul_assoc] using (AStar j).mul_mem hxj ((AStar j).inv_mem (h.le_star_S j hs))
  have ha_bot : a ∈ AStar j ⊓ A i := ⟨ha_star, ha⟩
  rw [h.isKantorFamily.disjoint_star_self hij.symm, Subgroup.mem_bot] at ha_bot
  simpa [ha_bot] using hs

/-- Quotient subgroup `T i := (AStar i) / S` in `E ⧸ S`. -/
def quotientSubgroup (AStar : J → Subgroup E) (S : Subgroup E) [S.Normal] (i : J) :
    Subgroup (E ⧸ S) := (AStar i).map (QuotientGroup.mk' S)

lemma mem_quotientSubgroup_mk_iff (h : IsSTGQKantorFamily A AStar S) {i : J} {g : E} :
    QuotientGroup.mk' S g ∈ quotientSubgroup AStar S i ↔ g ∈ AStar i := by
  simp only [quotientSubgroup, Subgroup.mem_map, QuotientGroup.mk'_apply]
  refine ⟨fun ⟨x, hx, heq⟩ ↦ ?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
  simpa [mul_assoc] using (AStar i).mul_mem hx (h.le_star_S i (QuotientGroup.eq.mp heq))

/-- Each quotient subgroup `(AStar i) / S` equals the image of `A i` in `E ⧸ S`. -/
lemma quotientSubgroup_eq_map_A (h : IsSTGQKantorFamily A AStar S) (i : J) :
    quotientSubgroup AStar S i = (A i).map (QuotientGroup.mk' S) := by
  refine le_antisymm ?_ (Subgroup.map_mono (h.isKantorFamily.le_star i))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, s, hs, rfl⟩ := h.mem_star_iff_exists_mul.mp hx
  have hs1 : QuotientGroup.mk' S s = 1 := (QuotientGroup.eq_one_iff s).mpr hs
  exact ⟨a, ha, by rw [map_mul, hs1, mul_one]⟩

/-- Every quotient subgroup `T i = (AStar i) / S` is nontrivial in `E ⧸ S`. -/
theorem quotientSubgroup_ne_bot (h : IsSTGQKantorFamily A AStar S) (i : J) :
    quotientSubgroup AStar S i ≠ ⊥ := by
  obtain ⟨a, ha, ha1⟩ := h.isKantorFamily.exists_ne_one_mem i
  intro hbot
  have hmem := (h.mem_quotientSubgroup_mk_iff).mpr (h.isKantorFamily.le_star i ha)
  rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
  have hbot_a : a ∈ A i ⊓ S := ⟨ha, hmem⟩
  rw [h.disjoint_A_S i, Subgroup.mem_bot] at hbot_a; exact ha1 hbot_a

/-- Distinct quotient subgroups `T i` and `T j` (`i ≠ j`) intersect trivially in `E ⧸ S`. -/
theorem quotientSubgroups_disjoint (h : IsSTGQKantorFamily A AStar S) {i j : J} (hij : i ≠ j) :
    quotientSubgroup AStar S i ⊓ quotientSubgroup AStar S j = ⊥ := by
  rw [eq_bot_iff]; intro q hq
  refine QuotientGroup.induction_on q (fun g ⟨hgi, hgj⟩ ↦ ?_) hq
  have hgS : g ∈ AStar i ⊓ AStar j :=
    ⟨(h.mem_quotientSubgroup_mk_iff).mp hgi, (h.mem_quotientSubgroup_mk_iff).mp hgj⟩
  rw [h.star_inf_star_eq hij] at hgS
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hgS)

/-- For distinct `i ≠ j`, `(T i) * (T j) = Set.univ` in `E ⧸ S`. -/
theorem quotientSubgroups_mul_eq_univ (h : IsSTGQKantorFamily A AStar S) {i j : J} (hij : i ≠ j) :
    (quotientSubgroup AStar S i : Set (E ⧸ S)) *
      (quotientSubgroup AStar S j : Set (E ⧸ S)) = Set.univ := by
  ext q; simp only [Set.mem_univ, iff_true]; refine QuotientGroup.induction_on q fun g ↦ ?_
  obtain ⟨u, a, hu, ha, hmul, _⟩ := h.isKantorFamily.existsUnique_mul_star_self hij g
  refine Set.mem_mul.mpr ⟨QuotientGroup.mk' S u, (h.mem_quotientSubgroup_mk_iff).mpr hu,
    QuotientGroup.mk' S a,
    (h.mem_quotientSubgroup_mk_iff).mpr (h.isKantorFamily.le_star j ha), ?_⟩
  rw [← map_mul, hmul, QuotientGroup.mk'_apply]

/-- Under projectivity (`⋃ i : J, (AStar i : Set E) = Set.univ`), the quotient subgroups `T i`
cover `E ⧸ S`. -/
theorem quotientSubgroups_iUnion_eq_univ (hproj : ⋃ i : J, (AStar i : Set E) = Set.univ) :
    ⋃ i : J, (quotientSubgroup AStar S i : Set (E ⧸ S)) = Set.univ := by
  ext q; simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
  refine QuotientGroup.induction_on q fun g ↦ ?_
  have hg : g ∈ ⋃ i : J, (AStar i : Set E) := by rw [hproj]; trivial
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg; exact ⟨i, g, hi, rfl⟩

end Structure

section TGQKill

open scoped IsMulCommutative

variable {A AStar : J → Subgroup E} {S : Subgroup E} [S.Normal]

/-- **General Product Representation of `S` in an STGQ Kantor Family**: every `s ∈ S` equals
`ai⁻¹ * am * aj` for some `i, j, m : J` and `ai ∈ A i`, `aj ∈ A j`, `am ∈ A m`. -/
theorem exists_inv_mul_mul_eq_of_mem_S (h : IsSTGQKantorFamily A AStar S) {s : E} (hs : s ∈ S) :
    ∃ i j m : J, ∃ ai ∈ A i, ∃ aj ∈ A j, ∃ am ∈ A m, s = ai⁻¹ * am * aj := by
  obtain ⟨i, j, _, hij, _, _⟩ := h.isKantorFamily.exists_three_ne
  obtain ⟨ai, hai, hai1⟩ := h.isKantorFamily.exists_ne_one_mem i
  have hnot_star : ai * s ∉ AStar j := fun hmem ↦ by
    have hS_mem : ai * s ∈ AStar i ⊓ AStar j :=
      ⟨(AStar i).mul_mem (h.isKantorFamily.le_star i hai) (h.le_star_S i hs), hmem⟩
    rw [h.star_inf_star_eq hij] at hS_mem
    have hai_S : ai ∈ S := by simpa [mul_assoc] using S.mul_mem hS_mem (S.inv_mem hs)
    have hai_bot : ai ∈ A i ⊓ S := ⟨hai, hai_S⟩
    rw [h.disjoint_A_S i, Subgroup.mem_bot] at hai_bot; exact hai1 hai_bot
  have hcov : ai * s ∈ (AStar j : Set E) ∪ ⋃ m ≠ j, (A m : Set E) * (A j : Set E) := by
    rw [h.isKantorFamily.covering j]; trivial
  rcases hcov with hstar | hunion
  · exact False.elim (hnot_star hstar)
  · obtain ⟨m, _, ⟨am, ham, aj, haj, hprod⟩⟩ := Set.mem_iUnion₂.mp hunion
    refine ⟨i, j, m, ai, hai, aj, haj, am, ham, ?_⟩
    calc s = ai⁻¹ * (ai * s) := by group
      _ = ai⁻¹ * (am * aj) := by rw [← hprod]
      _ = ai⁻¹ * am * aj := by group

/-- **Commutative Product Representation of `S` (TGQ Factorization)**: in an abelian group `E`
(`[IsMulCommutative E]`), every `s ∈ S` equals `am * aj * ai⁻¹` with `ai ∈ A i`, `aj ∈ A j`,
`am ∈ A m`. -/
theorem exists_mem_mul_mem_mul_inv_eq_of_mem_S [IsMulCommutative E]
    (h : IsSTGQKantorFamily A AStar S) {s : E} (hs : s ∈ S) :
    ∃ i j m : J, ∃ ai ∈ A i, ∃ aj ∈ A j, ∃ am ∈ A m, s = am * aj * ai⁻¹ := by
  obtain ⟨i, j, m, ai, hai, aj, haj, am, ham, heq⟩ := h.exists_inv_mul_mul_eq_of_mem_S hs
  exact ⟨i, j, m, ai, hai, aj, haj, am, ham, by rw [heq, mul_assoc, mul_comm ai⁻¹]⟩

/-- **Exponent-`n` TGQ Killing Theorem**: in an abelian group `E` (`[IsMulCommutative E]`), if
every `a ∈ A i` satisfies `a ^ n = 1`, then every `s ∈ S` satisfies `s ^ n = 1`. -/
theorem pow_eq_one_S_of_forall_pow_eq_one [IsMulCommutative E]
    (h : IsSTGQKantorFamily A AStar S) {n : ℕ} (hexp : ∀ i : J, ∀ a ∈ A i, a ^ n = 1) :
    ∀ s ∈ S, s ^ n = 1 := fun s hs ↦ by
  obtain ⟨i, j, m, ai, hai, aj, haj, am, ham, heq⟩ := h.exists_mem_mul_mem_mul_inv_eq_of_mem_S hs
  rw [heq, mul_pow, mul_pow, inv_pow, hexp m am ham, hexp j aj haj, hexp i ai hai]; simp

/-- In a projective STGQ Kantor family (`⋃ k : J, (AStar k : Set E) = Set.univ`), if every `A k`
is `n`-torsion-free (`n ≠ 0`), then `E ⧸ S` is `n`-torsion-free. -/
theorem torsionFree_quotient_of_projective (h : IsSTGQKantorFamily A AStar S)
    (hproj : ⋃ k : J, (AStar k : Set E) = Set.univ)
    (htfA : ∀ k : J, ∀ a ∈ A k, ∀ n : ℕ, n ≠ 0 → a ^ n = 1 → a = 1) :
    ∀ q : E ⧸ S, ∀ n : ℕ, n ≠ 0 → q ^ n = 1 → q = 1 := fun q n hn hqn ↦ by
  have huniv := quotientSubgroups_iUnion_eq_univ (S := S) hproj
  have hmem : q ∈ ⋃ k : J, (quotientSubgroup AStar S k : Set (E ⧸ S)) := by rw [huniv]; trivial
  obtain ⟨k, hqk⟩ := Set.mem_iUnion.mp hmem
  rw [h.quotientSubgroup_eq_map_A k, SetLike.mem_coe, Subgroup.mem_map] at hqk
  obtain ⟨a, ha, rfl⟩ := hqk
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hqn
  have han_bot : a ^ n ∈ A k ⊓ S := ⟨(A k).pow_mem ha n, hqn⟩
  rw [h.disjoint_A_S k, Subgroup.mem_bot] at han_bot
  rw [htfA k a ha n hn han_bot, map_one]

/-- **Sharp Projective Divisible TGQ Killing Theorem**: in an abelian group `E`
(`[IsMulCommutative E]`), if `(A, AStar)` is a projective STGQ Kantor family whose members `A k`
are torsion-free and `ℕ`-rootable, then `S` is `ℕ`-rootable (`IsRootableBy S ℕ`). -/
theorem instRootableBySOfForallRootableBy [IsMulCommutative E]
    (h : IsSTGQKantorFamily A AStar S) (hproj : ⋃ k : J, (AStar k : Set E) = Set.univ)
    (htfA : ∀ k : J, ∀ a ∈ A k, ∀ n : ℕ, n ≠ 0 → a ^ n = 1 → a = 1)
    (hroot : ∀ k : J, IsRootableBy (A k) ℕ) : IsRootableBy S ℕ where
  exists_root := fun ⟨s, hs⟩ {n} hn ↦ by
    obtain ⟨i, j, m, ai, hai, aj, haj, am, ham, heq⟩ := h.exists_mem_mul_mem_mul_inv_eq_of_mem_S hs
    obtain ⟨ri, hri⟩ := (hroot i).exists_root ⟨ai, hai⟩ hn
    obtain ⟨rj, hrj⟩ := (hroot j).exists_root ⟨aj, haj⟩ hn
    obtain ⟨rm, hrm⟩ := (hroot m).exists_root ⟨am, ham⟩ hn
    have hri' : (ri : E) ^ n = ai := congrArg Subtype.val hri
    have hrj' : (rj : E) ^ n = aj := congrArg Subtype.val hrj
    have hrm' : (rm : E) ^ n = am := congrArg Subtype.val hrm
    let x : E := (rm : E) * (rj : E) * (ri : E)⁻¹
    have hxn : x ^ n = s := by
      dsimp only [x]; rw [mul_pow, mul_pow, inv_pow, hrm', hrj', hri', ← heq]
    have hq_pow : (QuotientGroup.mk' S x) ^ n = 1 := by
      rw [← map_pow, hxn, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hs
    exact ⟨⟨x, (QuotientGroup.eq_one_iff x).mp
      (h.torsionFree_quotient_of_projective hproj htfA _ n hn hq_pow)⟩, Subtype.ext hxn⟩

/-- No `ℕ`-rootable group `G` is isomorphic to `Multiplicative ℤ`. -/
theorem not_mulEquiv_multiplicative_int_of_rootableBy {G : Type*} [Group G] [IsRootableBy G ℕ]
    (e : G ≃* Multiplicative ℤ) : False := by
  obtain ⟨g, hg⟩ := IsRootableBy.surjective_pow G ℕ (by decide : (2 : ℕ) ≠ 0)
    (e.symm (Multiplicative.ofAdd (1 : ℤ)))
  have hpow : g ^ 2 = e.symm (Multiplicative.ofAdd (1 : ℤ)) := hg
  have h2 : Multiplicative.toAdd (e (g * g)) = 1 := by
    rw [← sq, hpow, e.apply_symm_apply, toAdd_ofAdd]
  rw [map_mul, toAdd_mul] at h2; omega

/-- No group `G` of finite exponent `n ≥ 1` (`∀ g : G, g ^ n = 1`) is isomorphic to
`Multiplicative ℤ`. -/
theorem not_mulEquiv_multiplicative_int_of_pow_eq_one {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0)
    (hexp : ∀ g : G, g ^ n = 1) (e : G ≃* Multiplicative ℤ) : False := by
  have hpow : e (e.symm (Multiplicative.ofAdd (1 : ℤ)) ^ n) = 1 := by rw [hexp, map_one]
  rw [map_pow, e.apply_symm_apply] at hpow
  have hadd : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ) ^ n) = 0 := by
    rw [hpow, toAdd_one]
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at hadd
  exact hn (Int.ofNat_eq_zero.mp hadd)

end TGQKill

end IsSTGQKantorFamily
end STGQKantorFamily

section Witnesses

/-- Elementary abelian group `E = Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)` of order `8`. -/
abbrev W2Group : Type := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

/-- Symmetry subgroup `S = {(0, 0, z)}` (`C_2`) of the `W(2)` Kantor family in `W2Group`. -/
def w2Symmetry : Subgroup W2Group where
  carrier := {g | (Multiplicative.toAdd g).1 = 0 ∧ (Multiplicative.toAdd g).2.1 = 0}
  mul_mem' ha hb := by simp [toAdd_mul, ha.1, ha.2, hb.1, hb.2]
  one_mem' := by simp
  inv_mem' ha := by simp [ha.1, ha.2]

/-- Subgroups `A_0 = {(0, y, 0)}`, `A_1 = {(x, 0, 0)}`, `A_2 = {(x, x, x)}` in `W2Group`. -/
def w2Subgroup : Fin 3 → Subgroup W2Group
  | 0 => { carrier := {g | (Multiplicative.toAdd g).1 = 0 ∧ (Multiplicative.toAdd g).2.2 = 0}
           mul_mem' ha hb := by simp [toAdd_mul, ha.1, ha.2, hb.1, hb.2]
           one_mem' := by simp, inv_mem' ha := by simp [ha.1, ha.2] }
  | 1 => { carrier := {g | (Multiplicative.toAdd g).2.1 = 0 ∧ (Multiplicative.toAdd g).2.2 = 0}
           mul_mem' ha hb := by simp [toAdd_mul, ha.1, ha.2, hb.1, hb.2]
           one_mem' := by simp, inv_mem' ha := by simp [ha.1, ha.2] }
  | 2 => { carrier := {g | (Multiplicative.toAdd g).2.1 = (Multiplicative.toAdd g).1 ∧
                           (Multiplicative.toAdd g).2.2 = (Multiplicative.toAdd g).1}
           mul_mem' ha hb := by simp [toAdd_mul, ha.1, ha.2, hb.1, hb.2]
           one_mem' := by simp, inv_mem' ha := by simp [ha.1, ha.2] }

/-- Tangent subgroups `w2Star i := w2Subgroup i ⊔ w2Symmetry` of order `4` in `W2Group`. -/
def w2Star (i : Fin 3) : Subgroup W2Group := w2Subgroup i ⊔ w2Symmetry

lemma mem_w2Star_iff {i : Fin 3} {g : W2Group} :
    g ∈ w2Star i ↔ match i with
      | 0 => (Multiplicative.toAdd g).1 = 0
      | 1 => (Multiplicative.toAdd g).2.1 = 0
      | 2 => (Multiplicative.toAdd g).2.1 = (Multiplicative.toAdd g).1 := by
  change g ∈ ((w2Subgroup i ⊔ w2Symmetry : Subgroup W2Group) : Set W2Group) ↔ _
  rw [Subgroup.mul_normal (w2Subgroup i) w2Symmetry, Set.mem_mul]; fin_cases i
  · exact ⟨fun ⟨a, ha, s, hs, heq⟩ ↦ by subst heq; simp [toAdd_mul, ha.1, hs.1], fun hg ↦
      ⟨Multiplicative.ofAdd (0, (Multiplicative.toAdd g).2.1, 0), ⟨rfl, rfl⟩,
       Multiplicative.ofAdd (0, 0, (Multiplicative.toAdd g).2.2), ⟨rfl, rfl⟩,
       by ext <;> simp [hg]⟩⟩
  · exact ⟨fun ⟨a, ha, s, hs, heq⟩ ↦ by subst heq; simp [toAdd_mul, ha.1, hs.2], fun hg ↦
      ⟨Multiplicative.ofAdd ((Multiplicative.toAdd g).1, 0, 0), ⟨rfl, rfl⟩,
       Multiplicative.ofAdd (0, 0, (Multiplicative.toAdd g).2.2), ⟨rfl, rfl⟩,
       by ext <;> simp [hg]⟩⟩
  · exact ⟨fun ⟨a, ha, s, hs, heq⟩ ↦ by subst heq; simp [toAdd_mul, ha.1, hs.1, hs.2], fun hg ↦
      ⟨Multiplicative.ofAdd ((Multiplicative.toAdd g).1, (Multiplicative.toAdd g).1,
        (Multiplicative.toAdd g).1), ⟨rfl, rfl⟩,
       Multiplicative.ofAdd (0, 0, (Multiplicative.toAdd g).2.2 - (Multiplicative.toAdd g).1),
       ⟨rfl, rfl⟩, by ext <;> simp [hg]⟩⟩

private def w2Gen : Fin 3 → W2Group
  | 0 => Multiplicative.ofAdd (0, 1, 0)
  | 1 => Multiplicative.ofAdd (1, 0, 0)
  | 2 => Multiplicative.ofAdd (1, 1, 1)

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma mem_w2Subgroup_iff : ∀ (i : Fin 3) (g : W2Group),
    g ∈ w2Subgroup i ↔ g = 1 ∨ g = w2Gen i
  | 0, g => ⟨fun ⟨hx, hz⟩ ↦ (zmod2_eq_zero_or_one (Multiplicative.toAdd g).2.1).imp
      (fun hy ↦ by ext <;> simp [hx, hy, hz]) (fun hy ↦ by ext <;> simp [w2Gen, hx, hy, hz]),
      by rintro (rfl | rfl) <;> exact ⟨rfl, rfl⟩⟩
  | 1, g => ⟨fun ⟨hy, hz⟩ ↦ (zmod2_eq_zero_or_one (Multiplicative.toAdd g).1).imp
      (fun hx ↦ by ext <;> simp [hx, hy, hz]) (fun hx ↦ by ext <;> simp [w2Gen, hx, hy, hz]),
      by rintro (rfl | rfl) <;> exact ⟨rfl, rfl⟩⟩
  | 2, g => ⟨fun ⟨hy, hz⟩ ↦ (zmod2_eq_zero_or_one (Multiplicative.toAdd g).1).imp
      (fun hx ↦ by ext <;> simp [hx, hy, hz]) (fun hx ↦ by ext <;> simp [w2Gen, hx, hy, hz]),
      by rintro (rfl | rfl) <;> exact ⟨rfl, rfl⟩⟩

private lemma card_w2Subgroup : ∀ i : Fin 3, Nat.card (w2Subgroup i) = 2
  | 0 => (Nat.card_congr {
      toFun y := ⟨Multiplicative.ofAdd (0, y, 0), rfl, rfl⟩
      invFun a := (Multiplicative.toAdd a.val).2.1
      left_inv _ := rfl
      right_inv := fun ⟨_, h1, h2⟩ ↦ by ext <;> simp [h1, h2]
    }).symm.trans (Nat.card_zmod 2)
  | 1 => (Nat.card_congr {
      toFun x := ⟨Multiplicative.ofAdd (x, 0, 0), rfl, rfl⟩
      invFun a := (Multiplicative.toAdd a.val).1
      left_inv _ := rfl
      right_inv := fun ⟨_, h1, h2⟩ ↦ by ext <;> simp [h1, h2]
    }).symm.trans (Nat.card_zmod 2)
  | 2 => (Nat.card_congr {
      toFun x := ⟨Multiplicative.ofAdd (x, x, x), rfl, rfl⟩
      invFun a := (Multiplicative.toAdd a.val).1
      left_inv _ := rfl
      right_inv := fun ⟨_, h1, h2⟩ ↦ by ext <;> simp [h1, h2]
    }).symm.trans (Nat.card_zmod 2)

private lemma card_w2Star : ∀ i : Fin 3, Nat.card (w2Star i) = 2 * 2
  | 0 => (Nat.card_congr {
      toFun := fun q : ZMod 2 × ZMod 2 ↦
        ⟨Multiplicative.ofAdd (0, q.1, q.2), (mem_w2Star_iff (i := 0)).mpr rfl⟩
      invFun a := ((Multiplicative.toAdd a.val).2.1, (Multiplicative.toAdd a.val).2.2)
      left_inv _ := rfl
      right_inv := fun ⟨_, ha⟩ ↦ by
        have hx := (mem_w2Star_iff (i := 0)).mp ha; ext <;> simp [hx]
    }).symm.trans ((Nat.card_prod _ _).trans (by simp))
  | 1 => (Nat.card_congr {
      toFun := fun q : ZMod 2 × ZMod 2 ↦
        ⟨Multiplicative.ofAdd (q.1, 0, q.2), (mem_w2Star_iff (i := 1)).mpr rfl⟩
      invFun a := ((Multiplicative.toAdd a.val).1, (Multiplicative.toAdd a.val).2.2)
      left_inv _ := rfl
      right_inv := fun ⟨_, ha⟩ ↦ by
        have hy := (mem_w2Star_iff (i := 1)).mp ha; ext <;> simp [hy]
    }).symm.trans ((Nat.card_prod _ _).trans (by simp))
  | 2 => (Nat.card_congr {
      toFun := fun q : ZMod 2 × ZMod 2 ↦
        ⟨Multiplicative.ofAdd (q.1, q.1, q.2), (mem_w2Star_iff (i := 2)).mpr rfl⟩
      invFun a := ((Multiplicative.toAdd a.val).1, (Multiplicative.toAdd a.val).2.2)
      left_inv _ := rfl
      right_inv := fun ⟨_, ha⟩ ↦ by
        have hy := (mem_w2Star_iff (i := 2)).mp ha; ext <;> simp [hy]
    }).symm.trans ((Nat.card_prod _ _).trans (by simp))

private lemma w2_disjoint_star_self : ∀ {i j : Fin 3}, i ≠ j → w2Star i ⊓ w2Subgroup j = ⊥
  | 0, 0, hij | 1, 1, hij | 2, 2, hij => False.elim (hij rfl)
  | 0, 1, _ | 0, 2, _ => eq_bot_iff.mpr fun _ ⟨hgi, h1, h2⟩ ↦ Subgroup.mem_bot.mpr <| by
      have h0 := (mem_w2Star_iff (i := 0)).mp hgi; ext <;> simp [h0, h1, h2]
  | 1, 0, _ => eq_bot_iff.mpr fun _ ⟨hgi, h1, h2⟩ ↦ Subgroup.mem_bot.mpr <| by
      have h0 := (mem_w2Star_iff (i := 1)).mp hgi; ext <;> simp [h0, h1, h2]
  | 1, 2, _ => eq_bot_iff.mpr fun _ ⟨hgi, h1, h2⟩ ↦ Subgroup.mem_bot.mpr <| by
      have hx := h1.symm.trans ((mem_w2Star_iff (i := 1)).mp hgi); ext <;> simp [hx, h1, h2]
  | 2, 0, _ => eq_bot_iff.mpr fun _ ⟨hgi, h1, h2⟩ ↦ Subgroup.mem_bot.mpr <| by
      have hy := ((mem_w2Star_iff (i := 2)).mp hgi).trans h1; ext <;> simp [h1, hy, h2]
  | 2, 1, _ => eq_bot_iff.mpr fun _ ⟨hgi, h1, h2⟩ ↦ Subgroup.mem_bot.mpr <| by
      have hx := ((mem_w2Star_iff (i := 2)).mp hgi).symm.trans h1; ext <;> simp [hx, h1, h2]

private lemma w2_mul_inter_sub {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((w2Subgroup i : Set W2Group) * (w2Subgroup j : Set W2Group)) ∩
      (w2Subgroup k : Set W2Group) ⊆ {1} := by
  rintro x ⟨⟨a, ha, b, hb, hmul⟩, hc⟩; dsimp only at hmul; subst hmul; rw [Set.mem_singleton_iff]
  rcases (mem_w2Subgroup_iff i a).mp ha with rfl | rfl
  · rw [one_mul] at hc ⊢
    have hbot : b ∈ w2Star k ⊓ w2Subgroup j := ⟨(le_sup_left : w2Subgroup k ≤ w2Star k) hc, hb⟩
    rwa [w2_disjoint_star_self hjk.symm, Subgroup.mem_bot] at hbot
  · rcases (mem_w2Subgroup_iff j b).mp hb with rfl | rfl
    · rw [mul_one] at hc ⊢
      have hbot : w2Gen i ∈ w2Star k ⊓ w2Subgroup i :=
        ⟨(le_sup_left : w2Subgroup k ≤ w2Star k) hc, ha⟩
      rwa [w2_disjoint_star_self hik.symm, Subgroup.mem_bot] at hbot
    · exfalso
      have hc' : w2Gen i * w2Gen j = 1 ∨ w2Gen i * w2Gen j = w2Gen k :=
        (mem_w2Subgroup_iff k _).mp hc
      revert hij hik hjk hc'; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

/-- The symplectic `W(2)` family `(w2Subgroup, w2Star, w2Symmetry)` is an abelian projective STGQ
Kantor family of order `(2, 2)`. -/
theorem isSTGQKantorFamily_w2 : IsSTGQKantorFamily w2Subgroup w2Star w2Symmetry :=
  ⟨IsKantorFamily.of_finite (s := 2) (t := 2) (by omega) (by omega) (by simp)
    (by rw [Nat.card_eq_fintype_card]; decide) card_w2Subgroup card_w2Star (fun _ ↦ le_sup_left)
    w2_disjoint_star_self (fun hij hik hjk ↦ Set.Subset.antisymm (w2_mul_inter_sub hij hik hjk)
      (Set.singleton_subset_iff.mpr ⟨⟨1, one_mem _, 1, one_mem _, one_mul 1⟩, one_mem _⟩)),
   fun _ ↦ rfl⟩

/-- Projectivity of the `W(2)` Kantor family: `⋃ i : Fin 3, (w2Star i : Set W2Group) = Set.univ`. -/
theorem iUnion_w2Star_eq_univ : ⋃ i : Fin 3, (w2Star i : Set W2Group) = Set.univ := by
  ext g; simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
  rcases g with ⟨gx, gy, gz⟩; fin_cases gx <;> fin_cases gy
  · exact ⟨0, (mem_w2Star_iff (i := 0)).mpr rfl⟩
  · exact ⟨0, (mem_w2Star_iff (i := 0)).mpr rfl⟩
  · exact ⟨1, (mem_w2Star_iff (i := 1)).mpr rfl⟩
  · exact ⟨2, (mem_w2Star_iff (i := 2)).mpr rfl⟩

/-- The symmetry subgroup `w2Symmetry` is cyclic (`C_2`). -/
theorem isCyclic_w2Symmetry : IsCyclic w2Symmetry := by
  refine ⟨⟨Multiplicative.ofAdd (0, 0, 1), rfl, rfl⟩, fun ⟨g, hg1, hg2⟩ ↦ ?_⟩
  rcases g with ⟨gx, gy, gz⟩; change gx = 0 at hg1; change gy = 0 at hg2; subst hg1; subst hg2
  fin_cases gz <;> [exact ⟨0, Subtype.ext (Multiplicative.toAdd.injective (by simp; rfl))⟩;
    exact ⟨1, Subtype.ext (Multiplicative.toAdd.injective (by simp; rfl))⟩]

section HeisenbergWitness

variable (p : ℕ) [Fact p.Prime]

private lemma two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
  exact fun hdvd ↦ hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left
    (Fact.out : p.Prime).ne_one)

/-- Subgroup family `A : Option (ZMod p) → Subgroup (TauCeti.HeisenbergGroup (ZMod p))` for an odd
prime `p` (`hp2 : p ≠ 2`). -/
def heisenbergKantorA (hp2 : p ≠ 2) :
    Option (ZMod p) → Subgroup (TauCeti.HeisenbergGroup (ZMod p))
  | none => { carrier := {a | a.x = 0 ∧ a.z = 0}
              mul_mem' ha hb := by simp [ha.1, ha.2, hb.1, hb.2]
              one_mem' := by simp, inv_mem' ha := by simp [ha.1, ha.2] }
  | some t => {
      carrier := {a | a.y = t * a.x ∧ a.z = (2 : ZMod p)⁻¹ * t * a.x ^ 2}
      mul_mem' {a b} ha hb := by
        have hid := inv_mul_cancel₀ (two_ne_zero_zmod p hp2)
        refine ⟨by simp [ha.1, hb.1, mul_add], ?_⟩
        simp only [TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.mul_x, ha.2, hb.2, hb.1]
        have h2a : a.x * (t * b.x) = ((2 : ZMod p)⁻¹ * (2 : ZMod p)) * (t * a.x * b.x) := by
          rw [hid]; ring
        rw [h2a]; ring
      one_mem' := by simp
      inv_mem' {a} ha := by
        have hid := inv_mul_cancel₀ (two_ne_zero_zmod p hp2)
        refine ⟨by simp [ha.1], ?_⟩
        simp only [TauCeti.HeisenbergGroup.inv_z, TauCeti.HeisenbergGroup.inv_x, ha.2, ha.1]
        have h2a : a.x * (t * a.x) = ((2 : ZMod p)⁻¹ * (2 : ZMod p)) * (t * a.x ^ 2) := by
          rw [hid]; ring
        rw [h2a]; ring }

/-- Normal symmetry instance on `TauCeti.HeisenbergGroup.zAxis` via `zAxis_le_center`. -/
instance instNormalHeisenbergZAxis {R : Type*} [Ring R] :
    (TauCeti.HeisenbergGroup.zAxis (R := R)).Normal :=
  Subgroup.normal_of_le_center TauCeti.HeisenbergGroup.zAxis_le_center

/-- Tangent subgroup family `AStar i := heisenbergKantorA p hp2 i ⊔ zAxis` in
`TauCeti.HeisenbergGroup (ZMod p)`. -/
def heisenbergKantorAStar (hp2 : p ≠ 2) (i : Option (ZMod p)) :
    Subgroup (TauCeti.HeisenbergGroup (ZMod p)) :=
  heisenbergKantorA p hp2 i ⊔ TauCeti.HeisenbergGroup.zAxis

lemma mem_heisenbergKantorAStar_iff {hp2 : p ≠ 2} {i : Option (ZMod p)}
    {a : TauCeti.HeisenbergGroup (ZMod p)} :
    a ∈ heisenbergKantorAStar p hp2 i ↔ match i with
      | none => a.x = 0
      | some t => a.y = t * a.x := by
  change a ∈ ((heisenbergKantorA p hp2 i ⊔ TauCeti.HeisenbergGroup.zAxis : Subgroup _) : Set _) ↔ _
  rw [Subgroup.mul_normal (heisenbergKantorA p hp2 i)
    (TauCeti.HeisenbergGroup.zAxis (R := ZMod p)), Set.mem_mul]
  cases i with
  | none =>
    refine ⟨?_, fun hx ↦ ⟨⟨0, a.y, 0⟩, ⟨rfl, rfl⟩, ⟨0, 0, a.z⟩,
      TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩, by ext <;> simp [hx]⟩⟩
    rintro ⟨u, hu, z, hz, rfl⟩
    obtain ⟨hzx, _⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp hz; simp [hu.1, hzx]
  | some t =>
    refine ⟨?_, fun hy ↦ ⟨⟨a.x, t * a.x, (2 : ZMod p)⁻¹ * t * a.x ^ 2⟩, ⟨rfl, rfl⟩,
      ⟨0, 0, a.z - (2 : ZMod p)⁻¹ * t * a.x ^ 2⟩,
      TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩, by ext <;> simp [hy]⟩⟩
    rintro ⟨u, hu, z, hz, rfl⟩
    obtain ⟨hzx, hzy⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp hz; simp [hu.1, hzx, hzy]

private lemma card_heisenbergKantorA (hp2 : p ≠ 2) :
    ∀ i : Option (ZMod p), Nat.card (heisenbergKantorA p hp2 i) = p
  | none => (Nat.card_congr {
      toFun y := ⟨⟨0, y, 0⟩, rfl, rfl⟩
      invFun a := a.val.y
      left_inv _ := rfl
      right_inv := fun ⟨_, hx, hz⟩ ↦ by ext <;> simp [hx, hz]
    }).symm.trans (Nat.card_zmod p)
  | some t => (Nat.card_congr {
      toFun x := ⟨⟨x, t * x, (2 : ZMod p)⁻¹ * t * x ^ 2⟩, rfl, rfl⟩
      invFun a := a.val.x
      left_inv _ := rfl
      right_inv := fun ⟨_, hy, hz⟩ ↦ by ext <;> simp [hy, hz]
    }).symm.trans (Nat.card_zmod p)

private lemma card_heisenbergKantorAStar (hp2 : p ≠ 2) :
    ∀ i : Option (ZMod p), Nat.card (heisenbergKantorAStar p hp2 i) = p * p
  | none => (Nat.card_congr {
      toFun := fun q : ZMod p × ZMod p ↦
        ⟨⟨0, q.1, q.2⟩, (mem_heisenbergKantorAStar_iff p (i := none)).mpr rfl⟩
      invFun a := (a.val.y, a.val.z)
      left_inv _ := rfl
      right_inv := fun ⟨_, ha⟩ ↦ by
        have hx := (mem_heisenbergKantorAStar_iff p (i := none)).mp ha; ext <;> simp [hx]
    }).symm.trans ((Nat.card_prod _ _).trans (by simp))
  | some t => (Nat.card_congr {
      toFun := fun q : ZMod p × ZMod p ↦
        ⟨⟨q.1, t * q.1, q.2⟩, (mem_heisenbergKantorAStar_iff p (i := some t)).mpr rfl⟩
      invFun a := (a.val.x, a.val.z)
      left_inv _ := rfl
      right_inv := fun ⟨_, ha⟩ ↦ by
        have hy := (mem_heisenbergKantorAStar_iff p (i := some t)).mp ha; ext <;> simp [hy]
    }).symm.trans ((Nat.card_prod _ _).trans (by simp))

private lemma heisenberg_triple_sub (hp2 : p ≠ 2) {i j k : Option (ZMod p)}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((heisenbergKantorA p hp2 i : Set (TauCeti.HeisenbergGroup (ZMod p))) *
      (heisenbergKantorA p hp2 j : Set (TauCeti.HeisenbergGroup (ZMod p)))) ∩
      (heisenbergKantorA p hp2 k : Set (TauCeti.HeisenbergGroup (ZMod p))) ⊆ {1} := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  have hhalf : ∀ r : ZMod p, (2 : ZMod p) * ((2 : ZMod p)⁻¹ * r) = r := fun r ↦ by
    rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hparam : ∀ (u : Option (ZMod p)) (g : TauCeti.HeisenbergGroup (ZMod p)),
      g ∈ heisenbergKantorA p hp2 u →
        ∃ t : ZMod p, g.x = u.elim 0 (fun _ ↦ 1) * t ∧ g.y = u.elim 1 id * t ∧
          (2 : ZMod p) * g.z = g.x * g.y := by
    rintro (_ | s) g ⟨h1, h2'⟩
    · exact ⟨g.y, by simp [h1], by simp, by simp [h1, h2']⟩
    · refine ⟨g.x, by simp, by simpa using h1, ?_⟩
      rw [h2', mul_assoc (2 : ZMod p)⁻¹, hhalf, h1]; ring
  have hdet_ne : ∀ (u v : Option (ZMod p)), u ≠ v →
      u.elim 0 (fun _ ↦ (1 : ZMod p)) * v.elim 1 id -
        u.elim 1 id * v.elim 0 (fun _ ↦ (1 : ZMod p)) ≠ 0 := by
    rintro (_ | s) (_ | t) huv
    · exact False.elim (huv rfl)
    · simp
    · simp
    · simpa [sub_ne_zero] using fun h : t = s ↦ huv (congrArg some h.symm)
  rintro _ ⟨⟨a, ha, b, hb, rfl⟩, hc⟩; rw [Set.mem_singleton_iff]
  obtain ⟨ta, hax, hay, haz⟩ := hparam i a ha
  obtain ⟨tb, hbx, hby, hbz⟩ := hparam j b hb
  obtain ⟨tc, hcx, hcy, hcz⟩ := hparam k (a * b) hc
  simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z] at hcx hcy hcz
  have hcross : a.x * b.y - a.y * b.x = 0 := by
    have hd : (a.x * a.y + b.x * b.y + (2 : ZMod p) * (a.x * b.y)) -
        (a.x + b.x) * (a.y + b.y) = 0 := by
      have lhs : (2 : ZMod p) * (a.z + b.z + a.x * b.y) =
          a.x * a.y + b.x * b.y + (2 : ZMod p) * (a.x * b.y) := by
        calc (2 : ZMod p) * (a.z + b.z + a.x * b.y)
            = (2 : ZMod p) * a.z + (2 : ZMod p) * b.z + (2 : ZMod p) * (a.x * b.y) := by ring
          _ = a.x * a.y + b.x * b.y + (2 : ZMod p) * (a.x * b.y) := by rw [haz, hbz]
      rw [← lhs, ← hcz, sub_self]
    convert hd using 1; ring
  have htatb : ta * tb = 0 := by
    have h1 : (i.elim 0 (fun _ ↦ (1 : ZMod p)) * j.elim 1 id -
        i.elim 1 id * j.elim 0 (fun _ ↦ (1 : ZMod p))) * (ta * tb) = 0 := by
      rw [hax, hay, hbx, hby] at hcross; convert hcross using 1; ring
    exact (mul_eq_zero.mp h1).resolve_left (hdet_ne i j hij)
  have hta0 : ta = 0 := by
    rcases mul_eq_zero.mp htatb with rfl | rfl
    · rfl
    · have htatc : (i.elim 0 (fun _ ↦ (1 : ZMod p)) * k.elim 1 id -
          i.elim 1 id * k.elim 0 (fun _ ↦ (1 : ZMod p))) * ta = 0 := by
        have hcx' : i.elim 0 (fun _ ↦ (1 : ZMod p)) * ta =
            k.elim 0 (fun _ ↦ (1 : ZMod p)) * tc := by simpa [hax, hbx] using hcx
        have hcy' : i.elim 1 id * ta = k.elim 1 id * tc := by simpa [hay, hby] using hcy
        have hd := congrArg₂ (· - ·) (congrArg (· * k.elim 1 id) hcx')
          (congrArg (· * k.elim 0 (fun _ ↦ (1 : ZMod p))) hcy')
        have hd0 : i.elim 0 (fun _ ↦ (1 : ZMod p)) * ta * k.elim 1 id -
            i.elim 1 id * ta * k.elim 0 (fun _ ↦ (1 : ZMod p)) = 0 := hd.trans (by ring)
        convert hd0 using 1; ring
      exact (mul_eq_zero.mp htatc).resolve_left (hdet_ne i k hik)
  subst hta0
  have htb0 : tb = 0 := by
    have htbtc : (j.elim 0 (fun _ ↦ (1 : ZMod p)) * k.elim 1 id -
        j.elim 1 id * k.elim 0 (fun _ ↦ (1 : ZMod p))) * tb = 0 := by
      have hcx' : j.elim 0 (fun _ ↦ (1 : ZMod p)) * tb =
          k.elim 0 (fun _ ↦ (1 : ZMod p)) * tc := by simpa [hax, hbx] using hcx
      have hcy' : j.elim 1 id * tb = k.elim 1 id * tc := by simpa [hay, hby] using hcy
      have hd := congrArg₂ (· - ·) (congrArg (· * k.elim 1 id) hcx')
        (congrArg (· * k.elim 0 (fun _ ↦ (1 : ZMod p))) hcy')
      have hd0 : j.elim 0 (fun _ ↦ (1 : ZMod p)) * tb * k.elim 1 id -
          j.elim 1 id * tb * k.elim 0 (fun _ ↦ (1 : ZMod p)) = 0 := hd.trans (by ring)
      convert hd0 using 1; ring
    exact (mul_eq_zero.mp htbtc).resolve_left (hdet_ne j k hjk)
  subst htb0
  have haz0 : a.z = 0 := (mul_eq_zero.mp (by simpa [hax] using haz)).resolve_left h2
  have hbz0 : b.z = 0 := (mul_eq_zero.mp (by simpa [hbx] using hbz)).resolve_left h2
  ext <;> simp [hax, hay, haz0, hbx, hby, hbz0]

/-- **Odd-Prime Heisenberg `W(p)` STGQ Kantor Family**: for every odd prime `p` (`p ≠ 2`),
`(heisenbergKantorA p hp2, heisenbergKantorAStar p hp2, zAxis)` is a projective STGQ Kantor family
of order `(p, p)` in `TauCeti.HeisenbergGroup (ZMod p)`. -/
theorem isSTGQKantorFamily_heisenberg (hp2 : p ≠ 2) :
    IsSTGQKantorFamily (heisenbergKantorA p hp2) (heisenbergKantorAStar p hp2)
      (TauCeti.HeisenbergGroup.zAxis (R := ZMod p)) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  refine ⟨IsKantorFamily.of_finite (s := p) (t := p) hp1 hp1
    (by rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card])
    (by rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]; ring)
    (card_heisenbergKantorA p hp2) (card_heisenbergKantorAStar p hp2) (fun _ ↦ le_sup_left) ?_
    (fun hij hik hjk ↦ Set.Subset.antisymm (heisenberg_triple_sub p hp2 hij hik hjk)
      (Set.singleton_subset_iff.mpr ⟨⟨1, one_mem _, 1, one_mem _, one_mul 1⟩, one_mem _⟩)),
   fun _ ↦ rfl⟩
  intro i j hij; rw [eq_bot_iff]; intro a ⟨hai, haj⟩
  have hai' := (mem_heisenbergKantorAStar_iff p (i := i) (a := a)).mp hai; rw [Subgroup.mem_bot]
  cases i with
  | none =>
    cases j with
    | none => exact False.elim (hij rfl)
    | some _ => rcases haj with ⟨hy, hz⟩; ext <;> simp [hai', hy, hz]
  | some s =>
    cases j with
    | none => rcases haj with ⟨hx, hz⟩; ext <;> simp [hx, hai', hz]
    | some t =>
      rcases haj with ⟨hy, hz⟩
      have hdiff : (s - t) * a.x = 0 := by rw [sub_mul, ← hai', ← hy, sub_self]
      have hx : a.x = 0 := (mul_eq_zero.mp hdiff).resolve_left
        (sub_ne_zero.mpr fun h ↦ hij (congrArg some h))
      ext <;> simp [hx, hy, hz]

/-- Projectivity of the Heisenberg `W(p)` Kantor family. -/
theorem iUnion_heisenbergKantorAStar_eq_univ (hp2 : p ≠ 2) :
    ⋃ i : Option (ZMod p),
      (heisenbergKantorAStar p hp2 i : Set (TauCeti.HeisenbergGroup (ZMod p))) = Set.univ := by
  ext a; simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
  by_cases hx : a.x = 0
  · exact ⟨none, (mem_heisenbergKantorAStar_iff p (i := none)).mpr hx⟩
  · refine ⟨some (a.y * a.x⁻¹), (mem_heisenbergKantorAStar_iff p (i := some (a.y * a.x⁻¹))).mpr ?_⟩
    dsimp only; rw [mul_assoc, inv_mul_cancel₀ hx, mul_one]

/-- The symmetry subgroup `zAxis` of `TauCeti.HeisenbergGroup (ZMod p)` is cyclic of order `p`. -/
theorem isCyclic_heisenbergZAxis :
    IsCyclic (TauCeti.HeisenbergGroup.zAxis (R := ZMod p)) := by
  refine ⟨⟨⟨0, 0, 1⟩, TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  obtain ⟨hax, hay⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp ha
  refine ⟨a.z.val, Subtype.ext ?_⟩
  change (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup (ZMod p)) ^ (a.z.val : ℤ) = a
  rw [zpow_natCast, TauCeti.HeisenbergGroup.pow_eq]; ext <;> simp [hax, hay]

/-- `TauCeti.HeisenbergGroup (ZMod p)` is non-abelian for every prime `p`. -/
theorem not_isMulCommutative_heisenberg :
    ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod p)) := fun hcomm ↦ by
  have heq := @mul_comm' _ _ hcomm (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod p)) ⟨0, 1, 0⟩
  have hz := congrArg TauCeti.HeisenbergGroup.z heq; simp at hz

end HeisenbergWitness

/-- Specialization at `p = 3`: non-abelian projective STGQ Kantor family of order `(3, 3)` in
`TauCeti.HeisenbergGroup (ZMod 3)` with cyclic symmetry group `zAxis`. -/
theorem exists_nonabelian_projective_stgqKantorFamily :
    ∃ (A AStar : Option (ZMod 3) → Subgroup (TauCeti.HeisenbergGroup (ZMod 3))),
      IsSTGQKantorFamily A AStar TauCeti.HeisenbergGroup.zAxis ∧
      ⋃ i : Option (ZMod 3), (AStar i : Set (TauCeti.HeisenbergGroup (ZMod 3))) = Set.univ ∧
      IsCyclic (TauCeti.HeisenbergGroup.zAxis (R := ZMod 3)) ∧
      ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod 3)) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨heisenbergKantorA 3 (by decide), heisenbergKantorAStar 3 (by decide),
    isSTGQKantorFamily_heisenberg 3 (by decide),
    iUnion_heisenbergKantorAStar_eq_univ 3 (by decide),
    isCyclic_heisenbergZAxis 3, not_isMulCommutative_heisenberg 3⟩

/-- Negative witness on `[Nontrivial] W2Group`: a 2-element index family fails `IsKantorFamily`. -/
theorem not_isKantorFamily_finTwo (A AStar : Fin 2 → Subgroup W2Group) :
    ¬ IsKantorFamily A AStar := by
  rintro ⟨⟨i, j, k, hij, hik, hjk⟩, _, _, _, _, _, _, _⟩
  revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

/-- Coplanar triple of subgroups `{(0, y, 0)}, {(x, 0, 0)}, {(x, x, 0)}` in `W2Group` violating
`disjoint_mul_triple`. -/
def w2CoplanarSubgroup : Fin 3 → Subgroup W2Group
  | 0 => w2Subgroup 0
  | 1 => w2Subgroup 1
  | 2 => { carrier := {g | (Multiplicative.toAdd g).2.1 = (Multiplicative.toAdd g).1 ∧
                           (Multiplicative.toAdd g).2.2 = 0}
           mul_mem' ha hb := by simp [toAdd_mul, ha.1, ha.2, hb.1, hb.2]
           one_mem' := by simp, inv_mem' ha := by simp [ha.1, ha.2] }

/-- Negative witness on `[Nontrivial] W2Group`: `w2CoplanarSubgroup` fails `IsKantorFamily`. -/
theorem not_isKantorFamily_coplanarTriple (AStar : Fin 3 → Subgroup W2Group) :
    ¬ IsKantorFamily w2CoplanarSubgroup AStar := fun h ↦ by
  have hmem : Multiplicative.ofAdd (1, 1, 0) ∈
      ((w2CoplanarSubgroup 0 : Set W2Group) * (w2CoplanarSubgroup 1 : Set W2Group)) ∩
        (w2CoplanarSubgroup 2 : Set W2Group) :=
    ⟨⟨Multiplicative.ofAdd (0, 1, 0), ⟨rfl, rfl⟩,
      Multiplicative.ofAdd (1, 0, 0), ⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩⟩
  rw [h.disjoint_mul_triple (by decide) (by decide) (by decide), Set.mem_singleton_iff] at hmem
  exact one_ne_zero (congrArg (fun x ↦ (Multiplicative.toAdd x).1) hmem)

end Witnesses

end Configuration
