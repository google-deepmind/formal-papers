module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-Product Asymmetric Lovász Local Lemma

Elementary, division-free proof of the Asymmetric Lovász Local Lemma on finite product spaces
`α → β` under uniform counting probability. Used to construct graphical $C'(\lambda)$ labelings
of disjoint unions of large-girth expander graphs over a fixed finite alphabet.

## Main declarations

* `Finset.uniformProb`: normalized counting measure `|A| / |Ω|` on a finite type `Ω`.
* `Finset.card_inter_eq_mul_of_disjoint_support`: product-measure factorization for two
  predicates on `α → β` depending on disjoint coordinate sets `A, B ⊆ α`.
* `Finset.exists_forall_not_of_asymmetricLLL`: the finite-product Asymmetric Lovász Local Lemma.
-/

@[expose] public section

namespace Finset

section UniformProb

/-- Uniform counting probability of a predicate `P` on a finite type `Ω`, given as
`(Finset.univ.filter P).card / Fintype.card Ω` in `ℝ`. -/
noncomputable def uniformProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

@[simp] theorem uniformProb_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    uniformProb (fun _ : Ω ↦ True) = 1 := by
  simp [uniformProb, Fintype.card_ne_zero]

theorem uniformProb_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    0 ≤ uniformProb P := by
  unfold uniformProb
  positivity

theorem uniformProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ ω, P ω → Q ω) :
    uniformProb P ≤ uniformProb Q := by
  unfold uniformProb
  gcongr
  exact h _

theorem uniformProb_congr {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ ω, P ω ↔ Q ω) :
    uniformProb P = uniformProb Q :=
  le_antisymm (uniformProb_mono fun ω hω ↦ (h ω).mp hω)
    (uniformProb_mono fun ω hω ↦ (h ω).mpr hω)

theorem uniformProb_and_not {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop)
    [DecidablePred P] [DecidablePred Q] :
    uniformProb (fun ω ↦ ¬ P ω ∧ Q ω) =
      uniformProb Q - uniformProb (fun ω ↦ P ω ∧ Q ω) := by
  classical
  unfold uniformProb
  rw [← sub_div]
  congr 1
  have hdisj : Disjoint (Finset.univ.filter (fun ω ↦ ¬ P ω ∧ Q ω))
      (Finset.univ.filter (fun ω ↦ P ω ∧ Q ω)) := by
    rw [Finset.disjoint_left]
    intro ω h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact h1.1 h2.1
  have hunion : Finset.univ.filter (fun ω ↦ ¬ P ω ∧ Q ω) ∪
      Finset.univ.filter (fun ω ↦ P ω ∧ Q ω) = Finset.univ.filter Q := by
    ext ω
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hcard : (Finset.univ.filter (fun ω ↦ ¬ P ω ∧ Q ω)).card +
      (Finset.univ.filter (fun ω ↦ P ω ∧ Q ω)).card = (Finset.univ.filter Q).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcast : ((Finset.univ.filter (fun ω ↦ ¬ P ω ∧ Q ω)).card : ℝ) +
      ((Finset.univ.filter (fun ω ↦ P ω ∧ Q ω)).card : ℝ) =
      ((Finset.univ.filter Q).card : ℝ) := by
    exact_mod_cast hcard
  linarith

end UniformProb

section ProductIndependence

private def splitPiEquiv {α β : Type*} [DecidableEq α] (A : Finset α) :
    (α → β) ≃ ({a : α // a ∈ A} → β) × ({a : α // a ∉ A} → β) where
  toFun f := (fun a ↦ f a.val, fun a ↦ f a.val)
  invFun p a := if ha : a ∈ A then p.1 ⟨a, ha⟩ else p.2 ⟨a, ha⟩
  left_inv f := by
    funext a
    by_cases ha : a ∈ A <;> simp [ha]
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    apply Prod.ext <;> funext ⟨a, ha⟩ <;> simp [ha]

/-- Product factorization of counts on `α → β` for predicates depending on `A` and `Aᶜ`. -/
theorem card_inter_eq_mul_of_disjoint_support {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β]
    (A : Finset α) (P Q : (α → β) → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ f g, (∀ a ∈ A, f a = g a) → (P f ↔ P g))
    (hQ : ∀ f g, (∀ a, a ∉ A → f a = g a) → (Q f ↔ Q g)) :
    (Finset.univ.filter (fun f ↦ P f ∧ Q f)).card * Fintype.card (α → β) =
      (Finset.univ.filter P).card * (Finset.univ.filter Q).card := by
  classical
  let e := splitPiEquiv (β := β) A
  let P₁ : ({a : α // a ∈ A} → β) → Prop :=
    fun p₁ ↦ ∃ f : α → β, (∀ a : {a : α // a ∈ A}, f a.val = p₁ a) ∧ P f
  let Q₂ : ({a : α // a ∉ A} → β) → Prop :=
    fun p₂ ↦ ∃ f : α → β, (∀ a : {a : α // a ∉ A}, f a.val = p₂ a) ∧ Q f
  have hP_iff : ∀ f : α → β, P f ↔ P₁ (e f).1 := by
    intro f
    constructor
    · intro hf; exact ⟨f, fun _ ↦ rfl, hf⟩
    · rintro ⟨g, hg, hPg⟩
      exact (hP g f (fun a ha ↦ hg ⟨a, ha⟩)).mp hPg
  have hQ_iff : ∀ f : α → β, Q f ↔ Q₂ (e f).2 := by
    intro f
    constructor
    · intro hf; exact ⟨f, fun _ ↦ rfl, hf⟩
    · rintro ⟨g, hg, hQg⟩
      exact (hQ g f (fun a ha ↦ hg ⟨a, ha⟩)).mp hQg
  have hcard_PQ : (Finset.univ.filter (fun f ↦ P f ∧ Q f)).card =
      (Finset.univ.filter P₁).card * (Finset.univ.filter Q₂).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun f _ ↦ e f) ?_ ?_ ?_
    · intro f hf
      simp only [mem_filter, mem_univ, true_and, mem_product] at hf ⊢
      exact ⟨(hP_iff f).mp hf.1, (hQ_iff f).mp hf.2⟩
    · intro f₁ _ f₂ _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
      rw [hP_iff, hQ_iff, e.apply_symm_apply]
      exact hp
  have hcard_P : (Finset.univ.filter P).card =
      (Finset.univ.filter P₁).card * Fintype.card ({a : α // a ∉ A} → β) := by
    have h := Finset.card_product (Finset.univ.filter P₁)
      (Finset.univ : Finset ({a : α // a ∉ A} → β))
    rw [Finset.card_univ] at h
    rw [← h]
    refine Finset.card_bij (fun f _ ↦ e f) ?_ ?_ ?_
    · intro f hf
      simp only [mem_filter, mem_univ, true_and, mem_product, and_true] at hf ⊢
      exact (hP_iff f).mp hf
    · intro f₁ _ f₂ _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hp ⊢
      rw [hP_iff, e.apply_symm_apply]
      exact hp
  have hcard_Q : (Finset.univ.filter Q).card =
      Fintype.card ({a : α // a ∈ A} → β) * (Finset.univ.filter Q₂).card := by
    have h := Finset.card_product (Finset.univ : Finset ({a : α // a ∈ A} → β))
      (Finset.univ.filter Q₂)
    rw [Finset.card_univ] at h
    rw [← h]
    refine Finset.card_bij (fun f _ ↦ e f) ?_ ?_ ?_
    · intro f hf
      simp only [mem_filter, mem_univ, true_and, mem_product, true_and] at hf ⊢
      exact (hQ_iff f).mp hf
    · intro f₁ _ f₂ _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
      rw [hQ_iff, e.apply_symm_apply]
      exact hp
  have hcard_tot : Fintype.card (α → β) =
      Fintype.card ({a : α // a ∈ A} → β) * Fintype.card ({a : α // a ∉ A} → β) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  rw [hcard_PQ, hcard_P, hcard_Q, hcard_tot]
  ring

theorem uniformProb_and_eq_mul_of_disjoint_support {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
    (A : Finset α) (P Q : (α → β) → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ f g, (∀ a ∈ A, f a = g a) → (P f ↔ P g))
    (hQ : ∀ f g, (∀ a, a ∉ A → f a = g a) → (Q f ↔ Q g)) :
    uniformProb (fun f ↦ P f ∧ Q f) = uniformProb P * uniformProb Q := by
  unfold uniformProb
  have hpos : (Fintype.card (α → β) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h := card_inter_eq_mul_of_disjoint_support A P Q hP hQ
  have hR : ((Finset.univ.filter (fun f ↦ P f ∧ Q f)).card : ℝ) * (Fintype.card (α → β) : ℝ) =
      ((Finset.univ.filter P).card : ℝ) * ((Finset.univ.filter Q).card : ℝ) := by
    exact_mod_cast h
  field_simp [hpos]
  linarith

end ProductIndependence

section AsymmetricLLL

private lemma prod_unit_le_one {I : Type*} (s : Finset I) (g : I → ℝ)
    (h0 : ∀ j ∈ s, 0 ≤ g j) (h1 : ∀ j ∈ s, g j ≤ 1) :
    ∏ j ∈ s, g j ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ g a := h0 a (Finset.mem_insert_self a t)
    have ha1 : g a ≤ 1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ j ∈ t, g j :=
      Finset.prod_nonneg fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj)
    have ht1 : ∏ j ∈ t, g j ≤ 1 :=
      ih (fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ h1 j (Finset.mem_insert_of_mem hj))
    nlinarith

/-- **Asymmetric Lovász Local Lemma** on finite product spaces `α → β`:
if each bad event `bad i` depends only on coordinates in `supp i`, has dependency neighborhood
`dep i` containing all `j ≠ i` whose support meets `supp i`, and satisfies
`uniformProb (bad i) ≤ x i * ∏ j ∈ dep i, (1 - x j)` for weights `x i ∈ [0, 1)`, then
the probability of avoiding all bad events is at least `∏ i, (1 - x i) > 0`. -/
theorem uniformProb_forall_not_ge_of_asymmetricLLL {α β I : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β] [Fintype I]
    (supp : I → Finset α)
    (bad : I → (α → β) → Prop) [∀ i, DecidablePred (bad i)]
    (dep : I → Finset I)
    (x : I → ℝ)
    (hloc : ∀ i f g, (∀ a ∈ supp i, f a = g a) → (bad i f ↔ bad i g))
    (hdep : ∀ i j, j ≠ i → j ∉ dep i → Disjoint (supp i) (supp j))
    (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∀ i, x i < 1)
    (hlll : ∀ i, uniformProb (bad i) ≤ x i * ∏ j ∈ dep i, (1 - x j)) :
    ∏ i : I, (1 - x i) ≤ uniformProb (fun f ↦ ∀ i : I, ¬ bad i f) := by
  classical
  let good : Finset I → (α → β) → Prop := fun S f ↦ ∀ j ∈ S, ¬ bad j f
  have h1mx_nonneg : ∀ j : I, 0 ≤ 1 - x j := fun j ↦ by linarith [hx1 j]
  have h1mx_le_one : ∀ j : I, 1 - x j ≤ 1 := fun j ↦ by linarith [hx0 j]
  have hmain : ∀ n : ℕ, ∀ S : Finset I, S.card ≤ n →
      (∀ T ⊆ S, (∏ j ∈ S \ T, (1 - x j)) * uniformProb (good T) ≤ uniformProb (good S)) ∧
      (∀ i ∉ S, uniformProb (fun f ↦ bad i f ∧ good S f) ≤ x i * uniformProb (good S)) := by
    intro n
    induction n with
    | zero =>
      intro S hScard
      have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hScard)
      subst hSempty
      constructor
      · intro T hT
        have hTe : T = ∅ := Finset.subset_empty.mp hT
        subst hTe
        simp
      · intro i _
        have hgood_empty : uniformProb (fun f ↦ bad i f ∧ good ∅ f) = uniformProb (bad i) :=
          uniformProb_congr fun f ↦ by simp [good]
        have hgood_true : uniformProb (good ∅) = 1 := by
          rw [uniformProb_congr (Q := fun _ ↦ True) (fun f ↦ by simp [good]), uniformProb_true]
        rw [hgood_empty, hgood_true, mul_one]
        have hprod_le : ∏ j ∈ dep i, (1 - x j) ≤ 1 :=
          prod_unit_le_one (dep i) (fun j ↦ 1 - x j)
            (fun j _ ↦ h1mx_nonneg j) (fun j _ ↦ h1mx_le_one j)
        exact (hlll i).trans (mul_le_of_le_one_right (hx0 i) hprod_le)
    | succ n ih =>
      intro S hScard
      have hpart1 : ∀ T ⊆ S,
          (∏ j ∈ S \ T, (1 - x j)) * uniformProb (good T) ≤ uniformProb (good S) := by
        intro T hT
        by_cases hST : S \ T = ∅
        · have hTeq : T = S := Finset.Subset.antisymm hT (Finset.sdiff_eq_empty_iff_subset.mp hST)
          subst hTeq
          simp
        · obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hST
          have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
          have hjT : j ∉ T := (Finset.mem_sdiff.mp hj).2
          let S' := S.erase j
          have hS'card : S'.card ≤ n := by
            have := Finset.card_erase_of_mem hjS
            dsimp [S']
            omega
          have hTS' : T ⊆ S' := by
            intro k hk
            exact Finset.mem_erase.mpr ⟨fun hkj ↦ hjT (hkj ▸ hk), hT hk⟩
          have hjS' : j ∉ S' := Finset.notMem_erase j S
          have hih := ih S' hS'card
          have hstep1 := hih.2 j hjS'
          have hstep2 := hih.1 T hTS'
          have hgood_eq :
              uniformProb (fun f ↦ ¬ bad j f ∧ good S' f) = uniformProb (good S) := by
            refine uniformProb_congr fun f ↦ ?_
            constructor
            · rintro ⟨hjbad, hf'⟩ k hk
              by_cases hkj : k = j
              · exact hkj ▸ hjbad
              · exact hf' k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
            · intro hf
              exact ⟨hf j hjS, fun k hk ↦ hf k (Finset.mem_of_mem_erase hk)⟩
          have hdiff : S \ T = insert j (S' \ T) := by
            ext k
            simp only [mem_sdiff, mem_insert, S', mem_erase]
            constructor
            · rintro ⟨hkS, hkT⟩
              by_cases hkj : k = j
              · exact Or.inl hkj
              · exact Or.inr ⟨⟨hkj, hkS⟩, hkT⟩
            · rintro (rfl | ⟨⟨_, hkS⟩, hkT⟩)
              · exact ⟨hjS, hjT⟩
              · exact ⟨hkS, hkT⟩
          have hjnot : j ∉ S' \ T := fun h ↦ hjS' (Finset.mem_sdiff.mp h).1
          rw [hdiff, Finset.prod_insert hjnot, mul_assoc]
          calc
            (1 - x j) * ((∏ k ∈ S' \ T, (1 - x k)) * uniformProb (good T))
                ≤ (1 - x j) * uniformProb (good S') :=
                  mul_le_mul_of_nonneg_left hstep2 (h1mx_nonneg j)
            _ = uniformProb (good S') - x j * uniformProb (good S') := by ring
            _ ≤ uniformProb (good S') - uniformProb (fun f ↦ bad j f ∧ good S' f) := by
                  linarith
            _ = uniformProb (fun f ↦ ¬ bad j f ∧ good S' f) :=
                  (uniformProb_and_not (bad j) (good S')).symm
            _ = uniformProb (good S) := hgood_eq
      refine ⟨hpart1, ?_⟩
      intro i hiS
      let S₂ := S \ dep i
      have hS₂sub : S₂ ⊆ S := Finset.sdiff_subset
      have hSdiff : S \ S₂ = S ∩ dep i := by
        ext j
        simp only [S₂, mem_sdiff, mem_inter]
        tauto
      have hS₁sub : S \ S₂ ⊆ dep i := by
        rw [hSdiff]
        exact Finset.inter_subset_right
      have hgood_S₂_loc : ∀ f g : α → β,
          (∀ a, a ∉ supp i → f a = g a) → (good S₂ f ↔ good S₂ g) := by
        intro f g hfg
        apply forall₂_congr
        intro j hj
        have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
        have hjnotdep : j ∉ dep i := (Finset.mem_sdiff.mp hj).2
        have hjne : j ≠ i := fun h ↦ hiS (h ▸ hjS)
        have hdisj := hdep i j hjne hjnotdep
        have hiff := hloc j f g (fun a ha ↦ hfg a (Finset.disjoint_right.mp hdisj ha))
        exact not_congr hiff
      have hmono : uniformProb (fun f ↦ bad i f ∧ good S f) ≤
          uniformProb (fun f ↦ bad i f ∧ good S₂ f) := by
        refine uniformProb_mono fun f hf ↦ ⟨hf.1, fun j hj ↦ hf.2 j (hS₂sub hj)⟩
      have hindep : uniformProb (fun f ↦ bad i f ∧ good S₂ f) =
          uniformProb (bad i) * uniformProb (good S₂) :=
        uniformProb_and_eq_mul_of_disjoint_support (supp i) (bad i) (good S₂)
          (hloc i) hgood_S₂_loc
      have hprod_mono : ∏ j ∈ dep i, (1 - x j) ≤ ∏ j ∈ S \ S₂, (1 - x j) := by
        rw [← Finset.prod_sdiff hS₁sub]
        have hrem_le : ∏ j ∈ dep i \ (S \ S₂), (1 - x j) ≤ 1 :=
          prod_unit_le_one _ _ (fun j _ ↦ h1mx_nonneg j) (fun j _ ↦ h1mx_le_one j)
        have hbase_nn : 0 ≤ ∏ j ∈ S \ S₂, (1 - x j) :=
          Finset.prod_nonneg (fun j _ ↦ h1mx_nonneg j)
        calc
          (∏ j ∈ dep i \ (S \ S₂), (1 - x j)) * (∏ j ∈ S \ S₂, (1 - x j))
              ≤ 1 * (∏ j ∈ S \ S₂, (1 - x j)) :=
                mul_le_mul_of_nonneg_right hrem_le hbase_nn
          _ = ∏ j ∈ S \ S₂, (1 - x j) := one_mul _
      calc
        uniformProb (fun f ↦ bad i f ∧ good S f)
            ≤ uniformProb (fun f ↦ bad i f ∧ good S₂ f) := hmono
        _ = uniformProb (bad i) * uniformProb (good S₂) := hindep
        _ ≤ (x i * ∏ j ∈ dep i, (1 - x j)) * uniformProb (good S₂) :=
              mul_le_mul_of_nonneg_right (hlll i) (uniformProb_nonneg _)
        _ ≤ (x i * ∏ j ∈ S \ S₂, (1 - x j)) * uniformProb (good S₂) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hprod_mono (hx0 i))
                (uniformProb_nonneg _)
        _ = x i * ((∏ j ∈ S \ S₂, (1 - x j)) * uniformProb (good S₂)) := by ring
        _ ≤ x i * uniformProb (good S) :=
              mul_le_mul_of_nonneg_left (hpart1 S₂ hS₂sub) (hx0 i)
  have hfinal := (hmain (Fintype.card I) Finset.univ (by simp)).1 ∅ (Finset.empty_subset _)
  have hgood_empty : uniformProb (good ∅) = 1 := by
    rw [uniformProb_congr (Q := fun _ ↦ True) (fun f ↦ by simp [good]), uniformProb_true]
  have hgood_univ :
      uniformProb (good Finset.univ) = uniformProb (fun f ↦ ∀ i : I, ¬ bad i f) :=
    uniformProb_congr fun f ↦ by simp [good]
  rw [Finset.sdiff_empty, hgood_empty, mul_one, hgood_univ] at hfinal
  exact hfinal

/-- Existence form of the finite-product Asymmetric Lovász Local Lemma. -/
theorem exists_forall_not_of_asymmetricLLL {α β I : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β] [Finite I]
    (supp : I → Finset α)
    (bad : I → (α → β) → Prop) [∀ i, DecidablePred (bad i)]
    (dep : I → Finset I)
    (x : I → ℝ)
    (hloc : ∀ i f g, (∀ a ∈ supp i, f a = g a) → (bad i f ↔ bad i g))
    (hdep : ∀ i j, j ≠ i → j ∉ dep i → Disjoint (supp i) (supp j))
    (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∀ i, x i < 1)
    (hlll : ∀ i, uniformProb (bad i) ≤ x i * ∏ j ∈ dep i, (1 - x j)) :
    ∃ f : α → β, ∀ i : I, ¬ bad i f := by
  classical
  let instI : Fintype I := Fintype.ofFinite I
  have hge := @uniformProb_forall_not_ge_of_asymmetricLLL α β I _ _ _ _ instI
    supp bad _ dep x hloc hdep hx0 hx1 hlll
  have hpos : 0 < @Finset.prod I ℝ _ (@Finset.univ I instI) (fun i ↦ 1 - x i) :=
    Finset.prod_pos (fun i _ ↦ by linarith [hx1 i])
  have hprob_pos : 0 < uniformProb (fun f ↦ ∀ i : I, ¬ bad i f) := lt_of_lt_of_le hpos hge
  unfold uniformProb at hprob_pos
  have hcard_pos : 0 < (Finset.univ.filter (fun f : α → β ↦ ∀ i : I, ¬ bad i f)).card := by
    by_contra h
    have h0 : (Finset.univ.filter (fun f : α → β ↦ ∀ i : I, ¬ bad i f)).card = 0 :=
      Nat.eq_zero_of_not_pos h
    simp [h0] at hprob_pos
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨f, (Finset.mem_filter.mp hf).2⟩

end AsymmetricLLL

end Finset
