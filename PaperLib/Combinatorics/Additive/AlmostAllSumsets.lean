module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.Additive.Regularization
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Bollobás–Leader–Tiba Almost-All Sumset Regularization

This module proves the Bollobás–Leader–Tiba almost-all sumset regularization theorem in arbitrary
abelian groups: for every `lam > 0` and `ε > 0`, there exists a uniform sample size `C ≥ 1` such
that any nonempty equal-sized finite subsets `A, B` of an abelian group `G` contain `(1 - ε)`-dense
subsets `A' ⊆ A` and `B' ⊆ B` whose sumset with `C` independent uniform random samples from `B'`
recovers in expectation at least `min ((1 - ε) * #(A' + B')) (min (lam * #A) (lam * #B))` elements.

## Main declarations

* `Finset.exists_almost_all_subsets_random_add_ge`: asymmetric expectation form of the
  Bollobás–Leader–Tiba almost-all sumset regularization theorem.
* `Finset.exists_almost_all_subsets_add_ge`: asymmetric existential bounded-sumset corollary
  producing `B'' ⊆ B'` with `#B'' ≤ C` and `#(A' + B'') ≥ (1 - ε) * #(A' + B')`.
* `Finset.exists_almost_all_subset_random_add_ge`: symmetric single-subset expectation form.
* `Finset.exists_almost_all_subset_add_ge`: symmetric single-subset existential bounded-doubling
  corollary.

## References

* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Finset Pointwise

namespace Finset

section AlmostAllRegularization

private lemma card_le_card_add_of_nonempty {G : Type*} [AddGroup G] [DecidableEq G]
    {A B : Finset G} (hB : B.Nonempty) : #A ≤ #(A + B) := by
  obtain ⟨b, hb⟩ := hB
  refine (card_image_of_injective A (add_left_injective b)).symm.trans_le (card_le_card ?_)
  intro z hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
  exact add_mem_add ha hb

private lemma card_le_add_card_of_nonempty {G : Type*} [AddGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) : #B ≤ #(A + B) := by
  obtain ⟨a, ha⟩ := hA
  refine (card_image_of_injective B (add_right_injective a)).symm.trans_le (card_le_card ?_)
  intro z hz
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
  exact add_mem_add ha hb

private noncomputable def randomAddExp {G : Type*} [AddGroup G] [DecidableEq G]
    (A B : Finset G) (k : ℕ) : ℝ :=
  ((#B : ℝ) ^ k)⁻¹ * (∑ f : Fin k → ↥B, (#(A + Finset.univ.image (fun i ↦ (f i : G))) : ℝ))

private lemma randomAddExp_succ_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {B : Finset G} (hB : B.Nonempty) (k : ℕ) :
    randomAddExp A B (k + 1) - randomAddExp A B k =
      ((#B : ℝ) ^ k)⁻¹ *
        ∑ f : Fin k → ↥B,
          ((#B : ℝ)⁻¹ *
            ∑ b : ↥B,
              (#((A + {(b : G)}) \ (A + Finset.univ.image (fun i ↦ (f i : G)))) : ℝ)) := by
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  let e : ↥B × (Fin k → ↥B) ≃ (Fin (k + 1) → ↥B) := Fin.consEquiv (fun _ ↦ ↥B)
  have himg : ∀ (b : ↥B) (f : Fin k → ↥B),
      Finset.univ.image (fun i : Fin (k + 1) ↦ (e (b, f) i : G)) =
        insert (b : G) (Finset.univ.image (fun i : Fin k ↦ (f i : G))) := by
    intro b f
    ext x
    simp only [e, Fin.consEquiv_apply, mem_image, mem_univ, true_and, mem_insert,
      Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, eq_comm]
  have hterm : ∀ (b : ↥B) (f : Fin k → ↥B),
      (#(A + Finset.univ.image (fun i : Fin (k + 1) ↦ (e (b, f) i : G))) : ℝ) =
        (#(A + Finset.univ.image (fun i : Fin k ↦ (f i : G))) : ℝ) +
          (#((A + {(b : G)}) \ (A + Finset.univ.image (fun i : Fin k ↦ (f i : G)))) : ℝ) := by
    intro b f
    rw [himg b f, insert_eq, add_union, ← sdiff_union_self_eq_union,
      card_union_of_disjoint disjoint_sdiff_self_left, add_comm]
    push_cast
    rfl
  have hsum : (∑ g : Fin (k + 1) → ↥B,
        (#(A + Finset.univ.image (fun i ↦ (g i : G))) : ℝ)) =
      (#B : ℝ) * (∑ f : Fin k → ↥B, (#(A + Finset.univ.image (fun i ↦ (f i : G))) : ℝ)) +
        ∑ f : Fin k → ↥B, ∑ b : ↥B,
          (#((A + {(b : G)}) \ (A + Finset.univ.image (fun i ↦ (f i : G)))) : ℝ) := by
    rw [← Fintype.sum_equiv e
      (fun p ↦ (#(A + Finset.univ.image (fun i ↦ (e p i : G))) : ℝ))
      (fun g ↦ (#(A + Finset.univ.image (fun i ↦ (g i : G))) : ℝ))
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [← Finset.mul_sum, add_right_inj, Finset.sum_comm]
  rw [← Finset.mul_sum, randomAddExp, randomAddExp, hsum, pow_succ', mul_inv]
  generalize (∑ f : Fin k → ↥B, (#(A + Finset.univ.image (fun i ↦ (f i : G))) : ℝ)) = S₁
  generalize (∑ f : Fin k → ↥B,
    ∑ b : ↥B, (#((A + {(b : G)}) \ (A + Finset.univ.image (fun i ↦ (f i : G)))) : ℝ)) = S₂
  field_simp
  ring

private lemma randomAddExp_mono {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {B : Finset G} (hB : B.Nonempty) {m n : ℕ} (hmn : m ≤ n) :
    randomAddExp A B m ≤ randomAddExp A B n := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hmn]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · have hdiff : 0 ≤ randomAddExp A B (k + 1) - randomAddExp A B k := by
        rw [randomAddExp_succ_sub A hB k]; positivity
      exact (ih (Nat.lt_succ_iff.mp hlt)).trans (sub_nonneg.mp hdiff)

private lemma card_sdiff_nat_filter_le_of_sum_lt {G : Type*}
    (S₀ : Finset G) (p : G → ℕ) {ε' : ℝ} {m : ℕ}
    (hm : 0 < m) (hSm : #S₀ = m)
    (hsum : 48 * ((∑ x ∈ S₀, p x : ℕ) : ℝ) < ε' * (m : ℝ) ^ 2) :
    (1 - ε' / 4) * (#S₀ : ℝ) ≤ (#{x ∈ S₀ | 12 * p x ≤ m} : ℝ) := by
  classical
  let S₁ : Finset G := {x ∈ S₀ | 12 * p x ≤ m}
  have hS₁_sub : S₁ ⊆ S₀ := Finset.filter_subset _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbad_nat : #(S₀ \ S₁) * m ≤ 12 * ∑ x ∈ S₀, p x := by
    calc #(S₀ \ S₁) * m
        = ∑ _ ∈ S₀ \ S₁, m := by simp
      _ ≤ ∑ x ∈ S₀ \ S₁, (12 * p x) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [Finset.mem_sdiff] at hx
          exact (not_le.mp fun hle ↦ hx.2 (Finset.mem_filter.mpr ⟨hx.1, hle⟩)).le
      _ = 12 * ∑ x ∈ S₀ \ S₁, p x := (Finset.mul_sum _ _ _).symm
      _ ≤ 12 * ∑ x ∈ S₀, p x := Nat.mul_le_mul_left 12 (Finset.sum_le_sum_of_subset sdiff_subset)
  have hbad_real : (#(S₀ \ S₁) : ℝ) * (m : ℝ) ≤ 12 * ((∑ x ∈ S₀, p x : ℕ) : ℝ) := by
    exact_mod_cast hbad_nat
  have h4 : (4 * (#(S₀ \ S₁) : ℝ)) * (m : ℝ) ≤ (ε' * (m : ℝ)) * (m : ℝ) := by
    have hmul : (4 * (#(S₀ \ S₁) : ℝ)) * (m : ℝ) ≤ 48 * ((∑ x ∈ S₀, p x : ℕ) : ℝ) := by linarith
    have hsq : ε' * (m : ℝ) ^ 2 = (ε' * (m : ℝ)) * (m : ℝ) := by ring
    linarith
  have hdiff4 : 4 * (#(S₀ \ S₁) : ℝ) ≤ ε' * (m : ℝ) := le_of_mul_le_mul_right h4 hm_pos
  have hS₁_eq : (#S₁ : ℝ) = (#S₀ : ℝ) - (#(S₀ \ S₁) : ℝ) := by
    rw [Finset.card_sdiff_of_subset hS₁_sub, Nat.cast_sub (Finset.card_le_card hS₁_sub)]
    ring
  have hSm_real : (#S₀ : ℝ) = (m : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hSm
  rw [hS₁_eq, hSm_real]; linarith

private lemma card_add_le_of_dense_slices {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A A₁ B₁ C : Finset G}
    (hB₁_card : (7 / 8 : ℝ) * (#A : ℝ) ≤ (#B₁ : ℝ))
    (hA_deg : ∀ a ∈ A₁, (#(({a} + B₁) \ C) : ℝ) ≤ (1 / 12 : ℝ) * (#A : ℝ))
    (hB_deg : ∀ b ∈ B₁, (#((A + {b}) \ C) : ℝ) ≤ (1 / 12 : ℝ) * (#A : ℝ))
    (hn : 0 < (#A : ℝ)) :
    (#(A₁ + B₁) : ℝ) ≤ 4 * (#C : ℝ) ^ 3 / (#A : ℝ) ^ 2 := by
  let n : ℝ := (#A : ℝ)
  have hpaths : ∀ a ∈ A₁, ∀ b ∈ B₁,
      n ^ 2 / 4 ≤ (#{p ∈ B₁ ×ˢ A | a + p.1 ∈ C ∧ p.1 + p.2 ∈ C ∧ p.2 + b ∈ C} : ℝ) := by
    intro a ha b hb
    let B_good : Finset G := {b₁ ∈ B₁ | a + b₁ ∈ C}
    have hB_good_card : (3 / 4 : ℝ) * n ≤ (#B_good : ℝ) := by
      have hdiff_le : #(B₁ \ B_good) ≤ #(({a} + B₁) \ C) := by
        have hdiff_eq : B₁ \ B_good = {b₁ ∈ B₁ | a + b₁ ∉ C} := by
          ext b₁; simp only [B_good, mem_sdiff, mem_filter]; tauto
        rw [hdiff_eq]
        refine Finset.card_le_card_of_injOn (fun b₁ ↦ a + b₁) (fun b₁ hb₁ ↦ ?_)
          (fun _ _ _ _ h ↦ add_left_cancel h)
        rw [Finset.mem_coe, Finset.mem_filter] at hb₁
        exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
          ⟨Finset.add_mem_add (Finset.mem_singleton_self a) hb₁.1, hb₁.2⟩)
      have hdiff_real : (#(B₁ \ B_good) : ℝ) ≤ (1 / 12 : ℝ) * n :=
        (Nat.cast_le.mpr hdiff_le).trans (hA_deg a ha)
      have hB_good_eq : (#B_good : ℝ) = (#B₁ : ℝ) - (#(B₁ \ B_good) : ℝ) := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
          Nat.cast_sub (Finset.card_le_card (Finset.filter_subset _ _))]
        ring
      rw [hB_good_eq]; linarith
    have hA_good_card : ∀ b₁ ∈ B_good,
        (3 / 4 : ℝ) * n ≤ (#{a₂ ∈ A | b₁ + a₂ ∈ C ∧ a₂ + b ∈ C} : ℝ) := by
      intro b₁ hb₁
      have hb₁_B₁ : b₁ ∈ B₁ := (Finset.mem_filter.mp hb₁).1
      let A_bad₁ : Finset G := {a₂ ∈ A | b₁ + a₂ ∉ C}
      let A_bad₂ : Finset G := {a₂ ∈ A | a₂ + b ∉ C}
      have hbad₁_le : #A_bad₁ ≤ #((A + {b₁}) \ C) := by
        refine Finset.card_le_card_of_injOn (fun a₂ ↦ a₂ + b₁) (fun a₂ ha₂ ↦ ?_)
          (fun _ _ _ _ h ↦ add_right_cancel h)
        rw [Finset.mem_coe, Finset.mem_filter] at ha₂
        exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
          ⟨Finset.add_mem_add ha₂.1 (Finset.mem_singleton_self b₁),
            by simpa [add_comm] using ha₂.2⟩)
      have hbad₂_le : #A_bad₂ ≤ #((A + {b}) \ C) := by
        refine Finset.card_le_card_of_injOn (fun a₂ ↦ a₂ + b) (fun a₂ ha₂ ↦ ?_)
          (fun _ _ _ _ h ↦ add_right_cancel h)
        rw [Finset.mem_coe, Finset.mem_filter] at ha₂
        exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
          ⟨Finset.add_mem_add ha₂.1 (Finset.mem_singleton_self b), ha₂.2⟩)
      have hbad₁_real : (#A_bad₁ : ℝ) ≤ (1 / 12 : ℝ) * n :=
        (Nat.cast_le.mpr hbad₁_le).trans (hB_deg b₁ hb₁_B₁)
      have hbad₂_real : (#A_bad₂ : ℝ) ≤ (1 / 12 : ℝ) * n :=
        (Nat.cast_le.mpr hbad₂_le).trans (hB_deg b hb)
      have hcov_A : A ⊆ {a₂ ∈ A | b₁ + a₂ ∈ C ∧ a₂ + b ∈ C} ∪ A_bad₁ ∪ A_bad₂ := by
        intro a₂ ha₂
        by_cases h1 : b₁ + a₂ ∈ C
        · by_cases h2 : a₂ + b ∈ C
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨ha₂, h1, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha₂, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨ha₂, h1⟩))
      have hcard_sum : (#A : ℝ) ≤
          (#{a₂ ∈ A | b₁ + a₂ ∈ C ∧ a₂ + b ∈ C} : ℝ) + (#A_bad₁ : ℝ) + (#A_bad₂ : ℝ) := by
        have hnat : #A ≤ #{a₂ ∈ A | b₁ + a₂ ∈ C ∧ a₂ + b ∈ C} + #A_bad₁ + #A_bad₂ :=
          (Finset.card_le_card hcov_A).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        exact_mod_cast hnat
      linarith
    let pairs := B_good.biUnion fun b₁ ↦
      ({a₂ ∈ A | b₁ + a₂ ∈ C ∧ a₂ + b ∈ C}).image (fun a₂ ↦ (b₁, a₂))
    have hpairs_sub : pairs ⊆ {p ∈ B₁ ×ˢ A | a + p.1 ∈ C ∧ p.1 + p.2 ∈ C ∧ p.2 + b ∈ C} := by
      intro p hp
      obtain ⟨b₁, hb₁, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hp'
      rw [Finset.mem_filter] at hb₁ ha₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb₁.1, ha₂.1⟩,
        hb₁.2, ha₂.2.1, ha₂.2.2⟩
    have hpairs_card : n ^ 2 / 4 ≤ (#pairs : ℝ) := by
      have hdisj : (B_good : Set G).PairwiseDisjoint
          (fun b₁ ↦ ({a₂ ∈ A | b₁ + a₂ ∈ C ∧ a₂ + b ∈ C}).image (fun a₂ ↦ (b₁, a₂))) := by
        intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro p hp₁ hp₂
        obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨a₂, -, heq⟩ := Finset.mem_image.mp hp₂
        exact hne (Prod.ext_iff.mp heq).1.symm
      have hcard_eq : (#pairs : ℝ) =
          ∑ b₁ ∈ B_good, (#{a₂ ∈ A | b₁ + a₂ ∈ C ∧ a₂ + b ∈ C} : ℝ) := by
        have hnat : #pairs = ∑ b₁ ∈ B_good, #{a₂ ∈ A | b₁ + a₂ ∈ C ∧ a₂ + b ∈ C} := by
          dsimp [pairs]; rw [Finset.card_biUnion hdisj]
          exact Finset.sum_congr rfl fun b₁ _ ↦
            Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
        exact_mod_cast hnat
      calc n ^ 2 / 4
          ≤ ((3 / 4 : ℝ) * n) * ((3 / 4 : ℝ) * n) := by nlinarith
        _ ≤ (#B_good : ℝ) * ((3 / 4 : ℝ) * n) := by gcongr
        _ = ∑ _ ∈ B_good, ((3 / 4 : ℝ) * n) := by simp
        _ ≤ ∑ b₁ ∈ B_good, (#{a₂ ∈ A | b₁ + a₂ ∈ C ∧ a₂ + b ∈ C} : ℝ) :=
            Finset.sum_le_sum hA_good_card
        _ = (#pairs : ℝ) := hcard_eq.symm
    exact hpairs_card.trans (by exact_mod_cast Finset.card_le_card hpairs_sub)
  let repA : G → G := fun u ↦ if h : u ∈ A₁ + B₁ then (Finset.mem_add.mp h).choose else 0
  let repB : G → G := fun u ↦
    if h : u ∈ A₁ + B₁ then (Finset.mem_add.mp h).choose_spec.2.choose else 0
  have hrep_spec : ∀ u ∈ A₁ + B₁, repA u ∈ A₁ ∧ repB u ∈ B₁ ∧ repA u + repB u = u := by
    intro u hu
    dsimp [repA, repB]; simp only [hu, ↓reduceDIte]
    have hsp := (Finset.mem_add.mp hu).choose_spec
    exact ⟨hsp.1, hsp.2.choose_spec.1, hsp.2.choose_spec.2⟩
  let W_tri := {t ∈ (A₁ + B₁) ×ˢ (B₁ ×ˢ A) |
    repA t.1 + t.2.1 ∈ C ∧ t.2.1 + t.2.2 ∈ C ∧ t.2.2 + repB t.1 ∈ C}
  have hW_sub : W_tri.image
      (fun t : G × (G × G) ↦ (repA t.1 + t.2.1, t.2.1 + t.2.2, t.2.2 + repB t.1)) ⊆
      C ×ˢ C ×ˢ C := by
    rintro _ hc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc
    have hp' := (Finset.mem_filter.mp ht).2
    exact Finset.mem_product.mpr ⟨hp'.1, Finset.mem_product.mpr ⟨hp'.2.1, hp'.2.2⟩⟩
  have hW_inj : Set.InjOn
      (fun t : G × (G × G) ↦ (repA t.1 + t.2.1, t.2.1 + t.2.2, t.2.2 + repB t.1)) W_tri := by
    rintro ⟨u₁, b₁, a₁⟩ ht₁ ⟨u₂, b₂, a₂⟩ ht₂ heq
    dsimp only at heq
    have hu₁' : u₁ ∈ A₁ + B₁ := (Finset.mem_product.mp (Finset.mem_filter.mp ht₁).1).1
    have hu₂' : u₂ ∈ A₁ + B₁ := (Finset.mem_product.mp (Finset.mem_filter.mp ht₂).1).1
    have h1 : repA u₁ + b₁ = repA u₂ + b₂ := (Prod.ext_iff.mp heq).1
    have h2 : b₁ + a₁ = b₂ + a₂ := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1
    have h3 : a₁ + repB u₁ = a₂ + repB u₂ := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2
    have hu_eq : u₁ = u₂ := by
      calc u₁ = repA u₁ + repB u₁ := (hrep_spec u₁ hu₁').2.2.symm
        _ = (repA u₁ + b₁) - (b₁ + a₁) + (a₁ + repB u₁) := by abel
        _ = (repA u₂ + b₂) - (b₂ + a₂) + (a₂ + repB u₂) := by rw [h1, h2, h3]
        _ = repA u₂ + repB u₂ := by abel
        _ = u₂ := (hrep_spec u₂ hu₂').2.2
    subst u₂
    exact Prod.ext rfl (Prod.ext (add_left_cancel h1) (add_right_cancel h3))
  have hW_le_C3 : (#W_tri : ℝ) ≤ (#C : ℝ) ^ 3 := by
    have h1 : #W_tri ≤ #(C ×ˢ C ×ˢ C) := by
      rw [← Finset.card_image_of_injOn hW_inj]; exact Finset.card_le_card hW_sub
    have h2 : (#(C ×ˢ C ×ˢ C) : ℝ) = (#C : ℝ) ^ 3 := by
      rw [Finset.card_product, Finset.card_product]; push_cast; ring
    exact (Nat.cast_le.mpr h1).trans_eq h2
  have hW_ge : (#(A₁ + B₁) : ℝ) * (n ^ 2 / 4) ≤ (#W_tri : ℝ) := by
    have hW_nat : #W_tri =
        ∑ u ∈ A₁ + B₁, #{p ∈ B₁ ×ˢ A | repA u + p.1 ∈ C ∧ p.1 + p.2 ∈ C ∧ p.2 + repB u ∈ C} := by
      simp_rw [W_tri, Finset.card_filter, Finset.sum_product]
    have hfib_ge : ∀ u ∈ A₁ + B₁,
        n ^ 2 / 4 ≤ (#{p ∈ B₁ ×ˢ A | repA u + p.1 ∈ C ∧ p.1 + p.2 ∈ C ∧ p.2 + repB u ∈ C} : ℝ) :=
      fun u hu ↦ hpaths (repA u) (hrep_spec u hu).1 (repB u) (hrep_spec u hu).2.1
    calc (#(A₁ + B₁) : ℝ) * (n ^ 2 / 4)
        = ∑ _ ∈ A₁ + B₁, (n ^ 2 / 4) := by simp
      _ ≤ ∑ u ∈ A₁ + B₁,
            (#{p ∈ B₁ ×ˢ A | repA u + p.1 ∈ C ∧ p.1 + p.2 ∈ C ∧ p.2 + repB u ∈ C} : ℝ) :=
          Finset.sum_le_sum hfib_ge
      _ = (#W_tri : ℝ) := by rw [hW_nat, Nat.cast_sum]
  have hdiv : 0 < n ^ 2 / 4 := by positivity
  have hmul := (le_div_iff₀ hdiv).mpr (hW_ge.trans hW_le_C3)
  calc (#(A₁ + B₁) : ℝ) ≤ (#C : ℝ) ^ 3 / (n ^ 2 / 4) := hmul
    _ = 4 * (#C : ℝ) ^ 3 / n ^ 2 := by ring

private lemma exists_good_sample_of_randomAddExp_lt
    {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) {K₀ : ℕ} (hK₀ : 0 < K₀) {lam : ℝ} (hlam : 0 < lam)
    (hlt : randomAddExp A B K₀ < 2 * lam * (#A : ℝ)) :
    ∃ S ⊆ B,
      (#(A + S) : ℝ) ≤ 4 * lam * (#A : ℝ) ∧
      ((#B : ℝ)⁻¹ * ∑ b : ↥B, (#((A + {(b : G)}) \ (A + S)) : ℝ)) <
        4 * lam * (#A : ℝ) / (K₀ : ℝ) := by
  let n : ℝ := (#A : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hA.card_pos
  have htele : (∑ k ∈ Finset.range K₀, (randomAddExp A B (k + 1) - randomAddExp A B k)) <
      2 * lam * n := by
    rw [Finset.sum_range_sub (randomAddExp A B) K₀]
    have h0 : randomAddExp A B 0 = 0 := by
      dsimp [randomAddExp]
      have hempty : ∀ f : Fin 0 → ↥B, Finset.univ.image (fun i ↦ (f i : G)) = ∅ := by
        intro f; ext x; simp
      simp only [pow_zero, inv_one, one_mul, hempty, add_empty, card_empty, Nat.cast_zero,
        Finset.sum_const_zero]
    rw [h0, sub_zero]; exact hlt
  have hexists_k : ∃ k ∈ Finset.range K₀,
      randomAddExp A B (k + 1) - randomAddExp A B k < 2 * lam * n / (K₀ : ℝ) := by
    by_contra! hge
    have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀
    have hsum_ge : 2 * lam * n ≤
        ∑ k ∈ Finset.range K₀, (randomAddExp A B (k + 1) - randomAddExp A B k) := by
      calc 2 * lam * n
          = (#(Finset.range K₀) : ℝ) * (2 * lam * n / (K₀ : ℝ)) := by
            rw [Finset.card_range]; field_simp
        _ = ∑ _ ∈ Finset.range K₀, (2 * lam * n / (K₀ : ℝ)) := by simp
        _ ≤ ∑ k ∈ Finset.range K₀, (randomAddExp A B (k + 1) - randomAddExp A B k) :=
            Finset.sum_le_sum hge
    linarith
  obtain ⟨k, hk_range, hk_diff⟩ := hexists_k
  have hk_exp : randomAddExp A B k < 2 * lam * n :=
    (randomAddExp_mono A hB (Finset.mem_range.mp hk_range).le).trans_lt hlt
  let Xf : (Fin k → ↥B) → ℝ := fun f ↦ (#(A + Finset.univ.image (fun i ↦ (f i : G))) : ℝ)
  let Yf : (Fin k → ↥B) → ℝ := fun f ↦
    (#B : ℝ)⁻¹ * ∑ b : ↥B, (#((A + {(b : G)}) \ (A + Finset.univ.image (fun i ↦ (f i : G)))) : ℝ)
  let W : (Fin k → ↥B) → ℝ := fun f ↦
    Xf f / (4 * lam * n) + Yf f / (4 * lam * n / (K₀ : ℝ))
  have hW_avg : ((#B : ℝ) ^ k)⁻¹ * (∑ f : Fin k → ↥B, W f) < 1 := by
    have hEX : ((#B : ℝ) ^ k)⁻¹ * (∑ f : Fin k → ↥B, Xf f) < 2 * lam * n := hk_exp
    have hEY : ((#B : ℝ) ^ k)⁻¹ * (∑ f : Fin k → ↥B, Yf f) < 2 * lam * n / (K₀ : ℝ) := by
      rw [randomAddExp_succ_sub A hB k] at hk_diff
      exact hk_diff
    have hW_eq : ((#B : ℝ) ^ k)⁻¹ * (∑ f : Fin k → ↥B, W f) =
        (((#B : ℝ) ^ k)⁻¹ * (∑ f : Fin k → ↥B, Xf f)) / (4 * lam * n) +
        (((#B : ℝ) ^ k)⁻¹ * (∑ f : Fin k → ↥B, Yf f)) / (4 * lam * n / (K₀ : ℝ)) := by
      simp_rw [W, Finset.sum_add_distrib, ← Finset.sum_div]; ring
    rw [hW_eq]
    have h1 : (((#B : ℝ) ^ k)⁻¹ * (∑ f : Fin k → ↥B, Xf f)) / (4 * lam * n) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have h2 : (((#B : ℝ) ^ k)⁻¹ * (∑ f : Fin k → ↥B, Yf f)) / (4 * lam * n / (K₀ : ℝ)) < 1 / 2 := by
      have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀
      rw [div_lt_iff₀ (by positivity)]
      have hhalf : 1 / 2 * (4 * lam * n / (K₀ : ℝ)) = 2 * lam * n / (K₀ : ℝ) := by ring
      rw [hhalf]; exact hEY
    linarith
  have hexists_f : ∃ f : Fin k → ↥B, W f < 1 := by
    by_contra! hge
    have hpi_card : (#(Finset.univ : Finset (Fin k → ↥B)) : ℝ) = (#B : ℝ) ^ k := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; push_cast; rfl
    have hsum_ge : (#B : ℝ) ^ k ≤ ∑ f : Fin k → ↥B, W f := by
      calc (#B : ℝ) ^ k
          = (#(Finset.univ : Finset (Fin k → ↥B)) : ℝ) * (1 : ℝ) := by rw [hpi_card, mul_one]
        _ = ∑ _ : Fin k → ↥B, (1 : ℝ) := by simp
        _ ≤ ∑ f : Fin k → ↥B, W f := Finset.sum_le_sum fun f _ ↦ hge f
    have hB_pow_pos : (0 : ℝ) < (#B : ℝ) ^ k := by
      have : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos; positivity
    have havg_ge : 1 ≤ ((#B : ℝ) ^ k)⁻¹ * (∑ f : Fin k → ↥B, W f) := by
      rw [inv_mul_eq_div, le_div_iff₀ hB_pow_pos, one_mul]; exact hsum_ge
    linarith
  obtain ⟨f, hf⟩ := hexists_f
  refine ⟨Finset.univ.image (fun i ↦ (f i : G)), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact (f i).property
  · have hXf_nn : 0 ≤ Xf f := Nat.cast_nonneg _
    have hYf_nn : 0 ≤ Yf f := by dsimp [Yf]; positivity
    have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀
    have h1 : Xf f / (4 * lam * n) < 1 := by
      have : 0 ≤ Yf f / (4 * lam * n / (K₀ : ℝ)) := by positivity
      dsimp [W] at hf; linarith
    rw [div_lt_one (by positivity)] at h1; exact h1.le
  · have hXf_nn : 0 ≤ Xf f := Nat.cast_nonneg _
    have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀
    have h1 : Yf f / (4 * lam * n / (K₀ : ℝ)) < 1 := by
      have : 0 ≤ Xf f / (4 * lam * n) := by positivity
      dsimp [W] at hf; linarith
    rwa [div_lt_one (by positivity)] at h1

private lemma card_sdiff_singleton_add_eq_sum {G : Type*} [AddCommGroup G] [DecidableEq G]
    (C T₀ : Finset G) (x : G) :
    #(({x} + T₀) \ C) = ∑ y ∈ T₀, (if x + y ∈ C then 0 else 1) := by
  have h1 : #(({x} + T₀) \ C) = #{y ∈ T₀ | x + y ∉ C} := by
    refine Finset.card_nbij' (fun z ↦ z - x) (fun y ↦ x + y) ?_ ?_ (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp)
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_add] at hz
      obtain ⟨⟨x', hx', y, hy, rfl⟩, hnot⟩ := hz
      rw [Finset.mem_singleton] at hx'; subst x'
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨by simpa [add_sub_cancel_left] using hy,
          fun hc ↦ hnot (by simpa [add_sub_cancel_left] using hc)⟩)
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
        ⟨Finset.add_mem_add (Finset.mem_singleton_self x) hy.1, hy.2⟩)
  rw [h1, Finset.card_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp_all

private lemma sum_card_sdiff_add_singleton_lt {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B C : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B)
    {lam ε' : ℝ} (hε' : 0 < ε') {K₀ : ℕ} (hK₀_pos : 0 < K₀)
    (hK₀_ge : 192 * lam / ε' ≤ (K₀ : ℝ))
    (hY_bound : ((#B : ℝ)⁻¹ * ∑ b : ↥B, (#((A + {(b : G)}) \ C) : ℝ)) <
      4 * lam * (#A : ℝ) / (K₀ : ℝ)) :
    48 * ((∑ b ∈ B, #((A + {b}) \ C) : ℕ) : ℝ) < ε' * (#A : ℝ) ^ 2 ∧
      48 * ((∑ a ∈ A, #(({a} + B) \ C) : ℕ) : ℝ) < ε' * (#A : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hBn : (#B : ℝ) = (#A : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hAB.symm
  have hK₀_real_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_pos
  have hcoe_sum : ((∑ b ∈ B, #((A + {b}) \ C) : ℕ) : ℝ) =
      ∑ b : ↥B, (#((A + {(b : G)}) \ C) : ℝ) := by
    have hnat_att : ∑ b ∈ B, #((A + {b}) \ C) = ∑ b : ↥B, #((A + {(b : G)}) \ C) := by
      rw [Finset.univ_eq_attach]
      exact (B.sum_attach fun b ↦ #((A + {b}) \ C)).symm
    rw [hnat_att, Nat.cast_sum]
  generalize (∑ b : ↥B, (#((A + {(b : G)}) \ C) : ℝ)) = SY at hY_bound hcoe_sum
  have hsum_eq : ((∑ b ∈ B, #((A + {b}) \ C) : ℕ) : ℝ) = (#A : ℝ) * ((#B : ℝ)⁻¹ * SY) := by
    rw [hcoe_sum, ← hBn, mul_inv_cancel_left₀ hB_pos.ne']
  have h1 : 192 * lam ≤ (K₀ : ℝ) * ε' := (div_le_iff₀ hε').mp hK₀_ge
  have h2 : ((#B : ℝ)⁻¹ * SY) * (K₀ : ℝ) < 4 * lam * (#A : ℝ) :=
    (lt_div_iff₀ hK₀_real_pos).mp hY_bound
  have hB_lt : 48 * ((∑ b ∈ B, #((A + {b}) \ C) : ℕ) : ℝ) < ε' * (#A : ℝ) ^ 2 := by
    refine lt_of_mul_lt_mul_right ?_ hK₀_real_pos.le
    have hmul : (48 * (#A : ℝ)) * (((#B : ℝ)⁻¹ * SY) * (K₀ : ℝ)) <
        (48 * (#A : ℝ)) * (4 * lam * (#A : ℝ)) :=
      mul_lt_mul_of_pos_left h2 (mul_pos (by norm_num) hn_pos)
    have hle_k : (192 * lam) * (#A : ℝ) ^ 2 ≤ ((K₀ : ℝ) * ε') * (#A : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hlhs : 48 * ((∑ b ∈ B, #((A + {b}) \ C) : ℕ) : ℝ) * (K₀ : ℝ) =
        (48 * (#A : ℝ)) * (((#B : ℝ)⁻¹ * SY) * (K₀ : ℝ)) := by rw [hsum_eq]; ring
    have hmid : (48 * (#A : ℝ)) * (4 * lam * (#A : ℝ)) = (192 * lam) * (#A : ℝ) ^ 2 := by ring
    have hrhs : ((K₀ : ℝ) * ε') * (#A : ℝ) ^ 2 = (ε' * (#A : ℝ) ^ 2) * (K₀ : ℝ) := by ring
    linarith
  have hnat_eq : ∑ a ∈ A, #(({a} + B) \ C) = ∑ b ∈ B, #((A + {b}) \ C) := by
    have hr : ∀ b : G, #((A + {b}) \ C) = ∑ a ∈ A, (if a + b ∈ C then 0 else 1) := fun b ↦ by
      rw [add_comm A {b}, card_sdiff_singleton_add_eq_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [add_comm b a]
    simp_rw [card_sdiff_singleton_add_eq_sum C B, hr]
    exact Finset.sum_comm
  exact ⟨hB_lt, by rwa [hnat_eq]⟩

private lemma exists_subset_card_add_le_of_good_sample
    {G : Type*} [AddCommGroup G] [DecidableEq G] {A B C : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B)
    {lam ε' : ℝ} (hε' : 0 < ε') (hε'1 : ε' ≤ 1 / 2)
    {K₀ : ℕ} (hK₀_pos : 0 < K₀) (hK₀_ge : 192 * lam / ε' ≤ (K₀ : ℝ))
    (hC_card : (#C : ℝ) ≤ 4 * lam * (#A : ℝ))
    (hY_bound : ((#B : ℝ)⁻¹ * ∑ b : ↥B, (#((A + {(b : G)}) \ C) : ℝ)) <
      4 * lam * (#A : ℝ) / (K₀ : ℝ)) :
    ∃ A₁ ⊆ A, ∃ B₁ ⊆ B,
      (A = B → A₁ = B₁) ∧
      (1 - ε' / 4) * (#A : ℝ) ≤ (#A₁ : ℝ) ∧
      (1 - ε' / 4) * (#B : ℝ) ≤ (#B₁ : ℝ) ∧
      (#(A₁ + B₁) : ℝ) ≤ 256 * lam ^ 3 * (#A : ℝ) := by
  have hn_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hBn : (#B : ℝ) = (#A : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hAB.symm
  obtain ⟨hY_sum, hA_sum⟩ :=
    sum_card_sdiff_add_singleton_lt hA hB hAB hε' hK₀_pos hK₀_ge hY_bound
  let pB : G → ℕ := fun b ↦ #((A + ({b} : Finset G)) \ C)
  let pA : G → ℕ := fun a ↦ #((({a} : Finset G) + B) \ C)
  have hB₁_card : (1 - ε' / 4) * (#B : ℝ) ≤ (#{b ∈ B | 12 * pB b ≤ #A} : ℝ) :=
    card_sdiff_nat_filter_le_of_sum_lt B pB hA.card_pos hAB.symm hY_sum
  have hA₁_card : (1 - ε' / 4) * (#A : ℝ) ≤ (#{a ∈ A | 12 * pA a ≤ #A} : ℝ) :=
    card_sdiff_nat_filter_le_of_sum_lt A pA hA.card_pos rfl hA_sum
  set B₁ : Finset G := {b ∈ B | 12 * pB b ≤ #A}
  set A₁ : Finset G := {a ∈ A | 12 * pA a ≤ #A}
  have hB₁_sub : B₁ ⊆ B := Finset.filter_subset _ _
  have hA₁_sub : A₁ ⊆ A := Finset.filter_subset _ _
  have hB₁_ge : (7 / 8 : ℝ) * (#A : ℝ) ≤ (#B₁ : ℝ) := by
    have h78 : (7 / 8 : ℝ) ≤ 1 - ε' / 4 := by linarith
    exact (mul_le_mul_of_nonneg_right h78 (Nat.cast_nonneg _)).trans (hBn ▸ hB₁_card)
  have hA₁_deg : ∀ a ∈ A₁, (#((({a} : Finset G) + B₁) \ C) : ℝ) ≤ (1 / 12 : ℝ) * (#A : ℝ) := by
    intro a ha
    have hsub : (({a} : Finset G) + B₁) \ C ⊆ (({a} : Finset G) + B) \ C :=
      Finset.sdiff_subset_sdiff (Finset.add_subset_add_left hB₁_sub) Subset.rfl
    have hle : 12 * #((({a} : Finset G) + B₁) \ C) ≤ #A :=
      (Nat.mul_le_mul_left 12 (Finset.card_le_card hsub)).trans (Finset.mem_filter.mp ha).2
    have hle' := (Nat.cast_le (α := ℝ)).mpr hle
    rw [Nat.cast_mul, Nat.cast_ofNat] at hle'
    linarith
  have hB₁_deg : ∀ b ∈ B₁, (#((A + ({b} : Finset G)) \ C) : ℝ) ≤ (1 / 12 : ℝ) * (#A : ℝ) := by
    intro b hb
    have hle' := (Nat.cast_le (α := ℝ)).mpr (Finset.mem_filter.mp hb).2
    rw [Nat.cast_mul, Nat.cast_ofNat] at hle'
    linarith
  have hsumset_le := card_add_le_of_dense_slices (C := C) hB₁_ge hA₁_deg hB₁_deg hn_pos
  have hsumset_bound : (#(A₁ + B₁) : ℝ) ≤ 256 * lam ^ 3 * (#A : ℝ) := by
    have hc3 : (#C : ℝ) ^ 3 ≤ (4 * lam * (#A : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hC_card 3
    have h2 : (#(A₁ + B₁) : ℝ) ≤ 4 * (4 * lam * (#A : ℝ)) ^ 3 / (#A : ℝ) ^ 2 :=
      hsumset_le.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc3 (by norm_num)) (sq_nonneg _))
    have h3 : 4 * (4 * lam * (#A : ℝ)) ^ 3 / (#A : ℝ) ^ 2 = 256 * lam ^ 3 * (#A : ℝ) := by
      rw [show 4 * (4 * lam * (#A : ℝ)) ^ 3 = (256 * lam ^ 3 * (#A : ℝ)) * (#A : ℝ) ^ 2 by ring]
      exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hn_pos.ne')
    exact h2.trans_eq h3
  have hsym : A = B → A₁ = B₁ := fun h ↦ by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    dsimp only [pA, pB]
    rw [h, add_comm ({x} : Finset G) B]
  exact ⟨A₁, hA₁_sub, B₁, hB₁_sub, hsym, hA₁_card, hB₁_card, hsumset_bound⟩

private lemma exists_subset_card_add_le_of_randomAddExp_lt
    {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B)
    {lam ε' : ℝ} (hlam : 0 < lam) (hε' : 0 < ε') (hε'1 : ε' ≤ 1 / 2)
    {K₀ : ℕ} (hK₀_pos : 0 < K₀) (hK₀_ge : 192 * lam / ε' ≤ (K₀ : ℝ))
    (hlt : randomAddExp A B K₀ < 2 * lam * (#A : ℝ)) :
    ∃ A₁ ⊆ A, ∃ B₁ ⊆ B,
      (A = B → A₁ = B₁) ∧
      (1 - ε' / 4) * (#A : ℝ) ≤ (#A₁ : ℝ) ∧
      (1 - ε' / 4) * (#B : ℝ) ≤ (#B₁ : ℝ) ∧
      (#(A₁ + B₁) : ℝ) ≤ 256 * lam ^ 3 * (#A : ℝ) := by
  obtain ⟨S, _, hC_card, hY_bound⟩ :=
    exists_good_sample_of_randomAddExp_lt hA hB hK₀_pos hlam hlt
  exact exists_subset_card_add_le_of_good_sample hA hB hAB hε' hε'1 hK₀_pos hK₀_ge
    hC_card hY_bound

private lemma pluennecke_sum_bound_of_add_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B A' B' : Finset G} (hA : A.Nonempty) (hB'_ne : B'.Nonempty) (hAB : #A = #B)
    (hA'_sub : A' ⊆ A) (hB'_sub : B' ⊆ B) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hA'_card : (#A : ℝ) ≤ 2 * (#A' : ℝ)) (hB'_card : (#A : ℝ) ≤ 2 * (#B' : ℝ))
    (hadd_le : (#(A' + B') : ℝ) ≤ Λ * (#A : ℝ)) :
    (#A' + #(2 • A') + #(2 • A' + B') : ℝ) ≤ 21 * Λ ^ 4 * (#A : ℝ) := by
  have hn_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB'_pos : (0 : ℝ) < (#B' : ℝ) := Nat.cast_pos.mpr hB'_ne.card_pos
  have hB'_le : (#B' : ℝ) ≤ (#A : ℝ) :=
    Nat.cast_le.mpr ((Finset.card_le_card hB'_sub).trans hAB.symm.le)
  have hA'_le : (#A' : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA'_sub)
  have hΛ_nn : 0 ≤ Λ := zero_le_one.trans hΛ
  have hrat : (#(B' + A') : ℝ) / (#B' : ℝ) ≤ 2 * Λ := by
    rw [add_comm B' A', div_le_iff₀ hB'_pos]
    calc (#(A' + B') : ℝ) ≤ Λ * (#A : ℝ) := hadd_le
      _ ≤ Λ * (2 * (#B' : ℝ)) := mul_le_mul_of_nonneg_left hB'_card hΛ_nn
      _ = 2 * Λ * (#B' : ℝ) := by ring
  have hpr2 : (#(2 • A') : ℝ) ≤ 4 * Λ ^ 2 * (#A : ℝ) := by
    have hq := (NNRat.cast_le (K := ℝ)).mpr (pluennecke_ruzsa_inequality_nsmul_add hB'_ne A' 2)
    simp only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] at hq
    have hp := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hB'_pos.le) hrat 2
    calc (#(2 • A') : ℝ) ≤ (2 * Λ) ^ 2 * (#B' : ℝ) :=
          hq.trans (mul_le_mul_of_nonneg_right hp hB'_pos.le)
      _ ≤ (2 * Λ) ^ 2 * (#A : ℝ) := mul_le_mul_of_nonneg_left hB'_le (sq_nonneg _)
      _ = 4 * Λ ^ 2 * (#A : ℝ) := by ring
  have hpr3 : (#(3 • A') : ℝ) ≤ 8 * Λ ^ 3 * (#A : ℝ) := by
    have hq := (NNRat.cast_le (K := ℝ)).mpr (pluennecke_ruzsa_inequality_nsmul_add hB'_ne A' 3)
    simp only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] at hq
    have hp := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hB'_pos.le) hrat 3
    calc (#(3 • A') : ℝ) ≤ (2 * Λ) ^ 3 * (#B' : ℝ) :=
          hq.trans (mul_le_mul_of_nonneg_right hp hB'_pos.le)
      _ ≤ (2 * Λ) ^ 3 * (#A : ℝ) :=
          mul_le_mul_of_nonneg_left hB'_le (pow_nonneg (mul_nonneg zero_le_two hΛ_nn) 3)
      _ = 8 * Λ ^ 3 * (#A : ℝ) := by ring
  have hZ : (#(2 • A' + B') : ℝ) ≤ 16 * Λ ^ 4 * (#A : ℝ) := by
    have hrt := (Nat.cast_le (α := ℝ)).mpr (ruzsa_triangle_inequality_add_add_add (2 • A') A' B')
    rw [Nat.cast_mul, Nat.cast_mul, ← succ_nsmul] at hrt
    refine le_of_mul_le_mul_right ?_ hn_pos
    calc (#(2 • A' + B') : ℝ) * (#A : ℝ)
        ≤ (#(2 • A' + B') : ℝ) * (2 * (#A' : ℝ)) :=
          mul_le_mul_of_nonneg_left hA'_card (Nat.cast_nonneg _)
      _ = 2 * ((#(2 • A' + B') : ℝ) * (#A' : ℝ)) := by ring
      _ ≤ 2 * ((#(3 • A') : ℝ) * (#(A' + B') : ℝ)) := mul_le_mul_of_nonneg_left hrt zero_le_two
      _ ≤ 2 * ((8 * Λ ^ 3 * (#A : ℝ)) * (Λ * (#A : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpr3 hadd_le (Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hΛ_nn 3)) hn_pos.le)) zero_le_two
      _ = (16 * Λ ^ 4 * (#A : ℝ)) * (#A : ℝ) := by ring
  have hΛ2 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ (by decide)
  have hΛ0 : 1 ≤ Λ ^ 4 := one_le_pow₀ hΛ
  have h1 : (#A' : ℝ) ≤ 1 * Λ ^ 4 * (#A : ℝ) :=
    hA'_le.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hΛ0 hn_pos.le)
  have h2 : (#(2 • A') : ℝ) ≤ 4 * Λ ^ 4 * (#A : ℝ) :=
    hpr2.trans (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le)
  linarith

private lemma exists_shrink_of_large_underrep {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B A' B' : Finset G} (hA : A.Nonempty) (hAB : #A = #B)
    (hA'_sub : A' ⊆ A) (hB'_sub : B' ⊆ B)
    {Λ ε' η δ : ℝ} (hΛ : 1 ≤ Λ) (hε' : 0 < ε') (hη_le : η ≤ ε' / 8) (hδ : 0 < δ)
    (heps : 6 * (21 * Λ ^ 4) ^ 2 * SimpleGraph.triangleRemovalEps (2 * δ) ≤ η)
    (hA'_card : (#A : ℝ) ≤ 2 * (#A' : ℝ)) (hB'_card : (#A : ℝ) ≤ 2 * (#B' : ℝ))
    (hadd_le : (#(A' + B') : ℝ) ≤ Λ * (#A : ℝ))
    (hU_gt : (ε' / 2) * (#(A' + B') : ℝ) <
      (#{u ∈ A' + B' | #{p ∈ A' ×ˢ B' | p.1 + p.2 = u} < ⌈δ * (#A : ℝ)⌉₊} : ℝ)) :
    ∃ A'' ⊆ A', ∃ B'' ⊆ B',
      (A' = B' → A'' = B'') ∧
      (#A' : ℝ) - (#A'' : ℝ) ≤ η * (#A : ℝ) ∧
      (#B' : ℝ) - (#B'' : ℝ) ≤ η * (#A : ℝ) ∧
      (#(A'' + B'') : ℝ) + (ε' / 8) * (#A : ℝ) < (#(A' + B') : ℝ) := by
  have hn_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hA'_pos : (0 : ℝ) < (#A' : ℝ) := by linarith
  have hB'_pos : (0 : ℝ) < (#B' : ℝ) := by linarith
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hA'_pos)
  have hB'_ne : B'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hB'_pos)
  set U : Finset G := {u ∈ A' + B' | #{p ∈ A' ×ˢ B' | p.1 + p.2 = u} < ⌈δ * (#A : ℝ)⌉₊}
  have hU_sub : U ⊆ A' + B' := Finset.filter_subset _ _
  have hAB'_ge : (#A : ℝ) ≤ 2 * (#(A' + B') : ℝ) :=
    hA'_card.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card_add_of_nonempty hB'_ne)) zero_le_two)
  have hU_gt_n : (ε' / 4) * (#A : ℝ) < (#U : ℝ) := by
    have : (ε' / 4) * (#A : ℝ) ≤ (ε' / 2) * (#(A' + B') : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hAB'_ge (show 0 ≤ ε' / 4 by positivity)
      linarith
    exact this.trans_lt hU_gt
  let Y : Finset G := 2 • A'
  let Z : Finset G := 2 • A' + B'
  have hU_le_Z : (#U : ℝ) ≤ (#Z : ℝ) := by
    have h1 : #U ≤ #(A' + B') := Finset.card_le_card hU_sub
    have h2 : #(A' + B') ≤ #(A' + (A' + B')) := card_le_add_card_of_nonempty hA'_ne
    have h3 : A' + (A' + B') = Z := by rw [← add_assoc, ← two_nsmul]
    exact Nat.cast_le.mpr (h1.trans (h3 ▸ h2))
  have htri : (#{p ∈ A' ×ˢ A' ×ˢ B' | p.2.1 + p.2.2 ∈ U} : ℝ) ≤
      (2 * δ) * (#A' + #Y + #Z : ℝ) ^ 3 := by
    have hprod_eq : {p ∈ A' ×ˢ (A' ×ˢ B') | p.2.1 + p.2.2 ∈ U} =
        A' ×ˢ {q ∈ A' ×ˢ B' | q.1 + q.2 ∈ U} := by
      ext ⟨x, a, b⟩; simp [Finset.mem_filter, Finset.mem_product, and_assoc]
    have hsub_U : {q ∈ A' ×ˢ B' | q.1 + q.2 ∈ U} ⊆
        U.biUnion fun u ↦ {q ∈ A' ×ˢ B' | q.1 + q.2 = u} := fun q hq ↦ by
      rw [Finset.mem_filter] at hq
      exact Finset.mem_biUnion.mpr ⟨q.1 + q.2, hq.2, Finset.mem_filter.mpr ⟨hq.1, rfl⟩⟩
    have hq_le : (#{q ∈ A' ×ˢ B' | q.1 + q.2 ∈ U} : ℝ) ≤ (#U : ℝ) * (δ * (#A : ℝ)) := by
      have hnat : #{q ∈ A' ×ˢ B' | q.1 + q.2 ∈ U} ≤ ∑ u ∈ U, #{q ∈ A' ×ˢ B' | q.1 + q.2 = u} :=
        (Finset.card_le_card hsub_U).trans Finset.card_biUnion_le
      calc (#{q ∈ A' ×ˢ B' | q.1 + q.2 ∈ U} : ℝ)
          ≤ ∑ u ∈ U, (#{q ∈ A' ×ˢ B' | q.1 + q.2 = u} : ℝ) := by
            rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hnat
        _ ≤ ∑ _ ∈ U, (δ * (#A : ℝ)) := Finset.sum_le_sum fun u hu ↦
            (Nat.lt_ceil.mp (Finset.mem_filter.mp hu).2).le
        _ = (#U : ℝ) * (δ * (#A : ℝ)) := by simp
    have hsum_nn : 0 ≤ (#A' + #Y + #Z : ℝ) := by positivity
    have hA'_sum : (#A' : ℝ) ≤ (#A' + #Y + #Z : ℝ) := by
      have : (0 : ℝ) ≤ (#Y : ℝ) + (#Z : ℝ) := by positivity
      linarith
    have hZ_sum : (#Z : ℝ) ≤ (#A' + #Y + #Z : ℝ) := by
      have : (0 : ℝ) ≤ (#A' : ℝ) + (#Y : ℝ) := by positivity
      linarith
    have hcube : (#A' : ℝ) ^ 2 * (#Z : ℝ) ≤ (#A' + #Y + #Z : ℝ) ^ 3 := by
      calc (#A' : ℝ) ^ 2 * (#Z : ℝ)
          ≤ (#A' + #Y + #Z : ℝ) ^ 2 * (#A' + #Y + #Z : ℝ) :=
            mul_le_mul (pow_le_pow_left₀ hA'_pos.le hA'_sum 2) hZ_sum (Nat.cast_nonneg _)
              (sq_nonneg _)
        _ = (#A' + #Y + #Z : ℝ) ^ 3 := by ring
    rw [hprod_eq, Finset.card_product, Nat.cast_mul]
    calc (#A' : ℝ) * (#{q ∈ A' ×ˢ B' | q.1 + q.2 ∈ U} : ℝ)
        ≤ (#A' : ℝ) * ((#U : ℝ) * (δ * (#A : ℝ))) := mul_le_mul_of_nonneg_left hq_le hA'_pos.le
      _ ≤ (#A' : ℝ) * ((#Z : ℝ) * (δ * (2 * (#A' : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hU_le_Z
            (mul_le_mul_of_nonneg_left hA'_card hδ.le) (by positivity) (Nat.cast_nonneg _))
            hA'_pos.le
      _ = (2 * δ) * ((#A' : ℝ) ^ 2 * (#Z : ℝ)) := by ring
      _ ≤ (2 * δ) * (#A' + #Y + #Z : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hcube (mul_nonneg zero_le_two hδ.le)
  obtain ⟨A₀, _, B₀, _, U₀, _, hcov, hrem⟩ :=
    exists_subsets_tripartite_add_removal hA'_ne A' B' U (two_nsmul A').symm.subset Subset.rfl
      (mul_pos zero_lt_two hδ) htri
  have hXYZ := pluennecke_sum_bound_of_add_le hA hB'_ne hAB hA'_sub hB'_sub hΛ hA'_card hB'_card
    hadd_le
  have hrem_eta : (#A₀ + #B₀ + #U₀ : ℝ) ≤ η * (#A : ℝ) := by
    have heps_nn : 0 ≤ SimpleGraph.triangleRemovalEps (2 * δ) :=
      SimpleGraph.triangleRemovalEps_nonneg _
    have hm1 := (le_div_iff₀ hA'_pos).mp hrem
    refine le_of_mul_le_mul_right ?_ hn_pos
    calc (#A₀ + #B₀ + #U₀ : ℝ) * (#A : ℝ)
        ≤ (#A₀ + #B₀ + #U₀ : ℝ) * (2 * (#A' : ℝ)) :=
          mul_le_mul_of_nonneg_left hA'_card (by positivity)
      _ = 2 * ((#A₀ + #B₀ + #U₀ : ℝ) * (#A' : ℝ)) := by ring
      _ ≤ 2 * (3 * SimpleGraph.triangleRemovalEps (2 * δ) * (#A' + #Y + #Z : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hm1 zero_le_two
      _ ≤ 2 * (3 * SimpleGraph.triangleRemovalEps (2 * δ) * (21 * Λ ^ 4 * (#A : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hXYZ 2) (mul_nonneg (by norm_num) heps_nn))
            zero_le_two
      _ = (6 * (21 * Λ ^ 4) ^ 2 * SimpleGraph.triangleRemovalEps (2 * δ)) * (#A : ℝ) ^ 2 := by ring
      _ ≤ η * (#A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right heps (sq_nonneg _)
      _ = (η * (#A : ℝ)) * (#A : ℝ) := by ring
  let D : Finset G := A₀ ∪ B₀
  have hD_le : (#D : ℝ) ≤ η * (#A : ℝ) := by
    have hd : (#D : ℝ) ≤ (#A₀ : ℝ) + (#B₀ : ℝ) := by
      rw [← Nat.cast_add]; exact Nat.cast_le.mpr (Finset.card_union_le _ _)
    have hU₀_nn : (0 : ℝ) ≤ (#U₀ : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨A' \ D, sdiff_subset, B' \ D, sdiff_subset, fun h ↦ by rw [h], ?_, ?_, ?_⟩
  · have hsub : A' \ (A' \ D) ⊆ D := fun x hx ↦ by
      rw [Finset.mem_sdiff, Finset.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1
    have heq : (#A' : ℝ) - (#(A' \ D) : ℝ) = (#(A' \ (A' \ D)) : ℝ) := by
      rw [Finset.card_sdiff_of_subset sdiff_subset,
        Nat.cast_sub (Finset.card_le_card sdiff_subset)]
    exact heq.symm ▸ ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hD_le)
  · have hsub : B' \ (B' \ D) ⊆ D := fun x hx ↦ by
      rw [Finset.mem_sdiff, Finset.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1
    have heq : (#B' : ℝ) - (#(B' \ D) : ℝ) = (#(B' \ (B' \ D)) : ℝ) := by
      rw [Finset.card_sdiff_of_subset sdiff_subset,
        Nat.cast_sub (Finset.card_le_card sdiff_subset)]
    exact heq.symm ▸ ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hD_le)
  · have hcov_sum : (A' \ D) + (B' \ D) ⊆ ((A' + B') \ U) ∪ U₀ := fun w hw ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hw
      rw [Finset.mem_sdiff] at ha hb
      by_cases hwU : a + b ∈ U
      · rcases hcov a ha.1 b hb.1 hwU with hA₀ | hB₀ | hU₀
        · exact False.elim (ha.2 (Finset.mem_union_left _ hA₀))
        · exact False.elim (hb.2 (Finset.mem_union_right _ hB₀))
        · exact Finset.mem_union_right _ hU₀
      · exact Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.add_mem_add ha.1 hb.1, hwU⟩)
    have hnat_sum : #((A' \ D) + (B' \ D)) + #U ≤ #(A' + B') + #U₀ := by
      have h1 := (Finset.card_le_card hcov_sum).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_sdiff_add_card_eq_card hU_sub
      omega
    have hreal_sum : (#((A' \ D) + (B' \ D)) : ℝ) + (#U : ℝ) ≤ (#(A' + B') : ℝ) + (#U₀ : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hnat_sum
      simpa only [Nat.cast_add] using this
    have hU₀_le : (#U₀ : ℝ) ≤ (ε' / 8) * (#A : ℝ) := by
      have hAB₀ : (0 : ℝ) ≤ (#A₀ : ℝ) + (#B₀ : ℝ) := by positivity
      have hη8 : η * (#A : ℝ) ≤ (ε' / 8) * (#A : ℝ) :=
        mul_le_mul_of_nonneg_right hη_le hn_pos.le
      linarith
    linarith

private lemma exists_underrep_le_by_iter {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B A₁ B₁ : Finset G} (hA : A.Nonempty) (hAB : #A = #B)
    (hA₁_sub : A₁ ⊆ A) (hB₁_sub : B₁ ⊆ B) {Λ ε' η δ : ℝ}
    (hA₁_card : (1 - ε' / 4) * (#A : ℝ) ≤ (#A₁ : ℝ))
    (hB₁_card : (1 - ε' / 4) * (#B : ℝ) ≤ (#B₁ : ℝ))
    (hΛ : 1 ≤ Λ) (hε' : 0 < ε') (hε'1 : ε' ≤ 1 / 2)
    (hη_le : η ≤ ε' / 8) (hη_pot : 32 * Λ * η ≤ ε' ^ 2) (hδ : 0 < δ)
    (heps : 6 * (21 * Λ ^ 4) ^ 2 * SimpleGraph.triangleRemovalEps (2 * δ) ≤ η)
    (hadd₁_le : (#(A₁ + B₁) : ℝ) ≤ Λ * (#A : ℝ)) :
    ∀ (m : ℕ) (A' B' : Finset G),
      A' ⊆ A₁ → B' ⊆ B₁ → #(A' + B') ≤ m → (A = B → A' = B') →
      ((#A₁ : ℝ) - (#A' : ℝ)) * (ε' / 8) ≤ η * ((#(A₁ + B₁) : ℝ) - (#(A' + B') : ℝ)) →
      ((#B₁ : ℝ) - (#B' : ℝ)) * (ε' / 8) ≤ η * ((#(A₁ + B₁) : ℝ) - (#(A' + B') : ℝ)) →
      ∃ A₂ ⊆ A₁, ∃ B₂ ⊆ B₁,
        (A = B → A₂ = B₂) ∧
        (1 - ε' / 2) * (#A : ℝ) ≤ (#A₂ : ℝ) ∧
        (1 - ε' / 2) * (#B : ℝ) ≤ (#B₂ : ℝ) ∧
        (#{u ∈ A₂ + B₂ | #{p ∈ A₂ ×ˢ B₂ | p.1 + p.2 = u} < ⌈δ * (#A : ℝ)⌉₊} : ℝ) ≤
          (ε' / 2) * (#(A₂ + B₂) : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro A' B' _ _ hm _ hpotA hpotB
    have hn_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hη_nn : 0 ≤ η :=
      (mul_nonneg (by positivity) (SimpleGraph.triangleRemovalEps_nonneg _)).trans heps
    have hdropA : (#A₁ : ℝ) - (#A' : ℝ) ≤ (ε' / 4) * (#A : ℝ) := by
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < ε' / 8 by positivity)
      calc ((#A₁ : ℝ) - (#A' : ℝ)) * (ε' / 8)
          ≤ η * ((#(A₁ + B₁) : ℝ) - (#(A' + B') : ℝ)) := hpotA
        _ ≤ η * (Λ * (#A : ℝ)) :=
            mul_le_mul_of_nonneg_left ((sub_le_self _ (Nat.cast_nonneg _)).trans hadd₁_le) hη_nn
        _ ≤ ((ε' / 4) * (#A : ℝ)) * (ε' / 8) := by
            have h1 := mul_le_mul_of_nonneg_right hη_pot hn_pos.le
            have h2 : η * (Λ * (#A : ℝ)) = (32 * Λ * η * (#A : ℝ)) / 32 := by ring
            have h3 : ((ε' / 4) * (#A : ℝ)) * (ε' / 8) = (ε' ^ 2 * (#A : ℝ)) / 32 := by ring
            linarith
    have hA'_ge : (1 - ε' / 2) * (#A : ℝ) ≤ (#A' : ℝ) := by
      have : (1 - ε' / 4) * (#A : ℝ) - (ε' / 4) * (#A : ℝ) = (1 - ε' / 2) * (#A : ℝ) := by ring
      linarith
    have hA'_pos : (0 : ℝ) < (#A' : ℝ) :=
      (mul_pos (by linarith) hn_pos).trans_le hA'_ge
    have hdropB : (#B₁ : ℝ) - (#B' : ℝ) ≤ (ε' / 4) * (#A : ℝ) := by
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < ε' / 8 by positivity)
      calc ((#B₁ : ℝ) - (#B' : ℝ)) * (ε' / 8)
          ≤ η * ((#(A₁ + B₁) : ℝ) - (#(A' + B') : ℝ)) := hpotB
        _ ≤ η * (Λ * (#A : ℝ)) :=
            mul_le_mul_of_nonneg_left ((sub_le_self _ (Nat.cast_nonneg _)).trans hadd₁_le) hη_nn
        _ ≤ ((ε' / 4) * (#A : ℝ)) * (ε' / 8) := by
            have h1 := mul_le_mul_of_nonneg_right hη_pot hn_pos.le
            have h2 : η * (Λ * (#A : ℝ)) = (32 * Λ * η * (#A : ℝ)) / 32 := by ring
            have h3 : ((ε' / 4) * (#A : ℝ)) * (ε' / 8) = (ε' ^ 2 * (#A : ℝ)) / 32 := by ring
            linarith
    have hBn : (#B : ℝ) = (#A : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hAB.symm
    have hB'_ge : (1 - ε' / 2) * (#A : ℝ) ≤ (#B' : ℝ) := by
      have h1 : (1 - ε' / 4) * (#A : ℝ) ≤ (#B₁ : ℝ) := hBn ▸ hB₁_card
      have h2 : (1 - ε' / 4) * (#A : ℝ) - (ε' / 4) * (#A : ℝ) = (1 - ε' / 2) * (#A : ℝ) := by
        ring
      linarith
    have hB'_pos : (0 : ℝ) < (#B' : ℝ) :=
      (mul_pos (by linarith) hn_pos).trans_le hB'_ge
    have hne : (A' + B').Nonempty :=
      (Finset.card_pos.mp (Nat.cast_pos.mp hA'_pos)).add
        (Finset.card_pos.mp (Nat.cast_pos.mp hB'_pos))
    exact False.elim ((Nat.not_lt_zero _) (hne.card_pos.trans_le hm))
  | succ k ih =>
    intro A' B' hA' hB' hm hsym hpotA hpotB
    have hn_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hBn : (#B : ℝ) = (#A : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hAB.symm
    have hη_nn : 0 ≤ η :=
      (mul_nonneg (by positivity) (SimpleGraph.triangleRemovalEps_nonneg _)).trans heps
    have hdropA : (#A₁ : ℝ) - (#A' : ℝ) ≤ (ε' / 4) * (#A : ℝ) := by
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < ε' / 8 by positivity)
      calc ((#A₁ : ℝ) - (#A' : ℝ)) * (ε' / 8)
          ≤ η * ((#(A₁ + B₁) : ℝ) - (#(A' + B') : ℝ)) := hpotA
        _ ≤ η * (Λ * (#A : ℝ)) :=
            mul_le_mul_of_nonneg_left ((sub_le_self _ (Nat.cast_nonneg _)).trans hadd₁_le) hη_nn
        _ ≤ ((ε' / 4) * (#A : ℝ)) * (ε' / 8) := by
            have h1 := mul_le_mul_of_nonneg_right hη_pot hn_pos.le
            have h2 : η * (Λ * (#A : ℝ)) = (32 * Λ * η * (#A : ℝ)) / 32 := by ring
            have h3 : ((ε' / 4) * (#A : ℝ)) * (ε' / 8) = (ε' ^ 2 * (#A : ℝ)) / 32 := by ring
            linarith
    have hdropB : (#B₁ : ℝ) - (#B' : ℝ) ≤ (ε' / 4) * (#A : ℝ) := by
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < ε' / 8 by positivity)
      calc ((#B₁ : ℝ) - (#B' : ℝ)) * (ε' / 8)
          ≤ η * ((#(A₁ + B₁) : ℝ) - (#(A' + B') : ℝ)) := hpotB
        _ ≤ η * (Λ * (#A : ℝ)) :=
            mul_le_mul_of_nonneg_left ((sub_le_self _ (Nat.cast_nonneg _)).trans hadd₁_le) hη_nn
        _ ≤ ((ε' / 4) * (#A : ℝ)) * (ε' / 8) := by
            have h1 := mul_le_mul_of_nonneg_right hη_pot hn_pos.le
            have h2 : η * (Λ * (#A : ℝ)) = (32 * Λ * η * (#A : ℝ)) / 32 := by ring
            have h3 : ((ε' / 4) * (#A : ℝ)) * (ε' / 8) = (ε' ^ 2 * (#A : ℝ)) / 32 := by ring
            linarith
    have hA'_ge : (1 - ε' / 2) * (#A : ℝ) ≤ (#A' : ℝ) := by
      have : (1 - ε' / 4) * (#A : ℝ) - (ε' / 4) * (#A : ℝ) = (1 - ε' / 2) * (#A : ℝ) := by ring
      linarith
    have hB'_ge : (1 - ε' / 2) * (#B : ℝ) ≤ (#B' : ℝ) := by
      rw [hBn]
      have h1 : (1 - ε' / 4) * (#A : ℝ) ≤ (#B₁ : ℝ) := hBn ▸ hB₁_card
      have h2 : (1 - ε' / 4) * (#A : ℝ) - (ε' / 4) * (#A : ℝ) = (1 - ε' / 2) * (#A : ℝ) := by
        ring
      linarith
    by_cases hU :
        (#{u ∈ A' + B' | #{p ∈ A' ×ˢ B' | p.1 + p.2 = u} < ⌈δ * (#A : ℝ)⌉₊} : ℝ) ≤
          (ε' / 2) * (#(A' + B') : ℝ)
    · exact ⟨A', hA', B', hB', hsym, hA'_ge, hB'_ge, hU⟩
    · replace hU := not_le.mp hU
      have hhalf : (1 / 2 : ℝ) ≤ 1 - ε' / 2 := by linarith
      have hA'_2 : (#A : ℝ) ≤ 2 * (#A' : ℝ) := by
        have := (mul_le_mul_of_nonneg_right hhalf hn_pos.le).trans hA'_ge; linarith
      have hB'_2 : (#A : ℝ) ≤ 2 * (#B' : ℝ) := by
        have := (mul_le_mul_of_nonneg_right hhalf hn_pos.le).trans (hBn ▸ hB'_ge); linarith
      have hadd'_le : (#(A' + B') : ℝ) ≤ Λ * (#A : ℝ) :=
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.add_subset_add hA' hB'))).trans hadd₁_le
      obtain ⟨A'', hA'', B'', hB'', hsym'', hdA, hdB, hdrop_sum⟩ :=
        exists_shrink_of_large_underrep hA hAB (hA'.trans hA₁_sub) (hB'.trans hB₁_sub)
          hΛ hε' hη_le hδ heps hA'_2 hB'_2 hadd'_le hU
      have hlt_nat : #(A'' + B'') < #(A' + B') := by
        refine (Nat.cast_lt (α := ℝ)).mp ?_
        have : 0 < (ε' / 8) * (#A : ℝ) := by positivity
        linarith
      have hstepA : ((#A' : ℝ) - (#A'' : ℝ)) * (ε' / 8) ≤
          η * ((#(A' + B') : ℝ) - (#(A'' + B'') : ℝ)) := by
        calc ((#A' : ℝ) - (#A'' : ℝ)) * (ε' / 8)
            ≤ (η * (#A : ℝ)) * (ε' / 8) := mul_le_mul_of_nonneg_right hdA (by positivity)
          _ = η * ((ε' / 8) * (#A : ℝ)) := by ring
          _ ≤ η * ((#(A' + B') : ℝ) - (#(A'' + B'') : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) hη_nn
      have hstepB : ((#B' : ℝ) - (#B'' : ℝ)) * (ε' / 8) ≤
          η * ((#(A' + B') : ℝ) - (#(A'' + B'') : ℝ)) := by
        calc ((#B' : ℝ) - (#B'' : ℝ)) * (ε' / 8)
            ≤ (η * (#A : ℝ)) * (ε' / 8) := mul_le_mul_of_nonneg_right hdB (by positivity)
          _ = η * ((ε' / 8) * (#A : ℝ)) := by ring
          _ ≤ η * ((#(A' + B') : ℝ) - (#(A'' + B'') : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) hη_nn
      refine ih A'' B'' (hA''.trans hA') (hB''.trans hB')
        (Nat.lt_succ_iff.mp (hlt_nat.trans_le hm)) (fun h ↦ hsym'' (hsym h)) ?_ ?_
      · linarith
      · linarith

private lemma randomAddExp_ge_of_small_underrep {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A' B' : Finset G} (hB' : B'.Nonempty) {m : ℕ} {δ ε' : ℝ} {C : ℕ}
    (hB'_le : #B' ≤ m) (hε'_le : ε' ≤ 2) (hpow : (1 - δ) ^ C ≤ ε' / 2)
    (hU_le : (#{u ∈ A' + B' | #{p ∈ A' ×ˢ B' | p.1 + p.2 = u} < ⌈δ * (m : ℝ)⌉₊} : ℝ) ≤
      (ε' / 2) * (#(A' + B') : ℝ)) :
    (1 - ε') * (#(A' + B') : ℝ) ≤ randomAddExp A' B' C := by
  have hB'_pos : (0 : ℝ) < (#B' : ℝ) := Nat.cast_pos.mpr hB'.card_pos
  have hB'_pow_pos : (0 : ℝ) < (#B' : ℝ) ^ C := pow_pos hB'_pos C
  set U : Finset G := {u ∈ A' + B' | #{p ∈ A' ×ˢ B' | p.1 + p.2 = u} < ⌈δ * (m : ℝ)⌉₊}
  let V : Finset G := (A' + B') \ U
  have hV_card : (1 - ε' / 2) * (#(A' + B') : ℝ) ≤ (#V : ℝ) := by
    have hU_sub : U ⊆ A' + B' := Finset.filter_subset _ _
    have heq : (#V : ℝ) = (#(A' + B') : ℝ) - (#U : ℝ) := by
      rw [Finset.card_sdiff_of_subset hU_sub, Nat.cast_sub (Finset.card_le_card hU_sub)]
    have hsub_eq : (#(A' + B') : ℝ) - (ε' / 2) * (#(A' + B') : ℝ) =
        (1 - ε' / 2) * (#(A' + B') : ℝ) := by ring
    linarith
  have hv_hit : ∀ v ∈ V,
      (1 - ε' / 2) * (#B' : ℝ) ^ C ≤
        (#{f : Fin C → ↥B' | v ∈ A' + Finset.univ.image (fun i ↦ (f i : G))} : ℝ) := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    have hv_ge_nat : ⌈δ * (m : ℝ)⌉₊ ≤ #{p ∈ A' ×ˢ B' | p.1 + p.2 = v} :=
      not_lt.mp fun hlt ↦ hv.2 (Finset.mem_filter.mpr ⟨hv.1, hlt⟩)
    have hv_ge : δ * (#B' : ℝ) ≤ (#{p ∈ A' ×ˢ B' | p.1 + p.2 = v} : ℝ) := by
      have h1 : δ * (m : ℝ) ≤ (#{p ∈ A' ×ˢ B' | p.1 + p.2 = v} : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hv_ge_nat)
      by_cases hδ0 : 0 ≤ δ
      · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hB'_le) hδ0).trans h1
      · replace hδ0 := not_le.mp hδ0
        exact (mul_nonpos_of_nonpos_of_nonneg hδ0.le hB'_pos.le).trans (Nat.cast_nonneg _)
    let Bv : Finset G := {b ∈ B' | v - b ∈ A'}
    have hBv_eq : #{p ∈ A' ×ˢ B' | p.1 + p.2 = v} = #Bv := by
      refine Finset.card_nbij' (fun p ↦ p.2) (fun b ↦ (v - b, b)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨hp.1.2, by rw [← hp.2]; simpa using hp.1.1⟩)
      · intro b hb
        rw [Finset.mem_coe, Finset.mem_filter] at hb
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hb.2, hb.1⟩, sub_add_cancel v b⟩)
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter] at hp
        exact Prod.ext (by dsimp only; rw [← hp.2, add_sub_cancel_right]) rfl
    have hBv_ge : δ * (#B' : ℝ) ≤ (#Bv : ℝ) := by rwa [← hBv_eq]
    let badSub : Finset ↥B' := {x ∈ Finset.univ | (x : G) ∈ B' \ Bv}
    have hbad_le : #badSub ≤ #(B' \ Bv) :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun x hx ↦ (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    let hit : Finset (Fin C → ↥B') :=
      {f ∈ Finset.univ | v ∈ A' + Finset.univ.image (fun i ↦ (f i : G))}
    let miss : Finset (Fin C → ↥B') := Finset.univ \ hit
    have hmiss_sub : miss ⊆ Fintype.piFinset (fun _ : Fin C ↦ badSub) := by
      intro f hf
      rw [Finset.mem_sdiff, Finset.mem_filter] at hf
      rw [Fintype.mem_piFinset]
      intro i
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨(f i).property, fun hbv ↦ ?_⟩⟩
      exact hf.2 ⟨hf.1, by
        rw [← sub_add_cancel v (f i : G)]
        exact Finset.add_mem_add (Finset.mem_filter.mp hbv).2
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
    have hmiss_nat : #miss ≤ (#(B' \ Bv)) ^ C := by
      calc #miss ≤ #(Fintype.piFinset (fun _ : Fin C ↦ badSub)) := Finset.card_le_card hmiss_sub
        _ = #badSub ^ C := by simp [Fintype.card_piFinset]
        _ ≤ (#(B' \ Bv)) ^ C := Nat.pow_le_pow_left hbad_le C
    have hcompl_le : (#(B' \ Bv) : ℝ) ≤ (1 - δ) * (#B' : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
        Nat.cast_sub (Finset.card_le_card (Finset.filter_subset _ _))]
      linarith
    have hmiss_real : (#miss : ℝ) ≤ (ε' / 2) * (#B' : ℝ) ^ C := by
      calc (#miss : ℝ) ≤ (#(B' \ Bv) : ℝ) ^ C := by exact_mod_cast hmiss_nat
        _ ≤ ((1 - δ) * (#B' : ℝ)) ^ C := pow_le_pow_left₀ (Nat.cast_nonneg _) hcompl_le C
        _ = (1 - δ) ^ C * (#B' : ℝ) ^ C := mul_pow _ _ _
        _ ≤ (ε' / 2) * (#B' : ℝ) ^ C := mul_le_mul_of_nonneg_right hpow hB'_pow_pos.le
    have htot : #miss + #hit = #(Finset.univ : Finset (Fin C → ↥B')) :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have htot_real : (#miss : ℝ) + (#hit : ℝ) = (#B' : ℝ) ^ C := by
      have h1 := congrArg (Nat.cast : ℕ → ℝ) htot
      rw [Nat.cast_add, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
        Nat.cast_pow] at h1
      exact h1
    linarith
  have hsum_ge : ∑ v ∈ V, (1 - ε' / 2) * (#B' : ℝ) ^ C ≤
      ∑ f : Fin C → ↥B', (#(A' + Finset.univ.image (fun i ↦ (f i : G))) : ℝ) := by
    have hpoint : ∀ f : Fin C → ↥B',
        (#{v ∈ V | v ∈ A' + Finset.univ.image (fun i ↦ (f i : G))} : ℝ) ≤
          (#(A' + Finset.univ.image (fun i ↦ (f i : G))) : ℝ) := fun f ↦
      Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ (Finset.mem_filter.mp hv).2)
    have hswap : (∑ v ∈ V, (#{f : Fin C → ↥B' |
          v ∈ A' + Finset.univ.image (fun i ↦ (f i : G))} : ℝ)) =
        ∑ f : Fin C → ↥B', (#{v ∈ V | v ∈ A' + Finset.univ.image (fun i ↦ (f i : G))} : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    exact (Finset.sum_le_sum hv_hit).trans (hswap.trans_le (Finset.sum_le_sum fun f _ ↦ hpoint f))
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
  rw [randomAddExp, inv_mul_eq_div, le_div_iff₀ hB'_pow_pos]
  calc (1 - ε') * (#(A' + B') : ℝ) * (#B' : ℝ) ^ C
      ≤ (1 - ε' / 2) * (1 - ε' / 2) * (#(A' + B') : ℝ) * (#B' : ℝ) ^ C := by
        have hsq : 1 - ε' ≤ (1 - ε' / 2) * (1 - ε' / 2) := by
          have : (1 - ε' / 2) * (1 - ε' / 2) = 1 - ε' + (ε' / 2) ^ 2 := by ring
          have : 0 ≤ (ε' / 2) ^ 2 := sq_nonneg _
          linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)) hB'_pow_pos.le
    _ = ((1 - ε' / 2) * (#(A' + B') : ℝ)) * ((1 - ε' / 2) * (#B' : ℝ) ^ C) := by ring
    _ ≤ (#V : ℝ) * ((1 - ε' / 2) * (#B' : ℝ) ^ C) :=
        mul_le_mul_of_nonneg_right hV_card (mul_nonneg (by linarith) hB'_pow_pos.le)
    _ ≤ ∑ f : Fin C → ↥B', (#(A' + Finset.univ.image (fun i ↦ (f i : G))) : ℝ) := hsum_ge

private lemma exists_almost_all_core {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G},
        A.Nonempty → B.Nonempty → #A = #B →
          ∃ A' ⊆ A, ∃ B' ⊆ B,
            (A = B → A' = B') ∧ A'.Nonempty ∧ B'.Nonempty ∧
            (1 - ε) * (#A : ℝ) ≤ (#A' : ℝ) ∧ (1 - ε) * (#B : ℝ) ≤ (#B' : ℝ) ∧
            min ((1 - ε) * (#(A' + B') : ℝ)) (min (lam * (#A : ℝ)) (lam * (#B : ℝ))) ≤
              ((#B' : ℝ) ^ C)⁻¹ *
                ∑ f : Fin C → ↥B', (#(A' + Finset.univ.image (fun i ↦ (f i : G))) : ℝ) := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_ε : ε' ≤ ε := min_le_left _ _
  let K₀ : ℕ := ⌈192 * lam / ε'⌉₊ + 1
  have hK₀_pos : 0 < K₀ := Nat.succ_pos _
  have hK₀_ge : 192 * lam / ε' ≤ (K₀ : ℝ) :=
    (Nat.le_ceil _).trans (by rw [Nat.cast_add, Nat.cast_one]; linarith)
  let Λ : ℝ := max 1 (256 * lam ^ 3)
  have hΛ : 1 ≤ Λ := le_max_left _ _
  let η : ℝ := min (ε' / 8) (ε' ^ 2 / (32 * Λ))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le : η ≤ ε' / 8 := min_le_left _ _
  have hη_pot : 32 * Λ * η ≤ ε' ^ 2 := by
    have h1 : η ≤ ε' ^ 2 / (32 * Λ) := min_le_right _ _
    have hpos : 0 < 32 * Λ := by positivity
    have := (le_div_iff₀ hpos).mp h1
    linarith
  have htend := SimpleGraph.tendsto_triangleRemovalEps_nhdsWithin_zero
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ₀, hδ₀, hδ_spec⟩ :=
    htend (η / (6 * (21 * Λ ^ 4) ^ 2)) (by positivity)
  let δ : ℝ := min (1 / 2) (δ₀ / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have heps : 6 * (21 * Λ ^ 4) ^ 2 * SimpleGraph.triangleRemovalEps (2 * δ) ≤ η := by
    have h2δ_pos : 0 < 2 * δ := mul_pos zero_lt_two hδ_pos
    have h2δ_lt : 2 * δ < δ₀ := by
      have : δ ≤ δ₀ / 4 := min_le_right _ _; linarith
    have hdist := hδ_spec h2δ_pos
      (by rw [Real.dist_eq, sub_zero, abs_of_pos h2δ_pos]; exact h2δ_lt)
    rw [Real.dist_eq, sub_zero, abs_of_pos (SimpleGraph.triangleRemovalEps_pos h2δ_pos)] at hdist
    have hm := (lt_div_iff₀ (show (0 : ℝ) < 6 * (21 * Λ ^ 4) ^ 2 by positivity)).mp hdist
    linarith
  have htend_pow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 1 - δ by linarith) (show 1 - δ < 1 by linarith)
  rw [Metric.tendsto_atTop] at htend_pow
  obtain ⟨C₀, hC₀⟩ := htend_pow (ε' / 2) (by positivity)
  let C : ℕ := max K₀ C₀
  have hC_ge_K₀ : K₀ ≤ C := le_max_left _ _
  have hC_ge_C₀ : C₀ ≤ C := le_max_right _ _
  have hpow_C : (1 - δ) ^ C ≤ ε' / 2 := by
    have hdist := hC₀ C hC_ge_C₀
    have hnn : 0 ≤ (1 - δ) ^ C := pow_nonneg (by linarith) C
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
    exact hdist.le
  refine ⟨C, (Nat.succ_le_of_lt hK₀_pos).trans hC_ge_K₀, fun {G} _ _ {A B} hA hB hAB ↦ ?_⟩
  by_cases hexp : 2 * lam * (#A : ℝ) ≤ randomAddExp A B K₀
  · refine ⟨A, Subset.rfl, B, Subset.rfl, id, hA, hB, ?_, ?_, ?_⟩
    · exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
    · exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
    · have hmono := randomAddExp_mono A hB hC_ge_K₀
      have hn_nn : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg _
      have hmin : min ((1 - ε) * (#(A + B) : ℝ)) (min (lam * (#A : ℝ)) (lam * (#B : ℝ))) ≤
          2 * lam * (#A : ℝ) :=
        (min_le_right _ _).trans
          ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right (by linarith) hn_nn))
      exact hmin.trans (hexp.trans hmono)
  · replace hexp := not_le.mp hexp
    obtain ⟨A₁, hA₁_sub, B₁, hB₁_sub, hsym₁, hA₁_card, hB₁_card, hadd₁⟩ :=
      exists_subset_card_add_le_of_randomAddExp_lt hA hB hAB hlam hε'_pos hε'_le
        hK₀_pos hK₀_ge hexp
    have hadd₁_Λ : (#(A₁ + B₁) : ℝ) ≤ Λ * (#A : ℝ) :=
      hadd₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
    obtain ⟨A', hA'_sub, B', hB'_sub, hsym', hA'_ge, hB'_ge, hU_le⟩ :=
      exists_underrep_le_by_iter hA hAB hA₁_sub hB₁_sub hA₁_card hB₁_card hΛ hε'_pos hε'_le
        hη_le hη_pot hδ_pos heps hadd₁_Λ #(A₁ + B₁) A₁ B₁ Subset.rfl Subset.rfl le_rfl hsym₁
        (by simp) (by simp)
    have hn_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have h12 : (1 / 2 : ℝ) ≤ 1 - ε' / 2 := by linarith
    have hA'_ne : A'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
      ((mul_pos (by norm_num) hn_pos).trans_le
        ((mul_le_mul_of_nonneg_right h12 hn_pos.le).trans hA'_ge)))
    have hB'_ne : B'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
      ((mul_pos (by norm_num) hB_pos).trans_le
        ((mul_le_mul_of_nonneg_right h12 hB_pos.le).trans hB'_ge)))
    have hB'_le_A : #B' ≤ #A :=
      (Finset.card_le_card (hB'_sub.trans hB₁_sub)).trans hAB.symm.le
    have hrand := randomAddExp_ge_of_small_underrep hB'_ne hB'_le_A
      (show ε' ≤ 2 by linarith) hpow_C hU_le
    have h1ε : 1 - ε ≤ 1 - ε' / 2 := by linarith
    have h1ε' : 1 - ε ≤ 1 - ε' := by linarith
    refine ⟨A', hA'_sub.trans hA₁_sub, B', hB'_sub.trans hB₁_sub, hsym', hA'_ne, hB'_ne,
      (mul_le_mul_of_nonneg_right h1ε hn_pos.le).trans hA'_ge,
      (mul_le_mul_of_nonneg_right h1ε hB_pos.le).trans hB'_ge, ?_⟩
    exact (min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_right h1ε' (Nat.cast_nonneg _)).trans hrand)

/-- **Bollobás–Leader–Tiba Almost-All Sumset Regularization** (expectation form): for all
`lam > 0` and `ε > 0`, there exists `C ≥ 1` such that for any finite nonempty subsets `A, B` of an
abelian group `G` with `#A = #B`, there exist nonempty subsets `A' ⊆ A` and `B' ⊆ B` of size at
least `(1 - ε) * #A` and `(1 - ε) * #B` such that `C` independent uniform samples from `B'` recover
in expectation at least `min ((1 - ε) * #(A' + B')) (min (lam * #A) (lam * #B))` elements of
`A' + B'`. -/
theorem exists_almost_all_subsets_random_add_ge {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G},
        A.Nonempty → B.Nonempty → #A = #B →
          ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
            (1 - ε) * (#A : ℝ) ≤ (#A' : ℝ) ∧ (1 - ε) * (#B : ℝ) ≤ (#B' : ℝ) ∧
            min ((1 - ε) * (#(A' + B') : ℝ)) (min (lam * (#A : ℝ)) (lam * (#B : ℝ))) ≤
              ((#B' : ℝ) ^ C)⁻¹ *
                ∑ f : Fin C → ↥B', (#(A' + Finset.univ.image (fun i ↦ (f i : G))) : ℝ) := by
  obtain ⟨C, hC, hcore⟩ := exists_almost_all_core hlam hε
  refine ⟨C, hC, fun hA hB hAB ↦ ?_⟩
  obtain ⟨A', hA', B', hB', -, hA'ne, hB'ne, hcA, hcB, hexp⟩ := hcore hA hB hAB
  exact ⟨A', hA', B', hB', hA'ne, hB'ne, hcA, hcB, hexp⟩

/-- **Bollobás–Leader–Tiba Almost-All Sumset Regularization** (bounded-sumset existential form):
for all `lam > 0` and `ε > 0`, there exists `C ≥ 1` such that for any finite nonempty subsets
`A, B` of an abelian group `G` with `#A = #B` and `#(A + B) ≤ lam * #A`, there exist nonempty
`A' ⊆ A` and `B' ⊆ B` with `#A' ≥ (1 - ε) * #A`, `#B' ≥ (1 - ε) * #B`, and `B'' ⊆ B'` with
`#B'' ≤ C` and `#(A' + B'') ≥ (1 - ε) * #(A' + B')`. -/
theorem exists_almost_all_subsets_add_ge {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G},
        A.Nonempty → B.Nonempty → #A = #B → (#(A + B) : ℝ) ≤ lam * (#A : ℝ) →
          ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
            (1 - ε) * (#A : ℝ) ≤ (#A' : ℝ) ∧ (1 - ε) * (#B : ℝ) ≤ (#B' : ℝ) ∧
            ∃ B'' ⊆ B', #B'' ≤ C ∧ (1 - ε) * (#(A' + B') : ℝ) ≤ (#(A' + B'') : ℝ) := by
  obtain ⟨C, hC, hcore⟩ := exists_almost_all_core hlam hε
  refine ⟨C, hC, fun {G} _ _ {A B} hA hB hAB hsum_le ↦ ?_⟩
  obtain ⟨A', hA', B', hB', -, hA'ne, hB'ne, hcA, hcB, hexp⟩ := hcore hA hB hAB
  have hAB'_le : (#(A' + B') : ℝ) ≤ lam * (#A : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.add_subset_add hA' hB'))).trans hsum_le
  have hBn : (#B : ℝ) = (#A : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hAB.symm
  have hmin_eq : (1 - ε) * (#(A' + B') : ℝ) ≤
      min ((1 - ε) * (#(A' + B') : ℝ)) (min (lam * (#A : ℝ)) (lam * (#B : ℝ))) := by
    have h1 : (1 - ε) * (#(A' + B') : ℝ) ≤ (#(A' + B') : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
    exact le_min le_rfl (le_min (h1.trans hAB'_le) (by rw [hBn]; exact h1.trans hAB'_le))
  have havg := hmin_eq.trans hexp
  have hexists_f : ∃ f : Fin C → ↥B',
      (1 - ε) * (#(A' + B') : ℝ) ≤ (#(A' + Finset.univ.image (fun i ↦ (f i : G))) : ℝ) := by
    by_contra! hlt
    have ⟨b₀, hb₀⟩ := hB'ne
    have hne_pi : (Finset.univ : Finset (Fin C → ↥B')).Nonempty :=
      ⟨fun _ ↦ ⟨b₀, hb₀⟩, Finset.mem_univ _⟩
    have hsum_lt : (∑ f : Fin C → ↥B', (#(A' + Finset.univ.image (fun i ↦ (f i : G))) : ℝ)) <
        (#B' : ℝ) ^ C * ((1 - ε) * (#(A' + B') : ℝ)) := by
      calc (∑ f : Fin C → ↥B', (#(A' + Finset.univ.image (fun i ↦ (f i : G))) : ℝ))
          < ∑ _ : Fin C → ↥B', ((1 - ε) * (#(A' + B') : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hne_pi fun f _ ↦ hlt f
        _ = (#B' : ℝ) ^ C * ((1 - ε) * (#(A' + B') : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
    have hB'_pow_pos : (0 : ℝ) < (#B' : ℝ) ^ C :=
      pow_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hB'ne)) C
    rw [inv_mul_eq_div] at havg
    have := (le_div_iff₀ hB'_pow_pos).mp havg
    linarith
  obtain ⟨f, hf⟩ := hexists_f
  refine ⟨A', hA', B', hB', hA'ne, hB'ne, hcA, hcB,
    Finset.univ.image (fun i ↦ (f i : G)), ?_, ?_, hf⟩
  · intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact (f i).property
  · exact Finset.card_image_le.trans (by simp)

/-- Symmetric **Bollobás–Leader–Tiba Almost-All Sumset Regularization** (expectation form): for all
`lam > 0` and `ε > 0`, there exists `C ≥ 1` such that every finite nonempty `A ⊆ G` contains a
nonempty subset `A' ⊆ A` with `#A' ≥ (1 - ε) * #A` whose `C`-sample random sumset has expected size
at least `min ((1 - ε) * #(A' + A')) (lam * #A)`. -/
theorem exists_almost_all_subset_random_add_ge {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G},
        A.Nonempty →
          ∃ A' ⊆ A, A'.Nonempty ∧ (1 - ε) * (#A : ℝ) ≤ (#A' : ℝ) ∧
            min ((1 - ε) * (#(A' + A') : ℝ)) (lam * (#A : ℝ)) ≤
              ((#A' : ℝ) ^ C)⁻¹ *
                ∑ f : Fin C → ↥A', (#(A' + Finset.univ.image (fun i ↦ (f i : G))) : ℝ) := by
  obtain ⟨C, hC, hcore⟩ := exists_almost_all_core hlam hε
  refine ⟨C, hC, fun {G} _ _ {A} hA ↦ ?_⟩
  obtain ⟨A', hA', B', _, hsym, hA'ne, _, hcA, _, hexp⟩ := hcore hA hA rfl
  cases (hsym rfl).symm
  exact ⟨A', hA', hA'ne, hcA, by simpa only [min_self] using hexp⟩

/-- Symmetric **Bollobás–Leader–Tiba Almost-All Sumset Regularization** (bounded-doubling
existential form): for all `lam > 0` and `ε > 0`, there exists `C ≥ 1` such that every finite
nonempty `A ⊆ G` with `#(A + A) ≤ lam * #A` contains `A' ⊆ A` (`#A' ≥ (1 - ε) * #A`) and `A'' ⊆ A'`
(`#A'' ≤ C`) with `#(A' + A'') ≥ (1 - ε) * #(A' + A')`. -/
theorem exists_almost_all_subset_add_ge {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G},
        A.Nonempty → (#(A + A) : ℝ) ≤ lam * (#A : ℝ) →
          ∃ A' ⊆ A, A'.Nonempty ∧ (1 - ε) * (#A : ℝ) ≤ (#A' : ℝ) ∧
            ∃ A'' ⊆ A', #A'' ≤ C ∧ (1 - ε) * (#(A' + A') : ℝ) ≤ (#(A' + A'') : ℝ) := by
  obtain ⟨C, hC, hrand⟩ := exists_almost_all_subset_random_add_ge hlam hε
  refine ⟨C, hC, fun {G} _ _ {A} hA hAA ↦ ?_⟩
  obtain ⟨A', hA', hA'ne, hcA, hexp⟩ := hrand hA
  have hAA'_le : (#(A' + A') : ℝ) ≤ lam * (#A : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.add_subset_add hA' hA'))).trans hAA
  have hmin_eq : (1 - ε) * (#(A' + A') : ℝ) ≤
      min ((1 - ε) * (#(A' + A') : ℝ)) (lam * (#A : ℝ)) :=
    le_min le_rfl ((mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)).trans hAA'_le)
  have havg := hmin_eq.trans hexp
  have hexists_f : ∃ f : Fin C → ↥A',
      (1 - ε) * (#(A' + A') : ℝ) ≤ (#(A' + Finset.univ.image (fun i ↦ (f i : G))) : ℝ) := by
    by_contra! hlt
    have ⟨a₀, ha₀⟩ := hA'ne
    have hne_pi : (Finset.univ : Finset (Fin C → ↥A')).Nonempty :=
      ⟨fun _ ↦ ⟨a₀, ha₀⟩, Finset.mem_univ _⟩
    have hsum_lt : (∑ f : Fin C → ↥A', (#(A' + Finset.univ.image (fun i ↦ (f i : G))) : ℝ)) <
        (#A' : ℝ) ^ C * ((1 - ε) * (#(A' + A') : ℝ)) := by
      calc (∑ f : Fin C → ↥A', (#(A' + Finset.univ.image (fun i ↦ (f i : G))) : ℝ))
          < ∑ _ : Fin C → ↥A', ((1 - ε) * (#(A' + A') : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hne_pi fun f _ ↦ hlt f
        _ = (#A' : ℝ) ^ C * ((1 - ε) * (#(A' + A') : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
    have hA'_pow_pos : (0 : ℝ) < (#A' : ℝ) ^ C :=
      pow_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA'ne)) C
    rw [inv_mul_eq_div] at havg
    have := (le_div_iff₀ hA'_pow_pos).mp havg
    linarith
  obtain ⟨f, hf⟩ := hexists_f
  refine ⟨A', hA', hA'ne, hcA, Finset.univ.image (fun i ↦ (f i : G)), ?_, ?_, hf⟩
  · intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact (f i).property
  · exact Finset.card_image_le.trans (by simp)

end AlmostAllRegularization

end Finset
