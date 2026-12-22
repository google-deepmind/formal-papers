module

public import PaperLib.InformationTheory.Coding.PrescribedDistance
public import TauCeti.InformationTheory.Coding.Krawtchouk

/-!
# Nonlinear Hamming Krawtchouk Positivity and Length-4 Prescribed-Distance Bound

This module establishes the nonlinear Delsarte–MacWilliams (Krawtchouk) positivity inequality in
finite Hamming spaces `ι → Ω` directly on `TauCeti.krawtchouk` and `TauCeti.IsPrescribedDistCode`,
together with its sharp length-`4` `{2, 4}`-distance consequence:

1. **Ordered distance distribution (`TauCeti.codeDistCount`)**: counts ordered pairs
   `(x, y) ∈ B × B` at Hamming distance `d`, with `codeDistCount_def`, `codeDistCount_zero`, and
   `sum_codeDistCount_eq_sq`.
2. **Nonlinear Hamming Krawtchouk positivity (Delsarte–MacWilliams inequality)**:
   `TauCeti.hamming_krawtchouk_positivity` and `TauCeti.sum_codeDistCount_mul_krawtchouk_nonneg`
   prove `0 ≤ ∑ x ∈ B, ∑ y ∈ B, krawtchouk |Ω| |ι| j (hammingDist x y)` for every finite code `B`
   in `ι → Ω` and every degree `j : ℕ`, via the positive-semidefinite tensor-product kernel
   decomposition.
3. **Exact length-4 Krawtchouk evaluations and local `{2, 4}`-distance bound**:
   `TauCeti.card_le_sq_of_card_four_isPrescribedDistCode_two_four` proves `B.card ≤ |Ω| ^ 2` for
   every `{2, 4}`-distance code `B ⊆ ι → Ω` with `|ι| = 4` and `4 ≤ |Ω|`.

## Main declarations

- `TauCeti.codeDistCount`, `TauCeti.codeDistCount_def`, `TauCeti.codeDistCount_zero`,
  `TauCeti.sum_codeDistCount_eq_sq`
- `TauCeti.hamming_krawtchouk_positivity`, `TauCeti.sum_codeDistCount_mul_krawtchouk_nonneg`
- `TauCeti.krawtchouk_four_one_zero`, `TauCeti.krawtchouk_four_one_two`,
  `TauCeti.krawtchouk_four_one_four`, `TauCeti.krawtchouk_four_three_zero`,
  `TauCeti.krawtchouk_four_three_two`, `TauCeti.krawtchouk_four_three_four`
- `TauCeti.card_le_sq_of_card_four_isPrescribedDistCode_two_four`
- `TauCeti.exists_codeDistCount_witness_fin_four`
-/

@[expose] public section

namespace TauCeti

open Finset

/-! ### 1. Ordered Distance Distribution and Nonlinear Krawtchouk Positivity -/

section KrawtchoukPositivity

variable {ι Ω : Type*}

/-- The number of ordered pairs `(x, y) ∈ B × B` at Hamming distance `d`. -/
def codeDistCount [Fintype ι] [DecidableEq Ω] (B : Finset (ι → Ω)) (d : ℕ) : ℕ :=
  ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = d).card

/-- Definitional expansion of `TauCeti.codeDistCount`. -/
theorem codeDistCount_def [Fintype ι] [DecidableEq Ω] (B : Finset (ι → Ω)) (d : ℕ) :
    codeDistCount B d = ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = d).card :=
  rfl

/-- The number of ordered pairs in `B × B` at Hamming distance `0` equals `B.card`. -/
@[simp]
theorem codeDistCount_zero [Fintype ι] [DecidableEq Ω] (B : Finset (ι → Ω)) :
    codeDistCount B 0 = B.card := by
  rw [codeDistCount_def]
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun x hx ↦ ⟨(x, x), by simp [hx], rfl⟩)
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · have h1 : p₁.1 = p₁.2 := hammingDist_eq_zero.mp (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 = p₂.2 := hammingDist_eq_zero.mp (Finset.mem_filter.mp hp₂).2
    exact Prod.ext h (h1.symm.trans (h.trans h2))

/-- Summing `codeDistCount B d` over all `d ∈ range (Fintype.card ι + 1)` gives `B.card ^ 2`. -/
theorem sum_codeDistCount_eq_sq [Fintype ι] [DecidableEq Ω] (B : Finset (ι → Ω)) :
    ∑ d ∈ Finset.range (Fintype.card ι + 1), codeDistCount B d = B.card ^ 2 := by
  simp_rw [codeDistCount_def]
  rw [← Finset.card_biUnion]
  · have hEq :
        (Finset.range (Fintype.card ι + 1)).biUnion
          (fun d ↦ (B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = d) = B ×ˢ B := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Nat.lt_succ_iff]
      constructor
      · rintro ⟨-, -, hp, -⟩
        exact hp
      · intro hp
        exact ⟨hammingDist p.1 p.2, hammingDist_le_card_fintype, hp, rfl⟩
    rw [hEq, Finset.card_product, sq]
  · intro d₁ _ d₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2

private def krawtchoukKernel [Fintype Ω] [DecidableEq Ω] (a b : Ω) : ℤ :=
  if a = b then (Fintype.card Ω : ℤ) - 1 else -1

/-- Splitting a `j`-subset sum of coordinate kernels by intersection size with `{i | x i ≠ y i}`
recovers `TauCeti.krawtchouk`. -/
private theorem sum_powersetCard_prod_krawtchoukKernel [Fintype ι] [Fintype Ω] [DecidableEq Ω]
    (x y : ι → Ω) (j : ℕ) :
    ∑ I ∈ (Finset.univ : Finset ι).powersetCard j, ∏ i ∈ I, krawtchoukKernel (x i) (y i) =
      krawtchouk (Fintype.card Ω) (Fintype.card ι) j (hammingDist x y) := by
  classical
  let D : Finset ι := Finset.univ.filter fun i ↦ x i ≠ y i
  have hDcard : D.card = hammingDist x y := rfl
  have hDcCard : Dᶜ.card = Fintype.card ι - hammingDist x y := by
    rw [Finset.card_compl, hDcard]
  have hprod : ∀ I : Finset ι,
      ∏ i ∈ I, krawtchoukKernel (x i) (y i) =
        (-1 : ℤ) ^ (I ∩ D).card * ((Fintype.card Ω : ℤ) - 1) ^ (I \ D).card := by
    intro I
    rw [← Finset.prod_filter_mul_prod_filter_not I (fun i ↦ x i ≠ y i)]
    have h1 : I.filter (fun i ↦ x i ≠ y i) = I ∩ D := by
      ext i
      simp [D]
    have h2 : I.filter (fun i ↦ ¬ x i ≠ y i) = I \ D := by
      ext i
      simp [D]
    rw [h1, h2]
    have hp1 : ∏ i ∈ I ∩ D, krawtchoukKernel (x i) (y i) = (-1 : ℤ) ^ (I ∩ D).card := by
      calc
        ∏ i ∈ I ∩ D, krawtchoukKernel (x i) (y i) = ∏ _i ∈ I ∩ D, (-1 : ℤ) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : x i ≠ y i := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
          simp [krawtchoukKernel, hne]
        _ = (-1 : ℤ) ^ (I ∩ D).card := Finset.prod_const _
    have hp2 : ∏ i ∈ I \ D, krawtchoukKernel (x i) (y i) =
        ((Fintype.card Ω : ℤ) - 1) ^ (I \ D).card := by
      calc
        ∏ i ∈ I \ D, krawtchoukKernel (x i) (y i) = ∏ _i ∈ I \ D, ((Fintype.card Ω : ℤ) - 1) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have heq : x i = y i := by
            have hnot : i ∉ D := (Finset.mem_sdiff.mp hi).2
            simpa [D] using hnot
          simp [krawtchoukKernel, heq]
        _ = ((Fintype.card Ω : ℤ) - 1) ^ (I \ D).card := Finset.prod_const _
    rw [hp1, hp2]
  simp_rw [hprod]
  have hfiber :
      ∑ I ∈ (Finset.univ : Finset ι).powersetCard j,
        (-1 : ℤ) ^ (I ∩ D).card * ((Fintype.card Ω : ℤ) - 1) ^ (I \ D).card =
      ∑ a ∈ Finset.range (j + 1),
        ∑ I ∈ ((Finset.univ : Finset ι).powersetCard j).filter (fun I ↦ (I ∩ D).card = a),
          (-1 : ℤ) ^ a * ((Fintype.card Ω : ℤ) - 1) ^ (j - a) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun I : Finset ι ↦ (I ∩ D).card)
      (t := Finset.range (j + 1))]
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun I hI ↦ ?_
      have hIcard : I.card = j := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
      have ha : (I ∩ D).card = a := (Finset.mem_filter.mp hI).2
      have hsdiff : (I \ D).card = j - a := by
        have h := Finset.card_sdiff_add_card_inter I D
        omega
      rw [ha, hsdiff]
    · intro I hI
      have hIcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
      have hle : (I ∩ D).card ≤ I.card := Finset.card_le_card Finset.inter_subset_left
      exact Finset.mem_range.mpr (by omega)
  rw [hfiber, krawtchouk_def]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hbij :
      (((Finset.univ : Finset ι).powersetCard j).filter (fun I ↦ (I ∩ D).card = a)).card =
        (D.powersetCard a ×ˢ Dᶜ.powersetCard (j - a)).card := by
    refine Finset.card_bij (fun I _ ↦ (I ∩ D, I \ D)) ?_ ?_ ?_
    · intro I hI
      have hIcard : I.card = j := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
      have hIa : (I ∩ D).card = a := (Finset.mem_filter.mp hI).2
      have hIsdiff : (I \ D).card = j - a := by
        have h := Finset.card_sdiff_add_card_inter I D
        omega
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hIa⟩,
        Finset.mem_powersetCard.mpr ⟨?_, hIsdiff⟩⟩
      intro i hi
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    · intro I₁ _ I₂ _ hEq
      have h1 : I₁ ∩ D = I₂ ∩ D := congrArg Prod.fst hEq
      have h2 : I₁ \ D = I₂ \ D := congrArg Prod.snd hEq
      rw [← Finset.sdiff_union_inter I₁ D, ← Finset.sdiff_union_inter I₂ D, h1, h2]
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_powersetCard.mp hp1 with ⟨hsub1, hcard1⟩
      rcases Finset.mem_powersetCard.mp hp2 with ⟨hsub2, hcard2⟩
      have hdisj : Disjoint p.1 p.2 := by
        refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
        exact Finset.mem_compl.mp (hsub2 hi2) (hsub1 hi1)
      have ha_le : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      refine ⟨p.1 ∪ p.2, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
          omega
        · have hinter : (p.1 ∪ p.2) ∩ D = p.1 := by
            ext i
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hi1 | hi2, hiD⟩
              · exact hi1
              · exact absurd hiD (Finset.mem_compl.mp (hsub2 hi2))
            · intro hi1
              exact ⟨Or.inl hi1, hsub1 hi1⟩
          rw [hinter, hcard1]
      · refine Prod.ext ?_ ?_
        · ext i
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hi1 | hi2, hiD⟩
            · exact hi1
            · exact absurd hiD (Finset.mem_compl.mp (hsub2 hi2))
          · intro hi1
            exact ⟨Or.inl hi1, hsub1 hi1⟩
        · ext i
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hi1 | hi2, hiD⟩
            · exact absurd (hsub1 hi1) hiD
            · exact hi2
          · intro hi2
            exact ⟨Or.inr hi2, Finset.mem_compl.mp (hsub2 hi2)⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    hDcard, hDcCard]
  push_cast
  ring

/-- Gram-matrix identity for the single-coordinate Krawtchouk kernel:
`m * ψ(a, b) = ∑ c : Ω, ψ(a, c) * ψ(b, c)`. -/
private theorem card_mul_krawtchoukKernel [Fintype Ω] [DecidableEq Ω] (a b : Ω) :
    (Fintype.card Ω : ℤ) * krawtchoukKernel a b =
      ∑ c : Ω, krawtchoukKernel a c * krawtchoukKernel b c := by
  by_cases hab : a = b
  · subst hab
    have hsplit :
        ∑ c : Ω, krawtchoukKernel a c * krawtchoukKernel a c =
          krawtchoukKernel a a * krawtchoukKernel a a +
            ∑ c ∈ Finset.univ.erase a, krawtchoukKernel a c * krawtchoukKernel a c := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    rw [hsplit]
    have hrest :
        ∑ c ∈ Finset.univ.erase a, krawtchoukKernel a c * krawtchoukKernel a c =
          (Fintype.card Ω : ℤ) - 1 := by
      have hcongr :
          ∑ c ∈ Finset.univ.erase a, krawtchoukKernel a c * krawtchoukKernel a c =
            ∑ _c ∈ Finset.univ.erase a, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hne : a ≠ c := (Finset.mem_erase.mp hc).1.symm
        simp [krawtchoukKernel, hne]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, nsmul_eq_mul, mul_one]
      have hpos : 1 ≤ Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨a⟩
      omega
    rw [hrest]
    simp only [krawtchoukKernel, ↓reduceIte]
    ring
  · have hsplit :
        ∑ c : Ω, krawtchoukKernel a c * krawtchoukKernel b c =
          krawtchoukKernel a a * krawtchoukKernel b a +
            (krawtchoukKernel a b * krawtchoukKernel b b +
              ∑ c ∈ (Finset.univ.erase a).erase b,
                krawtchoukKernel a c * krawtchoukKernel b c) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase (Finset.univ.erase a) _
          (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
    rw [hsplit]
    have hrest :
        ∑ c ∈ (Finset.univ.erase a).erase b, krawtchoukKernel a c * krawtchoukKernel b c =
          (Fintype.card Ω : ℤ) - 2 := by
      have hcongr :
          ∑ c ∈ (Finset.univ.erase a).erase b, krawtchoukKernel a c * krawtchoukKernel b c =
            ∑ _c ∈ (Finset.univ.erase a).erase b, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
        have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        simp [krawtchoukKernel, hca.symm, hcb.symm]
      rw [hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, nsmul_eq_mul, mul_one]
      have h2 : 2 ≤ Fintype.card Ω := by
        have hle : ({a, b} : Finset Ω).card ≤ Fintype.card Ω := Finset.card_le_univ _
        rw [Finset.card_pair hab] at hle
        exact hle
      omega
    rw [hrest]
    simp only [krawtchoukKernel, ↓reduceIte, hab, Ne.symm hab]
    ring

/-- Tensoring the single-coordinate Gram identity over a coordinate subset `I` yields a sum of
squares over `I → Ω`, proving positivity of each subset kernel quadratic form. -/
private theorem sum_sum_prod_krawtchoukKernel_nonneg [Fintype Ω] [DecidableEq Ω]
    (B : Finset (ι → Ω)) (I : Finset ι) (hΩ : 0 < Fintype.card Ω) :
    (0 : ℤ) ≤ ∑ x ∈ B, ∑ y ∈ B, ∏ i ∈ I, krawtchoukKernel (x i) (y i) := by
  classical
  have hmul :
      (Fintype.card Ω : ℤ) ^ I.card *
        (∑ x ∈ B, ∑ y ∈ B, ∏ i ∈ I, krawtchoukKernel (x i) (y i)) =
      ∑ c : I → Ω, (∑ x ∈ B, ∏ i : I, krawtchoukKernel (x i.val) (c i)) ^ 2 := by
    have hprod_id : ∀ x y : ι → Ω,
        (Fintype.card Ω : ℤ) ^ I.card * ∏ i ∈ I, krawtchoukKernel (x i) (y i) =
          ∑ c : I → Ω,
            (∏ i : I, krawtchoukKernel (x i.val) (c i)) *
              (∏ i : I, krawtchoukKernel (y i.val) (c i)) := by
      intro x y
      calc
        (Fintype.card Ω : ℤ) ^ I.card * ∏ i ∈ I, krawtchoukKernel (x i) (y i)
            = ∏ i : I, ((Fintype.card Ω : ℤ) * krawtchoukKernel (x i.val) (y i.val)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
                Finset.prod_coe_sort I (fun i ↦ krawtchoukKernel (x i) (y i))]
        _ = ∏ i : I, ∑ c : Ω, krawtchoukKernel (x i.val) c * krawtchoukKernel (y i.val) c := by
              refine Finset.prod_congr rfl fun i _ ↦ card_mul_krawtchoukKernel (x i.val) (y i.val)
        _ = ∑ c : I → Ω, ∏ i : I, krawtchoukKernel (x i.val) (c i) * krawtchoukKernel (y i.val)
            (c i) :=
              Fintype.prod_sum _
        _ = ∑ c : I → Ω,
              (∏ i : I, krawtchoukKernel (x i.val) (c i)) *
                (∏ i : I, krawtchoukKernel (y i.val) (c i)) := by
              refine Finset.sum_congr rfl fun c _ ↦ Finset.prod_mul_distrib
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hprod_id]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := B) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  have hsq_nonneg :
      (0 : ℤ) ≤ ∑ c : I → Ω, (∑ x ∈ B, ∏ i : I, krawtchoukKernel (x i.val) (c i)) ^ 2 :=
    Finset.sum_nonneg fun c _ ↦ sq_nonneg _
  rw [← hmul] at hsq_nonneg
  have hpow_pos : (0 : ℤ) < (Fintype.card Ω : ℤ) ^ I.card := by positivity
  exact nonneg_of_mul_nonneg_right hsq_nonneg hpow_pos

/-- **Nonlinear Hamming Krawtchouk positivity (Delsarte–MacWilliams inequality)**: for any finite
code `B` in `ι → Ω` and every degree `j : ℕ`, the double sum of `krawtchouk |Ω| |ι| j (d(x, y))`
over `x, y ∈ B` is nonnegative. -/
theorem hamming_krawtchouk_positivity [Fintype ι] [Fintype Ω] [DecidableEq Ω]
    (B : Finset (ι → Ω)) (j : ℕ) :
    (0 : ℤ) ≤ ∑ x ∈ B, ∑ y ∈ B,
      krawtchouk (Fintype.card Ω) (Fintype.card ι) j (hammingDist x y) := by
  classical
  by_cases hΩ : Fintype.card Ω = 0
  · by_cases hB : B = ∅
    · simp [hB]
    · obtain ⟨x₀, hx₀⟩ := Finset.ne_empty_iff_nonempty.mp hB
      have hι0 : Fintype.card ι = 0 := by
        by_contra hne
        have ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
        have hpos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨x₀ i⟩
        omega
      rcases j with _ | j'
      · simp only [krawtchouk_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        positivity
      · refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
        have hd : hammingDist x y = 0 :=
          Nat.le_zero.mp (hammingDist_le_card_fintype.trans hι0.le)
        rw [hΩ, hι0, hd, krawtchouk_eq_zero_of_lt 0 0 (j' + 1) 0 le_rfl (Nat.succ_pos j')]
  · have hΩpos : 0 < Fintype.card Ω := Nat.pos_of_ne_zero hΩ
    simp_rw [← sum_powersetCard_prod_krawtchoukKernel]
    rw [Finset.sum_comm]
    have hswap :
        ∑ y ∈ B, ∑ I ∈ (Finset.univ : Finset ι).powersetCard j,
          ∑ x ∈ B, ∏ i ∈ I, krawtchoukKernel (x i) (y i) =
        ∑ I ∈ (Finset.univ : Finset ι).powersetCard j,
          ∑ x ∈ B, ∑ y ∈ B, ∏ i ∈ I, krawtchoukKernel (x i) (y i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_comm
    calc
      (0 : ℤ) ≤ ∑ I ∈ (Finset.univ : Finset ι).powersetCard j,
          ∑ x ∈ B, ∑ y ∈ B, ∏ i ∈ I, krawtchoukKernel (x i) (y i) :=
        Finset.sum_nonneg fun I _ ↦ sum_sum_prod_krawtchoukKernel_nonneg B I hΩpos
      _ = ∑ y ∈ B, ∑ I ∈ (Finset.univ : Finset ι).powersetCard j,
            ∑ x ∈ B, ∏ i ∈ I, krawtchoukKernel (x i) (y i) := hswap.symm
      _ = ∑ y ∈ B, ∑ x ∈ B, ∑ I ∈ (Finset.univ : Finset ι).powersetCard j,
            ∏ i ∈ I, krawtchoukKernel (x i) (y i) := by
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm

/-- Distance-distribution form of the Delsarte–MacWilliams inequality: for every finite code `B`
in `ι → Ω` and every degree `j : ℕ`,
`0 ≤ ∑ d ∈ range (Fintype.card ι + 1), codeDistCount B d * krawtchouk |Ω| |ι| j d`. -/
theorem sum_codeDistCount_mul_krawtchouk_nonneg [Fintype ι] [Fintype Ω] [DecidableEq Ω]
    (B : Finset (ι → Ω)) (j : ℕ) :
    (0 : ℤ) ≤ ∑ d ∈ Finset.range (Fintype.card ι + 1),
      (codeDistCount B d : ℤ) * krawtchouk (Fintype.card Ω) (Fintype.card ι) j d := by
  have hsum :
      ∑ d ∈ Finset.range (Fintype.card ι + 1),
        (codeDistCount B d : ℤ) * krawtchouk (Fintype.card Ω) (Fintype.card ι) j d =
      ∑ x ∈ B, ∑ y ∈ B, krawtchouk (Fintype.card Ω) (Fintype.card ι) j (hammingDist x y) := by
    rw [← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : (ι → Ω) × (ι → Ω) ↦ hammingDist p.1 p.2)
      (t := Finset.range (Fintype.card ι + 1))]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [codeDistCount_def]
      calc
        (((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = d).card : ℤ) *
            krawtchouk (Fintype.card Ω) (Fintype.card ι) j d
            = ∑ _p ∈ (B ×ˢ B).filter (fun p ↦ hammingDist p.1 p.2 = d),
                krawtchouk (Fintype.card Ω) (Fintype.card ι) j d := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ p ∈ (B ×ˢ B).filter (fun p ↦ hammingDist p.1 p.2 = d),
              krawtchouk (Fintype.card Ω) (Fintype.card ι) j (hammingDist p.1 p.2) := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              rw [(Finset.mem_filter.mp hp).2]
    · intro p _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hammingDist_le_card_fintype)
  rw [hsum]
  exact hamming_krawtchouk_positivity B j

/-! ### 2. Exact Length-`4` Krawtchouk Evaluations and the Local `{2, 4}`-Distance Bound -/

/-- Exact value $K_1^{(m, 4)}(0) = 4(m - 1)$. -/
theorem krawtchouk_four_one_zero (m : ℕ) :
    krawtchouk m 4 1 0 = 4 * ((m : ℤ) - 1) := by
  rw [krawtchouk_def]
  simp [Finset.sum_range_succ]
  ring

/-- Exact value $K_1^{(m, 4)}(2) = 2m - 4$. -/
theorem krawtchouk_four_one_two (m : ℕ) :
    krawtchouk m 4 1 2 = 2 * (m : ℤ) - 4 := by
  rw [krawtchouk_def]
  simp [Finset.sum_range_succ]
  ring

/-- Exact value $K_1^{(m, 4)}(4) = -4$. -/
theorem krawtchouk_four_one_four (m : ℕ) :
    krawtchouk m 4 1 4 = -4 := by
  rw [krawtchouk_def]
  simp [Finset.sum_range_succ]

/-- Exact value $K_3^{(m, 4)}(0) = 4(m - 1)^3$. -/
theorem krawtchouk_four_three_zero (m : ℕ) :
    krawtchouk m 4 3 0 = 4 * ((m : ℤ) - 1) ^ 3 := by
  rw [krawtchouk_def]
  simp [Finset.sum_range_succ]
  ring

/-- Exact value $K_3^{(m, 4)}(2) = -2(m - 1)(m - 2)$. -/
theorem krawtchouk_four_three_two (m : ℕ) :
    krawtchouk m 4 3 2 = -2 * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
  rw [krawtchouk_def]
  simp [Finset.sum_range_succ]
  ring

/-- Exact value $K_3^{(m, 4)}(4) = -4$. -/
theorem krawtchouk_four_three_four (m : ℕ) :
    krawtchouk m 4 3 4 = -4 := by
  rw [krawtchouk_def]
  simp [Finset.sum_range_succ]

/-- **Local length-`4` `{2, 4}`-distance bound**: every `{2, 4}`-distance code `B` of length `4`
over an alphabet `Ω` of size `m ≥ 4` satisfies `B.card ≤ m ^ 2`. -/
theorem card_le_sq_of_card_four_isPrescribedDistCode_two_four [Fintype ι] [Fintype Ω]
    [DecidableEq Ω] (hι : Fintype.card ι = 4) (hm : 4 ≤ Fintype.card Ω) {B : Finset (ι → Ω)}
    (hB : IsPrescribedDistCode ({2, 4} : Set ℕ) B) :
    B.card ≤ (Fintype.card Ω) ^ 2 := by
  set m : ℕ := Fintype.card Ω
  have hcount_zero : ∀ d : ℕ, d ≠ 0 → d ≠ 2 → d ≠ 4 → codeDistCount B d = 0 := by
    intro d hd0 hd2 hd4
    rw [codeDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy hdist
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    have hne : x ≠ y := by
      intro heq
      rw [heq, hammingDist_self] at hdist
      exact hd0 hdist.symm
    have hmem := hB x hx y hy hne
    rw [hdist] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h2 | h4
    · exact hd2 h2
    · exact hd4 h4
  have hA1 : codeDistCount B 1 = 0 := hcount_zero 1 (by decide) (by decide) (by decide)
  have hA3 : codeDistCount B 3 = 0 := hcount_zero 3 (by decide) (by decide) (by decide)
  have hsum_sq : B.card + codeDistCount B 2 + codeDistCount B 4 = B.card ^ 2 := by
    have h := sum_codeDistCount_eq_sq B
    rw [hι] at h
    simpa [Finset.sum_range_succ, codeDistCount_zero, hA1, hA3, add_assoc] using h
  have hK1 : (0 : ℤ) ≤
      (B.card : ℤ) * (4 * ((m : ℤ) - 1)) +
        (codeDistCount B 2 : ℤ) * (2 * (m : ℤ) - 4) +
        (codeDistCount B 4 : ℤ) * (-4) := by
    have h := sum_codeDistCount_mul_krawtchouk_nonneg B 1
    rw [hι] at h
    simpa [Finset.sum_range_succ, codeDistCount_zero, hA1, hA3,
      krawtchouk_four_one_zero, krawtchouk_four_one_two, krawtchouk_four_one_four,
      add_assoc] using h
  have hK3 : (0 : ℤ) ≤
      (B.card : ℤ) * (4 * ((m : ℤ) - 1) ^ 3) +
        (codeDistCount B 2 : ℤ) * (-2 * ((m : ℤ) - 1) * ((m : ℤ) - 2)) +
        (codeDistCount B 4 : ℤ) * (-4) := by
    have h := sum_codeDistCount_mul_krawtchouk_nonneg B 3
    rw [hι] at h
    simpa [Finset.sum_range_succ, codeDistCount_zero, hA1, hA3,
      krawtchouk_four_three_zero, krawtchouk_four_three_two, krawtchouk_four_three_four,
      add_assoc] using h
  have hsum_Z : (B.card : ℤ) + (codeDistCount B 2 : ℤ) + (codeDistCount B 4 : ℤ) =
      (B.card : ℤ) ^ 2 := by
    exact_mod_cast hsum_sq
  have hcomb : (0 : ℤ) ≤ ((m : ℤ) - 1) *
      ((B.card : ℤ) * (4 * ((m : ℤ) - 1)) +
        (codeDistCount B 2 : ℤ) * (2 * (m : ℤ) - 4) +
        (codeDistCount B 4 : ℤ) * (-4)) +
      ((B.card : ℤ) * (4 * ((m : ℤ) - 1) ^ 3) +
        (codeDistCount B 2 : ℤ) * (-2 * ((m : ℤ) - 1) * ((m : ℤ) - 2)) +
        (codeDistCount B 4 : ℤ) * (-4)) :=
    add_nonneg (mul_nonneg (by omega) hK1) hK3
  have hA4_mul : 4 * (m : ℤ) * (codeDistCount B 4 : ℤ) ≤
      4 * (m : ℤ) * ((m : ℤ) - 1) ^ 2 * (B.card : ℤ) := by
    linarith
  have h4m_pos : (0 : ℤ) < 4 * (m : ℤ) := by omega
  have hA4_le : (codeDistCount B 4 : ℤ) ≤ ((m : ℤ) - 1) ^ 2 * (B.card : ℤ) := by
    have h1 : (codeDistCount B 4 : ℤ) * (4 * (m : ℤ)) ≤
        (((m : ℤ) - 1) ^ 2 * (B.card : ℤ)) * (4 * (m : ℤ)) := by
      linarith
    exact le_of_mul_le_mul_right h1 h4m_pos
  have hcoeff_nonneg : (0 : ℤ) ≤ 2 * ((m : ℤ) - 1) * ((m : ℤ) - 2) - 4 := by
    nlinarith
  have hstep :
      2 * ((m : ℤ) - 1) * ((m : ℤ) - 2) * (B.card : ℤ) ^ 2 ≤
        (4 * ((m : ℤ) - 1) ^ 3 + 2 * ((m : ℤ) - 1) * ((m : ℤ) - 2)) * (B.card : ℤ) +
          (2 * ((m : ℤ) - 1) * ((m : ℤ) - 2) - 4) * (codeDistCount B 4 : ℤ) := by
    nlinarith
  have hbound :
      2 * ((m : ℤ) - 1) * ((m : ℤ) - 2) * (B.card : ℤ) ^ 2 ≤
        2 * ((m : ℤ) - 1) * ((m : ℤ) - 2) * (m : ℤ) ^ 2 * (B.card : ℤ) := by
    have hmul := mul_le_mul_of_nonneg_left hA4_le hcoeff_nonneg
    nlinarith
  by_cases hB0 : B.card = 0
  · rw [hB0]
    exact Nat.zero_le _
  · have hpos : (0 : ℤ) < 2 * ((m : ℤ) - 1) * ((m : ℤ) - 2) * (B.card : ℤ) := by
      have hm1 : (0 : ℤ) < (m : ℤ) - 1 := by omega
      have hm2 : (0 : ℤ) < (m : ℤ) - 2 := by omega
      have hBpos : (0 : ℤ) < (B.card : ℤ) := by omega
      positivity
    have hZ : (B.card : ℤ) ≤ (m : ℤ) ^ 2 := by
      have h1 :
          (B.card : ℤ) * (2 * ((m : ℤ) - 1) * ((m : ℤ) - 2) * (B.card : ℤ)) ≤
            ((m : ℤ) ^ 2) * (2 * ((m : ℤ) - 1) * ((m : ℤ) - 2) * (B.card : ℤ)) := by
        linarith
      exact le_of_mul_le_mul_right h1 hpos
    exact_mod_cast hZ

end KrawtchoukPositivity

/-! ### 3. Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness on the nontrivial Hamming space `Fin 4 → Fin 4`: the standard `{2, 4}`-code
`stdTwoFourCode (1 : Fin 4)` satisfies `IsPrescribedDistCode {2, 4}`, has size `7 ≤ 4 ^ 2`, and
has `codeDistCount` equal to `7` at distance `0`. -/
theorem exists_codeDistCount_witness_fin_four :
    ∃ B : Finset (Fin 4 → Fin 4),
      IsPrescribedDistCode ({2, 4} : Set ℕ) B ∧
        codeDistCount B 0 = 7 ∧ B.card ≤ (Fintype.card (Fin 4)) ^ 2 := by
  let B : Finset (Fin 4 → Fin 4) := stdTwoFourCode (1 : Fin 4)
  have hB : IsPrescribedDistCode ({2, 4} : Set ℕ) B :=
    isPrescribedDistCode_stdTwoFourCode (by decide)
  have hcard : B.card = 7 := by
    rw [card_stdTwoFourCode (by decide)]
    decide
  exact ⟨B, hB, by rw [codeDistCount_zero, hcard],
    card_le_sq_of_card_four_isPrescribedDistCode_two_four (by decide) (by decide) hB⟩

end Witness

end TauCeti
