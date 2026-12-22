module

public import PaperLib.InformationTheory.Coding.BinaryHamming

/-!
# Nonlinear Perfect Codes, Vasil'ev Switching, and Covering Bounds

This module develops nonlinear binary `1`-perfect codes, parity extensions and single-coordinate
puncturings, Vasil'ev's doubling construction, the Etzion–Vardy switching lemma, and finite
covering-code lower bounds on canonical `Set (ι → ZMod 2)`, `Finset (ι → ZMod 2)`, and
`LinearCode (ZMod 2) ι` carriers.

## Main declarations

* `InformationTheory.translateCode`, `InformationTheory.IsZeroedCode`,
  `InformationTheory.binaryParityExtend`, `InformationTheory.binaryParityExtension`,
  `InformationTheory.punctureWordAt`, `InformationTheory.punctureCodeAt`.
* `InformationTheory.IsExtendedZeroedPerfect`,
  `InformationTheory.isExtendedZeroedPerfect_binaryParityExtension`,
  `InformationTheory.isPerfectCode_punctureCodeAt_of_isExtendedZeroedPerfect`,
  `InformationTheory.natCard_of_isExtendedZeroedPerfect`,
  `InformationTheory.four_le_hammingDist_of_isExtendedZeroedPerfect`,
  `InformationTheory.IsOddTranslateOf`, `InformationTheory.IsEvenTranslateOf`,
  `InformationTheory.existsUnique_hammingDist_one_of_isExtendedZeroedPerfect`,
  `InformationTheory.existsUnique_hammingDist_one_of_isOddTranslateOf`,
  `InformationTheory.existsUnique_hammingDist_one_of_isEvenTranslateOf`,
  `InformationTheory.card_weight_one_of_isOddTranslateOf`,
  `InformationTheory.card_weight_two_of_isEvenTranslateOf`.
* `InformationTheory.vasilievWord`, `InformationTheory.vasilievCode`,
  `InformationTheory.natCard_vasilievCode`, `InformationTheory.isPerfectCode_vasilievCode`,
  `InformationTheory.zero_mem_vasilievCode_iff`,
  `InformationTheory.exists_two_zeroed_perfect_codes_diff_single_coord`.
* `InformationTheory.fortHedlund_lower_bound`, `InformationTheory.fortHedlund_lower_bound_ceil`,
  `InformationTheory.overCovering`, `InformationTheory.overCovering_nonneg`,
  `InformationTheory.odd_overCovering_hammingBall_of_notMem`,
  `InformationTheory.vanWee_binary_one_covering_bound`,
  `InformationTheory.coveringRadius_le_iff_exists_subset_sum`, and `[Nontrivial]` witnesses
  `InformationTheory.vasiliev_witness_fin_seven`, `InformationTheory.fortHedlund_witness_fin_four`,
  `InformationTheory.vanWee_witness_fin_two`, `InformationTheory.vanWee_sharpness_odd_fin_three`.

## References

* Avital Boruchovsky, Tuvi Etzion, Ron M. Roth, *On Nearly Perfect Covering Codes*,
  arXiv:2405.00258 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Matrix Set TauCeti

namespace InformationTheory

/-! ### Elementary binary arithmetic helpers -/

section ZModTwoHelpers

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by revert a; decide
private lemma zmod2_ne_zero_iff {a : ZMod 2} : a ≠ 0 ↔ a = 1 := by revert a; decide
private lemma zmod2_pi_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod2_add_self (x i)
private lemma zmod2_pi_add_cancel_left {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y :=
  funext fun i ↦ by rw [Pi.add_apply, Pi.add_apply, ← add_assoc, zmod2_add_self, zero_add]
private lemma zmod2_pi_add_cancel_right {ι : Type*} (x y : ι → ZMod 2) : (x + y) + y = x :=
  funext fun i ↦ by rw [Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
private lemma zmod2_pi_add_cancel_sum {ι : Type*} (x a b c : ι → ZMod 2) :
    x + (a + b) + (x + c) = a + b + c := funext fun i ↦ by
  simp only [Pi.add_apply]
  generalize x i = x0; generalize a i = a0; generalize b i = b0; generalize c i = c0
  revert x0 a0 b0 c0; decide

private lemma hammingDist_zmod2_eq_hammingNorm_add {ι : Type*} [Fintype ι]
    (x y : ι → ZMod 2) : hammingDist x y = hammingNorm (x + y) := by
  rw [hammingDist_eq_hammingNorm]; congr 1; ext i
  rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, zmod2_neg_eq]

private lemma even_hammingNorm_add_iff {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    Even (hammingNorm (x + y)) ↔ (Even (hammingNorm x) ↔ Even (hammingNorm y)) := by
  have h := hammingNorm_add_add_two_mul_card_support_inter x y
  rw [Nat.even_iff, Nat.even_iff, Nat.even_iff]; omega

private lemma odd_hammingNorm_add_of_odd_of_even {ι : Type*} [Fintype ι] {x y : ι → ZMod 2}
    (hx : Odd (hammingNorm x)) (hy : Even (hammingNorm y)) : Odd (hammingNorm (x + y)) := by
  rw [← Nat.not_even_iff_odd] at hx ⊢; rw [even_hammingNorm_add_iff]; exact fun h ↦ hx (h.mpr hy)

private lemma hammingNorm_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    hammingNorm (Pi.single i (1 : ZMod 2) : ι → ZMod 2) = 1 := by
  simpa using (hammingDist_eq_one_iff_exists_single (0 : ι → ZMod 2)
    (Pi.single i (1 : ZMod 2))).mpr ⟨i, by simp⟩

private lemma hammingNorm_single_add_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    hammingNorm ((Pi.single i (1 : ZMod 2) : ι → ZMod 2) + Pi.single j 1) = 2 := by
  let v : ι → ZMod 2 := Pi.single i 1 + Pi.single j 1
  have hfilt : (Finset.univ.filter fun k : ι ↦ v k ≠ 0) = {i, j} := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [v, Pi.single_apply, hki, hkj, hij, hij.symm]
  change hammingNorm v = 2; rw [hammingNorm, hfilt, Finset.card_pair hij]

private lemma hammingNorm_three_singles {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₁ i₂ j : ι} (h12 : i₁ ≠ i₂) (hj1 : j ≠ i₁) (hj2 : j ≠ i₂) :
    hammingNorm ((Pi.single i₁ (1 : ZMod 2) : ι → ZMod 2) + Pi.single i₂ 1 +
      Pi.single j 1) = 3 := by
  let v : ι → ZMod 2 := Pi.single i₁ 1 + Pi.single i₂ 1 + Pi.single j 1
  have hfilt : (Finset.univ.filter fun k : ι ↦ v k ≠ 0) = {i₁, i₂, j} := by
    ext k; by_cases hk1 : k = i₁ <;> by_cases hk2 : k = i₂ <;> by_cases hk3 : k = j <;>
      simp [v, Pi.single_apply, hk1, hk2, hk3, h12, h12.symm, hj1, hj1.symm, hj2, hj2.symm]
  change hammingNorm v = 3
  rw [hammingNorm, hfilt, Finset.card_insert_of_notMem, Finset.card_pair hj2.symm]
  simp [h12, hj1.symm]

private lemma isPerfectCode_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : Set (ι → ZMod 2)} (e : κ ≃ ι) {t : ℕ} (hC : IsPerfectCode C t) :
    IsPerfectCode ((fun x : ι → ZMod 2 ↦ x ∘ e) '' C) t := by
  rw [isPerfectCode_iff] at hC ⊢
  refine ⟨fun _ ⟨x₁, hx₁, h₁⟩ _ ⟨x₂, hx₂, h₂⟩ hne ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_,
    fun y ↦ ?_⟩
  · subst h₁ h₂
    have hcomp : ∀ x : ι → ZMod 2, hammingDist x (y ∘ e.symm) = hammingDist (x ∘ e) y :=
      fun x ↦ by rw [← Equiv.hammingDist_comp e x (y ∘ e.symm)]; congr 1; ext k; simp
    exact Finset.disjoint_left.mp (hC.1 hx₁ hx₂ (fun h ↦ hne (congrArg (· ∘ e) h)))
      (mem_hammingBall.mpr ((hcomp x₁).trans_le (mem_hammingBall.mp hy₁)))
      (mem_hammingBall.mpr ((hcomp x₂).trans_le (mem_hammingBall.mp hy₂)))
  · obtain ⟨c, hc, hcy⟩ := hC.2 (y ∘ e.symm)
    refine ⟨c ∘ e, mem_image_of_mem _ hc, mem_hammingBall.mpr ?_⟩
    rw [mem_hammingBall, ← Equiv.hammingDist_comp e c (y ∘ e.symm)] at hcy
    simpa [Function.comp_assoc] using hcy

private lemma three_le_hammingDist_of_disjoint_ball_one {κ : Type*} [Fintype κ]
    {u v : κ → ZMod 2} (hne : u ≠ v) (hdisj : Disjoint (hammingBall u 1) (hammingBall v 1)) :
    3 ≤ hammingDist u v := by
  have hpd : ({u, v} : Set (κ → ZMod 2)).PairwiseDisjoint (fun c ↦ hammingBall c 1) := by
    rintro a (rfl | rfl) b (rfl | rfl) hab
    · exact absurd rfl hab
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hab
  have hmin := (two_mul_add_one_le_hammingMinDist_iff_pairwiseDisjoint
    (Set.nontrivial_pair hne) 1).mpr hpd
  rwa [Set.hammingMinDist_pair] at hmin

end ZModTwoHelpers

/-! ### 1. Translates, zeroed codes, binary parity extension, and puncturing -/

section TranslatesAndZeroed

variable {ι : Type*}

/-- The coset translate `e + C = {e + c | c ∈ C}` of a binary code `C ⊆ ι → ZMod 2`. -/
def translateCode (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) : Set (ι → ZMod 2) := (e + ·) '' C
theorem translateCode_def (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    translateCode e C = (e + ·) '' C := rfl
@[simp, grind =] theorem mem_translateCode {e x : ι → ZMod 2} {C : Set (ι → ZMod 2)} :
    x ∈ translateCode e C ↔ e + x ∈ C :=
  ⟨fun ⟨_, hc, h⟩ ↦ h ▸ by rwa [zmod2_pi_add_cancel_left],
    fun h ↦ ⟨e + x, h, zmod2_pi_add_cancel_left e x⟩⟩
@[simp] theorem translateCode_zero (C : Set (ι → ZMod 2)) :
    translateCode (0 : ι → ZMod 2) C = C := by ext x; simp
@[simp] theorem translateCode_translateCode (e₁ e₂ : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    translateCode e₁ (translateCode e₂ C) = translateCode (e₁ + e₂) C := by
  ext x; simp [add_assoc, add_left_comm e₂ e₁ x]
@[simp] theorem translateCode_nonempty (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    (translateCode e C).Nonempty ↔ C.Nonempty := Set.image_nonempty
theorem natCard_translateCode (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    Nat.card (translateCode e C) = Nat.card C :=
  Nat.card_image_of_injective (add_right_injective e) C

/-- A binary code `C ⊆ ι → ZMod 2` is *zeroed* if it contains the all-zero word `0`. -/
def IsZeroedCode (C : Set (ι → ZMod 2)) : Prop := (0 : ι → ZMod 2) ∈ C
theorem isZeroedCode_def (C : Set (ι → ZMod 2)) : IsZeroedCode C = ((0 : ι → ZMod 2) ∈ C) := rfl
@[simp, grind =] theorem isZeroedCode_iff {C : Set (ι → ZMod 2)} :
    IsZeroedCode C ↔ (0 : ι → ZMod 2) ∈ C := Iff.rfl
theorem isZeroedCode_translateCode_iff {e : ι → ZMod 2} {C : Set (ι → ZMod 2)} :
    IsZeroedCode (translateCode e C) ↔ e ∈ C := by simp

section MetricInvariance

variable [Fintype ι]

private lemma hammingDist_add_left_zmod2 (e x y : ι → ZMod 2) :
    hammingDist (e + x) (e + y) = hammingDist x y := by
  simp only [hammingDist_zmod2_eq_hammingNorm_add]; congr 1; ext i; simp only [Pi.add_apply]
  generalize e i = a; generalize x i = b; generalize y i = c; revert a b c; decide

private lemma hammingDistInf_translateCode (e y : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    hammingDistInf (e + y) (translateCode e C) = hammingDistInf y C := by
  rw [hammingDistInf_def, hammingDistInf_def]; congr 1; ext d; simp only [Set.mem_image]
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨e + z, mem_translateCode.mp hz, h ▸ by
      simpa [zmod2_pi_add_cancel_left] using (hammingDist_add_left_zmod2 e y (e + z)).symm⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨e + c, ⟨c, hc, rfl⟩, h ▸ hammingDist_add_left_zmod2 e y c⟩⟩

/-- Translation preserves covering radius. -/
@[simp] theorem coveringRadius_translateCode (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    coveringRadius (translateCode e C) = coveringRadius C := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [translateCode_def]
  · have heC : (translateCode e C).Nonempty := (translateCode_nonempty e C).mpr hC
    rw [coveringRadius_def, coveringRadius_def,
      ite_eq_left_iff.mpr fun h ↦ absurd heC h, ite_eq_left_iff.mpr fun h ↦ absurd hC h]
    congr 1; ext d; simp only [Set.mem_range]
    exact ⟨fun ⟨y, h⟩ ↦ ⟨e + y, h ▸ by simpa [zmod2_pi_add_cancel_left] using
      (hammingDistInf_translateCode e (e + y) C).symm⟩,
      fun ⟨y, h⟩ ↦ ⟨e + y, h ▸ hammingDistInf_translateCode e y C⟩⟩

/-- A translate `translateCode e C` is `t`-perfect if and only if `C` is `t`-perfect. -/
theorem isPerfectCode_translateCode_iff (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) (t : ℕ) :
    IsPerfectCode (translateCode e C) t ↔ IsPerfectCode C t := by
  rw [isPerfectCode_iff_coveringRadius_le_and_pairwiseDisjoint,
    isPerfectCode_iff_coveringRadius_le_and_pairwiseDisjoint,
    translateCode_nonempty, coveringRadius_translateCode]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h c₁ hc₁ c₂ hc₂ hne ↦ ?_,
    fun h u hu v hv hne ↦ ?_⟩
  · refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ Finset.disjoint_left.mp
      (h ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩ (fun heq ↦ hne (add_left_cancel heq)))
      (mem_hammingBall.mpr ((hammingDist_add_left_zmod2 e c₁ y).trans_le (mem_hammingBall.mp hy₁)))
      (mem_hammingBall.mpr ((hammingDist_add_left_zmod2 e c₂ y).trans_le (mem_hammingBall.mp hy₂)))
  · refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ Finset.disjoint_left.mp
      (h (mem_translateCode.mp hu) (mem_translateCode.mp hv) (fun heq ↦ hne (add_left_cancel heq)))
      (mem_hammingBall.mpr ((hammingDist_add_left_zmod2 e u y).trans_le (mem_hammingBall.mp hy₁)))
      (mem_hammingBall.mpr ((hammingDist_add_left_zmod2 e v y).trans_le (mem_hammingBall.mp hy₂)))

end MetricInvariance

end TranslatesAndZeroed

section ParityExtensionAndPuncturing

variable {ι : Type*}

section BinaryParityExtension

variable [Fintype ι]

/-- Binary parity extension of `x : ι → ZMod 2`, appending `∑ i, x i` at `none`. -/
def binaryParityExtend (x : ι → ZMod 2) : Option ι → ZMod 2 := fun j ↦ j.elim (∑ i, x i) x
theorem binaryParityExtend_def (x : ι → ZMod 2) :
    binaryParityExtend x = fun j ↦ j.elim (∑ i, x i) x := rfl
@[simp] theorem binaryParityExtend_none (x : ι → ZMod 2) :
    binaryParityExtend x none = ∑ i, x i := rfl
@[simp] theorem binaryParityExtend_some (x : ι → ZMod 2) (i : ι) :
    binaryParityExtend x (some i) = x i := rfl
theorem binaryParityExtend_eq_parityExtend (x : ι → ZMod 2) :
    binaryParityExtend x = parityExtend x := by ext j; cases j <;> simp
theorem binaryParityExtend_injective : Function.Injective (binaryParityExtend (ι := ι)) :=
  fun _ _ h ↦ funext fun i ↦ by simpa using congrFun h (some i)
@[simp] theorem binaryParityExtend_zero : binaryParityExtend (0 : ι → ZMod 2) = 0 := by
  ext j; cases j <;> simp
@[simp] theorem binaryParityExtend_add (x y : ι → ZMod 2) :
    binaryParityExtend (x + y) = binaryParityExtend x + binaryParityExtend y := by
  ext j; cases j <;> simp [Finset.sum_add_distrib]
theorem sum_binaryParityExtend (x : ι → ZMod 2) : ∑ j, binaryParityExtend x j = 0 := by
  rw [binaryParityExtend_eq_parityExtend]; exact sum_parityExtend x

theorem even_hammingNorm_binaryParityExtend (x : ι → ZMod 2) :
    Even (hammingNorm (binaryParityExtend x)) := by
  rw [← ZMod.natCast_eq_zero_iff_even, ← sum_eq_cast_hammingNorm]; exact sum_binaryParityExtend x

theorem hammingNorm_binaryParityExtend (x : ι → ZMod 2) :
    hammingNorm (binaryParityExtend x) =
      if Even (hammingNorm x) then hammingNorm x else hammingNorm x + 1 := by
  have hiff : (∑ i, x i) = 0 ↔ Even (hammingNorm x) := by
    rw [sum_eq_cast_hammingNorm, ZMod.natCast_eq_zero_iff_even]
  have hsplit : hammingNorm (binaryParityExtend x) =
      (if (∑ i, x i) = 0 then 0 else 1) + hammingNorm x := by
    rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter, Fintype.sum_option]
    simp only [binaryParityExtend_none, binaryParityExtend_some]
    by_cases hs : (∑ i, x i) = 0
    · simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : x k = 0 <;> simp [hk]
    · simp only [hs, ne_eq, not_false_eq_true, ↓reduceIte]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ by by_cases hk : x k = 0 <;> simp [hk])
  by_cases hev : Even (hammingNorm x)
  · simp [hsplit, hiff.mpr hev, hev]
  · simp [hsplit, mt hiff.mp hev, hev, add_comm]

theorem hammingDist_binaryParityExtend (x y : ι → ZMod 2) :
    hammingDist (binaryParityExtend x) (binaryParityExtend y) =
      if Even (hammingDist x y) then hammingDist x y else hammingDist x y + 1 := by
  rw [hammingDist_zmod2_eq_hammingNorm_add, ← binaryParityExtend_add,
    hammingNorm_binaryParityExtend, hammingDist_zmod2_eq_hammingNorm_add]

theorem hammingDist_le_hammingDist_binaryParityExtend (x y : ι → ZMod 2) :
    hammingDist x y ≤ hammingDist (binaryParityExtend x) (binaryParityExtend y) := by
  rw [hammingDist_binaryParityExtend]; split_ifs <;> omega

/-- The parity extension `binaryParityExtension C` of a binary code `C ⊆ ι → ZMod 2`. -/
def binaryParityExtension (C : Set (ι → ZMod 2)) : Set (Option ι → ZMod 2) :=
  binaryParityExtend '' C
theorem binaryParityExtension_def (C : Set (ι → ZMod 2)) :
    binaryParityExtension C = binaryParityExtend '' C := rfl

@[simp, grind =] theorem mem_binaryParityExtension {C : Set (ι → ZMod 2)} {y : Option ι → ZMod 2} :
    y ∈ binaryParityExtension C ↔ y ∘ some ∈ C ∧ ∑ j, y j = 0 := by
  rw [binaryParityExtension_def, Set.mem_image]
  refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨by simpa [Function.comp_def] using hx, sum_binaryParityExtend x⟩,
    fun ⟨hyC, hysum⟩ ↦ ⟨y ∘ some, hyC,
      by rw [binaryParityExtend_eq_parityExtend]; exact parityExtend_comp_some hysum⟩⟩

theorem even_hammingNorm_of_mem_binaryParityExtension {C : Set (ι → ZMod 2)}
    {y : Option ι → ZMod 2} (hy : y ∈ binaryParityExtension C) : Even (hammingNorm y) := by
  rw [← ZMod.natCast_eq_zero_iff_even, ← sum_eq_cast_hammingNorm]
  exact (mem_binaryParityExtension.mp hy).2

theorem zero_mem_binaryParityExtension_iff (C : Set (ι → ZMod 2)) :
    (0 : Option ι → ZMod 2) ∈ binaryParityExtension C ↔ (0 : ι → ZMod 2) ∈ C := by
  simp [Function.comp_def]; rfl

theorem natCard_binaryParityExtension (C : Set (ι → ZMod 2)) :
    Nat.card (binaryParityExtension C) = Nat.card C :=
  Nat.card_image_of_injective binaryParityExtend_injective C

end BinaryParityExtension

section Puncturing

/-- Puncturing a binary word `x : ι → ZMod 2` at coordinate `i` by restricting to `{i}ᶜ`. -/
def punctureWordAt (i : ι) (x : ι → ZMod 2) : ({i}ᶜ : Set ι) → ZMod 2 := fun j ↦ x j.val
theorem punctureWordAt_def (i : ι) (x : ι → ZMod 2) :
    punctureWordAt i x = fun j : ({i}ᶜ : Set ι) ↦ x j.val := rfl
@[simp] theorem punctureWordAt_apply (i : ι) (x : ι → ZMod 2) (j : ({i}ᶜ : Set ι)) :
    punctureWordAt i x j = x j.val := rfl
@[simp] theorem punctureWordAt_zero (i : ι) : punctureWordAt i (0 : ι → ZMod 2) = 0 := rfl
@[simp] theorem punctureWordAt_add (i : ι) (x y : ι → ZMod 2) :
    punctureWordAt i (x + y) = punctureWordAt i x + punctureWordAt i y := rfl

/-- Puncturing a binary code `C ⊆ ι → ZMod 2` at coordinate `i`. -/
def punctureCodeAt (i : ι) (C : Set (ι → ZMod 2)) : Set (({i}ᶜ : Set ι) → ZMod 2) :=
  punctureWordAt i '' C
theorem punctureCodeAt_def (i : ι) (C : Set (ι → ZMod 2)) :
    punctureCodeAt i C = punctureWordAt i '' C := rfl
@[simp, grind =] theorem mem_punctureCodeAt {i : ι} {C : Set (ι → ZMod 2)}
    {y : ({i}ᶜ : Set ι) → ZMod 2} : y ∈ punctureCodeAt i C ↔ ∃ x ∈ C, punctureWordAt i x = y :=
  Iff.rfl

theorem zero_mem_punctureCodeAt_of_mem {i : ι} {C : Set (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∈ C) :
    (0 : ({i}ᶜ : Set ι) → ZMod 2) ∈ punctureCodeAt i C := ⟨0, h0, punctureWordAt_zero i⟩

theorem punctureCodeAt_linearCode (i : ι) (C : LinearCode (ZMod 2) ι) :
    punctureCodeAt i (C : Set (ι → ZMod 2)) =
      (punctureAt C i : Set (({i}ᶜ : Set ι) → ZMod 2)) := by
  ext y; rw [mem_punctureCodeAt, SetLike.mem_coe, mem_punctureAt]; simp [funext_iff]

section FinitePuncturing

variable [Fintype ι]

theorem hammingNorm_punctureWordAt_add_ite (i : ι) (x : ι → ZMod 2) :
    (let _ := Classical.decEq ι; hammingNorm (punctureWordAt i x)) +
      (if x i = 0 then 0 else 1) = hammingNorm x := by
  let _ := Classical.decEq ι
  have hs : hammingNorm (punctureWordAt i x) =
      ∑ k ∈ Finset.univ.erase i, if x k ≠ 0 then 1 else 0 := by
    rw [hammingNorm, Finset.card_filter]
    exact Finset.sum_bij (fun j _ ↦ j.val)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have h0 : (if x i = 0 then 0 else 1) = if x i ≠ 0 then 1 else 0 := by
    by_cases h : x i = 0 <;> simp [h]
  change hammingNorm (punctureWordAt i x) + (if x i = 0 then 0 else 1) = hammingNorm x
  rw [hs, h0, hammingNorm, Finset.card_filter,
    ← Finset.sum_erase_add Finset.univ (fun k ↦ if x k ≠ 0 then 1 else 0) (Finset.mem_univ i),
    add_comm]

theorem hammingDist_punctureWordAt_add_ite (i : ι) (x y : ι → ZMod 2) :
    (let _ := Classical.decEq ι; hammingDist (punctureWordAt i x) (punctureWordAt i y)) +
      (if x i = y i then 0 else 1) = hammingDist x y := by
  let _ := Classical.decEq ι
  change hammingDist (punctureWordAt i x) (punctureWordAt i y) + (if x i = y i then 0 else 1) =
    hammingDist x y
  rw [hammingDist_zmod2_eq_hammingNorm_add, hammingDist_zmod2_eq_hammingNorm_add,
    ← punctureWordAt_add]
  have h := hammingNorm_punctureWordAt_add_ite i (x + y)
  have hite : ∀ a b : ZMod 2, (if a + b = 0 then 0 else 1) = (if a = b then 0 else 1) := by decide
  rw [Pi.add_apply, hite (x i) (y i)] at h; exact h

theorem hammingDist_punctureWordAt_le (i : ι) (x y : ι → ZMod 2) :
    (let _ := Classical.decEq ι; hammingDist (punctureWordAt i x) (punctureWordAt i y)) ≤
      hammingDist x y := by
  have h := hammingDist_punctureWordAt_add_ite i x y; omega

theorem hammingDist_le_hammingDist_punctureWordAt_add_one (i : ι) (x y : ι → ZMod 2) :
    hammingDist x y ≤
      (let _ := Classical.decEq ι; hammingDist (punctureWordAt i x) (punctureWordAt i y)) + 1 := by
  have h := hammingDist_punctureWordAt_add_ite i x y; split_ifs at h <;> omega

theorem eq_of_punctureWordAt_eq_of_even {i : ι} {x y : ι → ZMod 2}
    (hx : Even (hammingNorm x)) (hy : Even (hammingNorm y))
    (hxy : punctureWordAt i x = punctureWordAt i y) : x = y := by
  let _ := Classical.decEq ι
  have heven : Even (hammingDist x y) := by
    rw [hammingDist_zmod2_eq_hammingNorm_add, even_hammingNorm_add_iff]; exact iff_of_true hx hy
  have h1 := hammingDist_le_hammingDist_punctureWordAt_add_one i x y
  change hammingDist x y ≤ hammingDist (punctureWordAt i x) (punctureWordAt i y) + 1 at h1
  rw [hxy, hammingDist_self] at h1
  obtain ⟨k, hk⟩ := heven; exact hammingDist_eq_zero.mp (by omega)

theorem natCard_punctureCodeAt_of_even {i : ι} {C : Set (ι → ZMod 2)}
    (heven : ∀ x ∈ C, Even (hammingNorm x)) : Nat.card (punctureCodeAt i C) = Nat.card C :=
  Nat.card_image_of_injOn (fun x hx y hy hxy ↦
    eq_of_punctureWordAt_eq_of_even (heven x hx) (heven y hy) hxy)

end FinitePuncturing

end Puncturing

end ParityExtensionAndPuncturing

/-! ### 2. Extended zeroed `1`-perfect codes and odd/even translates -/

section ExtendedZeroedPerfect

variable {ι : Type*} [Fintype ι]

/-- A binary code `C ⊆ ι → ZMod 2` is *extended zeroed `1`-perfect* if it contains `0`, all
codewords have even weight, and puncturing at some coordinate `j` yields a `1`-perfect code. -/
def IsExtendedZeroedPerfect (C : Set (ι → ZMod 2)) : Prop :=
  let _ := Classical.decEq ι
  ∃ j : ι, IsPerfectCode (punctureCodeAt j C) 1 ∧ (0 : ι → ZMod 2) ∈ C ∧
    ∀ x ∈ C, Even (hammingNorm x)
theorem isExtendedZeroedPerfect_def (C : Set (ι → ZMod 2)) :
    IsExtendedZeroedPerfect C =
      (let _ := Classical.decEq ι
       ∃ j : ι, IsPerfectCode (punctureCodeAt j C) 1 ∧
        (0 : ι → ZMod 2) ∈ C ∧ ∀ x ∈ C, Even (hammingNorm x)) := rfl
@[simp, grind =] theorem isExtendedZeroedPerfect_iff {C : Set (ι → ZMod 2)} :
    IsExtendedZeroedPerfect C ↔
      let _ := Classical.decEq ι
      ∃ j : ι, IsPerfectCode (punctureCodeAt j C) 1 ∧
        (0 : ι → ZMod 2) ∈ C ∧ ∀ x ∈ C, Even (hammingNorm x) := Iff.rfl

theorem IsExtendedZeroedPerfect.zero_mem {C : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) : (0 : ι → ZMod 2) ∈ C := let ⟨_, _, h0, _⟩ := hC; h0
theorem IsExtendedZeroedPerfect.even_hammingNorm {C : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) {x : ι → ZMod 2} (hx : x ∈ C) :
    Even (hammingNorm x) := let ⟨_, _, _, heven⟩ := hC; heven x hx
theorem IsExtendedZeroedPerfect.nonempty_index {C : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) : Nonempty ι := let ⟨j, _⟩ := hC; ⟨j⟩

private def optionComplNoneEquiv (ι : Type*) : ι ≃ ({(none : Option ι)}ᶜ : Set (Option ι)) where
  toFun i := ⟨some i, by simp⟩
  invFun j := Option.get j.val (Option.isSome_iff_ne_none.mpr j.property)
  left_inv _ := rfl
  right_inv j := by
    ext; cases hj : j.val with | none => exact False.elim (j.property hj) | some a => simp [hj]

/-- Parity-extending any zeroed `1`-perfect binary code yields an extended zeroed `1`-perfect
code. -/
theorem isExtendedZeroedPerfect_binaryParityExtension {C : Set (ι → ZMod 2)}
    (hperf : IsPerfectCode C 1) (h0 : IsZeroedCode C) :
    IsExtendedZeroedPerfect (binaryParityExtension C) := by
  let _ := Classical.decEq (Option ι)
  refine ⟨none, ?_, (zero_mem_binaryParityExtension_iff C).mpr (isZeroedCode_iff.mp h0),
    fun y hy ↦ even_hammingNorm_of_mem_binaryParityExtension hy⟩
  have heq : punctureCodeAt (none : Option ι) (binaryParityExtension C) =
      (fun x : ι → ZMod 2 ↦ x ∘ (optionComplNoneEquiv ι).symm) '' C := by
    ext y; simp only [mem_punctureCodeAt, mem_binaryParityExtension, Set.mem_image]
    refine ⟨fun ⟨z, ⟨hzC, _⟩, h⟩ ↦ ⟨z ∘ some, hzC, h ▸ funext fun j ↦ ?_⟩,
      fun ⟨x, hxC, h⟩ ↦ ⟨binaryParityExtend x, ⟨by simpa [Function.comp_def] using hxC,
        sum_binaryParityExtend x⟩, h ▸ funext fun j ↦ ?_⟩⟩ <;>
      · cases hj : j.val with
        | none => exact False.elim (j.property hj)
        | some a => simp [optionComplNoneEquiv, punctureWordAt_apply, hj]
  rw [heq]; exact isPerfectCode_equiv (optionComplNoneEquiv ι).symm hperf

/-- Any two distinct codewords of an extended zeroed `1`-perfect code have distance `≥ 4`. -/
theorem four_le_hammingDist_of_isExtendedZeroedPerfect {C : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) {x y : ι → ZMod 2}
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) : 4 ≤ hammingDist x y := by
  let _ := Classical.decEq ι
  obtain ⟨j, hj, -, heven⟩ := hC
  have hpxy : punctureWordAt j x ≠ punctureWordAt j y := fun h ↦
    hne (eq_of_punctureWordAt_eq_of_even (heven x hx) (heven y hy) h)
  have h3 := three_le_hammingDist_of_disjoint_ball_one hpxy
    ((isPerfectCode_iff.mp hj).1 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hpxy)
  have hle := hammingDist_punctureWordAt_le j x y; dsimp only at hle
  have hdeven : Even (hammingDist x y) := by
    rw [hammingDist_zmod2_eq_hammingNorm_add, even_hammingNorm_add_iff]
    exact iff_of_true (heven x hx) (heven y hy)
  obtain ⟨k, hk⟩ := hdeven; omega

/-- Puncturing an extended zeroed `1`-perfect code at *any* coordinate `i : ι` gives a
`1`-perfect code. -/
theorem isPerfectCode_punctureCodeAt_of_isExtendedZeroedPerfect {C : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) (i : ι) :
    let _ := Classical.decEq ι
    IsPerfectCode (punctureCodeAt i C) 1 := by
  intro _
  have hC' := hC; obtain ⟨j, hj, -, heven⟩ := hC'
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hpne
    have h4 := four_le_hammingDist_of_isExtendedZeroedPerfect hC hx hy (fun h ↦ hpne (h ▸ rfl))
    have hle := hammingDist_le_hammingDist_punctureWordAt_add_one i x y; dsimp only at hle
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rw [mem_hammingBall] at hz₁ hz₂
    have htri := hammingDist_triangle (punctureWordAt i x) z (punctureWordAt i y)
    rw [hammingDist_comm z (punctureWordAt i y)] at htri; omega
  · have heq_card := (isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq.mp hj).2
    have hcard : ∀ k : ι, Fintype.card ({k}ᶜ : Set ι) = Fintype.card ι - 1 := fun k ↦ by
      rw [Fintype.card_compl_set, Set.fintypeCard_eq_ncard, Set.ncard_singleton]
    rw [natCard_punctureCodeAt_of_even heven, hcard i]
    rw [natCard_punctureCodeAt_of_even heven, hcard j] at heq_card; exact heq_card

theorem isZeroedCode_punctureCodeAt_of_isExtendedZeroedPerfect {C : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) (i : ι) : IsZeroedCode (punctureCodeAt i C) :=
  zero_mem_punctureCodeAt_of_mem hC.zero_mem

theorem natCard_mul_card_of_isExtendedZeroedPerfect {C : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) : Nat.card C * Fintype.card ι = 2 ^ (Fintype.card ι - 1) := by
  let _ := Classical.decEq ι
  obtain ⟨j, hj, -, heven⟩ := hC
  have hpos : 1 ≤ Fintype.card ι := @Fintype.card_pos _ _ ⟨j⟩
  have heq := (isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq.mp hj).2
  have hcard_j : Fintype.card ({j}ᶜ : Set ι) = Fintype.card ι - 1 := by
    rw [Fintype.card_compl_set, Set.fintypeCard_eq_ncard, Set.ncard_singleton]
  have hvol : hammingBallVolume 2 (Fintype.card ι - 1) 1 = Fintype.card ι := by
    simp [hammingBallVolume_def, hammingSphereVolume_def]; omega
  rw [natCard_punctureCodeAt_of_even heven, hcard_j, ZMod.card, hvol] at heq; exact heq

theorem natCard_of_isExtendedZeroedPerfect {C : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) : Nat.card C = 2 ^ (Fintype.card ι - 1) / Fintype.card ι := by
  have hne : Nonempty ι := hC.nonempty_index
  rw [← natCard_mul_card_of_isExtendedZeroedPerfect hC, Nat.mul_div_cancel _ Fintype.card_pos]

theorem natCard_eq_pow_of_isExtendedZeroedPerfect {C : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) {r : ℕ} (hr : Fintype.card ι = 2 ^ r) :
    Nat.card C = 2 ^ (2 ^ r - 1 - r) := by
  have hmul := natCard_mul_card_of_isExtendedZeroedPerfect hC; rw [hr] at hmul
  have hrle : r ≤ 2 ^ r - 1 := by have hlt : r < 2 ^ r := Nat.lt_two_pow_self; omega
  have hpow : 2 ^ (2 ^ r - 1 - r) * 2 ^ r = 2 ^ (2 ^ r - 1) := by
    rw [← pow_add, Nat.sub_add_cancel hrle]
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (hmul.trans hpow.symm)

private lemma card_lt_two_pow_pred {n : ℕ} (hn : 4 ≤ n) : n < 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ 3 ≤ 2 ^ (4 + k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 4 + (k + 1) - 1 = (4 + k - 1) + 1 by omega, pow_succ]; omega

theorem hammingMinDist_of_isExtendedZeroedPerfect {C : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) (hn : 4 ≤ Fintype.card ι) : Set.hammingMinDist C = 4 := by
  classical
  let _ := Classical.decEq ι
  have hmul := natCard_mul_card_of_isExtendedZeroedPerfect hC; have hlt := card_lt_two_pow_pred hn
  have hcard_ge : 2 ≤ Nat.card C := by
    by_contra hlt2; have h1 : Nat.card C * Fintype.card ι ≤ Fintype.card ι := by nlinarith
    omega
  have hC_nontriv : C.Nontrivial := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
      (by rw [Set.toFinset_card C]; rw [Nat.card_eq_fintype_card] at hcard_ge; omega)
    exact ⟨a, Set.mem_toFinset.mp ha, b, Set.mem_toFinset.mp hb, hab⟩
  refine le_antisymm ?_ ((Set.le_hammingMinDist_iff hC_nontriv).mpr fun x hx y hy hne ↦
    four_le_hammingDist_of_isExtendedZeroedPerfect hC hx hy hne)
  have hC' := hC; obtain ⟨j, hj, -, heven⟩ := hC'
  have hcard_pj : 2 ≤ Nat.card (punctureCodeAt j C) := by rwa [natCard_punctureCodeAt_of_even heven]
  have hp_nontriv : (punctureCodeAt j C).Nontrivial := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by
      rw [Set.toFinset_card (punctureCodeAt j C)]; rw [Nat.card_eq_fintype_card] at hcard_pj; omega)
    exact ⟨a, Set.mem_toFinset.mp ha, b, Set.mem_toFinset.mp hb, hab⟩
  have hlen : 1 < Fintype.card ({j}ᶜ : Set ι) := by
    rw [Fintype.card_compl_set, Set.fintypeCard_eq_ncard, Set.ncard_singleton]; omega
  obtain ⟨u, hu, v, hv, huv, hduv⟩ := Set.exists_hammingDist_eq_hammingMinDist hp_nontriv
  rw [hj.hammingMinDist_eq hp_nontriv hlen] at hduv
  obtain ⟨x, hx, rfl⟩ := hu; obtain ⟨y, hy, rfl⟩ := hv
  have h1 := hammingDist_le_hammingDist_punctureWordAt_add_one j x y; dsimp only at h1
  exact (Set.hammingMinDist_le hx hy (fun h ↦ huv (h ▸ rfl))).trans (by omega)

/-- A translate `T` is an *odd translate* of `C` if `T = translateCode e C` with `Odd (wt e)`. -/
def IsOddTranslateOf (C T : Set (ι → ZMod 2)) : Prop :=
  ∃ e : ι → ZMod 2, Odd (hammingNorm e) ∧ T = translateCode e C
theorem isOddTranslateOf_def (C T : Set (ι → ZMod 2)) :
    IsOddTranslateOf C T = (∃ e : ι → ZMod 2, Odd (hammingNorm e) ∧ T = translateCode e C) := rfl
@[simp, grind =] theorem isOddTranslateOf_iff {C T : Set (ι → ZMod 2)} :
    IsOddTranslateOf C T ↔ ∃ e : ι → ZMod 2, Odd (hammingNorm e) ∧ T = translateCode e C := Iff.rfl

/-- A translate `T` is an *even non-code translate* of `C` if `T = translateCode e C` with `e ∉ C`
and `Even (wt e)`. -/
def IsEvenTranslateOf (C T : Set (ι → ZMod 2)) : Prop :=
  ∃ e : ι → ZMod 2, e ∉ C ∧ Even (hammingNorm e) ∧ T = translateCode e C
theorem isEvenTranslateOf_def (C T : Set (ι → ZMod 2)) :
    IsEvenTranslateOf C T =
      (∃ e : ι → ZMod 2, e ∉ C ∧ Even (hammingNorm e) ∧ T = translateCode e C) := rfl
@[simp, grind =] theorem isEvenTranslateOf_iff {C T : Set (ι → ZMod 2)} :
    IsEvenTranslateOf C T ↔
      ∃ e : ι → ZMod 2, e ∉ C ∧ Even (hammingNorm e) ∧ T = translateCode e C := Iff.rfl

theorem existsUnique_hammingDist_one_of_isExtendedZeroedPerfect {C : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) {w : ι → ZMod 2} (hw : Odd (hammingNorm w)) :
    ∃! c, c ∈ C ∧ hammingDist c w = 1 := by
  let _ := Classical.decEq ι
  have hC' := hC; obtain ⟨j, hj, -, heven⟩ := hC'
  obtain ⟨c', ⟨⟨c, hc, rfl⟩, hball⟩, -⟩ := isPerfectCode_iff_existsUnique.mp hj (punctureWordAt j w)
  have hcw_odd : Odd (hammingDist c w) := by
    rw [hammingDist_zmod2_eq_hammingNorm_add, add_comm]
    exact odd_hammingNorm_add_of_odd_of_even hw (heven c hc)
  have h1 := hammingDist_le_hammingDist_punctureWordAt_add_one j c w; dsimp only at h1
  have h2 : hammingDist (punctureWordAt j c) (punctureWordAt j w) ≤ 1 := mem_hammingBall.mp hball
  have hcw_eq : hammingDist c w = 1 := by obtain ⟨k, hk⟩ := hcw_odd; omega
  refine ⟨c, ⟨hc, hcw_eq⟩, fun c₁ ⟨hc₁, hc₁w⟩ ↦ by_contra fun hne ↦ ?_⟩
  have h4 := four_le_hammingDist_of_isExtendedZeroedPerfect hC hc₁ hc hne
  have htri := hammingDist_triangle c₁ w c; rw [hammingDist_comm w c] at htri; omega

private lemma existsUnique_hammingDist_one_of_translate {C T : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) {e w : ι → ZMod 2} (hT : T = translateCode e C)
    (hew : Odd (hammingNorm (e + w))) : ∃! t, t ∈ T ∧ hammingDist t w = 1 := by
  subst hT
  obtain ⟨c, ⟨hc, hcw⟩, hc_uniq⟩ := existsUnique_hammingDist_one_of_isExtendedZeroedPerfect hC hew
  refine ⟨e + c, ⟨⟨c, hc, rfl⟩, ?_⟩, fun t ⟨ht, htw⟩ ↦ ?_⟩
  · simpa [zmod2_pi_add_cancel_left] using (hammingDist_add_left_zmod2 e c (e + w)).trans hcw
  · simpa [zmod2_pi_add_cancel_left] using congrArg (e + ·)
      (hc_uniq (e + t) ⟨mem_translateCode.mp ht, (hammingDist_add_left_zmod2 e t w).trans htw⟩)

theorem existsUnique_hammingDist_one_of_isOddTranslateOf {C T : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) (hT : IsOddTranslateOf C T) {w : ι → ZMod 2}
    (hw : Even (hammingNorm w)) : ∃! t, t ∈ T ∧ hammingDist t w = 1 := by
  obtain ⟨e, he_odd, rfl⟩ := hT
  exact existsUnique_hammingDist_one_of_translate hC rfl
    (odd_hammingNorm_add_of_odd_of_even he_odd hw)

theorem existsUnique_hammingDist_one_of_isEvenTranslateOf {C T : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) (hT : IsEvenTranslateOf C T) {w : ι → ZMod 2}
    (hw : Odd (hammingNorm w)) : ∃! t, t ∈ T ∧ hammingDist t w = 1 := by
  obtain ⟨e, -, he_even, rfl⟩ := hT
  exact existsUnique_hammingDist_one_of_translate hC rfl
    (by rw [add_comm]; exact odd_hammingNorm_add_of_odd_of_even hw he_even)

theorem card_weight_one_of_isOddTranslateOf {C T : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) (hT : IsOddTranslateOf C T) :
    Nat.card ↥{x ∈ T | hammingNorm x = 1} = 1 := by
  obtain ⟨t₀, ⟨ht₀T, ht₀d⟩, ht₀_uniq⟩ := existsUnique_hammingDist_one_of_isOddTranslateOf hC hT
    (by simp : Even (hammingNorm (0 : ι → ZMod 2)))
  have hset : {x ∈ T | hammingNorm x = 1} = {t₀} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← hammingDist_zero_right]
    exact ⟨fun h ↦ ht₀_uniq x h, fun h ↦ h ▸ ⟨ht₀T, ht₀d⟩⟩
  rw [hset, Nat.card_eq_fintype_card]; simp

theorem two_mul_card_weight_two_of_isEvenTranslateOf {C T : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) (hT : IsEvenTranslateOf C T) :
    2 * Nat.card ↥{x ∈ T | hammingNorm x = 2} = Fintype.card ι := by
  classical
  obtain ⟨e, heC, he_even, rfl⟩ := hT
  let W₁ : Finset (ι → ZMod 2) := hammingSphere (0 : ι → ZMod 2) 1
  let T₂ : Finset (ι → ZMod 2) := (translateCode e C).toFinset.filter fun t ↦ hammingNorm t = 2
  have hcard_T₂ : T₂.card = Nat.card ↥{x ∈ translateCode e C | hammingNorm x = 2} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext x; simp [T₂]
  let φ : (ι → ZMod 2) → (ι → ZMod 2) := fun w ↦
    if hw : w ∈ W₁ then
      (existsUnique_hammingDist_one_of_isEvenTranslateOf hC ⟨e, heC, he_even, rfl⟩
        (by rw [mem_hammingSphere, hammingDist_zero_left] at hw; rw [hw]; exact odd_one)).choose
    else 0
  have hφ_spec : ∀ w ∈ W₁, φ w ∈ translateCode e C ∧ hammingDist (φ w) w = 1 := fun w hw ↦ by
    have hw_odd : Odd (hammingNorm w) := by
      rw [mem_hammingSphere, hammingDist_zero_left] at hw; rw [hw]; exact odd_one
    simpa [φ, hw] using (existsUnique_hammingDist_one_of_isEvenTranslateOf hC
      ⟨e, heC, he_even, rfl⟩ hw_odd).choose_spec.1
  have hφ_mem : ∀ w ∈ W₁, φ w ∈ T₂ := fun w hw ↦ by
    obtain ⟨htT, htw⟩ := hφ_spec w hw; have hw1 : hammingNorm w = 1 := by simpa [W₁] using hw
    have ht_even : Even (hammingNorm (φ w)) := by
      obtain ⟨c, hc, hce⟩ := htT; rw [← hce, even_hammingNorm_add_iff]
      exact iff_of_true he_even (hC.even_hammingNorm hc)
    have ht_pos : 0 < hammingNorm (φ w) := hammingNorm_pos_iff.mpr fun h0 ↦
      heC (by simpa [h0] using htT)
    have htri := hammingDist_triangle (φ w) w 0
    rw [hammingDist_zero_right, hammingDist_zero_right] at htri
    obtain ⟨k, hk⟩ := ht_even; exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr htT, by omega⟩
  have hfib : ∀ t ∈ T₂, (W₁.filter fun w ↦ φ w = t).card = 2 := fun t ht ↦ by
    obtain ⟨htT_mem, ht2⟩ := Finset.mem_filter.mp ht
    have htT : t ∈ translateCode e C := Set.mem_toFinset.mp htT_mem
    obtain ⟨i₁, i₂, hi₁₂, rfl⟩ := eq_single_add_single_of_hammingNorm_eq_two ht2
    let s₁ : ι → ZMod 2 := Pi.single i₁ 1; let s₂ : ι → ZMod 2 := Pi.single i₂ 1
    have hfilt_eq : W₁.filter (fun w ↦ φ w = s₁ + s₂) = {s₁, s₂} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hw, hφ_eq⟩ ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨j, rfl⟩ := eq_single_of_hammingNorm_eq_one (by simpa [W₁] using hw)
        have hdist1 := hφ_eq ▸ (hφ_spec _ hw).2
        by_contra hne; push Not at hne
        have h3 := hammingNorm_three_singles hi₁₂
          (fun h : j = i₁ ↦ hne.1 (by subst h; rfl)) (fun h : j = i₂ ↦ hne.2 (by subst h; rfl))
        change hammingNorm (s₁ + s₂ + Pi.single j 1) = 3 at h3
        rw [hammingDist_zmod2_eq_hammingNorm_add] at hdist1; omega
      · have hw_norm : hammingNorm w = 1 := by
          rcases h with rfl | rfl <;> exact hammingNorm_single_one _
        have hwW : w ∈ W₁ := by
          simpa [W₁, mem_hammingSphere, hammingDist_zero_left] using hw_norm
        have hdist : hammingDist (s₁ + s₂) w = 1 := by
          rw [hammingDist_zmod2_eq_hammingNorm_add]
          rcases h with rfl | rfl
          · rw [add_comm s₁ s₂, zmod2_pi_add_cancel_right]; exact hammingNorm_single_one i₂
          · rw [zmod2_pi_add_cancel_right]; exact hammingNorm_single_one i₁
        exact ⟨hwW, (existsUnique_hammingDist_one_of_isEvenTranslateOf hC ⟨e, heC, he_even, rfl⟩
          (by rw [hw_norm]; exact odd_one)).unique (hφ_spec w hwW) ⟨htT, hdist⟩⟩
    rw [hfilt_eq, Finset.card_pair
      (fun h ↦ hi₁₂ (by simpa [s₁, s₂, Pi.single_apply] using congrFun h i₁))]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := W₁) (t := T₂) (f := φ) hφ_mem
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm,
    show W₁.card = Fintype.card ι by simp [W₁, hammingSphereVolume_def]] at hsum
  rw [← hcard_T₂, hsum]

theorem card_weight_two_of_isEvenTranslateOf {C T : Set (ι → ZMod 2)}
    (hC : IsExtendedZeroedPerfect C) (hT : IsEvenTranslateOf C T) {r : ℕ}
    (hn : Fintype.card ι = 2 ^ r) (hr : 1 ≤ r) :
    Nat.card ↥{x ∈ T | hammingNorm x = 2} = 2 ^ (r - 1) := by
  have h := two_mul_card_weight_two_of_isEvenTranslateOf hC hT
  rw [hn, ← Nat.succ_pred_eq_of_pos hr, pow_succ', Nat.pred_eq_sub_one] at h
  exact Nat.mul_left_cancel (by decide : 0 < 2) h

end ExtendedZeroedPerfect

/-! ### 3. Vasil'ev construction and Etzion–Vardy switching lemma -/

section Vasiliev

variable {ι : Type*} [Fintype ι]

/-- The Vasil'ev word `(u, u + v, ∑ u + b)` on `Option (ι ⊕ ι)`. -/
def vasilievWord (u v : ι → ZMod 2) (b : ZMod 2) : Option (ι ⊕ ι) → ZMod 2
  | none => (∑ i, u i) + b | some (.inl i) => u i | some (.inr i) => u i + v i
theorem vasilievWord_def (u v : ι → ZMod 2) (b : ZMod 2) :
    vasilievWord u v b = fun
      | none => (∑ i, u i) + b | some (.inl i) => u i | some (.inr i) => u i + v i := rfl
@[simp] theorem vasilievWord_none (u v : ι → ZMod 2) (b : ZMod 2) :
    vasilievWord u v b none = (∑ i, u i) + b := rfl
@[simp] theorem vasilievWord_some_inl (u v : ι → ZMod 2) (b : ZMod 2) (i : ι) :
    vasilievWord u v b (some (Sum.inl i)) = u i := rfl
@[simp] theorem vasilievWord_some_inr (u v : ι → ZMod 2) (b : ZMod 2) (i : ι) :
    vasilievWord u v b (some (Sum.inr i)) = u i + v i := rfl
@[simp] theorem vasilievWord_zero : vasilievWord (0 : ι → ZMod 2) 0 0 = 0 := by
  ext j; cases j with | none => simp | some x => cases x <;> simp

theorem vasilievWord_add (u₁ u₂ v₁ v₂ : ι → ZMod 2) (b₁ b₂ : ZMod 2) :
    vasilievWord (u₁ + u₂) (v₁ + v₂) (b₁ + b₂) =
      vasilievWord u₁ v₁ b₁ + vasilievWord u₂ v₂ b₂ := by
  ext j; cases j with
  | none => simp only [vasilievWord_none, Pi.add_apply, Finset.sum_add_distrib]; ring
  | some x => cases x <;> simp [add_left_comm, add_comm]

theorem vasilievWord_add_single_none [DecidableEq ι] (u v : ι → ZMod 2) (b : ZMod 2) :
    vasilievWord u v (b + 1) =
      vasilievWord u v b + (Pi.single (none : Option (ι ⊕ ι)) (1 : ZMod 2)) := by
  ext j; cases j with | none => simp [add_assoc] | some x => cases x <;> simp

theorem vasilievWord_injective {u₁ u₂ v₁ v₂ : ι → ZMod 2} {b₁ b₂ : ZMod 2}
    (h : vasilievWord u₁ v₁ b₁ = vasilievWord u₂ v₂ b₂) : u₁ = u₂ ∧ v₁ = v₂ ∧ b₁ = b₂ := by
  have hu : u₁ = u₂ := funext fun i ↦ by simpa using congrFun h (some (Sum.inl i))
  subst hu
  have hv : v₁ = v₂ := funext fun i ↦ add_left_cancel (by
    simpa [vasilievWord_some_inr] using congrFun h (some (Sum.inr i)) : u₁ i + v₁ i = u₁ i + v₂ i)
  subst hv; exact ⟨rfl, rfl, add_left_cancel
    (by simpa [vasilievWord_none] using congrFun h none : (∑ i, u₁ i) + b₁ = (∑ i, u₁ i) + b₂)⟩

/-- The Vasil'ev code `vasilievCode C f` built from a base code `C` and Boolean function `f`. -/
def vasilievCode (C : Set (ι → ZMod 2)) (f : (ι → ZMod 2) → ZMod 2) :
    Set (Option (ι ⊕ ι) → ZMod 2) :=
  {w | ∃ u : ι → ZMod 2, ∃ v ∈ C, w = vasilievWord u v (f v)}
theorem vasilievCode_def (C : Set (ι → ZMod 2)) (f : (ι → ZMod 2) → ZMod 2) :
    vasilievCode C f = {w | ∃ u : ι → ZMod 2, ∃ v ∈ C, w = vasilievWord u v (f v)} := rfl

@[simp, grind =] theorem mem_vasilievCode {C : Set (ι → ZMod 2)} {f : (ι → ZMod 2) → ZMod 2}
    {w : Option (ι ⊕ ι) → ZMod 2} :
    w ∈ vasilievCode C f ↔
      (fun i ↦ w (some (Sum.inl i)) + w (some (Sum.inr i))) ∈ C ∧
        w none = (∑ i, w (some (Sum.inl i))) +
          f (fun i ↦ w (some (Sum.inl i)) + w (some (Sum.inr i))) := by
  rw [vasilievCode_def, Set.mem_ofPred_eq]; constructor
  · rintro ⟨u, v, hvC, rfl⟩
    have hv_eq : (fun i ↦ vasilievWord u v (f v) (some (Sum.inl i)) +
        vasilievWord u v (f v) (some (Sum.inr i))) = v :=
      funext fun i ↦ by simp [← add_assoc, zmod2_add_self]
    rw [hv_eq]; exact ⟨hvC, by simp⟩
  · rintro ⟨hvC, hnone⟩
    refine ⟨fun i ↦ w (some (Sum.inl i)),
      fun i ↦ w (some (Sum.inl i)) + w (some (Sum.inr i)), hvC, funext fun j ↦ ?_⟩
    cases j with | none => exact hnone | some x => cases x with
      | inl i => rfl | inr i => simp [← add_assoc, zmod2_add_self]

theorem mem_vasilievCode_iff_exists {C : Set (ι → ZMod 2)} {f : (ι → ZMod 2) → ZMod 2}
    {w : Option (ι ⊕ ι) → ZMod 2} :
    w ∈ vasilievCode C f ↔ ∃ u : ι → ZMod 2, ∃ v ∈ C, w = vasilievWord u v (f v) := Iff.rfl

theorem zero_mem_vasilievCode_iff (C : Set (ι → ZMod 2)) (f : (ι → ZMod 2) → ZMod 2) :
    (0 : Option (ι ⊕ ι) → ZMod 2) ∈ vasilievCode C f ↔ (0 : ι → ZMod 2) ∈ C ∧ f 0 = 0 := by
  rw [mem_vasilievCode]; simp [show (fun _ : ι ↦ (0 : ZMod 2)) = 0 from rfl, eq_comm]

theorem natCard_vasilievCode (C : Set (ι → ZMod 2)) (f : (ι → ZMod 2) → ZMod 2) :
    Nat.card (vasilievCode C f) = 2 ^ Fintype.card ι * Nat.card C := by
  classical
  let g : (ι → ZMod 2) × C → (Option (ι ⊕ ι) → ZMod 2) :=
    fun p ↦ vasilievWord p.1 p.2.val (f p.2.val)
  have hginj : Function.Injective g := fun ⟨_, _, _⟩ ⟨_, _, _⟩ heq ↦
    let ⟨hu, hv, _⟩ := vasilievWord_injective heq; Prod.ext hu (Subtype.ext hv)
  have hrange : Set.range g = vasilievCode C f := by
    ext w; rw [Set.mem_range, mem_vasilievCode_iff_exists]
    exact ⟨fun ⟨⟨u, v, hv⟩, h⟩ ↦ ⟨u, v, hv, h.symm⟩, fun ⟨u, v, hv, h⟩ ↦ ⟨⟨u, v, hv⟩, h.symm⟩⟩
  rw [← hrange, Nat.card_range_of_injective hginj, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card]

private lemma hammingDist_vasilievWord_ge_three {u₁ u₂ v₁ v₂ : ι → ZMod 2} {b₁ b₂ : ZMod 2}
    (hdist : v₁ = v₂ → u₁ ≠ u₂) (hb : v₁ = v₂ → b₁ = b₂) (hv : v₁ ≠ v₂ → 3 ≤ hammingDist v₁ v₂) :
    3 ≤ hammingDist (vasilievWord u₁ v₁ b₁) (vasilievWord u₂ v₂ b₂) := by
  classical
  have hsplit : hammingDist (vasilievWord u₁ v₁ b₁) (vasilievWord u₂ v₂ b₂) =
      (if (∑ i, u₁ i) + b₁ = (∑ i, u₂ i) + b₂ then 0 else 1) +
        (hammingDist u₁ u₂ + hammingDist (u₁ + v₁) (u₂ + v₂)) := by
    rw [hammingDist, Finset.card_filter, Fintype.sum_option, Fintype.sum_sum_type]
    simp only [vasilievWord_none, vasilievWord_some_inl, vasilievWord_some_inr,
      hammingDist, Finset.card_filter]
    congr 1; by_cases h : (∑ i, u₁ i) + b₁ = (∑ i, u₂ i) + b₂ <;> simp [h]
  rw [hsplit]
  by_cases hv_eq : v₁ = v₂
  · have hb_eq := hb hv_eq; subst hv_eq; subst hb_eq; have hu : u₁ ≠ u₂ := hdist rfl
    have hnone_eq : (∑ i, u₁ i) + b₁ = (∑ i, u₂ i) + b₁ ↔ Even (hammingNorm (u₁ + u₂)) := by
      have h1 : (∑ i, u₁ i) + b₁ = (∑ i, u₂ i) + b₁ ↔ ∑ i, (u₁ + u₂) i = 0 := by
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        constructor
        · intro h; have h' := congrArg (· + b₁) h
          simp only [add_assoc, zmod2_add_self, add_zero] at h'; rw [h', zmod2_add_self]
        · intro h; simpa [add_assoc, zmod2_add_self] using congrArg (· + ∑ i, u₂ i) h
      rw [h1, sum_eq_cast_hammingNorm, ZMod.natCast_eq_zero_iff_even]
    have hdu : hammingDist u₁ u₂ = hammingNorm (u₁ + u₂) :=
      hammingDist_zmod2_eq_hammingNorm_add u₁ u₂
    have hduv : hammingDist (u₁ + v₁) (u₂ + v₁) = hammingNorm (u₁ + u₂) := by
      rw [hammingDist_zmod2_eq_hammingNorm_add]; congr 1; ext i; simp only [Pi.add_apply]
      generalize u₁ i = a; generalize u₂ i = c; generalize v₁ i = d; revert a c d; decide
    have hpos : 0 < hammingNorm (u₁ + u₂) := hammingNorm_pos_iff.mpr fun h0 ↦ hu <| by
      simpa [add_assoc, zmod2_pi_add_self] using congrArg (· + u₂) h0
    rw [hdu, hduv]
    by_cases hev : Even (hammingNorm (u₁ + u₂))
    · obtain ⟨k, hk⟩ := hev; omega
    · have hne : ¬ (∑ i, u₁ i) + b₁ = (∑ i, u₂ i) + b₁ := mt hnone_eq.mp hev; simp [hne]; omega
  · have h3 := hv hv_eq
    have heq : v₁ + v₂ = (u₁ + u₂) + ((u₁ + v₁) + (u₂ + v₂)) := by
      ext i; simp only [Pi.add_apply]
      generalize u₁ i = a; generalize u₂ i = c; generalize v₁ i = d; generalize v₂ i = e
      revert a c d e; decide
    have htri := heq ▸ hammingNorm_add_le (u₁ + u₂) ((u₁ + v₁) + (u₂ + v₂))
    rw [hammingDist_zmod2_eq_hammingNorm_add] at h3 ⊢
    rw [hammingDist_zmod2_eq_hammingNorm_add]; omega

/-- Vasil'ev's doubling theorem: `vasilievCode C f` is `1`-perfect whenever `C` is `1`-perfect. -/
theorem isPerfectCode_vasilievCode {C : Set (ι → ZMod 2)} (hC : IsPerfectCode C 1)
    (f : (ι → ZMod 2) → ZMod 2) : IsPerfectCode (vasilievCode C f) 1 := by
  classical
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u₁, v₁, hv₁, rfl⟩ _ ⟨u₂, v₂, hv₂, rfl⟩ hne
    have h3 := hammingDist_vasilievWord_ge_three (u₁ := u₁) (u₂ := u₂) (b₁ := f v₁) (b₂ := f v₂)
      (fun hv_eq ↦ by subst hv_eq; exact fun hu_eq ↦ hne (hu_eq ▸ rfl)) (congrArg f)
      (fun hv_ne ↦ three_le_hammingDist_of_disjoint_ball_one hv_ne
        ((isPerfectCode_iff.mp hC).1 hv₁ hv₂ hv_ne))
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    rw [mem_hammingBall] at hy₁ hy₂
    have htri := hammingDist_triangle (vasilievWord u₁ v₁ (f v₁)) y (vasilievWord u₂ v₂ (f v₂))
    rw [hammingDist_comm y (vasilievWord u₂ v₂ (f v₂))] at htri; omega
  · have heq := (isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq.mp hC).2
    have hvolC : hammingBallVolume 2 (Fintype.card ι) 1 = 1 + Fintype.card ι := by
      simp [hammingBallVolume_def, hammingSphereVolume_def]
    have hvolV : hammingBallVolume 2 (Fintype.card (Option (ι ⊕ ι))) 1 =
        2 * (1 + Fintype.card ι) := by simp [hammingBallVolume_def, hammingSphereVolume_def]; ring
    rw [ZMod.card, hvolC] at heq
    rw [natCard_vasilievCode, ZMod.card, hvolV,
      show Fintype.card (Option (ι ⊕ ι)) = 2 * Fintype.card ι + 1 by simp; ring]
    calc (2 ^ Fintype.card ι * Nat.card C) * (2 * (1 + Fintype.card ι))
        = (2 ^ Fintype.card ι * 2) * (Nat.card C * (1 + Fintype.card ι)) := by ring
      _ = 2 ^ (Fintype.card ι + 1) * 2 ^ Fintype.card ι := by rw [heq, pow_succ]
      _ = 2 ^ (2 * Fintype.card ι + 1) := by rw [← pow_add]; congr 1; ring

private lemma vasilievCode_sdiff_eq {C : Set (ι → ZMod 2)} {c₀ : ι → ZMod 2} (hc₀ : c₀ ∈ C)
    {f₁ f₂ : (ι → ZMod 2) → ZMod 2} (hf : ∀ v, v ≠ c₀ → f₁ v = f₂ v) (hdiff : f₁ c₀ ≠ f₂ c₀)
    (w : Option (ι ⊕ ι) → ZMod 2) :
    w ∈ vasilievCode C f₁ \ vasilievCode C f₂ ↔
      ∃ u : ι → ZMod 2, w = vasilievWord u c₀ (f₁ c₀) := by
  rw [Set.mem_sdiff, mem_vasilievCode, mem_vasilievCode]
  constructor
  · rintro ⟨⟨hvC, hwnone⟩, hnot⟩
    let u : ι → ZMod 2 := fun i ↦ w (some (Sum.inl i))
    let v : ι → ZMod 2 := fun i ↦ w (some (Sum.inl i)) + w (some (Sum.inr i))
    have hvc₀ : v = c₀ := by_contra fun hne ↦ hnot ⟨hvC, by simpa [u, v, hf v hne] using hwnone⟩
    refine ⟨u, funext fun j ↦ ?_⟩
    cases j with
    | none => simpa [u, v, hvc₀] using hwnone
    | some x => cases x with
      | inl i => rfl
      | inr i =>
        have hi := congrArg (w (some (Sum.inl i)) + ·) (congrFun hvc₀ i)
        simp only [v, ← add_assoc, zmod2_add_self, zero_add] at hi
        simpa [u, vasilievWord_some_inr] using hi
  · rintro ⟨u, rfl⟩
    have hv_eq : (fun i ↦ vasilievWord u c₀ (f₁ c₀) (some (Sum.inl i)) +
        vasilievWord u c₀ (f₁ c₀) (some (Sum.inr i))) = c₀ :=
      funext fun i ↦ by simp [← add_assoc, zmod2_add_self]
    rw [hv_eq]; refine ⟨⟨hc₀, by simp⟩, fun ⟨_, hbad⟩ ↦ hdiff ?_⟩
    simp only [vasilievWord_none, vasilievWord_some_inl] at hbad; exact add_left_cancel hbad

/-- **Etzion–Vardy switching lemma**: for every `r ≥ 3`, there exist two distinct zeroed
`1`-perfect codes `C₁, C₂ ⊆ Fin (2 ^ r - 1) → ZMod 2` and a coordinate `i₀` such that `C₁ ∩ C₂`
is nonempty, `Nat.card ↥(C₁ \ C₂) = 2 ^ (2 ^ (r - 1) - 1)`, and flipping `i₀` swaps `C₁ \ C₂`
and `C₂ \ C₁`. -/
theorem exists_two_zeroed_perfect_codes_diff_single_coord {r : ℕ} (hr : 3 ≤ r) :
    ∃ (C₁ C₂ : Set (Fin (2 ^ r - 1) → ZMod 2)) (i₀ : Fin (2 ^ r - 1)),
      IsZeroedCode C₁ ∧ IsPerfectCode C₁ 1 ∧ IsZeroedCode C₂ ∧ IsPerfectCode C₂ 1 ∧
      C₁ ≠ C₂ ∧ (C₁ ∩ C₂).Nonempty ∧ Nat.card ↥(C₁ \ C₂) = 2 ^ (2 ^ (r - 1) - 1) ∧
      (∀ c ∈ C₁ \ C₂, c + Pi.single i₀ 1 ∈ C₂ \ C₁) ∧
      (∀ c ∈ C₂ \ C₁, c + Pi.single i₀ 1 ∈ C₁ \ C₂) := by
  classical
  let m := r - 1; have hm : 2 ≤ m := by omega
  obtain ⟨c₀, hc₀, hc₀_ne⟩ :=
    ((binaryHammingCode m).toAddSubgroup.bot_or_exists_ne_zero).resolve_left
      (fun h ↦ binaryHammingCode_ne_bot hm (Submodule.toAddSubgroup_injective h))
  let H : Set (NonzeroBitVec m → ZMod 2) := (binaryHammingCode m : Set _)
  let f₁ : (NonzeroBitVec m → ZMod 2) → ZMod 2 := fun _ ↦ 0
  let f₂ : (NonzeroBitVec m → ZMod 2) → ZMod 2 := fun v ↦ if v = c₀ then 1 else 0
  let V₁ := vasilievCode H f₁; let V₂ := vasilievCode H f₂
  let κ := Option (NonzeroBitVec m ⊕ NonzeroBitVec m)
  have hcard_κ : Fintype.card κ = 2 ^ r - 1 := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hpow : 2 ^ r = 2 * 2 ^ m := by
      rw [← Nat.succ_pred_eq_of_pos (by omega : 0 < r), pow_succ', Nat.pred_eq_sub_one]
    simp only [κ, Fintype.card_option, Fintype.card_sum, card_nonzeroBitVec]; omega
  let e : Fin (2 ^ r - 1) ≃ κ := (Fintype.equivFinOfCardEq hcard_κ).symm
  let C₁ : Set (Fin (2 ^ r - 1) → ZMod 2) := (fun w : κ → ZMod 2 ↦ w ∘ e) '' V₁
  let C₂ : Set (Fin (2 ^ r - 1) → ZMod 2) := (fun w : κ → ZMod 2 ↦ w ∘ e) '' V₂
  let i₀ : Fin (2 ^ r - 1) := e.symm none
  have h0V₁ : (0 : κ → ZMod 2) ∈ V₁ :=
    (zero_mem_vasilievCode_iff H f₁).mpr ⟨(binaryHammingCode m).zero_mem, rfl⟩
  have h0V₂ : (0 : κ → ZMod 2) ∈ V₂ :=
    (zero_mem_vasilievCode_iff H f₂).mpr ⟨(binaryHammingCode m).zero_mem, by simp [f₂, hc₀_ne.symm]⟩
  have hdiff12 := vasilievCode_sdiff_eq (C := H) (c₀ := c₀) hc₀ (f₁ := f₁) (f₂ := f₂)
    (fun v hv ↦ by simp [f₁, f₂, hv]) (by simp [f₁, f₂])
  have hdiff21 := vasilievCode_sdiff_eq (C := H) (c₀ := c₀) hc₀ (f₁ := f₂) (f₂ := f₁)
    (fun v hv ↦ by simp [f₁, f₂, hv]) (by simp [f₁, f₂])
  have hinj : Function.Injective (fun w : κ → ZMod 2 ↦ w ∘ e) :=
    fun _ _ h ↦ funext fun k ↦ by simpa using congrFun h (e.symm k)
  have hCdiff12 : C₁ \ C₂ = (fun w : κ → ZMod 2 ↦ w ∘ e) '' (V₁ \ V₂) :=
    (Set.image_sdiff hinj V₁ V₂).symm
  have hCdiff21 : C₂ \ C₁ = (fun w : κ → ZMod 2 ↦ w ∘ e) '' (V₂ \ V₁) :=
    (Set.image_sdiff hinj V₂ V₁).symm
  have hcard_diff : Nat.card ↥(C₁ \ C₂) = 2 ^ (2 ^ (r - 1) - 1) := by
    let ψ : (NonzeroBitVec m → ZMod 2) → (Fin (2 ^ r - 1) → ZMod 2) :=
      fun u ↦ (vasilievWord u c₀ 0) ∘ e
    have hψ_range : Set.range ψ = C₁ \ C₂ := by
      rw [hCdiff12]; ext c; simp only [Set.mem_range, Set.mem_image, ψ]
      exact ⟨fun ⟨u, h⟩ ↦ ⟨vasilievWord u c₀ 0, (hdiff12 _).mpr ⟨u, rfl⟩, h⟩,
        fun ⟨w, hw, h⟩ ↦ let ⟨u, hu⟩ := (hdiff12 w).mp hw; ⟨u, hu ▸ h⟩⟩
    rw [← hψ_range,
      Nat.card_range_of_injective (fun _ _ h ↦ (vasilievWord_injective (hinj h)).1),
      Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card,
      card_nonzeroBitVec]
  have hCne : C₁ ≠ C₂ := fun heq ↦ by
    rw [heq, Set.sdiff_self] at hcard_diff
    simp only [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty] at hcard_diff
    exact (pow_pos (by decide : 0 < 2) _).ne hcard_diff
  have hsingle_eq : Pi.single i₀ (1 : ZMod 2) = (Pi.single (none : κ) (1 : ZMod 2)) ∘ e := by
    ext k; by_cases hk : e k = none
    · simp [i₀, e.eq_symm_apply.mpr hk]
    · have hk' : k ≠ e.symm none := fun h ↦ hk (e.eq_symm_apply.mp h); simp [i₀, hk, hk']
  refine ⟨C₁, C₂, i₀, ⟨0, h0V₁, rfl⟩, isPerfectCode_equiv e (isPerfectCode_vasilievCode
    (isPerfectCode_binaryHammingCode m) f₁), ⟨0, h0V₂, rfl⟩, isPerfectCode_equiv e
    (isPerfectCode_vasilievCode (isPerfectCode_binaryHammingCode m) f₂), hCne,
    ⟨0, ⟨0, h0V₁, rfl⟩, ⟨0, h0V₂, rfl⟩⟩, hcard_diff, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [hCdiff12] at hc; obtain ⟨w, hw, rfl⟩ := hc; obtain ⟨u, rfl⟩ := (hdiff12 w).mp hw
    rw [hCdiff21]; refine ⟨vasilievWord u c₀ (f₂ c₀), (hdiff21 _).mpr ⟨u, rfl⟩, ?_⟩
    rw [hsingle_eq]; ext k
    simpa [f₁, f₂] using congrFun (vasilievWord_add_single_none u c₀ 0) (e k)
  · rw [hCdiff21] at hc; obtain ⟨w, hw, rfl⟩ := hc; obtain ⟨u, rfl⟩ := (hdiff21 w).mp hw
    rw [hCdiff12]; refine ⟨vasilievWord u c₀ (f₁ c₀), (hdiff12 _).mpr ⟨u, rfl⟩, ?_⟩
    rw [hsingle_eq]; ext k
    simpa [f₁, f₂, zmod2_add_self] using congrFun (vasilievWord_add_single_none u c₀ 1) (e k)

end Vasiliev

/-! ### 4. Fort–Hedlund bound, van Wee $R = 1$ bound, linear covering criterion, and witnesses -/

section CoveringBounds

variable {ι : Type*} [Fintype ι]

/-- **Fort–Hedlund covering lower bound**: if every weight-`2` binary word lies at distance `1`
from some weight-`3` word in `X`, then `((n * ⌈(n - 1) / 2⌉ + 2) / 3) ≤ X.card`. -/
theorem fortHedlund_lower_bound {X : Finset (ι → ZMod 2)}
    (hw : ∀ x ∈ X, hammingNorm x = 3)
    (hcov : ∀ y ∈ hammingSphere (0 : ι → ZMod 2) 2, ∃ x ∈ X, hammingDist x y = 1) :
    (Fintype.card ι * ((Fintype.card ι - 1 + 1) / 2) + 2) / 3 ≤ X.card := by
  classical
  have hcoord : ∀ i : ι, (Fintype.card ι - 1 + 1) / 2 ≤ (X.filter fun x ↦ x i = 1).card :=
    fun i ↦ by
      let Yᵢ : Finset (ι → ZMod 2) := (hammingSphere (0 : ι → ZMod 2) 2).filter fun y ↦ y i = 1
      let Xᵢ : Finset (ι → ZMod 2) := X.filter fun x ↦ x i = 1
      have hYᵢ_card : Yᵢ.card = Fintype.card ι - 1 := by
        let g : ι → (ι → ZMod 2) := fun j ↦ Pi.single i 1 + Pi.single j 1
        have hginj : Set.InjOn g (Finset.univ.erase i) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have h1 : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
          have hv := congrFun heq j₁
          simp only [g, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h1] at hv
          by_contra hne; simp [Ne.symm hne] at hv
        have himg : (Finset.univ.erase i).image g = Yᵢ := by
          ext y; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
            Yᵢ, Finset.mem_filter, mem_hammingSphere, hammingDist_zero_left]
          refine ⟨fun ⟨j, hji, h⟩ ↦ h ▸ ⟨hammingNorm_single_add_single hji.symm, by simp [g, hji]⟩,
            fun ⟨hy2, hyi⟩ ↦ ?_⟩
          obtain ⟨j₁, j₂, hj₁₂, rfl⟩ := eq_single_add_single_of_hammingNorm_eq_two hy2
          have hi_mem : i = j₁ ∨ i = j₂ :=
            by_contra fun hnot ↦ by push Not at hnot; simp [hnot.1, hnot.2] at hyi
          rcases hi_mem with rfl | rfl
          · exact ⟨j₂, hj₁₂.symm, rfl⟩
          · exact ⟨j₁, hj₁₂, by simp [g, add_comm]⟩
        rw [← himg, Finset.card_image_of_injOn hginj, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ]
      have hsub : Yᵢ ⊆ Xᵢ.biUnion fun x ↦ (hammingSphere x 1).filter
          (fun y ↦ y i = 1 ∧ hammingNorm y = 2) := fun y hy ↦ by
        obtain ⟨hyS, hyi⟩ := Finset.mem_filter.mp hy; obtain ⟨x, hxX, hxy⟩ := hcov y hyS
        have hx3 := hw x hxX
        have hxi : x i = 1 := by_contra fun hne ↦ by
          let _ := Classical.decEq ι
          have hxi0 : x i = 0 := by_contra fun h0 ↦ hne (zmod2_ne_zero_iff.mp h0)
          have hd_split := hammingDist_punctureWordAt_add_ite i x y
          dsimp only at hd_split
          rw [hxy, ite_eq_right_iff.mpr (by rw [hxi0, hyi]; simp)] at hd_split
          have hp_eq : punctureWordAt i x = punctureWordAt i y := hammingDist_eq_zero.mp (by omega)
          have hx_norm := hammingNorm_punctureWordAt_add_ite i x
          have hy_norm := hammingNorm_punctureWordAt_add_ite i y
          dsimp only at hx_norm hy_norm
          rw [hp_eq, ite_eq_left_iff.mpr (by simp [hxi0])] at hx_norm
          rw [ite_eq_right_iff.mpr (by rw [hyi]; simp)] at hy_norm
          have hy2 : hammingNorm y = 2 := by simpa [mem_hammingSphere] using hyS
          omega
        exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, hxi⟩,
          Finset.mem_filter.mpr ⟨mem_hammingSphere.mpr hxy, hyi,
            by simpa [mem_hammingSphere] using hyS⟩⟩
      have hfib : ∀ x ∈ Xᵢ,
          ((hammingSphere x 1).filter (fun y ↦ y i = 1 ∧ hammingNorm y = 2)).card ≤ 2 :=
        fun x hx ↦ by
          obtain ⟨hxX, hxi⟩ := Finset.mem_filter.mp hx
          let suppX : Finset ι := Finset.univ.filter fun k ↦ x k = 1
          have hsuppX_card : suppX.card = 3 := by
            rw [show suppX = Finset.univ.filter fun k : ι ↦ x k ≠ 0 from
              by ext k; simp [suppX, zmod2_ne_zero_iff]]; exact hw x hxX
          have himg_sub : ((hammingSphere x 1).filter (fun y ↦ y i = 1 ∧ hammingNorm y = 2)) ⊆
              (suppX.erase i).image (fun k ↦ x + Pi.single k 1) := fun y hy ↦ by
            obtain ⟨hy1, hyi, hy2⟩ := Finset.mem_filter.mp hy
            obtain ⟨k, rfl⟩ :=
              (hammingDist_eq_one_iff_exists_single x y).mp (mem_hammingSphere.mp hy1)
            have hki : k ≠ i := fun heq ↦ by subst heq; simp [hxi, zmod2_add_self] at hyi
            have hxk : x k = 1 := by_contra fun hxk1 ↦ by
              have hxk0 : x k = 0 := by_contra fun h0 ↦ hxk1 (zmod2_ne_zero_iff.mp h0)
              have hdisj : Disjoint (Function.support x)
                  (Function.support (Pi.single k (1 : ZMod 2))) :=
                Set.disjoint_left.mpr fun z hzx hzs ↦ hzx
                  ((by_contra fun hne ↦ hzs (Pi.single_eq_of_ne hne 1) : z = k) ▸ hxk0)
              have hplus := hammingNorm_add_of_disjoint hdisj
              rw [hammingNorm_single_one, hw x hxX] at hplus; omega
            exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr
              ⟨hki, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩⟩, rfl⟩
          exact (Finset.card_le_card himg_sub).trans ((Finset.card_image_le).trans_eq
            (by rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩),
              hsuppX_card]))
      have hle_sum := (Finset.card_le_card hsub).trans
        ((Finset.card_biUnion_le).trans (Finset.sum_le_sum hfib))
      rw [hYᵢ_card, Finset.sum_const, smul_eq_mul, mul_comm] at hle_sum
      change Fintype.card ι - 1 ≤ 2 * Xᵢ.card at hle_sum
      change (Fintype.card ι - 1 + 1) / 2 ≤ Xᵢ.card; omega
  have hsum_le : Fintype.card ι * ((Fintype.card ι - 1 + 1) / 2) ≤
      ∑ i : ι, (X.filter fun x ↦ x i = 1).card :=
    (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] :
      Fintype.card ι * ((Fintype.card ι - 1 + 1) / 2) =
        ∑ _i : ι, ((Fintype.card ι - 1 + 1) / 2)).trans_le (Finset.sum_le_sum fun i _ ↦ hcoord i)
  have hdouble : ∑ i : ι, (X.filter fun x ↦ x i = 1).card = 3 * X.card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    calc ∑ x ∈ X, ∑ i : ι, (if x i = 1 then 1 else 0)
        = ∑ x ∈ X, hammingNorm x := Finset.sum_congr rfl fun x _ ↦ by
          simp only [hammingNorm, Finset.card_filter, zmod2_ne_zero_iff]
      _ = ∑ _x ∈ X, 3 := Finset.sum_congr rfl fun x hx ↦ hw x hx
      _ = 3 * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Rational ceiling formulation of the Fort–Hedlund lower bound. -/
theorem fortHedlund_lower_bound_ceil {X : Finset (ι → ZMod 2)}
    (hw : ∀ x ∈ X, hammingNorm x = 3)
    (hcov : ∀ y ∈ hammingSphere (0 : ι → ZMod 2) 2, ∃ x ∈ X, hammingDist x y = 1) :
    ⌈(Fintype.card ι : ℚ) / 3 * (⌈((Fintype.card ι : ℚ) - 1) / 2⌉ : ℚ)⌉ ≤ (X.card : ℤ) := by
  have hnat := fortHedlund_lower_bound hw hcov
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn0 | hn_pos
  · simp [hn0]
  · have hcast : ((Fintype.card ι : ℚ) - 1) / 2 = ((Fintype.card ι - 1 : ℕ) : ℚ) / 2 := by
      rw [Nat.cast_sub hn_pos, Nat.cast_one]
    have hinner : ⌈((Fintype.card ι : ℚ) - 1) / 2⌉ =
        (((Fintype.card ι - 1 + 1) / 2 : ℕ) : ℤ) := by
      rw [hcast, Int.ceil_eq_iff, lt_div_iff₀ (by norm_num : (0 : ℚ) < 2),
        div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]
      refine ⟨?_, by exact_mod_cast (by omega : Fintype.card ι - 1 ≤
          ((Fintype.card ι - 1 + 1) / 2) * 2)⟩
      have hlo : (2 : ℚ) * ((((Fintype.card ι - 1 + 1) / 2 : ℕ) : ℤ) : ℚ) ≤
          ((Fintype.card ι - 1 : ℕ) : ℚ) + 1 :=
        by exact_mod_cast (Nat.mul_div_le (Fintype.card ι - 1 + 1) 2)
      linarith
    rw [hinner, Int.ceil_le, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℚ) < 3)]
    exact_mod_cast (by omega : Fintype.card ι * ((Fintype.card ι - 1 + 1) / 2) ≤ X.card * 3)

/-- The over-covering excess `∑ y ∈ Y, (|B_1(y) ∩ C| - 1)` of a binary code `C` on `Y`. -/
noncomputable def overCovering (C Y : Set (ι → ZMod 2)) : ℤ := by
  classical exact ∑ y ∈ Y.toFinset, ((hammingBall y 1 ∩ C.toFinset).card : ℤ) - Y.toFinset.card
theorem overCovering_def (C Y : Set (ι → ZMod 2)) :
    overCovering C Y = by
      classical
      exact ∑ y ∈ Y.toFinset, ((hammingBall y 1 ∩ C.toFinset).card : ℤ) - Y.toFinset.card := rfl

private lemma overCovering_eq_sum_sub (C Y : Set (ι → ZMod 2)) :
    overCovering C Y = by
      classical exact ∑ y ∈ Y.toFinset, (((hammingBall y 1 ∩ C.toFinset).card : ℤ) - 1) := by
  classical rw [overCovering_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma overCovering_coe_finset (C : Set (ι → ZMod 2)) (S : Finset (ι → ZMod 2)) :
    overCovering C (S : Set (ι → ZMod 2)) = by
      classical exact ∑ y ∈ S, (((hammingBall y 1 ∩ C.toFinset).card : ℤ) - 1) := by
  classical rw [overCovering_eq_sum_sub]; exact Finset.sum_congr (by ext z; simp) fun _ _ ↦ rfl

theorem overCovering_nonneg {C : Set (ι → ZMod 2)} (hC : C.Nonempty)
    (hcov : coveringRadius C ≤ 1) (Y : Set (ι → ZMod 2)) : 0 ≤ overCovering C Y := by
  classical
  rw [overCovering_eq_sum_sub]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  obtain ⟨c, hc, hy⟩ := (coveringRadius_le_iff hC).mp hcov y
  have hpos : 1 ≤ (hammingBall y 1 ∩ C.toFinset).card := by
    refine Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr ⟨mem_hammingBall.mpr ?_,
      Set.mem_toFinset.mpr hc⟩⟩
    simpa [hammingDist_comm] using mem_hammingBall.mp hy
  omega

private lemma card_inter_hammingBall_one_eq_two_of_dist_one_or_two {x c : ι → ZMod 2}
    (hdc : hammingDist x c = 1 ∨ hammingDist x c = 2) :
    (hammingBall x 1 ∩ hammingBall c 1).card = 2 := by
  classical
  rcases hdc with h1 | h2
  · obtain ⟨i, rfl⟩ := (hammingDist_eq_one_iff_exists_single x c).mp h1
    have hinter : hammingBall x 1 ∩ hammingBall (x + Pi.single i 1) 1 = {x, x + Pi.single i 1} := by
      ext y; simp only [Finset.mem_inter, mem_hammingBall, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hyx, hyc⟩
        rcases Nat.eq_zero_or_pos (hammingDist x y) with h0 | hpos
        · exact Or.inl (hammingDist_eq_zero.mp h0).symm
        · obtain ⟨j, rfl⟩ := (hammingDist_eq_one_iff_exists_single x y).mp (by omega)
          by_cases hji : j = i; · exact Or.inr (hji ▸ rfl)
          have hd2 : hammingDist (x + Pi.single i 1) (x + Pi.single j 1) = 2 := by
            rw [hammingDist_zmod2_eq_hammingNorm_add, add_comm x (Pi.single i 1), add_assoc,
              zmod2_pi_add_cancel_left]; exact hammingNorm_single_add_single (Ne.symm hji)
          omega
      · rintro (rfl | rfl)
        · exact ⟨by simp, by
            rw [hammingDist_comm]
            exact ((hammingDist_eq_one_iff_exists_single _ _).mpr ⟨i, rfl⟩).le⟩
        · exact ⟨((hammingDist_eq_one_iff_exists_single _ _).mpr ⟨i, rfl⟩).le, by simp⟩
    have hne : x ≠ x + Pi.single i (1 : ZMod 2) := fun h ↦ by
      have hi := congrFun h i; simp only [Pi.add_apply, Pi.single_eq_same] at hi
      generalize x i = a at hi; fin_cases a <;> cases hi
    rw [hinter, Finset.card_pair hne]
  · rw [hammingDist_zmod2_eq_hammingNorm_add] at h2
    obtain ⟨i₁, i₂, hi₁₂, hsum⟩ := eq_single_add_single_of_hammingNorm_eq_two h2
    have hc_eq : c = x + (Pi.single i₁ (1 : ZMod 2) + Pi.single i₂ 1) := by
      have h' := congrArg (x + ·) hsum; rwa [zmod2_pi_add_cancel_left] at h'
    subst hc_eq
    have hinter : hammingBall x 1 ∩ hammingBall (x + (Pi.single i₁ 1 + Pi.single i₂ 1)) 1 =
        {x + Pi.single i₁ 1, x + Pi.single i₂ 1} := by
      ext y; simp only [Finset.mem_inter, mem_hammingBall, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hyx, hyc⟩
        have hyx_ne : x ≠ y := by
          rintro rfl
          have hd0 : hammingDist (x + (Pi.single i₁ 1 + Pi.single i₂ 1)) x = 2 := by
            rw [hammingDist_zmod2_eq_hammingNorm_add, add_comm, ← add_assoc, zmod2_pi_add_self,
              zero_add]; exact hammingNorm_single_add_single hi₁₂
          omega
        obtain ⟨j, rfl⟩ := (hammingDist_eq_one_iff_exists_single x y).mp
          (by have := hammingDist_pos.mpr hyx_ne; omega)
        by_cases hj1 : j = i₁; · exact Or.inl (hj1 ▸ rfl)
        by_cases hj2 : j = i₂; · exact Or.inr (hj2 ▸ rfl)
        have hd3 : hammingDist (x + (Pi.single i₁ 1 + Pi.single i₂ 1))
            (x + Pi.single j 1) = 3 := by
          rw [hammingDist_zmod2_eq_hammingNorm_add, zmod2_pi_add_cancel_sum]
          exact hammingNorm_three_singles hi₁₂ hj1 hj2
        omega
      · rintro (rfl | rfl)
        · refine ⟨((hammingDist_eq_one_iff_exists_single _ _).mpr ⟨i₁, rfl⟩).le, ?_⟩
          rw [hammingDist_zmod2_eq_hammingNorm_add, zmod2_pi_add_cancel_sum,
            add_comm (Pi.single i₁ (1 : ZMod 2) : ι → ZMod 2), zmod2_pi_add_cancel_right]
          exact (hammingNorm_single_one i₂).le
        · refine ⟨((hammingDist_eq_one_iff_exists_single _ _).mpr ⟨i₂, rfl⟩).le, ?_⟩
          rw [hammingDist_zmod2_eq_hammingNorm_add, zmod2_pi_add_cancel_sum,
            zmod2_pi_add_cancel_right]
          exact (hammingNorm_single_one i₁).le
    rw [hinter, Finset.card_pair fun h ↦
      hi₁₂ (by simpa [Pi.single_apply] using congrFun (add_left_cancel h) i₁)]

private lemma even_card_inter_hammingBall_one_of_ne {x c : ι → ZMod 2} (hne : c ≠ x) :
    Even (hammingBall x 1 ∩ hammingBall c 1).card := by
  by_cases h12 : hammingDist x c = 1 ∨ hammingDist x c = 2
  · rw [card_inter_hammingBall_one_eq_two_of_dist_one_or_two h12]; exact even_two
  · have h3 : 3 ≤ hammingDist x c := by have := hammingDist_pos.mpr hne.symm; omega
    have hempty : hammingBall x 1 ∩ hammingBall c 1 = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
        rw [Finset.mem_inter, mem_hammingBall, mem_hammingBall] at hy
        have htri := hammingDist_triangle x y c; rw [hammingDist_comm y c] at htri; omega
    rw [hempty, Finset.card_empty]; exact Even.zero

private lemma sum_card_inter_hammingBall_one (S T : Finset (ι → ZMod 2)) :
    ∑ y ∈ S, ((hammingBall y 1 ∩ T).card : ℤ) =
      ∑ c ∈ T, ((S ∩ hammingBall c 1).card : ℤ) := by
  calc ∑ y ∈ S, ((hammingBall y 1 ∩ T).card : ℤ)
      = ∑ y ∈ S, ∑ c ∈ T, if c ∈ hammingBall y 1 then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun y _ ↦ by
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]; push_cast; rfl
    _ = ∑ c ∈ T, ∑ y ∈ S, if c ∈ hammingBall y 1 then (1 : ℤ) else 0 := Finset.sum_comm
    _ = ∑ c ∈ T, ((S ∩ hammingBall c 1).card : ℤ) :=
        Finset.sum_congr rfl fun c _ ↦ by
          rw [← Finset.filter_mem_eq_inter, Finset.card_filter]; push_cast
          exact Finset.sum_congr rfl fun y _ ↦ by simp [mem_hammingBall, hammingDist_comm]

/-- **Van Wee parity lemma**: when `|ι|` is even, `C` is nonempty `1`-covering, and `x ∉ C`,
`overCovering C (hammingBall x 1)` is positive and odd. -/
theorem odd_overCovering_hammingBall_of_notMem (heven : Even (Fintype.card ι))
    {C : Set (ι → ZMod 2)} (hC : C.Nonempty) (hcov : coveringRadius C ≤ 1)
    {x : ι → ZMod 2} (hx : x ∉ C) :
    1 ≤ overCovering C (hammingBall x 1 : Set (ι → ZMod 2)) ∧
      Odd (overCovering C (hammingBall x 1 : Set (ι → ZMod 2))) := by
  classical
  have hball_card : (hammingBall x 1).card = Fintype.card ι + 1 := by
    simp [hammingBallVolume_def, hammingSphereVolume_def, add_comm]
  have hswap : overCovering C (hammingBall x 1 : Set (ι → ZMod 2)) =
      ∑ c ∈ C.toFinset, ((hammingBall x 1 ∩ hammingBall c 1).card : ℤ) - (Fintype.card ι + 1) := by
    rw [overCovering_coe_finset, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      hball_card, sum_card_inter_hammingBall_one]; push_cast; rfl
  have hsum_even : Even (∑ c ∈ C.toFinset, ((hammingBall x 1 ∩ hammingBall c 1).card : ℤ)) :=
    Finset.even_sum _ fun c hc ↦ by
      obtain ⟨k, hk⟩ := even_card_inter_hammingBall_one_of_ne
        (fun h : c = x ↦ hx (h ▸ Set.mem_toFinset.mp hc))
      exact ⟨k, by exact_mod_cast hk⟩
  have hodd_card : Odd ((Fintype.card ι : ℤ) + 1) := by
    obtain ⟨k, hk⟩ := heven; exact ⟨k, by omega⟩
  have hodd : Odd (overCovering C (hammingBall x 1 : Set (ι → ZMod 2))) := by
    rw [hswap]; exact hsum_even.sub_odd hodd_card
  have hnonneg := overCovering_nonneg hC hcov (hammingBall x 1 : Set (ι → ZMod 2))
  obtain ⟨k, hk⟩ := hodd; exact ⟨by omega, ⟨k, hk⟩⟩

/-- **Van Wee `R = 1` covering bound**: for any nonempty `1`-covering binary code `C` of positive
even length `n = Fintype.card ι`, `2 ^ n ≤ Nat.card C * n`. -/
theorem vanWee_binary_one_covering_bound (heven : Even (Fintype.card ι))
    (hpos : 0 < Fintype.card ι) {C : Set (ι → ZMod 2)} (hC : C.Nonempty)
    (hcov : coveringRadius C ≤ 1) : 2 ^ Fintype.card ι ≤ Nat.card C * Fintype.card ι := by
  classical
  let n : ℕ := Fintype.card ι; let CF : Finset (ι → ZMod 2) := C.toFinset
  have hCF_card : CF.card = Nat.card C := by rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  have hball_card : ∀ y : ι → ZMod 2, (hammingBall y 1).card = n + 1 := fun y ↦ by
    simp [n, hammingBallVolume_def, hammingSphereVolume_def, add_comm]
  have hsum_lower : (2 ^ n : ℤ) - CF.card ≤
      ∑ x ∈ (Finset.univ \ CF), overCovering C (hammingBall x 1 : Set (ι → ZMod 2)) := by
    have hcard_sdiff : ((Finset.univ : Finset (ι → ZMod 2)) \ CF).card = 2 ^ n - CF.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, ZMod.card]
    have hle_univ : CF.card ≤ 2 ^ n := by
      simpa [Fintype.card_pi, ZMod.card] using Finset.card_le_univ CF
    calc (2 ^ n : ℤ) - CF.card
        = (((Finset.univ : Finset (ι → ZMod 2)) \ CF).card : ℤ) := by
          rw [hcard_sdiff, Int.ofNat_sub hle_univ, Nat.cast_pow, Nat.cast_ofNat]
      _ = ∑ _x ∈ (Finset.univ \ CF), (1 : ℤ) := by simp
      _ ≤ ∑ x ∈ (Finset.univ \ CF), overCovering C (hammingBall x 1 : Set (ι → ZMod 2)) :=
          Finset.sum_le_sum fun x hx ↦ (odd_overCovering_hammingBall_of_notMem heven hC hcov
            (fun h ↦ (Finset.mem_sdiff.mp hx).2 (Set.mem_toFinset.mpr h))).1
  have hswap : ∑ x ∈ (Finset.univ \ CF), overCovering C (hammingBall x 1 : Set (ι → ZMod 2)) =
      ∑ y : ι → ZMod 2, ((hammingBall y 1 \ CF).card : ℤ) *
        (((hammingBall y 1 ∩ CF).card : ℤ) - 1) := by
    simp_rw [overCovering_coe_finset]
    calc ∑ x ∈ (Finset.univ \ CF), ∑ y ∈ hammingBall x 1, (((hammingBall y 1 ∩ CF).card : ℤ) - 1)
        = ∑ x ∈ (Finset.univ \ CF), ∑ y : ι → ZMod 2,
            if x ∈ hammingBall y 1 then (((hammingBall y 1 ∩ CF).card : ℤ) - 1) else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun y _ ↦ rfl
            ext y; simp [mem_hammingBall, hammingDist_comm]
      _ = ∑ y : ι → ZMod 2, ∑ x ∈ (Finset.univ \ CF),
            if x ∈ hammingBall y 1 then (((hammingBall y 1 ∩ CF).card : ℤ) - 1) else 0 :=
          Finset.sum_comm
      _ = ∑ y : ι → ZMod 2, ((hammingBall y 1 \ CF).card : ℤ) *
            (((hammingBall y 1 ∩ CF).card : ℤ) - 1) :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul,
              show (Finset.univ \ CF) ∩ hammingBall y 1 = hammingBall y 1 \ CF from by
                ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
                tauto]
  have hpointwise : ∀ y : ι → ZMod 2,
      ((hammingBall y 1 \ CF).card : ℤ) * (((hammingBall y 1 ∩ CF).card : ℤ) - 1) ≤
        ((n : ℤ) - 1) * (((hammingBall y 1 ∩ CF).card : ℤ) - 1) := fun y ↦ by
    obtain ⟨c, hc, hy⟩ := (coveringRadius_le_iff hC).mp hcov y
    have hk_ge1 : 1 ≤ (hammingBall y 1 ∩ CF).card := Finset.card_pos.mpr
      ⟨c, Finset.mem_inter.mpr ⟨mem_hammingBall.mpr
        (by simpa [hammingDist_comm] using mem_hammingBall.mp hy), Set.mem_toFinset.mpr hc⟩⟩
    have hsum_card : (hammingBall y 1 \ CF).card + (hammingBall y 1 ∩ CF).card = n + 1 := by
      rw [Finset.card_sdiff_add_card_inter, hball_card y]
    rcases eq_or_lt_of_le hk_ge1 with hk1 | hk2
    · simp [← hk1]
    · have hk_ge2 : 2 ≤ (hammingBall y 1 ∩ CF).card := hk2
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hsum_upper : ∑ y : ι → ZMod 2, ((n : ℤ) - 1) * (((hammingBall y 1 ∩ CF).card : ℤ) - 1) =
      ((n : ℤ) - 1) * ((CF.card : ℤ) * ((n : ℤ) + 1) - (2 ^ n : ℤ)) := by
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      sum_card_inter_hammingBall_one Finset.univ CF]
    simp_rw [Finset.univ_inter, hball_card]
    rw [Finset.sum_const, nsmul_eq_mul]; push_cast; rfl
  have hineq : (2 ^ n : ℤ) - (CF.card : ℤ) ≤
      ((n : ℤ) - 1) * ((CF.card : ℤ) * ((n : ℤ) + 1) - (2 ^ n : ℤ)) :=
    hsum_lower.trans (hswap.symm ▸ (Finset.sum_le_sum fun y _ ↦ hpointwise y).trans_eq hsum_upper)
  have halg : (n : ℤ) * ((CF.card : ℤ) * (n : ℤ)) - (n : ℤ) * (2 ^ n : ℤ) =
      ((n : ℤ) - 1) * ((CF.card : ℤ) * ((n : ℤ) + 1) - (2 ^ n : ℤ)) -
        ((2 ^ n : ℤ) - (CF.card : ℤ)) := by ring
  have hmul_int : (n : ℤ) * (2 ^ n : ℤ) ≤ (n : ℤ) * ((CF.card : ℤ) * (n : ℤ)) := by omega
  have hle_int : (2 ^ n : ℤ) ≤ (CF.card : ℤ) * n :=
    le_of_mul_le_mul_left hmul_int (by exact_mod_cast hpos)
  rw [← hCF_card]; exact_mod_cast hle_int

/-- **Parity-check subset-sum criterion for covering radius**: for a binary linear code `C`
checked by a full-rank parity-check matrix `H : Matrix (Fin r) ι (ZMod 2)`, `coveringRadius C ≤ R`
iff every syndrome `s` is a sum of at most `R` columns of `H`. -/
theorem coveringRadius_le_iff_exists_subset_sum {r R : ℕ}
    {C : LinearCode (ZMod 2) ι} {H : Matrix (Fin r) ι (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (hrank : H.rank = r) :
    coveringRadius (C : Set (ι → ZMod 2)) ≤ R ↔
      ∀ s : Fin r → ZMod 2, ∃ S : Finset ι, S.card ≤ R ∧ ∑ i ∈ S, (fun j ↦ H j i) = s := by
  classical
  have hsurj : Function.Surjective H.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq
      (by rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
          exact hrank)
  have hcol : ∀ (S : Finset ι) (j : Fin r),
      (H *ᵥ fun i ↦ if i ∈ S then (1 : ZMod 2) else 0) j = ∑ i ∈ S, H j i := fun S j ↦ by
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [coveringRadius_le_iff ⟨0, C.zero_mem⟩]; refine ⟨fun hcov s ↦ ?_, fun hsub y ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hsurj s; obtain ⟨c, hcC, hyc⟩ := hcov y
    have hc_ker : H *ᵥ c = 0 :=
      Matrix.mem_checkedBy_iff.mp ((LinearCode.isParityCheckMatrix_def C H).mp hH ▸ hcC)
    let e : ι → ZMod 2 := y + c; let S : Finset ι := Finset.univ.filter fun i ↦ e i ≠ 0
    have he_ind : e = fun i ↦ if i ∈ S then (1 : ZMod 2) else 0 := funext fun i ↦ by
      by_cases hi : e i = 0 <;> simp [S, hi, zmod2_ne_zero_iff.mp]
    refine ⟨S, ?_, funext fun j ↦ ?_⟩
    · have hdist : hammingDist c y ≤ R := mem_hammingBall.mp hyc
      rwa [hammingDist_zmod2_eq_hammingNorm_add, add_comm] at hdist
    · rw [Finset.sum_apply, ← hcol S j, ← he_ind]
      simp only [e, Matrix.mulVec_add, hc_ker, add_zero]; exact congrFun hy j
  · obtain ⟨S, hSR, hSs⟩ := hsub (H *ᵥ y); let e : ι → ZMod 2 := fun i ↦ if i ∈ S then 1 else 0
    have hHe : H *ᵥ e = H *ᵥ y := funext fun j ↦ by rw [hcol S j]; simpa using congrFun hSs j
    refine ⟨y + e, ?_, mem_hammingBall.mpr ?_⟩
    · rw [SetLike.mem_coe, ← (LinearCode.isParityCheckMatrix_def C H).mp hH,
        Matrix.mem_checkedBy_iff]; simp [Matrix.mulVec_add, hHe, zmod2_pi_add_self]
    · rw [hammingDist_zmod2_eq_hammingNorm_add, add_comm (y + e) y,
        zmod2_pi_add_cancel_left, hammingNorm]
      rwa [show (Finset.univ.filter fun i : ι ↦ e i ≠ 0) = S from by ext i; simp [e]]
end CoveringBounds

/-! ### Concrete `[Nontrivial]` witnesses and sharpness examples -/

section Witnesses

/-- **Vasil'ev witness on `Fin 3 → ZMod 2`**: doubling `repetitionCode (ZMod 2) (Fin 3)` via
`vasilievCode` and transporting to `Fin 7` gives a zeroed `1`-perfect code of size `16`. -/
theorem vasiliev_witness_fin_seven :
    ∃ C : Set (Fin 7 → ZMod 2), IsZeroedCode C ∧ IsPerfectCode C 1 ∧ Nat.card C = 16 := by
  let e : Fin 7 ≃ Option (Fin 3 ⊕ Fin 3) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Option (Fin 3 ⊕ Fin 3)) = 7)).symm
  let C₀ : Set (Fin 3 → ZMod 2) := (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2))
  let f : (Fin 3 → ZMod 2) → ZMod 2 := fun v ↦ if v = Function.const (Fin 3) 1 then 1 else 0
  refine ⟨(fun w ↦ w ∘ e) '' vasilievCode C₀ f, ?_, isPerfectCode_equiv e
    (isPerfectCode_vasilievCode isPerfectCode_repetitionCode_fin_three_zmod_two f), ?_⟩
  · refine ⟨0, (zero_mem_vasilievCode_iff C₀ f).mpr
      ⟨(repetitionCode (ZMod 2) (Fin 3)).zero_mem, by decide⟩, rfl⟩
  · have hinj : Function.Injective (fun w : Option (Fin 3 ⊕ Fin 3) → ZMod 2 ↦ w ∘ e) :=
      fun _ _ h ↦ funext fun k ↦ by simpa using congrFun h (e.symm k)
    rw [Nat.card_image_of_injective hinj _, natCard_vasilievCode,
      show Nat.card C₀ = 2 from by change Nat.card (repetitionCode (ZMod 2) (Fin 3)) = 2; simp,
      Fintype.card_fin]; decide

/-- **Fort–Hedlund equality witness on `Fin 4 → ZMod 2`**: `{1 + e_0, 1 + e_1, 1 + e_2}` has
cardinality `3` and covers all weight-`2` words at distance `1`. -/
theorem fortHedlund_witness_fin_four :
    ∃ X : Finset (Fin 4 → ZMod 2), (∀ x ∈ X, hammingNorm x = 3) ∧
      (∀ y ∈ hammingSphere (0 : Fin 4 → ZMod 2) 2, ∃ x ∈ X, hammingDist x y = 1) ∧
      X.card = (Fintype.card (Fin 4) * ((Fintype.card (Fin 4) - 1 + 1) / 2) + 2) / 3 := by
  let w : Fin 4 → (Fin 4 → ZMod 2) := fun j ↦ (1 : Fin 4 → ZMod 2) + Pi.single j 1
  let X : Finset (Fin 4 → ZMod 2) := {w 0, w 1, w 2}
  have hw_norm : ∀ j : Fin 4, hammingNorm (w j) = 3 := fun j ↦ by
    rw [hammingNorm, show (Finset.univ.filter fun k : Fin 4 ↦ w j k ≠ 0) = Finset.univ.erase j from
      by ext k; by_cases hkj : k = j <;> simp [w, hkj, zmod2_add_self],
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hX_card : X.card = 3 := by
    have h01 : w 0 ≠ w 1 := fun h ↦ by simpa [w] using congrFun h 0
    have h02 : w 0 ≠ w 2 := fun h ↦ by simpa [w] using congrFun h 0
    have h12 : w 1 ≠ w 2 := fun h ↦ by simpa [w] using congrFun h 1
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
  refine ⟨X, fun x hx ↦ ?_, fun y hy ↦ ?_, by rw [hX_card, Fintype.card_fin]⟩
  · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact hw_norm _
  have hy2 : hammingNorm y = 2 := by simpa [mem_hammingSphere] using hy
  have hzero_card : (Finset.univ.filter fun j : Fin 4 ↦ y j = 0).card = 2 := by
    have hsum' := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
      (fun j ↦ y j = 0)
    rw [Finset.card_univ, Fintype.card_fin] at hsum'
    have hne : (Finset.univ.filter fun j : Fin 4 ↦ ¬ y j = 0).card = 2 := hy2; omega
  obtain ⟨j₁, j₂, hj₁₂, hzeros⟩ := Finset.card_eq_two.mp hzero_card
  have hz0 : ∀ z : Fin 4, y z = 0 ↔ z = j₁ ∨ z = j₂ := fun z ↦ by
    simpa [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] using congrArg (z ∈ ·) hzeros
  suffices ∀ j k₀ : Fin 4, j ≠ k₀ → (∀ z : Fin 4, y z = 0 ↔ z = j ∨ z = k₀) →
      j ∈ ({0, 1, 2} : Finset (Fin 4)) → ∃ x ∈ X, hammingDist x y = 1 by
    by_cases h1 : j₁ ∈ ({0, 1, 2} : Finset (Fin 4))
    · exact this j₁ j₂ hj₁₂ hz0 h1
    · exact this j₂ j₁ hj₁₂.symm (fun z ↦ (hz0 z).trans or_comm) (by
        by_contra h2; have hj13 : j₁ = 3 := by fin_cases j₁ <;> simp_all
        have hj23 : j₂ = 3 := by fin_cases j₂ <;> simp_all
        exact hj₁₂ (hj13.trans hj23.symm))
  intro j k₀ hjk hz_jk hj012
  refine ⟨w j, by
    rcases Finset.mem_insert.mp hj012 with rfl | hj12 <;> [simp [X];
      rcases Finset.mem_insert.mp hj12 with rfl | hj2 <;> simp_all [X]], ?_⟩
  rw [hammingDist_zmod2_eq_hammingNorm_add, hammingNorm]
  have hyj : y j = 0 := (hz_jk j).mpr (Or.inl rfl)
  have hyk0 : y k₀ = 0 := (hz_jk k₀).mpr (Or.inr rfl)
  have hfilt : (Finset.univ.filter fun z : Fin 4 ↦ (w j + y) z ≠ 0) = {k₀} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Pi.add_apply]
    by_cases hzj : z = j
    · subst hzj; simp [w, hyj, zmod2_add_self, hjk]
    · by_cases hzk : z = k₀
      · subst hzk; simp [w, hyk0, hjk.symm]
      · have hyz1 : y z = 1 := zmod2_ne_zero_iff.mp fun hyz0 ↦ by
          rcases (hz_jk z).mp hyz0 with rfl | rfl <;> contradiction
        simp [w, hzj, hzk, hyz1, zmod2_add_self]
  rw [hfilt, Finset.card_singleton]

/-- **Van Wee equality witness on `Fin 2 → ZMod 2`**: `repetitionCode (ZMod 2) (Fin 2)` has
covering radius `1` and attains `2 ^ 2 = 2 * 2`. -/
theorem vanWee_witness_fin_two :
    let C : Set (Fin 2 → ZMod 2) := (repetitionCode (ZMod 2) (Fin 2) : Set (Fin 2 → ZMod 2))
    Even (Fintype.card (Fin 2)) ∧ 0 < Fintype.card (Fin 2) ∧ C.Nonempty ∧
      coveringRadius C ≤ 1 ∧ 2 ^ Fintype.card (Fin 2) = Nat.card C * Fintype.card (Fin 2) := by
  intro C; refine ⟨by simp, by simp, ⟨0, (repetitionCode (ZMod 2) (Fin 2)).zero_mem⟩, ?_, ?_⟩
  · rw [coveringRadius_le_iff ⟨0, (repetitionCode (ZMod 2) (Fin 2)).zero_mem⟩]; intro y
    by_cases h01 : y 0 = y 1
    · exact ⟨y, (mem_repetitionCode (ZMod 2) (Fin 2)).mpr ⟨y 0, funext fun i ↦ by
        fin_cases i <;> simp [h01]⟩, by simp⟩
    · refine ⟨0, (repetitionCode (ZMod 2) (Fin 2)).zero_mem, mem_hammingBall.mpr ?_⟩
      rw [hammingDist_zero_left, hammingNorm]
      have h0 : y 0 = 0 ∨ y 1 = 0 := by_contra fun hnot ↦ by
        push Not at hnot
        exact h01 (by rw [zmod2_ne_zero_iff.mp hnot.1, zmod2_ne_zero_iff.mp hnot.2])
      rcases h0 with h | h <;> exact (Finset.card_le_card (t := if h0 : y 0 = 0 then {1} else {0})
        fun i hi ↦ by fin_cases i <;> simp_all).trans (by split_ifs <;> simp)
  · have hC : Nat.card C = 2 := by
      change Nat.card (repetitionCode (ZMod 2) (Fin 2)) = 2; rw [natCard_repetitionCode]; simp
    rw [hC, Fintype.card_fin]; decide

/-- **Sharpness of even length in `vanWee_binary_one_covering_bound`**: at odd length `3`,
`binaryHammingCode 2` has covering radius `1` and cardinality `2`, violating `2 ^ 3 ≤ 2 * 3`. -/
theorem vanWee_sharpness_odd_fin_three :
    let C : Set (NonzeroBitVec 2 → ZMod 2) := (binaryHammingCode 2 : Set _)
    C.Nonempty ∧ coveringRadius C ≤ 1 ∧ Nat.card C * Fintype.card (NonzeroBitVec 2) <
      2 ^ Fintype.card (NonzeroBitVec 2) := by
  intro C
  refine ⟨⟨0, (binaryHammingCode 2).zero_mem⟩, by simp [C, coveringRadius_binaryHammingCode], ?_⟩
  have hC : Nat.card C = 2 := by
    change Nat.card (binaryHammingCode 2) = 2; rw [natCard_binaryHammingCode]; simp
  rw [hC, card_nonzeroBitVec]; decide
end Witnesses
end InformationTheory
