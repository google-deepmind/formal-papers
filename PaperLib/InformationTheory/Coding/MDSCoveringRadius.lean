module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SpherePacking

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Covering Radius Bounds and Length Bounds for Maximum Distance Separable Codes

This module develops covering-radius and block-length results for Maximum Distance Separable
(`TauCeti.IsMDS`) and Generalized Reed–Solomon (`TauCeti.grsCode`, `TauCeti.reedSolomonCode`) linear
codes over finite fields under standard Lean axioms (the general covering-radius upper bound
`coveringRadius C ≤ n - k` already holds for arbitrary linear codes via
`TauCeti.LinearCode.coveringRadius_le_card_sub_finrank`):

1. **Projective-line MDS length bound (`TauCeti.IsMDS.card_sub_finrank_add_one_le_card_field`,
   `TauCeti.IsMDS.card_le_two_mul_card_field`)**: every nontrivial `[n, k]` MDS code with `2 ≤ k`
   and `k + 2 ≤ n` over `𝔽_Q` satisfies `n - k + 1 ≤ Q`, `k + 1 ≤ Q`, and `n ≤ 2 * Q`, proved by
   shortening to a `2`-dimensional subcode and counting points on `ℙ¹(𝔽_Q)`.
2. **Low-redundancy and `2`-dimensional MDS covering-radius lower bounds**:
   - `TauCeti.IsMDS.coveringRadius_ge_card_sub_finrank_sub_one_of_sub_le_three`: for `2 ≤ k` and
     `n - k ≤ 3`, `n - k - 1 ≤ coveringRadius C` by sphere covering and `card_le_two_mul_card_field`
     (with dual `TauCeti.IsMDS.coveringRadius_dual_ge_finrank_sub_one_of_finrank_le_three`).
   - `TauCeti.IsMDS.coveringRadius_ge_card_sub_finrank_sub_one_of_finrank_eq_two`: every `[n, 2]`
     MDS code over any finite field satisfies `n - 3 ≤ coveringRadius C` by polynomial root
     counting on `ℙ¹(𝔽_Q)` (with dual `coveringRadius_dual_ge_finrank_sub_one_of_card_eq_add_two`).
3. **Exact covering radius of GRS and Reed–Solomon codes
   (`InformationTheory.coveringRadius_grsCode`, `InformationTheory.coveringRadius_reedSolomonCode`,
   `InformationTheory.coveringRadius_euclideanDual_reedSolomonCode`)**: every `[n, k]` GRS or
   Reed–Solomon code (`k ≤ n`) has covering radius `n - k`, and its Euclidean dual has covering
   radius `k`.
4. **Sharpness counterexample (`InformationTheory.exists_isMDS_finrank_one_coveringRadius_lt`)**:
   the `[5, 1, 5]_2` binary repetition code `repetitionCode (ZMod 2) (Fin 5)` is MDS of dimension
   `1` and length `5`, yet has covering radius `2 < 3 = 5 - 1 - 1`.
5. **MDS covering-radius lower-bound conjecture
   (`InformationTheory.MdsCoveringRadiusLowerBoundConjecture`)**: canonical `Prop` statement of the
   open conjecture `n - k - 1 ≤ coveringRadius C` for all nontrivial `[n, k]` MDS codes
   (`2 ≤ k`, `k + 2 ≤ n`), together with universe-polymorphic and Euclidean-dual consequences.

## Main declarations

* `TauCeti.IsMDS.card_sub_finrank_add_one_le_card_field`: redundancy bound `n - k + 1 ≤ |F|`.
* `TauCeti.IsMDS.card_le_two_mul_card_field`: classical MDS length bound `n ≤ 2 * |F|`.
* `TauCeti.IsMDS.coveringRadius_ge_card_sub_finrank_sub_one_of_sub_le_three`: `n - k - 1 ≤ ρ(C)`
  for `2 ≤ k` and `n - k ≤ 3`.
* `TauCeti.IsMDS.coveringRadius_ge_card_sub_finrank_sub_one_of_finrank_eq_two`: `n - k - 1 ≤ ρ(C)`
  for `k = 2`.
* `TauCeti.IsMDS.coveringRadius_dual_ge_finrank_sub_one_of_card_eq_add_two`,
  `TauCeti.IsMDS.coveringRadius_dual_ge_finrank_sub_one_of_finrank_le_three`: unconditional dual
  covering-radius lower bounds `k - 1 ≤ ρ(C^⊥)` when `n = k + 2` or `k ≤ 3`.
* `InformationTheory.coveringRadius_grsCode`, `InformationTheory.coveringRadius_reedSolomonCode`,
  `InformationTheory.coveringRadius_euclideanDual_reedSolomonCode`: exact covering radii of GRS,
  Reed–Solomon, and dual Reed–Solomon codes.
* `InformationTheory.exists_isMDS_finrank_one_coveringRadius_lt`: `[5, 1, 5]_2` sharpness witness.
* `InformationTheory.MdsCoveringRadiusLowerBoundConjecture`,
  `InformationTheory.MdsCoveringRadiusLowerBoundConjecture.coveringRadius_ge`,
  `InformationTheory.MdsCoveringRadiusLowerBoundConjecture.coveringRadius_dual_ge`: canonical open
  conjecture `Prop` and its universe-polymorphic/dual eliminators.

## References

* Noah Shutty, Mary Wootters, *Low-bandwidth recovery of linear functions of
  Reed-Solomon-encoded data*, arXiv:2107.11847 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Polynomial Set Submodule TauCeti

/-! ### Elementary MDS Length and Covering-Radius Bounds (Standard Lean Axioms) -/

namespace TauCeti.IsMDS

section ElementaryBounds

private lemma isMDS_euclideanDual_of_finrank_lt
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι}
    (hMDS : IsMDS C) (hlt : Module.finrank F C < Fintype.card ι) :
    IsMDS C.euclideanDual ∧
      Module.finrank F C.euclideanDual = Fintype.card ι - Module.finrank F C := by
  have htop : C ≠ ⊤ := by
    intro hCtop
    have hdim := congrArg (fun S : LinearCode F ι ↦ Module.finrank F S) hCtop
    rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hdim
    omega
  have hdual_mds : IsMDS C.euclideanDual := hMDS.euclideanDual htop
  have hdual_dim : Module.finrank F C.euclideanDual = Fintype.card ι - Module.finrank F C := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    omega
  exact ⟨hdual_mds, hdual_dim⟩

private lemma exists_subset_ncard_eq_of_le {ι : Type*} [Fintype ι] {m : ℕ}
    (hm : m ≤ Fintype.card ι) : ∃ s : Set ι, s.ncard = m := by
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by simpa)
  exact ⟨(t : Set ι), by rw [Set.ncard_coe_finset, ht]⟩

private lemma exists_pair_linIndep_of_two_le
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (h : 2 ≤ Module.finrank F V) :
    ∃ u v : V, ∀ a b : F, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  have hu0 : ∃ u : V, u ≠ 0 := by
    by_contra h0
    push Not at h0
    have : Subsingleton V := ⟨fun x y ↦ by rw [h0 x, h0 y]⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    omega
  obtain ⟨u, hu⟩ := hu0
  have hv0 : ∃ v : V, v ∉ Submodule.span F {u} := by
    by_contra hmem
    push Not at hmem
    have htop : Submodule.span F {u} = ⊤ := eq_top_iff.mpr fun x _ ↦ hmem x
    have hdim := congrArg (fun S : Submodule F V ↦ Module.finrank F S) htop
    rw [finrank_span_singleton hu, finrank_top] at hdim
    omega
  obtain ⟨v, hv⟩ := hv0
  refine ⟨u, v, fun a b hab ↦ ?_⟩
  by_cases hb : b = 0
  · subst hb
    rw [zero_smul, add_zero, smul_eq_zero] at hab
    exact ⟨hab.resolve_right hu, rfl⟩
  · exfalso
    apply hv
    rw [Submodule.mem_span_singleton]
    refine ⟨-b⁻¹ * a, ?_⟩
    have h1 : b • v = -(a • u) := eq_neg_of_add_eq_zero_right hab
    calc
      (-b⁻¹ * a) • u = b⁻¹ • -(a • u) := by rw [neg_mul, neg_smul, mul_smul, smul_neg]
      _ = b⁻¹ • (b • v) := by rw [h1]
      _ = v := inv_smul_smul₀ hb v

/-- **Redundancy bound for nontrivial MDS codes**: if `C` is an `[n, k]` MDS code over a finite
field `F` with `2 ≤ k`, then `n - k + 1 ≤ Fintype.card F` (proved under standard Lean axioms by
shortening `C` to `n - k + 2` coordinates and embedding them into `ℙ¹(F)`). -/
theorem card_sub_finrank_add_one_le_card_field
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hMDS : IsMDS C) (hk2 : 2 ≤ Module.finrank F C) :
    Fintype.card ι - Module.finrank F C + 1 ≤ Fintype.card F := by
  classical
  set k := Module.finrank F C
  set n := Fintype.card ι
  have hkn : k ≤ n := by
    simpa only [k, n, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  obtain ⟨T, hT⟩ := exists_subset_ncard_eq_of_le (ι := ι) (by omega : k - 2 ≤ n)
  let D : LinearCode F ↥Tᶜ := shorten C Tᶜ
  have hdim_sum := finrank_shorten_add_finrank_puncture_compl C Tᶜ
  rw [compl_compl] at hdim_sum
  have hpunc_le : Module.finrank F (puncture C T) ≤ k - 2 := by
    let instT : Fintype ↥T := Fintype.ofFinite ↥T
    calc
      Module.finrank F (puncture C T) ≤ Module.finrank F (↥T → F) := Submodule.finrank_le _
      _ = Fintype.card ↥T := @Module.finrank_fintype_fun_eq_card F ↥T _ _ instT
      _ = T.ncard := Set.fintypeCard_eq_ncard T
      _ = k - 2 := hT
  have hD_dim : 2 ≤ Module.finrank F D := by
    change 2 ≤ Module.finrank F (shorten C Tᶜ)
    omega
  obtain ⟨u, v, huv⟩ := exists_pair_linIndep_of_two_le hD_dim
  let x₁ : ι → F := Function.extend (Subtype.val : ↥Tᶜ → ι) u.val 0
  let x₂ : ι → F := Function.extend (Subtype.val : ↥Tᶜ → ι) v.val 0
  have hx₁_mem : x₁ ∈ C := (mem_shorten_iff_extend_mem (C := C) (s := Tᶜ)).mp u.property
  have hx₂_mem : x₂ ∈ C := (mem_shorten_iff_extend_mem (C := C) (s := Tᶜ)).mp v.property
  have hx₁_T : ∀ t ∈ T, x₁ t = 0 := fun t ht ↦
    Function.extend_apply' (f := (Subtype.val : ↥Tᶜ → ι)) u.val 0 t
      (by rintro ⟨⟨z, hz⟩, rfl⟩; exact hz ht)
  have hx₂_T : ∀ t ∈ T, x₂ t = 0 := fun t ht ↦
    Function.extend_apply' (f := (Subtype.val : ↥Tᶜ → ι)) v.val 0 t
      (by rintro ⟨⟨z, hz⟩, rfl⟩; exact hz ht)
  have hkill : ∀ (i j : ↥Tᶜ), i ≠ j → ∀ (a b : F), (a ≠ 0 ∨ b ≠ 0) →
      a * x₁ i.val + b * x₂ i.val = 0 → a * x₁ j.val + b * x₂ j.val = 0 → False := by
    intro i j hij a b hab hi0 hj0
    let w : ι → F := a • x₁ + b • x₂
    have hw_mem : w ∈ C := C.add_mem (C.smul_mem a hx₁_mem) (C.smul_mem b hx₂_mem)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have huv0 : a • u + b • v = 0 := by
        ext ⟨z, hz⟩
        have h1 : x₁ z = u.val ⟨z, hz⟩ := Subtype.val_injective.extend_apply u.val 0 ⟨z, hz⟩
        have h2 : x₂ z = v.val ⟨z, hz⟩ := Subtype.val_injective.extend_apply v.val 0 ⟨z, hz⟩
        have hwz : w z = 0 := congrFun hw0 z
        simpa [w, h1, h2] using hwz
      obtain ⟨rfl, rfl⟩ := huv a b huv0
      rcases hab with h | h <;> exact h rfl
    have hgt := (isMDS_iff_forall_ncard_support_gt hMDS.ne_bot).mp hMDS w hw_mem hw_ne
    let S : Set ι := insert i.val (insert j.val T)
    have hS_sub : Function.support w ⊆ Sᶜ := by
      intro z hz hmem
      apply hz
      rcases hmem with rfl | rfl | hzT
      · simpa [w] using hi0
      · simpa [w] using hj0
      · simp [w, hx₁_T z hzT, hx₂_T z hzT]
    have hS_card : S.ncard = k := by
      have hjT : j.val ∉ T := j.property
      have hiT : i.val ∉ insert j.val T := by
        rintro (hij' | hiT)
        · exact hij (Subtype.ext hij')
        · exact i.property hiT
      rw [Set.ncard_insert_of_notMem hiT, Set.ncard_insert_of_notMem hjT, hT]
      omega
    have hsupp_le : (Function.support w).ncard ≤ n - k := by
      have h1 := Set.ncard_le_ncard hS_sub
      have h2 := Set.ncard_add_ncard_compl S
      rw [Nat.card_eq_fintype_card, hS_card] at h2
      omega
    omega
  let φ : ↥Tᶜ → Option F := fun i ↦ if x₁ i.val = 0 then none else some (x₂ i.val / x₁ i.val)
  have hφ : Function.Injective φ := by
    intro i j hij
    by_contra hne
    by_cases hi : x₁ i.val = 0 <;> by_cases hj : x₁ j.val = 0
    · exact hkill i j hne 1 0 (Or.inl one_ne_zero) (by simp [hi]) (by simp [hj])
    · simp [φ, hi, hj] at hij
    · simp [φ, hi, hj] at hij
    · have hdiv : x₂ i.val / x₁ i.val = x₂ j.val / x₁ j.val := by simpa [φ, hi, hj] using hij
      set r := x₂ i.val / x₁ i.val
      have hir : -r * x₁ i.val + 1 * x₂ i.val = 0 := by
        have hxi : x₂ i.val = r * x₁ i.val := (div_eq_iff hi).mp rfl
        rw [hxi]; ring
      have hjr : -r * x₁ j.val + 1 * x₂ j.val = 0 := by
        have hxj : x₂ j.val = r * x₁ j.val := (div_eq_iff hj).mp hdiv.symm
        rw [hxj]; ring
      exact hkill i j hne (-r) 1 (Or.inr one_ne_zero) hir hjr
  let _ := Fintype.ofFinite ↥Tᶜ
  have hcard := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_option, Set.fintypeCard_eq_ncard] at hcard
  have hTc : (Tᶜ : Set ι).ncard = n - k + 2 := by
    have hsum := Set.ncard_add_ncard_compl T
    rw [Nat.card_eq_fintype_card, hT] at hsum
    omega
  omega

/-- **MDS block-length bound (`n ≤ 2 * |F|`)**: every nontrivial `[n, k]` MDS code over a finite
field `F` with `2 ≤ k` and `k + 2 ≤ n` satisfies `n ≤ 2 * Fintype.card F` (proved under standard
Lean axioms by applying the redundancy bound to both `C` and `C.euclideanDual`). -/
theorem card_le_two_mul_card_field
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hMDS : IsMDS C)
    (hk2 : 2 ≤ Module.finrank F C) (hnk2 : Module.finrank F C + 2 ≤ Fintype.card ι) :
    Fintype.card ι ≤ 2 * Fintype.card F := by
  have h1 : Fintype.card ι - Module.finrank F C + 1 ≤ Fintype.card F :=
    card_sub_finrank_add_one_le_card_field hMDS hk2
  obtain ⟨hdual_mds, hdual_dim⟩ := isMDS_euclideanDual_of_finrank_lt hMDS (by omega)
  have h2 : Fintype.card ι - Module.finrank F C.euclideanDual + 1 ≤ Fintype.card F :=
    card_sub_finrank_add_one_le_card_field hdual_mds (by omega)
  rw [hdual_dim] at h2
  omega

/-- **Low-redundancy covering-radius lower bound**: for any `[n, k]` MDS code `C` over a finite
field `F` with `2 ≤ k` and `n - k ≤ 3`, `n - k - 1 ≤ coveringRadius C` holds under standard Lean
axioms via sphere covering and `IsMDS.card_le_two_mul_card_field`. -/
theorem coveringRadius_ge_card_sub_finrank_sub_one_of_sub_le_three
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hMDS : IsMDS C)
    (hk2 : 2 ≤ Module.finrank F C) (hsub3 : Fintype.card ι - Module.finrank F C ≤ 3) :
    Fintype.card ι - Module.finrank F C - 1 ≤ coveringRadius (C : Set (ι → F)) := by
  classical
  set k := Module.finrank F C
  set n := Fintype.card ι
  set Q := Fintype.card F
  have hkn : k ≤ n := by
    simpa only [k, n, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  by_cases hsub1 : n - k ≤ 1
  · omega
  · have hQ_ge : n - k + 1 ≤ Q := card_sub_finrank_add_one_le_card_field hMDS hk2
    by_cases hsub2 : n - k = 2
    · have hsub_eq : n - k - 1 = 1 := by omega
      rw [hsub_eq]
      by_contra hlt
      have hcov0 : coveringRadius (C : Set (ι → F)) = 0 := by omega
      have hne : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
      have hcov_le : coveringRadius (C : Set (ι → F)) ≤ 0 := hcov0.le
      rw [coveringRadius_le_iff hne] at hcov_le
      have hC_top : C = ⊤ := by
        rw [eq_top_iff]
        intro y _
        obtain ⟨c, hc, hy⟩ := hcov_le y
        rw [mem_hammingBall, Nat.le_zero, hammingDist_eq_zero] at hy
        rw [← hy]
        exact hc
      have hdim := congrArg (fun S : LinearCode F ι ↦ Module.finrank F S) hC_top
      rw [finrank_top, Module.finrank_fintype_fun_eq_card] at hdim
      omega
    · have hsub3_eq : n - k = 3 := by omega
      rw [show n - k - 1 = 2 by omega]
      by_contra hlt
      have hcov1 : coveringRadius (C : Set (ι → F)) ≤ 1 := by omega
      have hne : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
      have hcov := pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le hne hcov1
      have hC_card : Nat.card (C : Set (ι → F)) = Q ^ k := by
        rw [SetLike.coe_sort_coe, Module.natCard_eq_pow_finrank (K := F) (V := C),
          Nat.card_eq_fintype_card]
      have hV1 : hammingBallVolume Q n 1 = 1 + n * (Q - 1) := by
        rw [hammingBallVolume_succ, hammingBallVolume_zero_right, hammingSphereVolume_def,
          Nat.choose_one_right, pow_one]
      have hn_eq : n = k + 3 := by omega
      change Q ^ n ≤ Nat.card (C : Set (ι → F)) * hammingBallVolume Q n 1 at hcov
      rw [hC_card, hV1, hn_eq, pow_add] at hcov
      have hQk_pos : 0 < Q ^ k := pow_pos Fintype.card_pos k
      have hQ3 : Q ^ 3 ≤ 1 + (k + 3) * (Q - 1) := Nat.le_of_mul_le_mul_left hcov hQk_pos
      have hn2Q : n ≤ 2 * Q := card_le_two_mul_card_field hMDS hk2 (by omega)
      have hk_le : k + 3 ≤ 2 * Q := by omega
      have hQ4 : 4 ≤ Q := by omega
      have hmul_le : (k + 3) * (Q - 1) ≤ (2 * Q) * (Q - 1) :=
        Nat.mul_le_mul_right (Q - 1) hk_le
      zify [show 1 ≤ Q by omega] at hQ3 hmul_le hQ4
      have hpoly : (Q : ℤ) ^ 3 - (1 + 2 * Q * (Q - 1)) =
          ((Q : ℤ) - 4) * ((Q : ℤ) ^ 2 + 2 * Q + 10) + 39 := by ring
      have hnonneg : 0 ≤ ((Q : ℤ) - 4) * ((Q : ℤ) ^ 2 + 2 * Q + 10) :=
        mul_nonneg (by omega) (by positivity)
      omega

/-- **Covering-radius lower bound for `2`-dimensional MDS codes**: every `[n, 2]` MDS code `C`
over a finite field `F` satisfies `n - 3 ≤ coveringRadius C` under standard Lean axioms, proved by
exhibiting a word agreeing with every codeword on at most three coordinates (`2` roots of a
quadratic polynomial away from at most one infinite coordinate). -/
theorem coveringRadius_ge_card_sub_finrank_sub_one_of_finrank_eq_two
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hMDS : IsMDS C) (hk2 : Module.finrank F C = 2) :
    Fintype.card ι - Module.finrank F C - 1 ≤ coveringRadius (C : Set (ι → F)) := by
  classical
  rw [hk2]
  by_cases hn3 : Fintype.card ι ≤ 3
  · omega
  · obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
    have hcols : ∀ s : Set ι, s.ncard = Module.finrank F C → LinearIndepOn F G.col s :=
      (isMDS_iff_forall_isGeneratorMatrix_linearIndepOn_col hMDS.ne_bot).mp hMDS
        (Fin (Module.finrank F C)) G hG hli
    let r₀ : Fin (Module.finrank F C) := ⟨0, by omega⟩
    let r₁ : Fin (Module.finrank F C) := ⟨1, by omega⟩
    have hr_ne : r₀ ≠ r₁ := by simp [r₀, r₁, Fin.ext_iff]
    have hr_univ : ∀ r : Fin (Module.finrank F C), r = r₀ ∨ r = r₁ := by
      intro r
      have hr2 : r.val < 2 := hk2 ▸ r.isLt
      omega
    have hcol_ne_zero : ∀ j : ι, G r₀ j ≠ 0 ∨ G r₁ j ≠ 0 := by
      intro j
      have _ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨i, hij⟩ := exists_ne j
      have hnc : ({j, i} : Set ι).ncard = Module.finrank F C := by
        rw [Set.ncard_pair hij.symm, hk2]
      have hj0 : G.col j ≠ 0 := (hcols {j, i} hnc).ne_zero (Set.mem_insert j _)
      by_contra hboth
      push Not at hboth
      apply hj0
      ext r
      rcases hr_univ r with rfl | rfl <;> simp [hboth]
    have hzero_unique : ∀ i j : ι, G r₀ i = 0 → G r₀ j = 0 → i = j := by
      intro i j hi hj
      by_contra hij
      have hnc : ({i, j} : Set ι).ncard = Module.finrank F C := by
        rw [Set.ncard_pair hij, hk2]
      have hli2 := hcols {i, j} hnc
      have hri1 : G r₁ i ≠ 0 := by
        rcases hcol_ne_zero i with h | h
        · exact absurd hi h
        · exact h
      let g : ι → F := fun x ↦ if x = i then G r₁ j else if x = j then -G r₁ i else 0
      have hsum : ∑ x ∈ ({i, j} : Finset ι), g x • G.col x = 0 := by
        rw [Finset.sum_pair hij]
        ext r
        rcases hr_univ r with rfl | rfl
        · simp [g, Ne.symm hij, hi, hj]
        · simp [g, Ne.symm hij]; ring
      have h0 := (linearIndepOn_iff'.mp hli2) {i, j} g (by simp) hsum j (by simp)
      simp only [g, Ne.symm hij, ↓reduceIte, neg_eq_zero] at h0
      exact hri1 h0
    have hslope_inj : Set.InjOn (fun j : ι ↦ G r₁ j / G r₀ j) {j : ι | G r₀ j ≠ 0} := by
      intro i hi j hj heq
      by_contra hij
      have hi0 : G r₀ i ≠ 0 := hi
      have hj0 : G r₀ j ≠ 0 := hj
      have hnc : ({i, j} : Set ι).ncard = Module.finrank F C := by
        rw [Set.ncard_pair hij, hk2]
      have hli2 := hcols {i, j} hnc
      let g : ι → F := fun x ↦ if x = i then G r₀ j else if x = j then -G r₀ i else 0
      have hsum : ∑ x ∈ ({i, j} : Finset ι), g x • G.col x = 0 := by
        rw [Finset.sum_pair hij]
        ext r
        rcases hr_univ r with rfl | rfl
        · simp [g, Ne.symm hij]; ring
        · simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
            g]
          simp only [↓reduceIte, Ne.symm hij]
          have heqi : G r₁ i = (G r₁ j / G r₀ j) * G r₀ i := by
            have heq' : G r₁ i / G r₀ i = G r₁ j / G r₀ j := heq
            rw [← heq', div_mul_cancel₀ _ hi0]
          have heqj : G r₁ j = (G r₁ j / G r₀ j) * G r₀ j := (div_mul_cancel₀ _ hj0).symm
          rw [heqi, heqj]; field_simp [hj0]; ring
      have hgj := (linearIndepOn_iff'.mp hli2) {i, j} g (by simp) hsum j (by simp)
      simp only [g, Ne.symm hij, ↓reduceIte, neg_eq_zero] at hgj
      exact hi0 hgj
    let y : ι → F := fun j ↦ if G r₀ j = 0 then 0 else G r₀ j * (G r₁ j / G r₀ j) ^ 2
    have hdist_le : ∀ c ∈ C, Fintype.card ι - 3 ≤ hammingDist y c := by
      intro c hc
      rw [LinearCode.isGeneratorMatrix_def] at hG
      rw [← hG, Matrix.mem_generatedBy_iff] at hc
      obtain ⟨a, rfl⟩ := hc
      let P : F[X] := X ^ 2 - Polynomial.C (a r₁) * X - Polynomial.C (a r₀)
      have hP_ne : P ≠ 0 := by
        intro hP
        have hcoeff := congrArg (fun p : F[X] ↦ p.coeff 2) hP
        simp [P] at hcoeff
      have hP_deg : P.natDegree ≤ 2 := by
        have h1 : (X ^ 2 - Polynomial.C (a r₁) * X : F[X]).natDegree ≤ 2 :=
          (natDegree_sub_le _ _).trans
            (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
        exact (natDegree_sub_le _ _).trans (max_le h1 (by simp))
      let Z : Finset ι := Finset.univ.filter fun j ↦ Matrix.vecMul a G j = y j
      let Z₀ : Finset ι := Z.filter fun j ↦ G r₀ j = 0
      let Z₁ : Finset ι := Z.filter fun j ↦ G r₀ j ≠ 0
      have hZ_part : Z.card = Z₀.card + Z₁.card :=
        (Finset.card_filter_add_card_filter_not (fun j ↦ G r₀ j = 0) (s := Z)).symm
      have hZ₀_le : Z₀.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        exact hzero_unique i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have hZ₁_le : Z₁.card ≤ 2 := by
        have himg : Z₁.image (fun j : ι ↦ G r₁ j / G r₀ j) ⊆ P.roots.toFinset := by
          intro t ht
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
          have hj_eq : Matrix.vecMul a G j = y j :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          have hj0 : G r₀ j ≠ 0 := (Finset.mem_filter.mp hj).2
          have hj_sum : Matrix.vecMul a G j = a r₀ * G r₀ j + a r₁ * G r₁ j := by
            rw [Matrix.vecMul_apply, dotProduct, Finset.sum_eq_add r₀ r₁ hr_ne
              (fun r _ hr ↦ by
                exfalso
                rcases hr_univ r with rfl | rfl
                · exact hr.1 rfl
                · exact hr.2 rfl)
              (by simp) (by simp)]
            simp only [Matrix.col_apply]
          have hP_root : P.eval (G r₁ j / G r₀ j) = 0 := by
            have hmul : G r₀ j * P.eval (G r₁ j / G r₀ j) = 0 := by
              have hval : y j = G r₀ j * (G r₁ j / G r₀ j) ^ 2 := by simp [y, hj0]
              have hdiv : G r₀ j * (G r₁ j / G r₀ j) = G r₁ j := mul_div_cancel₀ _ hj0
              calc
                G r₀ j * P.eval (G r₁ j / G r₀ j)
                    = G r₀ j * (G r₁ j / G r₀ j) ^ 2 - a r₁ * (G r₀ j * (G r₁ j / G r₀ j)) -
                        a r₀ * G r₀ j := by simp [P]; ring
                _ = y j - (a r₀ * G r₀ j + a r₁ * G r₁ j) := by rw [hval, hdiv]; ring
                _ = y j - Matrix.vecMul a G j := by rw [hj_sum]
                _ = 0 := by rw [hj_eq, sub_self]
            exact (mul_eq_zero.mp hmul).resolve_left hj0
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
          exact hP_root
        have hinj : Set.InjOn (fun j : ι ↦ G r₁ j / G r₀ j) (Z₁ : Set ι) :=
          hslope_inj.mono fun j hj ↦ (Finset.mem_filter.mp hj).2
        calc
          Z₁.card = (Z₁.image (fun j : ι ↦ G r₁ j / G r₀ j)).card :=
            (Finset.card_image_of_injOn hinj).symm
          _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
          _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ ≤ 2 := hP_deg
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ι)) (fun j : ι ↦ Matrix.vecMul a G j = y j)
      rw [Finset.card_univ] at hpart
      have hdist_eq : hammingDist y (Matrix.vecMul a G) =
          (Finset.univ.filter fun j : ι ↦ ¬ Matrix.vecMul a G j = y j).card := by
        rw [hammingDist]
        congr 1
        ext j
        simp [eq_comm]
      rw [← hdist_eq] at hpart
      change Z.card + hammingDist y (Matrix.vecMul a G) = Fintype.card ι at hpart
      omega
    have hne : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
    by_contra hlt
    have hle : coveringRadius (C : Set (ι → F)) ≤ Fintype.card ι - 4 := by omega
    obtain ⟨c, hc, hy⟩ := (coveringRadius_le_iff hne).mp hle y
    rw [mem_hammingBall, hammingDist_comm] at hy
    have h3 := hdist_le c hc
    omega

/-- **Dual covering-radius lower bound for codimension-`2` MDS codes**: if `C` is an `[n, k]` MDS
code over a finite field `F` with `n = k + 2`, then `k - 1 ≤ coveringRadius C.euclideanDual` under
standard Lean axioms. -/
theorem coveringRadius_dual_ge_finrank_sub_one_of_card_eq_add_two
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hMDS : IsMDS C) (hn : Fintype.card ι = Module.finrank F C + 2) :
    Module.finrank F C - 1 ≤ coveringRadius (C.euclideanDual : Set (ι → F)) := by
  obtain ⟨hdual_mds, hdual_dim⟩ := isMDS_euclideanDual_of_finrank_lt hMDS (by omega)
  have hcr := coveringRadius_ge_card_sub_finrank_sub_one_of_finrank_eq_two hdual_mds (by omega)
  omega

/-- **Dual covering-radius lower bound for low-dimension MDS codes**: if `C` is an `[n, k]` MDS
code over a finite field `F` with `k ≤ 3` and `k + 2 ≤ n`, then
`k - 1 ≤ coveringRadius C.euclideanDual` under standard Lean axioms. -/
theorem coveringRadius_dual_ge_finrank_sub_one_of_finrank_le_three
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hMDS : IsMDS C)
    (hk3 : Module.finrank F C ≤ 3) (hnk2 : Module.finrank F C + 2 ≤ Fintype.card ι) :
    Module.finrank F C - 1 ≤ coveringRadius (C.euclideanDual : Set (ι → F)) := by
  obtain ⟨hdual_mds, hdual_dim⟩ := isMDS_euclideanDual_of_finrank_lt hMDS (by omega)
  have hcr := coveringRadius_ge_card_sub_finrank_sub_one_of_sub_le_three
    hdual_mds (by omega) (by omega)
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  omega

end ElementaryBounds

end TauCeti.IsMDS

/-! ### Exact Covering Radius of GRS / Reed–Solomon Codes, Sharpness, and Open Conjecture -/

namespace InformationTheory

section ReedSolomonCoveringRadius

/-- **Exact covering radius of Generalized Reed–Solomon codes**: for any injective evaluation locus
`α : ι → F`, unit column multipliers `v : ι → Fˣ`, and `k ≤ Fintype.card ι`, the GRS code
`grsCode α v k` has covering radius `Fintype.card ι - k`. -/
theorem coveringRadius_grsCode
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    coveringRadius (grsCode α v k : Set (ι → F)) = Fintype.card ι - k := by
  classical
  have hub : coveringRadius (grsCode α v k : Set (ι → F)) ≤ Fintype.card ι - k := by
    calc
      coveringRadius (grsCode α v k : Set (ι → F))
          ≤ Fintype.card ι - Module.finrank F (grsCode α v k) :=
        LinearCode.coveringRadius_le_card_sub_finrank (grsCode α v k)
      _ = Fintype.card ι - k := by rw [finrank_grsCode hα v hk]
  refine le_antisymm hub ?_
  by_cases hkn : k = Fintype.card ι
  · subst hkn; simp
  · have hlt : k < Fintype.card ι := by omega
    let y : ι → F := fun i ↦ (v i : F) * α i ^ k
    have hdist_ge : ∀ c ∈ grsCode α v k, Fintype.card ι - k ≤ hammingDist y c := by
      intro c hc
      obtain ⟨f, hf, hfc⟩ := mem_grsCode.mp hc
      rw [Polynomial.mem_degreeLT] at hf
      let g : F[X] := X ^ k - f
      have hg_deg_lt : f.degree < (X ^ k : F[X]).degree := by
        simpa [Polynomial.degree_X_pow] using hf
      have hg_deg : g.degree = (k : WithBot ℕ) := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hg_deg_lt, Polynomial.degree_X_pow]
      have hg_ne : g ≠ 0 := by
        intro hg0
        rw [hg0, Polynomial.degree_zero] at hg_deg
        exact absurd hg_deg.symm (by simp)
      have hg_natDeg : g.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some hg_deg
      let Z : Finset ι := Finset.univ.filter fun i ↦ c i = y i
      have hZ_img : Z.image α ⊆ g.roots.toFinset := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        have hic : c i = y i := (Finset.mem_filter.mp hi).2
        have hmul : (v i : F) * g.eval (α i) = 0 := by
          simp only [g, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, mul_sub]
          rw [hfc i, hic]
          simp [y]
        have hroot : g.eval (α i) = 0 := ((Units.mul_right_eq_zero (v i)).mp hmul)
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def]
        exact hroot
      have hZ_card : Z.card ≤ k := by
        calc
          Z.card = (Z.image α).card := (Finset.card_image_of_injective Z hα).symm
          _ ≤ g.roots.toFinset.card := Finset.card_le_card hZ_img
          _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
          _ ≤ g.natDegree := Polynomial.card_roots' g
          _ = k := hg_natDeg
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ι)) (fun i : ι ↦ c i = y i)
      rw [Finset.card_univ] at hpart
      have hdist_eq : hammingDist y c = (Finset.univ.filter fun i : ι ↦ ¬ c i = y i).card := by
        rw [hammingDist]
        congr 1
        ext i
        simp [eq_comm]
      rw [← hdist_eq] at hpart
      change Z.card + hammingDist y c = Fintype.card ι at hpart
      omega
    have hne : (grsCode α v k : Set (ι → F)).Nonempty := ⟨0, (grsCode α v k).zero_mem⟩
    by_contra hlt_cr
    have hle : coveringRadius (grsCode α v k : Set (ι → F)) ≤ Fintype.card ι - k - 1 := by omega
    obtain ⟨c, hc, hy⟩ := (coveringRadius_le_iff hne).mp hle y
    rw [mem_hammingBall, hammingDist_comm] at hy
    have hk_ge := hdist_ge c hc
    omega

/-- **Exact covering radius of Reed–Solomon codes**: for any injective `α : ι → F` and
`k ≤ Fintype.card ι`, `coveringRadius (reedSolomonCode α k) = Fintype.card ι - k`. -/
theorem coveringRadius_reedSolomonCode
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    coveringRadius (reedSolomonCode α k : Set (ι → F)) = Fintype.card ι - k := by
  rw [reedSolomonCode_def, coveringRadius_grsCode hα 1 hk]

/-- **Exact covering radius of dual Reed–Solomon codes**: for any injective `α : ι → F` and
`k ≤ Fintype.card ι`, `coveringRadius (reedSolomonCode α k).euclideanDual = k`. -/
theorem coveringRadius_euclideanDual_reedSolomonCode
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    coveringRadius ((reedSolomonCode α k).euclideanDual : Set (ι → F)) = k := by
  rw [euclideanDual_reedSolomonCode hα hk, coveringRadius_grsCode hα _ (Nat.sub_le _ _)]
  omega

end ReedSolomonCoveringRadius

section SharpnessWitness

private lemma zmod2_hammingDist_add_eq (y : Fin 5 → ZMod 2) :
    hammingDist y (Function.const (Fin 5) 0) + hammingDist y (Function.const (Fin 5) 1) = 5 := by
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [hammingDist, Finset.card_filter, hammingDist, Finset.card_filter,
    ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin 5,
      (if y i ≠ Function.const (Fin 5) 0 i then 1 else 0) +
        (if y i ≠ Function.const (Fin 5) 1 i then 1 else 0) = 1 := by
    intro i
    rcases h01 (y i) with h | h <;> simp [h]
  simp_rw [hterm]
  simp

/-- **Hypothesis-sharpness witness (`[5, 1, 5]_2` binary repetition code)**: the `5`-bit binary
repetition code over `ZMod 2` is MDS with `Module.finrank (ZMod 2) C = 1` and `1 + 2 ≤ 5`, yet
has covering radius `2 < 3 = 5 - 1 - 1`, proving under standard Lean axioms that the
nontriviality assumption `2 ≤ Module.finrank F C` cannot be dropped. -/
theorem exists_isMDS_finrank_one_coveringRadius_lt :
    ∃ C : LinearCode (ZMod 2) (Fin 5),
      IsMDS C ∧ Module.finrank (ZMod 2) C + 2 ≤ Fintype.card (Fin 5) ∧
        coveringRadius (C : Set (Fin 5 → ZMod 2)) <
          Fintype.card (Fin 5) - Module.finrank (ZMod 2) C - 1 := by
  let C : LinearCode (ZMod 2) (Fin 5) := repetitionCode (ZMod 2) (Fin 5)
  have hMDS : IsMDS C := isMDS_repetitionCode (F := ZMod 2) (ι := Fin 5)
  have hdim : Module.finrank (ZMod 2) C = 1 := finrank_repetitionCode (F := ZMod 2) (ι := Fin 5)
  have hcov : coveringRadius (C : Set (Fin 5 → ZMod 2)) ≤ 2 := by
    have hne : (C : Set (Fin 5 → ZMod 2)).Nonempty := ⟨0, C.zero_mem⟩
    rw [coveringRadius_le_iff hne]
    intro y
    let c₀ : Fin 5 → ZMod 2 := Function.const (Fin 5) 0
    let c₁ : Fin 5 → ZMod 2 := Function.const (Fin 5) 1
    have hc₀ : c₀ ∈ C := (mem_repetitionCode (ZMod 2) (Fin 5)).mpr ⟨0, rfl⟩
    have hc₁ : c₁ ∈ C := (mem_repetitionCode (ZMod 2) (Fin 5)).mpr ⟨1, rfl⟩
    have hsum := zmod2_hammingDist_add_eq y
    change hammingDist y c₀ + hammingDist y c₁ = 5 at hsum
    by_cases h0 : hammingDist y c₀ ≤ 2
    · exact ⟨c₀, hc₀, mem_hammingBall.mpr (by rw [hammingDist_comm]; exact h0)⟩
    · exact ⟨c₁, hc₁, mem_hammingBall.mpr (by rw [hammingDist_comm]; omega)⟩
  refine ⟨C, hMDS, ?_, ?_⟩
  · simp [hdim]
  · simp only [Fintype.card_fin, hdim]
    omega

end SharpnessWitness

section OpenConjecture

/-- **MDS covering-radius lower-bound conjecture** (cf. Gabidulin 1985; Brualdi, Pless, and
Wilson, *IEEE Trans. Inform. Theory* 35(1):99–109, 1989; Cohen, Honkala, Litsyn, and Lobstein,
*Covering Codes*, 1997, Section 10.3; Bartoli, Giulietti, and Platoni, *IEEE Trans. Inform.
Theory* 61(2):801–811, 2015): every nontrivial `[n, k]` Maximum Distance Separable linear code
`C` over a finite field `F` satisfying `2 ≤ k` and `k + 2 ≤ n` has covering radius at least
`n - k - 1`. -/
@[expose] def MdsCoveringRadiusLowerBoundConjecture : Prop :=
  ∀ {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι}, IsMDS C → 2 ≤ Module.finrank F C →
    Module.finrank F C + 2 ≤ Fintype.card ι →
    Fintype.card ι - Module.finrank F C - 1 ≤ coveringRadius (C : Set (ι → F))

/-- Definitional expansion of `InformationTheory.MdsCoveringRadiusLowerBoundConjecture`. -/
theorem mdsCoveringRadiusLowerBoundConjecture_def :
    MdsCoveringRadiusLowerBoundConjecture =
      ∀ {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
        {C : LinearCode F ι}, IsMDS C → 2 ≤ Module.finrank F C →
        Module.finrank F C + 2 ≤ Fintype.card ι →
        Fintype.card ι - Module.finrank F C - 1 ≤ coveringRadius (C : Set (ι → F)) := rfl

/-- Equivalence characterization of `InformationTheory.MdsCoveringRadiusLowerBoundConjecture`. -/
@[simp, grind =]
theorem mdsCoveringRadiusLowerBoundConjecture_iff :
    MdsCoveringRadiusLowerBoundConjecture ↔
      ∀ {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
        {C : LinearCode F ι}, IsMDS C → 2 ≤ Module.finrank F C →
        Module.finrank F C + 2 ≤ Fintype.card ι →
        Fintype.card ι - Module.finrank F C - 1 ≤ coveringRadius (C : Set (ι → F)) := Iff.rfl

private def transportLinearCode {F G ι κ : Type*} [Field F] [Field G]
    (eF : F ≃+* G) (eι : ι ≃ κ) (C : LinearCode F ι) : LinearCode G κ where
  carrier := {y : κ → G | (fun i ↦ eF.symm (y (eι i))) ∈ C}
  zero_mem' := by
    change (fun _ : ι ↦ eF.symm (0 : G)) ∈ C
    have h0 : (fun _ : ι ↦ eF.symm (0 : G)) = 0 := by ext; simp
    rw [h0]
    exact C.zero_mem
  add_mem' {x y} hx hy := by
    change (fun i ↦ eF.symm (x (eι i) + y (eι i))) ∈ C
    change (fun i ↦ eF.symm (x (eι i))) ∈ C at hx
    change (fun i ↦ eF.symm (y (eι i))) ∈ C at hy
    have hadd : (fun i ↦ eF.symm (x (eι i) + y (eι i))) =
        (fun i ↦ eF.symm (x (eι i))) + (fun i ↦ eF.symm (y (eι i))) := by
      ext i; simp
    rw [hadd]
    exact C.add_mem hx hy
  smul_mem' a y hy := by
    change (fun i ↦ eF.symm ((a • y) (eι i))) ∈ C
    change (fun i ↦ eF.symm (y (eι i))) ∈ C at hy
    have hsmul : (fun i ↦ eF.symm ((a • y) (eι i))) =
        eF.symm a • (fun i ↦ eF.symm (y (eι i))) := by
      ext i; simp [map_mul]
    rw [hsmul]
    exact C.smul_mem (eF.symm a) hy

private lemma hammingDist_transport {F G ι κ : Type*} [Field F] [Field G]
    [DecidableEq F] [DecidableEq G] [Fintype ι] [Fintype κ]
    (eF : F ≃+* G) (eι : ι ≃ κ) (x y : ι → F) :
    hammingDist (fun k ↦ eF (x (eι.symm k))) (fun k ↦ eF (y (eι.symm k))) = hammingDist x y := by
  classical
  rw [hammingDist, hammingDist]
  refine Finset.card_bij (fun k _ ↦ eι.symm k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact fun h ↦ hk (congrArg eF h)
  · intro k₁ _ k₂ _ h
    exact eι.symm.injective h
  · intro i hi
    refine ⟨eι i, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa using fun h ↦ hi (eF.injective h)

/-- Universe-polymorphic elimination of `MdsCoveringRadiusLowerBoundConjecture`: assuming the
conjecture on `Type`, the bound `n - k - 1 ≤ coveringRadius C` holds for finite MDS codes in
arbitrary universes. -/
theorem MdsCoveringRadiusLowerBoundConjecture.coveringRadius_ge
    (hConj : MdsCoveringRadiusLowerBoundConjecture)
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hMDS : IsMDS C)
    (hk2 : 2 ≤ Module.finrank F C) (hnk2 : Module.finrank F C + 2 ≤ Fintype.card ι) :
    Fintype.card ι - Module.finrank F C - 1 ≤ coveringRadius (C : Set (ι → F)) := by
  classical
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨d, hp, hcard⟩ := FiniteField.card F p
  have hd0 : d.val ≠ 0 := d.ne_zero
  have _ : Fact p.Prime := ⟨hp⟩
  let G := GaloisField p d.val
  let _ : Fintype G := Fintype.ofFinite G
  have hgal : Fintype.card G = p ^ d.val := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p d.val hd0
  let eF : F ≃+* G := FiniteField.ringEquivOfCardEq (hcard.trans hgal.symm)
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let C' : LinearCode G (Fin (Fintype.card ι)) := transportLinearCode eF eι C
  let fw : (ι → F) ≃ (Fin (Fintype.card ι) → G) :=
    { toFun := fun x k ↦ eF (x (eι.symm k))
      invFun := fun y i ↦ eF.symm (y (eι i))
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext k; simp }
  have hmem_iff : ∀ y : Fin (Fintype.card ι) → G, y ∈ C' ↔ fw.symm y ∈ C := fun _ ↦ Iff.rfl
  have hfw_mem : ∀ x : ι → F, fw x ∈ C' ↔ x ∈ C := fun x ↦ by
    rw [hmem_iff, fw.symm_apply_apply]
  have hC'_ne : C' ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMDS.ne_bot
    intro hbot
    have hmem : fw x ∈ C' := (hfw_mem x).mpr hx
    rw [hbot, Submodule.mem_bot] at hmem
    apply hx0
    ext i
    have h0 := congrFun hmem (eι i)
    simp only [fw, Equiv.coe_fn_mk, eι.symm_apply_apply, Pi.zero_apply] at h0
    exact eF.injective (by simpa using h0)
  have hdim_eq : Module.finrank G C' = Module.finrank F C := by
    let fc : C ≃ C' :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨fw x, (hfw_mem x).mpr hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨fw.symm y, (hmem_iff y).mp hy⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (fw.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (fw.apply_symm_apply y) }
    have hnat : Nat.card C = Nat.card C' := Nat.card_congr fc
    have hcardF : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
    have hcardG : Nat.card G = Fintype.card F :=
      (GaloisField.card p d.val hd0).trans hcard.symm
    rw [Module.natCard_eq_pow_finrank (K := F) (V := C),
      Module.natCard_eq_pow_finrank (K := G) (V := C'), hcardF, hcardG] at hnat
    exact (Nat.pow_right_injective Fintype.one_lt_card hnat).symm
  have hdist_eq :
      (C' : Set (Fin (Fintype.card ι) → G)).hammingMinDist =
        (C : Set (ι → F)).hammingMinDist := by
    have hC_ne_add : C.toAddSubgroup ≠ ⊥ :=
      fun h ↦ hMDS.ne_bot (Submodule.toAddSubgroup_injective h)
    have hC'_ne_add : C'.toAddSubgroup ≠ ⊥ :=
      fun h ↦ hC'_ne (Submodule.toAddSubgroup_injective h)
    have hzero : (fun k ↦ eF ((0 : ι → F) (eι.symm k))) = 0 := by ext; simp
    apply le_antisymm
    · obtain ⟨x, hx, hx0, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC_ne_add
      have hfx0 : fw x ≠ 0 := fun h ↦ hx0 (by
        ext i
        have hi := congrFun h (eι i)
        simp only [fw, Equiv.coe_fn_mk, eι.symm_apply_apply, Pi.zero_apply] at hi
        exact eF.injective (by simpa using hi))
      have hle := Set.hammingMinDist_le_hammingNorm C'.zero_mem ((hfw_mem x).mpr hx) hfx0
      have hwt_eq : hammingNorm (fw x) = hammingNorm x := by
        rw [← hammingDist_zero_right (fw x), ← hammingDist_zero_right x]
        have hhd := hammingDist_transport eF eι x 0
        rw [hzero] at hhd
        exact hhd
      simpa only [Submodule.coe_toAddSubgroup, hwt, hwt_eq] using hle
    · obtain ⟨y, hy, hy0, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC'_ne_add
      have hsy0 : fw.symm y ≠ 0 := fun h ↦ hy0 (by
        ext k
        have hk := congrFun h (eι.symm k)
        simp only [fw, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply, Pi.zero_apply] at hk
        exact eF.symm.injective (by simpa using hk))
      have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem ((hmem_iff y).mp hy) hsy0
      have hwt_eq : hammingNorm y = hammingNorm (fw.symm y) := by
        rw [← hammingDist_zero_right y, ← hammingDist_zero_right (fw.symm y)]
        have hhd := hammingDist_transport eF eι (fw.symm y) 0
        have hfw_id : (fun k ↦ eF (fw.symm y (eι.symm k))) = y := by
          ext k; simp [fw]
        rw [hfw_id, hzero] at hhd
        exact hhd
      simpa only [Submodule.coe_toAddSubgroup, hwt, ← hwt_eq] using hle
  have hMDS' : IsMDS C' := by
    rw [isMDS_iff_of_ne_bot hC'_ne, hdim_eq, hdist_eq, Fintype.card_fin]
    exact hMDS.finrank_add_hammingMinDist
  have hcr_conj := hConj hMDS' (by omega) (by rw [Fintype.card_fin, hdim_eq]; exact hnk2)
  rw [Fintype.card_fin, hdim_eq] at hcr_conj
  have hcr_eq : coveringRadius (C' : Set (Fin (Fintype.card ι) → G)) =
      coveringRadius (C : Set (ι → F)) := by
    have hne : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
    have hne' : (C' : Set (Fin (Fintype.card ι) → G)).Nonempty := ⟨0, C'.zero_mem⟩
    apply le_antisymm
    · rw [coveringRadius_le_iff hne']
      intro y
      obtain ⟨c, hc, hcy⟩ :=
        (coveringRadius_le_iff hne).mp (le_refl (coveringRadius (C : Set (ι → F)))) (fw.symm y)
      refine ⟨fw c, (hfw_mem c).mpr hc, mem_hammingBall.mpr ?_⟩
      have hhd := hammingDist_transport eF eι c (fw.symm y)
      change hammingDist (fw c) (fw (fw.symm y)) = hammingDist c (fw.symm y) at hhd
      rw [fw.apply_symm_apply] at hhd
      rw [hhd]
      exact mem_hammingBall.mp hcy
    · rw [coveringRadius_le_iff hne]
      intro x
      obtain ⟨c', hc', hcx⟩ :=
        (coveringRadius_le_iff hne').mp
          (le_refl (coveringRadius (C' : Set (Fin (Fintype.card ι) → G)))) (fw x)
      refine ⟨fw.symm c', (hmem_iff c').mp hc', mem_hammingBall.mpr ?_⟩
      have hhd := hammingDist_transport eF eι (fw.symm c') x
      change hammingDist (fw (fw.symm c')) (fw x) = hammingDist (fw.symm c') x at hhd
      rw [fw.apply_symm_apply] at hhd
      rw [← hhd]
      exact mem_hammingBall.mp hcx
  rwa [← hcr_eq]

/-- **Conditional dual MDS covering-radius lower bound**: assuming
`MdsCoveringRadiusLowerBoundConjecture`, every `[n, k]` MDS code `C` over a finite field `F`
with `k + 2 ≤ n` satisfies `k - 1 ≤ coveringRadius C.euclideanDual`. -/
theorem MdsCoveringRadiusLowerBoundConjecture.coveringRadius_dual_ge
    (hConj : MdsCoveringRadiusLowerBoundConjecture)
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hMDS : IsMDS C) (hnk2 : Module.finrank F C + 2 ≤ Fintype.card ι) :
    Module.finrank F C - 1 ≤ coveringRadius (C.euclideanDual : Set (ι → F)) := by
  by_cases hk2 : 2 ≤ Module.finrank F C
  · obtain ⟨hdual_mds, hdual_dim⟩ := IsMDS.isMDS_euclideanDual_of_finrank_lt hMDS (by omega)
    have hcr := hConj.coveringRadius_ge hdual_mds (by omega) (by omega)
    rw [hdual_dim] at hcr
    have hle : Module.finrank F C ≤ Fintype.card ι := by
      simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
    omega
  · have hk_sub : Module.finrank F C - 1 = 0 := by omega
    rw [hk_sub]
    exact Nat.zero_le _

end OpenConjecture

end InformationTheory
