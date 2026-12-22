module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Lev's Rectification Theorem and Simultaneous Unique-Sum Subset Choice

This module establishes Lev's rectification theorem for small subsets of finite abelian groups,
together with the signed-edge-matrix determinant bound that powers it and Bedert's simultaneous
unique-sum subset choice lemma:

1. **Signed-edge-vector determinant bounds (`Matrix.IsSignedEdgeVec`,
   `Matrix.abs_det_le_one_of_isSignedEdgeVec`,
   `Matrix.abs_det_le_two_pow_of_add_isSignedEdgeVec`)**: an integer vector is a signed edge vector
   if it is `0`, `±e_p`, or `e_p - e_q`. Any square integer matrix whose rows are signed edge
   vectors has `|det B| ≤ 1`, and by multilinearity any square integer matrix whose rows are sums
   of two signed edge vectors has `|det A| ≤ 2 ^ m`.
2. **Lev's rectification theorem (`Finset.exists_isAddFreimanIso_int_of_two_pow_le_minFac`,
   `Finset.exists_isAddFreimanIso_int_of_card_le_log2_minFac`,
   `Finset.exists_isAddFreimanIso_nat_of_card_le_log2_minFac`,
   `ZMod.exists_isAddFreimanIso_int_of_card_le_log2`)**: any subset `Z` of a finite
   abelian group `G` with `2 ^ #Z ≤ Nat.minFac (Fintype.card G)` (equivalently
   `#Z ≤ log₂ (minFac |G|)`) is Freiman `2`-isomorphic to a finite subset of `ℤ` (and of `ℕ`).
3. **Simultaneous unique-sum subset choice
   (`Finset.exists_choice_unique_sum_of_card_le_log2_minFac`)**: under `#S ≤ log₂ (minFac |G|)`,
   one can choose an element `s X ∈ X` for every nonempty `X ⊆ S` such that `x + y = s X + s Y`
   (`x ∈ X`, `y ∈ Y`) forces `(x, y) = (s X, s Y)`.
4. **Sharpness (`ZMod.not_isAddFreimanIso_int_seven`)**: `{0, 1, 2, 4} ⊆ ZMod 7` is not Freiman
   `2`-isomorphic to any subset of `ℤ`.

## Main declarations

* `Matrix.IsSignedEdgeVec`, `Matrix.isSignedEdgeVec_def`, `Matrix.isSignedEdgeVec_zero`,
  `Matrix.isSignedEdgeVec_single`, `Matrix.isSignedEdgeVec_neg_single`,
  `Matrix.isSignedEdgeVec_single_sub_single`, `Matrix.IsSignedEdgeVec.neg`,
  `Matrix.IsSignedEdgeVec.comp_injective`, `Matrix.not_isSignedEdgeVec_const_two`,
  `Matrix.abs_det_le_one_of_isSignedEdgeVec`,
  `Matrix.abs_det_le_two_pow_of_add_isSignedEdgeVec`.
* `Finset.exists_isAddFreimanIso_int_of_two_pow_le_minFac`,
  `Finset.exists_isAddFreimanIso_int_of_card_le_log2_minFac`,
  `Finset.exists_isAddFreimanIso_nat_of_card_le_log2_minFac`.
* `ZMod.exists_isAddFreimanIso_int_of_card_le_log2`, `ZMod.not_isAddFreimanIso_int_seven`.
* `Finset.exists_choice_unique_sum_of_card_le_log2_minFac`.

## References

* Benjamin Bedert, *On unique sums in Abelian groups*, arXiv:2303.15134 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Finset

namespace Matrix

/-- An integer vector `v : Fin m → ℤ` is a *signed edge vector* if it is zero, a signed standard
basis vector `±e_p`, or a difference `e_p - e_q` of two standard basis vectors. -/
def IsSignedEdgeVec {m : ℕ} (v : Fin m → ℤ) : Prop :=
  v = 0 ∨ (∃ p, v = Pi.single p 1) ∨ (∃ q, v = -Pi.single q 1) ∨
    (∃ p q, v = Pi.single p 1 - Pi.single q 1)

/-- Definitional characterization of `Matrix.IsSignedEdgeVec`. -/
theorem isSignedEdgeVec_def {m : ℕ} (v : Fin m → ℤ) :
    IsSignedEdgeVec v ↔
      v = 0 ∨ (∃ p, v = Pi.single p 1) ∨ (∃ q, v = -Pi.single q 1) ∨
        (∃ p q, v = Pi.single p 1 - Pi.single q 1) :=
  Iff.rfl

@[simp]
theorem isSignedEdgeVec_zero {m : ℕ} : IsSignedEdgeVec (0 : Fin m → ℤ) :=
  Or.inl rfl

/-- A standard basis vector `e_p` in `Fin m → ℤ` is a signed edge vector. -/
theorem isSignedEdgeVec_single {m : ℕ} (p : Fin m) :
    IsSignedEdgeVec (Pi.single p (1 : ℤ)) :=
  Or.inr <| Or.inl ⟨p, rfl⟩

/-- A negated standard basis vector `-e_q` in `Fin m → ℤ` is a signed edge vector. -/
theorem isSignedEdgeVec_neg_single {m : ℕ} (q : Fin m) :
    IsSignedEdgeVec (-Pi.single q (1 : ℤ)) :=
  Or.inr <| Or.inr <| Or.inl ⟨q, rfl⟩

/-- A difference `e_p - e_q` of two standard basis vectors in `Fin m → ℤ` is a signed edge
vector. -/
theorem isSignedEdgeVec_single_sub_single {m : ℕ} (p q : Fin m) :
    IsSignedEdgeVec (Pi.single p (1 : ℤ) - Pi.single q 1) :=
  Or.inr <| Or.inr <| Or.inr ⟨p, q, rfl⟩

/-- Negation preserves the signed-edge-vector property. -/
theorem IsSignedEdgeVec.neg {m : ℕ} {v : Fin m → ℤ} (hv : IsSignedEdgeVec v) :
    IsSignedEdgeVec (-v) := by
  rcases hv with rfl | ⟨p, rfl⟩ | ⟨q, rfl⟩ | ⟨p, q, rfl⟩
  · simp
  · exact isSignedEdgeVec_neg_single p
  · rw [neg_neg]
    exact isSignedEdgeVec_single q
  · rw [neg_sub]
    exact isSignedEdgeVec_single_sub_single q p

private lemma pi_single_comp_injective {m k : ℕ} {f : Fin m → Fin k}
    (hf : Function.Injective f) (p : Fin k) :
    (Pi.single p (1 : ℤ)) ∘ f = 0 ∨ ∃ p', (Pi.single p (1 : ℤ)) ∘ f = Pi.single p' 1 := by
  classical
  by_cases hp : ∃ p', f p' = p
  · obtain ⟨p', rfl⟩ := hp
    refine Or.inr ⟨p', funext fun i ↦ ?_⟩
    simp [Function.comp_apply, Pi.single_apply, hf.eq_iff]
  · refine Or.inl (funext fun i ↦ ?_)
    have hne : f i ≠ p := fun h ↦ hp ⟨i, h⟩
    simp [Function.comp_apply, hne]

/-- Restricting a signed edge vector along an injective index map yields a signed edge vector. -/
theorem IsSignedEdgeVec.comp_injective {m k : ℕ} {v : Fin k → ℤ} (hv : IsSignedEdgeVec v)
    {f : Fin m → Fin k} (hf : Function.Injective f) :
    IsSignedEdgeVec (v ∘ f) := by
  rcases hv with rfl | ⟨p, rfl⟩ | ⟨q, rfl⟩ | ⟨p, q, rfl⟩
  · exact isSignedEdgeVec_zero
  · rcases pi_single_comp_injective hf p with h | ⟨p', h⟩
    · rw [h]; exact isSignedEdgeVec_zero
    · rw [h]; exact isSignedEdgeVec_single p'
  · have hcomp : (-Pi.single q (1 : ℤ)) ∘ f = -((Pi.single q (1 : ℤ)) ∘ f) := rfl
    rw [hcomp]
    rcases pi_single_comp_injective hf q with h | ⟨q', h⟩
    · rw [h, neg_zero]; exact isSignedEdgeVec_zero
    · rw [h]; exact isSignedEdgeVec_neg_single q'
  · have hcomp :
        (Pi.single p (1 : ℤ) - Pi.single q 1) ∘ f =
          (Pi.single p (1 : ℤ)) ∘ f - (Pi.single q (1 : ℤ)) ∘ f := rfl
    rw [hcomp]
    rcases pi_single_comp_injective hf p with hp | ⟨p', hp⟩ <;>
      rcases pi_single_comp_injective hf q with hq | ⟨q', hq⟩
    · rw [hp, hq, sub_zero]; exact isSignedEdgeVec_zero
    · rw [hp, hq, zero_sub]; exact isSignedEdgeVec_neg_single q'
    · rw [hp, hq, sub_zero]; exact isSignedEdgeVec_single p'
    · rw [hp, hq]; exact isSignedEdgeVec_single_sub_single p' q'

/-- Non-edge witness on a nontrivial domain: the constant vector `(2, 2)` is not a signed edge
vector. -/
theorem not_isSignedEdgeVec_const_two :
    ¬ IsSignedEdgeVec (fun _ : Fin 2 ↦ (2 : ℤ)) := by
  rintro (h | ⟨p, hp⟩ | ⟨q, hq⟩ | ⟨p, q, hpq⟩)
  · have h0 := congrFun h 0; simp only [Pi.zero_apply] at h0; omega
  · have h0 := congrFun hp 0
    simp only [Pi.single_apply] at h0
    omega
  · have h0 := congrFun hq 0
    simp only [Pi.neg_apply, Pi.single_apply] at h0
    omega
  · have h0 := congrFun hpq 0
    simp only [Pi.sub_apply, Pi.single_apply] at h0
    omega

/-- Every square integer matrix whose rows are signed edge vectors has determinant of absolute
value at most `1`. -/
theorem abs_det_le_one_of_isSignedEdgeVec {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ i, IsSignedEdgeVec (B i)) : |B.det| ≤ 1 := by
  induction m with
  | zero =>
    simp [Matrix.det_fin_zero]
  | succ n ih =>
    by_cases hzero : ∃ i, B i = 0
    · obtain ⟨i, hi⟩ := hzero
      have hdet : B.det = 0 := by
        rw [Matrix.det_succ_row B i]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hij : B i j = 0 := congrFun hi j
        simp [hij]
      simp [hdet]
    · by_cases hsingle : ∃ i j, B i = Pi.single j 1 ∨ B i = -Pi.single j 1
      · obtain ⟨i, j, hsign⟩ := hsingle
        have hsub : ∀ i', IsSignedEdgeVec ((B.submatrix i.succAbove j.succAbove) i') :=
          fun i' ↦ (hB (i.succAbove i')).comp_injective Fin.succAbove_right_injective
        have hdet_sub := ih (B.submatrix i.succAbove j.succAbove) hsub
        have hdet :
            B.det = (-1 : ℤ) ^ (i + j : ℕ) * B i j *
              (B.submatrix i.succAbove j.succAbove).det := by
          rw [Matrix.det_succ_row B i]
          refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (by simp)
          rcases hsign with hpos | hneg
          · have hBk : B i k = 0 := by rw [hpos, Pi.single_eq_of_ne hkj]
            simp [hBk]
          · have hBk : B i k = 0 := by rw [hneg, Pi.neg_apply, Pi.single_eq_of_ne hkj, neg_zero]
            simp [hBk]
        have hBij : |B i j| = 1 := by
          rcases hsign with hpos | hneg
          · simp [hpos]
          · simp [hneg]
        rw [hdet, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hBij, one_mul]
        exact hdet_sub
      · have hedges : ∀ i, ∃ p q, B i = Pi.single p 1 - Pi.single q 1 := by
          intro i
          rcases hB i with h0 | ⟨p, hp⟩ | ⟨q, hq⟩ | ⟨p, q, hpq⟩
          · exact False.elim (hzero ⟨i, h0⟩)
          · exact False.elim (hsingle ⟨i, p, Or.inl hp⟩)
          · exact False.elim (hsingle ⟨i, q, Or.inr hq⟩)
          · exact ⟨p, q, hpq⟩
        have hmulVec : B *ᵥ (fun _ ↦ (1 : ℤ)) = 0 := by
          ext i
          obtain ⟨p, q, hi⟩ := hedges i
          simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
          rw [Finset.sum_congr rfl (fun j _ ↦ congrFun hi j)]
          simp [Pi.sub_apply, Finset.sum_sub_distrib]
        have hdet : B.det = 0 := by
          rw [← Matrix.exists_mulVec_eq_zero_iff]
          refine ⟨fun _ ↦ 1, ?_, hmulVec⟩
          intro h
          have : (1 : ℤ) = 0 := congrFun h 0
          norm_num at this
        simp [hdet]

private lemma det_of_add_rows_subset {m : ℕ} (f g : Fin m → Fin m → ℤ)
    (s : Finset (Fin m)) :
    ∀ W : Fin m → Fin m → ℤ,
      (Matrix.of fun i ↦ if i ∈ s then f i + g i else W i).det =
        ∑ t ∈ s.powerset,
          (Matrix.of fun i ↦ if i ∈ s then (if i ∈ t then f i else g i) else W i).det := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro W
    simp
  | @insert a s ha ih =>
    intro W
    have hsplit :
        (Matrix.of fun i ↦ if i ∈ insert a s then f i + g i else W i) =
          (Matrix.of fun i ↦ if i ∈ s then f i + g i else W i).updateRow a (f a + g a) := by
      ext i j
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    have hf :
        (Matrix.of fun i ↦ if i ∈ s then f i + g i else W i).updateRow a (f a) =
          Matrix.of fun i ↦ if i ∈ s then f i + g i else (if i = a then f a else W i) := by
      ext i j
      by_cases hi : i = a
      · subst hi; simp [ha]
      · simp [hi]
    have hg :
        (Matrix.of fun i ↦ if i ∈ s then f i + g i else W i).updateRow a (g a) =
          Matrix.of fun i ↦ if i ∈ s then f i + g i else (if i = a then g a else W i) := by
      ext i j
      by_cases hi : i = a
      · subst hi; simp [ha]
      · simp [hi]
    rw [hsplit, Matrix.det_updateRow_add, hf, hg,
      ih (fun i ↦ if i = a then f a else W i), ih (fun i ↦ if i = a then g a else W i),
      Finset.powerset_insert s a, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hat : a ∉ t := fun h ↦ ha (Finset.mem_powerset.mp ht h)
          congr 1; ext i j
          by_cases hi : i = a
          · subst hi; simp [ha, hat]
          · simp [hi]
        · refine Finset.sum_congr rfl fun t ht ↦ ?_
          congr 1; ext i j
          by_cases hi : i = a
          · subst hi; simp [ha]
          · simp [hi]
      · intro t₁ ht₁ t₂ ht₂ h
        have h₁ : a ∉ t₁ := fun hmem ↦ ha (Finset.mem_powerset.mp ht₁ hmem)
        have h₂ : a ∉ t₂ := fun hmem ↦ ha (Finset.mem_powerset.mp ht₂ hmem)
        have h' := congrArg (fun u ↦ Finset.erase u a) h
        simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using h'
    · rw [Finset.disjoint_left]
      intro t ht hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨t', _, rfl⟩ := hmem
      exact absurd (Finset.mem_insert_self a t')
        (fun hmem' ↦ ha (Finset.mem_powerset.mp ht hmem'))

/-- Every square integer matrix whose rows are sums of two signed edge vectors has determinant of
absolute value at most `2 ^ m`. -/
theorem abs_det_le_two_pow_of_add_isSignedEdgeVec {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (u v : Fin m → Fin m → ℤ)
    (hA : ∀ i, A i = u i + v i) (hu : ∀ i, IsSignedEdgeVec (u i))
    (hv : ∀ i, IsSignedEdgeVec (v i)) : |A.det| ≤ 2 ^ m := by
  have hAe : A = Matrix.of fun i ↦ if i ∈ (Finset.univ : Finset (Fin m)) then u i + v i else 0 := by
    ext i j; simp [hA i]
  have hdet_eq :
      A.det =
        ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
          (Matrix.of fun i ↦ if i ∈ (Finset.univ : Finset (Fin m)) then
            (if i ∈ t then u i else v i) else 0).det := by
    conv_lhs => rw [hAe]
    exact det_of_add_rows_subset u v Finset.univ 0
  rw [hdet_eq]
  calc
    |∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
        (Matrix.of fun i ↦ if i ∈ (Finset.univ : Finset (Fin m)) then
          (if i ∈ t then u i else v i) else 0).det|
      ≤ ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
          |(Matrix.of fun i ↦ if i ∈ (Finset.univ : Finset (Fin m)) then
            (if i ∈ t then u i else v i) else 0).det| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ (Finset.univ : Finset (Fin m)).powerset, (1 : ℤ) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        refine abs_det_le_one_of_isSignedEdgeVec _ fun i ↦ ?_
        change IsSignedEdgeVec (if i ∈ (Finset.univ : Finset (Fin m)) then
          (if i ∈ t then u i else v i) else 0)
        by_cases hi : i ∈ t
        · simp [hi, hu i]
        · simp [hi, hv i]
    _ = 2 ^ m := by
        simp

end Matrix

section RectificationHelpers

private lemma exists_linearMap_ker_le_and_ne_zero {E : Type*} [AddCommGroup E] [Module ℚ E]
    (W : Submodule ℚ E) (S : Finset E) (hS : ∀ v ∈ S, v ∉ W) :
    ∃ ψ : E →ₗ[ℚ] ℚ, W ≤ LinearMap.ker ψ ∧ ∀ v ∈ S, ψ v ≠ 0 := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | @insert v S hvS ih =>
    have hvW : v ∉ W := hS v (Finset.mem_insert_self v S)
    have hS' : ∀ u ∈ S, u ∉ W := fun u hu ↦ hS u (Finset.mem_insert_of_mem hu)
    obtain ⟨ψ, hψW, hψS⟩ := ih hS'
    by_cases hψv : ψ v ≠ 0
    · refine ⟨ψ, hψW, fun u hu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact hψv
      · exact hψS u huS
    · push Not at hψv
      obtain ⟨η, hηv, hWη⟩ := Submodule.exists_le_ker_of_notMem hvW
      let bad : Finset ℚ := insert 0 (S.image fun u ↦ -(ψ u / η u))
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ Finset.mem_insert_self 0 _)
      refine ⟨ψ + t • η, ?_, fun u hu ↦ ?_⟩
      · intro w hw
        simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [LinearMap.mem_ker.mp (hψW hw), LinearMap.mem_ker.mp (hWη hw), mul_zero, add_zero]
      · rcases Finset.mem_insert.mp hu with rfl | huS
        · simp [hψv, ht0, hηv]
        · intro hzero
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hzero
          by_cases hηu : η u = 0
          · rw [hηu, mul_zero, add_zero] at hzero
            exact hψS u huS hzero
          · have ht_eq : t = -(ψ u / η u) := by
              field_simp [hηu]
              linarith
            exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, huS, ht_eq.symm⟩))

private def edgeVec {k : ℕ} (a b c d : Fin k) : Fin k → ℤ :=
  (Pi.single a (1 : ℤ) + Pi.single b (1 : ℤ)) -
    (Pi.single c (1 : ℤ) + Pi.single d (1 : ℤ))

private lemma edgeVec_eq_add {k : ℕ} (a b c d : Fin k) :
    edgeVec a b c d =
      (Pi.single a (1 : ℤ) - Pi.single c (1 : ℤ)) +
        (Pi.single b (1 : ℤ) - Pi.single d (1 : ℤ)) := by
  dsimp [edgeVec]
  abel

private def edgeVecRat {k : ℕ} (a b c d : Fin k) : Fin k → ℚ :=
  fun u ↦ (edgeVec a b c d u : ℚ)

private lemma sum_edgeVecRat {k : ℕ} (a b c d : Fin k) :
    ∑ u : Fin k, edgeVecRat a b c d u = 0 := by
  simp only [edgeVecRat, edgeVec, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsingle : ∀ p : Fin k,
      ∑ u : Fin k, (((Pi.single p (1 : ℤ) : Fin k → ℤ) u : ℤ) : ℚ) = 1 := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp
    · intro u _ hup
      simp [hup]
    · simp
  rw [hsingle a, hsingle b, hsingle c, hsingle d]
  ring

private lemma sum_smul_edgeVec {G : Type*} [AddCommGroup G] {k : ℕ} (z : Fin k → G)
    (a b c d : Fin k) :
    ∑ u : Fin k, edgeVec a b c d u • z u = (z a + z b) - (z c + z d) := by
  have hsingle : ∀ p : Fin k, ∑ u : Fin k, ((Pi.single p (1 : ℤ) : Fin k → ℤ) u) • z u = z p := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp
    · intro u _ hup
      simp [hup]
    · simp
  simp only [edgeVec, Pi.sub_apply, Pi.add_apply, sub_smul, add_smul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hsingle]

private lemma two_lt_minFac_of_two_pow_le {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ^ k ≤ n.minFac) :
    2 < n.minFac := by
  have h4 : 4 ≤ 2 ^ k := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

private lemma addOrderOf_ge_minFac {G : Type*} [AddCommGroup G] [Fintype G]
    {g : G} (hg : g ≠ 0) : (Fintype.card G).minFac ≤ addOrderOf g := by
  have hne1 : addOrderOf g ≠ 1 := by
    intro h1
    exact hg (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  have hpos : 0 < addOrderOf g := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite g)
  have h2 : 2 ≤ addOrderOf g := by omega
  exact Nat.minFac_le_of_dvd h2 addOrderOf_dvd_card

private lemma exists_isAddFreimanIso_of_linearFunctional
    {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} (Z : Finset G) (e : Z ≃ Fin k)
    (hp2 : 2 < Nat.minFac (Fintype.card G)) (ψ : (Fin k → ℚ) →ₗ[ℚ] ℚ)
    (hrel : ∀ a b c d : Fin k,
      (e.symm a : G) + (e.symm b : G) = (e.symm c : G) + (e.symm d : G) →
        ψ (edgeVecRat a b c d) = 0)
    (hnonrel : ∀ a b c d : Fin k,
      (e.symm a : G) + (e.symm b : G) ≠ (e.symm c : G) + (e.symm d : G) →
        ψ (edgeVecRat a b c d) ≠ 0) :
    ∃ (Z' : Finset ℤ) (φ : G → ℤ), IsAddFreimanIso 2 (Z : Set G) (Z' : Set ℤ) φ := by
  classical
  let z : Fin k → G := fun i ↦ (e.symm i : G)
  have hz_mem : ∀ i, z i ∈ Z := fun i ↦ (e.symm i).property
  have hz_inj : Function.Injective z := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
  let c : Fin k → ℚ := fun u ↦ ψ (Pi.single u 1)
  let D : ℕ := ∏ u : Fin k, (c u).den
  have hD_pos : 0 < D := Finset.prod_pos fun u _ ↦ (c u).pos
  let w : Fin k → ℤ := fun u ↦ (c u).num * ∏ v ∈ Finset.univ.erase u, ((c v).den : ℤ)
  have hw_cast : ∀ u : Fin k, (w u : ℚ) = (D : ℚ) * c u := by
    intro u
    have hD_eq : (D : ℚ) = ((c u).den : ℚ) * ∏ v ∈ Finset.univ.erase u, ((c v).den : ℚ) := by
      simp only [D, Nat.cast_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ ((c v).den : ℚ)) (Finset.mem_univ u)]
    have hnum : c u * ((c u).den : ℚ) = ((c u).num : ℚ) := Rat.mul_den_eq_num (c u)
    rw [hD_eq, mul_comm ((c u).den : ℚ), mul_assoc, mul_comm ((c u).den : ℚ), hnum]
    simp [w, mul_comm]
  have hψ_eval : ∀ x : Fin k → ℚ, ψ x = ∑ u : Fin k, x u * c u := by
    intro x
    have hx : x = ∑ u : Fin k, x u • Pi.single u (1 : ℚ) := by
      ext u; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hw_iff : ∀ a b c' d : Fin k, w a + w b = w c' + w d ↔ z a + z b = z c' + z d := by
    intro a b c' d
    have hdiff_cast :
        ((w a + w b - (w c' + w d) : ℤ) : ℚ) = (D : ℚ) * ψ (edgeVecRat a b c' d) := by
      rw [hψ_eval]
      have hsum : ∑ u : Fin k, edgeVecRat a b c' d u * c u = c a + c b - (c c' + c d) := by
        have hsingle : ∀ q : Fin k,
            ∑ u : Fin k, (((Pi.single q (1 : ℤ) : Fin k → ℤ) u : ℤ) : ℚ) * c u = c q := by
          intro q
          rw [Finset.sum_eq_single q]
          · simp
          · intro u _ hqu; simp [hqu]
          · simp
        simp only [edgeVecRat, edgeVec, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add,
          sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsingle]
      rw [hsum, mul_sub, mul_add, mul_add]
      simp only [Int.cast_sub, Int.cast_add, hw_cast]
    constructor
    · intro hweq
      by_contra hzne
      have hne0 : ψ (edgeVecRat a b c' d) ≠ 0 := hnonrel a b c' d hzne
      have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      have h0 : ((w a + w b - (w c' + w d) : ℤ) : ℚ) = 0 := by
        have : w a + w b - (w c' + w d) = 0 := sub_eq_zero.mpr hweq
        simp [this]
      rw [hdiff_cast] at h0
      exact hne0 ((mul_eq_zero.mp h0).resolve_left hD0)
    · intro hzeq
      rw [hrel a b c' d hzeq, mul_zero] at hdiff_cast
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp hdiff_cast)
  have hw_inj : Function.Injective w := by
    intro a c' hweq
    have hz2 : z a + z a = z c' + z c' := (hw_iff a a c' c').mp (by rw [hweq])
    have hdiff0 : (2 : ℤ) • (z a - z c') = 0 := by
      rw [two_zsmul, sub_add_sub_comm]
      simpa [add_comm] using sub_eq_zero.mpr hz2
    have hz_eq : z a = z c' := by
      by_contra hne
      have hdvd2 : addOrderOf (z a - z c') ∣ 2 :=
        Int.ofNat_dvd.mp (addOrderOf_dvd_iff_zsmul_eq_zero.mpr hdiff0)
      have hle2 : addOrderOf (z a - z c') ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
      have hp_le := addOrderOf_ge_minFac (sub_ne_zero.mpr hne)
      omega
    exact hz_inj hz_eq
  let φ : G → ℤ := fun g ↦ if hg : g ∈ Z then w (e ⟨g, hg⟩) else 0
  have hφ_z : ∀ i : Fin k, φ (z i) = w i := fun i ↦ by
    simp only [φ, hz_mem i, ↓reduceDIte]
    exact congrArg w (by dsimp [z]; exact e.apply_symm_apply i)
  let Z' : Finset ℤ := Finset.univ.image w
  refine ⟨Z', φ, (isAddFreimanIso_two).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro x hx
    simp only [Finset.mem_coe] at hx ⊢
    simp only [φ, hx, ↓reduceDIte, Z', Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨e ⟨x, hx⟩, rfl⟩
  · intro x₁ hx₁ x₂ hx₂ hxeq
    simp only [Finset.mem_coe] at hx₁ hx₂
    simp only [φ, hx₁, hx₂, ↓reduceDIte] at hxeq
    exact congrArg Subtype.val (e.injective (hw_inj hxeq))
  · intro y hy
    simp only [Finset.mem_coe, Z', Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨i, rfl⟩ := hy
    exact ⟨z i, hz_mem i, hφ_z i⟩
  · intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄
    simp only [Finset.mem_coe] at hx₁ hx₂ hx₃ hx₄
    obtain ⟨i₁, rfl⟩ : ∃ i₁, z i₁ = x₁ := ⟨e ⟨x₁, hx₁⟩, by simp [z]⟩
    obtain ⟨i₂, rfl⟩ : ∃ i₂, z i₂ = x₂ := ⟨e ⟨x₂, hx₂⟩, by simp [z]⟩
    obtain ⟨i₃, rfl⟩ : ∃ i₃, z i₃ = x₃ := ⟨e ⟨x₃, hx₃⟩, by simp [z]⟩
    obtain ⟨i₄, rfl⟩ : ∃ i₄, z i₄ = x₄ := ⟨e ⟨x₄, hx₄⟩, by simp [z]⟩
    rw [hφ_z i₁, hφ_z i₂, hφ_z i₃, hφ_z i₄]
    exact hw_iff i₁ i₂ i₃ i₄

private lemma exists_fullRank_relSubmatrix
    {G : Type*} [AddCommGroup G] {k : ℕ} (hk : 2 ≤ k) (z : Fin k → G)
    (R : Finset (Fin k → ℚ))
    (hR : ∀ v ∈ R, ∃ q : Fin k × Fin k × Fin k × Fin k,
      z q.1 + z q.2.1 = z q.2.2.1 + z q.2.2.2 ∧ edgeVecRat q.1 q.2.1 q.2.2.1 q.2.2.2 = v)
    (v₀ : Fin k → ℚ) (hv₀_W : v₀ ∈ Submodule.span ℚ (R : Set (Fin k → ℚ))) :
    ∃ (m : ℕ) (pickQuad : Fin m → Fin k × Fin k × Fin k × Fin k)
      (col : Fin m → Fin k) (y : Fin m → ℚ),
      m ≤ k - 1 ∧
      Function.Injective col ∧
      (∀ t, z (pickQuad t).1 + z (pickQuad t).2.1 = z (pickQuad t).2.2.1 + z (pickQuad t).2.2.2) ∧
      (Matrix.of (fun t ↦ edgeVec (pickQuad t).1 (pickQuad t).2.1 (pickQuad t).2.2.1
        (pickQuad t).2.2.2) |>.submatrix id col).det ≠ 0 ∧
      v₀ = ∑ t : Fin m, y t • fun u ↦
        (edgeVec (pickQuad t).1 (pickQuad t).2.1 (pickQuad t).2.2.1 (pickQuad t).2.2.2 u : ℚ) := by
  classical
  let W : Submodule ℚ (Fin k → ℚ) := Submodule.span ℚ (R : Set (Fin k → ℚ))
  have hW_lt_top : W < ⊤ := by
    let sumAll : (Fin k → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun x ↦ ∑ u : Fin k, x u
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by simp [Finset.mul_sum] }
    have hW_le_ker : W ≤ LinearMap.ker sumAll := by
      rw [Submodule.span_le]
      intro v hv
      obtain ⟨q, _, rfl⟩ := hR v hv
      exact sum_edgeVecRat q.1 q.2.1 q.2.2.1 q.2.2.2
    rw [lt_top_iff_ne_top]
    intro htop
    let e0 : Fin k := ⟨0, by omega⟩
    have hsum : sumAll (Pi.single e0 (1 : ℚ)) = 0 :=
      LinearMap.mem_ker.mp (hW_le_ker (htop ▸ Submodule.mem_top))
    have hsum1 : sumAll (Pi.single e0 (1 : ℚ)) = 1 := by simp [sumAll, Pi.single_apply]
    linarith
  have hfinrank_lt : Module.finrank ℚ W < k := by
    simpa [Module.finrank_pi] using Submodule.finrank_lt hW_lt_top.ne
  obtain ⟨B, hBR, hBspan, hBli⟩ := exists_linearIndependent ℚ (R : Set (Fin k → ℚ))
  let instFintypeB : Fintype B := (R.finite_toSet.subset hBR).fintype
  set m : ℕ := Fintype.card B
  have hm_eq : m = Module.finrank ℚ W := by
    have hsp : Submodule.span ℚ (Set.range ((↑) : B → Fin k → ℚ)) = W := by
      simpa [Subtype.range_coe_subtype] using hBspan
    rw [← hsp, finrank_span_eq_card hBli]
  have hm_le : m ≤ k - 1 := by omega
  let eB : B ≃ Fin m := Fintype.equivFin B
  let rowQ : Fin m → (Fin k → ℚ) := fun t ↦ (eB.symm t : Fin k → ℚ)
  have hrowQ_li : LinearIndependent ℚ rowQ := hBli.comp eB.symm eB.symm.injective
  have hrowQ_span : Submodule.span ℚ (Set.range rowQ) = W := by
    have hrange : Set.range rowQ = B := by
      ext x; simp only [rowQ, Set.mem_range]
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (eB.symm t).property, fun hx ↦ ⟨eB ⟨x, hx⟩, by simp⟩⟩
    exact hrange ▸ hBspan
  have hrowQ_memR : ∀ t : Fin m, rowQ t ∈ R := fun t ↦ hBR (eB.symm t).property
  let pickQuad : Fin m → Fin k × Fin k × Fin k × Fin k := fun t ↦
    Classical.choose (hR (rowQ t) (hrowQ_memR t))
  have hpickQuad_rel : ∀ t, z (pickQuad t).1 + z (pickQuad t).2.1 =
      z (pickQuad t).2.2.1 + z (pickQuad t).2.2.2 := fun t ↦
    (Classical.choose_spec (hR (rowQ t) (hrowQ_memR t))).1
  have hpickQuad_eq : ∀ t, edgeVecRat (pickQuad t).1 (pickQuad t).2.1
      (pickQuad t).2.2.1 (pickQuad t).2.2.2 = rowQ t := fun t ↦
    (Classical.choose_spec (hR (rowQ t) (hrowQ_memR t))).2
  let M : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun t ↦
    edgeVec (pickQuad t).1 (pickQuad t).2.1 (pickQuad t).2.2.1 (pickQuad t).2.2.2
  let MQ : Matrix (Fin m) (Fin k) ℚ := Matrix.of rowQ
  have hMQ_eq : M.map (Int.cast : ℤ → ℚ) = MQ := by
    ext t u; simp only [Matrix.map_apply, M, MQ, Matrix.of_apply]; exact congrFun (hpickQuad_eq t) u
  have hcol_span : Submodule.span ℚ (Set.range MQ.col) = ⊤ := by
    by_contra hne_top
    obtain ⟨f, hf_ne, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne_top)
    let cf : Fin m → ℚ := fun t ↦ f (Pi.single t 1)
    have hcf_ne : cf ≠ 0 := by
      intro hcf0; apply hf_ne; refine LinearMap.ext fun x ↦ ?_
      have hx : x = ∑ t : Fin m, x t • Pi.single t (1 : ℚ) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have ht0 : cf t = 0 := congrFun hcf0 t
      simp only [cf] at ht0; simp [ht0]
    have hcomb : ∑ t : Fin m, cf t • rowQ t = 0 := by
      ext u
      have hfu := LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨u, rfl⟩))
      have hcol_eq : MQ.col u = ∑ t : Fin m, MQ t u • Pi.single t (1 : ℚ) := by
        ext t; simp [Matrix.col_apply, Finset.sum_apply, Pi.single_apply]
      rw [hcol_eq, map_sum] at hfu
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simpa [cf, MQ, smul_eq_mul, mul_comm] using hfu
    exact hcf_ne (funext (Fintype.linearIndependent_iff.mp hrowQ_li cf hcomb))
  obtain ⟨T, hT_sub, hT_span, hT_li⟩ := exists_linearIndependent ℚ (Set.range MQ.col)
  let instFintypeT : Fintype T := ((Set.finite_range MQ.col).subset hT_sub).fintype
  have hT_card : Fintype.card T = m := by
    have hsp : Submodule.span ℚ (Set.range ((↑) : T → Fin m → ℚ)) = ⊤ := by
      simpa [Subtype.range_coe_subtype, hT_span] using hcol_span
    have hfr := finrank_span_eq_card hT_li
    rw [hsp, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfr
    exact hfr.symm
  let eT : T ≃ Fin m := Fintype.equivFinOfCardEq hT_card
  let col : Fin m → Fin k := fun j ↦ Classical.choose (hT_sub (eT.symm j).property)
  have hcol_spec : ∀ j : Fin m, MQ.col (col j) = (eT.symm j : Fin m → ℚ) :=
    fun j ↦ Classical.choose_spec (hT_sub (eT.symm j).property)
  have hcol_li : LinearIndependent ℚ (fun j : Fin m ↦ MQ.col (col j)) := by
    simpa [Function.comp_def, hcol_spec] using hT_li.comp eT.symm eT.symm.injective
  have hcol_inj : Function.Injective col := fun j₁ j₂ h ↦ by
    have hcol_eq : MQ.col (col j₁) = MQ.col (col j₂) := by rw [h]
    rw [hcol_spec j₁, hcol_spec j₂] at hcol_eq
    exact eT.symm.injective (Subtype.ext hcol_eq)
  let A : Matrix (Fin m) (Fin m) ℤ := M.submatrix id col
  let AQ : Matrix (Fin m) (Fin m) ℚ := MQ.submatrix id col
  have hAQ_eq : A.map (Int.cast : ℤ → ℚ) = AQ := by
    ext t j; simp only [A, AQ, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
    exact congrFun (congrArg (fun X : Matrix (Fin m) (Fin k) ℚ ↦ X t) hMQ_eq) (col j)
  have hAQ_det_ne : AQ.det ≠ 0 := Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_col hcol_li)
  have hA_det_ne : A.det ≠ 0 := fun h0 ↦ hAQ_det_ne <| by
    have hdet : AQ.det = ((A.det : ℤ) : ℚ) := hAQ_eq ▸ ((Int.castRingHom ℚ).map_det A).symm
    rw [hdet, h0, Int.cast_zero]
  have hv₀_row : v₀ ∈ Submodule.span ℚ (Set.range rowQ) := by
    rw [hrowQ_span]
    exact hv₀_W
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv₀_row
  have hv₀_eq : v₀ = ∑ t : Fin m, y t • fun u ↦ (M t u : ℚ) := by
    calc
      v₀ = ∑ t : Fin m, y t • rowQ t := hy.symm
      _ = ∑ t : Fin m, y t • fun u ↦ (M t u : ℚ) := by
            refine Finset.sum_congr rfl fun t _ ↦ congrArg (y t • ·) ?_
            ext u
            exact congrFun (hpickQuad_eq t).symm u
  exact ⟨m, pickQuad, col, y, hm_le, hcol_inj, hpickQuad_rel, hA_det_ne, hv₀_eq⟩

private lemma contradiction_of_relSubmatrix
    {G : Type*} [AddCommGroup G] [Fintype G] {k m : ℕ} (z : Fin k → G)
    (hpow_lt : 2 ^ (k - 1) < Nat.minFac (Fintype.card G))
    (hm_le : m ≤ k - 1) (pickQuad : Fin m → Fin k × Fin k × Fin k × Fin k)
    (col : Fin m → Fin k) (hcol_inj : Function.Injective col)
    (hpickQuad_rel : ∀ t,
      z (pickQuad t).1 + z (pickQuad t).2.1 = z (pickQuad t).2.2.1 + z (pickQuad t).2.2.2)
    (q₀ : Fin k × Fin k × Fin k × Fin k)
    (hq₀_ne : z q₀.1 + z q₀.2.1 ≠ z q₀.2.2.1 + z q₀.2.2.2)
    (y : Fin m → ℚ)
    (hA_det_ne : (Matrix.submatrix (Matrix.of fun t ↦ edgeVec (pickQuad t).1 (pickQuad t).2.1
      (pickQuad t).2.2.1 (pickQuad t).2.2.2) id col).det ≠ 0)
    (hy : edgeVecRat q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2 = ∑ t : Fin m, y t • fun u ↦
      (edgeVec (pickQuad t).1 (pickQuad t).2.1 (pickQuad t).2.2.1 (pickQuad t).2.2.2 u : ℚ)) :
    False := by
  let g : G := (z q₀.1 + z q₀.2.1) - (z q₀.2.2.1 + z q₀.2.2.2)
  have hg_ne : g ≠ 0 := sub_ne_zero.mpr hq₀_ne
  let v₀_int : Fin k → ℤ := edgeVec q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2
  let M : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun t ↦
    edgeVec (pickQuad t).1 (pickQuad t).2.1 (pickQuad t).2.2.1 (pickQuad t).2.2.2
  let A : Matrix (Fin m) (Fin m) ℤ := M.submatrix id col
  let AQ : Matrix (Fin m) (Fin m) ℚ := A.map (Int.cast : ℤ → ℚ)
  let c_int : Fin m → ℤ := Matrix.mulVec (Matrix.adjugate A.transpose) (v₀_int ∘ col)
  have hmul_sub : Matrix.mulVec AQ.transpose y = fun j ↦ ((v₀_int ∘ col) j : ℚ) := by
    ext j
    have hj := congrFun hy (col j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [Matrix.mulVec]
    calc
      dotProduct (AQ.transpose j) y
        = ∑ t : Fin m, y t * (M t (col j) : ℚ) := by
            rw [dotProduct]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp [AQ, A, M, mul_comm]
      _ = edgeVecRat q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2 (col j) := hj.symm
      _ = ((v₀_int ∘ col) j : ℚ) := rfl
  have hc_eq : (fun t ↦ (c_int t : ℚ)) = (A.det : ℚ) • y := by
    have hAQ_adj :
        Matrix.adjugate AQ.transpose = (Matrix.adjugate A.transpose).map (Int.cast : ℤ → ℚ) := by
      rw [← Matrix.transpose_map]
      exact ((Int.castRingHom ℚ).map_adjugate A.transpose).symm
    have hdet_cast : AQ.transpose.det = (A.det : ℚ) := by
      rw [Matrix.det_transpose]
      exact ((Int.castRingHom ℚ).map_det A).symm
    have h1 : (fun t ↦ (c_int t : ℚ)) =
        Matrix.mulVec (Matrix.adjugate AQ.transpose) (Matrix.mulVec AQ.transpose y) := by
      ext t
      rw [hmul_sub, hAQ_adj]
      simp only [c_int, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
    rw [h1, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, hdet_cast]
  have hcomb_rat :
      (A.det : ℚ) • edgeVecRat q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2 =
        ∑ t : Fin m, (c_int t : ℚ) • fun u ↦ (M t u : ℚ) := by
    conv_lhs => rw [hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hct : (c_int t : ℚ) = (A.det : ℚ) * y t := congrFun hc_eq t
    rw [smul_smul, ← hct]
    rfl
  have hcomb_int : A.det • v₀_int = ∑ t : Fin m, c_int t • M t := by
    ext u
    have hu := congrFun hcomb_rat u
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hu
    have hu_eq :
        (((A.det • v₀_int) u : ℤ) : ℚ) = (((∑ t : Fin m, c_int t • M t) u : ℤ) : ℚ) := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Int.cast_mul, Int.cast_sum]
      simpa [edgeVecRat, v₀_int, M] using hu
    exact Int.cast_injective hu_eq
  have hdet_g : A.det • g = 0 := by
    have hlhs : ∑ u : Fin k, (A.det • v₀_int) u • z u = A.det • g := by
      calc
        ∑ u : Fin k, (A.det • v₀_int) u • z u
          = ∑ u : Fin k, A.det • (v₀_int u • z u) :=
              Finset.sum_congr rfl fun u _ ↦ by simp [mul_smul]
        _ = A.det • ∑ u : Fin k, v₀_int u • z u := by rw [← Finset.smul_sum]
        _ = A.det • g := by rw [sum_smul_edgeVec]
    have hrhs : ∑ u : Fin k, (∑ t : Fin m, c_int t • M t) u • z u = 0 := by
      calc
        ∑ u : Fin k, (∑ t : Fin m, c_int t • M t) u • z u
          = ∑ u : Fin k, ∑ t : Fin m, c_int t • (M t u • z u) :=
              Finset.sum_congr rfl fun u _ ↦ by
                simp [Finset.sum_apply, Finset.sum_smul, mul_smul]
        _ = ∑ t : Fin m, ∑ u : Fin k, c_int t • (M t u • z u) := Finset.sum_comm
        _ = ∑ t : Fin m, c_int t • ∑ u : Fin k, M t u • z u :=
              Finset.sum_congr rfl fun t _ ↦ Finset.smul_sum.symm
        _ = ∑ t : Fin m, c_int t • (0 : G) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              have hMt : ∑ u : Fin k, M t u • z u = 0 := by
                simpa [M] using (sum_smul_edgeVec z (pickQuad t).1 (pickQuad t).2.1
                  (pickQuad t).2.2.1 (pickQuad t).2.2.2).trans (sub_eq_zero.mpr (hpickQuad_rel t))
              rw [hMt]
        _ = 0 := by simp
    rw [← hlhs, hcomb_int, hrhs]
  have hdvd_natAbs : addOrderOf g ∣ A.det.natAbs :=
    Int.natCast_dvd.mp (addOrderOf_dvd_iff_zsmul_eq_zero.mpr hdet_g)
  have hp_le_ord : Nat.minFac (Fintype.card G) ≤ addOrderOf g := addOrderOf_ge_minFac hg_ne
  have hord_le_det : addOrderOf g ≤ A.det.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hA_det_ne) hdvd_natAbs
  have hdet_le_pow : |A.det| ≤ 2 ^ m := by
    let uRow : Fin m → Fin m → ℤ :=
      fun t ↦ (Pi.single (pickQuad t).1 (1 : ℤ) - Pi.single (pickQuad t).2.2.1 1) ∘ col
    let vRow : Fin m → Fin m → ℤ :=
      fun t ↦ (Pi.single (pickQuad t).2.1 (1 : ℤ) - Pi.single (pickQuad t).2.2.2 1) ∘ col
    refine Matrix.abs_det_le_two_pow_of_add_isSignedEdgeVec A uRow vRow ?_ ?_ ?_
    · intro t; ext j; simp [A, M, uRow, vRow, edgeVec_eq_add]
    · intro t; exact (Matrix.isSignedEdgeVec_single_sub_single _ _).comp_injective hcol_inj
    · intro t; exact (Matrix.isSignedEdgeVec_single_sub_single _ _).comp_injective hcol_inj
  have hdet_natAbs_le : A.det.natAbs ≤ 2 ^ m :=
    Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hdet_le_pow)
  have hpow_le : 2 ^ m ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) hm_le
  omega

private lemma exists_isAddFreimanIso_int_of_two_pow_le_minFac_ge_two
    {G : Type*} [AddCommGroup G] [Fintype G] (Z : Finset G)
    (hk : 2 ≤ #Z) (hZ : 2 ^ #Z ≤ Nat.minFac (Fintype.card G)) :
    ∃ (Z' : Finset ℤ) (φ : G → ℤ), IsAddFreimanIso 2 (Z : Set G) (Z' : Set ℤ) φ := by
  classical
  set k : ℕ := #Z
  have hp2 : 2 < Nat.minFac (Fintype.card G) := two_lt_minFac_of_two_pow_le hk hZ
  have hpow_lt : 2 ^ (k - 1) < Nat.minFac (Fintype.card G) := by
    have hk1 : 1 ≤ k := by omega
    have hlt : 2 ^ (k - 1) < 2 ^ k := by
      have : 0 < 2 ^ (k - 1) := Nat.pow_pos (by norm_num)
      calc
        2 ^ (k - 1) < 2 * 2 ^ (k - 1) := by omega
        _ = 2 ^ ((k - 1) + 1) := by rw [pow_succ']
        _ = 2 ^ k := by rw [Nat.sub_add_cancel hk1]
    exact lt_of_lt_of_le hlt hZ
  let e : Z ≃ Fin k := Z.equivFin
  let z : Fin k → G := fun i ↦ (e.symm i : G)
  let quads : Finset (Fin k × Fin k × Fin k × Fin k) := Finset.univ
  let R : Finset (Fin k → ℚ) :=
    (quads.filter fun q ↦ z q.1 + z q.2.1 = z q.2.2.1 + z q.2.2.2).image
      fun q ↦ edgeVecRat q.1 q.2.1 q.2.2.1 q.2.2.2
  let nonR : Finset (Fin k → ℚ) :=
    (quads.filter fun q ↦ z q.1 + z q.2.1 ≠ z q.2.2.1 + z q.2.2.2).image
      fun q ↦ edgeVecRat q.1 q.2.1 q.2.2.1 q.2.2.2
  let W : Submodule ℚ (Fin k → ℚ) := Submodule.span ℚ (R : Set (Fin k → ℚ))
  by_cases hcase : ∀ v ∈ nonR, v ∉ W
  · obtain ⟨ψ, hWψ, hψnonR⟩ := exists_linearMap_ker_le_and_ne_zero W nonR hcase
    refine exists_isAddFreimanIso_of_linearFunctional Z e hp2 ψ ?_ ?_
    · intro a b c d hrel
      exact LinearMap.mem_ker.mp (hWψ (Submodule.subset_span (Finset.mem_image.mpr
        ⟨(a, b, c, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel⟩, rfl⟩)))
    · intro a b c d hnonrel
      exact hψnonR _ (Finset.mem_image.mpr
        ⟨(a, b, c, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonrel⟩, rfl⟩)
  · push Not at hcase
    obtain ⟨v₀, hv₀_nonR, hv₀_W⟩ := hcase
    obtain ⟨q₀, hq₀_mem, rfl⟩ := Finset.mem_image.mp hv₀_nonR
    have hq₀_ne : z q₀.1 + z q₀.2.1 ≠ z q₀.2.2.1 + z q₀.2.2.2 :=
      (Finset.mem_filter.mp hq₀_mem).2
    have hR : ∀ v ∈ R, ∃ q : Fin k × Fin k × Fin k × Fin k,
        z q.1 + z q.2.1 = z q.2.2.1 + z q.2.2.2 ∧ edgeVecRat q.1 q.2.1 q.2.2.1 q.2.2.2 = v := by
      intro v hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨q, (Finset.mem_filter.mp hq).2, rfl⟩
    obtain ⟨m, pickQuad, col, y, hm_le, hcol_inj, hpickQuad_rel, hA_det_ne, hy⟩ :=
      exists_fullRank_relSubmatrix hk z R hR (edgeVecRat q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2) hv₀_W
    exact False.elim (contradiction_of_relSubmatrix z hpow_lt hm_le pickQuad col hcol_inj
      hpickQuad_rel q₀ hq₀_ne y hA_det_ne hy)

end RectificationHelpers

namespace Finset

/-- **Lev's rectification theorem** (exponential cardinality form): any finite subset `Z` of a
finite abelian group `G` satisfying `2 ^ #Z ≤ Nat.minFac (Fintype.card G)` is Freiman
`2`-isomorphic to a finite subset of `ℤ`. -/
theorem exists_isAddFreimanIso_int_of_two_pow_le_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] (Z : Finset G)
    (hZ : 2 ^ #Z ≤ Nat.minFac (Fintype.card G)) :
    ∃ (Z' : Finset ℤ) (φ : G → ℤ), IsAddFreimanIso 2 (Z : Set G) (Z' : Set ℤ) φ := by
  by_cases hk : 2 ≤ #Z
  · exact exists_isAddFreimanIso_int_of_two_pow_le_minFac_ge_two Z hk hZ
  · have hle1 : #Z ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      exact ⟨∅, fun _ ↦ 0, by simp⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      refine ⟨{0}, fun _ ↦ 0, (isAddFreimanIso_two).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
      · intro x hx; simp_all
      · intro x₁ hx₁ x₂ hx₂ _; simp_all
      · intro y hy; exact ⟨a, by simp, by simp_all⟩
      · intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄
        simp_all

/-- **Lev's rectification theorem** (logarithmic cardinality form): any finite subset `Z` of a
finite abelian group `G` satisfying `(#Z : ℝ) ≤ Real.logb 2 (Nat.minFac (Fintype.card G))` is
Freiman `2`-isomorphic to a finite subset of `ℤ`. -/
theorem exists_isAddFreimanIso_int_of_card_le_log2_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] (Z : Finset G)
    (hZ : (#Z : ℝ) ≤ Real.logb 2 (Nat.minFac (Fintype.card G))) :
    ∃ (Z' : Finset ℤ) (φ : G → ℤ), IsAddFreimanIso 2 (Z : Set G) (Z' : Set ℤ) φ := by
  have hp_pos : (0 : ℝ) < Nat.minFac (Fintype.card G) := by
    exact_mod_cast Nat.minFac_pos (Fintype.card G)
  have hrpow : (2 : ℝ) ^ (#Z : ℝ) ≤ (Nat.minFac (Fintype.card G) : ℝ) :=
    (Real.le_logb_iff_rpow_le (by norm_num) hp_pos).mp hZ
  have hpow : 2 ^ #Z ≤ Nat.minFac (Fintype.card G) := by
    have hrpow_nat : ((2 ^ #Z : ℕ) : ℝ) ≤ (Nat.minFac (Fintype.card G) : ℝ) := by
      simpa [Real.rpow_natCast] using hrpow
    exact Nat.cast_le.mp hrpow_nat
  exact exists_isAddFreimanIso_int_of_two_pow_le_minFac Z hpow

/-- **Lev's rectification theorem** over `ℕ`: any finite subset `Z` of a finite abelian group `G`
satisfying `(#Z : ℝ) ≤ Real.logb 2 (Nat.minFac (Fintype.card G))` is Freiman `2`-isomorphic to a
finite subset of `ℕ`. -/
theorem exists_isAddFreimanIso_nat_of_card_le_log2_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] (Z : Finset G)
    (hZ : (#Z : ℝ) ≤ Real.logb 2 (Nat.minFac (Fintype.card G))) :
    ∃ (Z' : Finset ℕ) (φ : G → ℕ), IsAddFreimanIso 2 (Z : Set G) (Z' : Set ℕ) φ := by
  obtain ⟨Z', φ, hφ⟩ := exists_isAddFreimanIso_int_of_card_le_log2_minFac Z hZ
  by_cases hne : Z.Nonempty
  · have hZ'ne : Z'.Nonempty := by
      obtain ⟨a, ha⟩ := hne
      exact ⟨φ a, hφ.bijOn.mapsTo ha⟩
    set m : ℤ := Z'.min' hZ'ne
    let ψ : G → ℕ := fun g ↦ (φ g - m).toNat
    let Z'' : Finset ℕ := Z'.image fun n ↦ (n - m).toNat
    have hm_le : ∀ x ∈ Z, m ≤ φ x := fun x hx ↦ Finset.min'_le Z' (φ x) (hφ.bijOn.mapsTo hx)
    have hψ_cast : ∀ x ∈ Z, (ψ x : ℤ) = φ x - m := fun x hx ↦
      Int.toNat_of_nonneg (sub_nonneg.mpr (hm_le x hx))
    refine ⟨Z'', ψ, (isAddFreimanIso_two).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
    · intro x hx
      simp only [Finset.mem_coe, Z'', Finset.mem_image]
      exact ⟨φ x, hφ.bijOn.mapsTo hx, rfl⟩
    · intro x₁ hx₁ x₂ hx₂ hxeq
      have hcast : (ψ x₁ : ℤ) = (ψ x₂ : ℤ) := congrArg (Nat.cast : ℕ → ℤ) hxeq
      rw [hψ_cast x₁ hx₁, hψ_cast x₂ hx₂] at hcast
      exact hφ.bijOn.injOn hx₁ hx₂ (sub_left_inj.mp hcast)
    · intro y hy
      simp only [Finset.mem_coe, Z'', Finset.mem_image] at hy
      obtain ⟨n, hnZ', rfl⟩ := hy
      obtain ⟨x, hxZ, rfl⟩ := hφ.bijOn.surjOn hnZ'
      exact ⟨x, hxZ, rfl⟩
    · intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄
      have h12 : (ψ x₁ + ψ x₂ = ψ x₃ + ψ x₄) ↔
          ((ψ x₁ : ℤ) + (ψ x₂ : ℤ) = (ψ x₃ : ℤ) + (ψ x₄ : ℤ)) := by
        exact_mod_cast Iff.rfl
      rw [h12, hψ_cast x₁ hx₁, hψ_cast x₂ hx₂, hψ_cast x₃ hx₃, hψ_cast x₄ hx₄]
      have htrans : (φ x₁ - m) + (φ x₂ - m) = (φ x₃ - m) + (φ x₄ - m) ↔
          φ x₁ + φ x₂ = φ x₃ + φ x₄ := by
        omega
      rw [htrans]
      exact hφ.add_eq_add hx₁ hx₂ hx₃ hx₄
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨∅, fun _ ↦ 0, by simp⟩

/-- **Bedert's simultaneous unique-sum subset choice lemma**: for any subset `S` of a finite
abelian group `G` with `(#S : ℝ) ≤ Real.logb 2 (Nat.minFac (Fintype.card G))`, one can assign
`s X ∈ X` to every nonempty `X ⊆ S` such that `x + y = s X + s Y` (`x ∈ X`, `y ∈ Y`) implies
`x = s X` and `y = s Y`. -/
theorem exists_choice_unique_sum_of_card_le_log2_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] (S : Finset G)
    (hS : (#S : ℝ) ≤ Real.logb 2 (Nat.minFac (Fintype.card G))) :
    ∃ s : Finset G → G,
      (∀ X ⊆ S, X.Nonempty → s X ∈ X) ∧
      (∀ X ⊆ S, X.Nonempty → ∀ Y ⊆ S, Y.Nonempty →
        ∀ x ∈ X, ∀ y ∈ Y, x + y = s X + s Y → x = s X ∧ y = s Y) := by
  classical
  obtain ⟨Z', φ, hφ⟩ := exists_isAddFreimanIso_nat_of_card_le_log2_minFac S hS
  let s : Finset G → G := fun X ↦
    if h : X ⊆ S ∧ X.Nonempty then
      Classical.choose (Finset.mem_image.mp (Finset.max'_mem (X.image φ) (h.2.image φ)))
    else 0
  have hs_val : ∀ X (hXS : X ⊆ S) (hXne : X.Nonempty),
      s X = Classical.choose (Finset.mem_image.mp (Finset.max'_mem (X.image φ) (hXne.image φ))) :=
    fun X hXS hXne ↦ by simp only [s, hXS, hXne, and_self, ↓reduceDIte]
  have hs_mem : ∀ X ⊆ S, X.Nonempty → s X ∈ X := by
    intro X hXS hXne
    rw [hs_val X hXS hXne]
    exact (Classical.choose_spec
      (Finset.mem_image.mp (Finset.max'_mem (X.image φ) (hXne.image φ)))).1
  have hs_max : ∀ X ⊆ S, X.Nonempty → ∀ x ∈ X, φ x ≤ φ (s X) := by
    intro X hXS hXne x hx
    rw [hs_val X hXS hXne]
    have hspec := (Classical.choose_spec
      (Finset.mem_image.mp (Finset.max'_mem (X.image φ) (hXne.image φ)))).2
    rw [hspec]
    exact Finset.le_max' (X.image φ) (φ x) (Finset.mem_image_of_mem φ hx)
  refine ⟨s, hs_mem, fun X hXS hXne Y hYS hYne x hx y hy hsum ↦ ?_⟩
  have hsXS : s X ∈ S := hXS (hs_mem X hXS hXne)
  have hsYS : s Y ∈ S := hYS (hs_mem Y hYS hYne)
  have hφsum : φ x + φ y = φ (s X) + φ (s Y) :=
    (hφ.add_eq_add (hXS hx) (hYS hy) hsXS hsYS).mpr hsum
  have hxle : φ x ≤ φ (s X) := hs_max X hXS hXne x hx
  have hyle : φ y ≤ φ (s Y) := hs_max Y hYS hYne y hy
  have hφx : φ x = φ (s X) := by omega
  have hφy : φ y = φ (s Y) := by omega
  exact ⟨hφ.bijOn.injOn (hXS hx) hsXS hφx, hφ.bijOn.injOn (hYS hy) hsYS hφy⟩

end Finset

namespace ZMod

/-- **Bilu–Lev–Ruzsa rectification in prime cyclic groups**: any subset `Z` of `ZMod p` (with `p`
prime) satisfying `(#Z : ℝ) ≤ Real.logb 2 p` is Freiman `2`-isomorphic to a finite subset of `ℤ`. -/
theorem exists_isAddFreimanIso_int_of_card_le_log2
    {p : ℕ} [Fact p.Prime] (Z : Finset (ZMod p)) (hZ : (#Z : ℝ) ≤ Real.logb 2 p) :
    ∃ (Z' : Finset ℤ) (φ : ZMod p → ℤ), IsAddFreimanIso 2 (Z : Set (ZMod p)) (Z' : Set ℤ) φ := by
  have hp : p.Prime := Fact.out
  have hne0 : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hminFac : Nat.minFac (Fintype.card (ZMod p)) = p := by
    rw [hcard]
    exact hp.minFac_eq
  have hZ' : (#Z : ℝ) ≤ Real.logb 2 (Nat.minFac (Fintype.card (ZMod p))) := by
    rwa [hminFac]
  exact Finset.exists_isAddFreimanIso_int_of_card_le_log2_minFac Z hZ'

/-- **Sharpness witness**: `{0, 1, 2, 4} ⊆ ZMod 7` is not Freiman `2`-isomorphic to any finite
subset of `ℤ`. -/
theorem not_isAddFreimanIso_int_seven :
    ¬ ∃ (Z' : Finset ℤ) (φ : ZMod 7 → ℤ),
      IsAddFreimanIso 2 (({0, 1, 2, 4} : Finset (ZMod 7)) : Set (ZMod 7)) (Z' : Set ℤ) φ := by
  rintro ⟨Z', φ, hφ⟩
  have h0 : (0 : ZMod 7) ∈ ({0, 1, 2, 4} : Finset (ZMod 7)) := by decide
  have h1 : (1 : ZMod 7) ∈ ({0, 1, 2, 4} : Finset (ZMod 7)) := by decide
  have h2 : (2 : ZMod 7) ∈ ({0, 1, 2, 4} : Finset (ZMod 7)) := by decide
  have h4 : (4 : ZMod 7) ∈ ({0, 1, 2, 4} : Finset (ZMod 7)) := by decide
  have eq1 : φ 0 + φ 2 = φ 1 + φ 1 := (hφ.add_eq_add h0 h2 h1 h1).mpr (by decide)
  have eq2 : φ 0 + φ 4 = φ 2 + φ 2 := (hφ.add_eq_add h0 h4 h2 h2).mpr (by decide)
  have eq3 : φ 0 + φ 1 = φ 4 + φ 4 := (hφ.add_eq_add h0 h1 h4 h4).mpr (by decide)
  have hφ01 : φ 0 = φ 1 := by omega
  have h01 : (0 : ZMod 7) = 1 := hφ.bijOn.injOn h0 h1 hφ01
  exact absurd h01 (by decide)

end ZMod
