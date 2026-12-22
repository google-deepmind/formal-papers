module

public import PaperLib.Algebra.Lie.LyndonShirshov.LieContexts

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic.NoncommRing

/-!
# Singleton Gröbner–Shirshov Bridge and Shirshov Context Reduction

This module establishes the associative expansion and singleton reduction machinery linking Lie
contexts and special normal `S`-words in `FreeLieAlgebra R X` to `MonoidAlgebra R (FreeMonoid X)`:

1. **Associative context expansion**
   (`FreeLieAlgebra.toMonoidAlgebra_evalCtx_sub_mem_shirshovModLT`): expansion of
   `toMonoidAlgebra R (evalCtx R ctx s)` modulo `MonoidAlgebra.shirshovModLT` into a two-sided
   `a * s * b` term plus strictly lower `DegLex` terms via Chen–Fox–Lyndon and Shirshov
   special-context brackets.
2. **Singleton Gröbner–Shirshov property**
   (`FreeLieAlgebra.isGrobnerShirshovBasis_singleton_toMonoidAlgebra`): any monic Lie polynomial
   `s` generates a singleton associative Gröbner–Shirshov basis `{toMonoidAlgebra R s}` by
   bifix-freeness of ALSW leading words.
3. **Shirshov context reduction**
   (`FreeLieAlgebra.mem_span_specialNormalWord_of_mem_lieSpan_singleton`,
   `FreeLieAlgebra.toMonoidAlgebra_mem_shirshovModLT_of_mem_lieTrivialMod`): reduction of every
   element in `LieSubmodule.lieSpan R _ {s}` to special normal `{s}`-words and lifting of
   `lieTrivialMod R S w` into `MonoidAlgebra.shirshovModLT`.

## Main declarations

- `FreeLieAlgebra.isALSW_of_overlap_leadingWords`,
  `FreeLieAlgebra.toMonoidAlgebra_evalCtx_sub_mem_shirshovModLT`,
  `FreeLieAlgebra.toMonoidAlgebra_evalCtx_eq_add_sum_of_isShirshovCtx`,
  `FreeLieAlgebra.coeff_toMonoidAlgebra_evalCtx_of_isShirshovCtx`.
- `FreeLieAlgebra.isNormalSWord_of_isShirshovCtx`,
  `FreeLieAlgebra.leadingWord_toMonoidAlgebra_specialNormalWord`,
  `FreeLieAlgebra.isMonicPoly_toMonoidAlgebra_specialNormalWord`,
  `FreeLieAlgebra.isNormalSWord_shirshovSpecialCtx`.
- `FreeLieAlgebra.isGrobnerShirshovBasis_singleton_toMonoidAlgebra`,
  `FreeLieAlgebra.exists_leadingWord_eq_of_mem_twoSidedIdeal_singleton`,
  `FreeLieAlgebra.mem_span_specialNormalWord_of_mem_lieSpan_singleton`,
  `FreeLieAlgebra.mem_lieTrivialMod_singleton_of_leadingWord_lt`,
  `FreeLieAlgebra.toMonoidAlgebra_evalCtx_mem_shirshovModLT_of_isNormalSWord`,
  `FreeLieAlgebra.toMonoidAlgebra_mem_shirshovModLT_of_mem_lieTrivialMod`.

## References

* Yuqun Chen, Yu Li, Qingyan Tang, *Gröbner-Shirshov bases for some Lie algebras*,
  arXiv:1305.4546 (2013) (source licensed under CC-PDDC).
-/

public section

namespace FreeLieAlgebra

/-! ### Singleton-GSB bridge and Shirshov context reduction -/

section SingletonContextReduction

open scoped FreeMonoid.DegLex

/-- Under `open scoped FreeMonoid.DegLex`, strict comparison on `FreeMonoid X` matches
`FreeMonoid.toDegLex` comparison. -/
lemma degLex_lt_iff_toDegLex_lt {X : Type*} [LinearOrder X] {u v : FreeMonoid X} :
    u < v ↔ FreeMonoid.toDegLex u < FreeMonoid.toDegLex v := by
  rw [FreeMonoid.DegLex.freeMonoid_lt_iff, FreeMonoid.DegLex.lt_iff]
  simp only [FreeMonoid.ofDegLex_toDegLex]

private lemma degLex_mul_le_mul_both {X : Type*} [LinearOrder X] (a c : FreeMonoid X)
    {b b' : FreeMonoid X} (h : b ≤ b') : a * b * c ≤ a * b' * c :=
  h.eq_or_lt.elim (fun heq ↦ heq ▸ le_rfl)
    fun hlt ↦ (FreeMonoid.DegLex.freeMonoid_mul_lt_mul_both a c hlt).le

private lemma coeff_single_one_mul_mul_single_one {R X : Type*} [CommRing R]
    (p : MonoidAlgebra R (FreeMonoid X)) (a w b : FreeMonoid X) :
    (MonoidAlgebra.single a (1 : R) * p * MonoidAlgebra.single b 1).coeff (a * w * b) =
      p.coeff w := by
  classical
  have hsum : MonoidAlgebra.single a (1 : R) * p * MonoidAlgebra.single b 1 =
      p.coeff.sum fun u r ↦ MonoidAlgebra.single (a * u * b) r := by
    conv_lhs => rw [← p.sum_coeff_single]
    simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul, MonoidAlgebra.single_mul_single,
      one_mul, mul_one]
  rw [hsum, Finsupp.sum, MonoidAlgebra.coeff_sum, sum_apply, Finset.sum_eq_single w]
  · simp
  · intro u _ hne
    have hinj : a * u * b ≠ a * w * b := fun h ↦ hne (mul_left_cancel (mul_right_cancel h))
    simp [hinj]
  · intro hw; simp [Finsupp.notMem_support_iff.mp hw]

private lemma mem_support_single_one_mul_mul_single_one {R X : Type*} [CommRing R]
    {p : MonoidAlgebra R (FreeMonoid X)} {a b z : FreeMonoid X}
    (hz : z ∈ (MonoidAlgebra.single a (1 : R) * p * MonoidAlgebra.single b 1).coeff.support) :
    ∃ w ∈ p.coeff.support, z = a * w * b := by
  classical
  obtain ⟨x, hx, u₂, hu₂, rfl⟩ :=
    Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hz)
  obtain ⟨u₁, hu₁, w, hw, rfl⟩ :=
    Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hx)
  exact ⟨w, hw, by
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu₁),
      Finset.mem_singleton.mp (Finsupp.support_single_subset hu₂)]⟩

/-- Maps any element of `LieSubmodule.lieSpan R _ S` into
`TwoSidedIdeal.span (toMonoidAlgebra R '' S)`. -/
theorem toMonoidAlgebra_mem_twoSidedIdeal_span_of_mem_lieSpan {R : Type*} [CommRing R]
    {X : Type*} {S : Set (FreeLieAlgebra R X)} {h : FreeLieAlgebra R X}
    (hh : h ∈ LieSubmodule.lieSpan R (FreeLieAlgebra R X) S) :
    toMonoidAlgebra R h ∈ TwoSidedIdeal.span (toMonoidAlgebra R '' S) := by
  induction hh using LieSubmodule.lieSpan_induction with
  | mem x hx => exact TwoSidedIdeal.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact TwoSidedIdeal.zero_mem _
  | add _ _ _ _ ihx ihy => rw [map_add]; exact TwoSidedIdeal.add_mem _ ihx ihy
  | smul _ _ _ ihx =>
    rw [map_smul, Algebra.smul_def]; exact TwoSidedIdeal.mul_mem_left _ _ _ ihx
  | lie _ _ _ ihy =>
    rw [toMonoidAlgebra_lie]
    exact TwoSidedIdeal.sub_mem _ (TwoSidedIdeal.mul_mem_left _ _ _ ihy)
      (TwoSidedIdeal.mul_mem_right _ _ _ ihy)

/-- Any overlap `w = \bar f * b = a * \bar g` of two ALSW leading words is itself an ALSW. -/
theorem isALSW_of_overlap_leadingWords {R X : Type*} [CommRing R] [LinearOrder X]
    {f g : FreeLieAlgebra R X} (hf : toMonoidAlgebra R f ≠ 0) (hg : toMonoidAlgebra R g ≠ 0)
    {w a b : FreeMonoid X} (hw₁ : w = (toMonoidAlgebra R f).leadingWord hf * b)
    (hw₂ : w = a * (toMonoidAlgebra R g).leadingWord hg)
    (hlen : w.toList.length < ((toMonoidAlgebra R f).leadingWord hf).toList.length +
      ((toMonoidAlgebra R g).leadingWord hg).toList.length) :
    FreeMonoid.IsALSW w := by
  have hf_al := isALSW_leadingWord_toMonoidAlgebra (fun h0 ↦ hf (by rw [h0, map_zero])) hf
  have hg_al := isALSW_leadingWord_toMonoidAlgebra (fun h0 ↦ hg (by rw [h0, map_zero])) hg
  by_cases ha : a = 1
  · subst ha; rw [hw₂, one_mul]; exact hg_al
  · by_cases hb : b = 1
    · subst hb; rw [hw₁, mul_one]; exact hf_al
    · have hal : a.toList.length ≤ ((toMonoidAlgebra R f).leadingWord hf).toList.length := by
        have h := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hw₂
        simp only [FreeMonoid.toList_mul, List.length_append] at h hlen; omega
      obtain ⟨u, hfu, hgu⟩ := FreeMonoid.split_of_mul_eq_mul_le (hw₂.symm.trans hw₁) hal
      have hu : u ≠ 1 := by
        rintro rfl; rw [mul_one] at hfu
        have h := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hw₂
        rw [← hfu] at h; simp only [FreeMonoid.toList_mul, List.length_append] at h hlen; omega
      exact (hw₁ ▸ hfu ▸ FreeMonoid.isALSW_overlap (hfu ▸ hf_al) (hgu ▸ hg_al) ha hu hb)

private noncomputable def shirshovHomModLT (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (s : FreeLieAlgebra R X) (u w : FreeMonoid X) :
    Submodule R (MonoidAlgebra R (FreeMonoid X)) :=
  Submodule.span R { p | ∃ u' v' : FreeMonoid X,
    (u' * u * v').toList.length = w.toList.length ∧
    FreeMonoid.toShirshovLex (u' * u * v') < FreeMonoid.toShirshovLex w ∧
    p = MonoidAlgebra.single u' 1 * toMonoidAlgebra R s * MonoidAlgebra.single v' 1 }

private lemma shirshovHomModLT_le_shirshovModLT {R X : Type*} [CommRing R] [LinearOrder X]
    (s : FreeLieAlgebra R X) (hs : toMonoidAlgebra R s ≠ 0) (w : FreeMonoid X) :
    shirshovHomModLT R s ((toMonoidAlgebra R s).leadingWord hs) w ≤
      MonoidAlgebra.shirshovModLT R {toMonoidAlgebra R s} w := by
  rw [shirshovHomModLT, MonoidAlgebra.shirshovModLT_def, Submodule.span_le]
  rintro _ ⟨u', v', hlen, hsh, rfl⟩
  refine Submodule.subset_span ⟨toMonoidAlgebra R s, rfl, hs, u', v', ?_, rfl⟩
  rw [degLex_lt_iff_toDegLex_lt, FreeMonoid.toDegLex_lt_iff_length_or_shirshovLex]
  exact Or.inr ⟨hlen, hsh⟩

private lemma toDegLex_mul_le_mul_of_le {X : Type*} [LinearOrder X] {a b c d : FreeMonoid X}
    (hac : FreeMonoid.toDegLex a ≤ FreeMonoid.toDegLex c)
    (hbd : FreeMonoid.toDegLex b ≤ FreeMonoid.toDegLex d) :
    FreeMonoid.toDegLex (a * b) ≤ FreeMonoid.toDegLex (c * d) := by
  have h1 : FreeMonoid.toDegLex (a * b) ≤ FreeMonoid.toDegLex (c * b) :=
    hac.eq_or_lt.elim (fun h ↦ by rw [FreeMonoid.toDegLex.injective h])
      fun h ↦ by simpa only [map_mul] using
        (FreeMonoid.DegLex.mul_lt_mul_right h (FreeMonoid.toDegLex b)).le
  have h2 : FreeMonoid.toDegLex (c * b) ≤ FreeMonoid.toDegLex (c * d) :=
    hbd.eq_or_lt.elim (fun h ↦ by rw [FreeMonoid.toDegLex.injective h])
      fun h ↦ by simpa only [map_mul] using
        (FreeMonoid.DegLex.mul_lt_mul_left h (FreeMonoid.toDegLex c)).le
  exact h1.trans h2

private lemma sum_mul_hom_mem {R X : Type*} [CommRing R] [LinearOrder X]
    {s : FreeLieAlgebra R X} {u l r w : FreeMonoid X}
    {A q : MonoidAlgebra R (FreeMonoid X)} (hq : q ∈ shirshovHomModLT R s u r)
    (hA : ∀ z ∈ A.coeff.support,
      z.toList.length = l.toList.length ∧ FreeMonoid.toShirshovLex z ≤ FreeMonoid.toShirshovLex l)
    (hw_len : (l * r).toList.length = w.toList.length)
    (hw_sh : FreeMonoid.toShirshovLex (l * r) ≤ FreeMonoid.toShirshovLex w) :
    A * q ∈ shirshovHomModLT R s u w := by
  rw [show A * q = A.coeff.sum (fun z c ↦ c • (MonoidAlgebra.single z 1 * q)) by
    conv_lhs => rw [← A.sum_coeff_single]
    simp only [Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [show MonoidAlgebra.single z (A.coeff z) = A.coeff z • MonoidAlgebra.single z 1 by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_mul_assoc]]
  refine Submodule.sum_mem _ fun z hz ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨hlen, hsh⟩ := hA z hz
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact add_mem hx hy)
    (fun c _ _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx) hq
  rintro _ ⟨u', v', hu_len, hu_sh, rfl⟩
  have hlen1 : (z * (u' * u * v')).toList.length = w.toList.length := by
    simp only [FreeMonoid.toList_mul, List.length_append] at hw_len hu_len hlen ⊢; omega
  have h1 : FreeMonoid.toDegLex (z * (u' * u * v')) < FreeMonoid.toDegLex (z * r) := by
    simpa only [map_mul] using FreeMonoid.DegLex.mul_lt_mul_left
      (FreeMonoid.toDegLex_lt_iff_length_or_shirshovLex.mpr (Or.inr ⟨hu_len, hu_sh⟩))
      (FreeMonoid.toDegLex z)
  have h2 := toDegLex_mul_le_mul_of_le
    ((FreeMonoid.toDegLex_le_iff_toShirshovLex_le_of_length_eq hlen).mpr hsh) (b := r) le_rfl
  have h3 := FreeMonoid.toDegLex_le_iff_length_or_shirshovLex.mpr (Or.inr ⟨hw_len, hw_sh⟩)
  exact Submodule.subset_span ⟨z * u', v', by simpa only [mul_assoc] using hlen1, by
    simpa only [mul_assoc] using (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq hlen1).mp
      ((h1.trans_le h2).trans_le h3),
    by simp only [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]⟩

private lemma hom_mul_sum_mem {R X : Type*} [CommRing R] [LinearOrder X]
    {s : FreeLieAlgebra R X} {u l r w : FreeMonoid X}
    {B q : MonoidAlgebra R (FreeMonoid X)} (hq : q ∈ shirshovHomModLT R s u l)
    (hB : ∀ z ∈ B.coeff.support,
      z.toList.length = r.toList.length ∧ FreeMonoid.toShirshovLex z ≤ FreeMonoid.toShirshovLex r)
    (hw_len : (l * r).toList.length = w.toList.length)
    (hw_sh : FreeMonoid.toShirshovLex (l * r) ≤ FreeMonoid.toShirshovLex w) :
    q * B ∈ shirshovHomModLT R s u w := by
  rw [show q * B = B.coeff.sum (fun z c ↦ c • (q * MonoidAlgebra.single z 1)) by
    conv_lhs => rw [← B.sum_coeff_single]
    simp only [Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [show MonoidAlgebra.single z (B.coeff z) = B.coeff z • MonoidAlgebra.single z 1 by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], mul_smul_comm]]
  refine Submodule.sum_mem _ fun z hz ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨hlen, hsh⟩ := hB z hz
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact add_mem hx hy)
    (fun c _ _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) hq
  rintro _ ⟨u', v', hu_len, hu_sh, rfl⟩
  have hlen1 : ((u' * u * v') * z).toList.length = w.toList.length := by
    simp only [FreeMonoid.toList_mul, List.length_append] at hw_len hu_len hlen ⊢; omega
  have h1 : FreeMonoid.toDegLex ((u' * u * v') * z) < FreeMonoid.toDegLex (l * z) := by
    simpa only [map_mul] using FreeMonoid.DegLex.mul_lt_mul_right
      (FreeMonoid.toDegLex_lt_iff_length_or_shirshovLex.mpr (Or.inr ⟨hu_len, hu_sh⟩))
      (FreeMonoid.toDegLex z)
  have h2 := toDegLex_mul_le_mul_of_le (a := l) le_rfl
    ((FreeMonoid.toDegLex_le_iff_toShirshovLex_le_of_length_eq hlen).mpr hsh)
  have h3 := FreeMonoid.toDegLex_le_iff_length_or_shirshovLex.mpr (Or.inr ⟨hw_len, hw_sh⟩)
  exact Submodule.subset_span ⟨u', v' * z, by simpa only [mul_assoc] using hlen1, by
    simpa only [mul_assoc] using (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq hlen1).mp
      ((h1.trans_le h2).trans_le h3),
    by simp only [mul_assoc, MonoidAlgebra.single_mul_single, one_mul]⟩

private lemma sum_mul_M_mem_hom {R X : Type*} [CommRing R] [LinearOrder X]
    {s : FreeLieAlgebra R X} {u a b l w : FreeMonoid X} {A : MonoidAlgebra R (FreeMonoid X)}
    (hA : ∀ z ∈ A.coeff.support, z.toList.length = l.toList.length ∧
      FreeMonoid.toShirshovLex z ≤ FreeMonoid.toShirshovLex l)
    (hl : (l * (a * u * b)).toList.length = w.toList.length)
    (hstrict : FreeMonoid.toDegLex (l * (a * u * b)) < FreeMonoid.toDegLex w ∨
      (FreeMonoid.toDegLex (l * (a * u * b)) ≤ FreeMonoid.toDegLex w ∧
        ∀ z ∈ A.coeff.support, FreeMonoid.toShirshovLex z < FreeMonoid.toShirshovLex l)) :
    A * (MonoidAlgebra.single a 1 * toMonoidAlgebra R s * MonoidAlgebra.single b 1) ∈
      shirshovHomModLT R s u w := by
  rw [show A * (MonoidAlgebra.single a (1 : R) * toMonoidAlgebra R s * MonoidAlgebra.single b 1) =
      A.coeff.sum (fun z c ↦
        c • (MonoidAlgebra.single (z * a) 1 * toMonoidAlgebra R s * MonoidAlgebra.single b 1)) by
    conv_lhs => rw [← A.sum_coeff_single]
    simp only [Finsupp.sum, Finset.sum_mul, ← mul_assoc]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [show MonoidAlgebra.single z (A.coeff z) = A.coeff z • MonoidAlgebra.single z 1 by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, MonoidAlgebra.single_mul_single, one_mul]]
  refine Submodule.sum_mem _ fun z hz ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨hlen, hsh⟩ := hA z hz
  have hlen_tot : (z * (a * u * b)).toList.length = w.toList.length := by
    simp only [FreeMonoid.toList_mul, List.length_append, hlen] at hl ⊢; exact hl
  have hdeg : FreeMonoid.toDegLex (z * (a * u * b)) < FreeMonoid.toDegLex w := by
    rcases hstrict with hlt | ⟨hle, hltA⟩
    · exact (toDegLex_mul_le_mul_of_le
        ((FreeMonoid.toDegLex_le_iff_toShirshovLex_le_of_length_eq hlen).mpr hsh)
        (b := a * u * b) le_rfl).trans_lt hlt
    · have h1 := (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq hlen).mpr (hltA z hz)
      have h2 : FreeMonoid.toDegLex (z * (a * u * b)) <
          FreeMonoid.toDegLex (l * (a * u * b)) := by
        simpa only [map_mul] using FreeMonoid.DegLex.mul_lt_mul_right h1
          (FreeMonoid.toDegLex (a * u * b))
      exact h2.trans_le hle
  exact Submodule.subset_span ⟨z * a, b, by simpa only [mul_assoc] using hlen_tot, by
    simpa only [mul_assoc] using
      (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq hlen_tot).mp hdeg, rfl⟩

private lemma M_mul_sum_mem_hom {R X : Type*} [CommRing R] [LinearOrder X]
    {s : FreeLieAlgebra R X} {u a b r w : FreeMonoid X} {B : MonoidAlgebra R (FreeMonoid X)}
    (hB : ∀ z ∈ B.coeff.support, z.toList.length = r.toList.length ∧
      FreeMonoid.toShirshovLex z ≤ FreeMonoid.toShirshovLex r)
    (hl : ((a * u * b) * r).toList.length = w.toList.length)
    (hstrict : FreeMonoid.toDegLex ((a * u * b) * r) < FreeMonoid.toDegLex w ∨
      (FreeMonoid.toDegLex ((a * u * b) * r) ≤ FreeMonoid.toDegLex w ∧
        ∀ z ∈ B.coeff.support, FreeMonoid.toShirshovLex z < FreeMonoid.toShirshovLex r)) :
    (MonoidAlgebra.single a 1 * toMonoidAlgebra R s * MonoidAlgebra.single b 1) * B ∈
      shirshovHomModLT R s u w := by
  rw [show (MonoidAlgebra.single a (1 : R) * toMonoidAlgebra R s * MonoidAlgebra.single b 1) * B =
      B.coeff.sum (fun z c ↦
        c • (MonoidAlgebra.single a 1 * toMonoidAlgebra R s * MonoidAlgebra.single (b * z) 1)) by
    conv_lhs => rw [← B.sum_coeff_single]
    simp only [Finsupp.sum, Finset.mul_sum, mul_assoc]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [show MonoidAlgebra.single z (B.coeff z) = B.coeff z • MonoidAlgebra.single z 1 by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
        mul_smul_comm, mul_smul_comm, mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul]]
  refine Submodule.sum_mem _ fun z hz ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨hlen, hsh⟩ := hB z hz
  have hlen_tot : (a * u * b * z).toList.length = w.toList.length := by
    simp only [FreeMonoid.toList_mul, List.length_append, hlen] at hl ⊢; exact hl
  have hdeg : FreeMonoid.toDegLex (a * u * b * z) < FreeMonoid.toDegLex w := by
    rcases hstrict with hlt | ⟨hle, hltB⟩
    · exact (toDegLex_mul_le_mul_of_le (a := a * u * b) le_rfl
        ((FreeMonoid.toDegLex_le_iff_toShirshovLex_le_of_length_eq hlen).mpr hsh)).trans_lt hlt
    · have h1 := (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq hlen).mpr (hltB z hz)
      have h2 : FreeMonoid.toDegLex (a * u * b * z) < FreeMonoid.toDegLex (a * u * b * r) := by
        simpa only [map_mul] using FreeMonoid.DegLex.mul_lt_mul_left h1
          (FreeMonoid.toDegLex (a * u * b))
      exact h2.trans_le hle
  exact Submodule.subset_span ⟨a, b * z, by simpa only [mul_assoc] using hlen_tot, by
    simpa only [mul_assoc] using
      (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq hlen_tot).mp hdeg, rfl⟩

private lemma word_support_bounds {R X : Type*} [CommRing R] [LinearOrder X]
    {t : FreeMagma X} (ht : t.IsNLSW) {z : FreeMonoid X}
    (hz : z ∈ (toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t)).coeff.support) :
    z.toList.length = t.yield.toList.length ∧
      FreeMonoid.toShirshovLex z ≤ FreeMonoid.toShirshovLex t.yield :=
  ⟨length_eq_of_mem_support_toMonoidAlgebra_word R t hz,
    toShirshovLex_le_of_mem_support_toMonoidAlgebra_word R ht.isLexDescending hz⟩

private lemma word_sub_single_bounds {R X : Type*} [CommRing R] [LinearOrder X]
    {t : FreeMagma X} (ht : t.IsNLSW) {z : FreeMonoid X}
    (hz : z ∈ (toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t) -
      MonoidAlgebra.single t.yield 1).coeff.support) :
    z.toList.length = t.yield.toList.length ∧
      FreeMonoid.toShirshovLex z < FreeMonoid.toShirshovLex t.yield := by
  have hz_ne : z ≠ t.yield := fun h ↦ Finsupp.mem_support_iff.mp hz
    (by simp [h, coeff_toMonoidAlgebra_word_self R ht.isLexDescending])
  have hzW : z ∈ (toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t)).coeff.support :=
    (Finset.mem_union.mp (Finsupp.support_sub hz)).elim id fun h ↦
      False.elim (hz_ne (Finset.mem_singleton.mp (Finsupp.support_single_subset h)))
  exact ⟨length_eq_of_mem_support_toMonoidAlgebra_word R t hzW,
    toShirshovLex_lt_of_mem_support_toMonoidAlgebra_word R ht.isLexDescending hzW hz_ne⟩

private lemma evalCtx_hom_expansion_aux {R X : Type*} [CommRing R] [LinearOrder X]
    (s : FreeLieAlgebra R X) (u : FreeMonoid X) :
    ∀ ctx : List (Bool × FreeMagma X), FreeMonoid.IsShirshovCtx u ctx →
      let p := FreeMonoid.ctxYield ctx
      toMonoidAlgebra R (evalCtx R ctx s) -
          MonoidAlgebra.single p.1 1 * toMonoidAlgebra R s * MonoidAlgebra.single p.2 1 ∈
        shirshovHomModLT R s u (p.1 * u * p.2)
  | [], _ => by simp [evalCtx_nil, ← MonoidAlgebra.one_def]
  | (false, sib) :: rest, hctx => by
    rw [FreeMonoid.isShirshovCtx_cons_false] at hctx
    rcases hctx with ⟨hsib, hrest, hlt⟩
    have ih := evalCtx_hom_expansion_aux s u rest hrest
    set p := FreeMonoid.ctxYield rest; set y := p.1 * u * p.2; set l := sib.yield
    have hly_al := FreeMonoid.isALSW_mul_of_lt hsib.isALSW hrest.isALSW hlt
    have hyl_lt_ly : FreeMonoid.toShirshovLex (y * l) < FreeMonoid.toShirshovLex (l * y) :=
      (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq (by
        simp [y, FreeMonoid.toList_mul]; omega)).mp
        ((FreeMonoid.isALSW_iff.mp hly_al).2 l y hsib.isALSW.ne_one hrest.isALSW.ne_one rfl)
    have hyl_deg := (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq
      (by simp [y, FreeMonoid.toList_mul]; omega)).mpr hyl_lt_ly
    set W := toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R sib)
    set E := toMonoidAlgebra R (evalCtx R rest s)
    set M := MonoidAlgebra.single p.1 (1 : R) * toMonoidAlgebra R s * MonoidAlgebra.single p.2 1
    set q := E - M; set W₀ := W - MonoidAlgebra.single l 1
    have hdecomp : toMonoidAlgebra R (evalCtx R ((false, sib) :: rest) s) -
        MonoidAlgebra.single (l * p.1) 1 * toMonoidAlgebra R s * MonoidAlgebra.single p.2 1 =
        W₀ * M + W * q - M * W - q * W := by
      rw [evalCtx_cons_false, toMonoidAlgebra_lie, show MonoidAlgebra.single (l * p.1) (1 : R) *
        toMonoidAlgebra R s * MonoidAlgebra.single p.2 1 = MonoidAlgebra.single l 1 * M by
        simp only [M, ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]]
      have hE : E = M + q := by simp [q]
      change W * E - E * W - MonoidAlgebra.single l 1 * M = W₀ * M + W * q - M * W - q * W
      rw [hE]; dsimp only [W₀, q]; noncomm_ring
    rw [FreeMonoid.ctxYield_cons_false]
    change toMonoidAlgebra R (evalCtx R ((false, sib) :: rest) s) -
        MonoidAlgebra.single (l * p.1) 1 * toMonoidAlgebra R s * MonoidAlgebra.single p.2 1 ∈
      shirshovHomModLT R s u (l * p.1 * u * p.2)
    rw [hdecomp, show l * p.1 * u * p.2 = l * y by simp [y, mul_assoc]]
    refine sub_mem (sub_mem (add_mem ?_ ?_) ?_) ?_
    · exact sum_mul_M_mem_hom (fun z hz ↦ ⟨(word_sub_single_bounds hsib hz).1,
        (word_sub_single_bounds hsib hz).2.le⟩) rfl (Or.inr ⟨le_rfl, fun z hz ↦
          (word_sub_single_bounds hsib hz).2⟩)
    · exact sum_mul_hom_mem ih (fun z hz ↦ word_support_bounds hsib hz) rfl le_rfl
    · exact M_mul_sum_mem_hom (fun z hz ↦ word_support_bounds hsib hz)
        (by simp [y, l, FreeMonoid.toList_mul]; omega) (Or.inl hyl_deg)
    · exact hom_mul_sum_mem ih (fun z hz ↦ word_support_bounds hsib hz)
        (by simp [y, l, FreeMonoid.toList_mul]; omega) hyl_lt_ly.le
  | (true, sib) :: rest, hctx => by
    rw [FreeMonoid.isShirshovCtx_cons_true] at hctx
    rcases hctx with ⟨hsib, hrest, hlt⟩
    have ih := evalCtx_hom_expansion_aux s u rest hrest
    set p := FreeMonoid.ctxYield rest; set y := p.1 * u * p.2; set r := sib.yield
    have hyr_al := FreeMonoid.isALSW_mul_of_lt hrest.isALSW hsib.isALSW hlt
    have hry_lt_yr : FreeMonoid.toShirshovLex (r * y) < FreeMonoid.toShirshovLex (y * r) :=
      (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq (by
        simp [y, FreeMonoid.toList_mul]; omega)).mp
        ((FreeMonoid.isALSW_iff.mp hyr_al).2 y r hrest.isALSW.ne_one hsib.isALSW.ne_one rfl)
    have hry_deg := (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq
      (by simp [y, FreeMonoid.toList_mul]; omega)).mpr hry_lt_yr
    set W := toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R sib)
    set E := toMonoidAlgebra R (evalCtx R rest s)
    set M := MonoidAlgebra.single p.1 (1 : R) * toMonoidAlgebra R s * MonoidAlgebra.single p.2 1
    set q := E - M; set W₀ := W - MonoidAlgebra.single r 1
    have hdecomp : toMonoidAlgebra R (evalCtx R ((true, sib) :: rest) s) -
        MonoidAlgebra.single p.1 1 * toMonoidAlgebra R s * MonoidAlgebra.single (p.2 * r) 1 =
        M * W₀ + q * W - W * M - W * q := by
      rw [evalCtx_cons_true, toMonoidAlgebra_lie, show MonoidAlgebra.single p.1 (1 : R) *
        toMonoidAlgebra R s * MonoidAlgebra.single (p.2 * r) 1 = M * MonoidAlgebra.single r 1 by
        simp only [M, mul_assoc, MonoidAlgebra.single_mul_single, one_mul]]
      have hE : E = M + q := by simp [q]
      change E * W - W * E - M * MonoidAlgebra.single r 1 = M * W₀ + q * W - W * M - W * q
      rw [hE]; dsimp only [W₀, q]; noncomm_ring
    rw [FreeMonoid.ctxYield_cons_true]
    change toMonoidAlgebra R (evalCtx R ((true, sib) :: rest) s) -
        MonoidAlgebra.single p.1 1 * toMonoidAlgebra R s * MonoidAlgebra.single (p.2 * r) 1 ∈
      shirshovHomModLT R s u (p.1 * u * (p.2 * r))
    rw [hdecomp, show p.1 * u * (p.2 * r) = y * r by simp [y, mul_assoc]]
    refine sub_mem (sub_mem (add_mem ?_ ?_) ?_) ?_
    · exact M_mul_sum_mem_hom (fun z hz ↦ ⟨(word_sub_single_bounds hsib hz).1,
        (word_sub_single_bounds hsib hz).2.le⟩) rfl (Or.inr ⟨le_rfl, fun z hz ↦
          (word_sub_single_bounds hsib hz).2⟩)
    · exact hom_mul_sum_mem ih (fun z hz ↦ word_support_bounds hsib hz) rfl le_rfl
    · exact sum_mul_M_mem_hom (fun z hz ↦ word_support_bounds hsib hz)
        (by simp [y, r, FreeMonoid.toList_mul]; omega) (Or.inl hry_deg)
    · exact sum_mul_hom_mem ih (fun z hz ↦ word_support_bounds hsib hz)
        (by simp [y, r, FreeMonoid.toList_mul]; omega) hry_lt_yr.le

/-- Associative expansion of `evalCtx R ctx s` on a Shirshov context modulo
`MonoidAlgebra.shirshovModLT`. -/
theorem toMonoidAlgebra_evalCtx_sub_mem_shirshovModLT {R X : Type*} [CommRing R] [LinearOrder X]
    {s : FreeLieAlgebra R X} (hs : toMonoidAlgebra R s ≠ 0) {ctx : List (Bool × FreeMagma X)}
    (hctx : FreeMonoid.IsShirshovCtx ((toMonoidAlgebra R s).leadingWord hs) ctx) :
    toMonoidAlgebra R (evalCtx R ctx s) -
        MonoidAlgebra.single (FreeMonoid.ctxYield ctx).1 1 * toMonoidAlgebra R s *
          MonoidAlgebra.single (FreeMonoid.ctxYield ctx).2 1 ∈
      MonoidAlgebra.shirshovModLT R {toMonoidAlgebra R s}
        ((FreeMonoid.ctxYield ctx).1 * (toMonoidAlgebra R s).leadingWord hs *
          (FreeMonoid.ctxYield ctx).2) :=
  shirshovHomModLT_le_shirshovModLT s hs _ (evalCtx_hom_expansion_aux s _ ctx hctx)

/-- Explicit finite linear-combination expansion of `toMonoidAlgebra R (evalCtx R ctx s)` on a
Shirshov context with all tail terms strictly below `(ctxYield ctx).1 * \bar s * (ctxYield ctx).2`
in `ShirshovLex` of equal word length. -/
theorem toMonoidAlgebra_evalCtx_eq_add_sum_of_isShirshovCtx {R X : Type*} [CommRing R]
    [LinearOrder X] {s : FreeLieAlgebra R X} (hs : toMonoidAlgebra R s ≠ 0)
    {ctx : List (Bool × FreeMagma X)}
    (hctx : FreeMonoid.IsShirshovCtx ((toMonoidAlgebra R s).leadingWord hs) ctx) :
    let u := (toMonoidAlgebra R s).leadingWord hs
    let a := (FreeMonoid.ctxYield ctx).1; let b := (FreeMonoid.ctxYield ctx).2
    ∃ l : List (R × FreeMonoid X × FreeMonoid X),
      (∀ t ∈ l, (t.2.1 * u * t.2.2).toList.length = (a * u * b).toList.length ∧
        FreeMonoid.toShirshovLex (t.2.1 * u * t.2.2) < FreeMonoid.toShirshovLex (a * u * b)) ∧
      toMonoidAlgebra R (evalCtx R ctx s) =
        MonoidAlgebra.single a 1 * toMonoidAlgebra R s * MonoidAlgebra.single b 1 +
          (l.map fun t ↦ t.1 • (MonoidAlgebra.single t.2.1 1 * toMonoidAlgebra R s *
            MonoidAlgebra.single t.2.2 1)).sum := by
  set u := (toMonoidAlgebra R s).leadingWord hs
  set a := (FreeMonoid.ctxYield ctx).1; set b := (FreeMonoid.ctxYield ctx).2
  have hmem : ∀ q ∈ shirshovHomModLT R s u (a * u * b),
      ∃ l : List (R × FreeMonoid X × FreeMonoid X),
        (∀ t ∈ l, (t.2.1 * u * t.2.2).toList.length = (a * u * b).toList.length ∧
          FreeMonoid.toShirshovLex (t.2.1 * u * t.2.2) < FreeMonoid.toShirshovLex (a * u * b)) ∧
        q = (l.map fun t ↦ t.1 • (MonoidAlgebra.single t.2.1 1 * toMonoidAlgebra R s *
          MonoidAlgebra.single t.2.2 1)).sum := by
    intro q hq
    refine Submodule.span_induction ?_ ⟨[], by simp, by simp⟩ ?_ ?_ hq
    · rintro _ ⟨u', v', hlen, hsh, rfl⟩
      refine ⟨[(1, u', v')], fun t ht ↦ ?_, by simp⟩
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨hlen, hsh⟩
    · rintro _ _ _ _ ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩
      exact ⟨l₁ ++ l₂, fun t ht ↦ (List.mem_append.mp ht).elim (hl₁ t) (hl₂ t), by simp⟩
    · rintro c _ _ ⟨l, hl, rfl⟩
      exact ⟨l.map fun t ↦ (c * t.1, t.2),
        fun t ht ↦ by rcases List.mem_map.mp ht with ⟨t', ht', rfl⟩; exact hl t' ht',
        by simp only [List.smul_sum, List.map_map, Function.comp_def, smul_smul]⟩
  obtain ⟨l, hl, hq⟩ := hmem _ (evalCtx_hom_expansion_aux s u ctx hctx)
  exact ⟨l, hl, eq_add_of_sub_eq' hq⟩

/-- Associative expansion of `specialNormalWord R s hs a b` into
`MonoidAlgebra.shirshovModLT`. -/
theorem toMonoidAlgebra_specialNormalWord_sub_mem_shirshovModLT {R X : Type*} [CommRing R]
    [LinearOrder X] {s : FreeLieAlgebra R X} (hs : toMonoidAlgebra R s ≠ 0)
    {a b : FreeMonoid X}
    (hw : FreeMonoid.IsALSW (a * (toMonoidAlgebra R s).leadingWord hs * b)) :
    toMonoidAlgebra R (specialNormalWord R s hs a b) -
        MonoidAlgebra.single a 1 * toMonoidAlgebra R s * MonoidAlgebra.single b 1 ∈
      MonoidAlgebra.shirshovModLT R {toMonoidAlgebra R s}
        (a * (toMonoidAlgebra R s).leadingWord hs * b) := by
  have hu := isALSW_leadingWord_toMonoidAlgebra (fun h0 ↦ hs (by rw [h0, map_zero])) hs
  rw [specialNormalWord_def]
  simpa only [FreeMonoid.ctxYield_shirshovSpecialCtx hw hu] using
    toMonoidAlgebra_evalCtx_sub_mem_shirshovModLT hs
      (FreeMonoid.isShirshovCtx_shirshovSpecialCtx hw hu)

private lemma lt_of_mem_support_of_mem_shirshovModLT {R X : Type*} [CommRing R] [LinearOrder X]
    {S : Set (MonoidAlgebra R (FreeMonoid X))} {w : FreeMonoid X}
    {p : MonoidAlgebra R (FreeMonoid X)} (hp : p ∈ MonoidAlgebra.shirshovModLT R S w) :
    ∀ z ∈ p.coeff.support, z < w := by
  refine MonoidAlgebra.shirshovModLT_induction
    (motive := fun q ↦ ∀ z ∈ q.coeff.support, z < w)
    (fun s₀ _ hs₀ a b hlt z hz ↦ ?_) (by simp)
    (fun x y hx hy z hz ↦ (Finset.mem_union.mp (Finsupp.support_add hz)).elim (hx z) (hy z))
    (fun c x hx z hz ↦ hx z (Finsupp.support_smul hz)) hp
  obtain ⟨v, hv, rfl⟩ := mem_support_single_one_mul_mul_single_one hz
  exact (degLex_mul_le_mul_both a b (s₀.le_leadingWord_of_mem_support hs₀ hv)).trans_lt hlt

/-- Coefficient `1` at `a * \bar s * b` and `DegLex` upper bound for `evalCtx R ctx s` on a
Shirshov context. -/
theorem coeff_toMonoidAlgebra_evalCtx_of_isShirshovCtx {R X : Type*} [CommRing R]
    [LinearOrder X] {s : FreeLieAlgebra R X} (hs_monic : (toMonoidAlgebra R s).IsMonicPoly)
    {ctx : List (Bool × FreeMagma X)}
    (hctx : FreeMonoid.IsShirshovCtx ((toMonoidAlgebra R s).leadingWord hs_monic.ne_zero) ctx) :
    let u := (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero
    let a := (FreeMonoid.ctxYield ctx).1; let b := (FreeMonoid.ctxYield ctx).2
    (toMonoidAlgebra R (evalCtx R ctx s)).coeff (a * u * b) = 1 ∧
      ∀ z ∈ (toMonoidAlgebra R (evalCtx R ctx s)).coeff.support, z ≤ a * u * b := by
  set hs := hs_monic.ne_zero; set u := (toMonoidAlgebra R s).leadingWord hs
  set a := (FreeMonoid.ctxYield ctx).1; set b := (FreeMonoid.ctxYield ctx).2
  set E := toMonoidAlgebra R (evalCtx R ctx s)
  set M := MonoidAlgebra.single a (1 : R) * toMonoidAlgebra R s * MonoidAlgebra.single b 1
  set q := E - M
  have hq := toMonoidAlgebra_evalCtx_sub_mem_shirshovModLT hs hctx
  have hE : E = M + q := by simp [q]
  have hq_zero : q.coeff (a * u * b) = 0 := by
    by_contra hne
    exact lt_irrefl _
      (lt_of_mem_support_of_mem_shirshovModLT hq _ (Finsupp.mem_support_iff.mpr hne))
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [hE, MonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply,
      coeff_single_one_mul_mul_single_one, ← MonoidAlgebra.leadingCoeff_def,
      hs_monic.leadingCoeff_eq_one hs, hq_zero, add_zero]
  · rw [hE] at hz
    rcases Finset.mem_union.mp (Finsupp.support_add hz) with hzM | hzq
    · obtain ⟨v, hv, rfl⟩ := mem_support_single_one_mul_mul_single_one hzM
      exact degLex_mul_le_mul_both a b ((toMonoidAlgebra R s).le_leadingWord_of_mem_support hs hv)
    · exact (lt_of_mem_support_of_mem_shirshovModLT hq z hzq).le

private lemma one_ne_zero_of_isMonicPoly {R X : Type*} [CommRing R] [LinearOrder X]
    {f : MonoidAlgebra R (FreeMonoid X)} (hf : f.IsMonicPoly) : (1 : R) ≠ 0 := by
  rw [← hf.leadingCoeff_eq_one hf.ne_zero]; exact f.leadingCoeff_ne_zero hf.ne_zero

/-- Any monic Lie polynomial plugged into a Shirshov context yields a monic Lie polynomial with
leading word `(ctxYield ctx).1 * \bar s * (ctxYield ctx).2`. -/
theorem isNormalSWord_of_isShirshovCtx {R X : Type*} [CommRing R] [LinearOrder X]
    {s : FreeLieAlgebra R X} (hs_monic : (toMonoidAlgebra R s).IsMonicPoly)
    {ctx : List (Bool × FreeMagma X)}
    (hctx : FreeMonoid.IsShirshovCtx ((toMonoidAlgebra R s).leadingWord hs_monic.ne_zero) ctx) :
    IsNormalSWord R s hs_monic.ne_zero ctx ∧
      (toMonoidAlgebra R (evalCtx R ctx s)).IsMonicPoly := by
  obtain ⟨hcoeff, hle⟩ := coeff_toMonoidAlgebra_evalCtx_of_isShirshovCtx hs_monic hctx
  have h10 := one_ne_zero_of_isMonicPoly hs_monic
  have hne : toMonoidAlgebra R (evalCtx R ctx s) ≠ 0 := fun h0 ↦ by
    rw [h0, MonoidAlgebra.coeff_zero, zero_apply] at hcoeff; exact h10 hcoeff.symm
  have hlw : (toMonoidAlgebra R (evalCtx R ctx s)).leadingWord hne =
      (FreeMonoid.ctxYield ctx).1 * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero *
        (FreeMonoid.ctxYield ctx).2 :=
    (MonoidAlgebra.leadingWord_eq_iff hne).mpr ⟨Finsupp.mem_support_iff.mpr (hcoeff ▸ h10), hle⟩
  refine ⟨⟨hne, hlw⟩, MonoidAlgebra.isMonicPoly_iff.mpr ⟨hne, ?_⟩⟩
  rw [MonoidAlgebra.leadingCoeff_def, hlw, hcoeff]

/-- For monic `s` and `IsALSW (a * \bar s * b)`, `specialNormalWord R s hs a b` is monic. -/
theorem isMonicPoly_toMonoidAlgebra_specialNormalWord {R X : Type*} [CommRing R] [LinearOrder X]
    {s : FreeLieAlgebra R X} (hs_monic : (toMonoidAlgebra R s).IsMonicPoly)
    {a b : FreeMonoid X}
    (hw : FreeMonoid.IsALSW (a * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero * b)) :
    (toMonoidAlgebra R (specialNormalWord R s hs_monic.ne_zero a b)).IsMonicPoly :=
  let hu := isALSW_leadingWord_toMonoidAlgebra
    (fun h0 ↦ hs_monic.ne_zero (by rw [h0, map_zero])) hs_monic.ne_zero
  (isNormalSWord_of_isShirshovCtx hs_monic (FreeMonoid.isShirshovCtx_shirshovSpecialCtx hw hu)).2

/-- For monic `s` and `IsALSW (a * \bar s * b)`, `specialNormalWord R s hs a b` has leading word
`a * \bar s * b`. -/
theorem leadingWord_toMonoidAlgebra_specialNormalWord {R X : Type*} [CommRing R] [LinearOrder X]
    {s : FreeLieAlgebra R X} (hs_monic : (toMonoidAlgebra R s).IsMonicPoly)
    {a b : FreeMonoid X}
    (hw : FreeMonoid.IsALSW (a * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero * b))
    (hne : toMonoidAlgebra R (specialNormalWord R s hs_monic.ne_zero a b) ≠ 0 :=
      (isMonicPoly_toMonoidAlgebra_specialNormalWord hs_monic hw).ne_zero) :
    (toMonoidAlgebra R (specialNormalWord R s hs_monic.ne_zero a b)).leadingWord hne =
      a * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero * b := by
  have hu := isALSW_leadingWord_toMonoidAlgebra
    (fun h0 ↦ hs_monic.ne_zero (by rw [h0, map_zero])) hs_monic.ne_zero
  obtain ⟨⟨_, hlw'⟩, _⟩ :=
    isNormalSWord_of_isShirshovCtx hs_monic (FreeMonoid.isShirshovCtx_shirshovSpecialCtx hw hu)
  change (toMonoidAlgebra R
    (evalCtx R (FreeMonoid.shirshovSpecialCtx a ((toMonoidAlgebra R s).leadingWord
      hs_monic.ne_zero) b) s)).leadingWord hne = _
  rw [hlw', FreeMonoid.ctxYield_shirshovSpecialCtx hw hu]

/-- For monic `s` and `IsALSW (a * \bar s * b)`, `shirshovSpecialCtx a \bar s b` satisfies
`IsNormalSWord`. -/
theorem isNormalSWord_shirshovSpecialCtx {R X : Type*} [CommRing R] [LinearOrder X]
    {s : FreeLieAlgebra R X} (hs_monic : (toMonoidAlgebra R s).IsMonicPoly)
    {a b : FreeMonoid X}
    (hw : FreeMonoid.IsALSW (a * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero * b)) :
    IsNormalSWord R s hs_monic.ne_zero
      (FreeMonoid.shirshovSpecialCtx a ((toMonoidAlgebra R s).leadingWord hs_monic.ne_zero) b) :=
  (isNormalSWord_of_isShirshovCtx hs_monic (FreeMonoid.isShirshovCtx_shirshovSpecialCtx hw
    (isALSW_leadingWord_toMonoidAlgebra
      (fun h0 ↦ hs_monic.ne_zero (by rw [h0, map_zero])) hs_monic.ne_zero))).1

lemma specialNormalWord_mem_lieTrivialMod_of_lt {R X : Type*} [CommRing R] [LinearOrder X]
    {S : Set (FreeLieAlgebra R X)} {s : FreeLieAlgebra R X} (hsS : s ∈ S)
    (hs_monic : (toMonoidAlgebra R s).IsMonicPoly) {a b w : FreeMonoid X}
    (hw : FreeMonoid.IsALSW (a * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero * b))
    (hlt : a * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero * b < w) :
    specialNormalWord R s hs_monic.ne_zero a b ∈ lieTrivialMod R S w := by
  have hu := isALSW_leadingWord_toMonoidAlgebra
    (fun h0 ↦ hs_monic.ne_zero (by rw [h0, map_zero])) hs_monic.ne_zero
  refine evalCtx_mem_lieTrivialMod_of_lt hsS hs_monic.ne_zero
    (isNormalSWord_shirshovSpecialCtx hs_monic hw) ?_
  rwa [FreeMonoid.ctxYield_shirshovSpecialCtx hw hu]

/-- **Singleton-GSB bridge**: for any monic `s : FreeLieAlgebra R X`, `{toMonoidAlgebra R s}` is an
associative Gröbner–Shirshov basis in `MonoidAlgebra R (FreeMonoid X)`, because `IsALSW.isBifixFree`
forbids proper self-overlaps of `\bar s`. -/
theorem isGrobnerShirshovBasis_singleton_toMonoidAlgebra {R X : Type*} [CommRing R] [LinearOrder X]
    (s : FreeLieAlgebra R X) (hs_monic : (toMonoidAlgebra R s).IsMonicPoly) :
    MonoidAlgebra.IsGrobnerShirshovBasis {toMonoidAlgebra R s} := by
  rw [MonoidAlgebra.isGrobnerShirshovBasis_iff]
  refine ⟨MonoidAlgebra.isMonicSet_iff.mpr fun p hp ↦ (Set.mem_singleton_iff.mp hp) ▸ hs_monic,
    fun f hfS hf g hgS hg w a b hw₁ hw₂ hlen ↦ ?_,
    fun f hfS hf g hgS hg w a b hw₁ hw₂ ↦ ?_⟩
  · obtain rfl := Set.mem_singleton_iff.mp hfS
    obtain rfl := Set.mem_singleton_iff.mp hgS
    have hsplit : a * (toMonoidAlgebra R s).leadingWord hf =
        (toMonoidAlgebra R s).leadingWord hf * b := hw₂.symm.trans hw₁
    have hlen_ab : a.toList.length = b.toList.length := by
      have h := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hsplit
      simp only [FreeMonoid.toList_mul, List.length_append] at h; omega
    have ha_lt : a.toList.length < ((toMonoidAlgebra R s).leadingWord hf).toList.length := by
      have h := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hw₂
      simp only [FreeMonoid.toList_mul, List.length_append] at h hlen; omega
    by_cases ha : a = 1
    · subst ha
      have hb : b = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by simpa using hlen_ab.symm))
      subst hb
      rw [MonoidAlgebra.isTrivialMod_iff, MonoidAlgebra.intersectionComp_def]
      simp [← MonoidAlgebra.one_def]
    · obtain ⟨m, hm₁, hm₂⟩ := FreeMonoid.split_of_mul_eq_mul_le hsplit ha_lt.le
      have hbf := (isALSW_leadingWord_toMonoidAlgebra
        (fun h0 ↦ hf (by rw [h0, map_zero])) hf).isBifixFree
      rw [List.isBifixFree_iff] at hbf
      have hm_len : m.toList.length + a.toList.length =
          ((toMonoidAlgebra R s).leadingWord hf).toList.length := by
        have h := congrArg (fun z : FreeMonoid X ↦ z.toList.length) hm₁
        simp only [FreeMonoid.toList_mul, List.length_append] at h; omega
      have ha_pos := FreeMonoid.ne_one_iff_length_pos.mp ha
      exact False.elim (hbf m.toList (List.isProperBifix_iff.mpr
        ⟨by simpa [FreeMonoid.ext_iff] using
          FreeMonoid.ne_one_iff_length_pos.mpr (by omega : 0 < m.toList.length),
        by omega, ⟨b.toList, by simp [hm₂]⟩, ⟨a.toList, by simp [hm₁]⟩⟩))
  · obtain rfl := Set.mem_singleton_iff.mp hfS
    obtain rfl := Set.mem_singleton_iff.mp hgS
    have hlen := congrArg (fun z : FreeMonoid X ↦ z.toList.length) (hw₁.symm.trans hw₂)
    simp only [FreeMonoid.toList_mul, List.length_append] at hlen
    obtain rfl : a = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    obtain rfl : b = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    rw [MonoidAlgebra.isTrivialMod_iff, MonoidAlgebra.inclusionComp_def]
    simp [← MonoidAlgebra.one_def]

/-- Every nonzero element `h ∈ TwoSidedIdeal.span {toMonoidAlgebra R s}` for monic `s` has leading
word `a * \bar s * b` for some `a, b : FreeMonoid X`. -/
theorem exists_leadingWord_eq_of_mem_twoSidedIdeal_singleton {R X : Type*} [CommRing R]
    [LinearOrder X] [WellFoundedLT X] {s : FreeLieAlgebra R X}
    (hs_monic : (toMonoidAlgebra R s).IsMonicPoly) {h : MonoidAlgebra R (FreeMonoid X)}
    (hhI : h ∈ TwoSidedIdeal.span {toMonoidAlgebra R s}) (hh : h ≠ 0) :
    ∃ a b : FreeMonoid X,
      h.leadingWord hh = a * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero * b := by
  have hgs := isGrobnerShirshovBasis_singleton_toMonoidAlgebra s hs_monic
  obtain ⟨s', hs', _, a, b, hEq⟩ :=
    (MonoidAlgebra.isGrobnerShirshovBasis_iff_forall_leadingWord_mem_span
      (FreeMonoid.DegLex.isMonomialOrder X) hgs.isMonicSet).mp hgs h hhI hh
  obtain rfl := Set.mem_singleton_iff.mp hs'
  exact ⟨a, b, hEq⟩

/-- Subtracting a monic-headed polynomial with matching leading word strictly lowers the
`DegLex` leading word. -/
theorem leadingWord_sub_smul_lt_of_coeff_one {R X : Type*} [CommRing R] [LinearOrder X]
    {f g : MonoidAlgebra R (FreeMonoid X)} (hf : f ≠ 0)
    (hg1 : g.coeff (f.leadingWord hf) = 1) (hg2 : ∀ z ∈ g.coeff.support, z ≤ f.leadingWord hf)
    (hne : f - f.leadingCoeff hf • g ≠ 0) :
    (f - f.leadingCoeff hf • g).leadingWord hne < f.leadingWord hf := by
  rw [MonoidAlgebra.leadingWord_lt_iff]
  intro z hz
  have hne_w : z ≠ f.leadingWord hf := by
    rintro rfl
    exact Finsupp.mem_support_iff.mp hz (by
      rw [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul, FunLike.coe_sub, FunLike.coe_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hg1, mul_one,
        ← MonoidAlgebra.leadingCoeff_def, sub_self])
  have hle : z ≤ f.leadingWord hf := (Finset.mem_union.mp (Finsupp.support_sub hz)).elim
    (f.le_leadingWord_of_mem_support hf) fun hzg ↦ hg2 z (Finsupp.support_smul hzg)
  exact lt_of_le_of_ne hle hne_w

/-- **Shirshov context reduction (monic singleton)**: any `h ∈ LieSubmodule.lieSpan R _ {s}` with
`h = 0` or `\bar h ≤ v` is an `R`-linear combination of special normal `{s}`-words with leading word
`≤ v`. -/
theorem mem_span_specialNormalWord_of_mem_lieSpan_singleton {R X : Type*} [CommRing R]
    [LinearOrder X] [WellFoundedLT X] {s : FreeLieAlgebra R X}
    (hs_monic : (toMonoidAlgebra R s).IsMonicPoly) {v : FreeMonoid X} {h : FreeLieAlgebra R X}
    (hh : h ∈ LieSubmodule.lieSpan R (FreeLieAlgebra R X) {s})
    (hle : h = 0 ∨ ∃ hne : toMonoidAlgebra R h ≠ 0,
      (toMonoidAlgebra R h).leadingWord hne ≤ v) :
    h ∈ Submodule.span R { p | ∃ a b : FreeMonoid X,
      FreeMonoid.IsALSW (a * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero * b) ∧
      a * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero * b ≤ v ∧
      p = specialNormalWord R s hs_monic.ne_zero a b } := by
  induction v using (FreeMonoid.DegLex.wellFoundedLT_freeMonoid X).induction
    generalizing h with
  | ind v ih =>
    by_cases hh0 : h = 0
    · subst hh0; exact zero_mem _
    · have hne := toMonoidAlgebra_ne_zero hh0
      have hlh_le : (toMonoidAlgebra R h).leadingWord hne ≤ v :=
        hle.elim (fun h0 ↦ False.elim (hh0 h0)) fun ⟨_, hle'⟩ ↦ hle'
      have hhI : toMonoidAlgebra R h ∈ TwoSidedIdeal.span {toMonoidAlgebra R s} := by
        simpa only [Set.image_singleton] using
          toMonoidAlgebra_mem_twoSidedIdeal_span_of_mem_lieSpan hh
      obtain ⟨a, b, hEq⟩ := exists_leadingWord_eq_of_mem_twoSidedIdeal_singleton hs_monic hhI hne
      have haub_al : FreeMonoid.IsALSW
          (a * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero * b) :=
        hEq ▸ isALSW_leadingWord_toMonoidAlgebra hh0 hne
      set sp := specialNormalWord R s hs_monic.ne_zero a b
      set c := (toMonoidAlgebra R h).leadingCoeff hne
      set h' := h - c • sp
      have hsp_mem : sp ∈ Submodule.span R { p | ∃ a b : FreeMonoid X,
          FreeMonoid.IsALSW (a * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero * b) ∧
          a * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero * b ≤ v ∧
          p = specialNormalWord R s hs_monic.ne_zero a b } :=
        Submodule.subset_span ⟨a, b, haub_al, hEq ▸ hlh_le, rfl⟩
      have hh'_mem : h' ∈ Submodule.span R { p | ∃ a b : FreeMonoid X,
          FreeMonoid.IsALSW (a * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero * b) ∧
          a * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero * b ≤ v ∧
          p = specialNormalWord R s hs_monic.ne_zero a b } := by
        by_cases hh'0 : h' = 0
        · rw [hh'0]; exact zero_mem _
        · have hne' := toMonoidAlgebra_ne_zero hh'0
          have hs_al := isALSW_leadingWord_toMonoidAlgebra
            (fun h0 ↦ hs_monic.ne_zero (by rw [h0, map_zero])) hs_monic.ne_zero
          have hsp_c := coeff_toMonoidAlgebra_evalCtx_of_isShirshovCtx hs_monic
            (FreeMonoid.isShirshovCtx_shirshovSpecialCtx haub_al hs_al)
          rw [FreeMonoid.ctxYield_shirshovSpecialCtx haub_al hs_al] at hsp_c
          have hsp_c1 : (toMonoidAlgebra R sp).coeff ((toMonoidAlgebra R h).leadingWord hne) =
              1 := hEq ▸ hsp_c.1
          have hsp_c2 : ∀ z ∈ (toMonoidAlgebra R sp).coeff.support,
              z ≤ (toMonoidAlgebra R h).leadingWord hne := fun z hz ↦ hEq ▸ hsp_c.2 z hz
          have hma : toMonoidAlgebra R h' = toMonoidAlgebra R h - c • toMonoidAlgebra R sp := by
            simp [h', sp, map_sub, map_smul]
          have hh'_lt : (toMonoidAlgebra R h').leadingWord hne' <
              (toMonoidAlgebra R h).leadingWord hne := by
            have hraw := leadingWord_sub_smul_lt_of_coeff_one hne hsp_c1 hsp_c2 (hma ▸ hne')
            simpa only [c, ← hma] using hraw
          have hh'_lie : h' ∈ LieSubmodule.lieSpan R (FreeLieAlgebra R X) {s} :=
            sub_mem hh ((LieSubmodule.lieSpan R (FreeLieAlgebra R X) {s}).smul_mem c
              (specialNormalWord_mem_lieSpan hs_monic.ne_zero rfl a b))
          refine Submodule.span_mono ?_
            (ih _ (hh'_lt.trans_le hlh_le) hh'_lie (Or.inr ⟨hne', le_rfl⟩))
          rintro _ ⟨a', b', hal', hle', rfl⟩
          exact ⟨a', b', hal', hle'.trans (hh'_lt.trans_le hlh_le).le, rfl⟩
      rw [show h = c • sp + h' by simp [h']]
      exact add_mem (Submodule.smul_mem _ c hsp_mem) hh'_mem

/-- Any `h ∈ LieSubmodule.lieSpan R _ {s}` with `h = 0` or `\bar h < w` lies in
`lieTrivialMod R {s} w`. -/
theorem mem_lieTrivialMod_singleton_of_leadingWord_lt {R X : Type*} [CommRing R] [LinearOrder X]
    [WellFoundedLT X] {s : FreeLieAlgebra R X} (hs_monic : (toMonoidAlgebra R s).IsMonicPoly)
    {w : FreeMonoid X} {h : FreeLieAlgebra R X}
    (hh : h ∈ LieSubmodule.lieSpan R (FreeLieAlgebra R X) {s})
    (hlt : h = 0 ∨ ∃ hne : toMonoidAlgebra R h ≠ 0,
      (toMonoidAlgebra R h).leadingWord hne < w) :
    h ∈ lieTrivialMod R {s} w := by
  rcases hlt with rfl | ⟨hne, hlt_w⟩
  · exact zero_mem _
  · refine Submodule.span_le.mpr ?_
      (mem_span_specialNormalWord_of_mem_lieSpan_singleton hs_monic hh (Or.inr ⟨hne, le_rfl⟩))
    rintro _ ⟨a, b, hal, hle, rfl⟩
    exact specialNormalWord_mem_lieTrivialMod_of_lt (S := {s}) (Set.mem_singleton s)
      hs_monic hal (hle.trans_lt hlt_w)

/-- Every normal `S`-word bounded strictly below `w` maps under `toMonoidAlgebra R` into
`MonoidAlgebra.shirshovModLT R (toMonoidAlgebra R '' S) w`. -/
theorem toMonoidAlgebra_evalCtx_mem_shirshovModLT_of_isNormalSWord {R X : Type*} [CommRing R]
    [LinearOrder X] [WellFoundedLT X] {S : Set (FreeLieAlgebra R X)}
    {s : FreeLieAlgebra R X} (hsS : s ∈ S) (hs_monic : (toMonoidAlgebra R s).IsMonicPoly)
    {ctx : List (Bool × FreeMagma X)} (hnorm : IsNormalSWord R s hs_monic.ne_zero ctx)
    {w : FreeMonoid X}
    (hlt : (FreeMonoid.ctxYield ctx).1 * (toMonoidAlgebra R s).leadingWord hs_monic.ne_zero *
      (FreeMonoid.ctxYield ctx).2 < w) :
    toMonoidAlgebra R (evalCtx R ctx s) ∈
      MonoidAlgebra.shirshovModLT R (toMonoidAlgebra R '' S) w := by
  rcases hnorm with ⟨hne, hlw⟩
  have hmem := mem_span_specialNormalWord_of_mem_lieSpan_singleton hs_monic
    (evalCtx_mem_lieSpan (S := {s}) ctx (Set.mem_singleton s)) (Or.inr ⟨hne, hlw.le⟩)
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hmem
  rintro _ ⟨a, b, hal, hle, rfl⟩
  have hlt_w := hle.trans_lt hlt
  have hexp := MonoidAlgebra.shirshovModLT_mono (R := R) (S₁ := {toMonoidAlgebra R s})
    (S₂ := toMonoidAlgebra R '' S)
    (Set.singleton_subset_iff.mpr ⟨s, hsS, rfl⟩) hlt_w.le
    (toMonoidAlgebra_specialNormalWord_sub_mem_shirshovModLT hs_monic.ne_zero hal)
  have hsingle := MonoidAlgebra.mul_mem_shirshovModLT_of_lt (R := R)
    (S := toMonoidAlgebra R '' S) ⟨s, hsS, rfl⟩ hs_monic.ne_zero hlt_w
  simpa only [sub_add_cancel] using add_mem hexp hsingle

/-- Every element of `lieTrivialMod R S w` maps under `toMonoidAlgebra R` into
`MonoidAlgebra.shirshovModLT R (toMonoidAlgebra R '' S) w`. -/
theorem toMonoidAlgebra_mem_shirshovModLT_of_mem_lieTrivialMod {R X : Type*} [CommRing R]
    [LinearOrder X] [WellFoundedLT X] {S : Set (FreeLieAlgebra R X)} (hS : IsLieMonicSet R S)
    {w : FreeMonoid X} {p : FreeLieAlgebra R X} (hp : p ∈ lieTrivialMod R S w) :
    toMonoidAlgebra R p ∈ MonoidAlgebra.shirshovModLT R (toMonoidAlgebra R '' S) w :=
  lieTrivialMod_induction
    (motive := fun q ↦ toMonoidAlgebra R q ∈
      MonoidAlgebra.shirshovModLT R (toMonoidAlgebra R '' S) w)
    (fun s hsS _ _ hnorm hlt ↦
      toMonoidAlgebra_evalCtx_mem_shirshovModLT_of_isNormalSWord hsS (hS s hsS) hnorm hlt)
    (by simp) (fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hp

end SingletonContextReduction

end FreeLieAlgebra

end
