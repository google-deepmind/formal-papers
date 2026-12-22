/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Matrix Units for Finite-Dimensional Unital $*$-Subalgebras and Adapted Towers

This module constructs Artin–Wedderburn matrix-unit systems for any finite-dimensional unital
$*$-subalgebra `A` of `E →L[ℂ] E`, and adapted matrix-unit systems for an inclusion `A ≤ B`
expressing every matrix unit of `A` as a `{0, 1}`-coefficient sum of matrix units of `B`.
-/

@[expose] public section

open scoped ComplexOrder

namespace VonNeumannAlgebra

section FinDimMatrixUnits

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A finite Artin–Wedderburn matrix-unit system for a finite-dimensional unital $*$-subalgebra
`A ≤ E →L[ℂ] E`. -/
structure FinMatrixUnits (A : StarSubalgebra ℂ (E →L[ℂ] E)) where
  /-- Number of simple matrix-algebra summands. -/ R : ℕ
  /-- Size of each matrix block `r < R`. -/ d : ℕ → ℕ
  /-- Matrix units `e r i j`. -/ e : ℕ → ℕ → ℕ → (E →L[ℂ] E)
  hR : 1 ≤ R
  hd : ∀ r < R, 1 ≤ d r
  hmem : ∀ r i j, r < R → i < d r → j < d r → e r i j ∈ A
  hdiag_ne : ∀ r i, r < R → i < d r → e r i i ≠ 0
  hmul : ∀ r₁ r₂ i j k l, r₁ < R → r₂ < R → i < d r₁ → j < d r₁ →
    k < d r₂ → l < d r₂ →
    e r₁ i j * e r₂ k l = if r₁ = r₂ ∧ j = k then e r₁ i l else 0
  hstar : ∀ r i j, r < R → i < d r → j < d r → star (e r i j) = e r j i
  hone : ∑ r ∈ Finset.range R, ∑ i ∈ Finset.range (d r), e r i i = 1
  hspan : ∀ a ∈ A, ∃ c : ℕ → ℕ → ℕ → ℂ,
    a = ∑ r ∈ Finset.range R, ∑ i ∈ Finset.range (d r), ∑ j ∈ Finset.range (d r),
      c r i j • e r i j

@[simp] theorem finMatrixUnits_sum_diag {A : StarSubalgebra ℂ (E →L[ℂ] E)}
    (sys : FinMatrixUnits A) :
    ∑ r ∈ Finset.range sys.R, ∑ i ∈ Finset.range (sys.d r), sys.e r i i = 1 := sys.hone

/-- A nonzero projection `p ∈ A` is minimal in `A` if no nontrivial projection in `A` lies
strictly below `p`. -/
def IsMinimalProjIn (A : StarSubalgebra ℂ (E →L[ℂ] E)) (p : E →L[ℂ] E) : Prop :=
  p ∈ A ∧ IsStarProjection p ∧ p ≠ 0 ∧
    ∀ q ∈ A, IsStarProjection q → q * p = q → q = 0 ∨ q = p

private def algCorner (A : StarSubalgebra ℂ (E →L[ℂ] E)) (p : E →L[ℂ] E) :
    Submodule ℂ A where
  carrier := {a : A | p * a.val = a.val ∧ a.val * p = a.val}
  add_mem' := fun {a b} ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
    ⟨by change p * (a.val + b.val) = a.val + b.val; rw [mul_add, ha1, hb1],
     by change (a.val + b.val) * p = a.val + b.val; rw [add_mul, ha2, hb2]⟩
  zero_mem' := ⟨mul_zero p, zero_mul p⟩
  smul_mem' := fun c {a} ⟨ha1, ha2⟩ ↦
    ⟨by change p * (c • a.val) = c • a.val; rw [mul_smul_comm, ha1],
     by change (c • a.val) * p = c • a.val; rw [smul_mul_assoc, ha2]⟩

private lemma normal_idempotent_isSelfAdjoint {x : E →L[ℂ] E} (hidem : x * x = x)
    (hnorm : x * star x = star x * x) : star x = x := by
  let d : E →L[ℂ] E := x - x * star x
  have hss : star x * star x = star x := by rw [← star_mul, hidem]
  have hd_zero : star d * d = 0 := by
    have hsd : star d = star x - x * star x := by
      dsimp only [d]; rw [star_sub, star_mul, star_star, hnorm]
    dsimp only [d]; rw [hsd]
    calc (star x - x * star x) * (x - x * star x)
        = star x * x - star x * (x * star x) - (x * star x) * x + (x * star x) * (x * star x) :=
          by noncomm_ring
      _ = star x * x - (star x * x) * star x - x * (star x * x) +
            x * (star x * x) * star x := by simp only [mul_assoc]
      _ = star x * x - (x * star x) * star x - x * (x * star x) +
            x * (x * star x) * star x := by rw [← hnorm]
      _ = star x * x - x * star x - x * star x + x * star x := by
          rw [mul_assoc x (star x) (star x), hss, ← mul_assoc x x (star x), hidem,
            mul_assoc x (star x) (star x), hss]
      _ = 0 := by rw [hnorm]; abel
  have hd0 : d = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp (by
    rw [← CStarRing.norm_star_mul_self, hd_zero, norm_zero]))
  have hx_eq : x = x * star x := sub_eq_zero.mp hd0
  calc star x = star (x * star x) := by conv_lhs => rw [hx_eq]
    _ = x * star x := by rw [star_mul, star_star, hnorm]
    _ = x := hx_eq.symm

private lemma exists_minProj_decomp_aux (A : StarSubalgebra ℂ (E →L[ℂ] E))
    (hA : FiniteDimensional ℂ A) :
    ∀ n : ℕ, ∀ p ∈ A, IsStarProjection p → p ≠ 0 →
      Module.finrank ℂ (algCorner A p) ≤ n →
      ∃ (m : ℕ) (q : ℕ → E →L[ℂ] E), 1 ≤ m ∧ (∀ i < m, IsMinimalProjIn A (q i)) ∧
        (∀ i j, i < m → j < m → i ≠ j → q i * q j = 0) ∧
        (∑ i ∈ Finset.range m, q i = p) ∧
        (∀ i < m, q i * p = q i ∧ p * q i = q i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hpA hp hp_ne hrank
    by_cases hmin : IsMinimalProjIn A p
    · refine ⟨1, fun _ ↦ p, le_rfl, fun _ _ ↦ hmin, fun i j hi hj hij ↦ ?_, by simp, ?_⟩
      · omega
      · intro _ _; exact ⟨hp.isIdempotentElem.eq, hp.isIdempotentElem.eq⟩
    · have hnot : ∃ q ∈ A, IsStarProjection q ∧ q * p = q ∧ q ≠ 0 ∧ q ≠ p := by
        by_contra hno; push Not at hno
        exact hmin ⟨hpA, hp, hp_ne, fun q hqA hq hqp ↦ by
          by_cases hq0 : q = 0
          · left; exact hq0
          · right; exact hno q hqA hq hqp hq0⟩
      obtain ⟨q, hqA, hq, hqp, hq_ne, hqp_ne⟩ := hnot
      have hpq : p * q = q := by
        have hs := congrArg star hqp
        rwa [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at hs
      let r : E →L[ℂ] E := p - q
      have hrA : r ∈ A := A.sub_mem hpA hqA
      have hr : IsStarProjection r :=
        ⟨by dsimp only [IsIdempotentElem, r]
            calc (p - q) * (p - q) = p * p - p * q - q * p + q * q := by noncomm_ring
              _ = p - q := by rw [hp.isIdempotentElem.eq, hpq, hqp, hq.isIdempotentElem.eq]; abel,
         by dsimp only [IsSelfAdjoint, r]
            rw [star_sub, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]⟩
      have hr_ne : r ≠ 0 := fun h0 ↦ hqp_ne (sub_eq_zero.mp h0).symm
      have hrp : r * p = r := by dsimp only [r]; rw [sub_mul, hp.isIdempotentElem.eq, hqp]
      have hpr : p * r = r := by dsimp only [r]; rw [mul_sub, hp.isIdempotentElem.eq, hpq]
      have hqr : q * r = 0 := by
        dsimp only [r]; rw [mul_sub, hqp, hq.isIdempotentElem.eq, sub_self]
      have hrq : r * q = 0 := by
        dsimp only [r]; rw [sub_mul, hpq, hq.isIdempotentElem.eq, sub_self]
      have hsub_lt : ∀ {s t : E →L[ℂ] E}, s ∈ A → t ∈ A →
          s * p = s → p * s = s → s * t = 0 → t ≠ 0 → t * p = t → p * t = t →
          algCorner A s < algCorner A p := by
        intro s t _ _ hsp hps hst ht0 htp hpt
        refine lt_of_le_of_ne ?_ fun heq ↦ ht0 ?_
        · rintro ⟨a, haA⟩ ⟨ha1, ha2⟩
          dsimp only at ha1 ha2
          exact ⟨by change p * a = a; rw [← ha1, ← mul_assoc, hps, ha1],
            by change a * p = a; rw [← ha2, mul_assoc, hsp, ha2]⟩
        · have hmem : (⟨t, ‹_›⟩ : A) ∈ algCorner A p := ⟨hpt, htp⟩
          rw [← heq] at hmem
          have h0 : s * t = t := hmem.1
          rw [hst] at h0; exact h0.symm
      have hq_rk : Module.finrank ℂ (algCorner A q) < n :=
        (Submodule.finrank_lt_finrank_of_lt
          (hsub_lt hqA hrA hqp hpq hqr hr_ne hrp hpr)).trans_le hrank
      have hr_rk : Module.finrank ℂ (algCorner A r) < n :=
        (Submodule.finrank_lt_finrank_of_lt
          (hsub_lt hrA hqA hrp hpr hrq hq_ne hqp hpq)).trans_le hrank
      obtain ⟨m₁, q₁, hm₁, hq₁_min, hq₁_orth, hq₁_sum, hq₁_mul⟩ :=
        ih (Module.finrank ℂ (algCorner A q)) hq_rk q hqA hq hq_ne le_rfl
      obtain ⟨m₂, q₂, hm₂, hq₂_min, hq₂_orth, hq₂_sum, hq₂_mul⟩ :=
        ih (Module.finrank ℂ (algCorner A r)) hr_rk r hrA hr hr_ne le_rfl
      let q' : ℕ → E →L[ℂ] E := fun i ↦ if i < m₁ then q₁ i else q₂ (i - m₁)
      refine ⟨m₁ + m₂, q', by omega, ?_, ?_, ?_, ?_⟩
      · intro i hi; dsimp only [q']; split_ifs with h1
        · exact hq₁_min i h1
        · exact hq₂_min (i - m₁) (by omega)
      · intro i j hi hj hij; dsimp only [q']; split_ifs with h1 h2 h2
        · exact hq₁_orth i j h1 h2 hij
        · calc q₁ i * q₂ (j - m₁) = (q₁ i * q) * (r * q₂ (j - m₁)) := by
                rw [(hq₁_mul i h1).1, (hq₂_mul (j - m₁) (by omega)).2]
            _ = q₁ i * (q * r) * q₂ (j - m₁) := by simp only [mul_assoc]
            _ = 0 := by rw [hqr, mul_zero, zero_mul]
        · calc q₂ (i - m₁) * q₁ j = (q₂ (i - m₁) * r) * (q * q₁ j) := by
                rw [(hq₂_mul (i - m₁) (by omega)).1, (hq₁_mul j h2).2]
            _ = q₂ (i - m₁) * (r * q) * q₁ j := by simp only [mul_assoc]
            _ = 0 := by rw [hrq, mul_zero, zero_mul]
        · exact hq₂_orth (i - m₁) (j - m₁) (by omega) (by omega) (by omega)
      · rw [Finset.sum_range_add]
        have s1 : ∑ i ∈ Finset.range m₁, q' i = ∑ i ∈ Finset.range m₁, q₁ i :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Finset.mem_range] at hi; simp only [q', hi, ↓reduceIte]
        have s2 : ∑ i ∈ Finset.range m₂, q' (m₁ + i) =
            ∑ i ∈ Finset.range m₂, q₂ i :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [q', show ¬(m₁ + i < m₁) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [s1, s2, hq₁_sum, hq₂_sum]; dsimp only [r]; abel
      · intro i hi; dsimp only [q']; split_ifs with h1
        · refine ⟨?_, ?_⟩
          · calc q₁ i * p = q₁ i * (q * p) := by rw [← mul_assoc, (hq₁_mul i h1).1]
              _ = q₁ i := by rw [hqp, (hq₁_mul i h1).1]
          · calc p * q₁ i = (p * q) * q₁ i := by rw [mul_assoc, (hq₁_mul i h1).2]
              _ = q₁ i := by rw [hpq, (hq₁_mul i h1).2]
        · refine ⟨?_, ?_⟩
          · calc q₂ (i - m₁) * p = q₂ (i - m₁) * (r * p) := by
                  rw [← mul_assoc, (hq₂_mul _ (by omega)).1]
              _ = q₂ (i - m₁) := by rw [hrp, (hq₂_mul _ (by omega)).1]
          · calc p * q₂ (i - m₁) = (p * r) * q₂ (i - m₁) := by
                  rw [mul_assoc, (hq₂_mul _ (by omega)).2]
              _ = q₂ (i - m₁) := by rw [hpr, (hq₂_mul _ (by omega)).2]

lemma exists_minProj_decomp (A : StarSubalgebra ℂ (E →L[ℂ] E))
    (hA : FiniteDimensional ℂ A) {p : E →L[ℂ] E} (hpA : p ∈ A) (hp : IsStarProjection p)
    (hp_ne : p ≠ 0) :
    ∃ (m : ℕ) (q : ℕ → E →L[ℂ] E), 1 ≤ m ∧ (∀ i < m, IsMinimalProjIn A (q i)) ∧
      (∀ i j, i < m → j < m → i ≠ j → q i * q j = 0) ∧
      (∑ i ∈ Finset.range m, q i = p) ∧
      (∀ i < m, q i * p = q i ∧ p * q i = q i) :=
  exists_minProj_decomp_aux A hA (Module.finrank ℂ (algCorner A p)) p hpA hp hp_ne le_rfl

private lemma minimalProj_sa_mul_mem_span {A : StarSubalgebra ℂ (E →L[ℂ] E)}
    (hA : FiniteDimensional ℂ A) {p : E →L[ℂ] E} (hp : IsMinimalProjIn A p)
    {h : E →L[ℂ] E} (hhA : h ∈ A) (hh_sa : star h = h) (hph : p * h = h) (hhp : h * p = h) :
    ∃ c : ℂ, h = c • p := by
  let B := {x : E →L[ℂ] E // x ∈ A ∧ p * x = x ∧ x * p = x}
  have hB_one : p ∈ {x : E →L[ℂ] E | x ∈ A ∧ p * x = x ∧ x * p = x} :=
    ⟨hp.1, hp.2.1.isIdempotentElem.eq, hp.2.1.isIdempotentElem.eq⟩
  let _instRing : Ring B :=
    { zero := ⟨0, A.zero_mem, mul_zero p, zero_mul p⟩
      one := ⟨p, hB_one⟩
      add := fun x y ↦ ⟨x.val + y.val, A.add_mem x.property.1 y.property.1,
        by rw [mul_add, x.property.2.1, y.property.2.1], by rw [add_mul, x.property.2.2,
            y.property.2.2]⟩
      mul := fun x y ↦ ⟨x.val * y.val, A.mul_mem x.property.1 y.property.1,
        by rw [← mul_assoc, x.property.2.1], by rw [mul_assoc, y.property.2.2]⟩
      neg := fun x ↦ ⟨-x.val, A.neg_mem x.property.1, by rw [mul_neg, x.property.2.1], by rw
          [neg_mul, x.property.2.2]⟩
      add_assoc := fun x y z ↦ Subtype.ext (add_assoc x.val y.val z.val)
      zero_add := fun x ↦ Subtype.ext (zero_add x.val)
      add_zero := fun x ↦ Subtype.ext (add_zero x.val)
      neg_add_cancel := fun x ↦ Subtype.ext (neg_add_cancel x.val)
      add_comm := fun x y ↦ Subtype.ext (add_comm x.val y.val)
      mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.val y.val z.val)
      one_mul := fun x ↦ Subtype.ext x.property.2.1
      mul_one := fun x ↦ Subtype.ext x.property.2.2
      left_distrib := fun x y z ↦ Subtype.ext (left_distrib x.val y.val z.val)
      right_distrib := fun x y z ↦ Subtype.ext (right_distrib x.val y.val z.val)
      zero_mul := fun x ↦ Subtype.ext (zero_mul x.val)
      mul_zero := fun x ↦ Subtype.ext (mul_zero x.val)
      nsmul := fun n x ↦ ⟨n • x.val, A.nsmul_mem x.property.1 n,
        by rw [mul_smul_comm, x.property.2.1], by rw [smul_mul_assoc, x.property.2.2]⟩
      zsmul := fun n x ↦ ⟨n • x.val, A.zsmul_mem x.property.1 n,
        by rw [mul_smul_comm, x.property.2.1], by rw [smul_mul_assoc, x.property.2.2]⟩
      nsmul_zero := fun x ↦ Subtype.ext (zero_smul ℕ x.val)
      nsmul_succ := fun n x ↦ Subtype.ext (succ_nsmul x.val n)
      zsmul_zero' := fun x ↦ Subtype.ext (zero_smul ℤ x.val)
      zsmul_succ' := fun n x ↦ Subtype.ext (SubNegMonoid.zsmul_succ' n x.val)
      zsmul_neg' := fun n x ↦ Subtype.ext (SubNegMonoid.zsmul_neg' n x.val) }
  let _instAlg : Algebra ℂ B :=
    { smul := fun c x ↦ ⟨c • x.val, A.smul_mem x.property.1 c,
        by rw [mul_smul_comm, x.property.2.1], by rw [smul_mul_assoc, x.property.2.2]⟩
      algebraMap :=
        { toFun := fun c ↦ ⟨c • p, A.smul_mem hp.1 c,
            by rw [mul_smul_comm, hp.2.1.isIdempotentElem.eq],
            by rw [smul_mul_assoc, hp.2.1.isIdempotentElem.eq]⟩
          map_one' := Subtype.ext (one_smul ℂ p)
          map_mul' := fun c d ↦ Subtype.ext <| by
            change (c * d) • p = (c • p) * (d • p)
            rw [smul_mul_assoc, mul_smul_comm, hp.2.1.isIdempotentElem.eq, smul_smul]
          map_zero' := Subtype.ext (zero_smul ℂ p)
          map_add' := fun c d ↦ Subtype.ext (add_smul c d p) }
      commutes' := fun c x ↦ Subtype.ext <| by
        change (c • p) * x.val = x.val * (c • p)
        rw [smul_mul_assoc, mul_smul_comm, x.property.2.1, x.property.2.2]
      smul_def' := fun c x ↦ Subtype.ext <| by
        change c • x.val = (c • p) * x.val
        rw [smul_mul_assoc, x.property.2.1] }
  let toA : B →ₗ[ℂ] A :=
    { toFun := fun x ↦ ⟨x.val, x.property.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have _instFinB : FiniteDimensional ℂ B :=
    Module.Finite.of_injective toA fun _ _ hxy ↦
      Subtype.ext (congrArg (fun z : A ↦ (z : E →L[ℂ] E)) hxy)
  have _instNontrivB : Nontrivial B :=
    ⟨⟨1, 0, fun h10 ↦ hp.2.2.1 (congrArg Subtype.val h10)⟩⟩
  let hB : B := ⟨h, hhA, hph, hhp⟩
  let R_alg : Subalgebra ℂ B := Algebra.adjoin ℂ {hB}
  let _instFinR : FiniteDimensional ℂ R_alg := inferInstance
  let hR : R_alg := ⟨hB, Algebra.subset_adjoin (Set.mem_singleton hB)⟩
  have hR_comm : ∀ u v : R_alg, u * v = v * u := by
    have hgen : ∀ x ∈ R_alg, x * hB = hB * x := fun x hx ↦
      Algebra.adjoin_induction (fun _ h ↦ by rw [Set.mem_singleton_iff.mp h])
        (fun c ↦ Algebra.commutes c hB) (fun _ _ _ _ ha hb ↦ by rw [add_mul, mul_add, ha, hb])
        (fun _ _ _ _ hx hy ↦ by rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]) hx
    intro ⟨u, hu⟩ ⟨v, hv⟩; apply Subtype.ext; change u * v = v * u
    refine Algebra.adjoin_induction
      (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact hgen u hu)
      (fun c ↦ (Algebra.commutes c u).symm)
      (fun _ _ _ _ ha hb ↦ by rw [mul_add, add_mul, ha, hb])
      (fun _ _ _ _ hx hy ↦ by rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]) hv
  have hR_star :
      ∀ w ∈ R_alg, ∃ w' ∈ R_alg, (w'.val : E →L[ℂ] E) = star (w.val : E →L[ℂ] E) := by
    intro w hw
    refine Algebra.adjoin_induction
      (p := fun w _ ↦ ∃ w' ∈ R_alg, (w'.val : E →L[ℂ] E) = star (w.val : E →L[ℂ] E))
      ?_ ?_ ?_ ?_ hw
    · rintro _ rfl
      exact ⟨hB, Algebra.subset_adjoin (Set.mem_singleton hB), hh_sa.symm⟩
    · intro c
      refine ⟨algebraMap ℂ B (star c), R_alg.algebraMap_mem _, ?_⟩
      change (star c) • p = star (c • p)
      rw [star_smul, hp.2.1.isSelfAdjoint.star_eq]
    · rintro x y _ _ ⟨x', hx', hxs⟩ ⟨y', hy', hys⟩
      refine ⟨x' + y', R_alg.add_mem hx' hy', ?_⟩
      change x'.val + y'.val = star (x.val + y.val)
      rw [star_add, hxs, hys]
    · rintro x y _ _ ⟨x', hx', hxs⟩ ⟨y', hy', hys⟩
      refine ⟨y' * x', R_alg.mul_mem hy' hx', ?_⟩
      change y'.val * x'.val = star (x.val * y.val)
      rw [star_mul, hxs, hys]
  have hR_reduced : ∀ w : R_alg, w * w = 0 → w = 0 := fun w hw2 ↦ by
    obtain ⟨w', hw', hws⟩ := hR_star w.val w.property
    let w_st : R_alg := ⟨w', hw'⟩
    have hcomm : w * w_st = w_st * w := hR_comm w w_st
    have hsq0 : (w_st * w) * (w_st * w) = 0 := by
      calc (w_st * w) * (w_st * w) = w_st * (w * w_st) * w := by simp only [mul_assoc]
        _ = w_st * (w_st * w) * w := by rw [hcomm]
        _ = w_st * w_st * (w * w) := by simp only [mul_assoc]
        _ = 0 := by rw [hw2, mul_zero]
    have hval0 : (star (w.val.val) * w.val.val) * (star (w.val.val) * w.val.val) = 0 := by
      have h0 : (w_st.val.val * w.val.val) * (w_st.val.val * w.val.val) = 0 :=
        congrArg (fun z : R_alg ↦ z.val.val) hsq0
      rwa [hws] at h0
    have hsa : star (star (w.val.val) * w.val.val) = star (w.val.val) * w.val.val := by
      rw [star_mul, star_star]
    have hn1 : ‖star (w.val.val) * w.val.val‖ * ‖star (w.val.val) * w.val.val‖ = 0 := by
      calc ‖star (w.val.val) * w.val.val‖ * ‖star (w.val.val) * w.val.val‖
          = ‖star (star (w.val.val) * w.val.val) * (star (w.val.val) * w.val.val)‖ :=
            (CStarRing.norm_star_mul_self).symm
        _ = 0 := by rw [hsa, hval0, norm_zero]
    have hn2 : ‖w.val.val‖ * ‖w.val.val‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, mul_self_eq_zero.mp hn1]
    exact Subtype.ext (Subtype.ext (norm_eq_zero.mp (mul_self_eq_zero.mp hn2)))
  let P : Polynomial ℂ := minpoly ℂ hR
  have hP_int : IsIntegral ℂ hR := Algebra.IsIntegral.isIntegral hR
  have hP_ne0 : P ≠ 0 := minpoly.ne_zero hP_int
  have hP_deg : 1 ≤ P.natDegree := minpoly.natDegree_pos hP_int
  by_cases hdeg1 : P.natDegree = 1
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
    have hP_mon : P.Monic := minpoly.monic hP_int
    have hlin : P = Polynomial.X - Polynomial.C r := by
      have hdvd : Polynomial.X - Polynomial.C r ∣ P := Polynomial.dvd_iff_isRoot.mpr hr
      rcases hdvd with ⟨Q, hQ⟩
      have hQdeg : Q.natDegree = 0 := by
        have h1 : (Polynomial.X - Polynomial.C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
        have hQ0 : Q ≠ 0 := fun h0 ↦ hP_ne0 (by rw [hQ, h0, mul_zero])
        have hxm : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
        rw [hQ, Polynomial.natDegree_mul hxm hQ0, h1] at hdeg1
        omega
      have hQmon : Q.Monic := by
        have hlc : (Polynomial.X - Polynomial.C r).leadingCoeff * Q.leadingCoeff = 1 := by
          rw [← Polynomial.leadingCoeff_mul, ← hQ]; exact hP_mon.leadingCoeff
        rw [Polynomial.monic_X_sub_C r |>.leadingCoeff, one_mul] at hlc
        exact hlc
      have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQmon hQdeg
      rw [hQ, hQ1, mul_one]
    have haev := minpoly.aeval ℂ hR
    change Polynomial.aeval hR P = 0 at haev
    rw [hlin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at haev
    refine ⟨r, ?_⟩
    have hval := congrArg (fun z : R_alg ↦ z.val.val) haev
    change h = r • p at hval; exact hval
  · have hdeg2 : 2 ≤ P.natDegree := by omega
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hQ0 : Q ≠ 0 := fun h0 ↦ hP_ne0 (by rw [hQ, h0, mul_zero])
    have hndvd : ¬ (Polynomial.X - Polynomial.C r) ∣ Q := by
      rintro ⟨G, hG⟩
      have hG0 : G ≠ 0 := fun h0 ↦ hQ0 (by rw [hG, h0, mul_zero])
      let w : R_alg := Polynomial.aeval hR ((Polynomial.X - Polynomial.C r) * G)
      have hw2 : w * w = 0 := by
        have hP_eq : P = (Polynomial.X - Polynomial.C r) * ((Polynomial.X - Polynomial.C r) * G) :=
          by rw [hQ, hG]
        have hmul_eq : ((Polynomial.X - Polynomial.C r) * G) *
            ((Polynomial.X - Polynomial.C r) * G) = P * G := by rw [hP_eq]; ring
        dsimp only [w]
        rw [← map_mul, hmul_eq, map_mul, minpoly.aeval, zero_mul]
      have hw0 : w = 0 := hR_reduced w hw2
      have hdeg_lt : ((Polynomial.X - Polynomial.C r) * G).natDegree < P.natDegree := by
        rw [hQ, hG, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r)
          (mul_ne_zero (Polynomial.X_sub_C_ne_zero r) hG0), Polynomial.natDegree_X_sub_C]
        omega
      have hne_deg : P.natDegree ≤ ((Polynomial.X - Polynomial.C r) * G).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ hR hw0)
          (mul_ne_zero (Polynomial.X_sub_C_ne_zero r) hG0)
      omega
    have hcop : IsCoprime (Polynomial.X - Polynomial.C r) Q :=
      (Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd.mpr hndvd
    obtain ⟨U, V, hUV⟩ := hcop
    let e₁ : R_alg := Polynomial.aeval hR (V * Q)
    have he₁_idem : e₁ * e₁ = e₁ := by
      have hid : (V * Q) * (1 - V * Q) = U * (Polynomial.X - Polynomial.C r) * (V * Q) := by
        rw [show 1 - V * Q = U * (Polynomial.X - Polynomial.C r) from
          sub_eq_iff_eq_add.mpr hUV.symm]; ring
      have h0 : e₁ * (1 - e₁) = 0 := by
        change Polynomial.aeval hR (V * Q) * (1 - Polynomial.aeval hR (V * Q)) = 0
        rw [← map_one (Polynomial.aeval (R := ℂ) hR), ← map_sub, ← map_mul, hid]
        rw [show U * (Polynomial.X - Polynomial.C r) * (V * Q) = P * (U * V) by rw [hQ]; ring]
        rw [map_mul, minpoly.aeval, zero_mul]
      rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm
    have he₁_ne0 : e₁ ≠ 0 := by
      intro h0
      have hQ_eq : Polynomial.aeval hR Q = 0 := by
        have hmul1 : Polynomial.aeval hR Q = Polynomial.aeval hR (U * P + (V * Q) * Q) := by
          rw [show U * P + (V * Q) * Q =
            (U * (Polynomial.X - Polynomial.C r) + V * Q) * Q by rw [hQ]; ring, hUV, one_mul]
        rw [hmul1, map_add, map_mul, minpoly.aeval, mul_zero, zero_add, map_mul]
        change e₁ * Polynomial.aeval hR Q = 0; rw [h0, zero_mul]
      have hQdeg : Q.natDegree < P.natDegree := by
        rw [hQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ0,
          Polynomial.natDegree_X_sub_C]; omega
      have hminQ : P.natDegree ≤ Q.natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ hR hQ_eq) hQ0
      omega
    have he₁_ne1 : e₁ ≠ 1 := by
      intro h1
      have hX_eq : Polynomial.aeval hR (Polynomial.X - Polynomial.C r) = 0 := by
        have h1' : e₁ * Polynomial.aeval hR (Polynomial.X - Polynomial.C r) = 0 := by
          change Polynomial.aeval hR (V * Q) *
            Polynomial.aeval hR (Polynomial.X - Polynomial.C r) = 0
          rw [← map_mul, show V * Q * (Polynomial.X - Polynomial.C r) = V * P by rw [hQ]; ring,
            map_mul, minpoly.aeval, mul_zero]
        rwa [h1, one_mul] at h1'
      have hXdeg : (Polynomial.X - Polynomial.C r).natDegree < P.natDegree := by
        rw [Polynomial.natDegree_X_sub_C]; omega
      have hminX : P.natDegree ≤ (Polynomial.X - Polynomial.C r).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ hR hX_eq)
          (Polynomial.X_sub_C_ne_zero r)
      omega
    obtain ⟨w', hw', hws⟩ := hR_star e₁.val e₁.property
    let e₁_st : R_alg := ⟨w', hw'⟩
    have hnorm_e₁ : e₁.val.val * star e₁.val.val = star e₁.val.val * e₁.val.val := by
      have hc : e₁.val.val * e₁_st.val.val = e₁_st.val.val * e₁.val.val :=
        congrArg (fun z : R_alg ↦ z.val.val) (hR_comm e₁ e₁_st)
      change e₁.val.val * w' = w' * e₁.val.val at hc; rwa [hws] at hc
    have he₁_sa : star e₁.val.val = e₁.val.val :=
      normal_idempotent_isSelfAdjoint (congrArg (fun z : R_alg ↦ z.val.val) he₁_idem) hnorm_e₁
    have he₁_proj : IsStarProjection e₁.val.val :=
      ⟨congrArg (fun z : R_alg ↦ z.val.val) he₁_idem, he₁_sa⟩
    rcases hp.2.2.2 e₁.val.val e₁.val.property.1 he₁_proj e₁.val.property.2.2 with h0 | h1
    · exact absurd (Subtype.ext (Subtype.ext h0)) he₁_ne0
    · exact absurd (Subtype.ext (Subtype.ext h1)) he₁_ne1

private lemma minimalProj_mul_mem_span {A : StarSubalgebra ℂ (E →L[ℂ] E)}
    (hA : FiniteDimensional ℂ A) {p : E →L[ℂ] E} (hp : IsMinimalProjIn A p)
    {a : E →L[ℂ] E} (haA : a ∈ A) :
    ∃ c : ℂ, p * a * p = c • p := by
  let x : E →L[ℂ] E := p * a * p
  have hxA : x ∈ A := mul_mem (mul_mem hp.1 haA) hp.1
  have hpx : p * x = x := by
    dsimp only [x]; rw [← mul_assoc, ← mul_assoc, hp.2.1.isIdempotentElem.eq]
  have hxp : x * p = x := by
    dsimp only [x]; rw [mul_assoc, hp.2.1.isIdempotentElem.eq]
  let h₁ : E →L[ℂ] E := ((2 : ℂ)⁻¹) • (x + star x)
  let h₂ : E →L[ℂ] E := (-Complex.I * (2 : ℂ)⁻¹) • (x - star x)
  have hh₁A : h₁ ∈ A := A.smul_mem (add_mem hxA (star_mem hxA)) _
  have hh₂A : h₂ ∈ A := A.smul_mem (sub_mem hxA (star_mem hxA)) _
  have hh₁_sa : star h₁ = h₁ := by
    dsimp only [h₁]
    rw [star_smul, star_add, star_star, add_comm]
    congr 1; simp
  have hh₂_sa : star h₂ = h₂ := by
    dsimp only [h₂]
    rw [star_smul, star_sub, star_star]
    have hst : star (-Complex.I * (2 : ℂ)⁻¹) = -(-Complex.I * (2 : ℂ)⁻¹) := by
      simp only [RCLike.star_def, map_mul, map_neg, Complex.conj_I, neg_neg,
        map_inv₀, map_ofNat]; norm_num
    rw [hst, neg_smul, ← smul_neg, neg_sub]
  have hp_sx : p * star x = star x := by
    have hs := congrArg star hxp
    rwa [star_mul, hp.2.1.isSelfAdjoint.star_eq] at hs
  have hsx_p : star x * p = star x := by
    have hs := congrArg star hpx
    rwa [star_mul, hp.2.1.isSelfAdjoint.star_eq] at hs
  obtain ⟨c₁, hc₁⟩ := minimalProj_sa_mul_mem_span hA hp hh₁A hh₁_sa
    (by dsimp only [h₁]; rw [mul_smul_comm, mul_add, hpx, hp_sx])
    (by dsimp only [h₁]; rw [smul_mul_assoc, add_mul, hxp, hsx_p])
  obtain ⟨c₂, hc₂⟩ := minimalProj_sa_mul_mem_span hA hp hh₂A hh₂_sa
    (by dsimp only [h₂]; rw [mul_smul_comm, mul_sub, hpx, hp_sx])
    (by dsimp only [h₂]; rw [smul_mul_assoc, sub_mul, hxp, hsx_p])
  have hx_eq : x = h₁ + Complex.I • h₂ := by
    dsimp only [h₁, h₂]
    rw [smul_smul, show Complex.I * (-Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ by
      calc Complex.I * (-Complex.I * (2 : ℂ)⁻¹)
          = -(Complex.I * Complex.I) * (2 : ℂ)⁻¹ := by ring
        _ = -(-1) * (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]
        _ = (2 : ℂ)⁻¹ := by ring]
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨c₁ + Complex.I * c₂, ?_⟩
  change x = (c₁ + Complex.I * c₂) • p
  rw [hx_eq, hc₁, hc₂, add_smul, smul_smul]

lemma minimalProj_partialIsometry {A : StarSubalgebra ℂ (E →L[ℂ] E)}
    (hA : FiniteDimensional ℂ A) {p q : E →L[ℂ] E} (hp : IsMinimalProjIn A p)
    (hq : IsMinimalProjIn A q) {a : E →L[ℂ] E} (haA : a ∈ A) (hne : p * a * q ≠ 0) :
    ∃ u ∈ A, p * u = u ∧ u * q = u ∧ star u * u = q ∧ u * star u = p := by
  let x : E →L[ℂ] E := p * a * q
  have hxA : x ∈ A := mul_mem (mul_mem hp.1 haA) hq.1
  have hpx : p * x = x := by
    dsimp only [x]; rw [← mul_assoc, ← mul_assoc, hp.2.1.isIdempotentElem.eq]
  have hxq : x * q = x := by dsimp only [x]; rw [mul_assoc, hq.2.1.isIdempotentElem.eq]
  obtain ⟨c, hc⟩ := minimalProj_mul_mem_span hA hq (mul_mem (star_mem hxA) hxA)
  have hqxq : q * (star x * x) * q = star x * x := by
    have h1 : q * star x = star x := by
      have hs := congrArg star hxq
      rwa [star_mul, hq.2.1.isSelfAdjoint.star_eq] at hs
    calc q * (star x * x) * q = (q * star x) * (x * q) := by simp only [mul_assoc]
      _ = star x * x := by rw [h1, hxq]
  rw [hqxq] at hc
  have hxx0 : star x * x ≠ 0 := fun h0 ↦ hne <| by
    have hn : ‖x‖ * ‖x‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
  have hc_ne0 : c ≠ 0 := fun h0 ↦ hxx0 (by rw [hc, h0, zero_smul])
  have hc_pos : 0 < c.re ∧ c.im = 0 := by
    have hnn : 0 ≤ c • q := hc ▸ star_mul_self_nonneg x
    have hqv : ∃ w : E, q w ≠ 0 := by
      by_contra hno; push Not at hno
      exact hq.2.2.1 (ContinuousLinearMap.ext fun w ↦ by simpa using hno w)
    obtain ⟨w, hqw⟩ := hqv
    have hqw_norm : 0 < (inner ℂ w (q w)).re := by
      have heq : inner ℂ w (q w) = inner ℂ (q w) (q w) := by
        calc inner ℂ w (q w) = inner ℂ w (q (q w)) :=
              congrArg (inner ℂ w)
                (congrArg (fun T : E →L[ℂ] E ↦ T w) hq.2.1.isIdempotentElem.eq).symm
          _ = inner ℂ ((star q) w) (q w) :=
              (ContinuousLinearMap.adjoint_inner_left q (q w) w).symm
          _ = inner ℂ (q w) (q w) := by rw [hq.2.1.isSelfAdjoint.star_eq]
      change 0 < RCLike.re (inner ℂ w (q w))
      rw [heq, inner_self_eq_norm_sq (𝕜 := ℂ) (q w)]
      exact pow_pos (norm_pos_iff.mpr hqw) 2
    have hcw : inner ℂ w ((c • q) w) = c * inner ℂ w (q w) := by
      rw [smul_apply, inner_smul_right]
    have hnn_w := (ContinuousLinearMap.nonneg_iff_isPositive.mp hnn).2 w
    rw [ContinuousLinearMap.reApplyInnerSelf_apply] at hnn_w
    change 0 ≤ (inner ℂ ((c • q) w) w).re at hnn_w
    rw [← inner_conj_symm, Complex.conj_re] at hnn_w
    have him : (inner ℂ w ((c • q) w)).im = 0 := Complex.conj_eq_iff_im.mp <| by
      rw [inner_conj_symm]; exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hnn).1 w w
    have hqw_im : (inner ℂ w (q w)).im = 0 := Complex.conj_eq_iff_im.mp <| by
      rw [inner_conj_symm]
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hq.2.1.isSelfAdjoint w w
    rw [hcw, Complex.mul_im, hqw_im, mul_zero, zero_add] at him
    have hc_im : c.im = 0 := (mul_eq_zero.mp him).resolve_right hqw_norm.ne'
    have hcre : 0 ≤ c.re * (inner ℂ w (q w)).re := by
      rw [hcw, Complex.mul_re, hqw_im, mul_zero, sub_zero] at hnn_w; exact hnn_w
    have hc_re_nn : 0 ≤ c.re := nonneg_of_mul_nonneg_left hcre hqw_norm
    exact ⟨lt_of_le_of_ne hc_re_nn (Ne.symm fun h0 ↦ hc_ne0 (Complex.ext h0 hc_im)), hc_im⟩
  let r : ℝ := Real.sqrt c.re
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hc_pos.1
  let u : E →L[ℂ] E := ((r⁻¹ : ℝ) : ℂ) • x
  have hu_star_u : star u * u = q := by
    dsimp only [u]
    rw [star_smul, smul_mul_assoc, mul_smul_comm, hc, smul_smul, smul_smul]
    have hcc : star ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * c = 1 := by
      have hre : c = (c.re : ℂ) := Complex.ext rfl hc_pos.2
      rw [hre, RCLike.star_def, Complex.conj_ofReal]
      norm_cast
      rw [show r⁻¹ * r⁻¹ * c.re = (r ^ 2)⁻¹ * c.re by ring, Real.sq_sqrt hc_pos.1.le,
        inv_mul_cancel₀ hc_pos.1.ne']
    rw [hcc, one_smul]
  have hu_u_star : u * star u = p := by
    have hpu : p * u = u := by dsimp only [u]; rw [mul_smul_comm, hpx]
    have hup : star u * p = star u := by
      have hs := congrArg star hpu; rwa [star_mul, hp.2.1.isSelfAdjoint.star_eq] at hs
    have hpuus : p * (u * star u) * p = u * star u := by
      calc p * (u * star u) * p = (p * u) * (star u * p) := by simp only [mul_assoc]
        _ = u * star u := by rw [hpu, hup]
    obtain ⟨d, hd⟩ := minimalProj_mul_mem_span hA hp
      (mul_mem (A.smul_mem hxA _) (star_mem (A.smul_mem hxA _)))
    rw [hpuus] at hd
    have hsq : (u * star u) * (u * star u) = u * star u := by
      calc u * star u * (u * star u) = u * (star u * u) * star u := by simp only [mul_assoc]
        _ = u * q * star u := by rw [hu_star_u]
        _ = u * star u := by rw [show u * q = u by dsimp only [u]; rw [smul_mul_assoc, hxq]]
    have hne_uu : u * star u ≠ 0 := fun h0 ↦ hq.2.2.1 <| by
      calc q = (star u * u) * (star u * u) := by rw [hu_star_u, hq.2.1.isIdempotentElem.eq]
        _ = star u * (u * star u) * u := by simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    have hd_ne0 : d ≠ 0 := fun h0 ↦ hne_uu (by rw [hd, h0, zero_smul])
    rw [hd, smul_mul_assoc, mul_smul_comm, hp.2.1.isIdempotentElem.eq, smul_smul] at hsq
    have hdd : (d * d - d) • p = 0 := by rw [sub_smul, hsq, sub_self]
    rcases smul_eq_zero.mp hdd with hd0 | hp0
    · have hd1 : d = 1 := sub_eq_zero.mp
        ((mul_eq_zero.mp (by linear_combination hd0 : d * (d - 1) = 0)).resolve_left hd_ne0)
      rw [hd, hd1, one_smul]
    · exact absurd hp0 hp.2.2.1
  exact ⟨u, A.smul_mem hxA _, by dsimp only [u]; rw [mul_smul_comm, hpx],
    by dsimp only [u]; rw [smul_mul_assoc, hxq], hu_star_u, hu_u_star⟩

lemma minProj_equiv_symm {A : StarSubalgebra ℂ (E →L[ℂ] E)}
    {p₁ p₂ : E →L[ℂ] E} (hp₁ : IsMinimalProjIn A p₁) (hp₂ : IsMinimalProjIn A p₂)
    {a : E →L[ℂ] E} (haA : a ∈ A) (hne : p₁ * a * p₂ ≠ 0) :
    ∃ b ∈ A, p₂ * b * p₁ ≠ 0 :=
  ⟨star a, star_mem haA, fun h0 ↦ hne <| by
    have hs := congrArg star h0
    rwa [star_zero, star_mul, star_mul, star_star,
      hp₁.2.1.isSelfAdjoint.star_eq, hp₂.2.1.isSelfAdjoint.star_eq, ← mul_assoc] at hs⟩

lemma minProj_equiv_trans {A : StarSubalgebra ℂ (E →L[ℂ] E)}
    (hA : FiniteDimensional ℂ A) {p₁ p₂ p₃ : E →L[ℂ] E}
    (hp₁ : IsMinimalProjIn A p₁) (hp₂ : IsMinimalProjIn A p₂)
    (hp₃ : IsMinimalProjIn A p₃) {a b : E →L[ℂ] E} (haA : a ∈ A)
    (hab : p₁ * a * p₂ ≠ 0) (hbA : b ∈ A) (hbc : p₂ * b * p₃ ≠ 0) :
    ∃ c ∈ A, p₁ * c * p₃ ≠ 0 := by
  obtain ⟨u, huA, hqu, _, hss, _⟩ := minimalProj_partialIsometry hA hp₁ hp₂ haA hab
  obtain ⟨v, hvA, hqv, hvq, hvv, _⟩ := minimalProj_partialIsometry hA hp₂ hp₃ hbA hbc
  refine ⟨u * v, mul_mem huA hvA, fun h0 ↦ hp₃.2.2.1 ?_⟩
  have huv0 : u * v = 0 := by
    calc u * v = (p₁ * u) * (v * p₃) := by rw [hqu, hvq]
      _ = p₁ * (u * v) * p₃ := by simp only [mul_assoc]
      _ = 0 := h0
  have h1 : star v * p₂ = star v := by
    have hs := congrArg star hqv; rwa [star_mul, hp₂.2.1.isSelfAdjoint.star_eq] at hs
  calc p₃ = star v * p₂ * v := by rw [h1, hvv]
    _ = star v * (star u * u) * v := by rw [hss]
    _ = star v * star u * (u * v) := by simp only [mul_assoc]
    _ = 0 := by rw [huv0, mul_zero]

/-- Construct a `FinMatrixUnits` from partial isometries linking a minimal projection
partition. -/
noncomputable def mkMatrixUnitsOfPartialIsom
    {A : StarSubalgebra ℂ (E →L[ℂ] E)} (hA : FiniteDimensional ℂ A)
    {M : ℕ} (q : ℕ → E →L[ℂ] E)
    (hq_min : ∀ i < M, IsMinimalProjIn A (q i))
    (hq_orth : ∀ i j, i < M → j < M → i ≠ j → q i * q j = 0)
    (hq_sum : ∑ i ∈ Finset.range M, q i = 1)
    (R : ℕ) (hR : 1 ≤ R) (d : ℕ → ℕ) (hd : ∀ r < R, 1 ≤ d r)
    (rep : ℕ → ℕ) (hrep : ∀ r < R, rep r < M)
    (idx : ℕ → ℕ → ℕ)
    (hidx_lt : ∀ r i, r < R → i < d r → idx r i < M)
    (hidx_inj : ∀ r₁ r₂ i₁ i₂, r₁ < R → r₂ < R → i₁ < d r₁ →
      i₂ < d r₂ → idx r₁ i₁ = idx r₂ i₂ → r₁ = r₂ ∧ i₁ = i₂)
    (hidx_surj : ∀ m < M, ∃ r < R, ∃ i < d r, idx r i = m)
    (hnot_equiv : ∀ r₁ r₂ i₁ i₂, r₁ < R → r₂ < R → i₁ < d r₁ →
      i₂ < d r₂ → r₁ ≠ r₂ →
      ∀ a ∈ A, q (idx r₁ i₁) * a * q (idx r₂ i₂) = 0)
    (u : ℕ → ℕ → (E →L[ℂ] E))
    (hu_mem : ∀ r i, r < R → i < d r → u r i ∈ A)
    (hu_left : ∀ r i, r < R → i < d r → q (rep r) * u r i = u r i)
    (hu_right : ∀ r i, r < R → i < d r → u r i * q (idx r i) = u r i)
    (hu_ss : ∀ r i, r < R → i < d r → star (u r i) * u r i = q (idx r i))
    (hu_us : ∀ r i, r < R → i < d r → u r i * star (u r i) = q (rep r)) :
    FinMatrixUnits A where
  R := R
  d := d
  e r i j := star (u r i) * u r j
  hR := hR
  hd := hd
  hmem r i j hr hi hj := mul_mem (star_mem (hu_mem r i hr hi)) (hu_mem r j hr hj)
  hdiag_ne r i hr hi := by
    rw [hu_ss r i hr hi]
    exact (hq_min _ (hidx_lt r i hr hi)).2.2.1
  hmul r₁ r₂ i j k l hr₁ hr₂ hi hj hk hl := by
    by_cases h : r₁ = r₂ ∧ j = k
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have h1 : star (u r₁ i) * q (rep r₁) = star (u r₁ i) := by
        have hs := congrArg star (hu_left r₁ i hr₁ hi)
        rwa [star_mul, (hq_min _ (hrep r₁ hr₁)).2.1.isSelfAdjoint.star_eq] at hs
      calc (star (u r₁ i) * u r₁ j) * (star (u r₁ j) * u r₁ l)
          = star (u r₁ i) * (u r₁ j * star (u r₁ j)) * u r₁ l := by simp only [mul_assoc]
        _ = star (u r₁ i) * q (rep r₁) * u r₁ l := by rw [hu_us r₁ j hr₁ hj]
        _ = star (u r₁ i) * u r₁ l := by rw [h1]
    · simp only [h, ↓reduceIte]
      have hne_idx : idx r₁ j ≠ idx r₂ k := fun heq ↦ by
        obtain ⟨hr, hjk⟩ := hidx_inj r₁ r₂ j k hr₁ hr₂ hj hk heq
        exact h ⟨hr, hjk⟩
      have hsq : q (idx r₂ k) * star (u r₂ k) = star (u r₂ k) := by
        have hs := congrArg star (hu_right r₂ k hr₂ hk)
        rwa [star_mul, (hq_min _ (hidx_lt r₂ k hr₂ hk)).2.1.isSelfAdjoint.star_eq] at hs
      have hq0 : q (idx r₁ j) * q (idx r₂ k) = 0 :=
        hq_orth _ _ (hidx_lt r₁ j hr₁ hj) (hidx_lt r₂ k hr₂ hk) hne_idx
      calc (star (u r₁ i) * u r₁ j) * (star (u r₂ k) * u r₂ l)
          = star (u r₁ i) * (u r₁ j * q (idx r₁ j)) *
              (q (idx r₂ k) * star (u r₂ k)) * u r₂ l := by
            rw [hu_right r₁ j hr₁ hj, hsq]; simp only [mul_assoc]
        _ = star (u r₁ i) * u r₁ j * (q (idx r₁ j) * q (idx r₂ k)) *
              star (u r₂ k) * u r₂ l := by simp only [mul_assoc]
        _ = 0 := by rw [hq0, mul_zero, zero_mul, zero_mul]
  hstar r i j _ _ _ := by rw [star_mul, star_star]
  hone := by
    have hdiag : ∀ r ∈ Finset.range R, ∑ i ∈ Finset.range (d r), star (u r i) * u r i =
          ∑ i ∈ Finset.range (d r), q (idx r i) := fun r hr ↦
      Finset.sum_congr rfl fun i hi ↦
        hu_ss r i (Finset.mem_range.mp hr) (Finset.mem_range.mp hi)
    rw [Finset.sum_congr rfl hdiag]
    let S := (Finset.range R).sigma fun r ↦ Finset.range (d r)
    have hbij : ∑ p ∈ S, q (idx p.1 p.2) = ∑ m ∈ Finset.range M, q m := by
      refine Finset.sum_bij (fun p _ ↦ idx p.1 p.2) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hr, hi⟩
        exact Finset.mem_range.mpr (hidx_lt p.1 p.2 (Finset.mem_range.mp hr)
          (Finset.mem_range.mp hi))
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_sigma.mp hp₁ with ⟨hr₁, hi₁⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨hr₂, hi₂⟩
        obtain ⟨h1, h2⟩ := hidx_inj p₁.1 p₂.1 p₁.2 p₂.2 (Finset.mem_range.mp hr₁)
          (Finset.mem_range.mp hr₂) (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂) heq
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro m hm
        obtain ⟨r, hr, i, hi, hri⟩ := hidx_surj m (Finset.mem_range.mp hm)
        exact ⟨⟨r, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hr,
          Finset.mem_range.mpr hi⟩, hri⟩
      · intro _ _; rfl
    dsimp only [S] at hbij
    rw [← Finset.sum_sigma' (f := fun r i ↦ q (idx r i))] at hbij; exact hbij.trans hq_sum
  hspan a haA := by
    have hdiag : ∀ r ∈ Finset.range R, ∑ i ∈ Finset.range (d r), q (idx r i) =
          ∑ i ∈ Finset.range (d r), star (u r i) * u r i := fun r hr ↦
      Finset.sum_congr rfl fun i hi ↦
        (hu_ss r i (Finset.mem_range.mp hr) (Finset.mem_range.mp hi)).symm
    have hq_one : ∑ r ∈ Finset.range R, ∑ i ∈ Finset.range (d r), q (idx r i) = 1 := by
      have hsum_eq : ∑ r ∈ Finset.range R, ∑ i ∈ Finset.range (d r), q (idx r i) =
          ∑ m ∈ Finset.range M, q m := by
        rw [Finset.sum_sigma' (f := fun r i ↦ q (idx r i))]
        refine Finset.sum_bij (fun p _ ↦ idx p.1 p.2) ?_ ?_ ?_ ?_
        · intro p hp; rcases Finset.mem_sigma.mp hp with ⟨hr, hi⟩
          exact Finset.mem_range.mpr (hidx_lt p.1 p.2 (Finset.mem_range.mp hr)
            (Finset.mem_range.mp hi))
        · intro p₁ hp₁ p₂ hp₂ heq
          rcases Finset.mem_sigma.mp hp₁ with ⟨hr₁, hi₁⟩
          rcases Finset.mem_sigma.mp hp₂ with ⟨hr₂, hi₂⟩
          obtain ⟨h1, h2⟩ := hidx_inj p₁.1 p₂.1 p₁.2 p₂.2 (Finset.mem_range.mp hr₁)
            (Finset.mem_range.mp hr₂) (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂) heq
          exact Sigma.ext h1 (heq_of_eq h2)
        · intro m hm
          obtain ⟨r, hr, i, hi, hri⟩ := hidx_surj m (Finset.mem_range.mp hm)
          exact ⟨⟨r, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hr,
            Finset.mem_range.mpr hi⟩, hri⟩
        · intro _ _; rfl
      rw [hsum_eq, hq_sum]
    have hblock : ∀ r i j, r < R → i < d r → j < d r →
        ∃ c : ℂ, q (idx r i) * a * q (idx r j) = c • (star (u r i) * u r j) := by
      intro r i j hr hi hj
      let x := u r i * a * star (u r j)
      have hxA : x ∈ A :=
        mul_mem (mul_mem (hu_mem r i hr hi) haA) (star_mem (hu_mem r j hr hj))
      obtain ⟨c, hc⟩ := minimalProj_mul_mem_span hA (hq_min _ (hrep r hr)) hxA
      have hqxq : q (rep r) * x * q (rep r) = x := by
        have hr1 : star (u r j) * q (rep r) = star (u r j) := by
          have hs := congrArg star (hu_left r j hr hj)
          rwa [star_mul, (hq_min _ (hrep r hr)).2.1.isSelfAdjoint.star_eq] at hs
        calc q (rep r) * (u r i * a * star (u r j)) * q (rep r)
            = (q (rep r) * u r i) * a * (star (u r j) * q (rep r)) := by simp only [mul_assoc]
          _ = u r i * a * star (u r j) := by rw [hu_left r i hr hi, hr1]
      rw [hqxq] at hc; refine ⟨c, ?_⟩
      calc q (idx r i) * a * q (idx r j)
          = (star (u r i) * u r i) * a * (star (u r j) * u r j) := by
            rw [hu_ss r i hr hi, hu_ss r j hr hj]
        _ = star (u r i) * x * u r j := by dsimp only [x]; simp only [mul_assoc]
        _ = star (u r i) * (c • q (rep r)) * u r j := by rw [hc]
        _ = c • ((star (u r i) * q (rep r)) * u r j) := by rw [mul_smul_comm, smul_mul_assoc]
        _ = c • (star (u r i) * u r j) := by
            have h1 : star (u r i) * q (rep r) = star (u r i) := by
              have hs := congrArg star (hu_left r i hr hi)
              rwa [star_mul, (hq_min _ (hrep r hr)).2.1.isSelfAdjoint.star_eq] at hs
            rw [h1]
    let coeff : ℕ → ℕ → ℕ → ℂ := fun r i j ↦
      if h : r < R ∧ i < d r ∧ j < d r then
        Classical.choose (hblock r i j h.1 h.2.1 h.2.2)
      else 0
    refine ⟨coeff, ?_⟩
    have ha1 : a = 1 * a * 1 := by rw [one_mul, mul_one]
    conv_lhs => rw [ha1, ← hq_one]
    rw [Finset.sum_mul]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
    have hr₁' := Finset.mem_range.mp hr₁
    refine Finset.sum_congr rfl fun i₁ hi₁ ↦ ?_
    have hi₁' := Finset.mem_range.mp hi₁
    have hdiag_split :
        (∑ r₂ ∈ Finset.range R, ∑ j ∈ Finset.range (d r₂), q (idx r₁ i₁) * a * q (idx r₂ j)) =
        ∑ j ∈ Finset.range (d r₁), q (idx r₁ i₁) * a * q (idx r₁ j) := by
      rw [Finset.sum_eq_single r₁]
      · intro r₂ hr₂ hne
        exact Finset.sum_eq_zero fun j hj ↦ hnot_equiv r₁ r₂ i₁ j hr₁'
          (Finset.mem_range.mp hr₂) hi₁' (Finset.mem_range.mp hj) hne.symm a haA
      · intro hno; exact absurd hr₁ hno
    rw [hdiag_split]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    simp only [coeff, hr₁', hi₁', hj', and_self, ↓reduceDIte]
    exact Classical.choose_spec (hblock r₁ i₁ j hr₁' hi₁' hj')

/-- Build a `FinMatrixUnits` from a finite orthogonal partition of minimal projections. -/
noncomputable def matrixUnitsOfMinProjPartition
    {A : StarSubalgebra ℂ (E →L[ℂ] E)} (hA : FiniteDimensional ℂ A)
    {M : ℕ} (hM : 1 ≤ M) (q : ℕ → E →L[ℂ] E)
    (hq_min : ∀ i < M, IsMinimalProjIn A (q i))
    (hq_orth : ∀ i j, i < M → j < M → i ≠ j → q i * q j = 0)
    (hq_sum : ∑ i ∈ Finset.range M, q i = 1) :
    FinMatrixUnits A := by
  let equiv : ℕ → ℕ → Prop := fun i j ↦
    i < M ∧ j < M ∧ ∃ a ∈ A, q i * a * q j ≠ 0
  have heq_refl : ∀ i < M, equiv i i := fun i hi ↦ by
    refine ⟨hi, hi, 1, A.one_mem, ?_⟩
    rw [mul_one, (hq_min i hi).2.1.isIdempotentElem.eq]; exact (hq_min i hi).2.2.1
  have heq_symm : ∀ {i j}, equiv i j → equiv j i := fun ⟨hi, hj, _, haA, hne⟩ ↦
    ⟨hj, hi, minProj_equiv_symm (hq_min _ hi) (hq_min _ hj) haA hne⟩
  have heq_trans : ∀ {i j k}, equiv i j → equiv j k → equiv i k :=
    fun ⟨hi, hj, _, haA, hab⟩ ⟨_, hk, _, hbA, hbc⟩ ↦
      ⟨hi, hk, minProj_equiv_trans hA (hq_min _ hi) (hq_min _ hj) (hq_min _ hk)
        haA hab hbA hbc⟩
  let _instDecEqv : ∀ i j, Decidable (equiv i j) := fun _ _ ↦ Classical.propDecidable _
  let minClass : ℕ → ℕ := fun i ↦
    if hi : i < M then
      ((Finset.range M).filter fun r ↦ equiv r i).min'
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, heq_refl i hi⟩⟩
    else 0
  have hmc_lt : ∀ i, i < M → minClass i < M := fun i hi ↦ by
    simp only [minClass, hi, ↓reduceDIte]
    exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
  have hmc_eqv : ∀ i, i < M → equiv (minClass i) i := fun i hi ↦ by
    simp only [minClass, hi, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.min'_mem ((Finset.range M).filter fun r ↦ equiv r i)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, heq_refl i hi⟩⟩)).2
  have hmc_eq_of_eqv : ∀ {i j}, equiv i j → minClass i = minClass j := fun {i j} hij ↦ by
    have hi : i < M := hij.1; have hj : j < M := hij.2.1
    simp only [minClass, hi, hj, ↓reduceDIte]; congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hr, hri⟩ ↦ ⟨hr, heq_trans hri hij⟩,
      fun ⟨hr, hrj⟩ ↦ ⟨hr, heq_trans hrj (heq_symm hij)⟩⟩
  let repFinset : Finset ℕ := (Finset.range M).image minClass
  let reps : List ℕ := repFinset.sort (· ≤ ·)
  let R : ℕ := reps.length
  have hR_pos : 1 ≤ R := List.length_pos_of_mem ((Finset.mem_sort (· ≤ ·)).mpr
    (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩))
  let rep : ℕ → ℕ := fun r ↦ if hr : r < R then reps[r] else 0
  have hrep_mem : ∀ r < R, rep r ∈ repFinset := fun r hr ↦ by
    simp only [rep, hr, ↓reduceDIte]; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hr)
  have hrep_lt : ∀ r < R, rep r < M := fun r hr ↦ by
    obtain ⟨i, hi, hmc⟩ := Finset.mem_image.mp (hrep_mem r hr)
    rw [← hmc]; exact hmc_lt i (Finset.mem_range.mp hi)
  have hrep_inj : ∀ r₁ r₂, r₁ < R → r₂ < R → rep r₁ = rep r₂ → r₁ = r₂ := by
    intro r₁ r₂ hr₁ hr₂ heq; simp only [rep, hr₁, hr₂, ↓reduceDIte] at heq
    exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp heq
  have hrep_fix : ∀ r < R, minClass (rep r) = rep r := fun r hr ↦ by
    obtain ⟨i, hi, hmc⟩ := Finset.mem_image.mp (hrep_mem r hr)
    rw [← hmc]; exact hmc_eq_of_eqv (hmc_eqv i (Finset.mem_range.mp hi))
  let classList : ℕ → List ℕ := fun r ↦
    ((Finset.range M).filter fun j ↦ equiv (rep r) j).sort (· ≤ ·)
  let d : ℕ → ℕ := fun r ↦ (classList r).length
  have hd_pos : ∀ r < R, 1 ≤ d r := fun r hr ↦ List.length_pos_of_mem
    ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hrep_lt r hr), heq_refl _ (hrep_lt r hr)⟩))
  let idx : ℕ → ℕ → ℕ := fun r i ↦ if hi : i < d r then (classList r)[i] else 0
  have hidx_eqv : ∀ r i, r < R → i < d r → equiv (rep r) (idx r i) := fun r i hr hi ↦ by
    simp only [idx, hi, ↓reduceDIte]
    exact (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))).2
  have hidx_lt : ∀ r i, r < R → i < d r → idx r i < M := fun r i hr hi ↦
    (hidx_eqv r i hr hi).2.1
  have hidx_inj : ∀ r₁ r₂ i₁ i₂, r₁ < R → r₂ < R → i₁ < d r₁ →
      i₂ < d r₂ → idx r₁ i₁ = idx r₂ i₂ → r₁ = r₂ ∧ i₁ = i₂ := by
    intro r₁ r₂ i₁ i₂ hr₁ hr₂ hi₁ hi₂ heq
    have he1 := hidx_eqv r₁ i₁ hr₁ hi₁; have he2 := hidx_eqv r₂ i₂ hr₂ hi₂
    rw [← heq] at he2
    have hmc : rep r₁ = rep r₂ := by
      rw [← hrep_fix r₁ hr₁, ← hrep_fix r₂ hr₂]
      exact hmc_eq_of_eqv (heq_trans he1 (heq_symm he2))
    obtain rfl := hrep_inj r₁ r₂ hr₁ hr₂ hmc
    simp only [idx, hi₁, hi₂, ↓reduceDIte] at heq
    exact ⟨rfl, (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp heq⟩
  have hidx_surj : ∀ m < M, ∃ r < R, ∃ i < d r, idx r i = m := fun m hm ↦ by
    have hmem : minClass m ∈ repFinset :=
      Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩
    obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hmem)
    have hr' : r < R := hr
    have hrep_r : rep r = minClass m := by simp only [rep, hr', ↓reduceDIte]; exact hr_eq
    have heqv_m : equiv (rep r) m := by rw [hrep_r]; exact hmc_eqv m hm
    have hm_cl : m ∈ classList r := (Finset.mem_sort (· ≤ ·)).mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, heqv_m⟩)
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hm_cl
    have hi' : i < d r := hi
    exact ⟨r, hr', i, hi', by simp only [idx, hi', ↓reduceDIte]; exact hi_eq⟩
  have hnot_equiv : ∀ r₁ r₂ i₁ i₂,
      r₁ < R → r₂ < R → i₁ < d r₁ → i₂ < d r₂ → r₁ ≠ r₂ →
      ∀ a ∈ A, q (idx r₁ i₁) * a * q (idx r₂ i₂) = 0 := by
    intro r₁ r₂ i₁ i₂ hr₁ hr₂ hi₁ hi₂ hne a haA; by_contra hnz
    have hrr : equiv (rep r₁) (rep r₂) := heq_trans (hidx_eqv r₁ i₁ hr₁ hi₁)
      (heq_trans ⟨hidx_lt r₁ i₁ hr₁ hi₁, hidx_lt r₂ i₂ hr₂ hi₂, a, haA, hnz⟩
        (heq_symm (hidx_eqv r₂ i₂ hr₂ hi₂)))
    exact hne (hrep_inj r₁ r₂ hr₁ hr₂ (by
      rw [← hrep_fix r₁ hr₁, ← hrep_fix r₂ hr₂]; exact hmc_eq_of_eqv hrr))
  have hu_ex : ∀ r i, r < R → i < d r →
      ∃ u ∈ A, q (rep r) * u = u ∧ u * q (idx r i) = u ∧
        star u * u = q (idx r i) ∧ u * star u = q (rep r) := by
    intro r i hr hi; obtain ⟨_, _, a, haA, hne⟩ := hidx_eqv r i hr hi
    exact minimalProj_partialIsometry hA (hq_min _ (hrep_lt r hr))
      (hq_min _ (hidx_lt r i hr hi)) haA hne
  let u : ℕ → ℕ → (E →L[ℂ] E) := fun r i ↦
    if h : r < R ∧ i < d r then Classical.choose (hu_ex r i h.1 h.2) else 0
  have hu_p : ∀ r i, r < R → i < d r → u r i ∈ A ∧ q (rep r) * u r i = u r i ∧
      u r i * q (idx r i) = u r i ∧ star (u r i) * u r i = q (idx r i) ∧
      u r i * star (u r i) = q (rep r) := fun r i hr hi ↦ by
    simp only [u, hr, hi, and_self, ↓reduceDIte]; exact Classical.choose_spec (hu_ex r i hr hi)
  exact mkMatrixUnitsOfPartialIsom hA q hq_min hq_orth hq_sum R hR_pos d hd_pos rep hrep_lt
    idx hidx_lt hidx_inj hidx_surj hnot_equiv u (fun r i hr hi ↦ (hu_p r i hr hi).1)
    (fun r i hr hi ↦ (hu_p r i hr hi).2.1) (fun r i hr hi ↦ (hu_p r i hr hi).2.2.1)
    (fun r i hr hi ↦ (hu_p r i hr hi).2.2.2.1) (fun r i hr hi ↦ (hu_p r i hr hi).2.2.2.2)

/-- Every finite-dimensional unital $*$-subalgebra of operators on a nontrivial Hilbert space
admits a finite Artin–Wedderburn matrix-unit system. -/
noncomputable def matrixUnitsOfFiniteDimensional [Nontrivial E]
    (A : StarSubalgebra ℂ (E →L[ℂ] E)) (hA : FiniteDimensional ℂ A) :
    FinMatrixUnits A := by
  let ex := exists_minProj_decomp A hA A.one_mem
    ⟨IsIdempotentElem.one, IsSelfAdjoint.one (E →L[ℂ] E)⟩ one_ne_zero
  let hs := ex.choose_spec.choose_spec
  exact matrixUnitsOfMinProjPartition hA hs.1 ex.choose_spec.choose
    hs.2.1 hs.2.2.1 hs.2.2.2.1

private lemma isMinimalProj_conj_partialIsom {B : StarSubalgebra ℂ (E →L[ℂ] E)}
    {u p0 pi q : E →L[ℂ] E} (hu : u ∈ B) (hpi : IsStarProjection pi)
    (hq : IsMinimalProjIn B q) (hus : u * star u = pi) (hsu : star u * u = p0)
    (hq0 : q * p0 = q ∧ p0 * q = q) (hpi_u : pi * u = u) (_hu_p0 : u * p0 = u) :
    IsMinimalProjIn B (u * q * star u) := by
  have hsuq : star u * u * q = q := by rw [hsu, hq0.2]
  have hqsu : q * star u * u = q := by rw [mul_assoc, hsu, hq0.1]
  have hid : IsIdempotentElem (u * q * star u) := by
    dsimp only [IsIdempotentElem]
    calc (u * q * star u) * (u * q * star u)
        = u * ((q * star u * u) * q) * star u := by simp only [mul_assoc]
      _ = u * (q * q) * star u := by rw [hqsu]
      _ = u * q * star u := by rw [hq.2.1.isIdempotentElem.eq]
  have hsa : IsSelfAdjoint (u * q * star u) := by
    dsimp only [IsSelfAdjoint]
    rw [star_mul, star_mul, star_star, hq.2.1.isSelfAdjoint.star_eq, ← mul_assoc]
  refine ⟨mul_mem (mul_mem hu hq.1) (star_mem hu), ⟨hid, hsa⟩, fun h0 ↦ hq.2.2.1 ?_, ?_⟩
  · calc q = star u * u * q * star u * u := by rw [hsuq, hqsu]
      _ = star u * (u * q * star u) * u := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  · intro p hpB hp hpq
    let p' := star u * p * u
    have hp'B : p' ∈ B := mul_mem (mul_mem (star_mem hu) hpB) hu
    have hp'q : p' * q = p' := Eq.symm <| calc
      p' = star u * (p * (u * q * star u)) * u := by dsimp only [p']; rw [hpq]
      _ = star u * p * u * (q * (star u * u)) := by simp only [mul_assoc]
      _ = (star u * p * u) * q := by rw [hsu, hq0.1]
    have hqp : (u * q * star u) * p = p := by
      have hs := congrArg star hpq
      rwa [star_mul, hp.isSelfAdjoint.star_eq, hsa.star_eq] at hs
    have hpi_p : pi * p = p ∧ p * pi = p := by
      have hui : pi * (u * q * star u) = u * q * star u := by
        rw [← mul_assoc, ← mul_assoc, hpi_u]
      have hiu : (u * q * star u) * pi = u * q * star u := by
        have hst : star u * pi = star u := by
          have hs := congrArg star hpi_u
          rwa [star_mul, hpi.isSelfAdjoint.star_eq] at hs
        rw [mul_assoc, hst]
      exact ⟨calc pi * p = pi * ((u * q * star u) * p) := by conv_lhs => rw [← hqp]
          _ = (pi * (u * q * star u)) * p := by rw [← mul_assoc]
          _ = p := by rw [hui, hqp],
        calc p * pi = (p * (u * q * star u)) * pi := by conv_lhs => rw [← hpq]
          _ = p * ((u * q * star u) * pi) := by rw [mul_assoc]
          _ = p := by rw [hiu, hpq]⟩
    have hp'_proj : IsStarProjection p' :=
      ⟨calc (star u * p * u) * (star u * p * u)
            = star u * (p * (u * star u) * p) * u := by simp only [mul_assoc]
          _ = star u * (p * p) * u := by rw [hus, hpi_p.2]
          _ = star u * p * u := by rw [hp.isIdempotentElem.eq],
       by dsimp only [IsSelfAdjoint, p']
          rw [star_mul, star_mul, star_star, hp.isSelfAdjoint.star_eq, ← mul_assoc]⟩
    have hrec := fun {x : E →L[ℂ] E} (hx : p' = x) ↦
      calc p = pi * p * pi := by rw [hpi_p.1, hpi_p.2]
        _ = u * p' * star u := by dsimp only [p']; rw [← hus]; simp only [mul_assoc]
        _ = u * x * star u := by rw [hx]
    rcases hq.2.2.2 p' hp'B hp'_proj hp'q with h0 | h1
    · left; exact (hrec h0).trans (by rw [mul_zero, zero_mul])
    · right; exact hrec h1

/-- Given `A ≤ B` with `B` finite-dimensional and a matrix-unit system `sysA` for `A`,
constructs a matrix-unit system `sysB` for `B` together with a `{0, 1}`-coefficient inclusion
map `incl` expressing every matrix unit of `A` as a sum of matrix units of `B`. -/
lemma exists_adapted_matrixUnits
    {A B : StarSubalgebra ℂ (E →L[ℂ] E)} (hle : A ≤ B) (hB : FiniteDimensional ℂ B)
    (sysA : FinMatrixUnits A) :
    ∃ (sysB : FinMatrixUnits B)
      (incl : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool),
      ∀ r i j, r < sysA.R → i < sysA.d r → j < sysA.d r →
        sysA.e r i j =
          ∑ s ∈ Finset.range sysB.R, ∑ a ∈ Finset.range (sysB.d s),
            ∑ b ∈ Finset.range (sysB.d s),
              if incl r i j s a b then sysB.e s a b else 0 := by
  have he00_proj : ∀ r < sysA.R, IsStarProjection (sysA.e r 0 0) := fun r hr ↦
    ⟨by change sysA.e r 0 0 * sysA.e r 0 0 = sysA.e r 0 0
        rw [sysA.hmul r r 0 0 0 0 hr hr (sysA.hd r hr) (sysA.hd r hr)
          (sysA.hd r hr) (sysA.hd r hr)]; simp,
     sysA.hstar r 0 0 hr (sysA.hd r hr) (sysA.hd r hr)⟩
  have hdec : ∀ r < sysA.R, ∃ (m : ℕ) (q : ℕ → E →L[ℂ] E),
      1 ≤ m ∧ (∀ t < m, IsMinimalProjIn B (q t)) ∧
      (∀ t₁ t₂, t₁ < m → t₂ < m → t₁ ≠ t₂ → q t₁ * q t₂ = 0) ∧
      (∑ t ∈ Finset.range m, q t = sysA.e r 0 0) ∧
      (∀ t < m, q t * sysA.e r 0 0 = q t ∧ sysA.e r 0 0 * q t = q t) := fun r hr ↦
    exists_minProj_decomp B hB (hle (sysA.hmem r 0 0 hr (sysA.hd r hr) (sysA.hd r hr)))
      (he00_proj r hr) (sysA.hdiag_ne r 0 hr (sysA.hd r hr))
  let m : ℕ → ℕ := fun r ↦ if hr : r < sysA.R then Classical.choose (hdec r hr) else 1
  let q0 : ℕ → ℕ → E →L[ℂ] E := fun r t ↦
    if hr : r < sysA.R then Classical.choose (Classical.choose_spec (hdec r hr)) t else 0
  have hm_pos : ∀ r < sysA.R, 1 ≤ m r := fun r hr ↦ by
    simp only [m, hr, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hdec r hr))).1
  have hq0_min : ∀ r < sysA.R, ∀ t < m r, IsMinimalProjIn B (q0 r t) := fun r hr t ht ↦ by
    simp only [m, q0, hr, ↓reduceDIte] at ht ⊢
    exact (Classical.choose_spec (Classical.choose_spec (hdec r hr))).2.1 t ht
  have hq0_orth : ∀ r < sysA.R, ∀ t₁ t₂, t₁ < m r → t₂ < m r → t₁ ≠ t₂ →
      q0 r t₁ * q0 r t₂ = 0 := fun r hr t₁ t₂ ht₁ ht₂ hne ↦ by
    simp only [m, q0, hr, ↓reduceDIte] at ht₁ ht₂ ⊢
    exact (Classical.choose_spec (Classical.choose_spec
      (hdec r hr))).2.2.1 t₁ t₂ ht₁ ht₂ hne
  have hq0_sum : ∀ r < sysA.R,
      ∑ t ∈ Finset.range (m r), q0 r t = sysA.e r 0 0 := fun r hr ↦ by
    simp only [m, q0, hr, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hdec r hr))).2.2.2.1
  have hq0_mul : ∀ r < sysA.R, ∀ t < m r,
      q0 r t * sysA.e r 0 0 = q0 r t ∧ sysA.e r 0 0 * q0 r t = q0 r t := fun r hr t ht ↦ by
    simp only [m, q0, hr, ↓reduceDIte] at ht ⊢
    exact (Classical.choose_spec (Classical.choose_spec (hdec r hr))).2.2.2.2 t ht
  let triples : List (ℕ × ℕ × ℕ) :=
    (List.range sysA.R).flatMap fun r ↦
      (List.range (sysA.d r)).flatMap fun i ↦ (List.range (m r)).map fun t ↦ (r, i, t)
  let M : ℕ := triples.length
  have htriples_nodup : triples.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun r _ ↦ List.nodup_flatMap.mpr
      ⟨fun i _ ↦ List.nodup_range.map fun t₁ t₂ h ↦
          congrArg (fun z : ℕ × ℕ × ℕ ↦ z.2.2) h,
       List.nodup_range.imp fun {i₁ i₂} hdis x hx₁ hx₂ ↦ ?_⟩,
      List.nodup_range.imp fun {r₁ r₂} hdis x hx₁ hx₂ ↦ ?_⟩
    · rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨_, _, h⟩
      exact hdis (congrArg (fun z : ℕ × ℕ × ℕ ↦ z.2.1) h).symm
    · rcases List.mem_flatMap.mp hx₁ with ⟨_, _, hx₁⟩
      rcases List.mem_flatMap.mp hx₂ with ⟨_, _, hx₂⟩
      rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨_, _, h⟩
      exact hdis (congrArg Prod.fst h).symm
  have hmem_triples : ∀ r i t,
      (r, i, t) ∈ triples ↔ r < sysA.R ∧ i < sysA.d r ∧ t < m r := fun r i t ↦ by
    simp [triples, List.mem_flatMap, List.mem_map, List.mem_range]
  have hM_pos : 1 ≤ M := List.length_pos_of_mem
    ((hmem_triples 0 0 0).mpr ⟨sysA.hR, sysA.hd 0 sysA.hR, hm_pos 0 sysA.hR⟩)
  let triOf : ℕ → ℕ × ℕ × ℕ := fun k ↦ if hk : k < M then triples[k] else (0, 0, 0)
  have htriOf_mem : ∀ k < M,
      (triOf k).1 < sysA.R ∧ (triOf k).2.1 < sysA.d (triOf k).1 ∧
        (triOf k).2.2 < m (triOf k).1 := fun k hk ↦ by
    simp only [triOf, hk, ↓reduceDIte]; exact (hmem_triples _ _ _).mp (List.getElem_mem hk)
  have htriOf_inj : ∀ k₁ k₂, k₁ < M → k₂ < M →
      triOf k₁ = triOf k₂ → k₁ = k₂ := fun k₁ k₂ hk₁ hk₂ heq ↦ by
    simp only [triOf, hk₁, hk₂, ↓reduceDIte] at heq
    exact (List.Nodup.getElem_inj_iff htriples_nodup).mp heq
  let _instDec : DecidablePred (fun x : ℕ × ℕ × ℕ ↦ x ∈ triples) :=
    fun _ ↦ Classical.propDecidable _
  have htriOf_ex : ∀ r i t, r < sysA.R → i < sysA.d r → t < m r →
      ∃ k < M, triOf k = (r, i, t) := fun r i t hr hi ht ↦ by
    obtain ⟨k, hk, hkt⟩ := List.getElem_of_mem ((hmem_triples r i t).mpr ⟨hr, hi, ht⟩)
    have hk' : k < M := hk
    exact ⟨k, hk', by simp only [triOf, hk', ↓reduceDIte]; exact hkt⟩
  let qAt : ℕ → ℕ → ℕ → E →L[ℂ] E :=
    fun r i t ↦ sysA.e r i 0 * q0 r t * sysA.e r 0 i
  let q : ℕ → E →L[ℂ] E := fun k ↦ qAt (triOf k).1 (triOf k).2.1 (triOf k).2.2
  have hqAt_min : ∀ r i t, r < sysA.R → i < sysA.d r → t < m r →
      IsMinimalProjIn B (qAt r i t) := fun r i t hr hi ht ↦ by
    have h0r := sysA.hd r hr
    have hpi : IsStarProjection (sysA.e r i i) :=
      ⟨by change sysA.e r i i * sysA.e r i i = sysA.e r i i
          rw [sysA.hmul r r i i i i hr hr hi hi hi hi]; simp, sysA.hstar r i i hr hi hi⟩
    have hst : star (sysA.e r i 0) = sysA.e r 0 i := sysA.hstar r i 0 hr hi h0r
    have hmul : ∀ {a b c d : ℕ}, a < sysA.d r → b < sysA.d r → c < sysA.d r →
        d < sysA.d r → b = c → sysA.e r a b * sysA.e r c d = sysA.e r a d :=
      fun {a b c d} ha hb hc hd hbc ↦ by
        rw [sysA.hmul r r a b c d hr hr ha hb hc hd]; simp [hbc]
    rw [show qAt r i t = sysA.e r i 0 * q0 r t * star (sysA.e r i 0) by rw [hst]]
    exact isMinimalProj_conj_partialIsom (hle (sysA.hmem r i 0 hr hi h0r)) hpi
      (hq0_min r hr t ht) (by rw [hst]; exact hmul hi h0r h0r hi rfl)
      (by rw [hst]; exact hmul h0r hi hi h0r rfl)
      (hq0_mul r hr t ht) (hmul hi hi hi h0r rfl) (hmul hi h0r h0r h0r rfl)
  have hq_min : ∀ k < M, IsMinimalProjIn B (q k) := fun k hk ↦
    hqAt_min _ _ _ (htriOf_mem k hk).1 (htriOf_mem k hk).2.1 (htriOf_mem k hk).2.2
  have hqAt_orth : ∀ r₁ i₁ t₁ r₂ i₂ t₂, r₁ < sysA.R → i₁ < sysA.d r₁ →
      t₁ < m r₁ → r₂ < sysA.R → i₂ < sysA.d r₂ → t₂ < m r₂ →
      (r₁, i₁, t₁) ≠ (r₂, i₂, t₂) → qAt r₁ i₁ t₁ * qAt r₂ i₂ t₂ = 0 :=
    fun r₁ i₁ t₁ r₂ i₂ t₂ hr₁ hi₁ ht₁ hr₂ hi₂ ht₂ hne ↦ by
    dsimp only [qAt]
    by_cases hri : r₁ = r₂ ∧ i₁ = i₂
    · rcases hri with ⟨rfl, rfl⟩
      have ht_ne : t₁ ≠ t₂ := fun h ↦ hne (by subst h; rfl)
      have h00 : sysA.e r₁ 0 i₁ * sysA.e r₁ i₁ 0 = sysA.e r₁ 0 0 := by
        rw [sysA.hmul r₁ r₁ 0 i₁ i₁ 0 hr₁ hr₁ (sysA.hd r₁ hr₁) hi₁ hi₁
          (sysA.hd r₁ hr₁)]; simp
      calc (sysA.e r₁ i₁ 0 * q0 r₁ t₁ * sysA.e r₁ 0 i₁) *
            (sysA.e r₁ i₁ 0 * q0 r₁ t₂ * sysA.e r₁ 0 i₁)
          = sysA.e r₁ i₁ 0 * (q0 r₁ t₁ * (sysA.e r₁ 0 i₁ * sysA.e r₁ i₁ 0) *
              q0 r₁ t₂) * sysA.e r₁ 0 i₁ := by simp only [mul_assoc]
        _ = sysA.e r₁ i₁ 0 * (q0 r₁ t₁ * q0 r₁ t₂) * sysA.e r₁ 0 i₁ := by
            rw [h00, (hq0_mul r₁ hr₁ t₁ ht₁).1]
        _ = 0 := by rw [hq0_orth r₁ hr₁ t₁ t₂ ht₁ ht₂ ht_ne, mul_zero, zero_mul]
    · have h0_eq0 : sysA.e r₁ 0 i₁ * sysA.e r₂ i₂ 0 = 0 := by
        rw [sysA.hmul r₁ r₂ 0 i₁ i₂ 0 hr₁ hr₂ (sysA.hd r₁ hr₁) hi₁ hi₂
          (sysA.hd r₂ hr₂)]; simp [hri]
      calc (sysA.e r₁ i₁ 0 * q0 r₁ t₁ * sysA.e r₁ 0 i₁) *
            (sysA.e r₂ i₂ 0 * q0 r₂ t₂ * sysA.e r₂ 0 i₂)
          = sysA.e r₁ i₁ 0 * q0 r₁ t₁ *
              (sysA.e r₁ 0 i₁ * sysA.e r₂ i₂ 0) * q0 r₂ t₂ *
              sysA.e r₂ 0 i₂ := by simp only [mul_assoc]
        _ = 0 := by rw [h0_eq0, mul_zero, zero_mul, zero_mul]
  have hq_orth : ∀ k₁ k₂, k₁ < M → k₂ < M → k₁ ≠ k₂ → q k₁ * q k₂ = 0 :=
    fun k₁ k₂ hk₁ hk₂ hne ↦ hqAt_orth _ _ _ _ _ _
      (htriOf_mem k₁ hk₁).1 (htriOf_mem k₁ hk₁).2.1 (htriOf_mem k₁ hk₁).2.2
      (htriOf_mem k₂ hk₂).1 (htriOf_mem k₂ hk₂).2.1 (htriOf_mem k₂ hk₂).2.2
      (fun h ↦ hne (htriOf_inj k₁ k₂ hk₁ hk₂ h))
  have hq_sum : ∑ k ∈ Finset.range M, q k = 1 := by
    let S := (Finset.range sysA.R).sigma fun r ↦
      (Finset.range (sysA.d r)).sigma fun i ↦ Finset.range (m r)
    have hbij : ∑ k ∈ Finset.range M, q k = ∑ x ∈ S, qAt x.1 x.2.1 x.2.2 := by
      refine Finset.sum_bij (fun k _ ↦ ⟨(triOf k).1, ⟨(triOf k).2.1, (triOf k).2.2⟩⟩)
        (fun k hk ↦ by
          have hm := htriOf_mem k (Finset.mem_range.mp hk)
          exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hm.1,
            Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hm.2.1, Finset.mem_range.mpr hm.2.2⟩⟩)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ htriOf_inj k₁ k₂ (Finset.mem_range.mp hk₁)
          (Finset.mem_range.mp hk₂) (Prod.ext (congrArg Sigma.fst heq)
            (Prod.ext (congrArg (fun z : Σ r : ℕ, Σ _ : ℕ, ℕ ↦ z.2.1) heq)
              (congrArg (fun z : Σ r : ℕ, Σ _ : ℕ, ℕ ↦ z.2.2) heq))))
        (fun x hx ↦ by
          rcases Finset.mem_sigma.mp hx with ⟨hr, hix⟩
          rcases Finset.mem_sigma.mp hix with ⟨hi, ht⟩
          obtain ⟨k, hk, hkt⟩ := htriOf_ex x.1 x.2.1 x.2.2 (Finset.mem_range.mp hr)
            (Finset.mem_range.mp hi) (Finset.mem_range.mp ht)
          exact ⟨k, Finset.mem_range.mpr hk, by rw [hkt]⟩) (fun _ _ ↦ rfl)
    rw [hbij]; dsimp only [S]
    rw [← Finset.sum_sigma' (f := fun r (p : Σ _ : ℕ, ℕ) ↦ qAt r p.1 p.2)]
    have hinner : ∀ r ∈ Finset.range sysA.R,
        (∑ x ∈ (Finset.range (sysA.d r)).sigma fun i ↦ Finset.range (m r),
          qAt r x.1 x.2) =
        ∑ i ∈ Finset.range (sysA.d r), sysA.e r i i := fun r hr ↦ by
      have hr' := Finset.mem_range.mp hr
      rw [← Finset.sum_sigma' (f := fun i t ↦ qAt r i t)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      dsimp only [qAt]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hq0_sum r hr']
      rw [sysA.hmul r r i 0 0 0 hr' hr' hi' (sysA.hd r hr') (sysA.hd r hr') (sysA.hd r hr')]
      simp only [↓reduceIte, and_self]
      rw [sysA.hmul r r i 0 0 i hr' hr' hi' (sysA.hd r hr') (sysA.hd r hr') hi']
      simp only [↓reduceIte, and_self]
    rw [Finset.sum_congr rfl hinner, sysA.hone]
  let equivB : (ℕ × ℕ) → (ℕ × ℕ) → Prop := fun p₁ p₂ ↦
    p₁.1 < sysA.R ∧ p₁.2 < m p₁.1 ∧ p₂.1 < sysA.R ∧ p₂.2 < m p₂.1 ∧
      ∃ b ∈ B, q0 p₁.1 p₁.2 * b * q0 p₂.1 p₂.2 ≠ 0
  have heqB_refl : ∀ r t, r < sysA.R → t < m r → equivB (r, t) (r, t) := fun r t hr ht ↦ by
    refine ⟨hr, ht, hr, ht, 1, B.one_mem, ?_⟩
    rw [mul_one, (hq0_min r hr t ht).2.1.isIdempotentElem.eq]
    exact (hq0_min r hr t ht).2.2.1
  have heqB_symm : ∀ {p₁ p₂}, equivB p₁ p₂ → equivB p₂ p₁ :=
    fun ⟨hr₁, ht₁, hr₂, ht₂, _, hbB, hne⟩ ↦
      ⟨hr₂, ht₂, hr₁, ht₁,
        minProj_equiv_symm (hq0_min _ hr₁ _ ht₁) (hq0_min _ hr₂ _ ht₂) hbB hne⟩
  have heqB_trans :
      ∀ {p₁ p₂ p₃}, equivB p₁ p₂ → equivB p₂ p₃ → equivB p₁ p₃ :=
    fun ⟨hr₁, ht₁, hr₂, ht₂, _, haB, hab⟩ ⟨_, _, hr₃, ht₃, _, hbB, hbc⟩ ↦
      ⟨hr₁, ht₁, hr₃, ht₃,
        minProj_equiv_trans hB (hq0_min _ hr₁ _ ht₁) (hq0_min _ hr₂ _ ht₂)
          (hq0_min _ hr₃ _ ht₃) haB hab hbB hbc⟩
  let corners : List (ℕ × ℕ) :=
    (List.range sysA.R).flatMap fun r ↦ (List.range (m r)).map fun t ↦ (r, t)
  have hmem_corners : ∀ r t, (r, t) ∈ corners ↔ r < sysA.R ∧ t < m r := fun r t ↦ by
    simp [corners, List.mem_flatMap, List.mem_map, List.mem_range]
  let _instDecEqvB : ∀ p₁ p₂, Decidable (equivB p₁ p₂) :=
    fun _ _ ↦ Classical.propDecidable _
  let cornerCodes : Finset ℕ := (corners.map fun p ↦ Nat.pair p.1 p.2).toFinset
  let minCorner : (ℕ × ℕ) → (ℕ × ℕ) := fun p ↦
    if hp : p.1 < sysA.R ∧ p.2 < m p.1 then
      Nat.unpair ((cornerCodes.filter fun c ↦ equivB (Nat.unpair c) p).min'
        ⟨Nat.pair p.1 p.2, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨p, (hmem_corners p.1 p.2).mpr hp, rfl⟩),
          by rw [Nat.unpair_pair]; exact heqB_refl p.1 p.2 hp.1 hp.2⟩⟩)
    else (0, 0)
  have hmcB_mem : ∀ r t, r < sysA.R → t < m r →
      (minCorner (r, t)).1 < sysA.R ∧ (minCorner (r, t)).2 < m (minCorner (r, t)).1 := by
    intro r t hr ht
    simp only [minCorner, hr, ht, and_self, ↓reduceDIte]
    have hmem := (Finset.mem_filter.mp (Finset.min'_mem
      (cornerCodes.filter fun c ↦ equivB (Nat.unpair c) (r, t))
      ⟨Nat.pair r t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨(r, t), (hmem_corners r t).mpr ⟨hr, ht⟩, rfl⟩),
        by rw [Nat.unpair_pair]; exact heqB_refl r t hr ht⟩⟩)).1
    obtain ⟨q, hq, hqc⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    rw [← hqc, Nat.unpair_pair]; exact (hmem_corners q.1 q.2).mp hq
  have hmcB_eqv : ∀ r t, r < sysA.R → t < m r → equivB (minCorner (r, t)) (r, t) := by
    intro r t hr ht
    simp only [minCorner, hr, ht, and_self, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.min'_mem
      (cornerCodes.filter fun c ↦ equivB (Nat.unpair c) (r, t))
      ⟨Nat.pair r t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨(r, t), (hmem_corners r t).mpr ⟨hr, ht⟩, rfl⟩),
        by rw [Nat.unpair_pair]; exact heqB_refl r t hr ht⟩⟩)).2
  have hmcB_eq_of_eqv : ∀ {p₁ p₂}, equivB p₁ p₂ → minCorner p₁ = minCorner p₂ := by
    intro p₁ p₂ hp
    simp only [minCorner, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, and_self, ↓reduceDIte]
    congr 1; congr 1; ext c; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hc, hcp⟩ ↦ ⟨hc, heqB_trans hcp hp⟩,
      fun ⟨hc, hcp⟩ ↦ ⟨hc, heqB_trans hcp (heqB_symm hp)⟩⟩
  let repCorners : List (ℕ × ℕ) := (corners.map minCorner).dedup
  let R_B : ℕ := repCorners.length
  have hRB_pos : 1 ≤ R_B := List.length_pos_of_mem (List.mem_dedup.mpr
    (List.mem_map.mpr ⟨(0, 0), (hmem_corners 0 0).mpr ⟨sysA.hR, hm_pos 0 sysA.hR⟩, rfl⟩))
  let repC : ℕ → ℕ × ℕ := fun s ↦ if hs : s < R_B then repCorners[s] else (0, 0)
  have hrepC_mem : ∀ s < R_B, repC s ∈ repCorners := fun s hs ↦ by
    simp only [repC, hs, ↓reduceDIte]; exact List.getElem_mem hs
  have hrepC_lt : ∀ s < R_B,
      (repC s).1 < sysA.R ∧ (repC s).2 < m (repC s).1 := fun s hs ↦ by
    obtain ⟨p, hp, hmc⟩ := List.mem_map.mp (List.mem_dedup.mp (hrepC_mem s hs))
    have hpm := (hmem_corners p.1 p.2).mp hp
    rw [← hmc]; exact hmcB_mem p.1 p.2 hpm.1 hpm.2
  have hrepC_inj : ∀ s₁ s₂,
      s₁ < R_B → s₂ < R_B → repC s₁ = repC s₂ → s₁ = s₂ := by
    intro s₁ s₂ hs₁ hs₂ heq
    simp only [repC, hs₁, hs₂, ↓reduceDIte] at heq
    exact (List.Nodup.getElem_inj_iff (List.nodup_dedup _)).mp heq
  have hrepC_fix : ∀ s < R_B, minCorner (repC s) = repC s := fun s hs ↦ by
    obtain ⟨p, hp, hmc⟩ := List.mem_map.mp (List.mem_dedup.mp (hrepC_mem s hs))
    have hpm := (hmem_corners p.1 p.2).mp hp
    rw [← hmc]; exact hmcB_eq_of_eqv (hmcB_eqv p.1 p.2 hpm.1 hpm.2)
  let repK : ℕ → ℕ := fun s ↦
    if hs : s < R_B then
      Classical.choose (htriOf_ex (repC s).1 0 (repC s).2
        (hrepC_lt s hs).1 (sysA.hd _ (hrepC_lt s hs).1) (hrepC_lt s hs).2)
    else 0
  have hrepK_lt : ∀ s < R_B, repK s < M := fun s hs ↦ by
    simp only [repK, hs, ↓reduceDIte]
    exact (Classical.choose_spec (htriOf_ex (repC s).1 0 (repC s).2
      (hrepC_lt s hs).1 (sysA.hd _ (hrepC_lt s hs).1) (hrepC_lt s hs).2)).1
  have hrepK_tri : ∀ s < R_B,
      triOf (repK s) = ((repC s).1, 0, (repC s).2) := fun s hs ↦ by
    simp only [repK, hs, ↓reduceDIte]
    exact (Classical.choose_spec (htriOf_ex (repC s).1 0 (repC s).2
      (hrepC_lt s hs).1 (sysA.hd _ (hrepC_lt s hs).1) (hrepC_lt s hs).2)).2
  have hq_repK : ∀ s < R_B, q (repK s) = q0 (repC s).1 (repC s).2 := fun s hs ↦ by
    dsimp only [q]; rw [hrepK_tri s hs]; dsimp only [qAt]
    rw [(hq0_mul _ (hrepC_lt s hs).1 _ (hrepC_lt s hs).2).2,
      (hq0_mul _ (hrepC_lt s hs).1 _ (hrepC_lt s hs).2).1]
  let classKList : ℕ → List ℕ := fun s ↦
    ((Finset.range M).filter fun k ↦
      equivB (repC s) ((triOf k).1, (triOf k).2.2)).sort (· ≤ ·)
  let d_B : ℕ → ℕ := fun s ↦ (classKList s).length
  have hdB_pos : ∀ s < R_B, 1 ≤ d_B s := fun s hs ↦ by
    refine List.length_pos_of_mem ((Finset.mem_sort (· ≤ ·)).mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrepK_lt s hs), ?_⟩))
    rw [hrepK_tri s hs]
    exact heqB_refl (repC s).1 (repC s).2 (hrepC_lt s hs).1 (hrepC_lt s hs).2
  let idxB : ℕ → ℕ → ℕ := fun s a ↦ if ha : a < d_B s then (classKList s)[a] else 0
  have hidxB_eqv : ∀ s a, s < R_B → a < d_B s →
      idxB s a < M ∧
        equivB (repC s) ((triOf (idxB s a)).1, (triOf (idxB s a)).2.2) := fun s a hs ha ↦ by
    simp only [idxB, ha, ↓reduceDIte]
    have hm := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem ha))
    exact ⟨Finset.mem_range.mp hm.1, hm.2⟩
  have hidxB_lt : ∀ s a, s < R_B → a < d_B s → idxB s a < M := fun s a hs ha ↦
    (hidxB_eqv s a hs ha).1
  have hidxB_inj : ∀ s₁ s₂ a₁ a₂,
      s₁ < R_B → s₂ < R_B → a₁ < d_B s₁ → a₂ < d_B s₂ →
      idxB s₁ a₁ = idxB s₂ a₂ → s₁ = s₂ ∧ a₁ = a₂ := by
    intro s₁ s₂ a₁ a₂ hs₁ hs₂ ha₁ ha₂ heq
    have he2 := (hidxB_eqv s₂ a₂ hs₂ ha₂).2
    rw [← heq] at he2
    have hmc : repC s₁ = repC s₂ := by
      rw [← hrepC_fix s₁ hs₁, ← hrepC_fix s₂ hs₂]
      exact hmcB_eq_of_eqv (heqB_trans (hidxB_eqv s₁ a₁ hs₁ ha₁).2 (heqB_symm he2))
    have hs_eq := hrepC_inj s₁ s₂ hs₁ hs₂ hmc
    subst hs_eq
    simp only [idxB, ha₁, ha₂, ↓reduceDIte] at heq
    exact ⟨rfl, (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp heq⟩
  have hidxB_surj : ∀ k < M, ∃ s < R_B, ∃ a < d_B s, idxB s a = k := fun k hk ↦ by
    have hkm := htriOf_mem k hk
    have hmem : minCorner ((triOf k).1, (triOf k).2.2) ∈ repCorners :=
      List.mem_dedup.mpr (List.mem_map.mpr
        ⟨_, (hmem_corners _ _).mpr ⟨hkm.1, hkm.2.2⟩, rfl⟩)
    obtain ⟨s, hs, hs_eq⟩ := List.getElem_of_mem hmem
    have hs' : s < R_B := hs
    have hrep_s : repC s = minCorner ((triOf k).1, (triOf k).2.2) := by
      simp only [repC, hs', ↓reduceDIte]; exact hs_eq
    have hk_cl : k ∈ classKList s := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hk, hrep_s ▸ hmcB_eqv _ _ hkm.1 hkm.2.2⟩)
    obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem hk_cl
    have ha' : a < d_B s := ha
    exact ⟨s, hs', a, ha', by simp only [idxB, ha', ↓reduceDIte]; exact ha_eq⟩
  have hnot_equivB : ∀ s₁ s₂ a₁ a₂, s₁ < R_B → s₂ < R_B →
      a₁ < d_B s₁ → a₂ < d_B s₂ → s₁ ≠ s₂ → ∀ b ∈ B,
      q (idxB s₁ a₁) * b * q (idxB s₂ a₂) = 0 := by
    intro s₁ s₂ a₁ a₂ hs₁ hs₂ ha₁ ha₂ hne b hbB
    have hk₁ := htriOf_mem (idxB s₁ a₁) (hidxB_lt s₁ a₁ hs₁ ha₁)
    have hk₂ := htriOf_mem (idxB s₂ a₂) (hidxB_lt s₂ a₂ hs₂ ha₂)
    have heqv₁ := (hidxB_eqv s₁ a₁ hs₁ ha₁).2
    have heqv₂ := (hidxB_eqv s₂ a₂ hs₂ ha₂).2
    rcases ht₁ : triOf (idxB s₁ a₁) with ⟨r₁, i₁, w₁⟩
    rcases ht₂ : triOf (idxB s₂ a₂) with ⟨r₂, i₂, w₂⟩
    rw [ht₁] at hk₁ heqv₁; rw [ht₂] at hk₂ heqv₂
    by_contra hnz
    let b' := sysA.e r₁ 0 i₁ * b * sysA.e r₂ i₂ 0
    have hb'B : b' ∈ B := mul_mem
      (mul_mem (hle (sysA.hmem r₁ 0 i₁ hk₁.1 (sysA.hd r₁ hk₁.1) hk₁.2.1)) hbB)
      (hle (sysA.hmem r₂ i₂ 0 hk₂.1 hk₂.2.1 (sysA.hd r₂ hk₂.1)))
    have hqb'q : q0 r₁ w₁ * b' * q0 r₂ w₂ ≠ 0 := fun h0 ↦ hnz <| by
      calc q (idxB s₁ a₁) * b * q (idxB s₂ a₂)
          = sysA.e r₁ i₁ 0 * (q0 r₁ w₁ * b' * q0 r₂ w₂) * sysA.e r₂ 0 i₂ := by
            dsimp only [q, qAt, b']; rw [ht₁, ht₂]; simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    have hss : equivB (repC s₁) (repC s₂) :=
      heqB_trans heqv₁ (heqB_trans ⟨hk₁.1, hk₁.2.2, hk₂.1, hk₂.2.2, b', hb'B, hqb'q⟩
        (heqB_symm heqv₂))
    exact hne (hrepC_inj s₁ s₂ hs₁ hs₂ (by
      rw [← hrepC_fix s₁ hs₁, ← hrepC_fix s₂ hs₂]; exact hmcB_eq_of_eqv hss))
  have hv0_ex : ∀ s r t, s < R_B → equivB (repC s) (r, t) →
      ∃ v ∈ B, q (repK s) * v = v ∧ v * q0 r t = v ∧
        star v * v = q0 r t ∧ v * star v = q (repK s) := by
    intro s r t hs ⟨_, _, hr, ht, b, hbB, hne⟩
    rw [hq_repK s hs]
    exact minimalProj_partialIsometry hB
      (hq0_min _ (hrepC_lt s hs).1 _ (hrepC_lt s hs).2) (hq0_min r hr t ht) hbB hne
  let v0 : ℕ → ℕ → ℕ → (E →L[ℂ] E) := fun s r t ↦
    if h : s < R_B ∧ equivB (repC s) (r, t) then
      Classical.choose (hv0_ex s r t h.1 h.2)
    else 0
  let uB : ℕ → ℕ → (E →L[ℂ] E) := fun s a ↦
    v0 s (triOf (idxB s a)).1 (triOf (idxB s a)).2.2 *
      sysA.e (triOf (idxB s a)).1 0 (triOf (idxB s a)).2.1
  have huB_props : ∀ s a, s < R_B → a < d_B s →
      uB s a ∈ B ∧ q (repK s) * uB s a = uB s a ∧
        uB s a * q (idxB s a) = uB s a ∧
        star (uB s a) * uB s a = q (idxB s a) ∧
        uB s a * star (uB s a) = q (repK s) := by
    intro s a hs ha
    have heqv := (hidxB_eqv s a hs ha).2
    have htri := htriOf_mem (idxB s a) (hidxB_lt s a hs ha)
    let r := (triOf (idxB s a)).1; let i := (triOf (idxB s a)).2.1
    let t := (triOf (idxB s a)).2.2
    let v := Classical.choose (hv0_ex s r t hs heqv)
    have hv := Classical.choose_spec (hv0_ex s r t hs heqv)
    have hv0_eq : v0 s r t = v := by
      dsimp only [v0]; rw [dite_eq_left_of_eq_true (eq_true ⟨hs, heqv⟩)]
    have h0r := sysA.hd r htri.1
    have he0i_mem : sysA.e r 0 i ∈ B := hle (sysA.hmem r 0 i htri.1 h0r htri.2.1)
    have hst : star (sysA.e r 0 i) = sysA.e r i 0 := sysA.hstar r 0 i htri.1 h0r htri.2.1
    have he_0i_i0 : sysA.e r 0 i * sysA.e r i 0 = sysA.e r 0 0 := by
      rw [sysA.hmul r r 0 i i 0 htri.1 htri.1 h0r htri.2.1 htri.2.1 h0r]; simp
    dsimp only [uB]; rw [hv0_eq]
    refine ⟨mul_mem hv.1 he0i_mem, ?_, ?_, ?_, ?_⟩
    · rw [← mul_assoc, hv.2.1]
    · change (v * sysA.e r 0 i) * qAt r i t = _
      calc (v * sysA.e r 0 i) * (sysA.e r i 0 * q0 r t * sysA.e r 0 i)
          = v * ((sysA.e r 0 i * sysA.e r i 0) * q0 r t) * sysA.e r 0 i := by
            simp only [mul_assoc]
        _ = (v * q0 r t) * sysA.e r 0 i := by
            rw [he_0i_i0, (hq0_mul r htri.1 t htri.2.2).2]
        _ = v * sysA.e r 0 i := by rw [hv.2.2.1]
    · change star (v * sysA.e r 0 i) * (v * sysA.e r 0 i) = qAt r i t
      rw [star_mul, hst]
      calc sysA.e r i 0 * star v * (v * sysA.e r 0 i)
          = sysA.e r i 0 * (star v * v) * sysA.e r 0 i := by simp only [mul_assoc]
        _ = sysA.e r i 0 * q0 r t * sysA.e r 0 i := by rw [hv.2.2.2.1]
    · rw [star_mul, hst]
      calc v * sysA.e r 0 i * (sysA.e r i 0 * star v)
          = v * (sysA.e r 0 i * sysA.e r i 0) * star v := by simp only [mul_assoc]
        _ = (v * q0 r t) * sysA.e r 0 0 * star v := by rw [he_0i_i0, hv.2.2.1]
        _ = v * (q0 r t * sysA.e r 0 0) * star v := by simp only [mul_assoc]
        _ = v * q0 r t * star v := by rw [(hq0_mul r htri.1 t htri.2.2).1]
        _ = q (repK s) := by rw [hv.2.2.1, hv.2.2.2.2]
  let sysB : FinMatrixUnits B :=
    mkMatrixUnitsOfPartialIsom hB q hq_min hq_orth hq_sum R_B hRB_pos d_B hdB_pos
      repK hrepK_lt idxB hidxB_lt hidxB_inj hidxB_surj hnot_equivB uB
      (fun s a hs ha ↦ (huB_props s a hs ha).1)
      (fun s a hs ha ↦ (huB_props s a hs ha).2.1)
      (fun s a hs ha ↦ (huB_props s a hs ha).2.2.1)
      (fun s a hs ha ↦ (huB_props s a hs ha).2.2.2.1)
      (fun s a hs ha ↦ (huB_props s a hs ha).2.2.2.2)
  let incl : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun r i j s a b ↦
    decide (s < R_B ∧ a < d_B s ∧ b < d_B s ∧
      (triOf (idxB s a)).1 = r ∧ (triOf (idxB s a)).2.1 = i ∧
      (triOf (idxB s b)).1 = r ∧ (triOf (idxB s b)).2.1 = j ∧
      (triOf (idxB s a)).2.2 = (triOf (idxB s b)).2.2)
  refine ⟨sysB, incl, fun r i j hr hi hj ↦ ?_⟩
  let S_B := (Finset.range sysB.R).sigma fun s ↦
    (Finset.range (sysB.d s)).sigma fun a ↦ Finset.range (sysB.d s)
  have hsum_flat :
      (∑ s ∈ Finset.range sysB.R, ∑ a ∈ Finset.range (sysB.d s),
        ∑ b ∈ Finset.range (sysB.d s), if incl r i j s a b then sysB.e s a b else 0) =
      ∑ p ∈ S_B.filter (fun p ↦ incl r i j p.1 p.2.1 p.2.2 = true),
        sysB.e p.1 p.2.1 p.2.2 := by
    rw [Finset.sum_filter]; dsimp only [S_B]
    rw [← Finset.sum_sigma' (f := fun s (p : Σ _ : ℕ, ℕ) ↦
      if incl r i j s p.1 p.2 = true then sysB.e s p.1 p.2 else 0)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_sigma' (f := fun a b ↦
      if incl r i j s a b = true then sysB.e s a b else 0)]
  rw [hsum_flat]
  have hbij :
      (∑ p ∈ S_B.filter (fun p ↦ incl r i j p.1 p.2.1 p.2.2 = true),
        sysB.e p.1 p.2.1 p.2.2) =
      ∑ t ∈ Finset.range (m r), sysA.e r i 0 * q0 r t * sysA.e r 0 j := by
    refine Finset.sum_bij (fun p _ ↦ (triOf (idxB p.1 p.2.1)).2.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hinc⟩
      rcases Finset.mem_sigma.mp hpS with ⟨hs, haS⟩
      have hinc' := of_decide_eq_true hinc
      have htri := htriOf_mem (idxB p.1 p.2.1) (hidxB_lt p.1 p.2.1
        (Finset.mem_range.mp hs) (Finset.mem_range.mp (Finset.mem_sigma.mp haS).1))
      rw [hinc'.2.2.2.1] at htri; exact Finset.mem_range.mpr htri.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have hi₁ := of_decide_eq_true (Finset.mem_filter.mp hp₁).2
      have hi₂ := of_decide_eq_true (Finset.mem_filter.mp hp₂).2
      have hk_a := htriOf_inj _ _ (hidxB_lt _ _ hi₁.1 hi₁.2.1) (hidxB_lt _ _ hi₂.1 hi₂.2.1)
        (Prod.ext (hi₁.2.2.2.1.trans hi₂.2.2.2.1.symm)
          (Prod.ext (hi₁.2.2.2.2.1.trans hi₂.2.2.2.2.1.symm) heq))
      obtain ⟨hs_eq, ha_eq⟩ := hidxB_inj _ _ _ _ hi₁.1 hi₂.1 hi₁.2.1 hi₂.2.1 hk_a
      have hk_b := htriOf_inj _ _
        (hidxB_lt _ _ hi₁.1 hi₁.2.2.1) (hidxB_lt _ _ hi₂.1 hi₂.2.2.1)
        (Prod.ext (hi₁.2.2.2.2.2.1.trans hi₂.2.2.2.2.2.1.symm)
          (Prod.ext (hi₁.2.2.2.2.2.2.1.trans hi₂.2.2.2.2.2.2.1.symm)
            (hi₁.2.2.2.2.2.2.2.symm.trans (heq.trans hi₂.2.2.2.2.2.2.2))))
      obtain ⟨_, hb_eq⟩ := hidxB_inj _ _ _ _ hi₁.1 hi₂.1 hi₁.2.2.1 hi₂.2.2.1 hk_b
      exact Sigma.ext hs_eq (heq_of_eq (Sigma.ext ha_eq (heq_of_eq hb_eq)))
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      obtain ⟨ka, hka, hka_tri⟩ := htriOf_ex r i t hr hi ht'
      obtain ⟨kb, hkb, hkb_tri⟩ := htriOf_ex r j t hr hj ht'
      obtain ⟨sa, hsa, a, ha, ha_eq⟩ := hidxB_surj ka hka
      obtain ⟨sb, hsb, b, hb, hb_eq⟩ := hidxB_surj kb hkb
      have hsb_eq : sa = sb := by
        have he1 := (hidxB_eqv sa a hsa ha).2; rw [ha_eq, hka_tri] at he1
        have he2 := (hidxB_eqv sb b hsb hb).2; rw [hb_eq, hkb_tri] at he2
        have hmc : repC sa = repC sb := by
          rw [← hrepC_fix sa hsa, ← hrepC_fix sb hsb]
          exact hmcB_eq_of_eqv (heqB_trans he1 (heqB_symm he2))
        exact hrepC_inj sa sb hsa hsb hmc
      subst hsb_eq
      refine ⟨⟨sa, ⟨a, b⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr hsa, Finset.mem_sigma.mpr
          ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩⟩, decide_eq_true ?_⟩, ?_⟩
      · refine ⟨hsa, ha, hb, ?_⟩
        rw [ha_eq, hka_tri, hb_eq, hkb_tri]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rw [ha_eq, hka_tri]
    · intro p hp
      have hi' := of_decide_eq_true (Finset.mem_filter.mp hp).2
      have heqv_a := (hidxB_eqv p.1 p.2.1 hi'.1 hi'.2.1).2
      let ta := (triOf (idxB p.1 p.2.1)).2.2
      have hta_tri : triOf (idxB p.1 p.2.1) = (r, i, ta) :=
        Prod.ext hi'.2.2.2.1 (Prod.ext hi'.2.2.2.2.1 rfl)
      have htb_tri : triOf (idxB p.1 p.2.2) = (r, j, ta) :=
        Prod.ext hi'.2.2.2.2.2.1 (Prod.ext hi'.2.2.2.2.2.2.1 hi'.2.2.2.2.2.2.2.symm)
      change star (uB p.1 p.2.1) * uB p.1 p.2.2 = sysA.e r i 0 * q0 r ta * sysA.e r 0 j
      dsimp only [uB]; rw [hta_tri, htb_tri]
      let hv_pf : equivB (repC p.1) (r, ta) := by rw [hta_tri] at heqv_a; exact heqv_a
      let v := Classical.choose (hv0_ex p.1 r ta hi'.1 hv_pf)
      have hv0_eq : v0 p.1 r ta = v := by
        dsimp only [v0]; rw [dite_eq_left_of_eq_true (eq_true ⟨hi'.1, hv_pf⟩)]
      have hv := Classical.choose_spec (hv0_ex p.1 r ta hi'.1 hv_pf)
      rw [hv0_eq, star_mul, sysA.hstar r 0 i hr (sysA.hd r hr) hi]
      calc sysA.e r i 0 * star v * (v * sysA.e r 0 j)
          = sysA.e r i 0 * (star v * v) * sysA.e r 0 j := by simp only [mul_assoc]
        _ = sysA.e r i 0 * q0 r ta * sysA.e r 0 j := by rw [hv.2.2.2.1]
  rw [hbij, ← Finset.sum_mul, ← Finset.mul_sum, hq0_sum r hr]
  rw [sysA.hmul r r i 0 0 0 hr hr hi (sysA.hd r hr) (sysA.hd r hr) (sysA.hd r hr)]
  simp only [↓reduceIte, and_self]
  rw [sysA.hmul r r i 0 0 j hr hr hi (sysA.hd r hr) (sysA.hd r hr) hj]
  simp only [↓reduceIte, and_self]

private noncomputable def adaptedMatrixTower [Nontrivial E]
    (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hmono : Monotone F)
    (hfin : ∀ n, FiniteDimensional ℂ (F n)) :
    (n : ℕ) → Σ' (_sys' : FinMatrixUnits (F n))
      (_incl' : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool), True
  | 0 => ⟨matrixUnitsOfFiniteDimensional (F 0) (hfin 0),
      fun _ _ _ _ _ _ ↦ false, trivial⟩
  | n + 1 =>
      let hex := exists_adapted_matrixUnits (hmono (Nat.le_succ n)) (hfin (n + 1))
        (adaptedMatrixTower F hmono hfin n).1
      ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex), trivial⟩

/-- Any monotone sequence of finite-dimensional unital $*$-subalgebras admits an adapted
matrix-unit tower with `{0, 1}`-coefficient inclusion maps. -/
lemma exists_adapted_matrixUnit_tower [Nontrivial E]
    (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hmono : Monotone F)
    (hfin : ∀ n, FiniteDimensional ℂ (F n)) :
    ∃ (sys : ∀ n, FinMatrixUnits (F n))
      (incl : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool),
      ∀ n r i j, r < (sys n).R → i < (sys n).d r → j < (sys n).d r →
        (sys n).e r i j = ∑ s ∈ Finset.range (sys (n + 1)).R,
          ∑ a ∈ Finset.range ((sys (n + 1)).d s), ∑ b ∈ Finset.range ((sys (n + 1)).d s),
            if incl n r i j s a b then (sys (n + 1)).e s a b else 0 := by
  let t := adaptedMatrixTower F hmono hfin
  refine ⟨fun n ↦ (t n).1, fun n ↦ (t (n + 1)).2.1, fun n r i j hr hi hj ↦ ?_⟩
  exact Classical.choose_spec (Classical.choose_spec
    (exists_adapted_matrixUnits (hmono (Nat.le_succ n)) (hfin (n + 1)) (t n).1)) r i j hr hi hj

end FinDimMatrixUnits
end VonNeumannAlgebra
