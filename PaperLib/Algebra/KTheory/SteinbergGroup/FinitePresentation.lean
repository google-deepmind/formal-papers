module

public import PaperLib.Algebra.KTheory.SteinbergGroup.UnstableK2
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Commutator
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Finite Presentability of Unstable Steinberg Groups
This module proves that the unstable Steinberg group
`PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R` is
finitely presented whenever `R` is a finitely presented associative unital ring and `4 ≤ n`
(Krstić–McCool 1999, Theorem 3; Rehmann–Soulé 1976).

## Main results

* `PaperLib.AlgebraicKTheory.isFinitelyPresented_unstableSteinbergGroup_of_surjective`: If
  `φ : R →+* S` is a surjective ring homomorphism with finitely generated two-sided kernel,
  `3 ≤ n`, and `UnstableSteinbergGroup n R` is finitely presented, then `UnstableSteinbergGroup n S`
  is finitely presented.
* `PaperLib.AlgebraicKTheory.isFinitelyPresented_unstableSteinbergGroup_freeAlgebra`: For every
  `m : ℕ` and `4 ≤ n`, `UnstableSteinbergGroup n (FreeAlgebra ℤ (Fin m))` is finitely presented.
* `PaperLib.AlgebraicKTheory.isFinitelyPresented_unstableSteinbergGroup_of_ringIsFinitelyPresented`:
  For every finitely presented associative unital ring `R` and `4 ≤ n`,
  `UnstableSteinbergGroup n R` is finitely presented.

## References

* S. Krstić and J. McCool, *Presenting `GL_n(k⟨T⟩)`*, Journal of Pure and Applied Algebra 141(2)
  (1999), 175–183, Theorem 3.
* U. Rehmann and C. Soulé, *Finitely presented groups of matrices*, Lecture Notes in Mathematics
  551, Springer, 1976, 164–169.
* Huynh Viet Khanh, Vo Hoang Thanh, *Matrix generators for the unit groups of $L_K(1,d)$*,
  arXiv:2607.10351 (2026) (CC BY 4.0). -/

public section
open PaperLib.Algebra.KTheory
open AlgebraicKTheory

namespace PaperLib.AlgebraicKTheory

universe u v

open TauCeti
open scoped commutatorElement

/-! ### Auxiliary Index and Group-Theoretic Lemmas -/

private theorem exists_ne_two {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card by
      have := Finset.card_le_two (a := i) (b := j); simp only [Finset.card_univ, Fintype.card_fin]
      omega)
  exact ⟨k, by simpa using hk⟩

private theorem exists_ne_three {n : ℕ} (hn : 4 ≤ n) (i j k : Fin n) :
    ∃ l : Fin n, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i, j, k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card by
      have := le_trans (Finset.card_insert_le i {j, k}) (Nat.succ_le_succ Finset.card_le_two)
      simp only [Finset.card_univ, Fintype.card_fin]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact ⟨l, hl.1, hl.2.1, hl.2.2⟩

private theorem commutatorElement_eq_one_iff_commute {G : Type*} [Group G] {a b : G} :
    ⁅a, b⁆ = 1 ↔ Commute a b := by
  rw [commutatorElement_def, mul_inv_eq_one, mul_inv_eq_iff_eq_mul, Commute, SemiconjBy]

private theorem commute_of_commutator_eq_one {G : Type*} [Group G] {a b : G} (h : ⁅a, b⁆ = 1) :
    Commute a b := commutatorElement_eq_one_iff_commute.mp h

private theorem commutator_eq_one_of_commute {G : Type*} [Group G] {a b : G} (h : Commute a b) :
    ⁅a, b⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr h

private theorem commute_commutator_left {G : Type*} [Group G] {a b c : G}
    (ha : Commute a c) (hb : Commute b c) : Commute ⁅a, b⁆ c := by
  rw [commutatorElement_def]; exact ((ha.mul_left hb).mul_left ha.inv_left).mul_left hb.inv_left

private theorem commute_commutator_right {G : Type*} [Group G] {a b c : G}
    (hb : Commute a b) (hc : Commute a c) : Commute a ⁅b, c⁆ := by
  rw [commutatorElement_def]
  exact ((hb.mul_right hc).mul_right hb.inv_right).mul_right hc.inv_right

private theorem commutator_assoc_identity {G : Type*} [Group G] {A B C : G}
    (hAC : Commute A C) :
    ⁅A, ⁅B, C⁆⁆ = ⁅⁅A, B⁆, ⁅B, C⁆⁆ * (⁅B, C⁆ * ⁅⁅A, B⁆, C⁆ * ⁅B, C⁆⁻¹) := by
  set U := ⁅A, B⁆; set V := ⁅B, C⁆
  have hAB : A * B = U * B * A := by simp [U, commutatorElement_def]
  have hBC : B * C * B⁻¹ = V * C := by simp [V, commutatorElement_def]
  have hL : (A * B) * C * (A * B)⁻¹ = ⁅A, V⁆ * V * C :=
    calc (A * B) * C * (A * B)⁻¹ = A * (V * C) * A⁻¹ := by rw [← hBC]; group
      _ = A * V * A⁻¹ * (A * C) * A⁻¹ := by group
      _ = (A * V * A⁻¹ * V⁻¹ * V) * (C * A * A⁻¹) := by rw [hAC.eq]; group
      _ = ⁅A, V⁆ * V * C := by simp [commutatorElement_def]
  have hR : (A * B) * C * (A * B)⁻¹ = ⁅U, V⁆ * V * ⁅U, C⁆ * C :=
    calc (A * B) * C * (A * B)⁻¹ = U * B * (A * C * A⁻¹) * B⁻¹ * U⁻¹ := by rw [hAB]; group
      _ = U * (V * C) * U⁻¹ := by rw [hAC.eq, ← hBC]; group
      _ = ⁅U, V⁆ * V * ⁅U, C⁆ * C := by simp [commutatorElement_def, mul_assoc]
  have heq : ⁅A, V⁆ * V = ⁅U, V⁆ * V * ⁅U, C⁆ := by
    simpa [mul_assoc] using mul_right_cancel (hL.symm.trans hR)
  rw [show ⁅A, V⁆ = (⁅A, V⁆ * V) * V⁻¹ by group, heq]; group

private theorem commute_commutators_of_eq_of_commute_right {G : Type*} [Group G] {A B C : G}
    (hAC : Commute A C) (heq : ⁅⁅A, B⁆, C⁆ = ⁅A, ⁅B, C⁆⁆)
    (hV : Commute ⁅B, C⁆ ⁅⁅A, B⁆, C⁆) : Commute ⁅A, B⁆ ⁅B, C⁆ := by
  have hid := commutator_assoc_identity (B := B) hAC
  rw [hV.eq, mul_assoc, mul_inv_cancel, mul_one, heq] at hid
  exact commute_of_commutator_eq_one (by simpa using (congrArg (· * ⁅A, ⁅B, C⁆⁆⁻¹) hid).symm)

private theorem commute_commutators_of_eq_of_commute_left {G : Type*} [Group G] {A B C : G}
    (hAC : Commute A C) (heq : ⁅⁅A, B⁆, C⁆ = ⁅A, ⁅B, C⁆⁆)
    (hBU : Commute B ⁅A, B⁆) (hBV : Commute B ⁅B, C⁆)
    (hU : Commute ⁅A, B⁆ ⁅⁅A, B⁆, C⁆) : Commute ⁅A, B⁆ ⁅B, C⁆ := by
  set U := ⁅A, B⁆; set V := ⁅B, C⁆; set X := ⁅U, C⁆
  have hBA : B⁻¹ * A * B = U * A := by
    rw [show B⁻¹ * A * B = (B⁻¹ * U) * B * A by simp [U, commutatorElement_def]; group,
      hBU.inv_left.eq]; group
  have hCB : C * B⁻¹ = V * B⁻¹ * C := by
    rw [show C * B⁻¹ = (B⁻¹ * V) * C by simp [V, commutatorElement_def]; group, hBV.inv_left.eq]
  have hCA : C * A * C⁻¹ = A := by rw [hAC.symm.eq]; group
  have hCU : C * U * C⁻¹ = X⁻¹ * U := by simp only [X, commutatorElement_def]; group
  have hVA : V * A * V⁻¹ = X⁻¹ * A := by
    rw [show X = ⁅A, V⁆ from heq]; simp only [commutatorElement_def]; group
  have hL : (C * B⁻¹) * A * (C * B⁻¹)⁻¹ = X⁻¹ * U * A := by
    rw [show (C * B⁻¹) * A * (C * B⁻¹)⁻¹ = C * (B⁻¹ * A * B) * C⁻¹ by group, hBA,
      show C * (U * A) * C⁻¹ = (C * U * C⁻¹) * (C * A * C⁻¹) by group, hCU, hCA]
  have hR : (C * B⁻¹) * A * (C * B⁻¹)⁻¹ = ⁅U, V⁆⁻¹ * U * X⁻¹ * A := by
    calc (C * B⁻¹) * A * (C * B⁻¹)⁻¹ = V * (B⁻¹ * (C * A * C⁻¹) * B) * V⁻¹ := by rw [hCB]; group
      _ = (V * U * V⁻¹ * U⁻¹ * U) * (V * A * V⁻¹) := by rw [hCA, hBA]; group
      _ = ⁅U, V⁆⁻¹ * U * X⁻¹ * A := by rw [hVA]; simp only [commutatorElement_def]; group
  have hEq : X⁻¹ * U = ⁅U, V⁆⁻¹ * (X⁻¹ * U) := by
    have h1 := mul_right_cancel (hL.symm.trans hR)
    rw [mul_assoc, hU.inv_right.eq] at h1; simpa [mul_assoc] using h1
  exact commute_of_commutator_eq_one (inv_eq_one.mp (by
    simpa [mul_assoc] using (congrArg (· * (X⁻¹ * U)⁻¹) hEq).symm))

private theorem commute_eq_of_commute_assoc {G : Type*} [Group G] {A B C : G}
    (hAC : Commute A C) (hUV : Commute ⁅A, B⁆ ⁅B, C⁆)
    (hV : Commute ⁅B, C⁆ ⁅⁅A, B⁆, C⁆) : ⁅A, ⁅B, C⁆⁆ = ⁅⁅A, B⁆, C⁆ := by
  have hid := commutator_assoc_identity (B := B) hAC
  rw [commutator_eq_one_of_commute hUV, one_mul, hV.eq, mul_assoc, mul_inv_cancel, mul_one] at hid
  exact hid

private theorem commute_mul_swap_iff {G : Type*} [Group G] {U₁ U₂ V₁ V₂ : G}
    (h11 : Commute U₁ V₁) (h22 : Commute U₂ V₂) (hmul : Commute (U₁ * U₂) (V₁ * V₂)) :
    Commute U₁ V₂ ↔ Commute U₂ V₁ := by
  have hEq : U₁ * U₂ * (V₁ * V₂) = V₁ * V₂ * (U₁ * U₂) := hmul
  refine ⟨fun h12 ↦ ?_, fun h21 ↦ ?_⟩
  · have hR : V₁ * V₂ * (U₁ * U₂) = U₁ * (V₁ * U₂) * V₂ := by
      rw [show V₁ * V₂ * (U₁ * U₂) = V₁ * (V₂ * U₁) * U₂ by group, h12.symm.eq,
        show V₁ * (U₁ * V₂) * U₂ = (V₁ * U₁) * (V₂ * U₂) by group, h11.symm.eq, h22.symm.eq]; group
    rw [show U₁ * U₂ * (V₁ * V₂) = U₁ * (U₂ * V₁) * V₂ by group, hR] at hEq
    exact mul_left_cancel (mul_right_cancel hEq)
  · have hL : U₁ * U₂ * (V₁ * V₂) = V₁ * (U₁ * V₂) * U₂ := by
      rw [show U₁ * U₂ * (V₁ * V₂) = U₁ * (U₂ * V₁) * V₂ by group, h21.eq,
        show U₁ * (V₁ * U₂) * V₂ = (U₁ * V₁) * (U₂ * V₂) by group, h11.eq, h22.eq]; group
    rw [hL, show V₁ * V₂ * (U₁ * U₂) = V₁ * (V₂ * U₁) * U₂ by group] at hEq
    exact mul_left_cancel (mul_right_cancel hEq)

private theorem commutator_mul_right_of_commute {G : Type*} [Group G] {a b c : G}
    (hb : Commute b ⁅a, c⁆) : ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  simp only [commutatorElement_def] at hb ⊢
  rw [show a * (b * c) * a⁻¹ * (b * c)⁻¹ =
      (a * b * a⁻¹ * b⁻¹) * (b * (a * c * a⁻¹ * c⁻¹) * b⁻¹) by group, hb.eq]; group

private theorem commutator_mul_left_of_commute {G : Type*} [Group G] {a b c : G}
    (ha : Commute a ⁅b, c⁆) : ⁅a * b, c⁆ = ⁅b, c⁆ * ⁅a, c⁆ := by
  simp only [commutatorElement_def] at ha ⊢
  rw [show (a * b) * c * (a * b)⁻¹ * c⁻¹ =
      (a * (b * c * b⁻¹ * c⁻¹) * a⁻¹) * (a * c * a⁻¹ * c⁻¹) by group, ha.eq]; group

private theorem conj_commutator {G : Type*} [Group G] (x y z : G) :
    x * ⁅y, z⁆ * x⁻¹ = ⁅x * y * x⁻¹, x * z * x⁻¹⁆ := by simp [commutatorElement_def]; group

private theorem slide_left_commute_iff {G : Type*} [Group G] {x y z : G}
    (hxz : Commute x z) (hwyz : Commute ⁅y, x⁆ ⁅y, z⁆) :
    Commute x ⁅y, z⁆ ↔ Commute ⁅y, x⁆ z := by
  set w := ⁅y, x⁆
  have hxy : x * y * x⁻¹ = w⁻¹ * y := by simp only [w, commutatorElement_def]; group
  have hconj : x * ⁅y, z⁆ * x⁻¹ = ⁅y, z⁆ * ⁅w⁻¹, z⁆ := by
    rw [conj_commutator, hxy, show x * z * x⁻¹ = z by rw [hxz.eq]; group]
    exact commutator_mul_left_of_commute hwyz.inv_left
  refine ⟨fun h ↦ ?_, fun hwz ↦ ?_⟩
  · have h2 : ⁅y, z⁆ = ⁅y, z⁆ * ⁅w⁻¹, z⁆ := by rw [← hconj, h.eq]; group
    have hw : Commute w⁻¹ z := commute_of_commutator_eq_one
      (by simpa using (congrArg (⁅y, z⁆⁻¹ * ·) h2).symm)
    simpa using hw.inv_left
  · rw [commutator_eq_one_of_commute hwz.inv_left, mul_one] at hconj
    rw [Commute, SemiconjBy, show x * ⁅y, z⁆ = (x * ⁅y, z⁆ * x⁻¹) * x by group, hconj]

private theorem slide_right_commute_iff {G : Type*} [Group G] {x y z : G}
    (hxy : Commute x y) (hwyz : Commute ⁅x, z⁆ ⁅y, z⁆) :
    Commute x ⁅y, z⁆ ↔ Commute y ⁅x, z⁆ := by
  set w := ⁅x, z⁆
  have hxz : x * z * x⁻¹ = w * z := by simp only [w, commutatorElement_def]; group
  have hconj : x * ⁅y, z⁆ * x⁻¹ = ⁅y, w⁆ * ⁅y, z⁆ := by
    rw [conj_commutator, hxz, show x * y * x⁻¹ = y by rw [hxy.eq]; group]
    exact commutator_mul_right_of_commute hwyz
  refine ⟨fun h ↦ ?_, fun hyw ↦ ?_⟩
  · have h2 : ⁅y, z⁆ = ⁅y, w⁆ * ⁅y, z⁆ := by rw [← hconj, h.eq]; group
    exact commute_of_commutator_eq_one (by simpa using (congrArg (· * ⁅y, z⁆⁻¹) h2).symm)
  · rw [commutator_eq_one_of_commute hyw, one_mul] at hconj
    rw [Commute, SemiconjBy, show x * ⁅y, z⁆ = (x * ⁅y, z⁆ * x⁻¹) * x by group, hconj]

private theorem commutator_left_commutator_of_commute {G : Type*} [Group G] {x y z : G}
    (hxz : Commute x z) (hw : Commute ⁅x, y⁆ y) (hy : Commute y ⁅⁅x, y⁆, z⁆) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ := by
  set w := ⁅x, y⁆
  have hxy : x * y * x⁻¹ = y * w := by rw [hw.symm.eq]; simp only [w, commutatorElement_def]; group
  have hconj : x * ⁅y, z⁆ * x⁻¹ = ⁅w, z⁆ * ⁅y, z⁆ := by
    rw [conj_commutator, hxy, show x * z * x⁻¹ = z by rw [hxz.eq]; group]
    exact commutator_mul_left_of_commute hy
  rw [show ⁅x, ⁅y, z⁆⁆ = (x * ⁅y, z⁆ * x⁻¹) * ⁅y, z⁆⁻¹ by simp [commutatorElement_def],
    hconj]; group

private theorem commutator_right_commutator_of_commute {G : Type*} [Group G] {x y z : G}
    (hyz : Commute y z) (hw : Commute ⁅x, z⁆ x)
    (hx : Commute x ⁅y, ⁅x, z⁆⁆) (hy : Commute y ⁅y, ⁅x, z⁆⁆)
    (hww : Commute ⁅x, z⁆ ⁅y, ⁅x, z⁆⁆) : ⁅⁅y, x⁆, z⁆ = ⁅y, ⁅x, z⁆⁆ := by
  set w := ⁅x, z⁆
  have hinv : ⁅y, w⁻¹⁆ = ⁅y, w⁆⁻¹ := by
    rw [show ⁅y, w⁻¹⁆ = w⁻¹ * ⁅y, w⁆⁻¹ * w by simp [commutatorElement_def]; group,
      hww.inv_right.inv_left.eq]; group
  have hzx : z * x * z⁻¹ = x * w⁻¹ := by
    rw [← hw.inv_left.eq]; simp only [w, commutatorElement_def]; group
  have hconj : z * ⁅y, x⁆ * z⁻¹ = ⁅y, x⁆ * ⁅y, w⁆⁻¹ := by
    rw [conj_commutator, hzx, show z * y * z⁻¹ = y by rw [hyz.symm.eq]; group,
      commutator_mul_right_of_commute (by rw [hinv]; exact hx.inv_right), hinv]
  rw [show ⁅⁅y, x⁆, z⁆ = ⁅y, x⁆ * (z * ⁅y, x⁆ * z⁻¹)⁻¹ by simp [commutatorElement_def]; group,
    hconj, show ⁅y, x⁆ * (⁅y, x⁆ * ⁅y, w⁆⁻¹)⁻¹ = ⁅y, x⁆ * ⁅y, w⁆ * ⁅y, x⁆⁻¹ by group,
    (commute_commutator_left hy hx).eq]; group

/-! ### Part 1: Surjective Ring Homomorphism with Finitely Generated Kernel -/

/-- If `φ : R →+* S` is a surjective ring homomorphism whose kernel is generated as a two-sided
ideal by a finite set `T`, `3 ≤ n`, and `UnstableSteinbergGroup n R` is finitely presented, then
`UnstableSteinbergGroup n S` is finitely presented. -/
theorem isFinitelyPresented_unstableSteinbergGroup_of_surjective {R : Type u} {S : Type v}
    [Ring R] [Ring S] (φ : R →+* S) (hφ : Function.Surjective φ) {T : Set R} (hT : T.Finite)
    (hker : TwoSidedIdeal.span T = TwoSidedIdeal.ker φ) {n : ℕ} (hn : 3 ≤ n)
    [Group.IsFinitelyPresented (UnstableSteinbergGroup n R)] :
    Group.IsFinitelyPresented (UnstableSteinbergGroup n S) := by
  let mapφ : UnstableSteinbergGroup n R →* UnstableSteinbergGroup n S :=
    IndexedSteinbergGroup.mapNonUnital φ.toNonUnitalRingHom
  have hmapφ_surj : Function.Surjective mapφ := by
    rw [← MonoidHom.range_eq_top, ← top_le_iff, ← IndexedSteinbergGroup.closure_range_gen,
      Subgroup.closure_le]
    rintro x ⟨i, j, hij, s, rfl⟩
    obtain ⟨r, rfl⟩ := hφ s
    exact ⟨IndexedSteinbergGroup.gen hij r, IndexedSteinbergGroup.mapNonUnital_gen _ hij r⟩
  let i₀ : Fin n := ⟨0, by omega⟩; let j₀ : Fin n := ⟨1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := by simp [i₀, j₀]
  let F : Set (UnstableSteinbergGroup n R) := (fun t ↦ IndexedSteinbergGroup.gen hij₀ t) '' T
  let N : Subgroup (UnstableSteinbergGroup n R) := Subgroup.normalClosure F
  have hN_le : N ≤ mapφ.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨t, ht, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    have htker : φ t = 0 := (TwoSidedIdeal.mem_ker φ).mp (hker ▸ TwoSidedIdeal.subset_span ht)
    change mapφ (IndexedSteinbergGroup.gen hij₀ t) = 1
    rw [IndexedSteinbergGroup.mapNonUnital_gen]
    change IndexedSteinbergGroup.gen hij₀ (φ t) = 1
    rw [htker, IndexedSteinbergGroup.gen_zero]
  have hN : N.Normal := inferInstance
  have hgen_right : ∀ {r a : R} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      IndexedSteinbergGroup.gen hij r ∈ N → IndexedSteinbergGroup.gen hik (r * a) ∈ N := by
    intro r a i j k hij hjk hik hr
    have hEq : IndexedSteinbergGroup.gen hik (r * a) = IndexedSteinbergGroup.gen hij r *
        (IndexedSteinbergGroup.gen hjk a * (IndexedSteinbergGroup.gen hij r)⁻¹ *
          (IndexedSteinbergGroup.gen hjk a)⁻¹) := by
      rw [← IndexedSteinbergGroup.commutatorElement_gen hij hjk hik, commutatorElement_def]; group
    rw [hEq]; exact N.mul_mem hr (hN.conj_mem _ (N.inv_mem hr) _)
  have hgen_left : ∀ {r a : R} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      IndexedSteinbergGroup.gen hjk r ∈ N → IndexedSteinbergGroup.gen hik (a * r) ∈ N := by
    intro r a i j k hij hjk hik hr
    rw [← IndexedSteinbergGroup.commutatorElement_gen hij hjk hik a r, commutatorElement_def]
    exact N.mul_mem (hN.conj_mem _ hr _) (N.inv_mem hr)
  have hgen_any : ∀ {r : R} {i j : Fin n} (hij : i ≠ j),
      IndexedSteinbergGroup.gen hij r ∈ N →
      ∀ {k l : Fin n} (hkl : k ≠ l), IndexedSteinbergGroup.gen hkl r ∈ N := by
    intro r i j hij hr k l hkl
    have hstep_r : ∀ {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
        IndexedSteinbergGroup.gen hab r ∈ N → IndexedSteinbergGroup.gen hac r ∈ N :=
      fun hab hbc hac h ↦ by simpa [mul_one] using hgen_right hab hbc hac h (a := 1)
    have hstep_l : ∀ {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
        IndexedSteinbergGroup.gen hbc r ∈ N → IndexedSteinbergGroup.gen hac r ∈ N :=
      fun hab hbc hac h ↦ by simpa [one_mul] using hgen_left hab hbc hac h (a := 1)
    by_cases hil : i = l
    · subst hil; obtain ⟨p, hpi, hpj⟩ := exists_ne_two hn i j
      by_cases hkp : k = p
      · subst hkp; exact hstep_r hpj hij.symm hkl (hstep_l hpi hij hpj hr)
      · exact hstep_r hkp hpi hkl (hstep_l hkl hpi.symm hkp (hstep_r hij hpj.symm hpi.symm hr))
    · have h1 : IndexedSteinbergGroup.gen hil r ∈ N := by
        by_cases hlj : l = j
        · subst hlj; exact hr
        · exact hstep_r hij (Ne.symm hlj) hil hr
      by_cases hki : k = i
      · subst hki; exact h1
      · exact hstep_l hki hil hkl h1
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {r : R | ∀ {i j : Fin n} (hij : i ≠ j), IndexedSteinbergGroup.gen hij r ∈ N}
    (fun {_ _} hij ↦ by rw [IndexedSteinbergGroup.gen_zero]; exact N.one_mem)
    (fun {_ _} hx hy {_ _} hij ↦ by
      rw [← IndexedSteinbergGroup.gen_mul_gen]; exact N.mul_mem (hx hij) (hy hij))
    (fun {_} hx {_ _} hij ↦ by rw [← IndexedSteinbergGroup.gen_inv]; exact N.inv_mem (hx hij))
    (fun {_ _} hr {i k} hik ↦ by
      obtain ⟨j, hji, hjk⟩ := exists_ne_two hn i k; exact hgen_left hji.symm hjk hik (hr hjk))
    (fun {_ _} hr {i k} hik ↦ by
      obtain ⟨j, hji, hjk⟩ := exists_ne_two hn i k
      exact hgen_right hji.symm hjk hik (hr hji.symm))
  have hker_le_I : TwoSidedIdeal.ker φ ≤ I := by
    rw [← hker, TwoSidedIdeal.span_le]
    intro t ht; rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    intro i j hij; exact hgen_any hij₀ (Subgroup.subset_normalClosure ⟨t, ht, rfl⟩) hij
  have hgen_eq_mk : ∀ {i j : Fin n} (hij : i ≠ j) {r₁ r₂ : R}, φ r₁ = φ r₂ →
      (QuotientGroup.mk (s := N) (IndexedSteinbergGroup.gen hij r₁) :
        UnstableSteinbergGroup n R ⧸ N) =
      QuotientGroup.mk (IndexedSteinbergGroup.gen hij r₂) := by
    intro i j hij r₁ r₂ hEq; rw [QuotientGroup.eq]
    have hmem : r₁ - r₂ ∈ I :=
      hker_le_I ((TwoSidedIdeal.mem_ker φ).mpr (by rw [map_sub, hEq, sub_self]))
    rw [TwoSidedIdeal.mem_mk'] at hmem
    rw [show (IndexedSteinbergGroup.gen hij r₁)⁻¹ * IndexedSteinbergGroup.gen hij r₂ =
      (IndexedSteinbergGroup.gen hij (r₁ - r₂))⁻¹ by
      rw [IndexedSteinbergGroup.gen_inv, IndexedSteinbergGroup.gen_inv,
        IndexedSteinbergGroup.gen_mul_gen]; congr 1; abel]
    exact N.inv_mem (hmem hij)
  let liftX : ∀ {i j : Fin n}, i ≠ j → S → UnstableSteinbergGroup n R ⧸ N :=
    fun hij s ↦ QuotientGroup.mk (IndexedSteinbergGroup.gen hij (hφ s).choose)
  have hliftX : ∀ {i j : Fin n} (hij : i ≠ j) (r : R),
      liftX hij (φ r) = QuotientGroup.mk (IndexedSteinbergGroup.gen hij r) :=
    fun hij r ↦ hgen_eq_mk hij (hφ (φ r)).choose_spec
  let sec : UnstableSteinbergGroup n S →* UnstableSteinbergGroup n R ⧸ N :=
    IndexedSteinbergGroup.lift liftX
      (fun hij s₁ s₂ ↦ by
        obtain ⟨r₁, rfl⟩ := hφ s₁; obtain ⟨r₂, rfl⟩ := hφ s₂
        rw [← map_add, hliftX, hliftX, hliftX, ← QuotientGroup.mk_mul,
          IndexedSteinbergGroup.gen_mul_gen])
      (fun hij hkl hjk hil s₁ s₂ ↦ by
        obtain ⟨r₁, rfl⟩ := hφ s₁; obtain ⟨r₂, rfl⟩ := hφ s₂; rw [hliftX, hliftX]
        exact (IndexedSteinbergGroup.commute_gen hij hkl hjk hil r₁ r₂).map (QuotientGroup.mk' N))
      (fun hij hjk hik s₁ s₂ ↦ by
        obtain ⟨r₁, rfl⟩ := hφ s₁; obtain ⟨r₂, rfl⟩ := hφ s₂; rw [← map_mul, hliftX, hliftX, hliftX]
        change ⁅QuotientGroup.mk' N _, QuotientGroup.mk' N _⁆ = _
        rw [← map_commutatorElement, IndexedSteinbergGroup.commutatorElement_gen hij hjk hik]; rfl)
  have hcomp : sec.comp mapφ = QuotientGroup.mk' N := by
    apply IndexedSteinbergGroup.hom_ext; intro i j hij r
    simp only [MonoidHom.comp_apply, mapφ, IndexedSteinbergGroup.mapNonUnital_gen]
    change sec (IndexedSteinbergGroup.gen hij (φ r)) = QuotientGroup.mk _
    rw [IndexedSteinbergGroup.lift_gen, hliftX]
  have hker_eq : mapφ.ker = N := le_antisymm (fun x hx ↦ (QuotientGroup.eq_one_iff x).mp (by
    change QuotientGroup.mk' N x = 1
    rw [← hcomp, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one])) hN_le
  exact Group.IsFinitelyPresented.of_surjective mapφ hmapφ_surj ⟨F, hT.image _, hker_eq.symm⟩

/-! ### Part 2: Finite Presentation of `St_n(FreeAlgebra ℤ (Fin m))` for `4 ≤ n` -/

private abbrev wordBound (m : ℕ) : ℕ := 4 * m ^ 2 + 4

private abbrev FinSteinbergGen (n m : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 ≠ p.2} × {w : List (Fin m) // w.length ≤ wordBound m}

private theorem finite_list_le (m M : ℕ) : Finite {w : List (Fin m) // w.length ≤ M} := by
  refine Finite.of_injective (fun ⟨w, _⟩ (i : Fin (M + 1)) ↦ w[i.val]?) ?_
  rintro ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ hEq
  refine Subtype.ext (List.ext_getElem? fun i ↦ ?_)
  by_cases hi : i < M + 1
  · exact congrFun hEq ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem finite_finSteinbergGen (n m : ℕ) : Finite (FinSteinbergGen n m) := by
  have : Finite {w : List (Fin m) // w.length ≤ wordBound m} := finite_list_le m (wordBound m)
  infer_instance

private def finSteinbergRels (n m : ℕ) : Set (FreeGroup (FinSteinbergGen n m)) :=
  ((fun p : FinSteinbergGen n m × FinSteinbergGen n m ↦
      ⁅FreeGroup.of p.1, FreeGroup.of p.2⁆) ''
    {p | p.1.1.val.2 ≠ p.2.1.val.1 ∧ p.1.1.val.1 ≠ p.2.1.val.2}) ∪
  ((fun t : FinSteinbergGen n m × FinSteinbergGen n m × FinSteinbergGen n m ↦
      ⁅FreeGroup.of t.1, FreeGroup.of t.2.1⁆ * (FreeGroup.of t.2.2)⁻¹) ''
    {t | t.1.1.val.2 = t.2.1.1.val.1 ∧ t.1.1.val.1 = t.2.2.1.val.1 ∧ t.2.1.1.val.2 = t.2.2.1.val.2 ∧
      t.1.2.val ++ t.2.1.2.val = t.2.2.2.val})

private theorem finite_finSteinbergRels (n m : ℕ) : (finSteinbergRels n m).Finite := by
  have : Finite (FinSteinbergGen n m) := finite_finSteinbergGen n m
  exact ((Set.toFinite _).image _).union ((Set.toFinite _).image _)

private abbrev FinSteinbergGroup (n m : ℕ) : Type := PresentedGroup (finSteinbergRels n m)

private def finGen (n m : ℕ) {i j : Fin n} (hij : i ≠ j) (w : List (Fin m))
    (hw : w.length ≤ wordBound m) : FinSteinbergGroup n m :=
  PresentedGroup.of (rels := finSteinbergRels n m) (⟨(i, j), hij⟩, ⟨w, hw⟩)

private theorem commute_finGen {n m : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hil : i ≠ l) (u v : List (Fin m))
    (hu : u.length ≤ wordBound m) (hv : v.length ≤ wordBound m) :
    Commute (finGen n m hij u hu) (finGen n m hkl v hv) := by
  apply commute_of_commutator_eq_one
  let g₁ : FinSteinbergGen n m := (⟨(i, j), hij⟩, ⟨u, hu⟩)
  let g₂ : FinSteinbergGen n m := (⟨(k, l), hkl⟩, ⟨v, hv⟩)
  have hmk : PresentedGroup.mk (finSteinbergRels n m) ⁅FreeGroup.of g₁, FreeGroup.of g₂⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure (Or.inl ⟨(g₁, g₂), ⟨hjk, hil⟩, rfl⟩))
  simpa [finGen, PresentedGroup.of, g₁, g₂, map_commutatorElement] using hmk

private theorem commutator_finGen {n m : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (u v : List (Fin m))
    (hu : u.length ≤ wordBound m) (hv : v.length ≤ wordBound m)
    (huv : (u ++ v).length ≤ wordBound m) :
    ⁅finGen n m hij u hu, finGen n m hjk v hv⁆ = finGen n m hik (u ++ v) huv := by
  let g₁ : FinSteinbergGen n m := (⟨(i, j), hij⟩, ⟨u, hu⟩)
  let g₂ : FinSteinbergGen n m := (⟨(j, k), hjk⟩, ⟨v, hv⟩)
  let g₃ : FinSteinbergGen n m := (⟨(i, k), hik⟩, ⟨u ++ v, huv⟩)
  have hmk : PresentedGroup.mk (finSteinbergRels n m)
      (⁅FreeGroup.of g₁, FreeGroup.of g₂⁆ * (FreeGroup.of g₃)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure (Or.inr ⟨(g₁, g₂, g₃), ⟨rfl, rfl, rfl, rfl⟩, rfl⟩))
  exact mul_inv_eq_one.mp (by
    simpa [finGen, PresentedGroup.of, g₁, g₂, g₃, map_mul, map_inv, map_commutatorElement]
      using hmk)

private theorem list_exists_concat {α : Type*} {l : List α} (hl : 1 ≤ l.length) :
    ∃ l' a, l = l' ++ [a] := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  exact ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm⟩

private structure LevelData (n m L : ℕ) where
  Y : ∀ {i j : Fin n}, i ≠ j → ∀ (w : List (Fin m)), w.length ≤ L → FinSteinbergGroup n m
  h0 : ∀ {i j : Fin n} (hij : i ≠ j) (w : List (Fin m)) (hw : w.length ≤ wordBound m)
    (hwL : w.length ≤ L), Y hij w hwL = finGen n m hij w hw
  h1 : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l), j ≠ k → i ≠ l →
    ∀ (u v : List (Fin m)) (huv : u.length + v.length ≤ L),
    Commute (Y hij u (by omega)) (Y hkl v (by omega))
  h2 : ∀ {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (u v : List (Fin m)) (huv : u.length + v.length ≤ L),
    ⁅Y hij u (by omega), Y hjk v (by omega)⁆ = Y hik (u ++ v) (by simp; omega)

private def levelBase (n m : ℕ) : LevelData n m (wordBound m) where
  Y hij w hw := finGen n m hij w hw
  h0 _ _ _ _ := rfl
  h1 hij hkl hjk hil u v huv := commute_finGen hij hkl hjk hil u v (by omega) (by omega)
  h2 hij hjk hik u v huv :=
    commutator_finGen hij hjk hik u v (by omega) (by omega) (by simp; omega)

/-- Substep 1: 3-index commutation when `|u| ≤ L`, `|v| ≤ L`, and `min(|u|, |v|) ≤ L - 1`. -/
private theorem LevelData.commute_three_lt {n m L : ℕ} (hn : 4 ≤ n) (D : LevelData n m L) :
    ∀ (s : ℕ) {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l), j ≠ k → i ≠ l → (i = k ∨ j = l) →
      ∀ (u v : List (Fin m)) (hu : u.length ≤ L) (hv : v.length ≤ L),
      u.length + v.length = s → (u.length + 1 ≤ L ∨ v.length + 1 ≤ L) →
      Commute (D.Y hij u hu) (D.Y hkl v hv) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i j k l hij hkl hjk hil h3 u v hu hv hs hmin
    by_cases hle : u.length + v.length ≤ L
    · exact D.h1 hij hkl hjk hil u v hle
    have hu1 : 1 ≤ u.length := by omega
    have hv1 : 1 ≤ v.length := by omega
    suffices haux : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l), j ≠ k → i ≠ l →
        (i = k ∨ j = l) → ∀ (u v : List (Fin m)) (hu : u.length ≤ L) (hv : v.length ≤ L),
        u.length + v.length = s → v.length + 1 ≤ L → 1 ≤ u.length →
        Commute (D.Y hij u hu) (D.Y hkl v hv) by
      rcases hmin with huL | hvL
      · exact (haux hkl hij hil.symm hjk.symm (by rcases h3 with rfl | rfl <;> simp)
          v u hv hu (by omega) huL hv1).symm
      · exact haux hij hkl hjk hil h3 u v hu hv hs hvL hu1
    intro i j k l hij hkl hjk hil h3 u v hu hv hs hvL hu1
    rcases h3 with rfl | rfl
    · obtain ⟨p, hpi, hpj, hpl⟩ := exists_ne_three hn i j l
      obtain ⟨u', a, rfl⟩ := list_exists_concat hu1
      rw [(D.h2 hpi.symm hpj hij u' [a] (by simp at hu ⊢; omega)).symm]
      exact commute_commutator_left
        (ih (u'.length + v.length) (by simp at hs; omega) hpi.symm hkl hpi hil (Or.inl rfl)
          u' v (by simp at hu; omega) hv rfl (Or.inr hvL))
        (D.h1 hpj hkl hij.symm hpl [a] v (by simp; omega))
    · obtain ⟨p, hpi, hpj, hpk⟩ := exists_ne_three hn i j k
      cases u with
      | nil => simp at hu1
      | cons a u' =>
        have hY : ⁅D.Y hpi.symm [a] (by simp; omega), D.Y hpj u' (by simp at hu; omega)⁆ =
            D.Y hij (a :: u') hu := D.h2 hpi.symm hpj hij [a] u' (by simp at hu ⊢; omega)
        rw [← hY]
        exact commute_commutator_left (D.h1 hpi.symm hkl hpk hij [a] v (by simp; omega))
          (ih (u'.length + v.length) (by simp at hs; omega) hpj hkl hkl.symm hpj
            (Or.inr rfl) u' v (by simp at hu; omega) hv rfl (Or.inr hvL))

private def LevelData.CommFour {n m L : ℕ} (D : LevelData n m L) (u v : List (Fin m)) : Prop :=
  ∀ (hu : u.length ≤ L) (hv : v.length ≤ L) {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l),
    j ≠ k → i ≠ l → i ≠ k → j ≠ l → Commute (D.Y hij u hu) (D.Y hkl v hv)

private theorem LevelData.commFour_slide_left {n m L : ℕ} (D : LevelData n m L)
    (u r : List (Fin m)) (b : Fin m) (hu : u.length + 1 ≤ L) (hr : r.length + 1 ≤ L)
    (h3 : ∀ {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k), j ≠ k →
      Commute (D.Y hij u (by omega)) (D.Y hik r (by omega)) ∧
      Commute (D.Y hij (b :: u) (by simp; omega)) (D.Y hik (b :: r) (by simp; omega))) :
    D.CommFour u (b :: r) ↔ D.CommFour (b :: u) r := by
  have hone : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l)
      (hik : i ≠ k) (hjl : j ≠ l),
      Commute (D.Y hij u (by omega)) (D.Y hkl (b :: r) (by simp; omega)) ↔
      Commute (D.Y hjk.symm (b :: u) (by simp; omega)) (D.Y hil r (by omega)) := by
    intro i j k l hij hkl hjk hil hik hjl
    have hyz : ⁅D.Y hik.symm [b] (by simp; omega), D.Y hil r (by omega)⁆ =
        D.Y hkl (b :: r) (by simp; omega) := D.h2 hik.symm hil hkl [b] r (by simp; omega)
    have hyx : ⁅D.Y hik.symm [b] (by simp; omega), D.Y hij u (by omega)⁆ =
        D.Y hjk.symm (b :: u) (by simp; omega) := D.h2 hik.symm hij hjk.symm [b] u (by simp; omega)
    rw [← hyz, ← hyx]
    exact slide_left_commute_iff (h3 hij hil hjl).1
      (by rw [hyx, hyz]; exact (h3 hjk.symm hkl hjl).2)
  exact ⟨fun h _ _ _ _ _ _ hij hkl hjk hil hik hjl ↦
    (hone hjk.symm hil hij.symm hkl hik.symm hjl).mp
      (h (by omega) (by simp; omega) hjk.symm hil hij.symm hkl hik.symm hjl),
    fun h _ _ _ _ _ _ hij hkl hjk hil hik hjl ↦
    (hone hij hkl hjk hil hik hjl).mpr
      (h (by simp; omega) (by omega) hjk.symm hil hij.symm hkl hik.symm hjl)⟩

private theorem LevelData.commFour_slide_right {n m L : ℕ} (D : LevelData n m L)
    (p v : List (Fin m)) (a : Fin m) (hp : p.length + 1 ≤ L) (hv : v.length + 1 ≤ L)
    (h3 : ∀ {i j k : Fin n} (hik : i ≠ k) (hjk : j ≠ k), i ≠ j →
      Commute (D.Y hik v (by omega)) (D.Y hjk p (by omega)) ∧
      Commute (D.Y hik (v ++ [a]) (by simp; omega)) (D.Y hjk (p ++ [a]) (by simp; omega))) :
    D.CommFour (p ++ [a]) v ↔ D.CommFour p (v ++ [a]) := by
  have hone : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l)
      (hik : i ≠ k) (hjl : j ≠ l),
      Commute (D.Y hij (p ++ [a]) (by simp; omega)) (D.Y hkl v (by omega)) ↔
      Commute (D.Y hil p (by omega)) (D.Y hjk.symm (v ++ [a]) (by simp; omega)) := by
    intro i j k l hij hkl hjk hil hik hjl
    have hyz := D.h2 hil hjl.symm hij p [a] (by simp; omega)
    have hxz := D.h2 hkl hjl.symm hjk.symm v [a] (by simp; omega)
    rw [Commute.symm_iff, ← hyz, ← hxz]
    exact slide_right_commute_iff (h3 hkl hil hik.symm).1
      (by rw [hxz, hyz]; exact (h3 hjk.symm hij hik.symm).2)
  exact ⟨fun h _ _ _ _ _ _ hij hkl hjk hil hik hjl ↦
    (hone hil hjk.symm hkl.symm hij hik hjl.symm).mp
      (h (by simp; omega) (by omega) hil hjk.symm hkl.symm hij hik hjl.symm),
    fun h _ _ _ _ _ _ hij hkl hjk hil hik hjl ↦
    (hone hij hkl hjk hil hik hjl).mpr
      (h (by omega) (by simp; omega) hil hjk.symm hkl.symm hij hik hjl.symm)⟩

/-- Substep 2 (Base): 4-index commutation at sum `L + 1` with repeated adjacent letter `a`. -/
private theorem LevelData.commute_sum_succ_base {n m L : ℕ} (hn : 4 ≤ n) (hL : 4 ≤ L)
    (D : LevelData n m L) {i j k l : Fin n}
    (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (hik : i ≠ k) (hjl : j ≠ l)
    (p r : List (Fin m)) (a : Fin m) (hpr : p.length + r.length + 1 = L) :
    Commute (D.Y hij (p ++ [a]) (by simp; omega)) (D.Y hkl ([a] ++ r) (by simp; omega)) := by
  have hAC := D.h1 hik hjl hjk.symm hil p r (by omega)
  have hU := D.h2 hik hjk.symm hij p [a] (by simp; omega)
  have hV := D.h2 hjk.symm hjl hkl [a] r (by simp; omega)
  have hUC := D.h2 hij hjl hil (p ++ [a]) r (by simp; omega)
  have hAV : ⁅D.Y hik p (by omega), D.Y hkl ([a] ++ r) (by simp; omega)⁆ =
      D.Y hil (p ++ [a] ++ r) (by simp; omega) := by
    simpa [List.append_assoc] using D.h2 hik hkl hil p ([a] ++ r) (by simp; omega)
  rw [← hU, ← hV]
  by_cases hp : 1 ≤ p.length
  · apply commute_commutators_of_eq_of_commute_right hAC (by rw [hU, hV, hUC, hAV])
    rw [hU, hV, hUC]
    exact D.commute_three_lt hn _ hkl hil hil.symm hkl (Or.inr rfl) ([a] ++ r) (p ++ [a] ++ r)
      (by simp; omega) (by simp; omega) rfl (Or.inl (by simp; omega))
  · apply commute_commutators_of_eq_of_commute_left hAC (by rw [hU, hV, hUC, hAV])
    · rw [hU]; exact D.commute_three_lt hn _ hjk.symm hij hij.symm hjk.symm (Or.inr rfl)
        [a] (p ++ [a]) (by simp; omega) (by simp; omega) rfl (Or.inl (by simp; omega))
    · rw [hV]; exact D.commute_three_lt hn _ hjk.symm hkl hjk hkl (Or.inl rfl)
        [a] ([a] ++ r) (by simp; omega) (by simp; omega) rfl (Or.inl (by simp; omega))
    · rw [hU, hUC]; exact D.commute_three_lt hn _ hij hil hij.symm hil (Or.inl rfl)
        (p ++ [a]) (p ++ [a] ++ r) (by simp; omega) (by simp; omega) rfl (Or.inl (by simp; omega))

private def rot1 {α : Type*} : List α → List α
  | [] => []
  | a :: l => l ++ [a]

private theorem rot1_length {α : Type*} (l : List α) : (rot1 l).length = l.length := by
  cases l <;> simp [rot1]

private theorem rot1_iterate_length {α : Type*} (k : ℕ) (l : List α) :
    (rot1^[k] l).length = l.length := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply, ih, rot1_length]

private theorem rot1_iterate_append {α : Type*} (w₁ w₂ : List α) :
    rot1^[w₁.length] (w₁ ++ w₂) = w₂ ++ w₁ := by
  induction w₁ generalizing w₂ with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.cons_append, Function.iterate_succ_apply, rot1]
    simpa [List.append_assoc] using ih (w₂ ++ [a])

private theorem list_split_pair {α : Type*} (w : List α) {s t : ℕ} (hst : s < t)
    (ht : t < w.length) (heq : w[s]'(by omega) = w[t]'ht) :
    ∃ (pref mid tail : List α) (a : α), w = pref ++ [a] ++ mid ++ [a] ++ tail := by
  let a := w[s]'(by omega)
  refine ⟨w.take s, (w.drop (s + 1)).take (t - s - 1), w.drop (t + 1), a, ?_⟩
  have h1 : w = w.take s ++ a :: w.drop (s + 1) := by
    have := (List.take_append_drop s w).symm; rw [List.drop_eq_getElem_cons (by omega)] at this
    exact this
  have hdrop : w.drop (s + 1) = (w.drop (s + 1)).take (t - s - 1) ++ a :: w.drop (t + 1) := by
    have hlt : t - s - 1 < (w.drop (s + 1)).length := by simp; omega
    have h2 := (List.take_append_drop (t - s - 1) (w.drop (s + 1))).symm
    rw [List.drop_eq_getElem_cons hlt, List.drop_drop,
      show (w.drop (s + 1))[t - s - 1]'hlt =
        a by simp only [List.getElem_drop, a, heq]; congr 1; omega,
      show s + 1 + (t - s - 1 + 1) = t + 1 by omega] at h2
    exact h2
  exact (h1.trans (congrArg (w.take s ++ a :: ·) hdrop)).trans (by simp [List.append_assoc])

private theorem list_split_blocks {α : Type*} (w : List α) {s t : ℕ} (hst : s + 4 ≤ t)
    (ht : t + 1 < w.length) (heq0 : w[s]'(by omega) = w[t]'(by omega))
    (heq1 : w[s + 1]'(by omega) = w[t + 1]'ht) :
    ∃ (pref mid tail : List α) (x y c d : α),
      w = pref ++ [x, y, c, d] ++ mid ++ [x, y] ++ tail := by
  let x := w[s]'(by omega); let y := w[s + 1]'(by omega)
  let c := w[s + 2]'(by omega); let d := w[s + 3]'(by omega)
  refine ⟨w.take s, (w.drop (s + 4)).take (t - s - 4), w.drop (t + 2), x, y, c, d, ?_⟩
  have hdc : ∀ (k : ℕ) (hk : k < w.length), w.drop k = w[k]'hk :: w.drop (k + 1) :=
    fun k hk ↦ List.drop_eq_getElem_cons hk
  have h1 : w = w.take s ++ x :: y :: c :: d :: w.drop (s + 4) := by
    have h0 := (List.take_append_drop s w).symm
    rw [hdc s (by omega), hdc (s + 1) (by omega), hdc (s + 2) (by omega),
      hdc (s + 3) (by omega)] at h0
    exact h0
  have h2 : w.drop (s + 4) = (w.drop (s + 4)).take (t - s - 4) ++ x :: y :: w.drop (t + 2) := by
    have h := (List.take_append_drop (t - s - 4) (w.drop (s + 4))).symm
    rw [List.drop_drop, show s + 4 + (t - s - 4) = t by omega, hdc t (by omega),
      hdc (t + 1) ht] at h
    simpa [x, y, heq0, heq1] using h
  exact (h1.trans (congrArg (w.take s ++ x :: y :: c :: d :: ·) h2)).trans
    (by simp [List.append_assoc])

private theorem pred_of_slide_invariant {α : Type*} {d N : ℕ} (hd : 1 ≤ d) (hN : 2 * d + 1 ≤ N)
    (P : List α → List α → Prop)
    (hslideL : ∀ (u r : List α) (b : α), d ≤ u.length → d ≤ r.length → u.length + r.length + 1 = N →
      (P u (b :: r) ↔ P (b :: u) r))
    (hslideR : ∀ (p v : List α) (a : α), d ≤ p.length → d ≤ v.length → p.length + v.length + 1 = N →
      (P (p ++ [a]) v ↔ P p (v ++ [a]))) :
    (∀ (u₁ v₁ u₂ v₂ : List α), d ≤ u₁.length → d ≤ v₁.length → u₁.length + v₁.length = N →
      d ≤ u₂.length → d ≤ v₂.length → u₂.length + v₂.length = N →
      u₁.reverse ++ v₁ = u₂.reverse ++ v₂ → (P u₁ v₁ ↔ P u₂ v₂)) ∧
    (∀ (k : ℕ) (w : List α), w.length = N →
      (P (w.take d).reverse (w.drop d) ↔
       P ((rot1^[k] w).take d).reverse ((rot1^[k] w).drop d))) := by
  have hred : ∀ (k : ℕ) (u v : List α), u.length = d + k → d ≤ v.length →
      u.length + v.length = N →
        (P u v ↔ P ((u.reverse ++ v).take d).reverse ((u.reverse ++ v).drop d)) := by
    intro k
    induction k with
    | zero =>
      intro u v hu _ _
      rw [List.take_left' (by simp [hu]), List.drop_left' (by simp [hu]), List.reverse_reverse]
    | succ k ih =>
      intro u v hu hv hsum
      cases u with
      | nil => simp at hu
      | cons b u' =>
        rw [(hslideL u' v b (by simp at hu; omega) hv (by simp at hsum; omega)).symm,
          ih u' (b :: v) (by simp at hu; omega) (by simp; omega) (by simp at hsum ⊢; omega)]
        simp [List.append_assoc]
  have hsame : ∀ (u₁ v₁ u₂ v₂ : List α), d ≤ u₁.length → d ≤ v₁.length → u₁.length + v₁.length = N →
      d ≤ u₂.length → d ≤ v₂.length → u₂.length + v₂.length = N →
      u₁.reverse ++ v₁ = u₂.reverse ++ v₂ → (P u₁ v₁ ↔ P u₂ v₂) := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hs₁ hu₂ hv₂ hs₂ heq
    rw [hred (u₁.length - d) u₁ v₁ (by omega) hv₁ hs₁,
        hred (u₂.length - d) u₂ v₂ (by omega) hv₂ hs₂, heq]
  refine ⟨hsame, ?_⟩
  have hrot1 : ∀ (w : List α), w.length = N →
      (P (w.take d).reverse (w.drop d) ↔ P ((rot1 w).take d).reverse ((rot1 w).drop d)) := by
    intro w hw
    cases w with
    | nil => simp at hw; omega
    | cons a l =>
      have hl : l.length + 1 = N := by simpa using hw
      obtain ⟨b, r, hbr⟩ := List.exists_cons_of_ne_nil (show (a :: l).drop d ≠ [] by
        intro h; have := congrArg List.length h; simp at this; omega)
      have hrlen : r.length + d + 1 = N := by have := congrArg List.length hbr; simp at this; omega
      have htake_eq : ((a :: l).take d).reverse = (l.take (d - 1)).reverse ++ [a] := by
        cases d with | zero => omega | succ d' => simp
      have hdrop_l : l.drop (d - 1) = b :: r := by
        cases d with | zero => omega | succ d' => simpa using hbr
      have hcat : (b :: (l.take (d - 1)).reverse).reverse ++ (r ++ [a]) = rot1 (a :: l) := by
        have htd := List.take_append_drop (d - 1) l; rw [hdrop_l] at htd
        simpa [rot1, List.append_assoc] using congrArg (· ++ [a]) htd
      rw [hbr, hslideL ((a :: l).take d).reverse r b (by simp; omega) (by omega) (by simp; omega),
        show b :: ((a :: l).take d).reverse = (b :: (l.take (d - 1)).reverse) ++ [a] by
          rw [htake_eq]; simp,
        hslideR (b :: (l.take (d - 1)).reverse) r a (by simp; omega) (by omega) (by simp; omega)]
      exact hsame _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)
        (by simp [rot1_length, hw]; omega) (by simp [rot1_length, hw]; omega)
        (by simp [rot1_length, hw]; omega) (by rw [hcat, List.reverse_reverse,
          List.take_append_drop])
  intro k
  induction k with
  | zero => intro w _; rfl
  | succ k ih =>
    intro w hw; rw [Function.iterate_succ_apply]
    exact (hrot1 w hw).trans (ih (rot1 w) (by rw [rot1_length, hw]))

/-- Substep 2: 4-index commutation at sum `L + 1` (`|u| ≤ L`, `|v| ≤ L`, `|u| + |v| = L + 1`). -/
private theorem LevelData.commute_sum_succ {n m L : ℕ} (hn : 4 ≤ n) (hL : wordBound m ≤ L)
    (D : LevelData n m L) :
    ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l), j ≠ k → i ≠ l → i ≠ k → j ≠ l →
      ∀ (u v : List (Fin m)) (hu : u.length ≤ L) (hv : v.length ≤ L),
      u.length + v.length = L + 1 → Commute (D.Y hij u hu) (D.Y hkl v hv) := by
  have hL4 : 4 ≤ L := by unfold wordBound at hL; omega
  have hslideL : ∀ (u r : List (Fin m)) (b : Fin m), 1 ≤ u.length → 1 ≤ r.length →
      u.length + r.length + 1 = L + 1 → (D.CommFour u (b :: r) ↔ D.CommFour (b :: u) r) :=
    fun u r b hu hr hsum ↦ D.commFour_slide_left u r b (by omega) (by omega) fun hij hik hjk ↦
      ⟨D.h1 hij hik hij.symm hik u r (by omega),
       D.commute_three_lt hn _ hij hik hij.symm hik (Or.inl rfl) (b :: u) (b :: r) (by simp; omega)
         (by simp; omega) rfl (if h1 : u.length + 2 ≤ L then Or.inl (by simp; omega)
           else Or.inr (by simp; omega))⟩
  have hslideR : ∀ (p v : List (Fin m)) (a : Fin m), 1 ≤ p.length → 1 ≤ v.length →
      p.length + v.length + 1 = L + 1 → (D.CommFour (p ++ [a]) v ↔ D.CommFour p (v ++ [a])) :=
    fun p v a hp hv hsum ↦ D.commFour_slide_right p v a (by omega) (by omega) fun hik hjk hij ↦
      ⟨D.h1 hik hjk hjk.symm hik v p (by omega),
       D.commute_three_lt hn _ hik hjk hjk.symm hik (Or.inr rfl) (v ++ [a]) (p ++ [a])
         (by simp; omega) (by simp; omega) rfl (if h1 : v.length + 2 ≤
           L then Or.inl (by simp; omega)
           else Or.inr (by simp; omega))⟩
  obtain ⟨hsame, hrot⟩ := pred_of_slide_invariant (d := 1) (N := L + 1) (by omega) (by omega)
    D.CommFour hslideL hslideR
  intro i j k l hij hkl hjk hil hik hjl u v hu hv hsum
  suffices hP : D.CommFour u v from hP hu hv hij hkl hjk hil hik hjl
  let w := u.reverse ++ v
  have hwlen : w.length = L + 1 := by simp [w, hsum]
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin w.length) := by
    simp only [Fintype.card_fin, hwlen]; unfold wordBound at hL; nlinarith
  obtain ⟨s, t, hne, hget⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun q : Fin w.length ↦ w[q]) hcard
  obtain ⟨s₀, t₀, hlt, ht₀, hget₀⟩ : ∃ s₀ t₀ : ℕ, ∃ hlt : s₀ < t₀, ∃ ht : t₀ < w.length,
      w[s₀]'(Nat.lt_trans hlt ht) = w[t₀]'ht := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
    · exact ⟨s.val, t.val, h1, t.isLt, hget⟩
    · exact ⟨t.val, s.val, h2, s.isLt, hget.symm⟩
  obtain ⟨pref, mid, tail, a, hw_eq⟩ := list_split_pair w hlt ht₀ hget₀
  have hrot_eq : rot1^[pref.length] w = [a] ++ mid ++ [a] ++ (tail ++ pref) := by
    rw [hw_eq]; simpa [List.append_assoc] using rot1_iterate_append pref ([a] ++ mid ++ [a] ++ tail)
  let u' := mid.reverse ++ [a]; let v' := [a] ++ (tail ++ pref)
  have hu'v' : u'.reverse ++ v' = rot1^[pref.length] w := by
    rw [hrot_eq]; simp [u', v', List.append_assoc]
  have hlen' : u'.length + v'.length = L + 1 := by
    have := congrArg List.length hu'v'
    rwa [List.length_append, List.length_reverse, rot1_iterate_length, hwlen] at this
  have hbase : D.CommFour u' v' := fun _ _ _ _ _ _ hij' hkl' hjk' hil' hik' hjl' ↦
    D.commute_sum_succ_base hn hL4 hij' hkl' hjk' hil' hik' hjl' mid.reverse (tail ++ pref) a
      (by simp [u', v'] at hlen' ⊢; omega)
  have h1 := hrot pref.length w hwlen
  have h2 := hsame u v (w.take 1).reverse (w.drop 1) (by omega) (by omega) hsum
    (by simp [hwlen]) (by simp [hwlen]; omega) (by simp [hwlen]; omega)
    (by rw [List.reverse_reverse, List.take_append_drop])
  have h3 := hsame u' v' ((rot1^[pref.length] w).take 1).reverse ((rot1^[pref.length] w).drop 1)
    (by simp [u']) (by simp [v']) hlen'
    (by simp [rot1_iterate_length, hwlen]) (by simp [rot1_iterate_length, hwlen]; omega)
    (by simp [rot1_iterate_length, hwlen]; omega)
    (by rw [hu'v', List.reverse_reverse, List.take_append_drop])
  exact h2.mpr (h1.mpr (h3.mp hbase))

/-- Substep 3: Full 3-index commutation for all `|u| ≤ L`, `|v| ≤ L`. -/
private theorem LevelData.commute_three_full {n m L : ℕ} (hn : 4 ≤ n) (hL : wordBound m ≤ L)
    (D : LevelData n m L) {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hil : i ≠ l) (h3 : i = k ∨ j = l)
    (u v : List (Fin m)) (hu : u.length ≤ L) (hv : v.length ≤ L) :
    Commute (D.Y hij u hu) (D.Y hkl v hv) := by
  have hL4 : 4 ≤ L := by unfold wordBound at hL; omega
  by_cases hmin : u.length + 1 ≤ L ∨ v.length + 1 ≤ L
  · exact D.commute_three_lt hn _ hij hkl hjk hil h3 u v hu hv rfl hmin
  have huL : u.length = L := by omega
  have hvL : v.length = L := by omega
  rcases h3 with rfl | rfl
  · obtain ⟨p, hpi, hpj, hpl⟩ := exists_ne_three hn i j l
    obtain ⟨u', a, rfl⟩ := list_exists_concat (by omega : 1 ≤ u.length)
    rw [(D.h2 hpi.symm hpj hij u' [a] (by simp at hu ⊢; omega)).symm]
    refine commute_commutator_left
      (D.commute_three_lt hn _ hpi.symm hkl hpi hil (Or.inl rfl) u' v
        (by simp at hu; omega) hv rfl (Or.inl (by simp at huL; omega))) ?_
    by_cases hjl : j = l
    · subst hjl
      exact D.commute_three_lt hn _ hpj hkl hij.symm hpl (Or.inr rfl)
        [a] v (by simp; omega) hv rfl (Or.inl (by simp; omega))
    · exact D.commute_sum_succ hn hL hpj hkl hij.symm hpl hpi hjl
        [a] v (by simp; omega) hv (by simp [hvL]; omega)
  · obtain ⟨p, hpi, hpj, hpk⟩ := exists_ne_three hn i j k
    cases u with
    | nil => simp at huL; omega
    | cons a u' =>
      have hY : ⁅D.Y hpi.symm [a] (by simp; omega), D.Y hpj u' (by simp at hu; omega)⁆ =
          D.Y hij (a :: u') hu := D.h2 hpi.symm hpj hij [a] u' (by simp at hu ⊢; omega)
      rw [← hY]
      refine commute_commutator_left ?_
        (D.commute_three_lt hn _ hpj hkl hkl.symm hpj (Or.inr rfl) u' v
          (by simp at hu; omega) hv rfl (Or.inl (by simp at huL; omega)))
      by_cases hik : i = k
      · subst hik
        exact D.commute_three_lt hn _ hpi.symm hkl hpk hij (Or.inl rfl)
          [a] v (by simp; omega) hv rfl (Or.inl (by simp; omega))
      · exact D.commute_sum_succ hn hL hpi.symm hkl hpk hij hik hpj
          [a] v (by simp; omega) hv (by simp [hvL]; omega)

/-- Substep 4 (Base + 2-letter swap + Pigeonhole): 4-index commutation at sum `L + 2`. -/
private theorem LevelData.commute_sum_succ_two {n m L : ℕ} (hn : 4 ≤ n) (hL : wordBound m ≤ L)
    (D : LevelData n m L) :
    ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l), j ≠ k → i ≠ l → i ≠ k → j ≠ l →
      ∀ (u v : List (Fin m)) (hu : u.length ≤ L) (hv : v.length ≤ L),
      u.length + v.length = L + 2 → Commute (D.Y hij u hu) (D.Y hkl v hv) := by
  have hL4 : 4 ≤ L := by unfold wordBound at hL; omega
  have hbase : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
      (hjk : j ≠ k) (hil : i ≠ l) (hik : i ≠ k) (hjl : j ≠ l)
      (p r q : List (Fin m)) (hq : q.length = 2) (hpr : p.length + r.length + 2 = L),
      Commute (D.Y hij (p ++ q) (by simp; omega)) (D.Y hkl (q ++ r) (by simp; omega)) := by
    intro i j k l hij hkl hjk hil hik hjl p r q hq hpr
    have hU := D.h2 hik hjk.symm hij p q (by omega)
    have hV := D.h2 hjk.symm hjl hkl q r (by omega)
    have hUC := D.h2 hij hjl hil (p ++ q) r (by simp; omega)
    have hAV : ⁅D.Y hik p (by omega), D.Y hkl (q ++ r) (by simp; omega)⁆ =
        D.Y hil (p ++ q ++ r) (by simp; omega) := by
      simpa [List.append_assoc] using D.h2 hik hkl hil p (q ++ r) (by simp; omega)
    rw [← hU, ← hV]
    apply commute_commutators_of_eq_of_commute_right
      (D.h1 hik hjl hjk.symm hil p r (by omega)) (by rw [hU, hV, hUC, hAV])
    rw [hU, hV, hUC]
    exact D.commute_three_full hn hL hkl hil hil.symm hkl (Or.inr rfl)
      (q ++ r) (p ++ q ++ r) (by simp; omega) (by simp; omega)
  have hswap : ∀ (q₁ q₂ r : List (Fin m)), q₁.length = 2 → q₂.length = 2 →
      r.length + 2 = L → (D.CommFour q₁ (q₂ ++ r) ↔ D.CommFour q₂ (q₁ ++ r)) := by
    intro q₁ q₂ r hq₁ hq₂ hr
    have hone : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
        (hjk : j ≠ k) (hil : i ≠ l) (hik : i ≠ k) (hjl : j ≠ l),
        Commute (D.Y hij q₁ (by omega)) (D.Y hkl (q₂ ++ r) (by simp; omega)) ↔
        Commute (D.Y hij q₂ (by omega)) (D.Y hkl (q₁ ++ r) (by simp; omega)) := by
      intro i j k l hij hkl hjk hil hik hjl
      let A := D.Y hik [] (by simp)
      let B₁ := D.Y hjk.symm q₁ (by omega); let B₂ := D.Y hjk.symm q₂ (by omega)
      let C := D.Y hjl r (by omega)
      let U₁ := D.Y hij q₁ (by omega); let U₂ := D.Y hij q₂ (by omega)
      let V₁ := D.Y hkl (q₁ ++ r) (by simp; omega); let V₂ := D.Y hkl (q₂ ++ r) (by simp; omega)
      let W₁ := D.Y hil (q₁ ++ r) (by simp; omega); let W₂ := D.Y hil (q₂ ++ r) (by simp; omega)
      have hAB₁ : ⁅A, B₁⁆ = U₁ := by
        simpa [A, B₁, U₁] using D.h2 hik hjk.symm hij [] q₁ (by simp; omega)
      have hAB₂ : ⁅A, B₂⁆ = U₂ := by
        simpa [A, B₂, U₂] using D.h2 hik hjk.symm hij [] q₂ (by simp; omega)
      have hBC₁ : ⁅B₁, C⁆ = V₁ := D.h2 hjk.symm hjl hkl q₁ r (by omega)
      have hBC₂ : ⁅B₂, C⁆ = V₂ := D.h2 hjk.symm hjl hkl q₂ r (by omega)
      have hU₁C : ⁅U₁, C⁆ = W₁ := D.h2 hij hjl hil q₁ r (by omega)
      have hU₂C : ⁅U₂, C⁆ = W₂ := D.h2 hij hjl hil q₂ r (by omega)
      have hAV₁ : ⁅A, V₁⁆ = W₁ := by
        simpa [A, V₁, W₁] using D.h2 hik hkl hil [] (q₁ ++ r) (by simp; omega)
      have hAV₂ : ⁅A, V₂⁆ = W₂ := by
        simpa [A, V₂, W₂] using D.h2 hik hkl hil [] (q₂ ++ r) (by simp; omega)
      have hU : ⁅A, B₁ * B₂⁆ = U₁ * U₂ := by
        rw [commutator_mul_right_of_commute (by
          rw [hAB₂]; exact D.commute_three_full hn hL hjk.symm hij hij.symm hjk.symm (Or.inr rfl)
            q₁ q₂ (by omega) (by omega)), hAB₁, hAB₂]
      have hV' : ⁅B₁ * B₂, C⁆ = V₁ * V₂ := by
        rw [commutator_mul_left_of_commute (by
          rw [hBC₂]; exact D.commute_three_full hn hL hjk.symm hkl hjk hkl (Or.inl rfl)
            q₁ (q₂ ++ r) (by omega) (by simp; omega)), hBC₁, hBC₂,
          (D.commute_three_full hn hL hkl hkl hkl.symm hkl (Or.inl rfl)
            (q₁ ++ r) (q₂ ++ r) (by simp; omega) (by simp; omega)).eq]
      have hUC : ⁅U₁ * U₂, C⁆ = W₂ * W₁ := by
        rw [commutator_mul_left_of_commute (by
          rw [hU₂C]; exact D.commute_three_full hn hL hij hil hij.symm hil (Or.inl rfl)
            q₁ (q₂ ++ r) (by omega) (by simp; omega)), hU₁C, hU₂C]
      have hAV : ⁅A, V₁ * V₂⁆ = W₁ * W₂ := by
        rw [commutator_mul_right_of_commute (by
          rw [hAV₂]; exact D.commute_three_full hn hL hkl hil hil.symm hkl (Or.inr rfl)
            (q₁ ++ r) (q₂ ++ r) (by simp; omega) (by simp; omega)), hAV₁, hAV₂]
      have hVW : ∀ (u₁ u₂ : List (Fin m)) (hu₁ : u₁.length = 2) (hu₂ : u₂.length = 2),
          Commute (D.Y hkl (u₁ ++ r) (by simp; omega)) (D.Y hil (u₂ ++ r) (by simp; omega)) :=
        fun u₁ u₂ hu₁ hu₂ ↦ D.commute_three_full hn hL hkl hil hil.symm hkl (Or.inr rfl)
          (u₁ ++ r) (u₂ ++ r) (by simp; omega) (by simp; omega)
      have hmul : Commute (U₁ * U₂) (V₁ * V₂) := by
        rw [← hU, ← hV']
        apply commute_commutators_of_eq_of_commute_right
          (D.h1 hik hjl hjk.symm hil [] r (by simp; omega))
        · rw [hU, hV', hUC, hAV, (D.commute_three_full hn hL hil hil hil.symm hil (Or.inl rfl)
            (q₁ ++ r) (q₂ ++ r) (by simp; omega) (by simp; omega)).eq]
        · rw [hU, hV', hUC]
          exact ((hVW q₁ q₂ hq₁ hq₂).mul_right (hVW q₁ q₁ hq₁ hq₁)).mul_left
            ((hVW q₂ q₂ hq₂ hq₂).mul_right (hVW q₂ q₁ hq₂ hq₁))
      exact commute_mul_swap_iff
        (by simpa [U₁, V₁] using hbase hij hkl hjk hil hik hjl [] r q₁ hq₁ (by simp; omega))
        (by simpa [U₂, V₂] using hbase hij hkl hjk hil hik hjl [] r q₂ hq₂ (by simp; omega)) hmul
    exact ⟨fun h _ _ _ _ _ _ hij hkl hjk hil hik hjl ↦
      (hone hij hkl hjk hil hik hjl).mp (h (by omega) (by simp; omega) hij hkl hjk hil hik hjl),
      fun h _ _ _ _ _ _ hij hkl hjk hil hik hjl ↦
      (hone hij hkl hjk hil hik hjl).mpr (h (by omega) (by simp; omega) hij hkl hjk hil hik hjl)⟩
  have hslideL : ∀ (u r : List (Fin m)) (b : Fin m), 2 ≤ u.length → 2 ≤ r.length →
      u.length + r.length + 1 = L + 2 → (D.CommFour u (b :: r) ↔ D.CommFour (b :: u) r) :=
    fun u r b hu hr hsum ↦ D.commFour_slide_left u r b (by omega) (by omega) fun hij hik hjk ↦
      ⟨D.commute_three_full hn hL hij hik hij.symm hik (Or.inl rfl) u r (by omega) (by omega),
       D.commute_three_full hn hL hij hik hij.symm hik (Or.inl rfl)
         (b :: u) (b :: r) (by simp; omega) (by simp; omega)⟩
  have hslideR : ∀ (p v : List (Fin m)) (a : Fin m), 2 ≤ p.length → 2 ≤ v.length →
      p.length + v.length + 1 = L + 2 → (D.CommFour (p ++ [a]) v ↔ D.CommFour p (v ++ [a])) :=
    fun p v a hp hv hsum ↦ D.commFour_slide_right p v a (by omega) (by omega) fun hik hjk hij ↦
      ⟨D.commute_three_full hn hL hik hjk hjk.symm hik (Or.inr rfl) v p (by omega) (by omega),
       D.commute_three_full hn hL hik hjk hjk.symm hik (Or.inr rfl)
         (v ++ [a]) (p ++ [a]) (by simp; omega) (by simp; omega)⟩
  obtain ⟨hsame, hrot⟩ := pred_of_slide_invariant (d := 2) (N := L + 2) (by omega) (by omega)
    D.CommFour hslideL hslideR
  intro i j k l hij hkl hjk hil hik hjl u v hu hv hsum
  suffices hP : D.CommFour u v from hP hu hv hij hkl hjk hil hik hjl
  let w := u.reverse ++ v
  have hwlen : w.length = L + 2 := by simp [w, hsum]
  have hBnd : 4 * (m ^ 2 + 1) ≤ w.length := by unfold wordBound at hL; omega
  let blk : Fin (m ^ 2 + 1) → Fin m × Fin m :=
    fun r ↦ (w[4 * r.val]'(by omega), w[4 * r.val + 1]'(by omega))
  obtain ⟨s, t, hne, hblk⟩ := Fintype.exists_ne_map_eq_of_card_lt blk (by simp [sq])
  obtain ⟨s₀, t₀, hlt, ht₀, h0, h1⟩ : ∃ s₀ t₀ : ℕ, ∃ hlt : s₀ + 4 ≤ t₀, ∃ ht : t₀ + 1 < w.length,
      w[s₀]'(by omega) = w[t₀]'(by omega) ∧ w[s₀ + 1]'(by omega) = w[t₀ + 1]'ht := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨4 * s.val, 4 * t.val, by omega, by omega,
        congrArg Prod.fst hblk, congrArg Prod.snd hblk⟩
    · exact ⟨4 * t.val, 4 * s.val, by omega, by omega,
        (congrArg Prod.fst hblk).symm, (congrArg Prod.snd hblk).symm⟩
  obtain ⟨pref, mid, tail, x, y, c, d, hw_eq⟩ := list_split_blocks w hlt ht₀ h0 h1
  let w₁ := [x, y, c, d] ++ mid ++ [x, y] ++ (tail ++ pref)
  have hw₁_eq : rot1^[pref.length] w = w₁ := by
    rw [hw_eq]; simpa [w₁, List.append_assoc] using
      rot1_iterate_append pref ([x, y, c, d] ++ mid ++ [x, y] ++ tail)
  have hw₁_len : w₁.length = L + 2 := by rw [← hw₁_eq, rot1_iterate_length, hwlen]
  let w₂ := [d, c, y, x] ++ mid ++ [x, y] ++ (tail ++ pref)
  have hw₂_len : w₂.length = L + 2 := by simp [w₁, w₂] at hw₁_len ⊢; omega
  let w₃ := [y, x] ++ mid ++ [x, y] ++ (tail ++ pref ++ [d, c])
  have hw₃_eq : rot1^[2] w₂ = w₃ := by
    simpa [w₂, w₃, List.append_assoc] using
      rot1_iterate_append [d, c] ([y, x] ++ mid ++ [x, y] ++ (tail ++ pref))
  have hw₃_len : w₃.length = L + 2 := by rw [← hw₃_eq, rot1_iterate_length, hw₂_len]
  let u' := mid.reverse ++ [x, y]; let v' := [x, y] ++ (tail ++ pref ++ [d, c])
  have hu'v' : u'.reverse ++ v' = w₃ := by simp [u', v', w₃, List.append_assoc]
  have hlen' : u'.length + v'.length = L + 2 := by
    have := congrArg List.length hu'v'
    rwa [List.length_append, List.length_reverse, hw₃_len] at this
  have hp_w₃ : D.CommFour (w₃.take 2).reverse (w₃.drop 2) :=
    (hsame u' v' (w₃.take 2).reverse (w₃.drop 2) (by simp [u']) (by simp [v']) hlen'
      (by simp [hw₃_len]) (by simp [hw₃_len]; omega) (by simp [hw₃_len]; omega)
      (by rw [hu'v', List.reverse_reverse, List.take_append_drop])).mp
      (fun _ _ _ _ _ _ hij' hkl' hjk' hil' hik' hjl' ↦
        hbase hij' hkl' hjk' hil' hik' hjl' mid.reverse (tail ++ pref ++ [d, c]) [x, y] rfl
          (by simp [u', v'] at hlen' ⊢; omega))
  have hp_w₂ : D.CommFour (w₂.take 2).reverse (w₂.drop 2) := by
    rw [hrot 2 w₂ hw₂_len, hw₃_eq]; exact hp_w₃
  have hp_w₁ : D.CommFour (w₁.take 2).reverse (w₁.drop 2) := by
    rw [show (w₁.take 2).reverse = [y, x] from rfl,
      show w₁.drop 2 = [c, d] ++ (mid ++ [x, y] ++ (tail ++ pref)) by simp [w₁, List.append_assoc]]
    rw [show (w₂.take 2).reverse = [c, d] from rfl,
      show w₂.drop 2 = [y, x] ++ (mid ++ [x, y] ++ (tail ++ pref)) by simp [w₂, List.append_assoc]]
      at hp_w₂
    exact (hswap [y, x] [c, d] (mid ++ [x, y] ++ (tail ++ pref)) rfl rfl
      (by simp [w₁] at hw₁_len ⊢; omega)).mpr hp_w₂
  have hp_w : D.CommFour (w.take 2).reverse (w.drop 2) := by
    rw [hrot pref.length w hwlen, hw₁_eq]; exact hp_w₁
  exact (hsame u v (w.take 2).reverse (w.drop 2) (by omega) (by omega) hsum
    (by simp [hwlen]) (by simp [hwlen]; omega) (by simp [hwlen]; omega)
    (by rw [List.reverse_reverse, List.take_append_drop])).mpr hp_w

/-- Substep 5a: Middle-index independence at sum `L + 1` (`|u| ≥ 1`, `|v| ≥ 1`). -/
private theorem LevelData.commutator_mid_indep {n m L : ℕ} (hn : 4 ≤ n) (hL : wordBound m ≤ L)
    (D : LevelData n m L) {i j₁ j₂ k : Fin n}
    (hij₁ : i ≠ j₁) (hj₁k : j₁ ≠ k) (hij₂ : i ≠ j₂) (hj₂k : j₂ ≠ k) (hik : i ≠ k)
    (u v : List (Fin m)) (hu : 1 ≤ u.length) (hv : 1 ≤ v.length) (hsum : u.length + v.length =
      L + 1) :
    ⁅D.Y hij₁ u (by omega), D.Y hj₁k v (by omega)⁆ =
    ⁅D.Y hij₂ u (by omega), D.Y hj₂k v (by omega)⁆ := by
  by_cases hj : j₁ = j₂
  · subst hj; rfl
  have hAC := D.commute_sum_succ hn hL hij₁ hj₂k hj hik hij₂ hj₁k u v (by omega) (by omega) hsum
  have hU : ⁅D.Y hij₁ u (by omega), D.Y hj [] (by simp)⁆ = D.Y hij₂ u (by omega) := by
    simpa using D.h2 hij₁ hj hij₂ u [] (by simp; omega)
  have hV : ⁅D.Y hj [] (by simp), D.Y hj₂k v (by omega)⁆ = D.Y hj₁k v (by omega) := by
    simpa using D.h2 hj hj₂k hj₁k [] v (by simp; omega)
  have hUV := D.commute_sum_succ hn hL hij₂ hj₁k (Ne.symm hj) hik hij₁ hj₂k u v (by omega)
    (by omega) hsum
  have hVC := D.commute_three_full hn hL hj₁k hj₂k hj₂k.symm hj₁k (Or.inr rfl) v v (by omega)
    (by omega)
  have heq := commute_eq_of_commute_assoc hAC (by rw [hU, hV]; exact hUV)
    (by rw [hU, hV]; exact commute_commutator_right hUV.symm hVC)
  rw [hU, hV] at heq; exact heq

/-- Substep 5b: Split independence at sum `L + 1` (`|p| ≥ 1`, `|r| ≥ 1`). -/
private theorem LevelData.commutator_split_indep {n m L : ℕ} (hn : 4 ≤ n) (hL : wordBound m ≤ L)
    (D : LevelData n m L) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (p r : List (Fin m)) (a : Fin m)
    (hp : 1 ≤ p.length) (hr : 1 ≤ r.length) (hsum : p.length + r.length = L) :
    ⁅D.Y hij (p ++ [a]) (by simp; omega), D.Y hjk r (by omega)⁆ =
    ⁅D.Y hij p (by omega), D.Y hjk (a :: r) (by simp; omega)⁆ := by
  have hL4 : 4 ≤ L := by unfold wordBound at hL; omega
  obtain ⟨l, hli, hlj, hlk⟩ := exists_ne_three hn i j k
  have hU := D.h2 hli.symm hlj hij p [a] (by simp; omega)
  have hV := D.h2 hlj hjk hlk [a] r (by simp; omega)
  have hUV := D.commute_sum_succ_two hn hL hij hlk hlj.symm hik hli.symm hjk
    (p ++ [a]) (a :: r) (by simp; omega) (by simp; omega) (by simp; omega)
  have hVC := D.commute_three_full hn hL hlk hjk hjk.symm hlk (Or.inr rfl)
    (a :: r) r (by simp; omega) (by omega)
  have heq := commute_eq_of_commute_assoc (D.h1 hli.symm hjk hlj hik p r (by omega))
    (by rw [hU, hV]; exact hUV) (by rw [hU, hV]; exact commute_commutator_right hUV.symm hVC)
  rw [hU, hV] at heq; rw [← heq]
  exact D.commutator_mid_indep hn hL hli.symm hlk hij hjk hik p (a :: r) hp (by simp)
    (by simp; omega)

/-- Substep 6: Advance `LevelData n m L` to `LevelData n m (L + 1)` agreeing on `|w| ≤ L`. -/
private noncomputable def LevelData.stepNext {n m L : ℕ} (hn : 4 ≤ n) (hL : wordBound m ≤ L)
    (D : LevelData n m L) :
    {D' : LevelData n m (L + 1) //
      ∀ {i j : Fin n} (hij : i ≠ j) (w : List (Fin m)) (hw : w.length ≤ L),
        D'.Y hij w (Nat.le_succ_of_le hw) = D.Y hij w hw} := by
  have hL4 : 4 ≤ L := by unfold wordBound at hL; omega
  let pickMid : ∀ {i k : Fin n}, i ≠ k → {j : Fin n // j ≠ i ∧ j ≠ k} :=
    fun {i k} _ ↦ ⟨(exists_ne_two (by omega) i k).choose,
      (exists_ne_two (by omega) i k).choose_spec⟩
  let Y' : ∀ {i j : Fin n}, i ≠ j → ∀ (w : List (Fin m)), w.length ≤ L + 1 →
      FinSteinbergGroup n m := fun {i k} hik w hw ↦
    if hwL : w.length ≤ L then D.Y hik w hwL
    else match w, hw with
      | [], _ => D.Y hik [] (by simp)
      | a :: w', hw =>
        let j := pickMid hik
        ⁅D.Y j.property.1.symm [a] (by simp; omega), D.Y j.property.2 w' (by simp at hw; omega)⁆
  have hY'_congr : ∀ {i k : Fin n} (hik : i ≠ k) {u v : List (Fin m)} (_ : u = v)
      (hu : u.length ≤ L + 1) (hv : v.length ≤ L + 1), Y' hik u hu = Y' hik v hv := by
    rintro i k hik u _ rfl _ _; rfl
  have hY'_le : ∀ {i k : Fin n} (hik : i ≠ k) (w : List (Fin m)) (hw : w.length ≤ L),
      Y' hik w (Nat.le_succ_of_le hw) = D.Y hik w hw := fun {_ _} _ _ hw ↦ by simp [Y', hw]
  have hY'_split : ∀ {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      (u v : List (Fin m)) (hu : 1 ≤ u.length) (hv : 1 ≤ v.length)
      (hsum : u.length + v.length = L + 1),
      ⁅D.Y hij u (by omega), D.Y hjk v (by omega)⁆ = Y' hik (u ++ v) (by simp; omega) := by
    intro i j k hij hjk hik u v hu hv hsum
    have hsplit : ∀ (t : ℕ) (u₁ v₁ : List (Fin m)) (_ : u₁.length = t + 1)
        (_ : 1 ≤ v₁.length) (_ : u₁.length + v₁.length = L + 1),
        ⁅D.Y hij u₁ (by omega), D.Y hjk v₁ (by omega)⁆ = Y' hik (u₁ ++ v₁) (by simp; omega) := by
      intro t
      induction t with
      | zero =>
        intro u₁ v₁ hu₁ hv₁ hs
        rcases u₁ with _ | ⟨a, _ | ⟨_, _⟩⟩
        · simp at hu₁
        · have hnot : ¬ (a :: v₁).length ≤ L := by simp at hs ⊢; omega
          rw [hY'_congr hik (show [a] ++ v₁ = a :: v₁ from rfl) _ (by simp at hs ⊢; omega)]
          simp only [Y', hnot, ↓reduceDIte]
          exact D.commutator_mid_indep hn hL hij hjk (pickMid hik).property.1.symm
            (pickMid hik).property.2 hik [a] v₁ (by simp) hv₁ hs
        · simp at hu₁
      | succ t ih =>
        intro u₁ v₁ hut hv₁ hs
        obtain ⟨p, a, rfl⟩ := list_exists_concat (by omega : 1 ≤ u₁.length)
        rw [D.commutator_split_indep hn hL hij hjk hik p v₁ a (by simp at hut; omega) hv₁
          (by simp at hs; omega), ih p (a :: v₁) (by simp at hut; omega) (by simp)
          (by simp at hs ⊢; omega)]
        exact hY'_congr hik (by simp [List.append_assoc]) _ _
    exact hsplit (u.length - 1) u v (by omega) hv hsum
  have hcomm_nil : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l), j ≠ k → i ≠ l →
      ∀ (w : List (Fin m)) (hw : w.length = L + 1),
      Commute (D.Y hij [] (by simp)) (Y' hkl w (by omega)) := by
    intro i j k l hij hkl hjk hil w hw
    let u := w.take 2; let v := w.drop 2
    have huv : u ++ v = w := List.take_append_drop 2 w
    have hu : u.length = 2 := by simp [u, hw]; omega
    have hv : v.length = L - 1 := by simp [v, hw]
    rw [hY'_congr hkl huv.symm _ (by simp [huv, hw])]
    by_cases h3 : i = k ∨ j = l
    · rcases h3 with rfl | rfl
      · obtain ⟨p, hpi, hpj, hpl⟩ := exists_ne_three hn i j l
        rw [← hY'_split hpi.symm hpl hkl u v (by omega) (by omega) (by omega)]
        exact commute_commutator_right
          (D.commute_three_full hn hL hij hpi.symm hij.symm hpi.symm (Or.inl rfl) [] u (by simp)
            (by omega))
          (D.h1 hij hpl hpj.symm hil [] v (by simp; omega))
      · obtain ⟨p, hpi, hpj, hpk⟩ := exists_ne_three hn i j k
        rw [← hY'_split hpk.symm hpj hkl u v (by omega) (by omega) (by omega)]
        exact commute_commutator_right (D.h1 hij hpk.symm hjk hpi.symm [] u (by simp; omega))
          (D.commute_three_full hn hL hij hpj hpj.symm hij (Or.inr rfl) [] v (by simp) (by omega))
    · push Not at h3; obtain ⟨hik, hjl⟩ := h3
      rw [← hY'_split hik.symm hil hkl u v (by omega) (by omega) (by omega)]
      have hyx : ⁅D.Y hik.symm u (by omega), D.Y hij [] (by simp)⁆ =
          D.Y hjk.symm u (by omega) := by
        simpa using D.h2 hik.symm hij hjk.symm u [] (by simp; omega)
      have hwz := D.commute_sum_succ hn hL hjk.symm hil hij.symm hkl hik.symm hjl u v
        (by omega) (by omega) (by omega)
      have hwy := D.commute_three_full hn hL hjk.symm hik.symm hjk hik.symm (Or.inl rfl) u u
        (by omega) (by omega)
      exact (slide_left_commute_iff
        (D.commute_three_full hn hL hij hil hij.symm hil (Or.inl rfl) [] v (by simp) (by omega))
        (by rw [hyx]; exact commute_commutator_right hwy hwz)).mpr (by rw [hyx]; exact hwz)
  have hcomm_one_succ : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l),
      j ≠ k → i ≠ l → i ≠ k → j ≠ l → ∀ (a : Fin m) (w' : List (Fin m)) (hw' : w'.length = L),
      Commute (D.Y hij [a] (by simp; omega)) (Y' hkl (a :: w') (by simp [hw'])) := by
    intro i j k l hij hkl hjk hil hik hjl a w' hw'
    rw [hY'_congr hkl (show a :: w' = [a] ++ w' from rfl) (by simp [hw']) (by simp [hw']),
      ← hY'_split hik.symm hil hkl [a] w' (by simp) (by omega) (by simp [hw']; omega)]
    have hyx := D.h2 hik.symm hij hjk.symm [a] [a] (by simp; omega)
    have hwz := D.commute_sum_succ_two hn hL hjk.symm hil hij.symm hkl hik.symm hjl
      [a, a] w' (by simp; omega) (by omega) (by simp [hw']; omega)
    have hwy := D.commute_three_full hn hL hjk.symm hik.symm hjk hik.symm (Or.inl rfl)
      [a, a] [a] (by simp; omega) (by simp; omega)
    exact (slide_left_commute_iff
      (D.commute_three_full hn hL hij hil hij.symm hil (Or.inl rfl) [a] w' (by simp; omega)
        (by omega))
      (by rw [hyx]; exact commute_commutator_right hwy hwz)).mpr (by rw [hyx]; exact hwz)
  have hcomm_one_succ_right : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l),
      j ≠ k → i ≠ l → i ≠ k → j ≠ l → ∀ (a : Fin m) (w' : List (Fin m)) (hw' : w'.length = L),
      Commute (D.Y hij [a] (by simp; omega)) (Y' hkl (w' ++ [a]) (by simp [hw'])) := by
    intro i j k l hij hkl hjk hil hik hjl a w' hw'
    rw [← hY'_split hjk.symm hjl hkl w' [a] (by omega) (by simp) (by simp [hw'])]
    have hxz := D.h2 hij hjl hil [a] [a] (by simp; omega)
    have hwy := D.commute_sum_succ_two hn hL hil hjk.symm hkl.symm hij hik hjl.symm
      [a, a] w' (by simp; omega) (by omega) (by simp [hw']; omega)
    have hwz := D.commute_three_full hn hL hil hjl hjl.symm hil (Or.inr rfl)
      [a, a] [a] (by simp; omega) (by simp; omega)
    exact (slide_right_commute_iff
      (D.commute_three_full hn hL hij hjk.symm hjk hij (Or.inr rfl) [a] w' (by simp; omega)
        (by omega))
      (by rw [hxz]; exact commute_commutator_right hwy hwz)).mpr (by rw [hxz]; exact hwy.symm)
  refine ⟨⟨Y', ?_, ?_, ?_⟩, hY'_le⟩
  · intro i j hij w hw _; rw [hY'_le hij w (le_trans hw hL)]; exact D.h0 hij w hw (le_trans hw hL)
  · intro i j k l hij hkl hjk hil u v huv
    by_cases hle : u.length + v.length ≤ L
    · rw [hY'_le hij u (by omega), hY'_le hkl v (by omega)]; exact D.h1 hij hkl hjk hil u v hle
    have hsum : u.length + v.length = L + 1 := by omega
    cases u with
    | nil =>
      rw [hY'_le hij [] (by simp)]; exact hcomm_nil hij hkl hjk hil v (by simp at hsum; omega)
    | cons a u' =>
      cases v with
      | nil =>
        rw [hY'_le hkl [] (by simp)]
        exact (hcomm_nil hkl hij hil.symm hjk.symm (a :: u') (by simp at hsum ⊢; omega)).symm
      | cons b v' =>
        rw [hY'_le hij (a :: u') (by simp at hsum ⊢; omega),
          hY'_le hkl (b :: v') (by simp at hsum ⊢; omega)]
        by_cases h3 : i = k ∨ j = l
        · exact D.commute_three_full hn hL hij hkl hjk hil h3 (a :: u') (b :: v')
            (by simp at hsum ⊢; omega) (by simp at hsum ⊢; omega)
        · push Not at h3
          exact D.commute_sum_succ hn hL hij hkl hjk hil h3.1 h3.2 (a :: u') (b :: v')
            (by simp at hsum ⊢; omega) (by simp at hsum ⊢; omega) hsum
  · intro i j k hij hjk hik u v huv
    by_cases hle : u.length + v.length ≤ L
    · rw [hY'_le hij u (by omega), hY'_le hjk v (by omega), hY'_le hik (u ++ v) (by simp; omega)]
      exact D.h2 hij hjk hik u v hle
    have hsum : u.length + v.length = L + 1 := by omega
    cases u with
    | nil =>
      cases v with
      | nil => simp at hsum
      | cons a w' =>
        have hw' : w'.length = L := by simp at hsum; omega
        obtain ⟨l, hli, hlj, hlk⟩ := exists_ne_three hn i j k
        rw [hY'_le hij [] (by simp), hY'_congr hik (List.nil_append _) _ (by simp [hw']),
          hY'_congr hjk (show a :: w' = [a] ++ w' from rfl) (by simp [hw']) (by simp [hw']),
          hY'_congr hik (show a :: w' = [a] ++ w' from rfl) (by simp [hw']) (by simp [hw']),
          ← hY'_split hlj.symm hlk hjk [a] w' (by simp) (by omega) (by simp [hw']; omega)]
        have hxy : ⁅D.Y hij [] (by simp), D.Y hlj.symm [a] (by simp; omega)⁆ =
            D.Y hli.symm [a] (by simp; omega) := by
          simpa using D.h2 hij hlj.symm hli.symm [] [a] (by simp; omega)
        have hres := hY'_split hli.symm hlk hik [a] w' (by simp) (by omega) (by simp [hw']; omega)
        have hwa := D.commute_three_full hn hL hli.symm hlj.symm hlj hli.symm (Or.inr rfl)
          [a] [a] (by simp; omega) (by simp; omega)
        rw [commutator_left_commutator_of_commute (D.h1 hij hlk hlj.symm hik [] w' (by simp; omega))
          (by rw [hxy]; exact hwa)
          (by rw [hxy, hres]; exact hcomm_one_succ hlj.symm hik hli hjk hij.symm hlk a w' hw'),
          hxy, hres]
    | cons b u' =>
      cases v with
      | nil =>
        obtain ⟨w', a, heq⟩ := list_exists_concat (show 1 ≤ (b :: u').length by simp)
        have hw' : w'.length = L := by
          have := congrArg List.length heq; simp at hsum this; omega
        obtain ⟨l, hli, hlj, hlk⟩ := exists_ne_three hn i j k
        rw [hY'_le hjk [] (by simp), hY'_congr hij heq (by simp at hsum; omega) (by simp [hw']),
          hY'_congr hik (by rw [heq, List.append_nil]) _ (by simp [hw']),
          ← hY'_split hli.symm hlj hij w' [a] (by omega) (by simp) (by simp [hw'])]
        have hxz : ⁅D.Y hlj [a] (by simp; omega), D.Y hjk [] (by simp)⁆ =
            D.Y hlk [a] (by simp; omega) := by
          simpa using D.h2 hlj hjk hlk [a] [] (by simp; omega)
        have hres := hY'_split hli.symm hlk hik w' [a] (by omega) (by simp) (by simp [hw'])
        have hhy : Commute (D.Y hli.symm w' (by omega)) (Y' hik (w' ++ [a]) (by simp [hw'])) := by
          rw [← hY'_split hij hjk hik w' [a] (by omega) (by simp) (by simp [hw'])]
          exact commute_commutator_right
            (D.commute_three_full hn hL hli.symm hij hli hij (Or.inl rfl) w' w' (by omega)
              (by omega))
            (D.commute_sum_succ hn hL hli.symm hjk hlj hik hij hlk w' [a] (by omega)
              (by simp; omega) (by simp [hw']))
        have hhww : Commute (D.Y hlk [a] (by simp; omega))
            (Y' hik (w' ++ [a]) (by simp [hw'])) := by
          rw [← hY'_split hij hjk hik w' [a] (by omega) (by simp) (by simp [hw'])]
          exact commute_commutator_right
            (D.commute_sum_succ hn hL hlk hij hik.symm hlj hli hjk.symm [a] w' (by simp; omega)
              (by omega) (by simp [hw']; omega))
            (D.commute_three_full hn hL hlk hjk hjk.symm hlk (Or.inr rfl)
              [a] [a] (by simp; omega) (by simp; omega))
        have hwa := D.commute_three_full hn hL hlk hlj hlk.symm hlj (Or.inl rfl)
          [a] [a] (by simp; omega) (by simp; omega)
        rw [commutator_right_commutator_of_commute
          (D.h1 hli.symm hjk hlj hik w' [] (by simp; omega)) (by rw [hxz]; exact hwa)
          (by rw [hxz, hres]; exact hcomm_one_succ_right hlj hik hij.symm hlk hli hjk a w' hw')
          (by rw [hxz, hres]; exact hhy) (by rw [hxz, hres]; exact hhww), hxz, hres]
      | cons c v' =>
        rw [hY'_le hij (b :: u') (by simp at hsum ⊢; omega),
          hY'_le hjk (c :: v') (by simp at hsum ⊢; omega)]
        exact hY'_split hij hjk hik (b :: u') (c :: v') (by simp) (by simp) hsum

private noncomputable def levelSeq (n m : ℕ) (hn : 4 ≤ n) :
    ∀ k : ℕ, LevelData n m (wordBound m + k)
  | 0 => levelBase n m
  | k + 1 => ((levelSeq n m hn k).stepNext hn (Nat.le_add_right _ _)).val

private theorem levelSeq_succ {n m : ℕ} (hn : 4 ≤ n) (k : ℕ) {i j : Fin n} (hij : i ≠ j)
    (w : List (Fin m)) (hw : w.length ≤ wordBound m + k) :
    (levelSeq n m hn (k + 1)).Y hij w (Nat.le_succ_of_le hw) =
    (levelSeq n m hn k).Y hij w hw :=
  ((levelSeq n m hn k).stepNext hn (Nat.le_add_right _ _)).property hij w hw

private theorem levelSeq_le {n m : ℕ} (hn : 4 ≤ n) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {i j : Fin n} (hij : i ≠ j) (w : List (Fin m))
    (hw₁ : w.length ≤ wordBound m + k₁) (hw₂ : w.length ≤ wordBound m + k₂) :
    (levelSeq n m hn k₂).Y hij w hw₂ = (levelSeq n m hn k₁).Y hij w hw₁ := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := by omega
    rfl
  | succ k ih =>
    by_cases h : k₁ = k + 1
    · subst h; rfl
    · rw [levelSeq_succ hn k hij w (by omega), ih (by omega) (by omega)]

private noncomputable def Yall {n m : ℕ} (hn : 4 ≤ n) {i j : Fin n} (hij : i ≠ j)
    (w : List (Fin m)) : FinSteinbergGroup n m :=
  (levelSeq n m hn w.length).Y hij w (Nat.le_add_left _ _)

private theorem Yall_eq_levelSeq {n m : ℕ} (hn : 4 ≤ n) {k : ℕ} {i j : Fin n} (hij : i ≠ j)
    (w : List (Fin m)) (hw : w.length ≤ k) :
    Yall hn hij w = (levelSeq n m hn k).Y hij w (le_trans hw (Nat.le_add_left _ _)) :=
  (levelSeq_le hn hw hij w (Nat.le_add_left _ _) _).symm

private theorem Yall_of_le {n m : ℕ} (hn : 4 ≤ n) {i j : Fin n} (hij : i ≠ j)
    (w : List (Fin m)) (hw : w.length ≤ wordBound m) : Yall hn hij w = finGen n m hij w hw :=
  (levelSeq n m hn w.length).h0 hij w hw (Nat.le_add_left _ _)

private theorem Yall_commute {n m : ℕ} (hn : 4 ≤ n) {i j k l : Fin n}
    (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (u v : List (Fin m)) :
    Commute (Yall hn hij u) (Yall hn hkl v) := by
  rw [Yall_eq_levelSeq hn (k := u.length + v.length) hij u (Nat.le_add_right _ _),
      Yall_eq_levelSeq hn (k := u.length + v.length) hkl v (Nat.le_add_left _ _)]
  exact (levelSeq n m hn (u.length + v.length)).h1 hij hkl hjk hil u v (Nat.le_add_left _ _)

private theorem Yall_commutator {n m : ℕ} (hn : 4 ≤ n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (u v : List (Fin m)) :
    ⁅Yall hn hij u, Yall hn hjk v⁆ = Yall hn hik (u ++ v) := by
  rw [Yall_eq_levelSeq hn (k := u.length + v.length) hij u (Nat.le_add_right _ _),
      Yall_eq_levelSeq hn (k := u.length + v.length) hjk v (Nat.le_add_left _ _),
      Yall_eq_levelSeq hn (k := u.length + v.length) hik (u ++ v) (by simp)]
  exact (levelSeq n m hn (u.length + v.length)).h2 hij hjk hik u v (Nat.le_add_left _ _)

private theorem commutator_zpow_left {G : Type*} [Group G] {a b : G}
    (ha : Commute a ⁅a, b⁆) (c : ℤ) : ⁅a ^ c, b⁆ = ⁅a, b⁆ ^ c := by
  have hnat : ∀ k : ℕ, ⁅a ^ k, b⁆ = ⁅a, b⁆ ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', commutator_mul_left_of_commute (by rw [ih]; exact ha.pow_right k),
        ih, pow_succ]
  cases c with
  | ofNat k => simpa using hnat k
  | negSucc k =>
    have h1 := commutator_mul_left_of_commute (a := (a ^ (k + 1))⁻¹) (b := a ^ (k + 1)) (c := b)
      (by rw [hnat]; exact (ha.pow_left (k + 1)).inv_left.pow_right (k + 1))
    rw [inv_mul_cancel, commutatorElement_one_left] at h1
    rw [zpow_negSucc, eq_inv_of_mul_eq_one_right h1.symm, hnat, zpow_negSucc]

private theorem commutator_zpow_right {G : Type*} [Group G] {a b : G}
    (hb : Commute b ⁅a, b⁆) (d : ℤ) : ⁅a, b ^ d⁆ = ⁅a, b⁆ ^ d := by
  have hsymm : ∀ x y : G, ⁅x, y⁆ = ⁅y, x⁆⁻¹ := fun _ _ ↦ by simp [commutatorElement_def]; group
  rw [hsymm a (b ^ d), commutator_zpow_left (by rw [hsymm b a]; exact hb.inv_right) d,
    hsymm b a, inv_zpow, inv_inv]

@[instance_reducible]
private def closureCommGroup {α G : Type*} [Group G] (y : α → G)
    (hy : ∀ a b, Commute (y a) (y b)) : CommGroup (Subgroup.closure (Set.range y)) :=
  { (inferInstance : Group (Subgroup.closure (Set.range y))) with
    mul_comm := fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ Subtype.ext <| by
      change _ * _ = _ * _
      induction ha using Subgroup.closure_induction with
      | mem _ hx =>
        obtain ⟨i, rfl⟩ := hx
        induction hb using Subgroup.closure_induction with
        | mem _ hz => obtain ⟨j, rfl⟩ := hz; exact hy i j
        | one => simp
        | mul _ _ _ _ ih₁ ih₂ => exact (Commute.mul_right ih₁ ih₂).eq
        | inv _ _ ih => exact (Commute.inv_right ih).eq
      | one => simp
      | mul _ _ _ _ ih₁ ih₂ => exact (Commute.mul_left ih₁ ih₂).eq
      | inv _ _ ih => exact (Commute.inv_left ih).eq }

private noncomputable def finsuppLiftGroup {α G : Type*} [Group G] (y : α → G)
    (hy : ∀ a b, Commute (y a) (y b)) (f : α →₀ ℤ) : G :=
  (@Finsupp.prod _ _ (Subgroup.closure (Set.range y)) _ (closureCommGroup y hy).toCommMonoid f
    (fun a c ↦ (⟨y a, Subgroup.subset_closure ⟨a, rfl⟩⟩ : Subgroup.closure (Set.range y)) ^ c)).val

private theorem finsuppLiftGroup_zero {α G : Type*} [Group G] (y : α → G)
    (hy : ∀ a b, Commute (y a) (y b)) : finsuppLiftGroup y hy 0 = 1 := by
  unfold finsuppLiftGroup
  rw [@Finsupp.prod_zero_index _ _ _ _ (closureCommGroup y hy).toCommMonoid]; rfl

private theorem finsuppLiftGroup_single {α G : Type*} [Group G] (y : α → G)
    (hy : ∀ a b, Commute (y a) (y b)) (a : α) (c : ℤ) :
    finsuppLiftGroup y hy (Finsupp.single a c) = y a ^ c := by
  unfold finsuppLiftGroup
  rw [@Finsupp.prod_single_index _ _ _ _ (closureCommGroup y hy).toCommMonoid a c
    (fun b d ↦ (⟨y b, Subgroup.subset_closure ⟨b, rfl⟩⟩ : Subgroup.closure (Set.range y)) ^ d)
    (zpow_zero _)]
  rfl

private theorem finsuppLiftGroup_add {α G : Type*} [Group G] (y : α → G)
    (hy : ∀ a b, Commute (y a) (y b)) (f g : α →₀ ℤ) :
    finsuppLiftGroup y hy (f + g) = finsuppLiftGroup y hy f * finsuppLiftGroup y hy g := by
  classical
  unfold finsuppLiftGroup; rw [← Subgroup.coe_mul]; congr 1
  exact @Finsupp.prod_add_index _ _ (Subgroup.closure (Set.range y)) _ _
    (closureCommGroup y hy).toCommMonoid f g _ (fun _ _ ↦ zpow_zero _)
      (fun _ _ _ _ ↦ zpow_add _ _ _)

private theorem finsuppLiftGroup_commute {α β G : Type*} [Group G]
    (y₁ : α → G) (hy₁ : ∀ a b, Commute (y₁ a) (y₁ b))
    (y₂ : β → G) (hy₂ : ∀ a b, Commute (y₂ a) (y₂ b))
    (h12 : ∀ a b, Commute (y₁ a) (y₂ b)) (f : α →₀ ℤ) (g : β →₀ ℤ) :
    Commute (finsuppLiftGroup y₁ hy₁ f) (finsuppLiftGroup y₂ hy₂ g) := by
  induction f using Finsupp.induction_linear with
  | zero => rw [finsuppLiftGroup_zero]; exact Commute.one_left _
  | add _ _ ih₁ ih₂ => rw [finsuppLiftGroup_add]; exact ih₁.mul_left ih₂
  | single a c =>
    rw [finsuppLiftGroup_single]
    induction g using Finsupp.induction_linear with
    | zero => rw [finsuppLiftGroup_zero]; exact Commute.one_right _
    | add _ _ ih₁ ih₂ => rw [finsuppLiftGroup_add]; exact ih₁.mul_right ih₂
    | single b d => rw [finsuppLiftGroup_single]; exact ((h12 a b).zpow_left c).zpow_right d

/-- For every `m : ℕ` and every `n ≥ 4`, the unstable Steinberg group
`PaperLib.Algebra.KTheory.UnstableSteinbergGroup n (FreeAlgebra ℤ (Fin m))` is finitely presented.
-/
theorem isFinitelyPresented_unstableSteinbergGroup_freeAlgebra (m : ℕ) {n : ℕ} (hn : 4 ≤ n) :
    Group.IsFinitelyPresented (UnstableSteinbergGroup n (FreeAlgebra ℤ (Fin m))) := by
  let e : FreeAlgebra ℤ (Fin m) ≃ₐ[ℤ] MonoidAlgebra ℤ (FreeMonoid (Fin m)) :=
    FreeAlgebra.equivMonoidAlgebraFreeMonoid
  let mon : List (Fin m) → FreeAlgebra ℤ (Fin m) :=
    fun w ↦ e.symm (MonoidAlgebra.single (FreeMonoid.ofList w) (1 : ℤ))
  have hmon_mul : ∀ u v : List (Fin m), mon (u ++ v) = mon u * mon v := fun u v ↦ by
    simp only [mon, ← map_mul, MonoidAlgebra.single_mul_single, one_mul]; rfl
  let fGen : FinSteinbergGen n m → UnstableSteinbergGroup n (FreeAlgebra ℤ (Fin m)) :=
    fun g ↦ IndexedSteinbergGroup.gen g.1.property (mon g.2.val)
  have hrels : ∀ r ∈ finSteinbergRels n m, FreeGroup.lift fGen r = 1 := by
    rintro r (⟨⟨g₁, g₂⟩, ⟨hjk, hil⟩, rfl⟩ | ⟨⟨g₁, g₂, g₃⟩, ⟨h1, h2, h3, h4⟩, rfl⟩)
    · simp only [map_commutatorElement, FreeGroup.lift_apply_of, fGen]
      exact IndexedSteinbergGroup.commutatorElement_gen_of_ne
        g₁.1.property g₂.1.property hjk hil _ _
    · simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
      rcases g₁ with ⟨⟨⟨i₁, j₁⟩, hij₁⟩, ⟨w₁, hw₁⟩⟩
      rcases g₂ with ⟨⟨⟨i₂, j₂⟩, hij₂⟩, ⟨w₂, hw₂⟩⟩
      rcases g₃ with ⟨⟨⟨i₃, j₃⟩, hij₃⟩, ⟨w₃, hw₃⟩⟩
      dsimp only at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4; simp only [fGen]
      rw [IndexedSteinbergGroup.commutatorElement_gen hij₁ hij₂ hij₃, ← hmon_mul, mul_inv_cancel]
  let π : FinSteinbergGroup n m →* UnstableSteinbergGroup n (FreeAlgebra ℤ (Fin m)) :=
    PresentedGroup.toGroup hrels
  have hπ_finGen : ∀ {i j : Fin n} (hij : i ≠ j) (w : List (Fin m)) (hw : w.length ≤ wordBound m),
      π (finGen n m hij w hw) = IndexedSteinbergGroup.gen hij (mon w) :=
    fun _ _ _ ↦ PresentedGroup.toGroup.of hrels
  have hπ_Yall : ∀ {i j : Fin n} (hij : i ≠ j) (w : List (Fin m)),
      π (Yall hn hij w) = IndexedSteinbergGroup.gen hij (mon w) := by
    intro i j hij w
    induction w using List.reverseRecOn generalizing i j with
    | nil => rw [Yall_of_le hn hij [] (by simp), hπ_finGen]
    | append_singleton u a ih =>
      obtain ⟨k, hki, hkj⟩ := exists_ne_two (by omega) i j
      rw [← Yall_commutator hn hki.symm hkj hij u [a], map_commutatorElement, ih hki.symm,
        Yall_of_le hn hkj [a] (by unfold wordBound; simp), hπ_finGen,
        IndexedSteinbergGroup.commutatorElement_gen hki.symm hkj hij, ← hmon_mul]
  let X : ∀ {i j : Fin n}, i ≠ j → FreeAlgebra ℤ (Fin m) → FinSteinbergGroup n m :=
    fun hij a ↦ finsuppLiftGroup (fun w : FreeMonoid (Fin m) ↦ Yall hn hij w.toList)
      (fun u v ↦ Yall_commute hn hij hij hij.symm hij u.toList v.toList) (e a).coeff
  have hX_add : ∀ {i j : Fin n} (hij : i ≠ j) (a b : FreeAlgebra ℤ (Fin m)),
      X hij a * X hij b = X hij (a + b) := fun hij a b ↦ by
    simp only [X, map_add, MonoidAlgebra.coeff_add, finsuppLiftGroup_add]
  have hX_comm : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l), j ≠ k → i ≠ l →
      ∀ a b, Commute (X hij a) (X hkl b) := fun hij hkl hjk hil a b ↦
    finsuppLiftGroup_commute _ _ _ _
      (fun u v ↦ Yall_commute hn hij hkl hjk hil u.toList v.toList) (e a).coeff (e b).coeff
  have hX_mon : ∀ {i j : Fin n} (hij : i ≠ j) (w : List (Fin m)),
      X hij (mon w) = Yall hn hij w := fun hij w ↦ by
    simp only [X, mon, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_single,
      finsuppLiftGroup_single, zpow_one]
  have hX_commutator : ∀ {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      (a b : FreeAlgebra ℤ (Fin m)), ⁅X hij a, X hjk b⁆ = X hik (a * b) := by
    intro i j k hij hjk hik a b
    have hmul : ∀ (f g : MonoidAlgebra ℤ (FreeMonoid (Fin m))),
        ⁅finsuppLiftGroup (fun w : FreeMonoid (Fin m) ↦ Yall hn hij w.toList)
            (fun u v ↦ Yall_commute hn hij hij hij.symm hij u.toList v.toList) f.coeff,
          finsuppLiftGroup (fun w : FreeMonoid (Fin m) ↦ Yall hn hjk w.toList)
            (fun u v ↦ Yall_commute hn hjk hjk hjk.symm hjk u.toList v.toList) g.coeff⁆ =
        finsuppLiftGroup (fun w : FreeMonoid (Fin m) ↦ Yall hn hik w.toList)
          (fun u v ↦ Yall_commute hn hik hik hik.symm hik u.toList v.toList) (f * g).coeff := by
      intro f g
      induction f using MonoidAlgebra.induction_linear with
      | zero => simp [MonoidAlgebra.coeff_zero, finsuppLiftGroup_zero]
      | add f₁ f₂ ih₁ ih₂ =>
        rw [add_mul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
          finsuppLiftGroup_add, finsuppLiftGroup_add,
          commutator_mul_left_of_commute (by
            rw [ih₂]; exact finsuppLiftGroup_commute _ _ _ _
              (fun u v ↦ Yall_commute hn hij hik hij.symm hik u.toList v.toList)
              f₁.coeff (f₂ * g).coeff),
          ih₁, ih₂, (finsuppLiftGroup_commute _ _ _ _
            (fun u v ↦ Yall_commute hn hik hik hik.symm hik u.toList v.toList)
            (f₁ * g).coeff (f₂ * g).coeff).eq]
      | single u c =>
        induction g using MonoidAlgebra.induction_linear with
        | zero => simp [MonoidAlgebra.coeff_zero, finsuppLiftGroup_zero]
        | add g₁ g₂ ih₁ ih₂ =>
          rw [mul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
            finsuppLiftGroup_add, finsuppLiftGroup_add,
            commutator_mul_right_of_commute (by
              rw [ih₂]; exact finsuppLiftGroup_commute _ _ _ _
                (fun u₁ v₁ ↦ Yall_commute hn hjk hik hik.symm hjk u₁.toList v₁.toList)
                g₁.coeff (MonoidAlgebra.single u c * g₂).coeff),
            ih₁, ih₂]
        | single v d =>
          rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
            MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
            finsuppLiftGroup_single, finsuppLiftGroup_single, finsuppLiftGroup_single,
            commutator_zpow_left (by
              rw [commutator_zpow_right (by
                rw [Yall_commutator hn hij hjk hik]
                exact Yall_commute hn hjk hik hik.symm hjk _ _), Yall_commutator hn hij hjk hik]
              exact (Yall_commute hn hij hik hij.symm hik _ _).zpow_right d),
            commutator_zpow_right (by
              rw [Yall_commutator hn hij hjk hik]
              exact Yall_commute hn hjk hik hik.symm hjk _ _),
            Yall_commutator hn hij hjk hik, ← zpow_mul, mul_comm d c]
          rfl
    simpa [X, map_mul] using hmul (e a) (e b)
  let ψ : UnstableSteinbergGroup n (FreeAlgebra ℤ (Fin m)) →* FinSteinbergGroup n m :=
    IndexedSteinbergGroup.lift X hX_add hX_comm hX_commutator
  have hleft : ψ.comp π = MonoidHom.id (FinSteinbergGroup n m) := by
    have hrels_id : ∀ r ∈ finSteinbergRels n m,
        FreeGroup.lift (PresentedGroup.of (rels := finSteinbergRels n m)) r = 1 := fun r hr ↦ by
      rw [show FreeGroup.lift (PresentedGroup.of (rels := finSteinbergRels n m)) =
          PresentedGroup.mk (finSteinbergRels n m) from
        FreeGroup.ext_hom _ _ fun _ ↦ by simp [PresentedGroup.of]]
      exact (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)
    refine MonoidHom.ext fun x ↦ (PresentedGroup.toGroup.unique hrels_id (ψ.comp π) (by
      rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨w, hw⟩⟩
      change ψ (π (finGen n m hij w hw)) = finGen n m hij w hw
      rw [hπ_finGen, IndexedSteinbergGroup.lift_gen, hX_mon, Yall_of_le hn hij w hw])
      (x := x)).trans
      (PresentedGroup.toGroup.unique hrels_id (MonoidHom.id _) (fun _ ↦ rfl) (x := x)).symm
  have hright : π.comp ψ = MonoidHom.id (UnstableSteinbergGroup n (FreeAlgebra ℤ (Fin m))) := by
    apply IndexedSteinbergGroup.hom_ext; intro i j hij a
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ψ, IndexedSteinbergGroup.lift_gen]
    have hlin : ∀ f : MonoidAlgebra ℤ (FreeMonoid (Fin m)),
        π (finsuppLiftGroup (fun w : FreeMonoid (Fin m) ↦ Yall hn hij w.toList)
          (fun u v ↦ Yall_commute hn hij hij hij.symm hij u.toList v.toList) f.coeff) =
        IndexedSteinbergGroup.gen hij (e.symm f) := fun f ↦ by
      induction f using MonoidAlgebra.induction_linear with
      | zero =>
        rw [MonoidAlgebra.coeff_zero, finsuppLiftGroup_zero, map_one, map_zero,
          IndexedSteinbergGroup.gen_zero]
      | add _ _ ih₁ ih₂ =>
        rw [MonoidAlgebra.coeff_add, finsuppLiftGroup_add, map_mul, ih₁, ih₂, map_add,
          IndexedSteinbergGroup.gen_mul_gen]
      | single w c =>
        rw [MonoidAlgebra.coeff_single, finsuppLiftGroup_single, map_zpow, hπ_Yall]
        have hhom := (IndexedSteinbergGroup.genAddHom (I := Fin n) (R := FreeAlgebra ℤ (Fin m))
          hij).map_zpow (Multiplicative.ofAdd (mon w.toList)) c
        rw [show IndexedSteinbergGroup.gen hij (mon w.toList) ^ c =
          IndexedSteinbergGroup.gen hij (c • mon w.toList) by
          simpa [IndexedSteinbergGroup.genAddHom_apply] using hhom.symm]
        congr 1; rw [show MonoidAlgebra.single w c = c • MonoidAlgebra.single w (1 : ℤ) by
          rw [MonoidAlgebra.smul_single', mul_one], map_zsmul]
    simpa [X] using hlin (e a)
  have : Finite (FinSteinbergGen n m) := finite_finSteinbergGen n m
  have : Finite (finSteinbergRels n m) := (finite_finSteinbergRels n m).to_subtype
  exact Group.IsFinitelyPresented.equiv
    { toFun := π, invFun := ψ, left_inv := fun x ↦ DFunLike.congr_fun hleft x,
      right_inv := fun x ↦ DFunLike.congr_fun hright x, map_mul' := π.map_mul }

/-! ### Part 3: Krstić–McCool Theorem for Finitely Presented Rings -/

/-- For every finitely presented associative unital ring `R` and every `n ≥ 4`, the unstable
Steinberg group `PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R` is finitely presented. -/
theorem isFinitelyPresented_unstableSteinbergGroup_of_ringIsFinitelyPresented
    (R : Type u) [Ring R] [hR : Ring.IsFinitelyPresented R] {n : ℕ} (hn : 4 ≤ n) :
    Group.IsFinitelyPresented (UnstableSteinbergGroup n R) := by
  obtain ⟨m, φ, T, hsurj, hT, hker⟩ := (Ring.isFinitelyPresented_iff R).mp hR
  have : Group.IsFinitelyPresented (UnstableSteinbergGroup n (FreeAlgebra ℤ (Fin m))) :=
    isFinitelyPresented_unstableSteinbergGroup_freeAlgebra m hn
  exact isFinitelyPresented_unstableSteinbergGroup_of_surjective φ hsurj hT hker (by omega)

end PaperLib.AlgebraicKTheory

end
