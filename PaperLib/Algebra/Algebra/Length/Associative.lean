module

public import PaperLib.Algebra.Algebra.Length.Types

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Algebra.Hom

/-!
# Markova's Classification of Finite-Dimensional Associative Algebras of Length One

This module proves Markova's complete classification theorem
(`Algebra.algLength_eq_one_iff_markova`) for finite-dimensional unital associative algebras $A$ of
length $l(A) = 1$ over an arbitrary field $F$, combining the bilinear-span square-zero radical
theorem, Artin--Wedderburn quotient analysis, nilpotent idempotent lifting, and the five structural
families established in `PaperLib.Algebra.Algebra.Length.Types`.

## Main declarations

- `Algebra.jacobson_sq_eq_bot_of_forall_mul_mem_span`: in any finite-dimensional unital associative
  `F`-algebra `A` satisfying `∀ a b : A, a * b ∈ Submodule.span F {1, a, b}`, the Jacobson radical
  is square-zero (`Ring.jacobson A ^ 2 = ⊥`).
- `Algebra.algLength_eq_one_iff_markova`: a finite-dimensional unital associative `F`-algebra `A`
  over an arbitrary field `F` satisfies `NonAssocAlgebra.algLength F A = 1` if and only if `A`
  satisfies one of `IsLengthOneAssocType1` through `IsLengthOneAssocType5`.
-/

public section

namespace Algebra

section Necessity

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- Helper decomposing `z ∈ Submodule.span F {1, a, b}` into `α • 1 + β • a + γ • b`. -/
private theorem mem_span_one_pair_decomp {E : Type*} [Ring E] [Module F E] {a b z : E}
    (hz : z ∈ Submodule.span F ({1, a, b} : Set E)) :
    ∃ α β γ : F, α • (1 : E) + β • a + γ • b = z := by
  have hle : Submodule.span F ({1, a, b} : Set E) ≤
      Submodule.span F {(1 : E)} ⊔ (Submodule.span F {a} ⊔ Submodule.span F {b}) := by
    rw [Submodule.span_le]
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1)
    · rcases Set.mem_insert_iff.mp hw with rfl | hwb
      · exact Submodule.mem_sup_right
          (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      · rw [Set.mem_singleton_iff.mp hwb]
        exact Submodule.mem_sup_right
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  rcases Submodule.mem_sup.mp (hle hz) with ⟨u, hu, w, hw, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨α, rfl⟩
  rcases Submodule.mem_sup.mp hw with ⟨va, hva, vb, hvb, rfl⟩
  rcases Submodule.mem_span_singleton.mp hva with ⟨β, rfl⟩
  rcases Submodule.mem_span_singleton.mp hvb with ⟨γ, rfl⟩
  exact ⟨α, β, γ, add_assoc (α • (1 : E)) (β • a) (γ • b)⟩

/-- Helper decomposing `z ∈ Submodule.span F {1, a}` into `α • 1 + β • a`. -/
private theorem mem_span_one_single_decomp {E : Type*} [Ring E] [Module F E] {a z : E}
    (hz : z ∈ Submodule.span F ({1, a} : Set E)) :
    ∃ α β : F, α • (1 : E) + β • a = z := by
  have hs : ({1, a} : Set E) = {1, a, a} := by ext w; simp
  rw [hs] at hz
  rcases mem_span_one_pair_decomp hz with ⟨α, β, γ, h⟩
  exact ⟨α, β + γ, by rw [add_smul, ← add_assoc, h]⟩

/-- Step 1 (Jacobson radical is square-zero): in a finite-dimensional unital associative
`F`-algebra `A` satisfying `∀ a b : A, a * b ∈ Submodule.span F {1, a, b}`, we have
`Ring.jacobson A ^ 2 = ⊥`. -/
theorem jacobson_sq_eq_bot_of_forall_mul_mem_span [FiniteDimensional F A]
    (hmul : ∀ a b : A, a * b ∈ Submodule.span F ({1, a, b} : Set A)) :
    Ring.jacobson A ^ 2 = ⊥ := by
  have hArt : IsArtinianRing A := .of_finite F A
  have hJnil : IsNilpotent (Ring.jacobson A) := IsSemiprimaryRing.isNilpotent
  let Jsub : Submodule F A := (Ring.jacobson A).restrictScalars F
  have hsq0 : ∀ x ∈ Ring.jacobson A, x * x = 0 := by
    intro x hx
    rcases subsingleton_or_nontrivial A with hsub | hnt
    · exact Subsingleton.elim _ _
    have hx2 : x * x ∈ Submodule.span F ({1, x} : Set A) := by
      have h := hmul x x
      have hs : ({1, x, x} : Set A) = {1, x} := by ext z; simp
      rwa [hs] at h
    rcases mem_span_one_single_decomp hx2 with ⟨α, β, huv⟩
    have hα0 : α = 0 := by
      by_contra hα
      have hmem : α • (1 : A) ∈ Jsub := by
        have heq : α • (1 : A) = x * x - β • x := by
          calc α • (1 : A) = (α • (1 : A) + β • x) - β • x := by abel
            _ = x * x - β • x := by rw [huv]
        rw [heq]
        exact sub_mem (Ideal.mul_mem_left _ x hx) (Jsub.smul_mem β hx)
      have h1mem : (1 : A) ∈ Jsub := by
        simpa [inv_smul_smul₀ hα] using Jsub.smul_mem α⁻¹ hmem
      exact (Ring.jacobson_lt_top A).ne (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
    rw [hα0, zero_smul, zero_add] at huv
    by_cases hx0 : x = 0
    · simp [hx0]
    · by_cases hβ0 : β = 0
      · rw [hβ0, zero_smul] at huv; exact huv.symm
      · exfalso
        rcases hJnil with ⟨n, hn⟩
        have hn_bot : Ring.jacobson A ^ n = ⊥ := hn
        have hpow : ∀ k : ℕ, x ^ (k + 1) = (β ^ k) • x := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, ih, smul_mul_assoc, ← huv, smul_smul, ← pow_succ]
        have hxn : x ^ (n + 1) = 0 := by
          have hm : x ^ (n + 1) ∈ Ring.jacobson A ^ n := by
            rw [pow_succ]; exact Ideal.mul_mem_right x _ (Ideal.pow_mem_pow hx n)
          rwa [hn_bot, Ideal.mem_bot] at hm
        rw [hpow n] at hxn
        exact hx0 ((smul_eq_zero.mp hxn).resolve_left (pow_ne_zero n hβ0))
  have hmul0 : ∀ x ∈ Ring.jacobson A, ∀ y ∈ Ring.jacobson A, x * y = 0 := by
    intro x hx y hy
    rcases subsingleton_or_nontrivial A with hsub | hnt
    · exact Subsingleton.elim _ _
    rcases mem_span_one_pair_decomp (hmul x y) with ⟨α, β, γ, huw⟩
    have hα0 : α = 0 := by
      by_contra hα
      have hmem : α • (1 : A) ∈ Jsub := by
        have heq : α • (1 : A) = x * y - β • x - γ • y := by
          calc α • (1 : A) = (α • (1 : A) + β • x + γ • y) - β • x - γ • y := by abel
            _ = x * y - β • x - γ • y := by rw [huw]
        rw [heq]
        exact sub_mem (sub_mem (Ideal.mul_mem_left _ x hy)
          (Jsub.smul_mem β hx)) (Jsub.smul_mem γ hy)
      have h1mem : (1 : A) ∈ Jsub := by
        simpa [inv_smul_smul₀ hα] using Jsub.smul_mem α⁻¹ hmem
      exact (Ring.jacobson_lt_top A).ne (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
    rw [hα0, zero_smul, zero_add] at huw
    by_contra hxy0
    have hγ0 : γ = 0 := by
      have hleft : x * (x * y) = 0 := by rw [← mul_assoc, hsq0 x hx, zero_mul]
      rw [← huw, mul_add, mul_smul_comm, hsq0 x hx, smul_zero, zero_add, mul_smul_comm] at hleft
      exact (smul_eq_zero.mp hleft).resolve_right hxy0
    have hβ0 : β = 0 := by
      have hright : (x * y) * y = 0 := by rw [mul_assoc, hsq0 y hy, mul_zero]
      rw [← huw, add_mul, smul_mul_assoc, smul_mul_assoc, hsq0 y hy, smul_zero, add_zero] at hright
      exact (smul_eq_zero.mp hright).resolve_right hxy0
    rw [hβ0, hγ0, zero_smul, zero_smul, add_zero] at huw
    exact hxy0 huw.symm
  rw [Submodule.pow_succ, Submodule.pow_one, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  exact hmul0 x hx y hy

/-- Surjective `F`-algebra homomorphisms preserve `∀ a b, a * b ∈ Submodule.span F {1, a, b}`. -/
private theorem forall_mul_mem_span_of_surjective {B : Type*} [Ring B] [Algebra F B]
    (f : A →ₐ[F] B) (hf : Function.Surjective f)
    (hmul : ∀ a b : A, a * b ∈ Submodule.span F ({1, a, b} : Set A)) :
    ∀ x y : B, x * y ∈ Submodule.span F ({1, x, y} : Set B) := by
  intro x y
  rcases hf x with ⟨a, rfl⟩; rcases hf y with ⟨b, rfl⟩
  rw [← map_mul]
  have hmem : f (a * b) ∈ (Submodule.span F ({1, a, b} : Set A)).map f.toLinearMap :=
    Submodule.mem_map_of_mem (hmul a b)
  rw [Submodule.map_span] at hmem
  have himg : f '' ({1, a, b} : Set A) = ({1, f a, f b} : Set B) := by ext z; simp [map_one]
  rwa [show ⇑f.toLinearMap = ⇑f from rfl, himg] at hmem

/-- Step 2a (Matrix block degree bound): if `Matrix (Fin d) (Fin d) D` over a nontrivial ring `D`
satisfies `∀ x y, x * y ∈ Submodule.span F {1, x, y}`, then `d ≤ 1`. -/
private theorem matrix_deg_le_one_of_forall_mul_mem_span {D : Type*} [Ring D] [Nontrivial D]
    [Algebra F D] {d : ℕ}
    (hmul : ∀ x y : Matrix (Fin d) (Fin d) D,
      x * y ∈ Submodule.span F ({1, x, y} : Set (Matrix (Fin d) (Fin d) D))) :
    d ≤ 1 := by
  by_contra! hd
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by simp [i0, i1]
  let a : Matrix (Fin d) (Fin d) D := Matrix.single i0 i1 1
  let b : Matrix (Fin d) (Fin d) D := Matrix.single i1 i0 1
  have hmem := hmul a b
  rw [show a * b = Matrix.single i0 i0 1 by simp [a, b]] at hmem
  rcases mem_span_one_pair_decomp hmem with ⟨α, β, γ, huw⟩
  have h11 := congrFun (congrFun huw i1) i1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    a, b, Matrix.single_apply, hne01, false_and, and_false,
    ite_false, smul_zero, add_zero] at h11
  have h00 := congrFun (congrFun huw i0) i0
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    a, b, Matrix.single_apply, hne01.symm, true_and, false_and, and_false,
    ite_true, ite_false, smul_zero, add_zero] at h00
  exact one_ne_zero (h00.symm.trans h11)

/-- Step 2b (Division algebra dimension bound): if `D` is a finite-dimensional division algebra
over `F` satisfying `∀ x y : D, x * y ∈ Submodule.span F {1, x, y}`, then
`Module.finrank F D ≤ 2`. -/
private theorem divisionRing_finrank_le_two_of_forall_mul_mem_span {D : Type*} [DivisionRing D]
    [Algebra F D] [FiniteDimensional F D]
    (hmul : ∀ x y : D, x * y ∈ Submodule.span F ({1, x, y} : Set D)) :
    Module.finrank F D ≤ 2 := by
  by_contra! hd3
  have hspan1_ne : Submodule.span F {(1 : D)} ≠ ⊤ := fun htop ↦ by
    have hf := congrArg (fun W : Submodule F D ↦ Module.finrank F W) htop
    rw [finrank_span_singleton (one_ne_zero : (1 : D) ≠ 0), finrank_top] at hf; omega
  have hexa : ∃ a : D, a ∉ Submodule.span F {(1 : D)} := by
    by_contra! hall; exact hspan1_ne (Submodule.eq_top_iff'.mpr hall)
  rcases hexa with ⟨a, ha⟩
  let U₂ : Submodule F D := Submodule.span F {(1 : D)} ⊔ Submodule.span F {a}
  have hdimU₂ : Module.finrank F U₂ = 2 := by
    rw [Submodule.finrank_sup_span_singleton ha, finrank_span_singleton (one_ne_zero : (1 : D) ≠ 0)]
  have hU₂_ne : U₂ ≠ ⊤ := fun htop ↦ by
    have hf := congrArg (fun W : Submodule F D ↦ Module.finrank F W) htop
    rw [hdimU₂, finrank_top] at hf; omega
  have hexb : ∃ b : D, b ∉ U₂ := by
    by_contra! hall; exact hU₂_ne (Submodule.eq_top_iff'.mpr hall)
  rcases hexb with ⟨b, hb⟩
  have hU₂_eq : U₂ = Submodule.span F ({1, a} : Set D) := by
    apply le_antisymm
    · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem]
      exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
    · rw [Submodule.span_le]; intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hza
      · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1)
      · rw [Set.mem_singleton_iff.mp hza]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self a)
  have hmulU₂ : ∀ x ∈ U₂, ∀ y ∈ U₂, x * y ∈ U₂ := by
    intro x hx y hy; rw [hU₂_eq] at hx hy ⊢
    refine Submodule.span_induction₂
      (p := fun u v _ _ ↦ u * v ∈ Submodule.span F ({1, a} : Set D))
      (fun u v hu hv ↦ ?_) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun _ _ _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
      (fun _ _ _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
      (fun r _ _ _ _ hm ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hm)
      (fun r _ _ _ _ hm ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hm) hx hy
    rcases Set.mem_insert_iff.mp hu with rfl | hua <;>
    rcases Set.mem_insert_iff.mp hv with rfl | hva
    · rw [one_mul]; exact Submodule.subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp hva, one_mul]; exact Submodule.subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp hua, mul_one]; exact Submodule.subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp hua, Set.mem_singleton_iff.mp hva]
      have haa := hmul a a
      have hs : ({1, a, a} : Set D) = {1, a} := by ext z; simp
      rwa [hs] at haa
  rcases mem_span_one_pair_decomp (hmul a b) with ⟨α, β, γ, huv⟩
  let z : D := a - γ • 1
  have hzU₂ : z ∈ U₂ :=
    sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self a))
      (Submodule.mem_sup_left (Submodule.smul_mem _ γ (Submodule.mem_span_singleton_self 1)))
  have hz0 : z ≠ 0 := fun h0 ↦
    ha (Submodule.mem_span_singleton.mpr ⟨γ, (sub_eq_zero.mp h0).symm⟩)
  have hzb : z * b ∈ U₂ := by
    have heq : z * b = α • (1 : D) + β • a := by
      calc z * b = a * b - γ • b := by rw [sub_mul, smul_mul_assoc, one_mul]
        _ = α • (1 : D) + β • a := by rw [← huv, add_sub_cancel_right]
    rw [heq]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ α
      (Submodule.mem_span_singleton_self 1)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ β (Submodule.mem_span_singleton_self a)))
  let Lz : U₂ →ₗ[F] U₂ :=
    { toFun := fun x ↦ ⟨z * x.val, hmulU₂ z hzU₂ x.val x.property⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add z x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (mul_smul_comm r z x.val) }
  have hLz_inj : Function.Injective Lz := fun x y hxy ↦
    Subtype.ext (mul_left_cancel₀ hz0 (congrArg Subtype.val hxy))
  rcases (LinearMap.injective_iff_surjective.mp hLz_inj)
    ⟨1, Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1)⟩ with ⟨w, hw⟩
  have hzw : z * w.val = 1 := congrArg Subtype.val hw
  have hw_eq_inv : w.val = z⁻¹ := by
    calc w.val = z⁻¹ * (z * w.val) := by rw [← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
      _ = z⁻¹ := by rw [hzw, mul_one]
  have hwz : w.val * z = 1 := by rw [hw_eq_inv, inv_mul_cancel₀ hz0]
  have hb_eq : b = w.val * (z * b) := by rw [← mul_assoc, hwz, one_mul]
  exact hb (hb_eq ▸ hmulU₂ w.val w.property _ hzb)

/-- Step 2c (Block count bound): if `∀ i : Fin m, D i` satisfies
`∀ x y, x * y ∈ Submodule.span F {1, x, y}`, then `m ≤ 3`; moreover, if `m = 3`, then
`Nat.card F = 2` and `Module.finrank F (D i) = 1` for all `i`. -/
private theorem pi_blocks_bound_of_forall_mul_mem_span {m : ℕ} {D : Fin m → Type*}
    [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)] [∀ i, FiniteDimensional F (D i)]
    (hmul : ∀ x y : (∀ i, D i), x * y ∈ Submodule.span F ({1, x, y} : Set (∀ i, D i))) :
    m ≤ 3 ∧ (m = 3 → Nat.card F = 2 ∧ ∀ i, Module.finrank F (D i) = 1) := by
  have hm3 : m ≤ 3 := by
    by_contra! hm4
    let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
    let i2 : Fin m := ⟨2, by omega⟩; let i3 : Fin m := ⟨3, by omega⟩
    let a : ∀ i, D i := fun i ↦ if i = i0 ∨ i = i1 then 1 else 0
    let b : ∀ i, D i := fun i ↦ if i = i0 ∨ i = i2 then 1 else 0
    rcases mem_span_one_pair_decomp (hmul a b) with ⟨α, β, γ, huw⟩
    have hc3 := congrFun huw i3; have hc1 := congrFun huw i1
    have hc2 := congrFun huw i2; have hc0 := congrFun huw i0
    have h30 : i3 ≠ i0 := by simp [i3, i0]
    have h31 : i3 ≠ i1 := by simp [i3, i1]
    have h32 : i3 ≠ i2 := by simp [i3, i2]
    have h10 : i1 ≠ i0 := by simp [i1, i0]
    have h12 : i1 ≠ i2 := by simp [i1, i2]
    have h20 : i2 ≠ i0 := by simp [i2, i0]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, a, b,
      h30, h31, h32, h10, h12, h20, h12.symm, or_self, or_true, true_or,
      ite_true, ite_false, smul_zero, add_zero, mul_zero, mul_one] at hc3 hc1 hc2 hc0
    have hα0 : α = 0 := (smul_eq_zero.mp hc3).resolve_right one_ne_zero
    rw [hα0, zero_smul, zero_add] at hc1 hc2 hc0
    have hβ0 : β = 0 := (smul_eq_zero.mp hc1).resolve_right one_ne_zero
    have hγ0 : γ = 0 := (smul_eq_zero.mp hc2).resolve_right one_ne_zero
    rw [hβ0, hγ0, zero_smul, add_zero] at hc0
    exact one_ne_zero hc0.symm
  refine ⟨hm3, fun hm_eq ↦ ?_⟩
  subst hm_eq
  have hcard : Nat.card F = 2 := by
    have h01 : ∀ x : F, x = 0 ∨ x = 1 := by
      intro x
      by_contra! hx; rcases hx with ⟨hx0, hx1⟩
      let y : F := 1 - x
      have hy0 : y ≠ 0 := sub_ne_zero.mpr hx1.symm
      let a : ∀ i : Fin 3, D i := fun i ↦ match i with | 0 => algebraMap F _ x | 1 => 1 | 2 => 0
      let b : ∀ i : Fin 3, D i := fun i ↦ match i with | 0 => algebraMap F _ y | 1 => 0 | 2 => 1
      rcases mem_span_one_pair_decomp (hmul a b) with ⟨α, β, γ, huw⟩
      have hc1 := congrFun huw 1; have hc2 := congrFun huw 2; have hc0 := congrFun huw 0
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, a, b,
        smul_zero, add_zero, mul_zero, zero_mul] at hc1 hc2 hc0
      rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one,
        ← map_add, map_eq_zero_iff _ (RingHom.injective _)] at hc1 hc2
      have hβ : β = -α := eq_neg_of_add_eq_zero_right hc1
      have hγ : γ = -α := eq_neg_of_add_eq_zero_right hc2
      rw [hβ, hγ, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_one,
        ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add,
        (RingHom.injective (algebraMap F (D 0))).eq_iff] at hc0
      have hxy0 : x * y = 0 := by
        have hsum_xy : x + y = 1 := by simp [y]
        linear_combination -hc0 - α * hsum_xy
      exact mul_ne_zero hx0 hy0 hxy0
    let eBool : Fin 2 ≃ F :=
      { toFun := fun i ↦ if i = 0 then 0 else 1
        invFun := fun x ↦ by classical exact if x = 0 then 0 else 1
        left_inv := fun i ↦ by classical fin_cases i <;> simp
        right_inv := fun x ↦ by
          classical
          rcases h01 x with rfl | rfl <;> simp }
    simpa using (Nat.card_congr eBool).symm
  refine ⟨hcard, fun i ↦ ?_⟩
  by_contra hdi
  have hpos : 1 ≤ Module.finrank F (D i) := Module.finrank_pos
  have hspan_ne : Submodule.span F {(1 : D i)} ≠ ⊤ := fun htop ↦ by
    have hf := congrArg (fun W : Submodule F (D i) ↦ Module.finrank F W) htop
    rw [finrank_span_singleton (one_ne_zero : (1 : D i) ≠ 0), finrank_top] at hf; omega
  have hexu : ∃ u : D i, u ∉ Submodule.span F {(1 : D i)} := by
    by_contra! hall; exact hspan_ne (Submodule.eq_top_iff'.mpr hall)
  rcases hexu with ⟨u, huNot⟩
  let j : Fin 3 := i + 1; let k : Fin 3 := i + 2
  have hij : j ≠ i := by fin_cases i <;> decide
  have hik : k ≠ i := by fin_cases i <;> decide
  have hjk : j ≠ k := by fin_cases i <;> decide
  let a : ∀ r : Fin 3, D r := fun r ↦ if hr : r = i then hr ▸ u else if r = j then 1 else 0
  let b : ∀ r : Fin 3, D r := fun r ↦ if hr : r = i then hr ▸ (1 - u) else if r = k then 1 else 0
  rcases mem_span_one_pair_decomp (hmul a b) with ⟨α, β, γ, huw⟩
  have hcj := congrFun huw j; have hck := congrFun huw k; have hci := congrFun huw i
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, a, b,
    hij, hik, hjk, hjk.symm, dite_true, dite_false, ite_true, ite_false,
    smul_zero, add_zero, mul_zero, zero_mul] at hcj hck hci
  rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one,
    ← map_add, map_eq_zero_iff _ (RingHom.injective _)] at hcj hck
  have hβ : β = -α := eq_neg_of_add_eq_zero_right hcj
  have hγ : γ = -α := eq_neg_of_add_eq_zero_right hck
  rw [hβ, hγ] at hci
  have hprod0 : u * (1 - u) = 0 := by
    have hcancel : α • (1 : D i) + (-α) • u + (-α) • (1 - u) = 0 := by module
    rw [hcancel] at hci; exact hci.symm
  rcases mul_eq_zero.mp hprod0 with hu0 | hu1
  · exact huNot (hu0 ▸ zero_mem _)
  · have hu_eq1 : u = 1 := (sub_eq_zero.mp hu1).symm
    rw [hu_eq1] at huNot
    exact huNot (Submodule.mem_span_singleton_self 1)

private theorem prod_divisionRings_left_finrank_eq_one {E₁ E₂ : Type*}
    [DivisionRing E₁] [DivisionRing E₂] [Algebra F E₁] [Algebra F E₂] [FiniteDimensional F E₁]
    (hm : ∀ x y : E₁ × E₂, x * y ∈ Submodule.span F ({1, x, y} : Set (E₁ × E₂))) :
    Module.finrank F E₁ = 1 := by
  by_contra hne1
  have hpos : 1 ≤ Module.finrank F E₁ := Module.finrank_pos
  have hspan_ne : Submodule.span F {(1 : E₁)} ≠ ⊤ := fun htop ↦ by
    have hf := congrArg (fun W : Submodule F E₁ ↦ Module.finrank F W) htop
    rw [finrank_span_singleton (one_ne_zero : (1 : E₁) ≠ 0), finrank_top] at hf; omega
  have hexu : ∃ u : E₁, u ∉ Submodule.span F {(1 : E₁)} := by
    by_contra! hall; exact hspan_ne (Submodule.eq_top_iff'.mpr hall)
  rcases hexu with ⟨u, huNot⟩
  let a : E₁ × E₂ := (u, 0); let b : E₁ × E₂ := (1 - u, 1)
  rcases mem_span_one_pair_decomp (hm a b) with ⟨α, β, γ, huw⟩
  have hc2 := congrArg Prod.snd huw; have hc1 := congrArg Prod.fst huw
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_one, Prod.snd_one, a, b, smul_zero, add_zero, zero_mul] at hc2 hc1
  rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one,
    ← map_add, map_eq_zero_iff _ (RingHom.injective _)] at hc2
  rw [eq_neg_of_add_eq_zero_right hc2] at hc1
  have hrhs : α • (1 : E₁) + β • u + (-α) • (1 - u) = (α + β) • u := by module
  rw [hrhs] at hc1
  have hu0 : u ≠ 0 := fun h0 ↦ huNot (h0 ▸ zero_mem _)
  have hcancel : u * ((1 - u) - (α + β) • (1 : E₁)) = 0 := by
    rw [mul_sub, mul_smul_comm, mul_one, ← hc1, sub_self]
  have h1u : 1 - u = (α + β) • (1 : E₁) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hu0)
  have hu_span : u = (1 - (α + β)) • (1 : E₁) := by
    calc u = (1 : F) • (1 : E₁) - (1 - u) := by rw [one_smul]; abel
      _ = (1 - (α + β)) • (1 : E₁) := by rw [h1u, ← sub_smul]
  exact huNot (Submodule.mem_span_singleton.mpr ⟨1 - (α + β), hu_span.symm⟩)

/-- Step 2d (Two blocks force both division rings to have dimension 1): if `D₁ × D₂` satisfies
`∀ x y, x * y ∈ Submodule.span F {1, x, y}`, then `Module.finrank F D₁ = 1` and
`Module.finrank F D₂ = 1`. -/
private theorem prod_two_divisionRings_finrank_eq_one {D₁ D₂ : Type*}
    [DivisionRing D₁] [DivisionRing D₂] [Algebra F D₁] [Algebra F D₂]
    [FiniteDimensional F D₁] [FiniteDimensional F D₂]
    (hmul : ∀ x y : D₁ × D₂, x * y ∈ Submodule.span F ({1, x, y} : Set (D₁ × D₂))) :
    Module.finrank F D₁ = 1 ∧ Module.finrank F D₂ = 1 := by
  let swapHom : D₁ × D₂ →ₐ[F] D₂ × D₁ :=
    { toFun := Prod.swap
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hswap_surj : Function.Surjective swapHom := fun ⟨y, x⟩ ↦ ⟨(x, y), rfl⟩
  exact ⟨prod_divisionRings_left_finrank_eq_one hmul,
    prod_divisionRings_left_finrank_eq_one
      (forall_mul_mem_span_of_surjective swapHom hswap_surj hmul)⟩

/-- Step 3 (Three blocks force `J(A) = ⊥`): if `A ⧸ Ring.jacobson A ≃ₐ[F] F × F × F` and
`∀ a b : A, a * b ∈ Submodule.span F {1, a, b}` with `FiniteDimensional F A`, then
`Ring.jacobson A = ⊥`. -/
private theorem jacobson_eq_bot_of_quotient_prod3 [FiniteDimensional F A]
    (hmul : ∀ a b : A, a * b ∈ Submodule.span F ({1, a, b} : Set A))
    (eQ : (A ⧸ Ring.jacobson A) ≃ₐ[F] F × F × F) :
    Ring.jacobson A = ⊥ := by
  have hJsq := jacobson_sq_eq_bot_of_forall_mul_mem_span hmul
  let π : A →ₐ[F] F × F × F := eQ.toAlgHom.comp (Ideal.Quotient.mkₐ F (Ring.jacobson A))
  have hπ_surj : Function.Surjective π := eQ.surjective.comp Ideal.Quotient.mk_surjective
  have hker_nil : ∀ x ∈ RingHom.ker π.toRingHom, IsNilpotent x := fun x hx ↦ by
    have hxJ : x ∈ Ring.jacobson A :=
      Ideal.Quotient.eq_zero_iff_mem.mp (eQ.injective (hx.trans (map_zero eQ).symm))
    exact ⟨2, by have hm := Ideal.pow_mem_pow hxJ 2; rwa [hJsq, Ideal.mem_bot] at hm⟩
  let ē : Fin 3 → F × F × F := ![((1 : F), 0, 0), (0, 1, 0), (0, 0, 1)]
  have hē : CompleteOrthogonalIdempotents ē := by
    refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
    · fin_cases i <;> rw [IsIdempotentElem] <;> ext <;> simp [ē]
    · fin_cases i <;> fin_cases j <;> simp at hij <;> ext <;> simp [ē]
    · rw [Fin.sum_univ_three]; ext <;> simp [ē]
  rcases CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker π.toRingHom hker_nil hē
    (fun i ↦ hπ_surj (ē i)) with ⟨e, he, hπe⟩
  by_contra hJne
  let Jsub : Submodule F A := (Ring.jacobson A).restrictScalars F
  have hJsub_ne : Jsub ≠ ⊥ := fun h0 ↦ hJne (by
    rw [eq_bot_iff]; intro x hx; exact (Submodule.mem_bot F).mp (h0 ▸ hx))
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hJsub_ne with ⟨j0, hj0J, hj0_ne⟩
  have hex_rs : ∃ r s : Fin 3, e r * j0 * e s ≠ 0 := by
    by_contra! hall
    have hj0_eq : j0 = 0 := by
      have h1sum : e 0 + e 1 + e 2 = 1 := by
        simpa only [Fin.sum_univ_three, add_assoc] using he.complete
      calc j0 = (e 0 + e 1 + e 2) * j0 * (e 0 + e 1 + e 2) := by rw [h1sum, one_mul, mul_one]
        _ = ∑ r : Fin 3, ∑ s : Fin 3, e r * j0 * e s := by
            simp only [Fin.sum_univ_three, add_mul, mul_add]
            abel
        _ = 0 := by simp [hall]
    exact hj0_ne hj0_eq
  rcases hex_rs with ⟨r, s, hrs_ne⟩
  let u := e r * j0 * e s
  have huJ : u ∈ Ring.jacobson A := Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hj0J)
  have hπu : π u = 0 := by
    change eQ (Ideal.Quotient.mk (Ring.jacobson A) u) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr huJ, map_zero]
  have hex_t : ∃ t : Fin 3, t ≠ r ∧ t ≠ s := by
    fin_cases r <;> fin_cases s <;>
      first | exact ⟨0, by decide, by decide⟩
            | exact ⟨1, by decide, by decide⟩
            | exact ⟨2, by decide, by decide⟩
  rcases hex_t with ⟨t, htr, _⟩
  have hprod_u : e r * (e t + u) = u := by
    rw [mul_add, he.ortho htr.symm, zero_add]
    change e r * (e r * j0 * e s) = e r * j0 * e s
    rw [← mul_assoc, ← mul_assoc, (he.idem r).eq]
  have hmem := hmul (e r) (e t + u); rw [hprod_u] at hmem
  rcases mem_span_one_pair_decomp hmem with ⟨α, β, γ, huw⟩
  have hπ_er : π (e r) = ē r := congrFun hπe r
  have hπ_et : π (e t) = ē t := congrFun hπe t
  have hπ_eq := congrArg π huw
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_one, map_add,
    hπ_er, hπ_et, hπu, add_zero] at hπ_eq
  have c0 := congrArg (fun p : F × F × F ↦ p.1) hπ_eq
  have c1 := congrArg (fun p : F × F × F ↦ p.2.1) hπ_eq
  have c2 := congrArg (fun p : F × F × F ↦ p.2.2) hπ_eq
  have hαβγ : α = 0 ∧ β = 0 ∧ γ = 0 := by
    fin_cases r <;> fin_cases t
    · exact absurd rfl htr
    · have h2 : α = 0 := by simpa [ē] using c2
      exact ⟨h2, by simpa [ē, h2] using c0, by simpa [ē, h2] using c1⟩
    · have h1 : α = 0 := by simpa [ē] using c1
      exact ⟨h1, by simpa [ē, h1] using c0, by simpa [ē, h1] using c2⟩
    · have h2 : α = 0 := by simpa [ē] using c2
      exact ⟨h2, by simpa [ē, h2] using c1, by simpa [ē, h2] using c0⟩
    · exact absurd rfl htr
    · have h0 : α = 0 := by simpa [ē] using c0
      exact ⟨h0, by simpa [ē, h0] using c1, by simpa [ē, h0] using c2⟩
    · have h1 : α = 0 := by simpa [ē] using c1
      exact ⟨h1, by simpa [ē, h1] using c2, by simpa [ē, h1] using c0⟩
    · have h0 : α = 0 := by simpa [ē] using c0
      exact ⟨h0, by simpa [ē, h0] using c2, by simpa [ē, h0] using c1⟩
    · exact absurd rfl htr
  rcases hαβγ with ⟨rfl, rfl, rfl⟩
  have hu0 : u = 0 := by simpa using huw.symm
  exact hrs_ne hu0

/-- Step 4 (Two blocks with `J(A) ≠ ⊥` give Type 5): if `A ⧸ Ring.jacobson A ≃ₐ[F] F × F`,
`Ring.jacobson A ≠ ⊥`, and `∀ a b : A, a * b ∈ Submodule.span F {1, a, b}` with
`FiniteDimensional F A`, then `IsLengthOneAssocType5 F A`. -/
private theorem type5_of_quotient_prod2_and_jacobson_ne_bot [FiniteDimensional F A]
    (hmul : ∀ a b : A, a * b ∈ Submodule.span F ({1, a, b} : Set A))
    (eQ : (A ⧸ Ring.jacobson A) ≃ₐ[F] F × F) (hJne : Ring.jacobson A ≠ ⊥) :
    IsLengthOneAssocType5 F A := by
  have hJsq := jacobson_sq_eq_bot_of_forall_mul_mem_span hmul
  let π : A →ₐ[F] F × F := eQ.toAlgHom.comp (Ideal.Quotient.mkₐ F (Ring.jacobson A))
  have hπ_surj : Function.Surjective π := eQ.surjective.comp Ideal.Quotient.mk_surjective
  have hker_eq : ∀ x : A, π x = 0 ↔ x ∈ Ring.jacobson A := fun x ↦ by
    change eQ (Ideal.Quotient.mk (Ring.jacobson A) x) = 0 ↔ x ∈ Ring.jacobson A
    rw [← map_zero eQ, eQ.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hker_nil : ∀ x ∈ RingHom.ker π.toRingHom, IsNilpotent x := fun x hx ↦
    ⟨2, by have hm := Ideal.pow_mem_pow ((hker_eq x).mp hx) 2; rwa [hJsq, Ideal.mem_bot] at hm⟩
  let ē : Fin 2 → F × F := ![((1 : F), 0), (0, 1)]
  have hē : CompleteOrthogonalIdempotents ē := by
    refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
    · fin_cases i <;> rw [IsIdempotentElem] <;> ext <;> simp [ē]
    · fin_cases i <;> fin_cases j <;> simp at hij <;> ext <;> simp [ē]
    · rw [Fin.sum_univ_two]; ext <;> simp [ē]
  rcases CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker π.toRingHom hker_nil hē
    (fun i ↦ hπ_surj (ē i)) with ⟨eFam, heFam, hπe⟩
  let e₀ := eFam 0; let f₀ := eFam 1
  have he₀ : IsIdempotentElem e₀ := heFam.idem 0
  have hf₀ : IsIdempotentElem f₀ := heFam.idem 1
  have hef₀ : e₀ * f₀ = 0 := heFam.ortho (by decide)
  have hfe₀ : f₀ * e₀ = 0 := heFam.ortho (by decide)
  have hsum₀ : e₀ + f₀ = 1 := by simpa [Fin.sum_univ_two, e₀, f₀] using heFam.complete
  have hπe₀ : π e₀ = (1, 0) := congrFun hπe 0
  have hπf₀ : π f₀ = (0, 1) := congrFun hπe 1
  have hdiagJ_zero : ∀ (p q : A), IsIdempotentElem p → p * q = 0 → p + q = 1 →
      π p ≠ 0 → π q ≠ 0 → ∀ u ∈ Ring.jacobson A, p * u * p = 0 := by
    intro p q hp hpq hpq1 hπp0 hπq0 u huJ
    let w := p * u * p
    have hwJ : w ∈ Ring.jacobson A := Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ huJ)
    have hπw : π w = 0 := (hker_eq w).mpr hwJ
    have hsq_pw : (p + w) * (p + w) = p + w + w := by
      have hpw : p * w = w := by
        change p * (p * u * p) = p * u * p; rw [← mul_assoc, ← mul_assoc, hp.eq]
      have hwp : w * p = w := by change (p * u * p) * p = p * u * p; rw [mul_assoc, hp.eq]
      have hww : w * w = 0 := by
        have hm : w ^ 2 ∈ Ring.jacobson A ^ 2 := Ideal.pow_mem_pow hwJ 2
        rwa [hJsq, Ideal.mem_bot, sq] at hm
      calc (p + w) * (p + w) = p * p + p * w + w * p + w * w := by
            simp only [add_mul, mul_add]; abel
        _ = p + w + w := by rw [hp.eq, hpw, hwp, hww, add_zero]
    have hmem2 : (p + w) * (p + w) ∈ Submodule.span F ({1, p + w} : Set A) := by
      have hm := hmul (p + w) (p + w)
      have hs : ({1, p + w, p + w} : Set A) = {1, p + w} := by ext z; simp
      rwa [hs] at hm
    rcases mem_span_one_single_decomp hmem2 with ⟨α, β, hu12⟩
    rw [hsq_pw] at hu12
    have hπ12 := congrArg π hu12
    rw [← hpq1] at hπ12
    simp only [map_add, map_smul, hπw, add_zero] at hπ12
    have hπpq : π p * π q = 0 := by rw [← map_mul, hpq, map_zero]
    have hπqq : π q * π q = π q := by
      have hq : IsIdempotentElem q := eq_sub_of_add_eq' hpq1 ▸ hp.one_sub
      rw [← map_mul, hq.eq]
    have hmul_q := congrArg (· * π q) hπ12
    simp only [add_mul, smul_mul_assoc, hπpq, hπqq, smul_zero, zero_add, add_zero] at hmul_q
    have hα0 : α = 0 := (smul_eq_zero.mp hmul_q).resolve_right hπq0
    rw [hα0, zero_smul, zero_add] at hπ12 hu12
    have hβ1 : β = 1 := by
      have hsub : (β - 1) • π p = 0 := by rw [sub_smul, one_smul, hπ12, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hπp0)
    rw [hβ1, one_smul] at hu12
    calc w = (p + w + w) - (p + w) := by abel
      _ = 0 := by rw [← hu12, sub_self]
  have heJe : ∀ u ∈ Ring.jacobson A, e₀ * u * e₀ = 0 :=
    hdiagJ_zero e₀ f₀ he₀ hef₀ hsum₀
      (by rw [hπe₀]; intro h; exact one_ne_zero (congrArg Prod.fst h))
      (by rw [hπf₀]; intro h; exact one_ne_zero (congrArg Prod.snd h))
  have hfJf : ∀ u ∈ Ring.jacobson A, f₀ * u * f₀ = 0 :=
    hdiagJ_zero f₀ e₀ hf₀ hfe₀ (add_comm f₀ e₀ ▸ hsum₀)
      (by rw [hπf₀]; intro h; exact one_ne_zero (congrArg Prod.snd h))
      (by rw [hπe₀]; intro h; exact one_ne_zero (congrArg Prod.fst h))
  have hspan_e₀ : TauCeti.cornerSubmodule F e₀ e₀ = Submodule.span F {e₀} := by
    apply le_antisymm
    · intro y hy
      have hy' : y ∈ LinearMap.range (LinearMap.mulLeftRight F (e₀, e₀)) :=
        TauCeti.cornerSubmodule_def F e₀ e₀ ▸ hy
      rcases hy' with ⟨x, rfl⟩
      let r := (π x).1
      have hker_m : e₀ * (x - r • e₀) * e₀ ∈ Ring.jacobson A := by
        rw [← hker_eq, map_mul, map_mul, map_sub, map_smul, hπe₀]
        ext <;> simp [r, Algebra.smul_def]
      have hx_sub : e₀ * (x - r • e₀) * e₀ = 0 := by
        have h0 := heJe (e₀ * (x - r • e₀) * e₀) hker_m
        have hid : e₀ * (e₀ * (x - r • e₀) * e₀) * e₀ = e₀ * (x - r • e₀) * e₀ := by
          calc e₀ * (e₀ * (x - r • e₀) * e₀) * e₀
              = (e₀ * e₀) * ((x - r • e₀) * (e₀ * e₀)) := by simp only [mul_assoc]
            _ = e₀ * ((x - r • e₀) * e₀) := by rw [he₀.eq]
            _ = e₀ * (x - r • e₀) * e₀ := (mul_assoc _ _ _).symm
        exact hid ▸ h0
      have heq : e₀ * x * e₀ = r • e₀ := by
        have h1 : e₀ * (x - r • e₀) * e₀ = e₀ * x * e₀ - r • e₀ := by
          rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, he₀.eq, he₀.eq]
        exact sub_eq_zero.mp (h1 ▸ hx_sub)
      change e₀ * x * e₀ ∈ Submodule.span F {e₀}
      rw [heq]; exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self e₀)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (TauCeti.mem_cornerSubmodule_iff F he₀ he₀).mpr (by rw [he₀.eq, he₀.eq])
  have hspan_f₀ : TauCeti.cornerSubmodule F f₀ f₀ = Submodule.span F {f₀} := by
    apply le_antisymm
    · intro y hy
      have hy' : y ∈ LinearMap.range (LinearMap.mulLeftRight F (f₀, f₀)) :=
        TauCeti.cornerSubmodule_def F f₀ f₀ ▸ hy
      rcases hy' with ⟨x, rfl⟩
      let r := (π x).2
      have hker_m : f₀ * (x - r • f₀) * f₀ ∈ Ring.jacobson A := by
        rw [← hker_eq, map_mul, map_mul, map_sub, map_smul, hπf₀]
        ext <;> simp [r, Algebra.smul_def]
      have hx_sub : f₀ * (x - r • f₀) * f₀ = 0 := by
        have h0 := hfJf (f₀ * (x - r • f₀) * f₀) hker_m
        have hid : f₀ * (f₀ * (x - r • f₀) * f₀) * f₀ = f₀ * (x - r • f₀) * f₀ := by
          calc f₀ * (f₀ * (x - r • f₀) * f₀) * f₀
              = (f₀ * f₀) * ((x - r • f₀) * (f₀ * f₀)) := by simp only [mul_assoc]
            _ = f₀ * ((x - r • f₀) * f₀) := by rw [hf₀.eq]
            _ = f₀ * (x - r • f₀) * f₀ := (mul_assoc _ _ _).symm
        exact hid ▸ h0
      have heq : f₀ * x * f₀ = r • f₀ := by
        have h1 : f₀ * (x - r • f₀) * f₀ = f₀ * x * f₀ - r • f₀ := by
          rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hf₀.eq, hf₀.eq]
        exact sub_eq_zero.mp (h1 ▸ hx_sub)
      change f₀ * x * f₀ ∈ Submodule.span F {f₀}
      rw [heq]; exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self f₀)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (TauCeti.mem_cornerSubmodule_iff F hf₀ hf₀).mpr (by rw [hf₀.eq, hf₀.eq])
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hπe₀; exact one_ne_zero (congrArg Prod.fst hπe₀).symm
  have hf₀_ne : f₀ ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hπf₀; exact one_ne_zero (congrArg Prod.snd hπf₀).symm
  have hdee₀ : Module.finrank F (TauCeti.cornerSubmodule F e₀ e₀) = 1 := by
    rw [hspan_e₀, finrank_span_singleton he₀_ne]
  have hdff₀ : Module.finrank F (TauCeti.cornerSubmodule F f₀ f₀) = 1 := by
    rw [hspan_f₀, finrank_span_singleton hf₀_ne]
  have hnot_both : ¬ (TauCeti.cornerSubmodule F e₀ f₀ ≠ ⊥ ∧
      TauCeti.cornerSubmodule F f₀ e₀ ≠ ⊥) := by
    rintro ⟨hne1, hne2⟩
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne1 with ⟨u, huMem, hu0⟩
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne2 with ⟨v, hvMem, hv0⟩
    have heu : e₀ * u = u := TauCeti.mul_eq_self_of_mem_cornerSubmodule he₀ huMem
    have huf : u * f₀ = u := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hf₀ huMem
    have hfv : f₀ * v = v := TauCeti.mul_eq_self_of_mem_cornerSubmodule hf₀ hvMem
    have hve : v * e₀ = v := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right he₀ hvMem
    have hev : e₀ * v = 0 := by rw [← hfv, ← mul_assoc, hef₀, zero_mul]
    have hπu : π u = 0 := by
      have hu_eq : u = e₀ * (u * f₀) := by rw [huf, heu]
      rw [hu_eq, map_mul, map_mul, hπe₀, hπf₀]
      ext <;> simp
    have hπv : π v = 0 := by
      have hv_eq : v = f₀ * (v * e₀) := by rw [hve, hfv]
      rw [hv_eq, map_mul, map_mul, hπf₀, hπe₀]
      ext <;> simp
    have hmem := hmul e₀ (u + v)
    rw [show e₀ * (u + v) = u by rw [mul_add, heu, hev, add_zero]] at hmem
    rcases mem_span_one_pair_decomp hmem with ⟨α, β, γ, huw⟩
    have hπ_eq := congrArg π huw
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_one, map_add,
      hπe₀, hπu, hπv, add_zero, smul_zero, add_zero] at hπ_eq
    have hα0 : α = 0 := by simpa using congrArg Prod.snd hπ_eq
    have hβ0 : β = 0 := by simpa [hα0] using congrArg Prod.fst hπ_eq
    rw [hα0, hβ0, zero_smul, zero_smul, zero_add, zero_add] at huw
    have hfu : f₀ * u = 0 := by rw [← heu, ← mul_assoc, hfe₀, zero_mul]
    have hmul_f := congrArg (f₀ * ·) huw
    rw [mul_smul_comm, mul_add, hfu, hfv, zero_add] at hmul_f
    have hγ0 : γ = 0 := (smul_eq_zero.mp hmul_f).resolve_right hv0
    rw [hγ0, zero_smul] at huw; exact hu0 huw.symm
  have hex_off : TauCeti.cornerSubmodule F e₀ f₀ ≠ ⊥ ∨
      TauCeti.cornerSubmodule F f₀ e₀ ≠ ⊥ := by
    by_contra! hboth0; rcases hboth0 with ⟨h10, h20⟩
    let Jsub : Submodule F A := (Ring.jacobson A).restrictScalars F
    have hJsub_ne : Jsub ≠ ⊥ := fun h0 ↦ hJne (by
      rw [eq_bot_iff]; intro x hx; exact (Submodule.mem_bot F).mp (h0 ▸ hx))
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hJsub_ne with ⟨j, hjJ, hj0⟩
    have hj_eq : j = e₀ * j * e₀ + e₀ * j * f₀ + f₀ * j * e₀ + f₀ * j * f₀ := by
      calc j = (e₀ + f₀) * j * (e₀ + f₀) := by rw [hsum₀, one_mul, mul_one]
        _ = e₀ * j * e₀ + e₀ * j * f₀ + f₀ * j * e₀ + f₀ * j * f₀ := by
          simp only [add_mul, mul_add]; abel
    have h2 : e₀ * j * f₀ = 0 := by
      have hm : e₀ * j * f₀ ∈ (⊥ : Submodule F A) :=
        h10 ▸ TauCeti.mul_mul_mem_cornerSubmodule F e₀ f₀ j
      exact (Submodule.mem_bot F).mp hm
    have h3 : f₀ * j * e₀ = 0 := by
      have hm : f₀ * j * e₀ ∈ (⊥ : Submodule F A) :=
        h20 ▸ TauCeti.mul_mul_mem_cornerSubmodule F f₀ e₀ j
      exact (Submodule.mem_bot F).mp hm
    rw [heJe j hjJ, h2, h3, hfJf j hjJ, add_zero, add_zero, add_zero] at hj_eq
    exact hj0 hj_eq
  rcases hex_off with hef_ne | hfe_ne
  · exact ⟨e₀, f₀, he₀, hf₀, hef₀, hfe₀, hsum₀, hdee₀, hdff₀,
      Classical.byContradiction fun hne ↦ hnot_both ⟨hef_ne, hne⟩, hef_ne⟩
  · exact ⟨f₀, e₀, hf₀, he₀, hfe₀, hef₀, add_comm f₀ e₀ ▸ hsum₀, hdff₀, hdee₀,
      Classical.byContradiction fun hne ↦ hnot_both ⟨hne, hfe_ne⟩, hfe_ne⟩

/-- Step 5 (Single division block of dimension 2 forces `J(A) = ⊥`). -/
private theorem jacobson_eq_bot_of_quotient_divisionRing_dim2 {D : Type*} [DivisionRing D]
    [Algebra F D] [FiniteDimensional F A]
    (hmul : ∀ a b : A, a * b ∈ Submodule.span F ({1, a, b} : Set A))
    (eQ : (A ⧸ Ring.jacobson A) ≃ₐ[F] D) (hdimD : Module.finrank F D = 2) :
    Ring.jacobson A = ⊥ := by
  by_contra hJne
  let Jsub : Submodule F A := (Ring.jacobson A).restrictScalars F
  have hJsub_ne : Jsub ≠ ⊥ := fun h0 ↦ hJne (by
    rw [eq_bot_iff]; intro x hx; exact (Submodule.mem_bot F).mp (h0 ▸ hx))
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hJsub_ne with ⟨j, hjJ, hj0⟩
  have hfdD : FiniteDimensional F D := Module.finite_of_finrank_pos (by omega)
  let π : A →ₐ[F] D := eQ.toAlgHom.comp (Ideal.Quotient.mkₐ F (Ring.jacobson A))
  have hπ_surj : Function.Surjective π := eQ.surjective.comp Ideal.Quotient.mk_surjective
  have hker_eq : ∀ x : A, π x = 0 ↔ x ∈ Ring.jacobson A := fun x ↦ by
    change eQ (Ideal.Quotient.mk (Ring.jacobson A) x) = 0 ↔ x ∈ Ring.jacobson A
    rw [← map_zero eQ, eQ.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hspan_ne : Submodule.span F {(1 : D)} ≠ ⊤ := fun htop ↦ by
    have hf := congrArg (fun W : Submodule F D ↦ Module.finrank F W) htop
    rw [finrank_span_singleton (one_ne_zero : (1 : D) ≠ 0), finrank_top, hdimD] at hf; omega
  have hexu : ∃ d : D, d ∉ Submodule.span F {(1 : D)} := by
    by_contra! hall; exact hspan_ne (Submodule.eq_top_iff'.mpr hall)
  rcases hexu with ⟨d, hdNot⟩
  rcases hπ_surj d with ⟨u, hπu⟩
  have hunit : ∀ r : F, IsUnit (u - r • (1 : A)) := by
    intro r
    let z := u - r • (1 : A)
    have hπz : π z ≠ 0 := fun h0 ↦ by
      rw [map_sub, map_smul, map_one, hπu] at h0
      exact hdNot (Submodule.mem_span_singleton.mpr ⟨r, (sub_eq_zero.mp h0).symm⟩)
    have hunitQ : IsUnit (Ideal.Quotient.mk (Ring.jacobson A) z) := by
      have hu_π : IsUnit (π z) := IsUnit.mk0 (π z) hπz
      have hu_img : IsUnit (eQ.symm (π z)) := hu_π.map eQ.symm.toRingHom
      have heq_mk : eQ.symm (π z) = Ideal.Quotient.mk (Ring.jacobson A) z :=
        eQ.symm_apply_apply (Ideal.Quotient.mk (Ring.jacobson A) z)
      rwa [heq_mk] at hu_img
    rcases hunitQ with ⟨qUnit, hq⟩
    rcases Ideal.Quotient.mk_surjective (↑qUnit⁻¹ : A ⧸ Ring.jacobson A) with ⟨v, hv⟩
    have hvz : v * z - 1 ∈ Ring.jacobson A := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hv, ← hq,
        Units.inv_mul, sub_self]
    rw [← Ideal.jacobson_bot] at hvz
    rcases Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson (v * z) hvz with ⟨s, hs⟩
    rw [Ideal.mem_bot, sub_eq_zero] at hs
    have hleft_inv : (s * v) * z = 1 := by rw [mul_assoc, hs]
    have hLz_inj : Function.Injective (LinearMap.mulLeft F z) := fun x y hxy ↦ by
      change z * x = z * y at hxy
      calc x = ((s * v) * z) * x := by rw [hleft_inv, one_mul]
        _ = (s * v) * (z * y) := by rw [mul_assoc, hxy]
        _ = y := by rw [← mul_assoc, hleft_inv, one_mul]
    rcases (LinearMap.injective_iff_surjective.mp hLz_inj) 1 with ⟨w, hw⟩
    have hzw : z * w = 1 := hw
    have hw_eq : w = s * v := by
      calc w = ((s * v) * z) * w := by rw [hleft_inv, one_mul]
        _ = (s * v) * (z * w) := by rw [mul_assoc]
        _ = s * v := by rw [hzw, mul_one]
    have hwz : w * z = 1 := hw_eq ▸ hleft_inv
    exact ⟨⟨z, w, hzw, hwz⟩, rfl⟩
  rcases mem_span_one_pair_decomp (hmul u j) with ⟨α, β, γ, huw⟩
  have hπ_eq := congrArg π huw
  rw [map_add, map_add, map_mul, map_smul, map_smul, map_smul, map_one,
    hπu, (hker_eq j).mpr hjJ, smul_zero, add_zero, mul_zero] at hπ_eq
  have hβ0 : β = 0 := by
    by_contra hβ
    have h1 : β • d = (-α) • (1 : D) := by
      calc β • d = (α • (1 : D) + β • d) - α • 1 := by abel
        _ = 0 - α • (1 : D) := by rw [hπ_eq]
        _ = (-α) • (1 : D) := by module
    have hd_eq : d = (-(β⁻¹ * α)) • (1 : D) := by
      calc d = β⁻¹ • (β • d) := (inv_smul_smul₀ hβ d).symm
        _ = β⁻¹ • ((-α) • (1 : D)) := by rw [h1]
        _ = (-(β⁻¹ * α)) • (1 : D) := by rw [smul_smul]; congr 1; ring
    exact hdNot (Submodule.mem_span_singleton.mpr ⟨-(β⁻¹ * α), hd_eq.symm⟩)
  rw [hβ0, zero_smul, add_zero] at hπ_eq
  have hα0 : α = 0 := (smul_eq_zero.mp hπ_eq).resolve_right one_ne_zero
  rw [hα0, hβ0, zero_smul, zero_smul, zero_add, zero_add] at huw
  have hprod0 : (u - γ • (1 : A)) * j = 0 := by
    rw [sub_mul, smul_mul_assoc, one_mul, ← huw, sub_self]
  rcases hunit γ with ⟨uUnit, huUnit⟩
  rw [← huUnit] at hprod0
  exact hj0 (by calc j = (↑uUnit⁻¹ * ↑uUnit) * j := by rw [Units.inv_mul, one_mul]
    _ = ↑uUnit⁻¹ * (↑uUnit * j) := by rw [mul_assoc]
    _ = 0 := by rw [hprod0, mul_zero])

/-- `1 × 1` matrix algebra equivalence `Matrix (Fin d) (Fin d) D ≃ₐ[F] D` when `d = 1`. -/
private def matrixFinOneAlgEquiv {D : Type*} [Semiring D] [Algebra F D] {d : ℕ} (hd : d = 1) :
    Matrix (Fin d) (Fin d) D ≃ₐ[F] D where
  toFun M := M ⟨0, by omega⟩ ⟨0, by omega⟩
  invFun x _ _ := x
  left_inv M := by
    ext i j
    rw [show i = ⟨0, by omega⟩ by ext; omega, show j = ⟨0, by omega⟩ by ext; omega]
  right_inv _ := rfl
  map_mul' M N := by subst hd; simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Markova's classification theorem**: a finite-dimensional unital associative `F`-algebra `A`
over an arbitrary field `F` has `NonAssocAlgebra.algLength F A = 1` if and only if `A` satisfies
one of `IsLengthOneAssocType1` through `IsLengthOneAssocType5`. -/
theorem algLength_eq_one_iff_markova [FiniteDimensional F A] :
    NonAssocAlgebra.algLength F A = 1 ↔
      IsLengthOneAssocType1 F A ∨
      IsLengthOneAssocType2 F A ∨
      IsLengthOneAssocType3 F A ∨
      IsLengthOneAssocType4 F A ∨
      IsLengthOneAssocType5 F A := by
  refine ⟨fun hlen ↦ ?_, fun h ↦ ?_⟩
  · rcases NonAssocAlgebra.algLength_eq_one_iff_forall_mul_mem_span.mp hlen with ⟨hdimA, hmul⟩
    have hntA : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by omega)
    have hArt : IsArtinianRing A := .of_finite F A
    have hSS : IsSemisimpleRing (A ⧸ Ring.jacobson A) := IsSemiprimaryRing.isSemisimpleRing
    have hJsq : Ring.jacobson A ^ 2 = ⊥ := jacobson_sq_eq_bot_of_forall_mul_mem_span hmul
    have hntQ : Nontrivial (A ⧸ Ring.jacobson A) :=
      Ideal.Quotient.nontrivial_iff.mpr (Ring.jacobson_lt_top A).ne
    rcases IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F
      (A ⧸ Ring.jacobson A) with ⟨m, D, d, hDiv, hAlg, hModFin, hdNeZero, ⟨eAW⟩⟩
    have hmulQ : ∀ x y : A ⧸ Ring.jacobson A,
        x * y ∈ Submodule.span F ({1, x, y} : Set (A ⧸ Ring.jacobson A)) :=
      forall_mul_mem_span_of_surjective (Ideal.Quotient.mkₐ F (Ring.jacobson A))
        Ideal.Quotient.mk_surjective hmul
    have hmulAW := forall_mul_mem_span_of_surjective eAW.toAlgHom eAW.surjective hmulQ
    have hd1 : ∀ i : Fin m, d i = 1 := fun i ↦ by
      have hpos : 0 < d i := Nat.pos_of_ne_zero (hdNeZero i).out
      have hle1 := matrix_deg_le_one_of_forall_mul_mem_span (forall_mul_mem_span_of_surjective
        (Pi.evalAlgHom F (fun j : Fin m ↦ Matrix (Fin (d j)) (Fin (d j)) (D j)) i)
        (Function.surjective_eval i) hmulAW)
      omega
    let ePi : (A ⧸ Ring.jacobson A) ≃ₐ[F] ∀ i : Fin m, D i :=
      eAW.trans (AlgEquiv.piCongrRight fun i ↦ matrixFinOneAlgEquiv (hd1 i))
    have hmulPi := forall_mul_mem_span_of_surjective ePi.toAlgHom ePi.surjective hmulQ
    rcases pi_blocks_bound_of_forall_mul_mem_span hmulPi with ⟨hm_le3, hm3_info⟩
    have hm_pos : 1 ≤ m := by
      by_contra! hm0; have hm_eq0 : m = 0 := by omega
      subst hm_eq0; exact not_subsingleton _ ePi.toEquiv.subsingleton
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · let eD0 : (∀ i : Fin 1, D i) ≃ₐ[F] D 0 :=
        { toFun := fun f ↦ f 0
          invFun := fun x i ↦ match i with | 0 => x
          left_inv := fun f ↦ by ext j; fin_cases j; rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let eQD : (A ⧸ Ring.jacobson A) ≃ₐ[F] D 0 := ePi.trans eD0
      have hd_le2 : Module.finrank F (D 0) ≤ 2 :=
        divisionRing_finrank_le_two_of_forall_mul_mem_span
          (forall_mul_mem_span_of_surjective eQD.toAlgHom eQD.surjective hmulQ)
      have hd_pos : 1 ≤ Module.finrank F (D 0) := Module.finrank_pos
      by_cases hJ : Ring.jacobson A = ⊥
      · let eAD : A ≃ₐ[F] D 0 :=
          (AlgEquiv.quotientBot F A).symm.trans ((Ideal.quotientEquivAlgOfEq F hJ.symm).trans eQD)
        have hdim2 : Module.finrank F A = 2 := by
          have heq := LinearEquiv.finrank_eq eAD.toLinearEquiv; omega
        refine Or.inr (Or.inl ⟨hdim2, fun x hx ↦ ?_⟩)
        have hxD : eAD x ≠ 0 := fun h0 ↦ hx (eAD.injective (h0.trans (map_zero eAD).symm))
        simpa using (IsUnit.mk0 (eAD x) hxD).map eAD.symm.toRingHom
      · have hd_eq1 : Module.finrank F (D 0) = 1 := by
          by_contra hne1
          exact hJ (jacobson_eq_bot_of_quotient_divisionRing_dim2 hmul eQD (by omega))
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨(LinearEquiv.finrank_eq eQD.toLinearEquiv).trans hd_eq1, hJ, hJsq⟩)))
    · let eProd : (∀ i : Fin 2, D i) ≃ₐ[F] D 0 × D 1 :=
        { toFun := fun f ↦ (f 0, f 1)
          invFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2
          left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl, map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let eQP : (A ⧸ Ring.jacobson A) ≃ₐ[F] D 0 × D 1 := ePi.trans eProd
      rcases prod_two_divisionRings_finrank_eq_one
        (forall_mul_mem_span_of_surjective eQP.toAlgHom eQP.surjective hmulQ) with ⟨hd0, hd1_eq⟩
      let eQFF : (A ⧸ Ring.jacobson A) ≃ₐ[F] F × F :=
        eQP.trans (AlgEquiv.prodCongr
          ((Algebra.ofId F (D 0)).algEquivOfFinrankEq
            ((Module.finrank_self F).trans hd0.symm)).symm
          ((Algebra.ofId F (D 1)).algEquivOfFinrankEq
            ((Module.finrank_self F).trans hd1_eq.symm)).symm)
      by_cases hJ : Ring.jacobson A = ⊥
      · exact Or.inl ⟨(AlgEquiv.quotientBot F A).symm.trans
          ((Ideal.quotientEquivAlgOfEq F hJ.symm).trans eQFF)⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (type5_of_quotient_prod2_and_jacobson_ne_bot hmul eQFF hJ))))
    · rcases hm3_info rfl with ⟨hcard2, hd_all1⟩
      let eProd3 : (∀ i : Fin 3, D i) ≃ₐ[F] D 0 × D 1 × D 2 :=
        { toFun := fun f ↦ (f 0, f 1, f 2)
          invFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
          left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl, map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let eQ3 : (A ⧸ Ring.jacobson A) ≃ₐ[F] F × F × F :=
        (ePi.trans eProd3).trans (AlgEquiv.prodCongr
          ((Algebra.ofId F (D 0)).algEquivOfFinrankEq
            ((Module.finrank_self F).trans (hd_all1 0).symm)).symm
          (AlgEquiv.prodCongr
            ((Algebra.ofId F (D 1)).algEquivOfFinrankEq
              ((Module.finrank_self F).trans (hd_all1 1).symm)).symm
            ((Algebra.ofId F (D 2)).algEquivOfFinrankEq
              ((Module.finrank_self F).trans (hd_all1 2).symm)).symm))
      have hJ : Ring.jacobson A = ⊥ := jacobson_eq_bot_of_quotient_prod3 hmul eQ3
      exact Or.inr (Or.inr (Or.inl ⟨hcard2,
        ⟨(AlgEquiv.quotientBot F A).symm.trans
          ((Ideal.quotientEquivAlgOfEq F hJ.symm).trans eQ3)⟩⟩))
  · rcases h with h1 | h2 | h3 | h4 | h5
    · exact algLength_eq_one_of_type1 h1
    · exact algLength_eq_one_of_type2 h2
    · exact algLength_eq_one_of_type3 h3
    · exact algLength_eq_one_of_type4 h4
    · exact algLength_eq_one_of_type5 h5

end Necessity

end Algebra
