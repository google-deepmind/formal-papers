/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.SpectralRank
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace

import PaperLib.RingTheory.TwoSidedIdeal.Prime
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Generalized Trace Functional on the Socle of a Semisimple Banach Algebra

This module constructs the Aupetit–Mouton generalized trace functional `BanachAlgebra.socleTrace`
on the socle `TauCeti.socle A A` of a Jacobson-semisimple unital complex Banach algebra `A`:

1. **Construction and minimal-idempotent evaluation**: minimal idempotents partition into
   equivalence classes under `p A q ≠ {0}`; summing finite-rank traces of left multiplication on
   one representative minimal left ideal per class defines `socleTrace : A → ℂ`, giving
   `socleTrace a = c` when `a * p = a` and `p * a * p = c • p`, and `socleTrace p = 1`.
2. **Linearity, cyclicity, and spectral formulas**: on `TauCeti.socle A A`, `socleTrace` is
   `ℂ`-linear, cyclic, recovers the nonzero spectral value on rank-one elements, and equals the
   sum of nonzero spectral values when `1 ∈ maximalRankSet a`.
3. **Continuity and non-degeneracy**: for fixed `b ∈ TauCeti.socle A A`, `u ↦ socleTrace (u * b)`
   is bounded, and vanishing of `socleTrace (x * a)` on `TauCeti.socle A A` forces `x * a = 0` on
   the socle (hence `x = 0` when `x ∈ TauCeti.socle A A` or the socle is essential).
4. **Concrete witnesses**: `socleTrace` is the identity on `ℂ` and `Matrix.trace` on `M₂(ℂ)`.

## Main declarations

* `BanachAlgebra.equivalence_minimalIdempotent_mul_ne_zero`, `BanachAlgebra.socleTrace`,
  `BanachAlgebra.socleTrace_zero`, `BanachAlgebra.socleTrace_of_mul_right_isMinimalIdempotent`,
  `BanachAlgebra.socleTrace_isMinimalIdempotent`.
* `BanachAlgebra.socleTrace_add`, `BanachAlgebra.socleTrace_smul`,
  `BanachAlgebra.socleTrace_neg`, `BanachAlgebra.socleTrace_sub`,
  `BanachAlgebra.socleTrace_sum`, `BanachAlgebra.socleTraceLinearMap`,
  `BanachAlgebra.socleTraceLinearMap_apply`, `BanachAlgebra.socleTrace_mul_comm`.
* `BanachAlgebra.socleTrace_eq_zero_of_spectralRank_eq_one`,
  `BanachAlgebra.socleTrace_eq_of_spectralRank_eq_one`,
  `BanachAlgebra.finite_spectrum_sdiff_zero_of_mem_socle`,
  `BanachAlgebra.socleTrace_sum_smul_isMinimalIdempotent`,
  `BanachAlgebra.socleTrace_eq_sum_of_mem_maximalRankSet`.
* `BanachAlgebra.norm_socleTrace_mul_le_of_mul_right_isMinimalIdempotent`,
  `BanachAlgebra.exists_bound_socleTrace_mul_right`, `BanachAlgebra.socleTraceMulRightCLM`,
  `BanachAlgebra.socleTraceMulRightCLM_apply`, `BanachAlgebra.continuous_socleTrace_mul_right`,
  `BanachAlgebra.continuous_socleTrace_mul_left`.
* `BanachAlgebra.forall_mul_eq_zero_of_forall_socleTrace_mul_eq_zero`,
  `BanachAlgebra.eq_zero_of_mem_socle_of_forall_socleTrace_mul_eq_zero`,
  `BanachAlgebra.eq_zero_of_isEssential_socle_of_forall_socleTrace_mul_eq_zero`.
* `BanachAlgebra.socleTrace_complex`, `BanachAlgebra.socleTrace_matrix_fin_two`.

## References

* Francois Schulz, *Banach algebra mappings preserving the invertibility of linear pencils*,
  arXiv:2402.03950 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BanachAlgebra

/-! ## Section 1: Finite-rank endomorphism trace helpers -/

section FinRankTrace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private noncomputable def finRankTrace (T : V →ₗ[ℂ] V) : ℂ :=
  LinearMap.trace ℂ (LinearMap.range T) (T.restrict fun _ _ ↦ LinearMap.mem_range_self T _)

private lemma finRankTrace_zero : finRankTrace (0 : V →ₗ[ℂ] V) = 0 := by
  rw [finRankTrace]
  convert map_zero (LinearMap.trace ℂ (LinearMap.range (0 : V →ₗ[ℂ] V)))
  ext x; rfl

private lemma trace_restrict_eq_finRankTrace {U : Submodule ℂ V} [FiniteDimensional ℂ U]
    (T : V →ₗ[ℂ] V) (hU : LinearMap.range T ≤ U) :
    LinearMap.trace ℂ U (T.restrict fun x _ ↦ hU (LinearMap.mem_range_self T x)) =
      finRankTrace T := by
  let W := LinearMap.range T
  let f : W →ₗ[ℂ] U := Submodule.inclusion hU
  let g : U →ₗ[ℂ] W := (T.codRestrict W (LinearMap.mem_range_self T)).comp U.subtype
  have _ : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective f (Submodule.inclusion_injective hU)
  have hfg : f ∘ₗ g = T.restrict fun x _ ↦ hU (LinearMap.mem_range_self T x) := by ext x; rfl
  have hgf : g ∘ₗ f = T.restrict fun _ _ ↦ LinearMap.mem_range_self T _ := by ext x; rfl
  rw [← hfg, ← LinearMap.trace_comp_comm' f g, hgf]; rfl

private lemma finRankTrace_add {S T : V →ₗ[ℂ] V} [FiniteDimensional ℂ (LinearMap.range S)]
    [FiniteDimensional ℂ (LinearMap.range T)] :
    finRankTrace (S + T) = finRankTrace S + finRankTrace T := by
  let U : Submodule ℂ V := LinearMap.range S ⊔ LinearMap.range T
  have hS : LinearMap.range S ≤ U := le_sup_left
  have hT : LinearMap.range T ≤ U := le_sup_right
  have hST : LinearMap.range (S + T) ≤ U := fun _ ⟨x, hx⟩ ↦
    hx ▸ U.add_mem (hS (LinearMap.mem_range_self S x)) (hT (LinearMap.mem_range_self T x))
  rw [← trace_restrict_eq_finRankTrace (S + T) hST, ← trace_restrict_eq_finRankTrace S hS,
    ← trace_restrict_eq_finRankTrace T hT, ← map_add]
  exact congrArg (LinearMap.trace ℂ U) (by ext x; rfl)

private lemma finRankTrace_smul (c : ℂ) {T : V →ₗ[ℂ] V}
    [FiniteDimensional ℂ (LinearMap.range T)] :
    finRankTrace (c • T) = c * finRankTrace T := by
  have hcT : LinearMap.range (c • T) ≤ LinearMap.range T := fun _ ⟨x, hx⟩ ↦
    hx ▸ (LinearMap.range T).smul_mem c (LinearMap.mem_range_self T x)
  rw [← trace_restrict_eq_finRankTrace (c • T) hcT, finRankTrace, ← smul_eq_mul, ← map_smul]
  exact congrArg (LinearMap.trace ℂ (LinearMap.range T)) (by ext x; rfl)

private lemma finRankTrace_comp_comm (S T : V →ₗ[ℂ] V)
    [FiniteDimensional ℂ (LinearMap.range T)] :
    finRankTrace (S ∘ₗ T) = finRankTrace (T ∘ₗ S) := by
  let W := LinearMap.range T
  let R := LinearMap.range (S ∘ₗ T)
  let f : W →ₗ[ℂ] R :=
    { toFun := fun w ↦ ⟨S w.val, by obtain ⟨x, hx⟩ := w.property; exact ⟨x, by simp [hx]⟩⟩
      map_add' := fun u v ↦ Subtype.ext (map_add S u.val v.val)
      map_smul' := fun c u ↦ Subtype.ext (map_smul S c u.val) }
  have _ : FiniteDimensional ℂ R := FiniteDimensional.of_surjective f fun ⟨_, ⟨x, hx⟩⟩ ↦
    ⟨⟨T x, LinearMap.mem_range_self T x⟩, Subtype.ext hx⟩
  let g : R →ₗ[ℂ] W := (T.codRestrict W (LinearMap.mem_range_self T)).comp R.subtype
  have hTS : LinearMap.range (T ∘ₗ S) ≤ W := fun _ ⟨x, hx⟩ ↦ hx ▸ LinearMap.mem_range_self T (S x)
  have hfg : f ∘ₗ g = (S ∘ₗ T).restrict fun _ _ ↦ LinearMap.mem_range_self (S ∘ₗ T) _ := by
    ext x; rfl
  have hgf : g ∘ₗ f = (T ∘ₗ S).restrict fun x _ ↦ hTS (LinearMap.mem_range_self (T ∘ₗ S) x) := by
    ext x; rfl
  rw [← trace_restrict_eq_finRankTrace (T ∘ₗ S) hTS, ← hgf, LinearMap.trace_comp_comm' f g, hfg]
  rfl

private lemma finRankTrace_of_range_le_span_singleton {T : V →ₗ[ℂ] V} {w₀ : V} (hw₀ : w₀ ≠ 0)
    (hrange : LinearMap.range T ≤ Submodule.span ℂ {w₀}) {c : ℂ} (hTw₀ : T w₀ = c • w₀) :
    finRankTrace T = c := by
  let U := Submodule.span ℂ ({w₀} : Set V)
  have _ : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton w₀)
  have hres : T.restrict (fun x _ ↦ hrange (LinearMap.mem_range_self T x)) =
      c • (LinearMap.id : U →ₗ[ℂ] U) := by
    ext ⟨x, hx⟩
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change T (α • w₀) = c • (α • w₀); rw [map_smul, hTw₀, smul_comm]
  rw [← trace_restrict_eq_finRankTrace T hrange, hres, map_smul, LinearMap.trace_id,
    finrank_span_singleton hw₀, Nat.cast_one, smul_eq_mul, mul_one]

end FinRankTrace

/-! ## Section 2: Minimal-idempotent classes and definition of `socleTrace` -/

section Definition

variable {A : Type*} [Ring A] [Algebra ℂ A]

omit [Algebra ℂ A] in
private lemma exists_mul_mul_ne_zero_of_jacobson_eq_bot (hJ : Ring.jacobson A = ⊥) {x : A}
    (hx : x ≠ 0) : ∃ w : A, x * w * x ≠ 0 := by
  by_contra hall; push Not at hall
  exact hx ((isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp
    (isSemiprimeRing_of_jacobson_eq_bot hJ)) x hall)

/-- In a Jacobson-semisimple unital `ℂ`-algebra `A`, the relation `∃ z : A, p * z * q ≠ 0` on
minimal idempotents is an equivalence relation. -/
theorem equivalence_minimalIdempotent_mul_ne_zero (hJ : Ring.jacobson A = ⊥) :
    Equivalence (fun p q : {p : A // IsMinimalIdempotent p} ↦
      ∃ z : A, p.val * z * q.val ≠ 0) where
  refl p := ⟨p.val, by rw [p.property.1, p.property.1]; exact p.property.2.1⟩
  symm {p q} := fun ⟨z, hz⟩ ↦ by
    obtain ⟨w, hw⟩ := exists_mul_mul_ne_zero_of_jacobson_eq_bot hJ hz
    exact ⟨w, fun h0 ↦ hw (by
      calc (p.val * z * q.val) * w * (p.val * z * q.val)
          = (p.val * z) * (q.val * w * p.val) * (z * q.val) := by simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul])⟩
  trans {p q r} := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ by
    obtain ⟨w, hw⟩ := exists_mul_mul_ne_zero_of_jacobson_eq_bot hJ hz₁
    have hq_ne : q.val * (w * p.val * z₁) * q.val ≠ 0 := fun h0 ↦ hw (by
      calc (p.val * z₁ * q.val) * w * (p.val * z₁ * q.val)
          = p.val * z₁ * (q.val * (w * p.val * z₁) * q.val) := by simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero])
    obtain ⟨c, hc⟩ := q.property.2.2 (w * p.val * z₁)
    have hc0 : c ≠ 0 := fun h ↦ hq_ne (by rw [hc, h, zero_smul])
    refine ⟨z₁ * q.val * z₂, fun h0 ↦ hz₂ ?_⟩
    have hmul : q.val * w * (p.val * (z₁ * q.val * z₂) * r.val) = c • (q.val * z₂ * r.val) := by
      calc q.val * w * (p.val * (z₁ * q.val * z₂) * r.val)
          = (q.val * w * p.val * z₁) * (q.val * q.val) * (z₂ * r.val) := by
              rw [q.property.1]; simp only [mul_assoc]
        _ = (q.val * (w * p.val * z₁) * q.val) * (q.val * z₂ * r.val) := by simp only [mul_assoc]
        _ = c • (q.val * z₂ * r.val) := by
              rw [hc, smul_mul_assoc, ← mul_assoc, ← mul_assoc, q.property.1]
    rw [h0, mul_zero] at hmul
    exact (smul_eq_zero.mp hmul.symm).resolve_left hc0

private def minIdemSetoid (hJ : Ring.jacobson A = ⊥) :
    Setoid {p : A // IsMinimalIdempotent p} :=
  ⟨fun p q ↦ ∃ z : A, p.val * z * q.val ≠ 0, equivalence_minimalIdempotent_mul_ne_zero hJ⟩

private abbrev MinIdemClass (hJ : Ring.jacobson A = ⊥) := Quotient (minIdemSetoid hJ)

private noncomputable def classSpace (hJ : Ring.jacobson A = ⊥) (c : MinIdemClass hJ) :
    Submodule ℂ A :=
  (Ideal.span {(@Quotient.out _ (minIdemSetoid hJ) c).val} : Ideal A).restrictScalars ℂ

private noncomputable def leftMulOnClass (hJ : Ring.jacobson A = ⊥) (c : MinIdemClass hJ) :
    A →ₐ[ℂ] Module.End ℂ (classSpace hJ c) where
  toFun a :=
    { toFun := fun x ↦ ⟨a * x.val, Ideal.mul_mem_left _ a x.property⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add a x.val y.val)
      map_smul' := fun α x ↦ Subtype.ext (mul_smul_comm α a x.val) }
  map_one' := by ext x; exact one_mul x.val
  map_mul' a b := by ext x; exact mul_assoc a b x.val
  map_zero' := by ext x; exact zero_mul x.val
  map_add' a b := by ext x; exact add_mul a b x.val
  commutes' α := by ext x; exact (Algebra.smul_def α x.val).symm

private lemma leftMulOnClass_eq_zero_of_ne (hJ : Ring.jacobson A = ⊥) {q a : A}
    (hq : IsMinimalIdempotent q) (hap : a * q = a) {c : MinIdemClass hJ}
    (hc : c ≠ @Quotient.mk _ (minIdemSetoid hJ) ⟨q, hq⟩) : leftMulOnClass hJ c a = 0 := by
  have hrel : ∀ z : A, q * z * (@Quotient.out _ (minIdemSetoid hJ) c).val = 0 := fun z ↦ by
    by_contra hz; apply hc
    rw [← @Quotient.out_eq _ (minIdemSetoid hJ) c]
    exact (@Quotient.sound _ (minIdemSetoid hJ) _ _ ⟨z, hz⟩).symm
  ext ⟨x, hx⟩; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  change a * (r * (@Quotient.out _ (minIdemSetoid hJ) c).val) = 0
  calc a * (r * (@Quotient.out _ (minIdemSetoid hJ) c).val)
      = (a * q) * (r * (@Quotient.out _ (minIdemSetoid hJ) c).val) := by rw [hap]
    _ = a * (q * r * (@Quotient.out _ (minIdemSetoid hJ) c).val) := by simp only [mul_assoc]
    _ = 0 := by rw [hrel r, mul_zero]

private lemma exists_span_and_finRankTrace_on_class (hJ : Ring.jacobson A = ⊥) {q a : A}
    (hq : IsMinimalIdempotent q) (hap : a * q = a) {lam : ℂ} (hlam : q * a * q = lam • q) :
    let c₀ : MinIdemClass hJ := @Quotient.mk _ (minIdemSetoid hJ) ⟨q, hq⟩
    FiniteDimensional ℂ (LinearMap.range (leftMulOnClass hJ c₀ a)) ∧
      finRankTrace (leftMulOnClass hJ c₀ a) = lam := by
  intro c₀
  set pSub := @Quotient.out _ (minIdemSetoid hJ) c₀
  obtain ⟨z₀, hz₀⟩ : ∃ z : A, q * z * pSub.val ≠ 0 :=
    @Quotient.exact _ (minIdemSetoid hJ) ⟨q, hq⟩ pSub
      (@Quotient.out_eq _ (minIdemSetoid hJ) c₀).symm
  obtain ⟨w, hw⟩ := exists_mul_mul_ne_zero_of_jacobson_eq_bot hJ hz₀
  have hp_ne : pSub.val * (w * q * z₀) * pSub.val ≠ 0 := fun h0 ↦ hw (by
    calc (q * z₀ * pSub.val) * w * (q * z₀ * pSub.val)
        = q * z₀ * (pSub.val * (w * q * z₀) * pSub.val) := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero])
  obtain ⟨α, hα⟩ := pSub.property.2.2 (w * q * z₀)
  have hα0 : α ≠ 0 := fun h ↦ hp_ne (by rw [hα, h, zero_smul])
  let v₀ := q * z₀ * pSub.val
  let u := α⁻¹ • (pSub.val * w * q)
  have huv₀ : u * v₀ = pSub.val := by
    calc u * v₀ = α⁻¹ • (pSub.val * w * (q * q) * z₀ * pSub.val) := by
          simp only [u, v₀, smul_mul_assoc, mul_assoc]
      _ = α⁻¹ • (pSub.val * (w * q * z₀) * pSub.val) := by rw [hq.1]; simp only [mul_assoc]
      _ = pSub.val := by rw [hα, smul_smul, inv_mul_cancel₀ hα0, one_smul]
  have huq : u * q = u := by simp only [u, smul_mul_assoc, mul_assoc, hq.1]
  have hqv₀ : q * v₀ = v₀ := by simp only [v₀, ← mul_assoc, hq.1]
  let w₀ : classSpace hJ c₀ :=
    ⟨a * v₀, Ideal.mul_mem_left _ a (Ideal.mem_span_singleton'.mpr ⟨q * z₀, rfl⟩)⟩
  have hrange : LinearMap.range (leftMulOnClass hJ c₀ a) ≤ Submodule.span ℂ {w₀} := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    obtain ⟨β, hβ⟩ := hq.2.2 (r * u)
    refine Submodule.mem_span_singleton.mpr ⟨β, Subtype.ext ?_⟩
    change β • (a * v₀) = a * (r * pSub.val)
    calc β • (a * v₀) = a * ((q * (r * u) * q) * v₀) := by
          rw [hβ, smul_mul_assoc, hqv₀, mul_smul_comm]
      _ = (a * q) * (r * ((u * q) * v₀)) := by simp only [mul_assoc]
      _ = a * (r * pSub.val) := by rw [hap, huq, huv₀]
  have _ : FiniteDimensional ℂ (Submodule.span ℂ ({w₀} : Set (classSpace hJ c₀))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton w₀)
  refine ⟨FiniteDimensional.of_injective (Submodule.inclusion hrange)
    (Submodule.inclusion_injective hrange), ?_⟩
  by_cases hw₀ : w₀ = 0
  · have hlam0 : lam = 0 := (smul_eq_zero.mp (show lam • v₀ = 0 by
      calc lam • v₀ = (q * a * q) * z₀ * pSub.val := by rw [hlam]; simp only [v₀, smul_mul_assoc]
        _ = q * (a * v₀) := by simp only [v₀, mul_assoc]
        _ = 0 := by rw [show a * v₀ = 0 from congrArg Subtype.val hw₀, mul_zero])).resolve_right hz₀
    have hL0 : leftMulOnClass hJ c₀ a = 0 := by
      ext x; have hx := hrange (LinearMap.mem_range_self _ x)
      rw [hw₀, Submodule.span_zero_singleton, Submodule.mem_bot] at hx
      exact congrArg Subtype.val hx
    rw [hL0, finRankTrace_zero, hlam0]
  · have hLw₀ : leftMulOnClass hJ c₀ a w₀ = lam • w₀ := Subtype.ext <| by
      change a * (a * v₀) = lam • (a * v₀)
      calc a * (a * v₀)
          = (a * q) * a * (q * z₀ * pSub.val) := by rw [hap]; simp only [v₀, mul_assoc]
        _ = a * (q * a * q) * z₀ * pSub.val := by simp only [mul_assoc]
        _ = lam • (a * v₀) := by rw [hlam]; simp only [v₀, mul_smul_comm, smul_mul_assoc, mul_assoc]
    exact finRankTrace_of_range_le_span_singleton hw₀ hrange hLw₀

private def minIdemSpan : Submodule ℂ A :=
  Submodule.span ℂ {a : A | ∃ p : A, IsMinimalIdempotent p ∧ a * p = a}

private lemma finiteDimensional_range_leftMulOnClass (hJ : Ring.jacobson A = ⊥)
    (c : MinIdemClass hJ) {a : A} (ha : a ∈ minIdemSpan) :
    FiniteDimensional ℂ (LinearMap.range (leftMulOnClass hJ c a)) := by
  refine Submodule.span_induction
    (p := fun x _ ↦ FiniteDimensional ℂ (LinearMap.range (leftMulOnClass hJ c x)))
    ?_ ?_ ?_ ?_ ha
  · rintro x ⟨q, hq, hxq⟩
    by_cases hc : c = @Quotient.mk _ (minIdemSetoid hJ) ⟨q, hq⟩
    · obtain ⟨lam, hlam⟩ := hq.2.2 x
      rw [hc]; exact (exists_span_and_finRankTrace_on_class hJ hq hxq hlam).1
    · rw [leftMulOnClass_eq_zero_of_ne hJ hq hxq hc, LinearMap.range_zero]; infer_instance
  · rw [map_zero, LinearMap.range_zero]; infer_instance
  · intro u v _ _ hu hv
    have _ := hu; have _ := hv
    have hle : LinearMap.range (leftMulOnClass hJ c (u + v)) ≤
        LinearMap.range (leftMulOnClass hJ c u) ⊔ LinearMap.range (leftMulOnClass hJ c v) := by
      rintro _ ⟨x, rfl⟩; rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ x))
        (Submodule.mem_sup_right (LinearMap.mem_range_self _ x))
    exact FiniteDimensional.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)
  · intro α u _ hu
    have _ := hu
    have hle : LinearMap.range (leftMulOnClass hJ c (α • u)) ≤
        LinearMap.range (leftMulOnClass hJ c u) := fun _ ⟨x, hx⟩ ↦
      hx ▸ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ α ⟨x, rfl⟩
    exact FiniteDimensional.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)

private lemma finite_support_leftMulOnClass (hJ : Ring.jacobson A = ⊥) {a : A}
    (ha : a ∈ minIdemSpan) :
    (Function.support fun c : MinIdemClass hJ ↦ finRankTrace (leftMulOnClass hJ c a)).Finite := by
  have hL : {c : MinIdemClass hJ | leftMulOnClass hJ c a ≠ 0}.Finite := by
    refine Submodule.span_induction
      (p := fun x _ ↦ {c : MinIdemClass hJ | leftMulOnClass hJ c x ≠ 0}.Finite) ?_ ?_ ?_ ?_ ha
    · rintro x ⟨q, hq, hxq⟩
      exact (Set.finite_singleton (@Quotient.mk _ (minIdemSetoid hJ) ⟨q, hq⟩)).subset
        fun c hc ↦ by by_contra hne; exact hc (leftMulOnClass_eq_zero_of_ne hJ hq hxq hne)
    · have h0 : {c : MinIdemClass hJ | leftMulOnClass hJ c 0 ≠ 0} = ∅ := by ext c; simp
      rw [h0]; exact Set.finite_empty
    · intro u v _ _ hu hv
      refine (hu.union hv).subset fun c hc ↦ ?_; by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at h
      exact hc (by rw [map_add, h.1, h.2, add_zero])
    · intro α u _ hu
      exact hu.subset fun c hc h0 ↦ hc (by rw [map_smul, h0, smul_zero])
  refine hL.subset fun c hc h0 ↦ hc ?_
  change finRankTrace (leftMulOnClass hJ c a) = 0; rw [h0, finRankTrace_zero]

/-- The **Aupetit–Mouton generalized trace** on a unital `ℂ`-algebra `A`. When `A` is
Jacobson-semisimple (`Ring.jacobson A = ⊥`), `socleTrace a` sums the finite-rank traces of left
multiplication by `a` on one representative minimal left ideal `A p_c` from each equivalence class
of minimal idempotents (related by `p A q ≠ {0}`); otherwise it defaults to `0`. -/
noncomputable def socleTrace (a : A) : ℂ :=
  if hJ : Ring.jacobson A = ⊥ then
    let s : Setoid {p : A // IsMinimalIdempotent p} :=
      ⟨fun p q ↦ ∃ z : A, p.val * z * q.val ≠ 0, equivalence_minimalIdempotent_mul_ne_zero hJ⟩
    ∑ᶠ c : Quotient s,
      let E : Submodule ℂ A :=
        (Ideal.span {(@Quotient.out _ s c).val} : Ideal A).restrictScalars ℂ
      let L : E →ₗ[ℂ] E :=
        { toFun := fun x ↦ ⟨a * x.val, Ideal.mul_mem_left _ a x.property⟩
          map_add' := fun x y ↦ Subtype.ext (mul_add a x.val y.val)
          map_smul' := fun α x ↦ Subtype.ext (mul_smul_comm α a x.val) }
      LinearMap.trace ℂ (LinearMap.range L) (L.restrict fun _ _ ↦ LinearMap.mem_range_self L _)
  else 0

private lemma socleTrace_eq_finsum (hJ : Ring.jacobson A = ⊥) (a : A) :
    socleTrace a = ∑ᶠ c : MinIdemClass hJ, finRankTrace (leftMulOnClass hJ c a) := by
  rw [socleTrace, dite_eq_left hJ]; rfl

/-- The generalized trace of `0` vanishes. -/
@[simp]
theorem socleTrace_zero : socleTrace (0 : A) = 0 := by
  by_cases hJ : Ring.jacobson A = ⊥
  · rw [socleTrace_eq_finsum hJ]
    have h0 : ∀ c : MinIdemClass hJ, finRankTrace (leftMulOnClass hJ c 0) = 0 := fun c ↦ by
      rw [map_zero, finRankTrace_zero]
    simp only [h0, finsum_zero]
  · rw [socleTrace, dite_eq_right hJ]

/-- Evaluation of `socleTrace` on a right multiple `a = a * p` of a minimal idempotent `p`: if
`p * a * p = c • p`, then `socleTrace a = c`. -/
theorem socleTrace_of_mul_right_isMinimalIdempotent (hJ : Ring.jacobson A = ⊥) {p a : A}
    (hp : IsMinimalIdempotent p) (hap : a * p = a) {c : ℂ} (hc : p * a * p = c • p) :
    socleTrace a = c := by
  rw [socleTrace_eq_finsum hJ]
  let c₀ : MinIdemClass hJ := @Quotient.mk _ (minIdemSetoid hJ) ⟨p, hp⟩
  rw [finsum_eq_single _ c₀]
  · exact (exists_span_and_finRankTrace_on_class hJ hp hap hc).2
  · intro k hk; rw [leftMulOnClass_eq_zero_of_ne hJ hp hap hk, finRankTrace_zero]

/-- Every minimal idempotent has generalized trace `1`. -/
theorem socleTrace_isMinimalIdempotent (hJ : Ring.jacobson A = ⊥) {p : A}
    (hp : IsMinimalIdempotent p) : socleTrace p = 1 :=
  socleTrace_of_mul_right_isMinimalIdempotent hJ hp hp.1 (by rw [hp.1, hp.1, one_smul])

private lemma socleTrace_add_of_mem_minIdemSpan (hJ : Ring.jacobson A = ⊥) {a b : A}
    (ha : a ∈ minIdemSpan) (hb : b ∈ minIdemSpan) :
    socleTrace (a + b) = socleTrace a + socleTrace b := by
  rw [socleTrace_eq_finsum hJ, socleTrace_eq_finsum hJ, socleTrace_eq_finsum hJ,
    ← finsum_add_distrib (finite_support_leftMulOnClass hJ ha)
      (finite_support_leftMulOnClass hJ hb)]
  refine finsum_congr fun c ↦ ?_
  have _ := finiteDimensional_range_leftMulOnClass hJ c ha
  have _ := finiteDimensional_range_leftMulOnClass hJ c hb
  rw [map_add, finRankTrace_add]

private lemma spectrum_sdiff_zero_of_mul_self_eq_smul {a : A} (ha0 : a ≠ 0) {lam : ℂ}
    (hsq : a * a = lam • a) :
    (lam = 0 → spectrum ℂ a \ {0} = ∅) ∧ (lam ≠ 0 → spectrum ℂ a \ {0} = {lam}) := by
  have hsub : spectrum ℂ a \ {0} ⊆ {lam} := by
    intro z hz; rw [Set.mem_singleton_iff]; by_contra hzl
    have hz0 : z ≠ 0 := hz.2
    have hsub0 : z - lam ≠ 0 := sub_ne_zero.mpr hzl
    let w : A := z⁻¹ • (1 : A) + (z * (z - lam))⁻¹ • a
    have hc : z * (z * (z - lam))⁻¹ - z⁻¹ - (z * (z - lam))⁻¹ * lam = 0 := by
      field_simp [hz0, hsub0]; ring
    have hw1 : (algebraMap ℂ A z - a) * w = 1 := by
      rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add, smul_mul_smul_comm,
        smul_mul_smul_comm, one_mul, one_mul, mul_smul_comm, mul_one, mul_smul_comm, hsq,
        smul_smul, mul_inv_cancel₀ hz0, one_smul]
      calc (1 : A) + (z * (z * (z - lam))⁻¹) • a - (z⁻¹ • a + ((z * (z - lam))⁻¹ * lam) • a)
          = (1 : A) + (z * (z * (z - lam))⁻¹ - z⁻¹ - (z * (z - lam))⁻¹ * lam) • a := by
              rw [sub_smul, sub_smul]; abel
        _ = 1 := by rw [hc, zero_smul, add_zero]
    have hcomm : Commute w (algebraMap ℂ A z - a) :=
      ((Commute.one_left _).smul_left _).add_left
        (((Algebra.commute_algebraMap_right z a).sub_right (Commute.refl a)).smul_left _)
    exact hz.1 ⟨⟨algebraMap ℂ A z - a, w, hw1, hcomm.eq.trans hw1⟩, rfl⟩
  refine ⟨fun h0 ↦ Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hz.2 (h0 ▸ hsub hz),
    fun hne ↦ Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr ⟨?_, hne⟩)⟩
  rintro ⟨u, hu⟩; apply ha0
  have h0 : (u : A) * a = 0 := by
    rw [hu, Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_assoc, one_mul, hsq, sub_self]
  calc a = (↑u⁻¹ : A) * ((u : A) * a) := by rw [← mul_assoc, u.inv_mul, one_mul]
    _ = 0 := by rw [h0, mul_zero]

end Definition

/-! ## Section 3: Linearity, cyclicity, and spectral trace formulas -/

section BanachAlgebraTrace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Additivity of `socleTrace` on `TauCeti.socle A A`. -/
theorem socleTrace_add (hJ : Ring.jacobson A = ⊥) {a b : A} (ha : a ∈ TauCeti.socle A A)
    (hb : b ∈ TauCeti.socle A A) : socleTrace (a + b) = socleTrace a + socleTrace b :=
  socleTrace_add_of_mem_minIdemSpan hJ
    ((mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mp ha)
    ((mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mp hb)

/-- Homogeneity of `socleTrace` on `TauCeti.socle A A`. -/
theorem socleTrace_smul (hJ : Ring.jacobson A = ⊥) {a : A} (ha : a ∈ TauCeti.socle A A) (c : ℂ) :
    socleTrace (c • a) = c * socleTrace a := by
  rw [socleTrace_eq_finsum hJ, socleTrace_eq_finsum hJ, mul_finsum]
  refine finsum_congr fun k ↦ ?_
  have _ := finiteDimensional_range_leftMulOnClass hJ k
    ((mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mp ha)
  rw [map_smul, finRankTrace_smul]

/-- Negation property of `socleTrace` on `TauCeti.socle A A`. -/
theorem socleTrace_neg (hJ : Ring.jacobson A = ⊥) {a : A} (ha : a ∈ TauCeti.socle A A) :
    socleTrace (-a) = -socleTrace a := by
  simpa only [neg_one_smul, neg_one_mul] using socleTrace_smul hJ ha (-1 : ℂ)

/-- Subtractivity of `socleTrace` on `TauCeti.socle A A`. -/
theorem socleTrace_sub (hJ : Ring.jacobson A = ⊥) {a b : A} (ha : a ∈ TauCeti.socle A A)
    (hb : b ∈ TauCeti.socle A A) : socleTrace (a - b) = socleTrace a - socleTrace b := by
  rw [sub_eq_add_neg, socleTrace_add hJ ha ((TauCeti.socle A A).neg_mem hb),
    socleTrace_neg hJ hb, sub_eq_add_neg]

/-- Finite-sum additivity of `socleTrace` on `TauCeti.socle A A`. -/
theorem socleTrace_sum (hJ : Ring.jacobson A = ⊥) {ι : Type*} (s : Finset ι) {f : ι → A}
    (hf : ∀ i ∈ s, f i ∈ TauCeti.socle A A) :
    socleTrace (∑ i ∈ s, f i) = ∑ i ∈ s, socleTrace (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      socleTrace_add hJ (hf i (Finset.mem_insert_self i s))
        (Submodule.sum_mem _ fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- The generalized trace bundled as a `ℂ`-linear functional on `TauCeti.socle A A`. -/
noncomputable def socleTraceLinearMap (hJ : Ring.jacobson A = ⊥) :
    (TauCeti.socle A A).restrictScalars ℂ →ₗ[ℂ] ℂ where
  toFun x := socleTrace x.val
  map_add' x y := socleTrace_add hJ x.property y.property
  map_smul' c x := socleTrace_smul hJ x.property c

@[simp]
theorem socleTraceLinearMap_apply (hJ : Ring.jacobson A = ⊥)
    (x : (TauCeti.socle A A).restrictScalars ℂ) :
    socleTraceLinearMap hJ x = socleTrace (x : A) := rfl

/-- **Trace cyclicity:** `socleTrace (a * b) = socleTrace (b * a)` for `a ∈ TauCeti.socle A A`
and `b : A`. -/
theorem socleTrace_mul_comm (hJ : Ring.jacobson A = ⊥) {a : A} (ha : a ∈ TauCeti.socle A A)
    (b : A) : socleTrace (a * b) = socleTrace (b * a) := by
  rw [socleTrace_eq_finsum hJ, socleTrace_eq_finsum hJ]
  refine finsum_congr fun c ↦ ?_
  have _ := finiteDimensional_range_leftMulOnClass hJ c
    ((mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mp ha)
  rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  exact (finRankTrace_comp_comm (leftMulOnClass hJ c b) (leftMulOnClass hJ c a)).symm

private lemma spectralRank_eq_one_trace_spectrum (hJ : Ring.jacobson A = ⊥) {a : A}
    (h1 : spectralRank a = 1) :
    (socleTrace a = 0 → spectrum ℂ a \ {0} = ∅) ∧
      (socleTrace a ≠ 0 → spectrum ℂ a \ {0} = {socleTrace a}) := by
  obtain ⟨ha0, p, hp, hap⟩ := (spectralRank_eq_one_iff hJ).mp h1
  obtain ⟨lam, hlam⟩ := hp.2.2 a
  have hsq : a * a = lam • a := by
    calc a * a = (a * p) * (a * p) := by rw [hap]
      _ = a * (p * a * p) := by simp only [mul_assoc]
      _ = lam • a := by rw [hlam, mul_smul_comm, hap]
  rw [socleTrace_of_mul_right_isMinimalIdempotent hJ hp hap hlam]
  exact spectrum_sdiff_zero_of_mul_self_eq_smul ha0 hsq

/-- **Rank-one quasinilpotent trace formula:** if `spectralRank a = 1` and
`spectrum ℂ a \ {0} = ∅`, then `socleTrace a = 0`. -/
theorem socleTrace_eq_zero_of_spectralRank_eq_one (hJ : Ring.jacobson A = ⊥) {a : A}
    (h1 : spectralRank a = 1) (h0 : spectrum ℂ a \ {0} = ∅) : socleTrace a = 0 := by
  by_contra hne
  have hspec := (spectralRank_eq_one_trace_spectrum hJ h1).2 hne
  rw [h0] at hspec; exact Set.notMem_empty _ (hspec.symm ▸ Set.mem_singleton _)

/-- **Rank-one spectral trace formula:** if `spectralRank a = 1` and
`spectrum ℂ a \ {0} = {c}`, then `socleTrace a = c`. -/
theorem socleTrace_eq_of_spectralRank_eq_one (hJ : Ring.jacobson A = ⊥) {a : A}
    (h1 : spectralRank a = 1) {c : ℂ} (hc : spectrum ℂ a \ {0} = {c}) : socleTrace a = c := by
  have hspec := spectralRank_eq_one_trace_spectrum hJ h1
  by_cases h0 : socleTrace a = 0
  · exfalso; have hemp := hspec.1 h0; rw [hc] at hemp
    exact Set.notMem_empty c (hemp ▸ Set.mem_singleton c)
  · have hsing := hspec.2 h0; rw [hc] at hsing
    exact (Set.singleton_eq_singleton_iff.mp hsing).symm

/-- Every element of `TauCeti.socle A A` has finite nonzero spectrum. -/
theorem finite_spectrum_sdiff_zero_of_mem_socle (hJ : Ring.jacobson A = ⊥) {a : A}
    (ha : a ∈ TauCeti.socle A A) : (spectrum ℂ a \ {0}).Finite :=
  Set.encard_ne_top_iff.mp <| ne_top_of_le_ne_top (spectralRank_ne_top_of_mem_socle hJ ha)
    (encard_spectrum_self_sdiff_zero_le_spectralRank a)

/-- The trace of a finite linear combination `∑ i ∈ s, f i • p i` of minimal idempotents is
`∑ i ∈ s, f i`. -/
theorem socleTrace_sum_smul_isMinimalIdempotent (hJ : Ring.jacobson A = ⊥) {ι : Type*}
    (s : Finset ι) (f : ι → ℂ) (p : ι → A) (hp : ∀ i ∈ s, IsMinimalIdempotent (p i)) :
    socleTrace (∑ i ∈ s, f i • p i) = ∑ i ∈ s, f i := by
  have hmem : ∀ i ∈ s, p i ∈ TauCeti.socle A A := fun i hi ↦
    (socle_eq_span_isMinimalIdempotent hJ).symm ▸ Ideal.subset_span (hp i hi)
  have hsmul : ∀ i ∈ s, f i • p i ∈ TauCeti.socle A A := fun i hi ↦ by
    rw [Algebra.smul_def]; exact (TauCeti.socle A A).smul_mem _ (hmem i hi)
  rw [socleTrace_sum hJ s hsmul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [socleTrace_smul hJ (hmem i hi), socleTrace_isMinimalIdempotent hJ (hp i hi), mul_one]

/-- **Maximal finite-rank trace formula:** if `a ∈ TauCeti.socle A A` and
`1 ∈ maximalRankSet a`, then `socleTrace a` is the sum of the nonzero spectral values of `a`. -/
theorem socleTrace_eq_sum_of_mem_maximalRankSet (hJ : Ring.jacobson A = ⊥) {a : A}
    (ha : a ∈ TauCeti.socle A A) (h1 : (1 : A) ∈ maximalRankSet a) :
    socleTrace a = ∑ c ∈ (finite_spectrum_sdiff_zero_of_mem_socle hJ ha).toFinset, c := by
  classical
  obtain ⟨_, f, p, hf_inj, _, hp_min, _, ha_eq, hspec, _⟩ :=
    maximalRank_decomp hJ (spectralRank_ne_top_of_mem_socle hJ ha) h1
  have htoFinset :
      (finite_spectrum_sdiff_zero_of_mem_socle hJ ha).toFinset = Finset.univ.image f := by
    ext z; simp only [Set.Finite.mem_toFinset, hspec, Set.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and]
  calc socleTrace a = socleTrace (∑ i, f i • p i) := congrArg socleTrace ha_eq
    _ = ∑ i, f i := socleTrace_sum_smul_isMinimalIdempotent hJ _ f p (fun i _ ↦ hp_min i)
    _ = ∑ c ∈ (finite_spectrum_sdiff_zero_of_mem_socle hJ ha).toFinset, c := by
          rw [htoFinset, Finset.sum_image (fun i _ j _ hij ↦ hf_inj hij)]

end BanachAlgebraTrace

/-! ## Section 4: Continuity and non-degeneracy of `socleTrace` -/

section ContinuityAndNondegeneracy

/-- Norm bound for trace multiplication against a right multiple `a = a * p` of a minimal
idempotent `p`: `‖socleTrace (u * a)‖ ≤ ‖a‖ * ‖u‖`. -/
theorem norm_socleTrace_mul_le_of_mul_right_isMinimalIdempotent {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] (hJ : Ring.jacobson A = ⊥) {p a : A} (hp : IsMinimalIdempotent p)
    (hap : a * p = a) (u : A) : ‖socleTrace (u * a)‖ ≤ ‖a‖ * ‖u‖ := by
  have huap : (u * a) * p = u * a := by rw [mul_assoc, hap]
  obtain ⟨c, hc⟩ := hp.2.2 (u * a)
  rw [socleTrace_of_mul_right_isMinimalIdempotent hJ hp huap hc]
  by_cases h0 : u * a = 0
  · have hc0 : c = 0 :=
      (smul_eq_zero.mp (by rw [← hc, h0, mul_zero, zero_mul])).resolve_right hp.2.1
    rw [hc0, norm_zero]; positivity
  · have hsq : (u * a) * (u * a) = c • (u * a) := by
      calc (u * a) * (u * a) = ((u * a) * p) * ((u * a) * p) := by rw [huap]
        _ = (u * a) * (p * (u * a) * p) := by simp only [mul_assoc]
        _ = c • (u * a) := by rw [hc, mul_smul_comm, huap]
    have hnorm : ‖c‖ * ‖u * a‖ ≤ ‖u * a‖ * ‖u * a‖ := by
      rw [← norm_smul, ← hsq]; exact norm_mul_le (u * a) (u * a)
    exact (le_of_mul_le_mul_right hnorm (norm_pos_iff.mpr h0)).trans
      ((norm_mul_le u a).trans_eq (mul_comm ‖u‖ ‖a‖))

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- For fixed `b ∈ TauCeti.socle A A`, the functional `u ↦ socleTrace (u * b)` is bounded on `A`. -/
theorem exists_bound_socleTrace_mul_right (hJ : Ring.jacobson A = ⊥) {b : A}
    (hb : b ∈ TauCeti.socle A A) : ∃ C : ℝ, ∀ u : A, ‖socleTrace (u * b)‖ ≤ C * ‖u‖ := by
  refine Submodule.span_induction
    (p := fun x _ ↦ ∃ C : ℝ, ∀ u : A, ‖socleTrace (u * x)‖ ≤ C * ‖u‖) ?_ ?_ ?_ ?_
    ((mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mp hb)
  · rintro x ⟨p, hp, hxp⟩
    exact ⟨‖x‖, norm_socleTrace_mul_le_of_mul_right_isMinimalIdempotent hJ hp hxp⟩
  · exact ⟨0, fun u ↦ by simp⟩
  · rintro x y hx hy ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    refine ⟨C₁ + C₂, fun u ↦ ?_⟩
    have hux : u * x ∈ TauCeti.socle A A :=
      (TauCeti.socle A A).smul_mem u ((mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mpr hx)
    have huy : u * y ∈ TauCeti.socle A A :=
      (TauCeti.socle A A).smul_mem u ((mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mpr hy)
    rw [mul_add, socleTrace_add hJ hux huy, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC₁ u) (hC₂ u))
  · rintro α x hx ⟨C, hC⟩
    refine ⟨‖α‖ * C, fun u ↦ ?_⟩
    have hux : u * x ∈ TauCeti.socle A A :=
      (TauCeti.socle A A).smul_mem u ((mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mpr hx)
    rw [mul_smul_comm, socleTrace_smul hJ hux, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC u) (norm_nonneg α)

/-- For fixed `b ∈ TauCeti.socle A A`, the continuous `ℂ`-linear functional
`u ↦ socleTrace (u * b)` on `A`. -/
noncomputable def socleTraceMulRightCLM (hJ : Ring.jacobson A = ⊥) {b : A}
    (hb : b ∈ TauCeti.socle A A) : A →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ socleTrace (u * b)
      map_add' := fun u v ↦ by
        rw [add_mul]
        exact socleTrace_add hJ ((TauCeti.socle A A).smul_mem u hb)
          ((TauCeti.socle A A).smul_mem v hb)
      map_smul' := fun c u ↦ by
        rw [smul_mul_assoc, RingHom.id_apply, smul_eq_mul]
        exact socleTrace_smul hJ ((TauCeti.socle A A).smul_mem u hb) c }
    (Classical.choose (exists_bound_socleTrace_mul_right hJ hb))
    (Classical.choose_spec (exists_bound_socleTrace_mul_right hJ hb))

@[simp]
theorem socleTraceMulRightCLM_apply (hJ : Ring.jacobson A = ⊥) {b : A}
    (hb : b ∈ TauCeti.socle A A) (u : A) :
    socleTraceMulRightCLM hJ hb u = socleTrace (u * b) := rfl

/-- For fixed `b ∈ TauCeti.socle A A`, `u ↦ socleTrace (u * b)` is continuous on `A`. -/
theorem continuous_socleTrace_mul_right (hJ : Ring.jacobson A = ⊥) {b : A}
    (hb : b ∈ TauCeti.socle A A) : Continuous (fun u : A ↦ socleTrace (u * b)) :=
  (socleTraceMulRightCLM hJ hb).continuous

/-- For fixed `b ∈ TauCeti.socle A A`, `u ↦ socleTrace (b * u)` is continuous on `A`. -/
theorem continuous_socleTrace_mul_left (hJ : Ring.jacobson A = ⊥) {b : A}
    (hb : b ∈ TauCeti.socle A A) : Continuous (fun u : A ↦ socleTrace (b * u)) := by
  have heq : (fun u : A ↦ socleTrace (b * u)) = (fun u : A ↦ socleTrace (u * b)) :=
    funext fun u ↦ socleTrace_mul_comm hJ hb u
  rw [heq]; exact continuous_socleTrace_mul_right hJ hb

/-- **Socle-annihilator non-degeneracy (Aupetit–Mouton):** if `socleTrace (x * a) = 0` for all
`a ∈ TauCeti.socle A A`, then `x * a = 0` for all `a ∈ TauCeti.socle A A`. -/
theorem forall_mul_eq_zero_of_forall_socleTrace_mul_eq_zero (hJ : Ring.jacobson A = ⊥) {x : A}
    (h : ∀ a ∈ TauCeti.socle A A, socleTrace (x * a) = 0) :
    ∀ a ∈ TauCeti.socle A A, x * a = 0 := by
  intro a ha
  refine Submodule.span_induction (p := fun b _ ↦ x * b = 0) ?_ ?_ ?_ ?_
    ((mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mp ha)
  · rintro b ⟨p, hp, hbp⟩
    have hbS : b ∈ TauCeti.socle A A :=
      (mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mpr (Submodule.subset_span ⟨p, hp, hbp⟩)
    have hxbS : x * b ∈ TauCeti.socle A A := (TauCeti.socle A A).smul_mem x hbS
    refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp
      (isSemiprimeRing_of_jacobson_eq_bot hJ)) (x * b) fun y ↦ ?_
    have hyxbp : (y * (x * b)) * p = y * (x * b) := by rw [mul_assoc, mul_assoc, hbp]
    obtain ⟨c, hc⟩ := hp.2.2 (y * (x * b))
    have hc0 : c = 0 := by
      rw [← socleTrace_of_mul_right_isMinimalIdempotent hJ hp hyxbp hc,
        ← socleTrace_mul_comm hJ hxbS y, mul_assoc]
      exact h (b * y) (mul_right_mem_socle hbS y)
    calc (x * b) * y * (x * b) = (x * (b * p)) * y * (x * (b * p)) := by rw [hbp]
      _ = (x * b) * (p * (y * (x * b)) * p) := by simp only [mul_assoc]
      _ = 0 := by rw [hc, hc0, zero_smul, mul_zero]
  · exact mul_zero x
  · intro u v _ _ hu hv; rw [mul_add, hu, hv, add_zero]
  · intro c u _ hu; rw [mul_smul_comm, hu, smul_zero]

/-- **Trace non-degeneracy on the socle:** if `x ∈ TauCeti.socle A A` satisfies
`socleTrace (x * a) = 0` for all `a ∈ TauCeti.socle A A`, then `x = 0`. -/
theorem eq_zero_of_mem_socle_of_forall_socleTrace_mul_eq_zero (hJ : Ring.jacobson A = ⊥) {x : A}
    (hx : x ∈ TauCeti.socle A A) (h : ∀ a ∈ TauCeti.socle A A, socleTrace (x * a) = 0) :
    x = 0 :=
  (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp (isSemiprimeRing_of_jacobson_eq_bot hJ)) x
    fun y ↦ by
      rw [mul_assoc]
      exact forall_mul_eq_zero_of_forall_socleTrace_mul_eq_zero hJ h (y * x)
        ((TauCeti.socle A A).smul_mem y hx)

/-- **Trace non-degeneracy for essential socle:** if `TauCeti.socle A A` is essential and
`socleTrace (x * a) = 0` for all `a ∈ TauCeti.socle A A`, then `x = 0`. -/
theorem eq_zero_of_isEssential_socle_of_forall_socleTrace_mul_eq_zero (hJ : Ring.jacobson A = ⊥)
    (hess : TauCeti.IsEssential (TauCeti.socle A A)) {x : A}
    (h : ∀ a ∈ TauCeti.socle A A, socleTrace (x * a) = 0) : x = 0 :=
  (isEssential_socle_iff_forall_mul_eq_zero hJ).mp hess x
    (forall_mul_eq_zero_of_forall_socleTrace_mul_eq_zero hJ h)

end ContinuityAndNondegeneracy

/-! ## Section 5: Concrete witnesses on `ℂ` and `Matrix (Fin 2) (Fin 2) ℂ` -/

section ConcreteWitnesses

/-- On `ℂ`, the generalized trace `socleTrace` is the identity map. -/
theorem socleTrace_complex (z : ℂ) : socleTrace z = z := by
  have hJ : Ring.jacobson ℂ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw; by_contra hw0
    have hu := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hw) (-w⁻¹)
    rw [neg_mul, inv_mul_cancel₀ hw0, add_neg_cancel] at hu; exact not_isUnit_zero hu
  exact socleTrace_of_mul_right_isMinimalIdempotent hJ
    ⟨mul_one 1, one_ne_zero, fun x ↦ ⟨x, by simp⟩⟩ (mul_one z) (by simp)

/-- On `Matrix (Fin 2) (Fin 2) ℂ`, `socleTrace` coincides with `Matrix.trace`. -/
theorem socleTrace_matrix_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) : socleTrace M = M.trace := by
  have hJ : Ring.jacobson (Matrix (Fin 2) (Fin 2) ℂ) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro N hN; ext i j; by_contra hNij
    simp only [Matrix.zero_apply] at hNij
    let y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single j i (-(N i j)⁻¹)
    have hdet_u : IsUnit (1 + y * N).det := (Matrix.isUnit_iff_isUnit_det _).mp
      ((TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hN) y)
    have hmul : ∀ a b : Fin 2, (y * N) a b = if a = j then -(N i j)⁻¹ * N i b else 0 := fun a b ↦ by
      simp only [y, Matrix.mul_apply, Matrix.single, Matrix.of_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases j <;> fin_cases i <;> simp
    have hdet0 : (1 + y * N).det = 0 := by
      rw [Matrix.det_fin_two]; simp only [Matrix.add_apply, Matrix.one_apply, hmul]
      match j with
      | 0 => simp [neg_mul, inv_mul_cancel₀ hNij]
      | 1 => simp [neg_mul, inv_mul_cancel₀ hNij]
    rw [hdet0] at hdet_u; exact not_isUnit_zero hdet_u
  let e : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ Matrix.single k k 1
  have he_sand : ∀ (k : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℂ), e k * X * e k = X k k • e k := by
    intro k X; ext a b
    simp only [e, Matrix.mul_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply,
      Fin.sum_univ_two, smul_eq_mul]
    fin_cases k <;> fin_cases a <;> fin_cases b <;> simp
  have he_min : ∀ k : Fin 2, IsMinimalIdempotent (e k) := fun k ↦
    ⟨by simpa [Matrix.one_apply] using he_sand k 1,
     fun h0 ↦ by simpa [e] using congrFun (congrFun h0 k) k,
     fun X ↦ ⟨X k k, he_sand k X⟩⟩
  have he_right : ∀ k : Fin 2, (M * e k) * e k = M * e k := fun k ↦ by rw [mul_assoc, (he_min k).1]
  have he_corner : ∀ k : Fin 2, e k * (M * e k) * e k = M k k • e k := fun k ↦ by
    rw [mul_assoc (e k), mul_assoc M, (he_min k).1, ← mul_assoc]; exact he_sand k M
  have hdecomp : M = M * e 0 + M * e 1 := by
    rw [← mul_add]; conv_lhs => rw [← mul_one M]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [e]
  calc socleTrace M = socleTrace (M * e 0 + M * e 1) := congrArg socleTrace hdecomp
    _ = socleTrace (M * e 0) + socleTrace (M * e 1) :=
          socleTrace_add_of_mem_minIdemSpan hJ
            (Submodule.subset_span ⟨e 0, he_min 0, he_right 0⟩)
            (Submodule.subset_span ⟨e 1, he_min 1, he_right 1⟩)
    _ = M 0 0 + M 1 1 := by
          rw [socleTrace_of_mul_right_isMinimalIdempotent hJ (he_min 0) (he_right 0) (he_corner 0),
            socleTrace_of_mul_right_isMinimalIdempotent hJ (he_min 1) (he_right 1) (he_corner 1)]
    _ = M.trace := (Matrix.trace_fin_two M).symm

end ConcreteWitnesses

end BanachAlgebra
