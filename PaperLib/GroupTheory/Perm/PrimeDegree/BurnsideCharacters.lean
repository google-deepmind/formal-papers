module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.NumberTheory.Cyclotomic.Gal

/-!
# Cyclotomic Permutation Characters and Schur Orthogonality for Prime Degree

This module provides the cyclotomic permutation-module and character-orthogonality machinery used
in Burnside's theorem for non-$2$-transitive permutation groups of prime degree $q$: character
basis decomposition of $L^{\mathrm{ZMod}\,q}$, $A'$-invariant character spans, Galois transport,
Schur's lemma on minimal invariant spans, character orthogonality relations, and rational
integrality of character values on $q'$-elements.

## Main declarations

- `Equiv.Perm.PrimeDegree.chiVec`, `Equiv.Perm.PrimeDegree.permAct`,
  `Equiv.Perm.PrimeDegree.unitSpan`, `Equiv.Perm.PrimeDegree.unitSpanBasis`,
  `Equiv.Perm.PrimeDegree.unitSpan_inf`, `Equiv.Perm.PrimeDegree.permAct_mem_unitSpan_univ`,
  `Equiv.Perm.PrimeDegree.unitSpan_invariant_image_of_gal`: cyclotomic character spans and their
  permutation and Galois symmetries.
- `Equiv.Perm.PrimeDegree.psi`, `Equiv.Perm.PrimeDegree.sum_psi_partition_eq_card_fixedPoints`,
  `Equiv.Perm.PrimeDegree.restrictPermAct`, `Equiv.Perm.PrimeDegree.trace_restrictPermAct_eq_psi`,
  `Equiv.Perm.PrimeDegree.schur_hom_eq_zero_of_disjoint`,
  `Equiv.Perm.PrimeDegree.schur_hom_eq_smul_id_of_minimal`,
  `Equiv.Perm.PrimeDegree.sum_psi_mul_conj_psi`,
  `Equiv.Perm.PrimeDegree.sum_psi_zpowers_addLeft_one`,
  `Equiv.Perm.PrimeDegree.psi_qPrime_int_and_lt`: character orthogonality, Sylow $q$-subgroup
  character sums, and $q'$-element trace bounds.

## References

* Arda Demirhan, Jacob Miller, Yixu Qiu, Thomas J. Tucker, Zheng Zhu, *Transitive and
  non-transitive subgroups of permutation groups*, arXiv:2311.11497 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace Equiv.Perm.PrimeDegree

open scoped TensorProduct

section CyclotomicPermutationModule

private lemma zmod_pow_val_eq {q : ℕ} {F : Type*} [Monoid F] {ζ : F}
    (hζ : ζ ^ q = 1) (n : ℕ) : ζ ^ (n : ZMod q).val = ζ ^ n := by
  rw [ZMod.val_natCast]; conv_rhs => rw [← Nat.div_add_mod n q]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma zmod_pow_add {q : ℕ} [NeZero q] {F : Type*} [Monoid F] {ζ : F}
    (hζ : ζ ^ q = 1) (a b : ZMod q) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add]
  rw [zmod_pow_val_eq hζ, pow_add]

private lemma zmod_pow_neg {q : ℕ} [NeZero q] {L : Type*} [Field L] {ζ : L}
    (hζ : ζ ^ q = 1) (a : ZMod q) : ζ ^ (-a).val = (ζ ^ a.val)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← zmod_pow_add hζ (-a) a, neg_add_cancel, ZMod.val_zero, pow_zero])

private lemma zeta_neg_injective {q : ℕ} [NeZero q] {L : Type*} [Field L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ q) : Function.Injective (fun c : ZMod q ↦ ζ ^ (-c).val) := by
  intro a b hab
  change ζ ^ (-a).val = ζ ^ (-b).val at hab
  have h1 : ζ ^ (b - a).val = 1 := by
    rw [sub_eq_add_neg, zmod_pow_add hζ.pow_eq_one b (-a), hab,
      zmod_pow_neg hζ.pow_eq_one b, mul_inv_cancel₀ (pow_ne_zero _ (hζ.ne_zero (NeZero.ne q)))]
  obtain ⟨k, hk⟩ := hζ.dvd_of_pow_eq_one _ h1
  have hlt : (b - a).val < q := ZMod.val_lt (b - a)
  have hk0 : k = 0 := by nlinarith
  exact (sub_eq_zero.mp ((ZMod.val_eq_zero (b - a)).mp (by rw [hk, hk0, mul_zero]))).symm

private lemma sum_zmod_pow_eq_zero {q : ℕ} [Fact q.Prime] {L : Type*} [Field L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) : ∑ x : ZMod q, ζ ^ x.val = 0 := by
  have hq : q.Prime := Fact.out
  rcases q with _ | q'
  · exact absurd hq Nat.not_prime_zero
  · change ∑ x : Fin (q' + 1), ζ ^ (x : ℕ) = 0
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ζ ^ i) (q' + 1)]
    exact hζ.geom_sum_eq_zero hq.one_lt

private lemma sum_zmod_pow_mul_eq {q : ℕ} [Fact q.Prime] {L : Type*} [Field L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (y : ZMod q) :
    ∑ x : ZMod q, ζ ^ (y * x).val = if y = 0 then (q : L) else 0 := by
  split_ifs with hy
  · simp [hy]
  · exact (Fintype.sum_equiv (Equiv.mulLeft₀ y hy) (fun x : ZMod q ↦ ζ ^ (y * x).val)
      (fun x : ZMod q ↦ ζ ^ x.val) fun _ ↦ rfl).trans (sum_zmod_pow_eq_zero hζ)

private lemma sum_units_zmod_eq_sub_zero {q : ℕ} [Fact q.Prime] {M : Type*} [AddCommGroup M]
    (f : ZMod q → M) : ∑ j : (ZMod q)ˣ, f (j : ZMod q) = (∑ x : ZMod q, f x) - f 0 := by
  classical
  have himg : (Finset.univ.image (fun c : (ZMod q)ˣ ↦ (c : ZMod q))) =
      (Finset.univ : Finset (ZMod q)).erase 0 := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨?_, trivial⟩, fun ⟨hy0, _⟩ ↦ ⟨Units.mk0 y hy0, rfl⟩⟩
    rw [← hc]; exact Units.ne_zero c
  have hsum : ∑ j : (ZMod q)ˣ, f (j : ZMod q) =
      ∑ y ∈ Finset.univ.image (fun c : (ZMod q)ˣ ↦ (c : ZMod q)), f y :=
    (Finset.sum_image fun _ _ _ _ h ↦ Units.ext h).symm
  rw [hsum, himg, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : ZMod q))]

/-- Character basis vector $x \mapsto \zeta^{(c x).\mathrm{val}}$ in $L^{\mathrm{ZMod}\,q}$. -/
def chiVec {q : ℕ} {L : Type*} [Field L] (ζ : L) (c : ZMod q) : ZMod q → L :=
  fun x ↦ ζ ^ (c * x).val

/-- Underlying function characterization of `Equiv.Perm.PrimeDegree.chiVec`. -/
lemma chiVec_def {q : ℕ} {L : Type*} [Field L] (ζ : L) (c : ZMod q) :
    chiVec ζ c = fun x ↦ ζ ^ (c * x).val := by rfl

/-- Pointwise evaluation of `Equiv.Perm.PrimeDegree.chiVec`. -/
@[simp, grind =]
lemma chiVec_apply {q : ℕ} {L : Type*} [Field L] (ζ : L) (c x : ZMod q) :
    chiVec ζ c x = ζ ^ (c * x).val := by rfl

private lemma sum_neg_mul_chiVec {q : ℕ} [Fact q.Prime] {L : Type*} [Field L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (c d : ZMod q) :
    ∑ x : ZMod q, ζ ^ (-d * x).val * chiVec ζ c x = if c = d then (q : L) else 0 := by
  have hterm : ∀ x : ZMod q, ζ ^ (-d * x).val * chiVec ζ c x = ζ ^ ((c - d) * x).val :=
    fun x ↦ by simp only [chiVec_apply, ← zmod_pow_add hζ.pow_eq_one]; ring_nf
  simp_rw [hterm, sum_zmod_pow_mul_eq hζ (c - d), sub_eq_zero]

private noncomputable def chiBasis {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) : Module.Basis (ZMod q) L (ZMod q → L) := by
  have hq0 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hli : LinearIndependent L (fun c : ZMod q ↦ (chiVec ζ c : ZMod q → L)) := by
    rw [Fintype.linearIndependent_iff (R := L) (v := fun c : ZMod q ↦ (chiVec ζ c : ZMod q → L))]
    intro α hα d
    have hsum : ∑ x : ZMod q, ζ ^ (-d * x).val * (∑ c : ZMod q, α c • chiVec ζ c) x = 0 := by
      rw [hα]; simp
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hsum
    rw [Finset.sum_comm] at hsum
    have hsimp : ∀ c : ZMod q, (∑ x : ZMod q, ζ ^ (-d * x).val * (α c * chiVec ζ c x)) =
        α c * (if c = d then (q : L) else 0) := fun c ↦ by
      rw [← sum_neg_mul_chiVec hζ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum' : α d * (q : L) = 0 := by
      have h1 : (∑ c : ZMod q, if c = d then α c * (q : L) else 0) = 0 :=
        (Finset.sum_congr rfl fun c _ ↦ by rw [hsimp c, mul_ite, mul_zero]).trans hsum
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
      exact h1
    exact (mul_eq_zero.mp hsum').resolve_right hq0
  have hsp : ⊤ ≤ Submodule.span L (Set.range (chiVec (q := q) ζ)) := by
    rw [top_le_iff, eq_top_iff]; intro f _
    let α : ZMod q → L := fun c ↦ (1 / (q : L)) * ∑ x : ZMod q, ζ ^ (-c * x).val * f x
    have hf : f = ∑ c : ZMod q, α c • chiVec ζ c := by
      ext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, α]
      have hcomm : (∑ c : ZMod q,
          ((1 / (q : L)) * ∑ x : ZMod q, ζ ^ (-c * x).val * f x) * chiVec ζ c y) =
          (1 / (q : L)) * ∑ x : ZMod q, f x * ∑ c : ZMod q, ζ ^ ((y - x) * c).val := by
        rw [Finset.mul_sum]
        calc ∑ c : ZMod q, ((1 / (q : L)) * ∑ x : ZMod q, ζ ^ (-c * x).val * f x) * chiVec ζ c y
          _ = ∑ c : ZMod q, ∑ x : ZMod q, (1 / (q : L)) * (f x * ζ ^ ((y - x) * c).val) :=
              Finset.sum_congr rfl fun c _ ↦ by
                rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                calc (1 / (q : L)) * (ζ ^ (-c * x).val * f x * chiVec ζ c y)
                  _ = (1 / (q : L)) * (f x * (ζ ^ (-c * x).val * ζ ^ (c * y).val)) := by
                      rw [chiVec_apply]; ring
                  _ = (1 / (q : L)) * (f x * ζ ^ ((y - x) * c).val) := by
                      rw [← zmod_pow_add hζ.pow_eq_one]; congr 4; ring
          _ = ∑ x : ZMod q, ∑ c : ZMod q, (1 / (q : L)) * (f x * ζ ^ ((y - x) * c).val) :=
              Finset.sum_comm
          _ = ∑ x : ZMod q, (1 / (q : L)) * (f x * ∑ c : ZMod q, ζ ^ ((y - x) * c).val) :=
              Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hinner : ∀ x : ZMod q,
          (∑ c : ZMod q, ζ ^ ((y - x) * c).val) = if x = y then (q : L) else 0 := fun x ↦ by
        rw [sum_zmod_pow_mul_eq hζ (y - x)]
        by_cases hxy : x = y
        · subst hxy; simp
        · have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
          simp [hxy, hyx]
      rw [hcomm]; simp_rw [hinner, mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      field_simp
    rw [hf]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  exact Module.Basis.mk hli hsp

private lemma chiBasis_apply {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (c : ZMod q) : chiBasis hζ c = chiVec ζ c := by
  rw [chiBasis, Module.Basis.coe_mk]

private lemma chiBasis_repr {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (f : ZMod q → L) (c : ZMod q) :
    (chiBasis hζ).repr f c = (1 / (q : L)) * ∑ x : ZMod q, ζ ^ (-c * x).val * f x := by
  have hq0 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hf : f = ∑ d : ZMod q, (chiBasis hζ).repr f d • chiVec ζ d := by
    conv_lhs => rw [← (chiBasis hζ).sum_repr f]; simp [chiBasis_apply]
  have hsum : ∑ x : ZMod q, ζ ^ (-c * x).val * f x = (chiBasis hζ).repr f c * (q : L) := by
    conv_lhs => rw [hf]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ d : ZMod q,
        (∑ x : ZMod q, ζ ^ (-c * x).val * ((chiBasis hζ).repr f d * chiVec ζ d x)) =
          (chiBasis hζ).repr f d * (if d = c then (q : L) else 0) := fun d ↦ by
      rw [← sum_neg_mul_chiVec hζ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hterm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
  rw [hsum, one_div, mul_comm _ (q : L), inv_mul_cancel_left₀ hq0]

/-- Left regular permutation action $(g \cdot f)(x) = f(g^{-1} x)$ of
$\mathrm{Sym}(\mathrm{ZMod}\,q)$ on $L^{\mathrm{ZMod}\,q}$. -/
def permAct {q : ℕ} {L : Type*} [Field L] (g : Equiv.Perm (ZMod q)) :
    (ZMod q → L) →ₗ[L] (ZMod q → L) where
  toFun f x := f (g⁻¹ x); map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Pointwise evaluation of `Equiv.Perm.PrimeDegree.permAct`. -/
@[simp]
lemma permAct_apply {q : ℕ} {L : Type*} [Field L] (g : Equiv.Perm (ZMod q))
    (f : ZMod q → L) (x : ZMod q) : permAct g f x = f (g⁻¹ x) := by rfl

private lemma permAct_one {q : ℕ} {L : Type*} [Field L] :
    (permAct (1 : Equiv.Perm (ZMod q)) : (ZMod q → L) →ₗ[L] (ZMod q → L)) = LinearMap.id := by
  ext f x; simp

private lemma permAct_mul {q : ℕ} {L : Type*} [Field L] (g h : Equiv.Perm (ZMod q)) :
    (permAct (g * h) : (ZMod q → L) →ₗ[L] (ZMod q → L)) = permAct g ∘ₗ permAct h := by
  ext f x; simp

private lemma permAct_addLeft_one {q : ℕ} [Fact q.Prime] {L : Type*} [Field L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (c : ZMod q) :
    permAct (Equiv.addLeft (1 : ZMod q)) (chiVec ζ c) = (ζ ^ (-c).val) • chiVec ζ c := by
  ext x
  have hinv : (Equiv.addLeft (1 : ZMod q))⁻¹ x = x - 1 :=
    (Equiv.addLeft (1 : ZMod q)).injective (by simp [Equiv.addLeft])
  simp only [permAct_apply, hinv, Pi.smul_apply, smul_eq_mul, chiVec_apply]
  rw [← zmod_pow_add hζ.pow_eq_one (-c) (c * x)]; ring_nf

/-- $L$-linear span of character vectors indexed by a subset
$C \subseteq (\mathrm{ZMod}\,q)^\times$. -/
def unitSpan {q : ℕ} {L : Type*} [Field L] (ζ : L) (C : Finset (ZMod q)ˣ) :
    Submodule L (ZMod q → L) :=
  Submodule.span L (Set.range (fun c : C ↦ chiVec ζ (c.val : ZMod q)))

/-- Underlying submodule characterization of `Equiv.Perm.PrimeDegree.unitSpan`. -/
lemma unitSpan_def {q : ℕ} {L : Type*} [Field L] (ζ : L) (C : Finset (ZMod q)ˣ) :
    unitSpan ζ C = Submodule.span L (Set.range (fun c : C ↦ chiVec ζ (c.val : ZMod q))) := by rfl

private lemma eq_sum_unitSpan {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (C : Finset (ZMod q)ˣ) (f : ZMod q → L)
    (hd : ∀ d : ZMod q, (chiBasis hζ).repr f d ≠ 0 → ∃ c ∈ C, (c : ZMod q) = d) :
    f = ∑ c ∈ C, (chiBasis hζ).repr f (c : ZMod q) • chiVec ζ (c : ZMod q) := by
  classical
  conv_lhs => rw [← (chiBasis hζ).sum_repr f]
  simp only [chiBasis_apply]
  have himg : ∑ c ∈ C, (chiBasis hζ).repr f (c : ZMod q) • chiVec ζ (c : ZMod q) =
      ∑ y ∈ C.image Units.val, (chiBasis hζ).repr f y • chiVec ζ y :=
    (Finset.sum_image (f := fun y : ZMod q ↦ (chiBasis hζ).repr f y • chiVec ζ y)
      (fun _ _ _ _ h ↦ Units.ext h)).symm
  rw [himg]
  refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_).symm
  have hy0 : (chiBasis hζ).repr f y = 0 := by
    by_contra hne; obtain ⟨c, hcC, rfl⟩ := hd y hne; exact hy (Finset.mem_image_of_mem _ hcC)
  simp [hy0]

private lemma mem_unitSpan_iff {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (C : Finset (ZMod q)ˣ) (f : ZMod q → L) :
    f ∈ unitSpan ζ C ↔ ∀ d : ZMod q, (chiBasis hζ).repr f d ≠ 0 → ∃ c ∈ C, (c : ZMod q) = d := by
  classical
  refine ⟨fun hf ↦ ?_, fun hd ↦ ?_⟩
  · induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨c, rfl⟩ := hx; intro d hd
      change (chiBasis hζ).repr (chiVec ζ (c.val : ZMod q)) d ≠ 0 at hd
      rw [← chiBasis_apply hζ (c.val : ZMod q), (chiBasis hζ).repr_self] at hd
      simp only [Finsupp.single_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at hd
      exact ⟨c.val, c.property, hd.symm⟩
    | zero => simp
    | add x y _ _ ihx ihy =>
      intro d hd; rw [map_add, FunLike.coe_add, Pi.add_apply] at hd
      by_cases hx : (chiBasis hζ).repr x d = 0
      · rw [hx, zero_add] at hd; exact ihy d hd
      · exact ihx d hx
    | smul a x _ ihx =>
      intro d hd; rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hd
      exact ihx d (right_ne_zero_of_mul hd)
  · rw [eq_sum_unitSpan hζ C f hd]
    exact Submodule.sum_mem _ fun c hc ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩)

/-- Canonical $L$-basis of `Equiv.Perm.PrimeDegree.unitSpan ζ C`. -/
noncomputable def unitSpanBasis {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (C : Finset (ZMod q)ˣ) :
    Module.Basis C L (unitSpan ζ C) := by
  let v : C → unitSpan ζ C := fun c ↦ ⟨chiVec ζ (c.val : ZMod q), Submodule.subset_span ⟨c, rfl⟩⟩
  have hli : LinearIndependent L v := by
    refine Fintype.linearIndependent_iff.mpr fun α hα c ↦ ?_
    have h0 : ∑ d : C, α d • chiVec ζ (d.val : ZMod q) = 0 := by
      simpa [v] using congrArg Subtype.val hα
    have h1 : (chiBasis hζ).repr (∑ d : C, α d • chiVec ζ (d.val : ZMod q)) (c.val : ZMod q) =
      0 := by
      rw [h0, map_zero, FunLike.coe_zero, Pi.zero_apply]
    simp only [map_sum, map_smul, ← chiBasis_apply hζ, (chiBasis hζ).repr_self,
      FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h1
    have hinj : Function.Injective (fun d : C ↦ (d.val : ZMod q)) :=
      fun _ _ h ↦ Subtype.ext (Units.ext h)
    simpa [hinj.eq_iff] using h1
  have hsp : ⊤ ≤ Submodule.span L (Set.range v) := by
    rw [top_le_iff, eq_top_iff]; rintro ⟨f, hf⟩ _
    have hf' := eq_sum_unitSpan hζ C f ((mem_unitSpan_iff hζ C f).mp hf)
    have hf_eq : (⟨f, hf⟩ : unitSpan ζ C) =
      ∑ c : C, (chiBasis hζ).repr f (c.val : ZMod q) • v c := by
      apply Subtype.ext
      ext x
      change f x = _
      conv_lhs => rw [hf']
      rw [Finset.sum_coe_sort_eq_attach C, ← Finset.sum_attach C
        (fun c : (ZMod q)ˣ ↦ (chiBasis hζ).repr f (c : ZMod q) • chiVec ζ (c : ZMod q))]
      simp [v]
    rw [hf_eq]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  exact Module.Basis.mk hli hsp

/-- Coercion of a basis vector of `Equiv.Perm.PrimeDegree.unitSpan ζ C` to a function on
$\mathrm{ZMod}\,q$. -/
@[simp, grind =]
lemma unitSpanBasis_apply {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (C : Finset (ZMod q)ˣ) (c : C) :
    ((unitSpanBasis hζ C c : unitSpan ζ C) : ZMod q → L) = chiVec ζ (c.val : ZMod q) := by
  rw [unitSpanBasis, Module.Basis.coe_mk]

private lemma finrank_unitSpan {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (C : Finset (ZMod q)ˣ) :
    Module.finrank L (unitSpan ζ C) = C.card := by
  rw [Module.finrank_eq_card_basis (unitSpanBasis hζ C), Fintype.card_coe]

private lemma unitSpan_mono {q : ℕ} {L : Type*} [Field L] (ζ : L)
    {C₁ C₂ : Finset (ZMod q)ˣ} (h : C₁ ⊆ C₂) : unitSpan ζ C₁ ≤ unitSpan ζ C₂ :=
  Submodule.span_mono (fun _ ⟨c, hc⟩ ↦ ⟨⟨c.val, h c.property⟩, hc⟩)

private lemma subset_of_unitSpan_le {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) {C₁ C₂ : Finset (ZMod q)ˣ}
    (h : unitSpan ζ C₁ ≤ unitSpan ζ C₂) : C₁ ⊆ C₂ := fun c hc ↦ by
  have hrep : (chiBasis hζ).repr (chiVec ζ (c : ZMod q)) (c : ZMod q) ≠ 0 := by
    rw [← chiBasis_apply hζ (c : ZMod q), (chiBasis hζ).repr_self]; simp
  obtain ⟨c', hc', heq⟩ := (mem_unitSpan_iff hζ C₂ _).mp
    (h (Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩)) (c : ZMod q) hrep
  rwa [Units.ext heq] at hc'

/-- Intersection of character spans corresponds to intersection of unit subsets. -/
lemma unitSpan_inf {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (C₁ C₂ : Finset (ZMod q)ˣ) :
    unitSpan ζ C₁ ⊓ unitSpan ζ C₂ = unitSpan ζ (C₁ ∩ C₂) := by
  classical
  ext f; simp only [Submodule.mem_inf, mem_unitSpan_iff hζ, Finset.mem_inter]
  refine ⟨fun ⟨h₁, h₂⟩ d hd ↦ ?_,
    fun h ↦ ⟨fun d hd ↦ let ⟨c, ⟨hc₁, _⟩, heq⟩ := h d hd; ⟨c, hc₁, heq⟩,
      fun d hd ↦ let ⟨c, ⟨_, hc₂⟩, heq⟩ := h d hd; ⟨c, hc₂, heq⟩⟩⟩
  obtain ⟨c₁, hc₁, rfl⟩ := h₁ d hd; obtain ⟨c₂, hc₂, heq⟩ := h₂ (c₁ : ZMod q) hd
  exact ⟨c₁, ⟨hc₁, Units.ext heq ▸ hc₂⟩, rfl⟩

private lemma mem_unitSpan_univ_iff {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (f : ZMod q → L) :
    f ∈ unitSpan ζ (Finset.univ : Finset (ZMod q)ˣ) ↔ ∑ x : ZMod q, f x = 0 := by
  have h0 : (chiBasis hζ).repr f 0 = (1 / (q : L)) * ∑ x : ZMod q, f x := by
    simp [chiBasis_repr]
  have hq0 : (1 / (q : L)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)
  rw [mem_unitSpan_iff hζ]
  refine ⟨fun h ↦ ?_, fun hsum d hd ↦ ?_⟩
  · by_contra hne
    obtain ⟨c, _, hc0⟩ := h 0 (by rw [h0]; exact mul_ne_zero hq0 hne)
    exact c.ne_zero hc0
  · have hd0 : d ≠ 0 := by rintro rfl; rw [h0, hsum, mul_zero] at hd; exact hd rfl
    exact ⟨Units.mk0 d hd0, Finset.mem_univ _, rfl⟩

/-- The augmentation submodule spanned by all nontrivial character vectors is
$\mathrm{Sym}(\mathrm{ZMod}\,q)$-invariant. -/
lemma permAct_mem_unitSpan_univ {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (g : Equiv.Perm (ZMod q)) {f : ZMod q → L}
    (hf : f ∈ unitSpan ζ (Finset.univ : Finset (ZMod q)ˣ)) :
    permAct g f ∈ unitSpan ζ (Finset.univ : Finset (ZMod q)ˣ) := by
  rw [mem_unitSpan_univ_iff hζ] at hf ⊢; exact (Fintype.sum_equiv g⁻¹ _ _ fun _ ↦ rfl).trans hf

private lemma exists_unitSpan_of_addLeft_invariant {q : ℕ} [Fact q.Prime]
    {L : Type*} [Field L] [CharZero L] {ζ : L} (hζ : IsPrimitiveRoot ζ q)
    (U : Submodule L (ZMod q → L)) (hU_le : U ≤ unitSpan ζ (Finset.univ : Finset (ZMod q)ˣ))
    (hU_inv : ∀ v ∈ U, permAct (Equiv.addLeft (1 : ZMod q)) v ∈ U) :
    ∃ C : Finset (ZMod q)ˣ, U = unitSpan ζ C := by
  classical
  let C : Finset (ZMod q)ˣ :=
    Finset.univ.filter (fun c : (ZMod q)ˣ ↦ chiVec ζ (c : ZMod q) ∈ U)
  refine ⟨C, le_antisymm ?_
    (Submodule.span_le.mpr fun _ ⟨c, hc⟩ ↦ hc ▸ (Finset.mem_filter.mp c.property).2)⟩
  suffices hkey : ∀ (n : ℕ) (v : ZMod q → L), v ∈ U →
      (Finset.univ.filter (fun c : (ZMod q)ˣ ↦ (chiBasis hζ).repr v (c : ZMod q) ≠ 0)).card ≤ n →
      ∀ c₀ : (ZMod q)ˣ, (chiBasis hζ).repr v (c₀ : ZMod q) ≠ 0 →
        chiVec ζ (c₀ : ZMod q) ∈ U by
    intro v hv; rw [mem_unitSpan_iff hζ]; intro d hd
    obtain ⟨c₀, _, rfl⟩ := (mem_unitSpan_iff hζ Finset.univ v).mp (hU_le hv) d hd
    exact ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkey _ v hv le_rfl c₀ hd⟩, rfl⟩
  intro n
  induction n with
  | zero =>
    intro v _ hcard c₀ hc₀
    have hpos : 0 < (Finset.univ.filter
        (fun c : (ZMod q)ˣ ↦ (chiBasis hζ).repr v (c : ZMod q) ≠ 0)).card :=
      Finset.card_pos.mpr ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀⟩⟩
    omega
  | succ n ih =>
    intro v hv hcard c₀ hc₀
    let S := Finset.univ.filter (fun c : (ZMod q)ˣ ↦ (chiBasis hζ).repr v (c : ZMod q) ≠ 0)
    by_cases hex : ∃ c₁ ∈ S, c₁ ≠ c₀
    · obtain ⟨c₁, hc₁S, hc₁ne⟩ := hex
      let v' : ZMod q → L :=
        permAct (Equiv.addLeft (1 : ZMod q)) v - (ζ ^ (-(c₁ : ZMod q)).val) • v
      have hv'U : v' ∈ U := U.sub_mem (hU_inv v hv) (U.smul_mem _ hv)
      have hrepr : ∀ d : ZMod q, (chiBasis hζ).repr v' d =
          (ζ ^ (-d).val - ζ ^ (-(c₁ : ZMod q)).val) * (chiBasis hζ).repr v d := fun d ↦ by
        have hv_eq : v = ∑ x : ZMod q, (chiBasis hζ).repr v x • chiVec ζ x := by
          conv_lhs => rw [← (chiBasis hζ).sum_repr v]; simp [chiBasis_apply]
        have hv'_eq : v' = ∑ x : ZMod q,
            ((ζ ^ (-x).val - ζ ^ (-(c₁ : ZMod q)).val) * (chiBasis hζ).repr v x) •
              chiVec ζ x := by
          dsimp only [v']; conv_lhs => rw [hv_eq, map_sum]
          simp_rw [map_smul, permAct_addLeft_one hζ, Finset.smul_sum, ← Finset.sum_sub_distrib,
            smul_smul, ← sub_smul]
          exact Finset.sum_congr rfl fun x _ ↦ by congr 1; ring
        rw [hv'_eq, map_sum]
        simp only [map_smul, ← chiBasis_apply hζ, (chiBasis hζ).repr_self,
          FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, reduceIte]
      have hsub : Finset.univ.filter
          (fun c : (ZMod q)ˣ ↦ (chiBasis hζ).repr v' (c : ZMod q) ≠ 0) ⊆ S.erase c₁ := by
        intro c hc; rw [Finset.mem_filter, hrepr] at hc
        refine Finset.mem_erase.mpr
          ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hc.2⟩⟩
        rintro rfl; simp at hc
      have hcard' : (Finset.univ.filter
          (fun c : (ZMod q)ˣ ↦ (chiBasis hζ).repr v' (c : ZMod q) ≠ 0)).card ≤ n := by
        have hle1 := Finset.card_le_card hsub
        have hle2 : (S.erase c₁).card = S.card - 1 := Finset.card_erase_of_mem hc₁S
        have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨c₁, hc₁S⟩
        have hcardS : S.card ≤ n + 1 := hcard
        omega
      have hc₀' : (chiBasis hζ).repr v' (c₀ : ZMod q) ≠ 0 := by
        rw [hrepr]
        exact mul_ne_zero (sub_ne_zero.mpr fun heq ↦
          hc₁ne (Units.ext (zeta_neg_injective hζ heq).symm)) hc₀
      exact ih v' hv'U hcard' c₀ hc₀'
    · push Not at hex
      have hv_eq : v = (chiBasis hζ).repr v (c₀ : ZMod q) • chiVec ζ (c₀ : ZMod q) := by
        conv_lhs => rw [← (chiBasis hζ).sum_repr v]; simp only [chiBasis_apply]
        refine Finset.sum_eq_single (c₀ : ZMod q) (fun d _ hd ↦ ?_)
          (fun h ↦ (h (Finset.mem_univ _)).elim)
        by_cases hd0 : (chiBasis hζ).repr v d = 0
        · simp [hd0]
        · obtain ⟨c₁, _, rfl⟩ := (mem_unitSpan_iff hζ Finset.univ v).mp (hU_le hv) d hd0
          exact (hd (congrArg Units.val
            (hex c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0⟩)))).elim
      have hchi : chiVec ζ (c₀ : ZMod q) = ((chiBasis hζ).repr v (c₀ : ZMod q))⁻¹ • v := by
        nth_rw 2 [hv_eq]
        rw [smul_smul, inv_mul_cancel₀ hc₀, one_smul]
      rw [hchi]; exact U.smul_mem _ hv

private def galAct {q : ℕ} {L : Type*} [Field L] (τ : L ≃+* L) (f : ZMod q → L) : ZMod q → L :=
  fun x ↦ τ (f x)

private lemma galAct_chiVec {q : ℕ} [NeZero q] {L : Type*} [Field L] {ζ : L} (hζ : ζ ^ q = 1)
    (τ : L ≃+* L) (u : (ZMod q)ˣ) (hτ : τ ζ = ζ ^ (u : ZMod q).val) (c : ZMod q) :
    galAct τ (chiVec ζ c) = chiVec ζ ((u : ZMod q) * c) := by
  ext x; simp only [galAct, chiVec_apply, map_pow, hτ, ← pow_mul]
  rw [← zmod_pow_val_eq hζ ((u : ZMod q).val * (c * x).val)]
  congr 2; simp only [Nat.cast_mul, ZMod.natCast_zmod_val]; ring

/-- Galois automorphisms transport $A'$-invariant character spans to $A'$-invariant character
spans on translated cosets. -/
lemma unitSpan_invariant_image_of_gal {q : ℕ} [Fact q.Prime] {L : Type*} [Field L]
    [CharZero L] [Algebra ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ q)
    (A' : Subgroup (Equiv.Perm (ZMod q))) (C : Finset (ZMod q)ˣ)
    (hC : ∀ g : A', ∀ v ∈ unitSpan ζ C, permAct g.val v ∈ unitSpan ζ C)
    (u : (ZMod q)ˣ) (τ : L ≃ₐ[ℚ] L) (hτ : τ ζ = ζ ^ (u : ZMod q).val) :
    ∀ g : A', ∀ v ∈ unitSpan ζ (C.image (u * ·)),
      permAct g.val v ∈ unitSpan ζ (C.image (u * ·)) := by
  classical
  intro g v hv
  induction hv using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c₀, hc₀C, hc_eq⟩ := Finset.mem_image.mp c.property
    have hcc : (c.val : ZMod q) = ((u * c₀ : (ZMod q)ˣ) : ZMod q) := congrArg Units.val hc_eq.symm
    dsimp only
    rw [hcc]
    have heq := eq_sum_unitSpan hζ C _ ((mem_unitSpan_iff hζ C _).mp
      (hC g _ (Submodule.subset_span ⟨⟨c₀, hc₀C⟩, rfl⟩)))
    have hgal : permAct g.val (chiVec ζ ((u * c₀ : (ZMod q)ˣ) : ZMod q)) =
        ∑ d ∈ C, τ ((chiBasis hζ).repr (permAct g.val (chiVec ζ (c₀ : ZMod q))) (d : ZMod q)) •
          chiVec ζ ((u * d : (ZMod q)ˣ) : ZMod q) := by
      rw [Units.val_mul, ← galAct_chiVec hζ.pow_eq_one τ.toRingEquiv u hτ (c₀ : ZMod q)]
      have hcomm : permAct g.val (galAct τ.toRingEquiv (chiVec ζ (c₀ : ZMod q))) =
          galAct τ.toRingEquiv (permAct g.val (chiVec ζ (c₀ : ZMod q))) := rfl
      conv_lhs => rw [hcomm, heq]
      ext x
      simp only [galAct, AlgEquiv.coe_toRingEquiv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        map_sum, map_mul, ← galAct_chiVec hζ.pow_eq_one τ.toRingEquiv u hτ, Units.val_mul]
    rw [hgal]; exact Submodule.sum_mem _ fun d hd ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨u * d, Finset.mem_image_of_mem _ hd⟩, rfl⟩)
  | zero => simp
  | add _ _ _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul _ _ _ ihx => rw [map_smul]; exact Submodule.smul_mem _ _ ihx

end CyclotomicPermutationModule

section CharacterOrthogonality

/-- Character value $\psi_C(g)$ of the permutation action on
`Equiv.Perm.PrimeDegree.unitSpan ζ C`. -/
noncomputable def psi {q : ℕ} [NeZero q] {L : Type*} [Field L] (ζ : L)
    (C : Finset (ZMod q)ˣ) (g : Equiv.Perm (ZMod q)) : L :=
  (1 / (q : L)) * ∑ c ∈ C, ∑ x : ZMod q, ζ ^ (((g⁻¹ x - x) * (c : ZMod q)).val)

/-- Explicit sum formula for `Equiv.Perm.PrimeDegree.psi`. -/
lemma psi_def {q : ℕ} [NeZero q] {L : Type*} [Field L] (ζ : L)
    (C : Finset (ZMod q)ˣ) (g : Equiv.Perm (ZMod q)) :
    psi ζ C g =
      (1 / (q : L)) * ∑ c ∈ C, ∑ x : ZMod q, ζ ^ (((g⁻¹ x - x) * (c : ZMod q)).val) := by rfl

/-- Evaluation of `Equiv.Perm.PrimeDegree.psi` at the identity permutation. -/
@[simp, grind =]
lemma psi_one {q : ℕ} [NeZero q] {L : Type*} [Field L] [CharZero L] (ζ : L)
    (C : Finset (ZMod q)ˣ) :
    psi ζ C 1 = (C.card : L) := by
  have hq0 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp only [psi, inv_one, Equiv.Perm.one_apply, sub_self, zero_mul, ZMod.val_zero, pow_zero,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

private lemma gal_map_psi {q : ℕ} [NeZero q] {L : Type*} [Field L] [Algebra ℚ L]
    {ζ : L} (hζ : ζ ^ q = 1) (τ : L ≃ₐ[ℚ] L) (u : (ZMod q)ˣ)
    (hτ : τ ζ = ζ ^ (u : ZMod q).val) (C : Finset (ZMod q)ˣ) (g : Equiv.Perm (ZMod q)) :
    τ (psi ζ C g) = psi ζ (C.image (u * ·)) g := by
  classical
  have hτ_pow : ∀ a : ZMod q, τ (ζ ^ a.val) = ζ ^ ((u : ZMod q) * a).val := fun a ↦ by
    rw [map_pow, hτ, ← pow_mul, ← zmod_pow_val_eq hζ]
    congr 2; simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  simp only [psi, map_mul, map_div₀, map_one, map_natCast, map_sum, hτ_pow]
  congr 1; rw [Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel h)]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦
    by congr 2; simp only [Units.val_mul]; ring

/-- Partition identity $1 + \sum_i \psi_{P_i}(g) = |\mathrm{Fix}(g)|$ for any partition of
$(\mathrm{ZMod}\,q)^\times$. -/
lemma sum_psi_partition_eq_card_fixedPoints {q : ℕ} [Fact q.Prime]
    {L : Type*} [Field L] [CharZero L] {ζ : L} (hζ : IsPrimitiveRoot ζ q)
    {ι : Type*} [Fintype ι] (P : ι → Finset (ZMod q)ˣ)
    (hdisj : Pairwise (fun i j ↦ _root_.Disjoint (P i) (P j)))
    (huniv : Finset.univ.biUnion P = Finset.univ) (g : Equiv.Perm (ZMod q)) :
    1 + ∑ i : ι, psi ζ (P i) g = ((Finset.univ.filter (fun x : ZMod q ↦ g x = x)).card : L) := by
  classical
  have hq0 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hpart : (∑ i : ι, ∑ c ∈ P i, ∑ x : ZMod q, ζ ^ (((g⁻¹ x - x) * (c : ZMod q)).val)) =
      ∑ x : ZMod q, ∑ c : (ZMod q)ˣ, ζ ^ (((g⁻¹ x - x) * (c : ZMod q)).val) := by
    rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij), huniv, Finset.sum_comm]
  have hinner : ∀ x : ZMod q, (∑ c : (ZMod q)ˣ, ζ ^ (((g⁻¹ x - x) * (c : ZMod q)).val)) =
      (if g x = x then (q : L) else 0) - 1 := fun x ↦ by
    have hsplit := sum_units_zmod_eq_sub_zero (fun c : ZMod q ↦ ζ ^ (((g⁻¹ x - x) * c).val))
    have hfull := sum_zmod_pow_mul_eq hζ (g⁻¹ x - x)
    have hiff : (g⁻¹ x - x = 0) ↔ (g x = x) := by
      rw [sub_eq_zero, Equiv.Perm.inv_eq_iff_eq, eq_comm]
    have hite : (if g⁻¹ x - x = 0 then (q : L) else 0) = (if g x = x then (q : L) else 0) := by
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 (hiff.mp h1)).elim
      · exact (h1 (hiff.mpr h2)).elim
      · rfl
    simp only [mul_zero, ZMod.val_zero, pow_zero] at hsplit; rw [hsplit, hfull, hite]
  have hsum_psi : ∑ i : ι, psi ζ (P i) g =
      (1 / (q : L)) * ∑ i : ι, ∑ c ∈ P i, ∑ x : ZMod q, ζ ^ (((g⁻¹ x - x) * (c : ZMod q)).val) :=
    by simp [psi, Finset.mul_sum]
  rw [hsum_psi, hpart]; simp_rw [hinner, Finset.sum_sub_distrib]
  have hcard : (∑ x : ZMod q, if g x = x then (q : L) else 0) =
      ((Finset.univ.filter (fun x : ZMod q ↦ g x = x)).card : L) * (q : L) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hcard]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp; ring

/-- Restriction of `Equiv.Perm.PrimeDegree.permAct g.1` to an invariant character span
`Equiv.Perm.PrimeDegree.unitSpan ζ C`. -/
def restrictPermAct {q : ℕ} {L : Type*} [Field L] (ζ : L)
    (A' : Subgroup (Equiv.Perm (ZMod q))) (C : Finset (ZMod q)ˣ)
    (hC : ∀ g : A', ∀ v ∈ unitSpan ζ C, permAct g.val v ∈ unitSpan ζ C)
    (g : A') : unitSpan ζ C →ₗ[L] unitSpan ζ C :=
  (permAct g.val).restrict (fun _ hv ↦ hC g _ hv)

/-- Coercion of `Equiv.Perm.PrimeDegree.restrictPermAct` applied to a vector in `unitSpan ζ C`. -/
@[simp, grind =]
lemma restrictPermAct_apply_coe {q : ℕ} {L : Type*} [Field L] (ζ : L)
    (A' : Subgroup (Equiv.Perm (ZMod q))) (C : Finset (ZMod q)ˣ)
    (hC : ∀ g : A', ∀ v ∈ unitSpan ζ C, permAct g.val v ∈ unitSpan ζ C)
    (g : A') (v : unitSpan ζ C) :
    ((restrictPermAct ζ A' C hC g v : unitSpan ζ C) : ZMod q → L) = permAct g.val v.val := by rfl

/-- Identity law for `Equiv.Perm.PrimeDegree.restrictPermAct`. -/
lemma restrictPermAct_one {q : ℕ} {L : Type*} [Field L] (ζ : L)
    (A' : Subgroup (Equiv.Perm (ZMod q))) (C : Finset (ZMod q)ˣ)
    (hC : ∀ g : A', ∀ v ∈ unitSpan ζ C, permAct g.val v ∈ unitSpan ζ C) :
    restrictPermAct ζ A' C hC 1 = LinearMap.id := by ext v x; simp

/-- Multiplicativity law for `Equiv.Perm.PrimeDegree.restrictPermAct`. -/
lemma restrictPermAct_mul {q : ℕ} {L : Type*} [Field L] (ζ : L)
    (A' : Subgroup (Equiv.Perm (ZMod q))) (C : Finset (ZMod q)ˣ)
    (hC : ∀ g : A', ∀ v ∈ unitSpan ζ C, permAct g.val v ∈ unitSpan ζ C) (g h : A') :
    restrictPermAct ζ A' C hC (g * h) =
      restrictPermAct ζ A' C hC g ∘ₗ restrictPermAct ζ A' C hC h := by
  ext v x; simp

/-- Trace of `Equiv.Perm.PrimeDegree.restrictPermAct` equals `Equiv.Perm.PrimeDegree.psi`. -/
lemma trace_restrictPermAct_eq_psi {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ q) (A' : Subgroup (Equiv.Perm (ZMod q)))
    (C : Finset (ZMod q)ˣ) (hC : ∀ g : A', ∀ v ∈ unitSpan ζ C, permAct g.val v ∈ unitSpan ζ C)
    (g : A') : (restrictPermAct ζ A' C hC g).trace L (unitSpan ζ C) = psi ζ C g.val := by
  classical
  let b : Module.Basis C L (unitSpan ζ C) := unitSpanBasis hζ C
  rw [LinearMap.trace_eq_matrix_trace L b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  have hdiag : ∀ c : C, b.repr (restrictPermAct ζ A' C hC g (b c)) c =
      (1 / (q : L)) * ∑ x : ZMod q, ζ ^ (((g.val⁻¹ x - x) * (c.val : ZMod q)).val) := fun c ↦ by
    have hval : ((restrictPermAct ζ A' C hC g (b c) : unitSpan ζ C) : ZMod q → L) =
        ∑ d : C, b.repr (restrictPermAct ζ A' C hC g (b c)) d • chiVec ζ (d.val : ZMod q) := by
      conv_lhs => rw [← b.sum_repr (restrictPermAct ζ A' C hC g (b c))]
      simp only [Submodule.coe_sum, SetLike.val_smul, b, unitSpanBasis_apply]
    have h1 : ((restrictPermAct ζ A' C hC g (b c) : unitSpan ζ C) : ZMod q → L) =
        permAct g.val (chiVec ζ (c.val : ZMod q)) := by simp [b, unitSpanBasis_apply]
    have hrepr_eq : b.repr (restrictPermAct ζ A' C hC g (b c)) c =
        (chiBasis hζ).repr (permAct g.val (chiVec ζ (c.val : ZMod q))) (c.val : ZMod q) := by
      have hcongr := congrArg (fun u : ZMod q → L ↦ (chiBasis hζ).repr u (c.val : ZMod q))
        (hval.symm.trans h1)
      simp only [map_sum, map_smul, ← chiBasis_apply hζ, (chiBasis hζ).repr_self,
        FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hcongr
      have hinj : Function.Injective (fun d : C ↦ (d.val : ZMod q)) :=
        fun _ _ h ↦ Subtype.ext (Units.ext h)
      simpa [hinj.eq_iff, chiBasis_apply] using hcongr
    rw [hrepr_eq, chiBasis_repr]
    exact congrArg _ (Finset.sum_congr rfl fun x _ ↦
      by simp only [permAct_apply, chiVec, ← zmod_pow_add hζ.pow_eq_one]; ring_nf)
  simp_rw [hdiag]
  rw [Finset.sum_coe_sort C
    (fun c : (ZMod q)ˣ ↦ (1 / (q : L)) * ∑ x : ZMod q, ζ ^ (((g.val⁻¹ x - x) * (c : ZMod q)).val)),
    ← Finset.mul_sum, psi]

private lemma psi_conj_eq_psi_inv {q : ℕ} [NeZero q] {L : Type*} [Field L] [Algebra ℚ L]
    {ζ : L} (hζ : ζ ^ q = 1) (σ : L ≃ₐ[ℚ] L) (hσ : σ ζ = (ζ ^ (1 : ZMod q).val)⁻¹)
    (C : Finset (ZMod q)ˣ) (g : Equiv.Perm (ZMod q)) : σ (psi ζ C g) = psi ζ C g⁻¹ := by
  have hσ_pow : ∀ a : ZMod q, σ (ζ ^ a.val) = ζ ^ (-a).val := fun a ↦ by
    rw [map_pow, hσ, ← Nat.cast_one, zmod_pow_val_eq hζ 1, pow_one, inv_pow, zmod_pow_neg hζ]
  simp only [psi, map_mul, map_div₀, map_one, map_natCast, map_sum]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  refine Fintype.sum_equiv (g⁻¹ : ZMod q ≃ ZMod q) _ _ fun x ↦ ?_
  rw [hσ_pow, inv_inv, Equiv.Perm.inv_def]; simp only [g.apply_symm_apply]; congr 2; ring

private lemma off_diag_repr_eq_zero_of_comm_addLeft {q : ℕ} [Fact q.Prime]
    {L : Type*} [Field L] [CharZero L] {ζ : L} (hζ : IsPrimitiveRoot ζ q)
    (A' : Subgroup (Equiv.Perm (ZMod q))) (htA' : Equiv.addLeft (1 : ZMod q) ∈ A')
    {C₁ C₂ : Finset (ZMod q)ˣ}
    (hC₁ : ∀ g : A', ∀ v ∈ unitSpan ζ C₁, permAct g.val v ∈ unitSpan ζ C₁)
    (hC₂ : ∀ g : A', ∀ v ∈ unitSpan ζ C₂, permAct g.val v ∈ unitSpan ζ C₂)
    (F : unitSpan ζ C₂ →ₗ[L] unitSpan ζ C₁)
    (hF : ∀ g : A', restrictPermAct ζ A' C₁ hC₁ g ∘ₗ F = F ∘ₗ restrictPermAct ζ A' C₂ hC₂ g)
    (c₁ : C₁) (c₂ : C₂) (hne : c₁.val ≠ c₂.val) :
    (unitSpanBasis hζ C₁).repr (F (unitSpanBasis hζ C₂ c₂)) c₁ = 0 := by
  classical
  let t₀ : A' := ⟨Equiv.addLeft (1 : ZMod q), htA'⟩
  have ht_comm : restrictPermAct ζ A' C₁ hC₁ t₀ (F (unitSpanBasis hζ C₂ c₂)) =
      (ζ ^ (-(c₂.val : ZMod q)).val) • F (unitSpanBasis hζ C₂ c₂) := by
    have h1 := LinearMap.congr_fun (hF t₀) (unitSpanBasis hζ C₂ c₂)
    simp only [LinearMap.comp_apply] at h1; rw [h1]
    have h2 : restrictPermAct ζ A' C₂ hC₂ t₀ (unitSpanBasis hζ C₂ c₂) =
        (ζ ^ (-(c₂.val : ZMod q)).val) • unitSpanBasis hζ C₂ c₂ := by
      ext x
      rw [SetLike.val_smul, restrictPermAct_apply_coe, unitSpanBasis_apply, permAct_addLeft_one hζ]
    rw [h2, map_smul]
  have hval : ((F (unitSpanBasis hζ C₂ c₂) : unitSpan ζ C₁) : ZMod q → L) =
      ∑ d : C₁, (unitSpanBasis hζ C₁).repr (F (unitSpanBasis hζ C₂ c₂)) d •
        chiVec ζ (d.val : ZMod q) := by
    conv_lhs => rw [← (unitSpanBasis hζ C₁).sum_repr (F (unitSpanBasis hζ C₂ c₂))]
    simp [unitSpanBasis_apply]
  have hdiff : ∑ d : C₁,
      ((ζ ^ (-(d.val : ZMod q)).val - ζ ^ (-(c₂.val : ZMod q)).val) *
        (unitSpanBasis hζ C₁).repr (F (unitSpanBasis hζ C₂ c₂)) d) •
          chiVec ζ (d.val : ZMod q) = 0 := by
    have h0 : ((restrictPermAct ζ A' C₁ hC₁ t₀ (F (unitSpanBasis hζ C₂ c₂)) -
        (ζ ^ (-(c₂.val : ZMod q)).val) • F (unitSpanBasis hζ C₂ c₂) : unitSpan ζ C₁) :
          ZMod q → L) = 0 := by
      rw [ht_comm, sub_self, ZeroMemClass.coe_zero]
    rw [Submodule.coe_sub, SetLike.val_smul, restrictPermAct_apply_coe, hval, map_sum,
      Finset.smul_sum, ← Finset.sum_sub_distrib] at h0
    convert h0 using 2 with d _
    rw [map_smul, permAct_addLeft_one hζ, smul_smul, smul_smul, ← sub_smul]; congr 1; ring
  have h1 : (chiBasis hζ).repr (∑ d : C₁,
      ((ζ ^ (-(d.val : ZMod q)).val - ζ ^ (-(c₂.val : ZMod q)).val) *
        (unitSpanBasis hζ C₁).repr (F (unitSpanBasis hζ C₂ c₂)) d) •
        chiVec ζ (d.val : ZMod q)) (c₁.val : ZMod q) = 0 := by
    rw [hdiff, map_zero, FunLike.coe_zero, Pi.zero_apply]
  simp only [map_sum, map_smul, ← chiBasis_apply hζ, (chiBasis hζ).repr_self,
    FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h1
  have hinj : Function.Injective (fun d : C₁ ↦ (d.val : ZMod q)) :=
    fun _ _ h ↦ Subtype.ext (Units.ext h)
  simp only [hinj.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, reduceIte, mul_eq_zero] at h1
  exact h1.resolve_left (sub_ne_zero.mpr fun heq ↦ hne (Units.ext (zeta_neg_injective hζ heq)))

/-- Any $A'$-equivariant linear map between character spans over disjoint subsets of
$(\mathrm{ZMod}\,q)^\times$ vanishes when $A'$ contains the unit translation. -/
lemma schur_hom_eq_zero_of_disjoint {q : ℕ} [Fact q.Prime]
    {L : Type*} [Field L] [CharZero L] {ζ : L} (hζ : IsPrimitiveRoot ζ q)
    (A' : Subgroup (Equiv.Perm (ZMod q))) (htA' : Equiv.addLeft (1 : ZMod q) ∈ A')
    {C₁ C₂ : Finset (ZMod q)ˣ}
    (hC₁ : ∀ g : A', ∀ v ∈ unitSpan ζ C₁, permAct g.val v ∈ unitSpan ζ C₁)
    (hC₂ : ∀ g : A', ∀ v ∈ unitSpan ζ C₂, permAct g.val v ∈ unitSpan ζ C₂)
    (hdisj : _root_.Disjoint C₁ C₂) (F : unitSpan ζ C₂ →ₗ[L] unitSpan ζ C₁)
    (hF : ∀ g : A', restrictPermAct ζ A' C₁ hC₁ g ∘ₗ F = F ∘ₗ restrictPermAct ζ A' C₂ hC₂ g) :
    F = 0 := by
  classical
  apply Module.Basis.ext (unitSpanBasis hζ C₂); intro c₂
  rw [← (unitSpanBasis hζ C₁).sum_repr (F (unitSpanBasis hζ C₂ c₂))]
  have hcoeff : ∀ c₁ : C₁, (unitSpanBasis hζ C₁).repr (F (unitSpanBasis hζ C₂ c₂)) c₁ = 0 :=
    fun c₁ ↦ off_diag_repr_eq_zero_of_comm_addLeft hζ A' htA' hC₁ hC₂ F hF c₁ c₂
      (fun h ↦ Finset.disjoint_left.mp hdisj c₁.property (h ▸ c₂.property))
  simp [hcoeff]

/-- Schur's lemma for minimal $A'$-invariant character spans containing the unit translation. -/
lemma schur_hom_eq_smul_id_of_minimal {q : ℕ} [Fact q.Prime]
    {L : Type*} [Field L] [CharZero L] {ζ : L} (hζ : IsPrimitiveRoot ζ q)
    (A' : Subgroup (Equiv.Perm (ZMod q))) (htA' : Equiv.addLeft (1 : ZMod q) ∈ A')
    {C : Finset (ZMod q)ˣ} (hCne : C.Nonempty)
    (hC : ∀ g : A', ∀ v ∈ unitSpan ζ C, permAct g.val v ∈ unitSpan ζ C)
    (hCmin : ∀ C' : Finset (ZMod q)ˣ, C'.Nonempty →
      (∀ g : A', ∀ v ∈ unitSpan ζ C', permAct g.val v ∈ unitSpan ζ C') → C.card ≤ C'.card)
    (F : unitSpan ζ C →ₗ[L] unitSpan ζ C)
    (hF : ∀ g : A', restrictPermAct ζ A' C hC g ∘ₗ F = F ∘ₗ restrictPermAct ζ A' C hC g) :
    ∃ α : L, F = α • LinearMap.id := by
  classical
  let t₀ : A' := ⟨Equiv.addLeft (1 : ZMod q), htA'⟩
  obtain ⟨c₀, hc₀⟩ := hCne
  let α : L := (unitSpanBasis hζ C).repr (F (unitSpanBasis hζ C ⟨c₀, hc₀⟩)) ⟨c₀, hc₀⟩
  have hα : F (unitSpanBasis hζ C ⟨c₀, hc₀⟩) = α • unitSpanBasis hζ C ⟨c₀, hc₀⟩ := by
    conv_lhs => rw [← (unitSpanBasis hζ C).sum_repr (F (unitSpanBasis hζ C ⟨c₀, hc₀⟩))]
    refine Finset.sum_eq_single (⟨c₀, hc₀⟩ : C) (fun d _ hdc ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)
    simp [off_diag_repr_eq_zero_of_comm_addLeft hζ A' htA' hC hC F hF d ⟨c₀, hc₀⟩
      (fun h ↦ hdc (Subtype.ext h))]
  refine ⟨α, ?_⟩
  let K : Submodule L (unitSpan ζ C) := LinearMap.ker (F - α • LinearMap.id)
  let U : Submodule L (ZMod q → L) := K.map (unitSpan ζ C).subtype
  have hU_le : U ≤ unitSpan ζ C := by rintro _ ⟨v, _, rfl⟩; exact v.property
  have hK_inv : ∀ g : A', ∀ v ∈ K, restrictPermAct ζ A' C hC g v ∈ K := fun g v hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢
    have h1 := LinearMap.congr_fun (hF g) v; simp only [LinearMap.comp_apply] at h1
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, ← h1, ← map_smul,
      ← map_sub]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv; rw [hv, map_zero]
  obtain ⟨C', hUC'⟩ := exists_unitSpan_of_addLeft_invariant hζ U
    (hU_le.trans (unitSpan_mono ζ (Finset.subset_univ C)))
    (by rintro _ ⟨v, hv, rfl⟩; exact ⟨restrictPermAct ζ A' C hC t₀ v, hK_inv t₀ v hv, rfl⟩)
  have hC'inv : ∀ g : A', ∀ v ∈ unitSpan ζ C', permAct g.val v ∈ unitSpan ζ C' := fun g v hv ↦ by
    rw [← hUC'] at hv ⊢; obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨restrictPermAct ζ A' C hC g w, hK_inv g w hw, rfl⟩
  have hc₀K : unitSpanBasis hζ C ⟨c₀, hc₀⟩ ∈ K := by
    change ((F - α • LinearMap.id : unitSpan ζ C →ₗ[L] unitSpan ζ C)
      (unitSpanBasis hζ C ⟨c₀, hc₀⟩)) = 0
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hα, sub_self]
  have hc₀U : chiVec ζ (c₀ : ZMod q) ∈ U :=
    ⟨unitSpanBasis hζ C ⟨c₀, hc₀⟩, hc₀K, by simp [unitSpanBasis_apply]⟩
  have hc₀C' : c₀ ∈ C' := by
    rw [hUC'] at hc₀U
    obtain ⟨d, hdC', heq⟩ := (mem_unitSpan_iff hζ C' _).mp hc₀U (c₀ : ZMod q)
      (by rw [← chiBasis_apply hζ (c₀ : ZMod q), (chiBasis hζ).repr_self]; simp)
    rwa [Units.ext heq] at hdC'
  have hCeq : C' = C := Finset.eq_of_subset_of_card_le (subset_of_unitSpan_le hζ (hUC' ▸ hU_le))
    (hCmin C' ⟨c₀, hc₀C'⟩ hC'inv)
  ext v; obtain ⟨w, hw, hwv⟩ := (hUC' ▸ hCeq ▸ v.property : (v : ZMod q → L) ∈ U)
  have hv_eq : v = w := Subtype.ext hwv.symm
  have hv0 := LinearMap.mem_ker.mp (hv_eq ▸ hw : v ∈ K)
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv0
  simp [hv0]

private lemma sum_psi_mul_conj_eq_sum_diag {q : ℕ} [Fact q.Prime] {L : Type*} [Field L]
    [CharZero L] [Algebra ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ q)
    (A' : Subgroup (Equiv.Perm (ZMod q))) [Fintype A']
    (σ : L ≃ₐ[ℚ] L) (hσ : σ ζ = (ζ ^ (1 : ZMod q).val)⁻¹) (C₁ C₂ : Finset (ZMod q)ˣ)
    (hC₁ : ∀ g : A', ∀ v ∈ unitSpan ζ C₁, permAct g.val v ∈ unitSpan ζ C₁)
    (hC₂ : ∀ g : A', ∀ v ∈ unitSpan ζ C₂, permAct g.val v ∈ unitSpan ζ C₂) :
    (∑ g : A', psi ζ C₁ g.val * σ (psi ζ C₂ g.val)) =
      ∑ c₁ : C₁, ∑ c₂ : C₂,
        ∑ g : A', (unitSpanBasis hζ C₁).repr
            (restrictPermAct ζ A' C₁ hC₁ g (unitSpanBasis hζ C₁ c₁)) c₁ *
          (unitSpanBasis hζ C₂).repr
            (restrictPermAct ζ A' C₂ hC₂ g⁻¹ (unitSpanBasis hζ C₂ c₂)) c₂ := by
  classical
  let b₁ : Module.Basis C₁ L (unitSpan ζ C₁) := unitSpanBasis hζ C₁
  let b₂ : Module.Basis C₂ L (unitSpan ζ C₂) := unitSpanBasis hζ C₂
  have htr₁ : ∀ g : A',
      psi ζ C₁ g.val = ∑ c₁ : C₁, b₁.repr (restrictPermAct ζ A' C₁ hC₁ g (b₁ c₁)) c₁ := fun g ↦ by
    rw [← trace_restrictPermAct_eq_psi hζ A' C₁ hC₁ g, LinearMap.trace_eq_matrix_trace L b₁]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  have htr₂ : ∀ g : A',
      σ (psi ζ C₂ g.val) = ∑ c₂ : C₂, b₂.repr (restrictPermAct ζ A' C₂ hC₂ g⁻¹ (b₂ c₂)) c₂ :=
    fun g ↦ by
      rw [psi_conj_eq_psi_inv hζ.pow_eq_one σ hσ C₂ g.val, ← Subgroup.coe_inv,
        ← trace_restrictPermAct_eq_psi hζ A' C₂ hC₂ g⁻¹, LinearMap.trace_eq_matrix_trace L b₂]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  simp_rw [htr₁, htr₂, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Orthogonality of characters $\sum_{g \in A'} \psi_{C_1}(g)\,\sigma(\psi_{C_2}(g))$ across
minimal invariant spans. -/
lemma sum_psi_mul_conj_psi {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [CharZero L]
    [Algebra ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ q) (A' : Subgroup (Equiv.Perm (ZMod q)))
    [Fintype A'] (htA' : Equiv.addLeft (1 : ZMod q) ∈ A')
    (σ : L ≃ₐ[ℚ] L) (hσ : σ ζ = (ζ ^ (1 : ZMod q).val)⁻¹)
    {C₁ C₂ : Finset (ZMod q)ˣ} (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty)
    (hC₁ : ∀ g : A', ∀ v ∈ unitSpan ζ C₁, permAct g.val v ∈ unitSpan ζ C₁)
    (hC₂ : ∀ g : A', ∀ v ∈ unitSpan ζ C₂, permAct g.val v ∈ unitSpan ζ C₂)
    (hC₁min : ∀ C' : Finset (ZMod q)ˣ, C'.Nonempty →
      (∀ g : A', ∀ v ∈ unitSpan ζ C', permAct g.val v ∈ unitSpan ζ C') → C₁.card ≤ C'.card)
    (hdisj_or_eq : _root_.Disjoint C₁ C₂ ∨ C₁ = C₂) :
    ∑ g : A', psi ζ C₁ g.val * σ (psi ζ C₂ g.val) = if C₁ =
      C₂ then (Fintype.card A' : L) else 0 := by
  classical
  let b₁ : Module.Basis C₁ L (unitSpan ζ C₁) := unitSpanBasis hζ C₁
  let b₂ : Module.Basis C₂ L (unitSpan ζ C₂) := unitSpanBasis hζ C₂
  let Φ : (unitSpan ζ C₂ →ₗ[L] unitSpan ζ C₁) →ₗ[L] (unitSpan ζ C₂ →ₗ[L] unitSpan ζ C₁) :=
    { toFun := fun F ↦ ∑ g : A',
        restrictPermAct ζ A' C₁ hC₁ g ∘ₗ F ∘ₗ restrictPermAct ζ A' C₂ hC₂ g⁻¹
      map_add' := fun _ _ ↦ by
        simp only [LinearMap.add_comp, LinearMap.comp_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [LinearMap.smul_comp, LinearMap.comp_smul, Finset.smul_sum, RingHom.id_apply] }
  have hΦ_comm : ∀ (F : unitSpan ζ C₂ →ₗ[L] unitSpan ζ C₁) (h : A'),
      restrictPermAct ζ A' C₁ hC₁ h ∘ₗ Φ F = Φ F ∘ₗ restrictPermAct ζ A' C₂ hC₂ h := fun F h ↦ by
    refine LinearMap.ext fun v ↦ ?_
    change (restrictPermAct ζ A' C₁ hC₁ h)
        ((∑ k : A', restrictPermAct ζ A' C₁ hC₁ k ∘ₗ F ∘ₗ restrictPermAct ζ A' C₂ hC₂ k⁻¹) v) =
      (∑ g : A', restrictPermAct ζ A' C₁ hC₁ g ∘ₗ F ∘ₗ restrictPermAct ζ A' C₂ hC₂ g⁻¹)
        ((restrictPermAct ζ A' C₂ hC₂ h) v)
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h)
      (fun k : A' ↦ restrictPermAct ζ A' C₁ hC₁ h
        (restrictPermAct ζ A' C₁ hC₁ k (F (restrictPermAct ζ A' C₂ hC₂ k⁻¹ v))))
      (fun g : A' ↦ restrictPermAct ζ A' C₁ hC₁ g
        (F (restrictPermAct ζ A' C₂ hC₂ g⁻¹ (restrictPermAct ζ A' C₂ hC₂ h v))))
      fun k ↦ ?_
    have hmul : ((Equiv.mulLeft h) k)⁻¹ * h = k⁻¹ := by
      change (h * k)⁻¹ * h = k⁻¹
      group
    rw [← LinearMap.comp_apply, ← restrictPermAct_mul]
    congr 2
    rw [← LinearMap.comp_apply, ← restrictPermAct_mul, hmul]
  let mkE : C₁ → C₂ → (unitSpan ζ C₂ →ₗ[L] unitSpan ζ C₁) := fun c₁ c₂ ↦
    { toFun := fun v ↦ (b₂.repr v c₂) • b₁ c₁
      map_add' := fun _ _ ↦ by simp [add_smul]
      map_smul' := fun _ _ ↦ by simp [smul_smul] }
  have hmkE_repr : ∀ (c₁ d₁ : C₁) (c₂ d₂ : C₂),
      b₁.repr (mkE c₁ c₂ (b₂ d₂)) d₁ = if d₁ = c₁ ∧ d₂ = c₂ then 1 else 0 := fun c₁ d₁ c₂ d₂ ↦ by
    simp only [mkE, LinearMap.coe_mk, AddHom.coe_mk, b₂.repr_self, Finsupp.single_apply, map_smul,
      b₁.repr_self]
    split_ifs with h1 h2 h2 <;> simp_all
  have hΦ_mkE : ∀ (c₁ : C₁) (c₂ : C₂),
      (∑ g : A', b₁.repr (restrictPermAct ζ A' C₁ hC₁ g (b₁ c₁)) c₁ *
        b₂.repr (restrictPermAct ζ A' C₂ hC₂ g⁻¹ (b₂ c₂)) c₂) =
      b₁.repr (Φ (mkE c₁ c₂) (b₂ c₂)) c₁ := fun c₁ c₂ ↦ by
    change (∑ g : A', b₁.repr (restrictPermAct ζ A' C₁ hC₁ g (b₁ c₁)) c₁ *
        b₂.repr (restrictPermAct ζ A' C₂ hC₂ g⁻¹ (b₂ c₂)) c₂) =
      b₁.repr ((∑ g : A', restrictPermAct ζ A' C₁ hC₁ g ∘ₗ mkE c₁ c₂ ∘ₗ
        restrictPermAct ζ A' C₂ hC₂ g⁻¹) (b₂ c₂)) c₁
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, FunLike.coe_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change b₁.repr (restrictPermAct ζ A' C₁ hC₁ g (b₁ c₁)) c₁ *
        b₂.repr (restrictPermAct ζ A' C₂ hC₂ g⁻¹ (b₂ c₂)) c₂ =
      b₁.repr (restrictPermAct ζ A' C₁ hC₁ g
        ((b₂.repr (restrictPermAct ζ A' C₂ hC₂ g⁻¹ (b₂ c₂)) c₂) • b₁ c₁)) c₁
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, mul_comm]
  rw [sum_psi_mul_conj_eq_sum_diag hζ A' σ hσ C₁ C₂ hC₁ hC₂]
  rcases hdisj_or_eq with hdisj | rfl
  · have hne : C₁ ≠ C₂ := by
      rintro rfl; obtain ⟨c, hc⟩ := hC₁ne; exact Finset.disjoint_left.mp hdisj hc hc
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun c₁ _ ↦ Finset.sum_eq_zero fun c₂ _ ↦ ?_
    change (∑ g : A', b₁.repr (restrictPermAct ζ A' C₁ hC₁ g (b₁ c₁)) c₁ *
      b₂.repr (restrictPermAct ζ A' C₂ hC₂ g⁻¹ (b₂ c₂)) c₂) = 0
    rw [hΦ_mkE, schur_hom_eq_zero_of_disjoint hζ A' htA' hC₁ hC₂ hdisj
      (Φ (mkE c₁ c₂)) (hΦ_comm (mkE c₁ c₂))]
    simp
  · rw [ite_eq_left rfl]
    have hΦ_scalar : ∀ F : unitSpan ζ C₁ →ₗ[L] unitSpan ζ C₁,
        Φ F = (((Fintype.card A' : L) / (C₁.card : L)) * F.trace L (unitSpan ζ C₁)) •
          LinearMap.id := fun F ↦ by
      obtain ⟨α, hα⟩ :=
        schur_hom_eq_smul_id_of_minimal hζ A' htA' hC₁ne hC₁ hC₁min (Φ F) (hΦ_comm F)
      have htr_id : (LinearMap.id : unitSpan ζ C₁ →ₗ[L] unitSpan ζ C₁).trace L (unitSpan ζ C₁) =
          (C₁.card : L) := by rw [LinearMap.trace_id, finrank_unitSpan hζ C₁]
      have htr_Φ : (Φ F).trace L (unitSpan ζ C₁) =
          (Fintype.card A' : L) * F.trace L (unitSpan ζ C₁) := by
        change (∑ g : A',
            restrictPermAct ζ A' C₁ hC₁ g ∘ₗ F ∘ₗ restrictPermAct ζ A' C₁ hC₁ g⁻¹).trace L
              (unitSpan ζ C₁) = _
        rw [map_sum]
        have hterm : ∀ g : A',
            (restrictPermAct ζ A' C₁ hC₁ g ∘ₗ F ∘ₗ restrictPermAct ζ A' C₁ hC₁ g⁻¹).trace L
              (unitSpan ζ C₁) = F.trace L (unitSpan ζ C₁) := fun g ↦ by
          rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, ← restrictPermAct_mul,
            inv_mul_cancel, restrictPermAct_one, LinearMap.comp_id]
        simp [hterm]
      have hk0 : (C₁.card : L) ≠ 0 := Nat.cast_ne_zero.mpr hC₁ne.card_pos.ne'
      have hα_eq : α = ((Fintype.card A' : L) / (C₁.card : L)) * F.trace L (unitSpan ζ C₁) := by
        have h1 : α * (C₁.card : L) = (Fintype.card A' : L) * F.trace L (unitSpan ζ C₁) := by
          rw [← htr_Φ, hα, map_smul, htr_id, smul_eq_mul]
        rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hk0, ← h1, mul_comm]
      rw [hα, hα_eq]
    have hE : ∀ (c₁ c₂ : C₁),
        (∑ g : A', b₁.repr (restrictPermAct ζ A' C₁ hC₁ g (b₁ c₁)) c₁ *
          b₁.repr (restrictPermAct ζ A' C₁ hC₁ g⁻¹ (b₁ c₂)) c₂) =
          if c₁ = c₂ then (Fintype.card A' : L) / (C₁.card : L) else 0 := fun c₁ c₂ ↦ by
      have hE_tr : (mkE c₁ c₂).trace L (unitSpan ζ C₁) = if c₁ = c₂ then 1 else 0 := by
        rw [LinearMap.trace_eq_matrix_trace L b₁]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
        have hdiag : ∀ x : C₁,
            b₁.repr (mkE c₁ c₂ (b₁ x)) x = if x = c₁ ∧ x = c₂ then 1 else 0 :=
          fun x ↦ hmkE_repr c₁ x c₂ x
        simp_rw [hdiag]
        by_cases h12 : c₁ = c₂
        · subst h12
          simp only [and_self, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        · have hfalse : ∀ x : C₁, ¬ (x = c₁ ∧ x = c₂) := fun x ⟨h1, h2⟩ ↦ h12 (h1.symm.trans h2)
          simp [h12, hfalse]
      rw [hΦ_mkE c₁ c₂, hΦ_scalar (mkE c₁ c₂), LinearMap.smul_apply, LinearMap.id_apply, map_smul,
        b₁.repr_self, FunLike.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, hE_tr]
      by_cases h12 : c₁ = c₂
      · subst h12; simp
      · simp [h12]
    change (∑ c₁ : C₁, ∑ c₂ : C₁,
      ∑ g : A', b₁.repr (restrictPermAct ζ A' C₁ hC₁ g (b₁ c₁)) c₁ *
        b₁.repr (restrictPermAct ζ A' C₁ hC₁ g⁻¹ (b₁ c₂)) c₂) = _
    simp_rw [hE, Finset.sum_ite_eq, Finset.mem_univ, reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hC₁ne.card_pos.ne')

/-- Character inner product over nontrivial elements of a cyclic Sylow $q$-subgroup. -/
lemma sum_psi_zpowers_addLeft_one {q : ℕ} [Fact q.Prime]
    {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ q)
    (σ : L ≃ₐ[ℚ] L) (hσ : σ ζ = (ζ ^ (1 : ZMod q).val)⁻¹)
    {C₁ C₂ : Finset (ZMod q)ˣ} {k : ℕ} (hk₁ : C₁.card = k) (hk₂ : C₂.card = k)
    (hdisj_or_eq : _root_.Disjoint C₁ C₂ ∨ C₁ = C₂) :
    ∑ j : (ZMod q)ˣ,
        psi ζ C₁ (Equiv.addLeft (j : ZMod q)) * σ (psi ζ C₂ (Equiv.addLeft (j : ZMod q))) =
      if C₁ = C₂ then (q : L) * k - (k : L) ^ 2 else -((k : L) ^ 2) := by
  classical
  have hpsi : ∀ (C : Finset (ZMod q)ˣ) (j : (ZMod q)ˣ),
      psi ζ C (Equiv.addLeft (j : ZMod q)) =
        ∑ c ∈ C, ζ ^ (-(j : ZMod q) * (c : ZMod q)).val := fun C j ↦ by
    have hinv : ∀ x : ZMod q, (Equiv.addLeft (j : ZMod q))⁻¹ x - x = -(j : ZMod q) := fun x ↦ by
      have hx : (Equiv.addLeft (j : ZMod q))⁻¹ x = -(j : ZMod q) + x :=
        (Equiv.addLeft (j : ZMod q)).injective (by simp [Equiv.addLeft])
      rw [hx]; ring
    have hq0 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
    simp only [psi, hinv, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hq0, one_mul]
  have hσ_pow : ∀ a : ZMod q, σ (ζ ^ a.val) = ζ ^ (-a).val := fun a ↦ by
    rw [map_pow, hσ, ← Nat.cast_one, zmod_pow_val_eq hζ.pow_eq_one 1, pow_one, inv_pow,
      zmod_pow_neg hζ.pow_eq_one]
  have hprod : ∀ j : (ZMod q)ˣ,
      psi ζ C₁ (Equiv.addLeft (j : ZMod q)) * σ (psi ζ C₂ (Equiv.addLeft (j : ZMod q))) =
        ∑ c₁ ∈ C₁, ∑ c₂ ∈ C₂, ζ ^ ((j : ZMod q) * ((c₂ : ZMod q) - (c₁ : ZMod q))).val :=
    fun j ↦ by
      rw [hpsi C₁ j, hpsi C₂ j, map_sum]; simp_rw [hσ_pow, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦
        by rw [← zmod_pow_add hζ.pow_eq_one]; congr 1; ring_nf
  simp_rw [hprod]; rw [Finset.sum_comm]
  simp_rw [fun c₁ : (ZMod q)ˣ ↦ (Finset.sum_comm (s := (Finset.univ : Finset (ZMod q)ˣ))
    (t := C₂) (f := fun j c₂ ↦ ζ ^ ((j : ZMod q) * ((c₂ : ZMod q) - (c₁ : ZMod q))).val))]
  have hinner : ∀ d : ZMod q, (∑ j : (ZMod q)ˣ, ζ ^ ((j : ZMod q) * d).val) =
      (if d = 0 then (q : L) else 0) - 1 := fun d ↦ by
    have hsplit := sum_units_zmod_eq_sub_zero (fun x : ZMod q ↦ ζ ^ (x * d).val)
    have hmul : (∑ x : ZMod q, ζ ^ (x * d).val) = ∑ x : ZMod q, ζ ^ (d * x).val :=
      Finset.sum_congr rfl fun x _ ↦ by rw [mul_comm]
    simp only [zero_mul, ZMod.val_zero, pow_zero] at hsplit
    rw [hsplit, hmul, sum_zmod_pow_mul_eq hζ d]
  simp_rw [hinner]
  by_cases hk0 : k = 0
  · have h1 : C₁ = ∅ := Finset.card_eq_zero.mp (hk₁.trans hk0)
    have h2 : C₂ = ∅ := Finset.card_eq_zero.mp (hk₂.trans hk0)
    subst h1 h2 hk0; simp
  · rcases hdisj_or_eq with hdisj | rfl
    · have hne : C₁ ≠ C₂ := by
        rintro rfl; obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < C₁.card)
        exact Finset.disjoint_left.mp hdisj hc hc
      rw [ite_eq_right hne]
      have hdiff : ∀ c₁ ∈ C₁, ∀ c₂ ∈ C₂, (c₂ : ZMod q) - (c₁ : ZMod q) ≠ 0 :=
        fun c₁ hc₁ c₂ hc₂ h0 ↦
          Finset.disjoint_left.mp hdisj hc₁ ((Units.ext (sub_eq_zero.mp h0)) ▸ hc₂)
      have hsum_neg : (∑ c₁ ∈ C₁, ∑ c₂ ∈ C₂,
          ((if (c₂ : ZMod q) - (c₁ : ZMod q) = 0 then (q : L) else 0) - 1)) =
          ∑ _c₁ ∈ C₁, ∑ _c₂ ∈ C₂, (-1 : L) :=
        Finset.sum_congr rfl fun c₁ hc₁ ↦ Finset.sum_congr rfl fun c₂ hc₂ ↦ by
          rw [ite_eq_right (hdiff c₁ hc₁ c₂ hc₂), zero_sub]
      rw [hsum_neg]; simp [hk₁, hk₂, sq]
    · rw [ite_eq_left rfl]
      have hsub : ∀ c₁ c₂ : (ZMod q)ˣ, ((c₂ : ZMod q) - (c₁ : ZMod q) = 0) ↔ (c₂ = c₁) :=
        fun c₁ c₂ ↦ by rw [sub_eq_zero, Units.ext_iff]
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      have hdiag : (∑ c₁ ∈ C₁, if c₁ ∈ C₁ then (q : L) else 0) = (C₁.card : L) * (q : L) := by
        have h1 : (∑ c₁ ∈ C₁, if c₁ ∈ C₁ then (q : L) else 0) = ∑ _c₁ ∈ C₁, (q : L) :=
          Finset.sum_congr rfl fun _ hc₁ ↦ ite_eq_left hc₁
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [hdiag, hk₁]; ring_nf

/-- Galois invariance, rational integrality, and strict upper bound $\psi_C(g) < |C|$ for
non-identity $q'$-elements. -/
lemma psi_qPrime_int_and_lt {q M : ℕ} [Fact q.Prime] [NeZero M]
    {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [IsCyclotomicExtension {M} ℚ L]
    (hMq : q ∣ M) (A' : Subgroup (Equiv.Perm (ZMod q)))
    (C : Finset (ZMod q)ˣ) (_hCne : C.Nonempty)
    (hC : ∀ g : A', ∀ v ∈ unitSpan (IsCyclotomicExtension.zeta M ℚ L ^ (M / q)) C,
      permAct g.val v ∈ unitSpan (IsCyclotomicExtension.zeta M ℚ L ^ (M / q)) C)
    (g : A') (hgM : orderOf g * q ∣ M) (hgq : ¬ q ∣ orderOf g) :
    (∀ u : (ZMod q)ˣ,
      psi (IsCyclotomicExtension.zeta M ℚ L ^ (M / q)) (C.image (u * ·)) g.val =
      psi (IsCyclotomicExtension.zeta M ℚ L ^ (M / q)) C g.val) ∧
    ∃ z : ℤ, (z : L) = psi (IsCyclotomicExtension.zeta M ℚ L ^ (M / q)) C g.val ∧
      (1 ∈ C → g ≠ 1 → z < C.card) := by
  classical
  let η : L := IsCyclotomicExtension.zeta M ℚ L
  let ζ : L := η ^ (M / q)
  have hηM : IsPrimitiveRoot η M := IsCyclotomicExtension.zeta_spec M ℚ L
  have hp : q.Prime := Fact.out
  have hMpos : 0 < M := NeZero.pos M
  have hMne : M ≠ 0 := NeZero.ne M
  have hdiv_ne : M / q ≠ 0 := fun h ↦ hMne (by rw [← Nat.div_mul_cancel hMq, h, zero_mul])
  have hζ : IsPrimitiveRoot ζ q := by
    have h := hηM.pow_of_dvd hdiv_ne (Nat.div_dvd_of_dvd hMq); rwa [Nat.div_div_self hMq hMne] at h
  have hζM : ζ ^ M = 1 := by obtain ⟨r, hr⟩ := hMq; rw [hr, pow_mul, hζ.pow_eq_one, one_pow]
  let m : ℕ := orderOf g
  have hm_ne : m ≠ 0 := (orderOf_pos g).ne'
  have hm_nz : NeZero m := ⟨hm_ne⟩
  have hmM : m ∣ M := dvd_trans (dvd_mul_right m q) hgM
  have hMm_ne : M / m ≠ 0 := fun h ↦ hMne (by rw [← Nat.div_mul_cancel hmM, h, zero_mul])
  let ηm : L := η ^ (M / m)
  have hηm : IsPrimitiveRoot ηm m := by
    have h := hηM.pow_of_dvd hMm_ne (Nat.div_dvd_of_dvd hmM); rwa [Nat.div_div_self hmM hMne] at h
  have hηm_M : ηm ^ M = 1 := by
    obtain ⟨r, hr⟩ := hmM
    rw [hr, pow_mul, hηm.pow_eq_one, one_pow]
  let f : unitSpan ζ C →ₗ[L] unitSpan ζ C := restrictPermAct ζ A' C hC g
  have hf_pow : f ^ m = 1 := by
    have hpow : ∀ n : ℕ, f ^ n = restrictPermAct ζ A' C hC (g ^ n) := fun n ↦ by
      induction n with
      | zero => rw [pow_zero, pow_zero, restrictPermAct_one]; rfl
      | succ n ih => rw [pow_succ, ih, Module.End.mul_eq_comp, ← restrictPermAct_mul, ← pow_succ]
    rw [hpow m, pow_orderOf_eq_one g, restrictPermAct_one]; rfl
  let E := AlgebraicClosure L
  let fE : (E ⊗[L] unitSpan ζ C) →ₗ[E] (E ⊗[L] unitSpan ζ C) := f.baseChange E
  have htr_E : algebraMap L E (psi ζ C g.val) = fE.trace E (E ⊗[L] unitSpan ζ C) := by
    rw [← trace_restrictPermAct_eq_psi hζ A' C hC g, LinearMap.trace_baseChange]
  have hsplits_E : fE.charpoly.Splits := IsAlgClosed.splits fE.charpoly
  have hroots_card : fE.charpoly.roots.card = C.card := by
    rw [← hsplits_E.natDegree_eq_card_roots]
    dsimp only [fE]
    rw [LinearMap.charpoly_baseChange,
      Polynomial.natDegree_map_eq_of_injective (algebraMap L E).injective,
      LinearMap.charpoly_natDegree, finrank_unitSpan hζ C]
  have hroot_pow : ∀ r ∈ fE.charpoly.roots, r ^ m = 1 := fun r hr ↦ by
    obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly fE r).mpr (Polynomial.isRoot_of_mem_roots hr))
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hpow_v : ∀ n : ℕ, (fE ^ n) v = r ^ n • v := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        change (fE ^ n) (fE v) = r ^ (n + 1) • v
        rw [hv_mem, map_smul, ih, smul_smul, mul_comm, ← pow_succ]
    have hfE_pow : fE ^ m = 1 := by
      dsimp only [fE]; rw [← LinearMap.baseChange_pow, hf_pow, LinearMap.baseChange_one]
    apply smul_left_injective E hv_ne
    dsimp only
    rw [← hpow_v m, hfE_pow, Module.End.one_eq_id, LinearMap.id_apply, one_smul]
  have hηm_E : IsPrimitiveRoot (algebraMap L E ηm) m :=
    hηm.map_of_injective (algebraMap L E).injective
  have hroot_lift : ∀ r ∈ fE.charpoly.roots, ∃ μ : L, μ ^ m = 1 ∧ algebraMap L E μ = r :=
    fun r hr ↦ by
      obtain ⟨j, _, hj⟩ := hηm_E.eq_pow_of_pow_eq_one (hroot_pow r hr)
      exact ⟨ηm ^ j, by rw [← pow_mul, mul_comm j m, pow_mul, hηm.pow_eq_one, one_pow],
        by rw [map_pow, hj]⟩
  let liftRoot : E → L := fun r ↦
    if h : ∃ μ : L, μ ^ m = 1 ∧ algebraMap L E μ = r then h.choose else 1
  let M_roots : Multiset L := fE.charpoly.roots.map liftRoot
  have hM_card : M_roots.card = C.card := by simp [M_roots, hroots_card]
  have hM_pow : ∀ μ ∈ M_roots, μ ^ m = 1 := fun μ hμ ↦ by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hμ
    dsimp only [liftRoot]; rw [dite_eq_left (hroot_lift r hr)]
    exact (hroot_lift r hr).choose_spec.1
  have hM_map : M_roots.map (algebraMap L E) = fE.charpoly.roots := by
    dsimp only [M_roots]; rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' fE.charpoly.roots]
    refine Multiset.map_congr rfl fun r hr ↦ ?_
    dsimp only [Function.comp_apply, liftRoot, id_eq]; rw [dite_eq_left (hroot_lift r hr)]
    exact (hroot_lift r hr).choose_spec.2
  have hpsi_sum : psi ζ C g.val = M_roots.sum := by
    apply (algebraMap L E).injective
    rw [htr_E, Module.End.trace_eq_sum_roots_charpoly_of_splits hsplits_E, ← hM_map,
      map_multiset_sum]
  have hgal_inv : ∀ u : (ZMod q)ˣ, psi ζ (C.image (u * ·)) g.val = psi ζ C g.val := fun u ↦ by
    let eCRT : ZMod (m * q) ≃+* ZMod m × ZMod q :=
      ZMod.chineseRemainder (hp.coprime_iff_not_dvd.mpr hgq).symm
    let u_mq : (ZMod (m * q))ˣ :=
      (Units.mapEquiv eCRT.toMulEquiv).symm (MulEquiv.prodUnits.symm (1, u))
    have heCRT_eq : eCRT (u_mq : ZMod (m * q)) = ((1 : ZMod m), (u : ZMod q)) :=
      eCRT.apply_symm_apply ((1 : ZMod m), (u : ZMod q))
    obtain ⟨ũ, hũ⟩ := ZMod.unitsMap_surjective hgM u_mq
    have hũ_m : ZMod.unitsMap hmM ũ = 1 := by
      have hfst : (RingHom.fst (ZMod m) (ZMod q)).comp eCRT.toRingHom =
          ZMod.castHom (dvd_mul_right m q) (ZMod m) := Subsingleton.elim _ _
      have h1 : ZMod.unitsMap (dvd_mul_right m q) u_mq = 1 := by
        ext
        change ZMod.castHom (dvd_mul_right m q) (ZMod m) (u_mq : ZMod (m * q)) = 1
        rw [← hfst, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, heCRT_eq,
          RingHom.coe_fst]
      have h2 := congrArg (ZMod.unitsMap (dvd_mul_right m q)) hũ
      rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp (dvd_mul_right m q) hgM] at h2
      exact h2.trans h1
    have hũ_q : ZMod.unitsMap hMq ũ = u := by
      have hsnd : (RingHom.snd (ZMod m) (ZMod q)).comp eCRT.toRingHom =
          ZMod.castHom (dvd_mul_left q m) (ZMod q) := Subsingleton.elim _ _
      have h1 : ZMod.unitsMap (dvd_mul_left q m) u_mq = u := by
        ext
        change ZMod.castHom (dvd_mul_left q m) (ZMod q) (u_mq : ZMod (m * q)) = (u : ZMod q)
        rw [← hsnd, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, heCRT_eq,
          RingHom.coe_snd]
      have h2 := congrArg (ZMod.unitsMap (dvd_mul_left q m)) hũ
      rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp (dvd_mul_left q m) hgM] at h2
      exact h2.trans h1
    let γ : L ≃ₐ[ℚ] L :=
      (IsCyclotomicExtension.autEquivPow L (Polynomial.cyclotomic.irreducible_rat hMpos)).symm ũ
    have hγ_pow :
        IsCyclotomicExtension.autEquivPow L (Polynomial.cyclotomic.irreducible_rat hMpos) γ = ũ :=
      MulEquiv.apply_symm_apply _ ũ
    have hγ_ηm : γ ηm = ηm := by
      have h1 := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L
        (Polynomial.cyclotomic.irreducible_rat hMpos) γ hηm_M
      rw [hγ_pow] at h1
      have hmod : (((ũ : ZMod M).val : ℕ) : ZMod m) = (1 : ZMod m) := by
        rw [← ZMod.cast_natCast hmM, ZMod.natCast_zmod_val, ← ZMod.unitsMap_val hmM, hũ_m,
          Units.val_one]
      have hmodeq : (ũ : ZMod M).val ≡ 1 [MOD m] :=
        (ZMod.natCast_eq_natCast_iff ((ũ : ZMod M).val) 1 m).mp (by simpa using hmod)
      rw [h1, pow_eq_pow_of_modEq hmodeq hηm.pow_eq_one, pow_one]
    have hγ_ζ : γ ζ = ζ ^ (u : ZMod q).val := by
      have h1 := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L
        (Polynomial.cyclotomic.irreducible_rat hMpos) γ hζM
      rw [hγ_pow] at h1
      have hmod : (((ũ : ZMod M).val : ℕ) : ZMod q) = (u : ZMod q) := by
        rw [← ZMod.cast_natCast hMq, ZMod.natCast_zmod_val, ← ZMod.unitsMap_val hMq, hũ_q]
      rw [h1, ← zmod_pow_val_eq hζ.pow_eq_one, hmod]
    have hγ_sum : γ (psi ζ C g.val) = psi ζ C g.val := by
      rw [hpsi_sum, map_multiset_sum]; congr 1
      conv_rhs => rw [← Multiset.map_id' M_roots]
      refine Multiset.map_congr rfl fun μ hμ ↦ ?_
      obtain ⟨j, _, rfl⟩ := hηm.eq_pow_of_pow_eq_one (hM_pow μ hμ); rw [map_pow, hγ_ηm]
    exact (gal_map_psi hζ.pow_eq_one γ u hγ_ζ C g.val).symm.trans hγ_sum
  refine ⟨hgal_inv, ?_⟩
  have hgal_inst : IsGalois ℚ L := IsCyclotomicExtension.isGalois {M} ℚ L
  have hfindim_inst : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {M} ℚ L
  have hrat : ∃ r : ℚ, algebraMap ℚ L r = psi ζ C g.val :=
    (@IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := L) _ _ _ hgal_inst hfindim_inst
      (psi ζ C g.val)).mpr fun τ ↦ by
      have hτζ_prim : IsPrimitiveRoot (τ ζ) q := hζ.map_of_injective τ.injective
      obtain ⟨j, hj_lt, hj⟩ := hζ.eq_pow_of_pow_eq_one hτζ_prim.pow_eq_one
      let u : (ZMod q)ˣ :=
        ZMod.unitOfCoprime j ((hζ.pow_iff_coprime hp.pos j).mp (hj ▸ hτζ_prim))
      have hτ_u : τ ζ = ζ ^ (u : ZMod q).val := by
        rw [← hj]; congr 1; simp [u, ZMod.val_cast_of_lt hj_lt]
      exact (gal_map_psi hζ.pow_eq_one τ u hτ_u C g.val).trans (hgal_inv u)
  obtain ⟨r, hr⟩ := hrat
  have hint_L : IsIntegral ℤ (psi ζ C g.val) := by
    rw [hpsi_sum]; exact IsIntegral.multiset_sum fun μ hμ ↦
      ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm_ne, by simp [hM_pow μ hμ]⟩
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := L)).mp (hr ▸ hint_L))
  have hzL : (z : L) = psi ζ C g.val := by rw [← hr, ← hz]; simp
  refine ⟨z, hzL, fun h1C hg1 ↦ ?_⟩
  by_contra hle; push Not at hle
  let ι : L →ₐ[ℚ] ℂ :=
    (hηM.embeddingsEquivPrimitiveRoots ℂ (Polynomial.cyclotomic.irreducible_rat hMpos)).symm
      ⟨Complex.exp (2 * Real.pi * Complex.I / M),
        (mem_primitiveRoots hMpos).mpr (Complex.isPrimitiveRoot_exp M hMne)⟩
  have hι_sum : (z : ℂ) = (M_roots.map ι).sum := by
    have h1 := congrArg ι hzL; rwa [map_intCast, hpsi_sum, map_multiset_sum] at h1
  have hnorm_one : ∀ w ∈ M_roots.map ι, ‖w‖ = 1 := fun w hw ↦ by
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hw
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hM_pow μ hμ, map_one]) hm_ne
  have hre_le : ∀ w ∈ M_roots.map ι, w.re ≤ 1 :=
    fun w hw ↦ (Complex.re_le_norm w).trans (hnorm_one w hw).le
  let reHom : ℂ →+ ℝ :=
    { toFun := Complex.re, map_zero' := Complex.zero_re, map_add' := Complex.add_re }
  have hre_sum : (z : ℝ) = ((M_roots.map ι).map Complex.re).sum := by
    have h1 := congrArg reHom hι_sum
    simpa [reHom, map_multiset_sum] using h1
  have hle_real : (z : ℝ) ≤ C.card := calc (z : ℝ)
    _ = ((M_roots.map ι).map Complex.re).sum := hre_sum
    _ ≤ ((M_roots.map ι).map (fun _ : ℂ ↦ (1 : ℝ))).sum := Multiset.sum_map_le_sum_map _ _ hre_le
    _ = C.card := by simp [hM_card]
  have hz_eq_nat : z = (C.card : ℤ) := by
    have hz_le_nat : z ≤ (C.card : ℤ) := Int.cast_le.mp hle_real; omega
  have hmult_lt : ∀ (s : Multiset ℂ) (f g : ℂ → ℝ),
      (∀ x ∈ s, f x ≤ g x) → (∃ x ∈ s, f x < g x) → (s.map f).sum < (s.map g).sum := by
    intro s f g hle' hlt'
    induction s using Multiset.induction_on with
    | empty => obtain ⟨_, hmem, _⟩ := hlt'; exact (Multiset.notMem_zero _ hmem).elim
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      obtain ⟨x, hx, hfx⟩ := hlt'
      rcases Multiset.mem_cons.mp hx with rfl | hxt
      · exact add_lt_add_of_lt_of_le hfx
          (Multiset.sum_map_le_sum_map _ _ fun y hy ↦ hle' y (Multiset.mem_cons_of_mem hy))
      · exact add_lt_add_of_le_of_lt (hle' a (Multiset.mem_cons_self a t))
          (ih (fun y hy ↦ hle' y (Multiset.mem_cons_of_mem hy)) ⟨x, hxt, hfx⟩)
  have hall_one_E : ∀ r ∈ fE.charpoly.roots, r = 1 := fun r hr ↦ by
    rw [← hM_map] at hr; obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hr
    have hre1 : (ι μ).re = 1 := by
      by_contra hne
      have hsum_lt := hmult_lt (M_roots.map ι) Complex.re (fun _ ↦ (1 : ℝ)) hre_le
        ⟨ι μ, Multiset.mem_map_of_mem ι hμ,
          lt_of_le_of_ne (hre_le _ (Multiset.mem_map_of_mem ι hμ)) hne⟩
      have hcard_eq : ((M_roots.map ι).map (fun _ : ℂ ↦ (1 : ℝ))).sum = (z : ℝ) := by
        simp [hM_card, hz_eq_nat]
      linarith
    have hsq : Complex.normSq (ι μ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm_one _ (Multiset.mem_map_of_mem ι hμ), one_pow]
    rw [Complex.normSq_apply, hre1, one_mul, add_eq_left, mul_self_eq_zero] at hsq
    rw [show μ = 1 from ι.injective ((Complex.ext hre1 hsq).trans (map_one ι).symm), map_one]
  let P_E : Polynomial E := (minpoly L f).map (algebraMap L E)
  have hPE_dvd_char : P_E ∣ fE.charpoly := by
    dsimp only [P_E, fE]; rw [LinearMap.charpoly_baseChange]
    exact Polynomial.map_dvd (algebraMap L E) (LinearMap.minpoly_dvd_charpoly f)
  have hPE_all_one : ∀ r ∈ P_E.roots, r = 1 := fun r hr ↦
    hall_one_E r
      (Multiset.mem_of_le (Polynomial.roots.le_of_dvd fE.charpoly_monic.ne_zero hPE_dvd_char) hr)
  have hPE_dvd_xm : P_E ∣ Polynomial.X ^ m - (1 : Polynomial E) := by
    have hfm_zero : Polynomial.aeval f (Polynomial.X ^ m - (1 : Polynomial L)) = 0 := by
      simp [hf_pow]
    simpa [P_E] using Polynomial.map_dvd (algebraMap L E) (minpoly.dvd L f hfm_zero)
  have hPE_nodup : P_E.roots.Nodup :=
    Polynomial.nodup_roots
      ((Polynomial.separable_X_pow_sub_C (1 : E) (Nat.cast_ne_zero.mpr hm_ne) one_ne_zero).of_dvd
        hPE_dvd_xm)
  have hPE_card_le : P_E.roots.card ≤ 1 := by
    rw [← Multiset.toFinset_card_of_nodup hPE_nodup, Finset.card_le_one]
    intro a ha b hb
    exact (hPE_all_one a (Multiset.mem_toFinset.mp ha)).trans
      (hPE_all_one b (Multiset.mem_toFinset.mp hb)).symm
  have hPE_splits : P_E.Splits := IsAlgClosed.splits P_E
  have hmin_deg_le : (minpoly L f).natDegree ≤ 1 := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap L E).injective (minpoly L f)]
    change P_E.natDegree ≤ 1; rwa [hPE_splits.natDegree_eq_card_roots]
  have hnt_V : Nontrivial (unitSpan ζ C) :=
    ⟨⟨unitSpanBasis hζ C ⟨1, h1C⟩, 0, (unitSpanBasis hζ C).ne_zero ⟨1, h1C⟩⟩⟩
  have hmin_deg_pos : 0 < (minpoly L f).natDegree :=
    minpoly.natDegree_pos (LinearMap.isIntegral f)
  have hmin_deg_one : (minpoly L f).natDegree = 1 := by omega
  have hPE_card_one : P_E.roots.card = 1 := by
    rw [← hPE_splits.natDegree_eq_card_roots]
    change P_E.natDegree = 1; dsimp only [P_E]
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap L E).injective]
  obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < P_E.roots.card)
  have h1_root : (minpoly L f).IsRoot 1 := by
    have h1_root_E : P_E.IsRoot (algebraMap L E 1) := by
      simpa using Polynomial.isRoot_of_mem_roots ((hPE_all_one r₀ hr₀) ▸ hr₀)
    exact (Polynomial.isRoot_map_iff (algebraMap L E).injective).mp h1_root_E
  have hf_eq_one : f = 1 := by
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h1_root
    have hmin_monic := minpoly.monic (LinearMap.isIntegral f)
    have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hmin_monic.ne_zero)
    have hq_deg : q.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (1 : L)) hq0,
        Polynomial.natDegree_X_sub_C, hmin_deg_one] at hdeg
      omega
    have hq_lc : q.leadingCoeff = 1 := by
      have hlc := congrArg Polynomial.leadingCoeff hq
      rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C (1 : L)).leadingCoeff,
        one_mul, hmin_monic.leadingCoeff] at hlc
      exact hlc.symm
    have hmin_eq : minpoly L f = Polynomial.X - Polynomial.C (1 : L) := by
      rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq_deg, ← hq_deg, ← Polynomial.leadingCoeff,
        hq_lc, map_one, mul_one]
    have haeval := minpoly.aeval L f
    rwa [hmin_eq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_eq_zero] at haeval
  have hchi1 : permAct g.val (chiVec ζ (1 : ZMod q)) = chiVec ζ (1 : ZMod q) := by
    simpa [f, unitSpanBasis_apply] using congrArg Subtype.val
      (LinearMap.congr_fun hf_eq_one (unitSpanBasis hζ C ⟨1, h1C⟩))
  have hg1' : g = 1 := by
    ext x; have hx := congrFun hchi1 (g.val x)
    simp only [permAct_apply, chiVec, one_mul] at hx
    exact (zeta_neg_injective hζ (by simpa [zmod_pow_neg hζ.pow_eq_one] using hx)).symm
  exact hg1 hg1'

end CharacterOrthogonality

end Equiv.Perm.PrimeDegree
