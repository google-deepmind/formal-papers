/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import PaperLib.RingTheory.Jacobson.Semiregular

import PaperLib.RingTheory.LocalRing.Noncommutative
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Yu's Characterization, Permanence, and Radical Reducedness for Quasi-Duo Rings

Building on the canonical quasi-duo classes `Ring.IsLeftQuasiDuo`, `Ring.IsRightQuasiDuo`, and
`Ring.IsQuasiDuo` from `PaperLib.RingTheory.Jacobson.Semiregular`, this module develops the
opposite right-ideal characterization, Yu's elementwise and Jacobson-radical quotient criteria,
permanence under surjective homomorphisms and arbitrary direct products, reducedness of the
radical quotient, and local-ring theorems and witnesses, all proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Right-ideal characterization**: `Ring.isRightQuasiDuo_iff_forall_submodule_op` identifies right
  quasi-duality of a semiring `R` with closure of every coatom of `Submodule Rᵐᵒᵖ R` under left
  multiplication by `R`.
* **Elementwise characterization and permanence (Yu)**: `Ring.IsLeftQuasiDuo R` holds if and only
  if `∀ x y : R, ∃ u v : R, u * x + v * (1 - x * y) = 1`
  (`Ring.isLeftQuasiDuo_iff_forall_exists_mul_add_mul_one_sub_eq_one`, with right-sided dual
  `Ring.isRightQuasiDuo_iff_forall_exists_mul_add_one_sub_mul_eq_one`), yielding permanence under
  surjective ring homomorphisms (`Ring.IsLeftQuasiDuo.of_surjective`,
  `Ring.IsRightQuasiDuo.of_surjective`, `Ring.IsQuasiDuo.of_surjective`), Yu's theorem
  (`Ring.isLeftQuasiDuo_quotient_jacobson_iff`, `Ring.isRightQuasiDuo_quotient_jacobson_iff`,
  `Ring.isQuasiDuo_quotient_jacobson_iff`), arbitrary direct products
  (`Ring.isLeftQuasiDuo_pi_iff`, `Ring.isRightQuasiDuo_pi_iff`, `Ring.isQuasiDuo_pi_iff`), and
  reducedness of `R ⧸ Ring.jacobson R` (`Ring.IsLeftQuasiDuo.isReduced_quotient_jacobson`,
  `Ring.IsRightQuasiDuo.isReduced_quotient_jacobson`).
* **Associative local rings and noncommutative witness**: every associative local ring is left,
  right, and two-sided quasi-duo (`Ring.isLeftQuasiDuo_of_isLocalRing`,
  `Ring.isRightQuasiDuo_of_isLocalRing`, `Ring.isQuasiDuo_of_isLocalRing`), exemplified by
  Hamilton's real quaternion algebra `Quaternion ℝ` (`Quaternion.isQuasiDuo_real`).

## Main definitions

None (reuses `Ring.IsLeftQuasiDuo`, `Ring.IsRightQuasiDuo`, and `Ring.IsQuasiDuo` from
`PaperLib.RingTheory.Jacobson.Semiregular`).

## Main results

* `Ring.isRightQuasiDuo_iff_forall_submodule_op`.
* `Ring.isLeftQuasiDuo_iff_forall_exists_mul_add_mul_one_sub_eq_one`,
  `Ring.isRightQuasiDuo_iff_forall_exists_mul_add_one_sub_mul_eq_one`.
* `Ring.IsLeftQuasiDuo.of_surjective`, `Ring.IsRightQuasiDuo.of_surjective`,
  `Ring.IsQuasiDuo.of_surjective`.
* `Ring.isLeftQuasiDuo_quotient_jacobson_iff`, `Ring.isRightQuasiDuo_quotient_jacobson_iff`,
  `Ring.isQuasiDuo_quotient_jacobson_iff`.
* `Ring.isLeftQuasiDuo_pi_iff`, `Ring.isRightQuasiDuo_pi_iff`, `Ring.isQuasiDuo_pi_iff`.
* `Ring.IsLeftQuasiDuo.isReduced_quotient_jacobson`,
  `Ring.IsRightQuasiDuo.isReduced_quotient_jacobson`.
* `Ring.isLeftQuasiDuo_of_isLocalRing`, `Ring.isRightQuasiDuo_of_isLocalRing`,
  `Ring.isQuasiDuo_of_isLocalRing`, `Quaternion.isQuasiDuo_real`.

## References

* Hua-Ping Yu, *On quasi-duo rings*, Glasgow Mathematical Journal **37** (1995), 21--31,
  doi:10.1017/s0017089500030342.
* T. Y. Lam and Alex S. Dugas, *Quasi-duo rings and stable range descent*, Journal of Pure and
  Applied Algebra **195** (2005), 243--259, doi:10.1016/j.jpaa.2004.08.011.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, New York (2001), doi:10.1007/978-1-4419-8616-0.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer,
  New York (1999), doi:10.1007/978-1-4612-0525-8.
* Mai Hoang Bien, *The endomorphism ring of an injective square-free module*, arXiv:1309.0409
  (2013) (source licensed under CC-PDDC).

## Tags

quasi-duo ring, Jacobson radical, maximal ideal, quotient ring, reduced ring, local ring, quaternion
-/

public section

universe u v

namespace Ring

/-! ### 1. Right-Ideal Characterization -/

section RightIdealCharacterization

variable {R : Type u} [Semiring R]

/-- Direct right-ideal characterization of `Ring.IsRightQuasiDuo`: every coatom of
`Submodule Rᵐᵒᵖ R` is closed under left multiplication by elements of `R`. -/
theorem isRightQuasiDuo_iff_forall_submodule_op :
    IsRightQuasiDuo R ↔
      ∀ J : Submodule Rᵐᵒᵖ R, IsCoatom J → ∀ r : R, ∀ x ∈ J, r * x ∈ J := by
  rw [isRightQuasiDuo_iff]
  constructor
  · intro h J hJ r x hx
    exact @Submodule.mul_mem_left_of_isCoatom_of_isRightQuasiDuo R _ ⟨h⟩ J hJ r x hx
  · intro h I hI
    have hco : IsCoatom ((Submodule.opIdealOrderIso R).symm I) :=
      ((Submodule.opIdealOrderIso R).symm.isCoatom_iff I).mpr (Ideal.isMaximal_def.mp hI)
    refine ⟨fun {a} b ha ↦ ?_⟩
    induction a using MulOpposite.rec' with | _ a =>
    induction b using MulOpposite.rec' with | _ b =>
    rw [← MulOpposite.op_mul]
    exact Submodule.mem_opIdealOrderIso_symm_iff.mp
      (h ((Submodule.opIdealOrderIso R).symm I) hco b a
        (Submodule.mem_opIdealOrderIso_symm_iff.mpr ha))

end RightIdealCharacterization

/-! ### 2. Elementwise Characterization, Quotients, Products, and Reduced Radical Quotients -/

section Characterization

variable {R : Type u} {S : Type v}

private theorem mul_mem_of_isMaximal [Semiring R] [IsLeftQuasiDuo R] {I : Ideal R}
    [I.IsMaximal] {a : R} (b : R) (ha : a ∈ I) : a * b ∈ I :=
  @Ideal.IsTwoSided.mul_mem_of_left R _ I (IsLeftQuasiDuo.isTwoSided_of_isMaximal I) a b ha

/-- **Elementwise characterization of left quasi-duo rings** (Yu): a ring `R` is left quasi-duo
if and only if for all `x, y : R`, there exist `u, v : R` such that `u * x + v * (1 - x * y) = 1`.
-/
theorem isLeftQuasiDuo_iff_forall_exists_mul_add_mul_one_sub_eq_one [Ring R] :
    IsLeftQuasiDuo R ↔ ∀ x y : R, ∃ u v : R, u * x + v * (1 - x * y) = 1 := by
  rw [isLeftQuasiDuo_iff]
  constructor
  · intro h x y
    let L : Ideal R := Ideal.span {x, 1 - x * y}
    have hL : L = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hne
      have h2 : M.IsTwoSided := @h M hM
      have hxM : x ∈ M := hLM (Ideal.subset_span (Set.mem_insert x _))
      have h1xyM : 1 - x * y ∈ M := hLM (Ideal.subset_span (Set.mem_insert_of_mem x rfl))
      have hxyM : x * y ∈ M := @Ideal.IsTwoSided.mul_mem_of_left R _ M h2 x y hxM
      have h1M : (1 : R) ∈ M := by
        simpa only [sub_add_cancel] using M.add_mem h1xyM hxyM
      exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)
    have h1 : (1 : R) ∈ Ideal.span {x} ⊔ Ideal.span {1 - x * y} := by
      rw [← Ideal.span_union, Set.singleton_union]
      change (1 : R) ∈ L
      rw [hL]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp ha
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hb
    exact ⟨u, v, by rw [hu, hv, hab]⟩
  · intro h I hI
    refine ⟨fun {x} y hx ↦ ?_⟩
    by_contra hxy
    have hsup : I ⊔ Ideal.span {x * y} = ⊤ :=
      hI.out.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
        hxy (heq.symm ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self (x * y))))
    obtain ⟨m, hm, b, hb, hmb⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : R) ∈ _)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hb
    have hrx : r * x ∈ I := I.mul_mem_left r hx
    have hsub : 1 - (r * x) * y = m := by
      rw [mul_assoc, hr, ← hmb, add_sub_cancel_right]
    obtain ⟨u, v, huv⟩ := h (r * x) y
    have h1I : (1 : R) ∈ I := by
      rw [← huv, hsub]
      exact I.add_mem (I.mul_mem_left u hrx) (I.mul_mem_left v hm)
    exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr h1I)

/-- **Elementwise characterization of right quasi-duo rings**: a ring `R` is right quasi-duo if
and only if for all `x, y : R`, there exist `u, v : R` such that `x * u + (1 - y * x) * v = 1`. -/
theorem isRightQuasiDuo_iff_forall_exists_mul_add_one_sub_mul_eq_one [Ring R] :
    IsRightQuasiDuo R ↔ ∀ x y : R, ∃ u v : R, x * u + (1 - y * x) * v = 1 := by
  rw [isRightQuasiDuo_iff_isLeftQuasiDuo_mop,
    isLeftQuasiDuo_iff_forall_exists_mul_add_mul_one_sub_eq_one]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨u, v, huv⟩ := h (MulOpposite.op x) (MulOpposite.op y)
    refine ⟨u.unop, v.unop, MulOpposite.op_injective ?_⟩
    simpa only [MulOpposite.op_add, MulOpposite.op_sub, MulOpposite.op_mul,
      MulOpposite.op_unop, MulOpposite.op_one] using huv
  · obtain ⟨u, v, huv⟩ := h x.unop y.unop
    refine ⟨MulOpposite.op u, MulOpposite.op v, ?_⟩
    have hop := congrArg MulOpposite.op huv
    simpa only [MulOpposite.op_add, MulOpposite.op_sub, MulOpposite.op_mul,
      MulOpposite.op_unop, MulOpposite.op_one] using hop

/-- Every surjective homomorphic image (in particular, every quotient ring) of a left quasi-duo ring
is left quasi-duo. -/
theorem IsLeftQuasiDuo.of_surjective [Ring R] [Ring S] [hR : IsLeftQuasiDuo R]
    {f : R →+* S} (hf : Function.Surjective f) : IsLeftQuasiDuo S := by
  refine ⟨fun M hM ↦ ?_⟩
  have hmax : (M.comap f).IsMaximal := Ideal.comap_isMaximal_of_surjective f hf
  have h2 : (M.comap f).IsTwoSided := @hR.isTwoSided_of_isMaximal (M.comap f) hmax
  refine ⟨fun {a} b ha ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  have hx : x ∈ M.comap f := ha
  have hxy : x * y ∈ M.comap f := @Ideal.IsTwoSided.mul_mem_of_left R _ _ h2 x y hx
  simpa only [Ideal.mem_comap, map_mul] using hxy

/-- Every surjective homomorphic image of a right quasi-duo ring is right quasi-duo. -/
theorem IsRightQuasiDuo.of_surjective [Ring R] [Ring S] [IsRightQuasiDuo R]
    {f : R →+* S} (hf : Function.Surjective f) : IsRightQuasiDuo S := by
  rw [isRightQuasiDuo_iff_isLeftQuasiDuo_mop] at *
  exact IsLeftQuasiDuo.of_surjective (f := f.op) fun y ↦
    let ⟨x, hx⟩ := hf y.unop
    ⟨MulOpposite.op x, MulOpposite.unop_injective hx⟩

/-- Every surjective homomorphic image of a quasi-duo ring is quasi-duo. -/
theorem IsQuasiDuo.of_surjective [Ring R] [Ring S] [IsQuasiDuo R] {f : R →+* S}
    (hf : Function.Surjective f) : IsQuasiDuo S :=
  { toIsLeftQuasiDuo := IsLeftQuasiDuo.of_surjective hf
    toIsRightQuasiDuo := IsRightQuasiDuo.of_surjective hf }

/-- **Yu's theorem (left-sided)**: `R ⧸ Ring.jacobson R` is left quasi-duo if and only if `R` is
left quasi-duo. -/
theorem isLeftQuasiDuo_quotient_jacobson_iff [Ring R] :
    IsLeftQuasiDuo (R ⧸ Ring.jacobson R) ↔ IsLeftQuasiDuo R := by
  refine ⟨fun hQ ↦ ?_, fun hR ↦ IsLeftQuasiDuo.of_surjective Ideal.Quotient.mk_surjective⟩
  rw [isLeftQuasiDuo_iff_forall_exists_mul_add_mul_one_sub_eq_one] at hQ ⊢
  intro x y
  obtain ⟨u', v', huv'⟩ := hQ (Ideal.Quotient.mk _ x) (Ideal.Quotient.mk _ y)
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u'
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v'
  have hunit : IsUnit (u * x + v * (1 - x * y)) := by
    have := TauCeti.Ring.isLocalHom_mk_jacobson R
    rw [← isUnit_map_iff (Ideal.Quotient.mk (Ring.jacobson R)) (u * x + v * (1 - x * y))]
    have hmap : Ideal.Quotient.mk (Ring.jacobson R) (u * x + v * (1 - x * y)) = 1 := by
      simpa only [map_add, map_mul, map_sub, map_one] using huv'
    exact hmap ▸ isUnit_one
  obtain ⟨w, hw⟩ := hunit.exists_left_inv
  refine ⟨w * u, w * v, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, hw]

/-- **Yu's theorem (right-sided)**: `R ⧸ Ring.jacobson R` is right quasi-duo if and only if `R` is
right quasi-duo. -/
theorem isRightQuasiDuo_quotient_jacobson_iff [Ring R] :
    IsRightQuasiDuo (R ⧸ Ring.jacobson R) ↔ IsRightQuasiDuo R := by
  rw [isRightQuasiDuo_iff_isLeftQuasiDuo_mop, isRightQuasiDuo_iff_isLeftQuasiDuo_mop]
  rw [← (TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv R).isLeftQuasiDuo_iff]
  exact isLeftQuasiDuo_quotient_jacobson_iff (R := Rᵐᵒᵖ)

/-- **Yu's theorem**: `R ⧸ Ring.jacobson R` is quasi-duo if and only if `R` is quasi-duo. -/
theorem isQuasiDuo_quotient_jacobson_iff [Ring R] :
    IsQuasiDuo (R ⧸ Ring.jacobson R) ↔ IsQuasiDuo R := by
  rw [Ring.isQuasiDuo_iff, Ring.isQuasiDuo_iff, isLeftQuasiDuo_quotient_jacobson_iff,
    isRightQuasiDuo_quotient_jacobson_iff]

/-- A direct product of rings is left quasi-duo if and only if every factor is left quasi-duo. -/
theorem isLeftQuasiDuo_pi_iff {ι : Type*} (A : ι → Type*) [∀ i, Ring (A i)] :
    IsLeftQuasiDuo (∀ i, A i) ↔ ∀ i, IsLeftQuasiDuo (A i) := by
  simp_rw [isLeftQuasiDuo_iff_forall_exists_mul_add_mul_one_sub_eq_one]
  constructor
  · intro h i x y
    classical
    obtain ⟨u, v, huv⟩ := h (Function.update 0 i x) (Function.update 0 i y)
    refine ⟨u i, v i, ?_⟩
    simpa only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Function.update_self]
      using congr_fun huv i
  · intro h x y
    choose u v huv using fun i ↦ h i (x i) (y i)
    exact ⟨u, v, funext huv⟩

/-- A direct product of rings is right quasi-duo if and only if every factor is right quasi-duo. -/
theorem isRightQuasiDuo_pi_iff {ι : Type*} (A : ι → Type*) [∀ i, Ring (A i)] :
    IsRightQuasiDuo (∀ i, A i) ↔ ∀ i, IsRightQuasiDuo (A i) := by
  simp_rw [isRightQuasiDuo_iff_forall_exists_mul_add_one_sub_mul_eq_one]
  constructor
  · intro h i x y
    classical
    obtain ⟨u, v, huv⟩ := h (Function.update 0 i x) (Function.update 0 i y)
    refine ⟨u i, v i, ?_⟩
    simpa only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Function.update_self]
      using congr_fun huv i
  · intro h x y
    choose u v huv using fun i ↦ h i (x i) (y i)
    exact ⟨u, v, funext huv⟩

/-- A direct product of rings is quasi-duo if and only if every factor is quasi-duo. -/
theorem isQuasiDuo_pi_iff {ι : Type*} (A : ι → Type*) [∀ i, Ring (A i)] :
    IsQuasiDuo (∀ i, A i) ↔ ∀ i, IsQuasiDuo (A i) := by
  simp only [isQuasiDuo_iff, isLeftQuasiDuo_pi_iff, isRightQuasiDuo_pi_iff, forall_and]

private theorem mem_jacobson_of_sq_mem_jacobson [Ring R] [IsLeftQuasiDuo R] {y : R}
    (hy2 : y ^ 2 ∈ Ring.jacobson R) : y ∈ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot]
  refine Ideal.mem_sInf.mpr fun M ⟨_, hM⟩ ↦ ?_
  by_contra hyM
  have hsup : M ⊔ Ideal.span {y} = ⊤ :=
    hM.out.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
      hyM (heq.symm ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self y)))
  obtain ⟨m, hm, b, hb, hmb⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : R) ∈ _)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have hmy : m * y ∈ M := mul_mem_of_isMaximal y hm
  have hy2M : y ^ 2 ∈ M := by
    have hhy2 : y ^ 2 ∈ Ideal.jacobson (⊥ : Ideal R) := by
      rw [Ideal.jacobson_bot]
      exact hy2
    exact Ideal.mem_sInf.mp hhy2 ⟨bot_le, hM⟩
  have hry2 : r * y ^ 2 ∈ M := M.mul_mem_left r hy2M
  have hy_eq : y = m * y + r * y ^ 2 := by
    calc
      y = 1 * y := (one_mul y).symm
      _ = (m + r * y) * y := by rw [hmb]
      _ = m * y + r * y ^ 2 := by rw [add_mul, mul_assoc, sq]
  exact hyM (hy_eq ▸ M.add_mem hmy hry2)

/-- For any left quasi-duo ring `R`, the quotient `R ⧸ Ring.jacobson R` is reduced. -/
theorem IsLeftQuasiDuo.isReduced_quotient_jacobson [Ring R] [hR : IsLeftQuasiDuo R] :
    IsReduced (R ⧸ Ring.jacobson R) := by
  refine ⟨fun q ⟨n, hqn⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hpow : ∀ k : ℕ, x ^ 2 ^ k ∈ Ring.jacobson R → x ∈ Ring.jacobson R := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      apply ih
      apply mem_jacobson_of_sq_mem_jacobson
      rwa [← pow_mul, Nat.mul_comm (2 ^ k) 2, ← pow_succ']
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n ≤ 2 ^ k := ⟨n, (Nat.lt_pow_self (by decide : 1 < 2)).le⟩
  have hxk : (Ideal.Quotient.mk (Ring.jacobson R) x) ^ 2 ^ k = 0 := by
    rw [← Nat.add_sub_cancel' hk, pow_add, hqn, zero_mul]
  rw [Ideal.Quotient.eq_zero_iff_mem]
  apply hpow k
  rwa [← Ideal.Quotient.eq_zero_iff_mem, map_pow]

/-- For any right quasi-duo ring `R`, the quotient `R ⧸ Ring.jacobson R` is reduced. -/
theorem IsRightQuasiDuo.isReduced_quotient_jacobson [Ring R] [IsRightQuasiDuo R] :
    IsReduced (R ⧸ Ring.jacobson R) := by
  have : IsLeftQuasiDuo Rᵐᵒᵖ := isLeftQuasiDuo_mop_iff.mpr ‹_›
  have hred : IsReduced (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    IsLeftQuasiDuo.isReduced_quotient_jacobson
  let e := (TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv R).symm
  refine ⟨fun x hx ↦ ?_⟩
  rcases hx with ⟨n, hn⟩
  have hop : (e (MulOpposite.op x)) ^ n = 0 := by
    rw [← map_pow, ← MulOpposite.op_pow, hn, MulOpposite.op_zero, map_zero]
  have h0 : e (MulOpposite.op x) = 0 := hred.eq_zero (e (MulOpposite.op x)) ⟨n, hop⟩
  exact MulOpposite.op_injective (e.injective (h0.trans (map_zero e).symm))

end Characterization

/-! ### 3. Associative Local Rings and Noncommutative Witness -/

section LocalRings

variable (R : Type u) [Ring R] [IsLocalRing R]

/-- Every associative local ring is left quasi-duo. -/
theorem isLeftQuasiDuo_of_isLocalRing : IsLeftQuasiDuo R :=
  inferInstance

/-- Every associative local ring is right quasi-duo. -/
theorem isRightQuasiDuo_of_isLocalRing : IsRightQuasiDuo R :=
  inferInstance

/-- Every associative local ring is quasi-duo. -/
theorem isQuasiDuo_of_isLocalRing : IsQuasiDuo R :=
  inferInstance

end LocalRings

end Ring

section Witnesses

open Ring

/-- Noncommutative positive witness: Hamilton's real quaternion algebra `Quaternion ℝ` is a
genuinely noncommutative quasi-duo ring. -/
theorem Quaternion.isQuasiDuo_real : IsQuasiDuo (Quaternion ℝ) :=
  Ring.isQuasiDuo_of_isLocalRing (Quaternion ℝ)

end Witnesses
